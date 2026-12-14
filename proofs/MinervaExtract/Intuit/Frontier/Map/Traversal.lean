import Intuit.Frontier.Map.Source

/-! Every map cell participates in admission under one decreasing work allowance. -/

namespace Intuit.Frontier.Map

open Aeneas Aeneas.Std Result ControlFlow WP intuit

def MappingPost (P : presentation.Presentation) (root : Encoding.World P)
    (mapping : Table) (limits : error.Limits) :
    core.result.Result Std.Usize frontier.cover.CoverError → Prop
  | .Err _ => ¬(Admitted P root mapping ∧
      work P root.val P.reachability.frame.worlds.val ≤ limits.work.val)
  | .Ok used => Admitted P root mapping ∧
      used.val = work P root.val P.reachability.frame.worlds.val ∧ used.val ≤ limits.work.val

theorem mapping_run (P : presentation.Presentation) (valid : Presentation.Valid P)
    (root : Std.Usize) (rootInside : root.val < P.reachability.frame.worlds.val)
    (mapping : Table) (length : mapping.val.length = P.reachability.frame.worlds.val)
    (limits : error.Limits) :
    ∃ result, frontier.cover.check_mapping P root mapping limits = ok result ∧
      MappingPost P ⟨root.val, rootInside⟩ mapping limits result := by
  let inv := fun p : error.Budget × Std.Usize =>
    p.2.val ≤ P.reachability.frame.worlds.val ∧
    p.1.remaining.val + work P root.val p.2.val = limits.work.val ∧
    ∀ source : Encoding.World P, source.val < p.2.val → Entry P ⟨root.val, rootInside⟩ mapping source
  apply spec_imp_exists
  unfold frontier.cover.check_mapping frontier.cover.check_mapping_loop
  apply loop.spec_decr_nat (inv := inv) (measure := fun p => P.reachability.frame.worlds.val - p.2.val)
  · rintro ⟨remaining, source⟩ ⟨inside, accounted, covered⟩
    dsimp only [Prod.fst, Prod.snd] at inside accounted covered ⊢
    rw [frontier.cover.check_mapping_loop.body]
    by_cases more : source < Slice.len mapping
    · simp only [more, ite_true]
      have sourceInside : source.val < P.reachability.frame.worlds.val := by scalar_tac
      obtain ⟨result, run, post⟩ := source_run P valid root source rootInside sourceInside mapping length remaining
      rw [run]
      simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
      cases result with
      | Err failure =>
        simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, bind_tc_ok, spec_ok]
        rintro ⟨admitted, enough⟩
        change work P root.val P.reachability.frame.worlds.val ≤ limits.work.val at enough
        apply post
        refine ⟨admitted.2 ⟨source.val, sourceInside⟩, ?_⟩
        have visited := work_mono P root.val (Nat.succ_le_of_lt sourceInside)
        rw [work_step] at visited
        change cost P root.val source.val ≤ remaining.remaining.val
        omega
      | Ok rest =>
        obtain ⟨entry, charged⟩ := post
        change rest.remaining.val + cost P root.val source.val = remaining.remaining.val at charged
        have lengthBound := Slice.length_ineq mapping
        obtain ⟨next, added, nextValue⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := source) (y := 1#usize) (by scalar_tac))
        have nextValue : next.val = source.val + 1 := by simpa using nextValue
        rw [added]
        simp only [bind_tc_ok, spec_ok]
        dsimp only [inv, Prod.fst, Prod.snd]
        refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
        · rw [nextValue, work_step]
          omega
        · intro other prior
          by_cases earlier : other.val < source.val
          · exact covered other earlier
          · have same : other = ⟨source.val, sourceInside⟩ := Fin.ext (by change other.val = source.val; omega)
            exact same ▸ entry
    · simp only [more, ite_false]
      have finished : source.val = P.reachability.frame.worlds.val := by scalar_tac
      obtain ⟨used, subtracted, usedValue⟩ := spec_imp_exists
        (Std.Usize.sub_spec (x := limits.work) (y := remaining.remaining) (by omega))
      rw [subtracted]
      simp only [bind_tc_ok, spec_ok]
      refine ⟨⟨length, fun source => covered source (by rw [finished]; exact source.isLt)⟩, ?_, ?_⟩
      · change used.val = work P root.val P.reachability.frame.worlds.val
        have := usedValue.1
        rw [finished] at accounted
        omega
      · have := usedValue.1
        omega
  · dsimp only [inv, Prod.fst, Prod.snd]
    exact ⟨by simp, by simp [work], fun source impossible => by simp at impossible⟩

end Intuit.Frontier.Map

/-- info: 'Intuit.Frontier.Map.mapping_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Map.mapping_run
