import Intuit.Frontier.Map.Spec

/-! Every visited source is checked against its original observed atom row. -/

namespace Intuit.Frontier.Map

open Aeneas Aeneas.Std Result WP intuit

private theorem pending_run (P : presentation.Presentation) (valid : Presentation.Valid P)
    (root source : Std.Usize) (rootInside : root.val < P.reachability.frame.worlds.val)
    (inside : source.val < P.reachability.frame.worlds.val) :
    frontier.cover.pending P root source = ok (pending P root.val source.val) := by
  have indexed := slice_index P.reachability.rows.prefixes source ⟨0#usize, false⟩
    (by have h := congrArg UScalar.val valid.built.worlds;
        change P.reachability.frame.worlds.val = P.reachability.rows.prefixes.val.length at h
        omega)
  change Slice.index_usize P.reachability.rows.prefixes source =
    ok (Intuit.Rows.header P.reachability.rows source.val) at indexed
  simp only [frontier.cover.pending, presentation.Presentation.model,
    reachability.Reachability.impl.frame, bind_tc_ok]
  rw [relates P.reachability.frame root source valid.model.1.1 rootInside inside]
  cases reached : Intuit.Frame.access P.reachability.frame root.val source.val <;>
    simp only [bind_tc_ok, reached, Bool.false_eq_true, ite_false, ite_true,
      presentation.Presentation.impl.reachability, reachability.Reachability.impl.rows,
      rows.Rows.impl.prefixes, indexed, pending, Bool.false_and, Bool.true_and]
  cases (Intuit.Rows.header P.reachability.rows source.val).exhausted <;> rfl

def SourcePost (P : presentation.Presentation) (root source : Encoding.World P)
    (mapping : Table) (budget : error.Budget) :
    core.result.Result error.Budget frontier.cover.CoverError → Prop
  | .Err _ => ¬(Entry P root mapping source ∧ cost P root.val source.val ≤ budget.remaining.val)
  | .Ok rest => Entry P root mapping source ∧
      rest.remaining.val + cost P root.val source.val = budget.remaining.val

theorem source_run (P : presentation.Presentation) (valid : Presentation.Valid P)
    (root source : Std.Usize) (rootInside : root.val < P.reachability.frame.worlds.val)
    (inside : source.val < P.reachability.frame.worlds.val)
    (mapping : Table) (length : mapping.val.length = P.reachability.frame.worlds.val)
    (budget : error.Budget) :
    ∃ result, frontier.cover.check_source P root mapping source budget = ok result ∧
      SourcePost P ⟨root.val, rootInside⟩ ⟨source.val, inside⟩ mapping budget result := by
  obtain ⟨spent, spendRun, spending⟩ := spend budget
  rw [frontier.cover.check_source, spendRun]
  simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
  cases spent with
  | Err failure =>
    simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      frontier.cover.CoverError.Insts.CoreConvertFromRefusal.from, bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    rintro ⟨_, enough⟩
    change cost P root.val source.val ≤ budget.remaining.val at enough
    have zero : budget.remaining.val = 0 := spending.2
    have positive : 0 < cost P root.val source.val := by simp [cost]
    omega
  | Ok remaining =>
    have spending : remaining.remaining.val + 1 = budget.remaining.val := spending
    rw [slice_index mapping source none (by omega), pending_run P valid root source rootInside inside]
    simp only [bind_tc_ok]
    cases eligible : pending P root.val source.val with
    | false =>
      have notPending : ¬Encoding.Pending P ⟨root.val, rootInside⟩ ⟨source.val, inside⟩ := by
        rw [← pending_iff]; simp only [eligible, Bool.false_eq_true, not_false_eq_true]
      cases selected : mapping.val.getD source.val none with
      | none =>
        refine ⟨_, rfl, ?_⟩
        simp only [SourcePost, Entry, selected, cost, eligible, Bool.false_eq_true, ite_false, Nat.add_zero]
        exact ⟨notPending, spending⟩
      | some representative =>
        refine ⟨_, rfl, ?_⟩
        rintro ⟨entry, _⟩
        simp only [Entry, selected] at entry
        exact notPending entry.choose_spec.1
    | true =>
      have isPending : Encoding.Pending P ⟨root.val, rootInside⟩ ⟨source.val, inside⟩ :=
        (pending_iff ..).mp eligible
      cases selected : mapping.val.getD source.val none with
      | none =>
        refine ⟨_, rfl, ?_⟩
        rintro ⟨entry, _⟩
        simp only [Entry, selected] at entry
        exact entry isPending
      | some representative =>
        by_cases outside : representative >= Slice.len mapping
        · simp only [outside, ite_true]
          refine ⟨_, rfl, ?_⟩
          rintro ⟨entry, _⟩
          simp only [Entry, selected] at entry
          have := entry.choose
          scalar_tac
        · simp only [outside, ite_false]
          have representativeInside : representative.val < P.reachability.frame.worlds.val := by scalar_tac
          rw [pending_run P valid root representative rootInside representativeInside]
          simp only [bind_tc_ok]
          cases representativePending : pending P root.val representative.val with
          | false =>
            refine ⟨_, rfl, ?_⟩
            rintro ⟨entry, _⟩
            simp only [Entry, selected] at entry
            have contradiction := (pending_iff ..).mpr entry.choose_spec.2.1
            rw [representativePending] at contradiction
            cases contradiction
          | true =>
            have representativeEligible : Encoding.Pending P ⟨root.val, rootInside⟩
                ⟨representative.val, representativeInside⟩ := (pending_iff ..).mp representativePending
            rw [slice_index mapping representative none (by omega)]
            simp only [bind_tc_ok]
            cases target : mapping.val.getD representative.val none with
            | none =>
              refine ⟨_, rfl, ?_⟩
              rintro ⟨entry, _⟩
              simp only [Entry, selected] at entry
              have contradiction := entry.choose_spec.2.2.1
              rw [target] at contradiction
              cases contradiction
            | some targetWorld =>
              by_cases fixed : targetWorld = representative
              · subst targetWorld
                simp only [ite_true,
                  presentation.Presentation.model, reachability.Reachability.impl.frame, bind_tc_ok]
                obtain ⟨start, stop, values, multiplied, added, sliced, bound⟩ :=
                  Negation.source_values P valid.model.2.1 source inside
                rw [multiplied]
                simp only [bind_tc_ok, added, sliced]
                obtain ⟨atomResult, atomRun, atomPost⟩ := Scan.atoms (Presentation.rawModel P)
                  valid.model.2.1 representative representativeInside values bound.length true remaining
                rw [atomRun]
                simp only [bind_tc_ok]
                cases atomResult with
                | Err failure =>
                  simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
                    frontier.cover.CoverError.Insts.CoreConvertFromRefusal.from, bind_tc_ok]
                  refine ⟨_, rfl, ?_⟩
                  rintro ⟨_, enough⟩
                  change cost P root.val source.val ≤ budget.remaining.val at enough
                  simp only [cost, eligible, ite_true] at enough
                  have amount : remaining.remaining.val < P.atoms.val := atomPost.2
                  omega
                | Ok result =>
                  rcases result with ⟨compatible, rest⟩
                  cases compatible with
                  | false =>
                    refine ⟨_, rfl, ?_⟩
                    rintro ⟨entry, _⟩
                    simp only [Entry, selected] at entry
                    exact Bool.false_ne_true (atomPost.2.mpr ((atoms_iff bound).mpr entry.choose_spec.2.2.2))
                  | true =>
                    refine ⟨_, rfl, ?_, ?_⟩
                    · simp only [Entry, selected]
                      exact ⟨representativeInside, isPending, representativeEligible, target,
                        (atoms_iff bound).mp (atomPost.2.mp rfl)⟩
                    · change rest.remaining.val + cost P root.val source.val = budget.remaining.val
                      simp only [cost, eligible, ite_true]
                      have amount : rest.remaining.val + P.atoms.val = remaining.remaining.val := atomPost.1
                      omega
              · simp only [bind_tc_ok, fixed, Bool.false_eq_true, ite_false]
                refine ⟨_, rfl, ?_⟩
                rintro ⟨entry, _⟩
                simp only [Entry, selected] at entry
                have contradiction := entry.choose_spec.2.2.1
                rw [target] at contradiction
                exact fixed (Option.some.inj contradiction)

end Intuit.Frontier.Map

/-- info: 'Intuit.Frontier.Map.source_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Map.source_run
