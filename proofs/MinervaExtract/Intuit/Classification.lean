import Intuit.Memory
import MinervaOrder.IntuitionisticFinite

/-! Exact classification uses a completed root row and never turns refusal into negation. -/

namespace Intuit

open Aeneas Aeneas.Std Result ControlFlow WP
open intuit

private theorem exists_succ (P : ℕ → Prop) (n : ℕ) :
    (∃ j, j < n + 1 ∧ P j) ↔ (∃ j, j < n ∧ P j) ∨ P n := by
  constructor
  · rintro ⟨j, hj, hp⟩
    by_cases hlt : j < n
    · exact Or.inl ⟨j, hlt, hp⟩
    · have : j = n := by omega
      exact Or.inr (this ▸ hp)
  · rintro (⟨j, hj, hp⟩ | hp)
    · exact ⟨j, by omega, hp⟩
    · exact ⟨n, by omega, hp⟩

def futureTrue (M : model.Model) (table : Slice Bool) (w root : Std.Usize) (v : ℕ) : Prop :=
  M.frame.access.val.getD (w.val * M.frame.worlds.val + v) false = true ∧
    table.val.getD (root.val * M.frame.worlds.val + v) false = true

def Classified (current : Bool) (future : Prop) : evaluate.Truth → Prop
  | .Forced => current = true
  | .Neither => current = false ∧ future
  | .NegationForced => current = false ∧ ¬future

theorem classify (M : model.Model) (table : Slice Bool) (root w : Std.Usize)
    (budget : error.Budget)
    (hshape : M.frame.access.val.length = M.frame.worlds.val * M.frame.worlds.val)
    (hw : w.val < M.frame.worlds.val)
    (hr : (root.val + 1) * M.frame.worlds.val ≤ table.val.length) :
    ∃ r, evaluate.classify M table root w budget = ok r ∧
      match r with
      | .Err e => e = workRefusal ∧
          table.val.getD (root.val * M.frame.worlds.val + w.val) false = false ∧
          budget.remaining.val < M.frame.worlds.val
      | .Ok (truth, rest) =>
        rest.remaining.val +
          (if table.val.getD (root.val * M.frame.worlds.val + w.val) false then 0
           else M.frame.worlds.val) = budget.remaining.val ∧
        Classified (table.val.getD (root.val * M.frame.worlds.val + w.val) false)
          (∃ v, v < M.frame.worlds.val ∧ futureTrue M table w root v) truth := by
  have hri : root.val * M.frame.worlds.val + w.val < table.val.length := by nlinarith
  rw [evaluate.classify, matrix_index_bind table M.frame.worlds root w hri]
  split
  · rename_i hc
    exact ⟨_, rfl, by simp, hc⟩
  · rename_i hc
    have hc' : table.val.getD (root.val * M.frame.worlds.val + w.val) false = false := by
      simpa using hc
    let inv := fun p : error.Budget × evaluate.Truth × Std.Usize =>
      p.2.2.val ≤ M.frame.worlds.val ∧
      p.1.remaining.val + p.2.2.val = budget.remaining.val ∧
      Classified false (∃ v, v < p.2.2.val ∧ futureTrue M table w root v) p.2.1
    apply spec_imp_exists
    apply loop.spec_decr_nat (inv := inv) (measure := fun p => M.frame.worlds.val - p.2.2.val)
    · rintro ⟨remaining, truth, future⟩ ⟨hi, hb, ht⟩
      dsimp at hi hb ht ⊢
      rw [evaluate.classify_loop.body]
      by_cases hlt : future.val < M.frame.worlds.val
      · have hlt' : future < M.frame.worlds := hlt
        simp only [hlt', ite_true]
        obtain ⟨r, hrs, hp⟩ := spend remaining
        rw [hrs]
        simp only [bind_tc_ok]
        cases r with
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from, spec_ok]
          exact ⟨hp.1, hc', by omega⟩
        | Ok rest =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
          rw [relates M.frame w future hshape hw hlt]
          simp only [bind_tc_ok]
          have hrf : root.val * M.frame.worlds.val + future.val < table.val.length := by nlinarith
          obtain ⟨next, hn, hnv⟩ := spec_imp_exists
            (Std.Usize.add_spec (x := future) (y := 1#usize) (by scalar_tac))
          have hnv' : next.val = future.val + 1 := by simpa using hnv
          simp only [matrix_index_bind table M.frame.worlds root future hrf]
          cases ha : M.frame.access.val.getD (w.val * M.frame.worlds.val + future.val) false <;>
            cases hv : table.val.getD (root.val * M.frame.worlds.val + future.val) false <;>
            simp only [Bool.false_eq_true, ite_true, ite_false, bind_tc_ok, hn, spec_ok]
          all_goals
            dsimp only [inv]
            refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
            rw [hnv', exists_succ]
            cases truth <;> simp_all [Classified, futureTrue]
      · have hlt' : ¬future < M.frame.worlds := hlt
        have he : future.val = M.frame.worlds.val := by omega
        simp only [hlt', ite_false, spec_ok, hc']
        exact ⟨by omega, by simpa only [he] using ht⟩
    · exact ⟨by simp, by simp, by simp [Classified]⟩

def ForcesTruth {W Atom : Type} [Preorder W]
    (M : MinervaOrder.Intuitionistic.Model W Atom)
    (w : W) (φ : MinervaOrder.Intuitionistic.Formula Atom) : evaluate.Truth → Prop
  | .Forced => M.Forces w φ
  | .Neither => ¬M.Forces w φ ∧ ¬M.Forces w φ.neg
  | .NegationForced => M.Forces w φ.neg

theorem classified_iff_forces {Atom : Type} (M : model.Model) (table : Slice Bool)
    (root w : Std.Usize) (hw : w.val < M.frame.worlds.val)
    (F : MinervaOrder.Intuitionistic.Finite.Frame M.frame.worlds.val)
    (S : MinervaOrder.Intuitionistic.Finite.Model F Atom)
    (φ : MinervaOrder.Intuitionistic.Formula Atom)
    (haccess : ∀ v : Fin M.frame.worlds.val,
      M.frame.access.val.getD (w.val * M.frame.worlds.val + v.val) false = F.access ⟨w.val, hw⟩ v)
    (hroot : ∀ v : Fin M.frame.worlds.val,
      table.val.getD (root.val * M.frame.worlds.val + v.val) false = S.evaluate φ v)
    (truth : evaluate.Truth) :
    Classified (table.val.getD (root.val * M.frame.worlds.val + w.val) false)
      (∃ v, v < M.frame.worlds.val ∧ futureTrue M table w root v) truth ↔
        ForcesTruth S.semantic ⟨⟨w.val, hw⟩⟩ φ truth := by
  have hc : table.val.getD (root.val * M.frame.worlds.val + w.val) false = true ↔
      S.semantic.Forces ⟨⟨w.val, hw⟩⟩ φ := by
    rw [hroot ⟨w.val, hw⟩, MinervaOrder.Intuitionistic.Finite.Model.evaluate_iff_forces]
  have hn : ¬(∃ v, v < M.frame.worlds.val ∧ futureTrue M table w root v) ↔
      S.semantic.Forces ⟨⟨w.val, hw⟩⟩ φ.neg := by
    rw [MinervaOrder.Intuitionistic.Model.forces_neg_iff]
    constructor
    · intro h ⟨v⟩ hv hp
      apply h
      refine ⟨v.val, v.isLt, ?_⟩
      dsimp [futureTrue]
      rw [haccess v, hroot v, MinervaOrder.Intuitionistic.Finite.Model.evaluate_iff_forces]
      exact ⟨hv, hp⟩
    · rintro h ⟨v, hv, ha, hp⟩
      have ha' : F.access ⟨w.val, hw⟩ ⟨v, hv⟩ = true := by
        simpa only [haccess ⟨v, hv⟩] using ha
      have hp' : S.semantic.Forces ⟨⟨v, hv⟩⟩ φ := by
        rw [← MinervaOrder.Intuitionistic.Finite.Model.evaluate_iff_forces]
        simpa only [hroot ⟨v, hv⟩] using hp
      exact h ⟨⟨v, hv⟩⟩ ha' hp'
  have hnot : S.semantic.Forces ⟨⟨w.val, hw⟩⟩ φ.neg → ¬S.semantic.Forces ⟨⟨w.val, hw⟩⟩ φ :=
    fun h => h ⟨⟨w.val, hw⟩⟩ le_rfl
  cases truth with
  | Forced => exact hc
  | Neither =>
    dsimp [Classified, ForcesTruth]
    constructor
    · rintro ⟨hfalse, hex⟩
      exact ⟨fun h => Bool.false_ne_true (hfalse.symm.trans (hc.mpr h)),
        fun h => (hn.mpr h) hex⟩
    · rintro ⟨hp, hneg⟩
      refine ⟨Bool.eq_false_iff.mpr (fun h => hp (hc.mp h)), ?_⟩
      by_contra h
      exact hneg (hn.mp h)
  | NegationForced =>
    dsimp [Classified, ForcesTruth]
    exact ⟨fun h => hn.mp h.2,
      fun h => ⟨Bool.eq_false_iff.mpr (fun ht => hnot h (hc.mp ht)), hn.mpr h⟩⟩

end Intuit

/-- info: 'Intuit.classify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.classify

/-- info: 'Intuit.classified_iff_forces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.classified_iff_forces
