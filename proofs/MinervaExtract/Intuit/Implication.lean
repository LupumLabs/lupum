import Intuit.Memory
import MinervaOrder.IntuitionisticFinite

/-! The extracted implication scan terminates, accounts for work, and checks every future. -/

namespace Intuit

open Aeneas Aeneas.Std Result ControlFlow WP
open intuit

private theorem forall_succ (P : ℕ → Prop) (n : ℕ) :
    (∀ j, j < n + 1 → P j) ↔ (∀ j, j < n → P j) ∧ P n := by
  constructor
  · exact fun h => ⟨fun j hj => h j (by omega), h n (by omega)⟩
  · rintro ⟨h, hn⟩ j hj
    by_cases hlt : j < n
    · exact h j hlt
    · have : j = n := by omega
      subst j
      exact hn

def implicationAt (M : model.Model) (table : Slice Bool) (w left right : Std.Usize)
    (v : ℕ) : Prop :=
  M.frame.access.val.getD (w.val * M.frame.worlds.val + v) false = true →
    table.val.getD (left.val * M.frame.worlds.val + v) false = true →
    table.val.getD (right.val * M.frame.worlds.val + v) false = true

theorem implication (M : model.Model) (table : Slice Bool) (w left right : Std.Usize)
    (budget : error.Budget)
    (hshape : M.frame.access.val.length = M.frame.worlds.val * M.frame.worlds.val)
    (hw : w.val < M.frame.worlds.val)
    (hl : (left.val + 1) * M.frame.worlds.val ≤ table.val.length)
    (hr : (right.val + 1) * M.frame.worlds.val ≤ table.val.length) :
    ∃ r, evaluate.implication M table w left right budget = ok r ∧
      match r with
      | .Err e => e = workRefusal ∧ budget.remaining.val < M.frame.worlds.val
      | .Ok (forced, rest) =>
        rest.remaining.val + M.frame.worlds.val = budget.remaining.val ∧
        (forced = true ↔ ∀ v, v < M.frame.worlds.val → implicationAt M table w left right v) := by
  let inv := fun p : error.Budget × Bool × Std.Usize =>
    p.2.2.val ≤ M.frame.worlds.val ∧
    p.1.remaining.val + p.2.2.val = budget.remaining.val ∧
    (p.2.1 = true ↔ ∀ v, v < p.2.2.val → implicationAt M table w left right v)
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun p => M.frame.worlds.val - p.2.2.val)
  · rintro ⟨remaining, forced, future⟩ ⟨hi, hb, hf⟩
    dsimp at hi hb hf ⊢
    rw [evaluate.implication_loop.body]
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
        exact ⟨hp.1, by omega⟩
      | Ok rest =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        rw [relates M.frame w future hshape hw hlt]
        simp only [bind_tc_ok]
        have hli : left.val * M.frame.worlds.val + future.val < table.val.length := by nlinarith
        have hri : right.val * M.frame.worlds.val + future.val < table.val.length := by nlinarith
        obtain ⟨next, hn, hnv⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := future) (y := 1#usize) (by scalar_tac))
        have hnv' : next.val = future.val + 1 := by simpa using hnv
        simp only [matrix_index_bind table M.frame.worlds left future hli,
          matrix_index_bind table M.frame.worlds right future hri]
        cases ha : M.frame.access.val.getD (w.val * M.frame.worlds.val + future.val) false <;>
          cases hlv : table.val.getD (left.val * M.frame.worlds.val + future.val) false <;>
          cases hrv : table.val.getD (right.val * M.frame.worlds.val + future.val) false <;>
          simp only [Bool.false_eq_true, ite_true, ite_false,
            bind_tc_ok, hn, spec_ok]
        all_goals
          dsimp only [inv]
          refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
          rw [hnv', forall_succ]
          simp_all [implicationAt]
    · have hlt' : ¬future < M.frame.worlds := hlt
      have he : future.val = M.frame.worlds.val := by omega
      simp only [hlt', ite_false, spec_ok]
      exact ⟨by omega, by simpa only [he] using hf⟩
  · exact ⟨by simp, by simp, by simp⟩

theorem implication_forces {Atom : Type} (M : model.Model) (table : Slice Bool)
    (w left right : Std.Usize) (budget : error.Budget)
    (F : MinervaOrder.Intuitionistic.Finite.Frame M.frame.worlds.val)
    (S : MinervaOrder.Intuitionistic.Finite.Model F Atom)
    (φ ψ : MinervaOrder.Intuitionistic.Formula Atom)
    (hshape : M.frame.access.val.length = M.frame.worlds.val * M.frame.worlds.val)
    (hw : w.val < M.frame.worlds.val)
    (hl : (left.val + 1) * M.frame.worlds.val ≤ table.val.length)
    (hr : (right.val + 1) * M.frame.worlds.val ≤ table.val.length)
    (haccess : ∀ v : Fin M.frame.worlds.val,
      M.frame.access.val.getD (w.val * M.frame.worlds.val + v.val) false = F.access ⟨w.val, hw⟩ v)
    (hleft : ∀ v : Fin M.frame.worlds.val,
      table.val.getD (left.val * M.frame.worlds.val + v.val) false = S.evaluate φ v)
    (hright : ∀ v : Fin M.frame.worlds.val,
      table.val.getD (right.val * M.frame.worlds.val + v.val) false = S.evaluate ψ v) :
    ∃ r, evaluate.implication M table w left right budget = ok r ∧
      match r with
      | .Err e => e = workRefusal ∧ budget.remaining.val < M.frame.worlds.val
      | .Ok (forced, rest) =>
        rest.remaining.val + M.frame.worlds.val = budget.remaining.val ∧
        (forced = true ↔ S.semantic.Forces ⟨⟨w.val, hw⟩⟩ (.imp φ ψ)) := by
  obtain ⟨r, hrun, hp⟩ := implication M table w left right budget hshape hw hl hr
  refine ⟨r, hrun, ?_⟩
  cases r with
  | Err e => exact hp
  | Ok pair =>
    refine ⟨hp.1, hp.2.trans ?_⟩
    rw [← MinervaOrder.Intuitionistic.Finite.Model.evaluate_iff_forces,
      MinervaOrder.Intuitionistic.Finite.Model.evaluate,
      MinervaOrder.Intuitionistic.Finite.futureImp_iff]
    constructor
    · intro h v
      have hv := h v.val v.isLt
      dsimp [implicationAt] at hv
      simpa only [haccess v, hleft v, hright v] using hv
    · intro h v hv
      dsimp [implicationAt]
      simpa only [haccess ⟨v, hv⟩, hleft ⟨v, hv⟩, hright ⟨v, hv⟩] using h ⟨v, hv⟩

end Intuit

/-- info: 'Intuit.implication' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.implication

/-- info: 'Intuit.implication_forces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.implication_forces
