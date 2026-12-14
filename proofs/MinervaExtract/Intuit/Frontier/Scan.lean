import Intuit.Frontier.Query

/-! Profile scans preserve the owned budget and charge every visited position. -/

namespace Intuit.Frontier.Scan

open Aeneas Aeneas.Std Result ControlFlow WP intuit

private theorem forall_succ (P : ℕ → Prop) (n : ℕ) :
    (∀ j, j < n + 1 → P j) ↔ (∀ j, j < n → P j) ∧ P n := by
  constructor
  · exact fun h => ⟨fun j hj => h j (by omega), h n (by omega)⟩
  · rintro ⟨h, last⟩ j hj
    by_cases prior : j < n
    · exact h j prior
    · have same : j = n := by omega
      exact same ▸ last

def AtomAt (M : model.Model) (source : ℕ) (values : Slice Bool) (pending : Bool)
    (atom : ℕ) : Prop :=
  if pending then Intuit.Model.value M source atom = true → values.val.getD atom false = true
  else Intuit.Model.value M source atom = values.val.getD atom false

def Atoms (M : model.Model) (source : ℕ) (values : Slice Bool) (pending : Bool) : Prop :=
  ∀ atom, atom < M.atoms.val → AtomAt M source values pending atom

theorem atoms (M : model.Model) (shape : M.values.val.length = M.frame.worlds.val * M.atoms.val)
    (source : Std.Usize) (inside : source.val < M.frame.worlds.val)
    (values : Slice Bool) (length : values.val.length = M.atoms.val) (pending : Bool)
    (budget : error.Budget) :
    ∃ r, frontier.atoms M source values pending budget = ok r ∧
      match r with
      | .Err e => e = workRefusal ∧ budget.remaining.val < M.atoms.val
      | .Ok (compatible, rest) => rest.remaining.val + M.atoms.val = budget.remaining.val ∧
          (compatible = true ↔ Atoms M source.val values pending) := by
  let inv := fun p : error.Budget × Bool × Std.Usize =>
    p.2.2.val ≤ M.atoms.val ∧ p.1.remaining.val + p.2.2.val = budget.remaining.val ∧
      (p.2.1 = true ↔ ∀ atom, atom < p.2.2.val → AtomAt M source.val values pending atom)
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun p => M.atoms.val - p.2.2.val)
  · rintro ⟨remaining, compatible, atom⟩ ⟨hi, hb, ht⟩
    dsimp only [Prod.fst, Prod.snd] at hi hb ht ⊢
    rw [frontier.atoms_loop.body]
    by_cases hlt : atom.val < M.atoms.val
    · have hlt' : atom < M.atoms := hlt
      simp only [hlt', ite_true]
      obtain ⟨result, run, spent⟩ := spend remaining
      rw [run]
      simp only [bind_tc_ok]
      cases result with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, spec_ok]
        exact ⟨spent.1, by omega⟩
      | Ok rest =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        rw [atom_value M source atom shape inside hlt]
        simp only [bind_tc_ok]
        have index := slice_index values atom false (by rw [length]; exact hlt)
        obtain ⟨next, hn, hnv⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := atom) (y := 1#usize) (by scalar_tac))
        have hnv' : next.val = atom.val + 1 := by simpa using hnv
        cases pending <;>
          cases known : M.values.val.getD (source.val * M.atoms.val + atom.val) false <;>
          cases proposed : values.val.getD atom.val false <;>
          simp only [Bool.false_eq_true, ite_true, ite_false, bind_tc_ok, index,
            proposed, Bool.bne_false, Bool.bne_true, Bool.not_false, Bool.not_true, hn, spec_ok]
        all_goals
          dsimp only [inv, Prod.fst, Prod.snd]
          refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
          rw [hnv', forall_succ]
          simp_all only [AtomAt, Intuit.Model.value, Bool.false_eq_true, Bool.true_eq_false,
            ite_true, ite_false, true_implies, false_implies, and_true, and_false,
            iff_self]
    · have same : atom.val = M.atoms.val := by omega
      have hlt' : ¬atom < M.atoms := hlt
      simp only [hlt', ite_false, spec_ok]
      exact ⟨by omega, by simpa only [Atoms, same] using ht⟩
  · exact ⟨by simp, by simp, by simp⟩

def SealedAt (P : presentation.Presentation) (source future : ℕ) : Prop :=
  Intuit.Frame.access P.reachability.frame source future = true →
    Intuit.Frame.access P.reachability.frame future source = true ∧
      (Intuit.Rows.header P.reachability.rows future).exhausted = true

def Sealed (P : presentation.Presentation) (source : ℕ) : Prop :=
  ∀ future, future < P.reachability.frame.worlds.val → SealedAt P source future

theorem sealed (P : presentation.Presentation) (shape : Reachability.Shape P.reachability)
    (source : Std.Usize) (inside : source.val < P.reachability.frame.worlds.val)
    (budget : error.Budget) :
    ∃ r, frontier.sealed P source budget = ok r ∧
      match r with
      | .Err e => e = workRefusal ∧ budget.remaining.val < P.reachability.frame.worlds.val
      | .Ok (sealed, rest) =>
          rest.remaining.val + P.reachability.frame.worlds.val = budget.remaining.val ∧
          (sealed = true ↔ Sealed P source.val) := by
  let inv := fun p : error.Budget × Bool × Std.Usize =>
    p.2.2.val ≤ P.reachability.frame.worlds.val ∧ p.1.remaining.val + p.2.2.val = budget.remaining.val ∧
      (p.2.1 = true ↔ ∀ future, future < p.2.2.val → SealedAt P source.val future)
  simp only [frontier.sealed, presentation.Presentation.impl.reachability,
    reachability.Reachability.impl.frame, bind_tc_ok]
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun p => P.reachability.frame.worlds.val - p.2.2.val)
  · rintro ⟨remaining, sealed, future⟩ ⟨hi, hb, ht⟩
    dsimp only [Prod.fst, Prod.snd] at hi hb ht ⊢
    rw [frontier.sealed_loop.body]
    by_cases hlt : future.val < P.reachability.frame.worlds.val
    · have hlt' : future < P.reachability.frame.worlds := hlt
      simp only [hlt', ite_true]
      obtain ⟨result, run, spent⟩ := spend remaining
      rw [run]
      simp only [bind_tc_ok]
      cases result with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, spec_ok]
        exact ⟨spent.1, by omega⟩
      | Ok rest =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        rw [relates P.reachability.frame source future shape.2 inside hlt]
        simp only [bind_tc_ok]
        have reverse := relates P.reachability.frame future source shape.2 hlt inside
        have index := slice_index P.reachability.rows.prefixes future ⟨0#usize, false⟩
          (by rw [shape.1]; exact hlt)
        change Slice.index_usize P.reachability.rows.prefixes future =
          ok (Intuit.Rows.header P.reachability.rows future.val) at index
        obtain ⟨next, hn, hnv⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := future) (y := 1#usize) (by scalar_tac))
        have hnv' : next.val = future.val + 1 := by simpa using hnv
        cases forward : P.reachability.frame.access.val.getD (source.val * P.reachability.frame.worlds.val + future.val) false <;>
          cases backward : P.reachability.frame.access.val.getD (future.val * P.reachability.frame.worlds.val + source.val) false <;>
          cases closed : (Intuit.Rows.header P.reachability.rows future.val).exhausted <;>
          simp only [backward, Bool.false_eq_true, ite_true, ite_false, bind_tc_ok,
            reverse, reachability.Reachability.impl.rows, rows.Rows.impl.prefixes,
            index, closed, hn, spec_ok]
        all_goals
          dsimp only [inv, Prod.fst, Prod.snd]
          refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
          rw [hnv', forall_succ]
          simp_all only [SealedAt, Intuit.Frame.access, Bool.false_eq_true,
            true_implies, false_implies, and_true, and_false, iff_self]
    · have same : future.val = P.reachability.frame.worlds.val := by omega
      have hlt' : ¬future < P.reachability.frame.worlds := hlt
      simp only [hlt', ite_false, spec_ok]
      exact ⟨by omega, by simpa only [Sealed, same] using ht⟩
  · exact ⟨by simp, by simp, by simp⟩

end Intuit.Frontier.Scan

/-- info: 'Intuit.Frontier.Scan.AtomAt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Frontier.Scan.AtomAt

/-- info: 'Intuit.Frontier.Scan.Atoms' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Frontier.Scan.Atoms

/-- info: 'Intuit.Frontier.Scan.atoms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Scan.atoms

/-- info: 'Intuit.Frontier.Scan.SealedAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Scan.SealedAt

/-- info: 'Intuit.Frontier.Scan.Sealed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Scan.Sealed

/-- info: 'Intuit.Frontier.Scan.sealed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Scan.sealed
