import Lupum.Order.CheckpointCertificate
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Price lower bounds for checkpoint refusals

A branch owes a lower bound on additional spending. It can close early
if the target has been paid or a plan survives even buying every remaining
owner. Otherwise both choices for the same owner must be covered.
-/

namespace Lupum.Order.Checkpoint

variable {α ι : Type} [LinearOrder α] [DecidableEq ι]

/-- Indices are the undecided owners, previously bought owners and unpaid target. -/
inductive PriceBound (F : ι → α → α → Prop) (w : ι → ℕ) (x y : α) (b : ℕ) :
    Finset ι → Finset ι → ℕ → Prop where
  | paid {A S} : PriceBound F w x y b A S 0
  | survives {A S c k} (len : k ≤ b) (plan : Path (joint F (A ∪ S)) x y k) :
      PriceBound F w x y b A S c
  | split {A S c a} (fresh : a ∉ A)
      (skip : PriceBound F w x y b A S c)
      (take : PriceBound F w x y b A (insert a S) (c - w a)) :
      PriceBound F w x y b (insert a A) S c

variable {F : ι → α → α → Prop} {w : ι → ℕ} {x y : α} {b c : ℕ} {A S T : Finset ι}

theorem PriceBound.lower (proof : PriceBound F w x y b A S c) (sub : T ⊆ A)
    (noPlan : Refuses (joint F (T ∪ S)) x y b) : c ≤ ∑ a ∈ T, w a := by
  induction proof generalizing T with
  | paid => exact Nat.zero_le _
  | survives len plan =>
    exact (noPlan _ len (plan.mono fun _ _ _ edge a ha =>
      edge a (Finset.union_subset_union sub Finset.Subset.rfl ha))).elim
  | @split A S c a fresh _ _ skip take =>
    by_cases ha : a ∈ T
    · have rest : T.erase a ⊆ A := by
        intro i hi
        exact (Finset.mem_insert.mp (sub (Finset.mem_erase.mp hi).2)).resolve_left
          (Finset.mem_erase.mp hi).1
      have bound := take rest (by
        rw [Finset.union_insert, ← Finset.insert_union, Finset.insert_erase ha]
        exact noPlan)
      rw [← Finset.add_sum_erase _ w ha]
      omega
    · exact skip (fun i hi => (Finset.mem_insert.mp (sub hi)).resolve_left
        (fun eq => ha (eq ▸ hi))) noPlan

/-- The proof system is complete even when there is no refusing subset. -/
theorem priceBound_iff :
    PriceBound F w x y b A S c ↔
      ∀ T ⊆ A, Refuses (joint F (T ∪ S)) x y b → c ≤ ∑ a ∈ T, w a := by
  refine ⟨fun proof _ => proof.lower, ?_⟩
  induction A using Finset.induction_on generalizing S c with
  | empty =>
    intro lower
    by_cases h : Refuses (joint F (∅ ∪ S)) x y b
    · have zero : c = 0 := Nat.eq_zero_of_le_zero (by simpa using lower ∅ Finset.Subset.rfl h)
      exact zero.symm ▸ .paid
    · unfold Refuses at h
      push Not at h
      obtain ⟨k, len, plan⟩ := h
      exact .survives len plan
  | @insert a A fresh ih =>
    intro lower
    refine .split fresh (ih fun T sub => lower T (sub.trans (Finset.subset_insert ..))) ?_
    apply ih
    intro T sub noPlan
    have bound := lower (insert a T) (Finset.insert_subset_insert a sub) (by
      rw [Finset.insert_union, ← Finset.union_insert]
      exact noPlan)
    rw [Finset.sum_insert (fun mem => fresh (sub mem))] at bound
    omega

/-- Every competitor can choose new cuts and can buy only listed owners. -/
def Cheapest (F : ι → α → α → Prop) (w : ι → ℕ) (x y : α) (b : ℕ) (A S : Finset ι) : Prop :=
  S ⊆ A ∧ Refuses (joint F S) x y b ∧
    ∀ T ⊆ A, Refuses (joint F T) x y b → ∑ a ∈ S, w a ≤ ∑ a ∈ T, w a

/-- A potential attains the price. The branch proof excludes every cheaper refusal. -/
theorem cheapest_iff :
    Cheapest F w x y b A S ↔ S ⊆ A ∧
      (∃ d, d x = 0 ∧ d y = b + 1 ∧ Compatible (joint F S) d) ∧
      PriceBound F w x y b A ∅ (∑ a ∈ S, w a) := by
  simp only [Cheapest, priceBound_iff, Finset.union_empty, refuses_iff_potential]

end Lupum.Order.Checkpoint

/-- info: 'Lupum.Order.Checkpoint.PriceBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.PriceBound

/-- info: 'Lupum.Order.Checkpoint.PriceBound.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.PriceBound.lower

/-- info: 'Lupum.Order.Checkpoint.priceBound_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.priceBound_iff

/-- info: 'Lupum.Order.Checkpoint.Cheapest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.Cheapest

/-- info: 'Lupum.Order.Checkpoint.cheapest_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.cheapest_iff
