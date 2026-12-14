import Lupum.Order.LegalMerge
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset

/-!
# Necessary rank inequalities for legal mergers

, H2. Each tag counts a largest affordable subset of the requested
tests incident to it. Any feasible assignment gives the simultaneous lower
bounds on these ranks needed to pay for the requested tests.
-/

namespace Lupum.Order.LegalMerge.Table

variable {V E : Type} {X : V → Type} (T : Table V E X)

/-- Maximum size of one affordable choice at a tag. Nonincident tests
contribute nothing, regardless of their padded vote entries. -/
noncomputable def localRank (v : V) (n : ℕ) (F : Finset E) : ℕ := by
  classical
  exact (F.powerset.filter fun s =>
    (∀ e ∈ s, v ∈ T.roster e) ∧ T.projectionSize v s ≤ n).sup Finset.card

theorem card_le_localRank {v : V} {n : ℕ} {s F : Finset E} (sub : s ⊆ F)
    (incident : ∀ e ∈ s, v ∈ T.roster e) (fits : T.projectionSize v s ≤ n) :
    s.card ≤ T.localRank v n F := by
  classical
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr sub, incident, fits⟩)

variable [Fintype E] [Fintype V] [∀ v, Finite (X v)] [∀ v, Nonempty (X v)]

/-- Every test subset satisfies the counting inequality at every feasible
budget. The five-test example shows that the converse can fail. -/
theorem count_of_feasible {m : V → ℕ} (ok : T.Feasible m) (F : Finset E) :
    F.card ≤ ∑ v, T.localRank v (m v) F := by
  classical
  obtain ⟨a, mem, fits⟩ := (T.feasible_iff_assignment m).mp ok
  rw [Finset.card_eq_sum_card_fiberwise (f := a) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_le_sum fun v _ =>
    T.card_le_localRank (Finset.filter_subset _ _) ?_ (le_trans (T.projectionSize_mono v ?_) (fits v))
  · intro e he
    exact (Finset.mem_filter.mp he).2 ▸ mem e
  · intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, (Finset.mem_filter.mp he).2⟩

end Lupum.Order.LegalMerge.Table

/-- info: 'Lupum.Order.LegalMerge.Table.card_le_localRank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.LegalMerge.Table.card_le_localRank

/-- info: 'Lupum.Order.LegalMerge.Table.count_of_feasible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.LegalMerge.Table.count_of_feasible
