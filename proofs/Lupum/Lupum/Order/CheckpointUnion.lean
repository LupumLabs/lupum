import Lupum.Order.CheckpointCuts
import Lupum.Order.CheckpointPrice
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Sharing paid owners across exceptional cut sets

The guarantee needs a local minimum for each scenario. Only its price and
its owners cross this boundary. The local optimization method is immaterial.
-/

namespace Lupum.Order.Checkpoint

open Finset

variable {α ι : Type} [LinearOrder α]

/-- Project whole owners before forgetting which cone supplied a veto. -/
def selectedRoots (roots : ι → Finset (α × α)) (S : Finset ι) (s t : α) : Prop :=
  ∃ a ∈ S, (s,t) ∈ roots a

def BlocksScenario (O : α → Prop) (roots : ι → Finset (α × α)) (x y : α)
    (b : ℕ) (S : Finset ι) (P : Finset α) : Prop :=
  ∀ D, Scenario O (selectedRoots roots S) x y P D → b < P.card + D.card + 1

def scenarios (E : Finset α) (b : ℕ) : Finset (Finset α) :=
  E.powerset.filter fun P => P.card < b

variable {O : α → Prop} {roots : ι → Finset (α × α)} {x y : α} {b : ℕ}
  {E : Finset α} {A S T : Finset ι} {P : Finset α}

theorem BlocksScenario.mono (blocked : BlocksScenario O roots x y b S P) (sub : S ⊆ T) :
    BlocksScenario O roots x y b T P := by
  intro D h
  refine blocked D ⟨h.exceptional, h.ordinary, ?_⟩
  rintro s t ⟨a, mem, root⟩
  exact h.hit ⟨a, sub mem, root⟩

/-- A superset of the exceptional sites also suffices. -/
theorem refuses_iff_blocks (lt : x < y) (start : O x) (finish : O y)
    (cover : ∀ v, x < v → v < y → ¬ O v → v ∈ E)
    (valid : ∀ ⦃s t⦄, selectedRoots roots S s t → x ≤ s ∧ s < t ∧ t ≤ y) :
    Refuses (avoids O (selectedRoots roots S)) x y b ↔
      ∀ P ∈ scenarios E b, BlocksScenario O roots x y b S P := by
  rw [refuses_iff_scenarios lt start finish valid]
  refine ⟨fun h P _ => h P, ?_⟩
  intro all P D h
  by_cases small : P.card < b
  · have sub : P ⊆ E := by
      intro v hv
      obtain ⟨lo, hi, exc⟩ := h.exceptional v hv
      exact cover v lo hi exc
    exact all P (mem_filter.mpr ⟨mem_powerset.mpr sub, small⟩) D h
  · omega

variable [DecidableEq ι]

private theorem union_cost (w : ι → ℕ) (pick : Finset α → Finset ι)
    (ps : Finset (Finset α)) (cap : ℕ) (bound : ∀ P ∈ ps, ∑ a ∈ pick P, w a ≤ cap) :
    ∑ a ∈ ps.biUnion pick, w a ≤ ps.card * cap := by
  induction ps using Finset.induction_on with
  | empty => simp
  | @insert P ps fresh ih =>
    rw [biUnion_insert, card_insert_of_notMem fresh, Nat.succ_mul]
    have one := bound P (mem_insert_self ..)
    have rest := ih (fun Q h => bound Q (mem_insert_of_mem h))
    have := sum_union_inter (s₁ := pick P) (s₂ := ps.biUnion pick) (f := w)
    omega

/-- The union refuses, pays each owner once and costs at most the scenario
count times a verified lower bound on every global competitor. -/
theorem scenario_union (w : ι → ℕ) (pick : Finset α → Finset ι)
    (lt : x < y) (start : O x) (finish : O y)
    (cover : ∀ v, x < v → v < y → ¬ O v → v ∈ E)
    (valid : ∀ ⦃s t⦄, selectedRoots roots A s t → x ≤ s ∧ s < t ∧ t ≤ y)
    (listed : ∀ P ∈ scenarios E b, pick P ⊆ A)
    (blocked : ∀ P ∈ scenarios E b, BlocksScenario O roots x y b (pick P) P)
    (least : ∀ P ∈ scenarios E b, ∀ T ⊆ A, BlocksScenario O roots x y b T P →
      ∑ a ∈ pick P, w a ≤ ∑ a ∈ T, w a) :
    let ps := scenarios E b
    let U := ps.biUnion pick
    let L := ps.sup fun P => ∑ a ∈ pick P, w a
    U ⊆ A ∧ Refuses (avoids O (selectedRoots roots U)) x y b ∧
      (∑ a ∈ U, w a) ≤ ps.card * L ∧ ps.card ≤ 2 ^ E.card ∧
      ∀ T ⊆ A, Refuses (avoids O (selectedRoots roots T)) x y b → L ≤ ∑ a ∈ T, w a := by
  intro ps U L
  have law (T : Finset ι) (sub : T ⊆ A) :=
    refuses_iff_blocks (roots := roots) (S := T) (b := b) lt start finish cover
      (by rintro s t ⟨a, ha, root⟩; exact valid ⟨a, sub ha, root⟩)
  have sub : U ⊆ A := biUnion_subset.mpr listed
  refine ⟨sub, (law U sub).mpr ?_, union_cost w pick ps L (fun _ h => le_sup (f := fun P => ∑ a ∈ pick P, w a) h),
    (card_filter_le ..).trans_eq (card_powerset E), ?_⟩
  · exact fun P h => (blocked P h).mono (subset_biUnion_of_mem pick h)
  · intro T sub noPlan
    exact Finset.sup_le fun P h => least P h T sub ((law T sub).mp noPlan P h)

end Lupum.Order.Checkpoint

/-- info: 'Lupum.Order.Checkpoint.selectedRoots' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.selectedRoots

/-- info: 'Lupum.Order.Checkpoint.BlocksScenario' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.BlocksScenario

/-- info: 'Lupum.Order.Checkpoint.scenarios' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.scenarios

/-- info: 'Lupum.Order.Checkpoint.BlocksScenario.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.BlocksScenario.mono

/-- info: 'Lupum.Order.Checkpoint.refuses_iff_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.refuses_iff_blocks

/-- info: 'Lupum.Order.Checkpoint.scenario_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.scenario_union
