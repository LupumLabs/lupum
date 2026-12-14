import Minerva.Experiments.FutureEvidence.FutureEvidenceQuotientRows

namespace MinervaOrder.FutureEvidence.Coalescence.Examples

open CategoryTheory ThresholdRegions

def unitSort : Descriptor Unit where
  merge _ _ := 0
  valid := by simp [Valid]

def mergingPair : Descriptor Bool where
  merge i j := if i = j then 0 else 1
  valid := by decide

def family : Projection unitSort mergingPair where
  label _ := false
  respects _ _ := by simp [mergingPair, unitSort]

def source : Code Unit (∅ : Finset Nat) ∅ where
  birth := ∅
  after := Finset.Subset.refl _
  supported := Finset.Subset.refl _
  label := ()
  guard := Table.constant ∅ 0

theorem mergingPair_admitted : admit mergingPair.merge = some mergingPair :=
  (admit_some_iff _ _).mpr rfl

theorem family_admitted : Projection.admit unitSort mergingPair family.label = some family :=
  (Projection.admit_some_iff _ _ _ _).mpr rfl

theorem distinct_at_root : mergingPair.label 0 false ≠ mergingPair.label 0 true := by
  rw [ne_eq, Descriptor.label_eq_iff]
  simp [mergingPair]

theorem merge_after_birth (w : Finset Nat) :
    mergingPair.label w.card false = mergingPair.label w.card true ↔ w.Nonempty := by
  rw [Descriptor.label_eq_iff]
  change ((1 : Nat) : ℕ∞) ≤ w.card ↔ w.Nonempty
  rw [ENat.coe_le_coe, ← Finset.card_pos]
  omega

theorem selected_active (w : Finset Nat) :
    (compileRow family true source).code.active.Holds w ↔ w.Nonempty := by
  change (source.select family true).active.Holds w ↔ w.Nonempty
  rw [Code.select_active, Code.holds_active]
  simp only [source, Table.Holds, Table.constant, zero_le, Finset.empty_subset, and_self, true_and]
  change ((1 : Nat) : ℕ∞) ≤ w.card ↔ w.Nonempty
  rw [ENat.coe_le_coe, ← Finset.card_pos]
  omega

theorem selected_root_empty :
    IsEmpty (family.fibres.obj (queryRoot family true (∅ : Finset Nat))) := by
  refine ⟨fun value => ?_⟩
  have actual := value.property
  have projected : family.map 0 value.val = mergingPair.label 0 false := by
    exact Quotient.inductionOn value.val (fun _ => rfl)
  exact distinct_at_root (projected.symm.trans actual)

theorem selected_realizes_graph :
    rowDenote (selectRows family true [source]) =
      (graphRows ((denote unitSort [source]).map family.graphMap)).app
        (d := queryRoot family true ∅) (𝟙 ∅) := selectRows_realizes family true [source]

end MinervaOrder.FutureEvidence.Coalescence.Examples

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.Examples.mergingPair_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.Examples.mergingPair_admitted

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.Examples.family_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.Examples.family_admitted

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.Examples.distinct_at_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.Examples.distinct_at_root

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.Examples.merge_after_birth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.Examples.merge_after_birth

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.Examples.selected_active' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.Examples.selected_active

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.Examples.selected_root_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.Examples.selected_root_empty

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.Examples.selected_realizes_graph' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.Examples.selected_realizes_graph

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.Examples.unitSort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.Examples.unitSort

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.Examples.mergingPair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.Examples.mergingPair

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.Examples.family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.Examples.family

/-- info: 'MinervaOrder.FutureEvidence.Coalescence.Examples.source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Coalescence.Examples.source
