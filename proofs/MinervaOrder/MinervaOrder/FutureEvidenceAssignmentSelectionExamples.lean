import MinervaOrder.FutureEvidenceAssignmentSelection
import MinervaOrder.FutureEvidenceCurrentWitness

/-! Empty current support does not collapse coherent choices at later witnesses. -/

namespace MinervaOrder.FutureEvidence.Assignment.Selection.LateWitness

open CategoryTheory FunctorToTypesSlice RestrictedEvidence FreeTransport

def bound (n : Nat) : Assignment late where
  app _ _ _ := n
  coherent _ _ _ _ := rfl

def root : (FutureEvidence.diagram chainValues).Elements := ⟨0, late⟩

def future : (FutureEvidence.diagram chainValues).Elements :=
  ⟨1, (FutureEvidence.diagram chainValues).map (toLast 0) late⟩

def step : root ⟶ future := CategoryOfElements.homMk root future (toLast 0) rfl

def witness : (support chainValues).obj future :=
  ⟨true, by
    change true ∈ ({true} : Finset Bool)
    exact Finset.mem_singleton_self true⟩

theorem no_root_witness (w : (support chainValues).obj root) : False := by
  have member := w.property
  change w.val ∈ late.app (𝟙 0) at member
  rw [late_current] at member
  exact Finset.notMem_empty w.val member

def low : (context chainValues).obj root := ⟨bound 1, zero (bound 1)⟩

def high : (context chainValues).obj root := ⟨bound 1, diagonal (bound 1)⟩

theorem low_future : (((context chainValues).map step low).2.read witness : Fin 2) = 0 := rfl

theorem high_future : (((context chainValues).map step high).2.read witness : Fin 2) = 1 := rfl

theorem same_bound : low.1 = high.1 := rfl

theorem low_ne_high : low ≠ high := by
  intro same
  have equal := congrArg (fun s => (((context chainValues).map step s).2.read witness).val) same
  exact Nat.noConfusion equal

theorem zero_bound_future (s : Selection (bound 0)) :
    ((s.world (toLast 0) rfl).read witness : Fin 1) = 0 :=
  read_zero_bound (s.world (toLast 0) rfl) witness rfl

end MinervaOrder.FutureEvidence.Assignment.Selection.LateWitness

/-- info: 'MinervaOrder.FutureEvidence.Assignment.Selection.LateWitness.bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.Selection.LateWitness.bound

/-- info: 'MinervaOrder.FutureEvidence.Assignment.Selection.LateWitness.root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.Selection.LateWitness.root

/-- info: 'MinervaOrder.FutureEvidence.Assignment.Selection.LateWitness.future' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.Selection.LateWitness.future

/-- info: 'MinervaOrder.FutureEvidence.Assignment.Selection.LateWitness.step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.Selection.LateWitness.step

/-- info: 'MinervaOrder.FutureEvidence.Assignment.Selection.LateWitness.witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.Selection.LateWitness.witness

/-- info: 'MinervaOrder.FutureEvidence.Assignment.Selection.LateWitness.no_root_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.Selection.LateWitness.no_root_witness

/-- info: 'MinervaOrder.FutureEvidence.Assignment.Selection.LateWitness.low' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.Selection.LateWitness.low

/-- info: 'MinervaOrder.FutureEvidence.Assignment.Selection.LateWitness.high' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.Selection.LateWitness.high

/-- info: 'MinervaOrder.FutureEvidence.Assignment.Selection.LateWitness.low_future' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.Selection.LateWitness.low_future

/-- info: 'MinervaOrder.FutureEvidence.Assignment.Selection.LateWitness.high_future' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.Selection.LateWitness.high_future

/-- info: 'MinervaOrder.FutureEvidence.Assignment.Selection.LateWitness.same_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.Selection.LateWitness.same_bound

/-- info: 'MinervaOrder.FutureEvidence.Assignment.Selection.LateWitness.low_ne_high' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.Selection.LateWitness.low_ne_high

/-- info: 'MinervaOrder.FutureEvidence.Assignment.Selection.LateWitness.zero_bound_future' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.Selection.LateWitness.zero_bound_future
