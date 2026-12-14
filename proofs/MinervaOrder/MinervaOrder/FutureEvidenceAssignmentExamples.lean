import MinervaOrder.FutureEvidenceAssignment
import MinervaOrder.FutureEvidenceCurrentWitness

/-! An assignment created before its witness still determines the later record's length. -/

namespace MinervaOrder.FutureEvidence.Assignment.LateWitness

open CategoryTheory FunctorToTypesSlice RestrictedEvidence FreeTransport

def lengths : Assignment late where
  app _ a _ := TwoWorlds.size a
  coherent _ _ _ _ := rfl

def root : (totalFunctor (assign chainValues)).Elements := ⟨0, ⟨late, lengths⟩⟩

def future : (totalFunctor (assign chainValues)).Elements :=
  ⟨1, (totalFunctor (assign chainValues)).map (toLast 0) root.2⟩

def step : root ⟶ future := CategoryOfElements.homMk root future (toLast 0) rfl

def witness : (MembershipTransport.generators (assign chainValues)).obj future :=
  ⟨true, by
    change true ∈ ({true} : Finset Bool)
    exact Finset.mem_singleton_self true⟩

theorem no_root_witness (w : (MembershipTransport.generators (assign chainValues)).obj root) :
    False := by
  have member := w.property
  change w.val ∈ late.app (𝟙 0) at member
  rw [late_current] at member
  exact Finset.notMem_empty w.val member

theorem lookup_future : lookup future.2.2 witness = 2 := rfl

def filled : (record chainValues).obj future :=
  (fill chainValues TwoWorlds.entry).app future witness

theorem filled_entry (i : Fin (lookup future.2.2 witness)) : filled.2 i = true := rfl

theorem root_evidence_empty :
    (DependentExtension.evidence (motive chainValues)
      (fillBody chainValues TwoWorlds.entry)).app root = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro R member
  obtain ⟨w, _⟩ := (mem_fill_evidence_iff chainValues TwoWorlds.entry root R).mp member
  exact no_root_witness w

theorem future_evidence_member :
    Behavior.pure (B := record chainValues) filled ∈
      (DependentExtension.evidence (motive chainValues)
        (fillBody chainValues TwoWorlds.entry)).app future :=
  (mem_fill_evidence_iff chainValues TwoWorlds.entry future _).mpr ⟨witness, rfl⟩

/-- The root's full evidence tail already includes the later selected record. -/
theorem root_tail_member :
    Behavior.pure (B := record chainValues) filled ∈
      ((classify (DependentExtension.evidence (motive chainValues)
        (fillBody chainValues TwoWorlds.entry))).app root PUnit.unit).app step :=
  future_evidence_member

theorem root_extension_member :
    filled ∈ ((extend chainValues (fillBody chainValues TwoWorlds.entry)).app root
      PUnit.unit).app step := by
  classical
  refine Finset.mem_biUnion.mpr ⟨_, root_tail_member, ?_⟩
  change filled ∈ ({(record chainValues).map (𝟙 future) filled} : Finset _)
  rw [(record chainValues).map_id_apply]
  exact Finset.mem_singleton_self filled

end MinervaOrder.FutureEvidence.Assignment.LateWitness

/-- info: 'MinervaOrder.FutureEvidence.Assignment.LateWitness.lengths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.LateWitness.lengths

/-- info: 'MinervaOrder.FutureEvidence.Assignment.LateWitness.root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.LateWitness.root

/-- info: 'MinervaOrder.FutureEvidence.Assignment.LateWitness.future' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.LateWitness.future

/-- info: 'MinervaOrder.FutureEvidence.Assignment.LateWitness.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.LateWitness.step

/-- info: 'MinervaOrder.FutureEvidence.Assignment.LateWitness.witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.LateWitness.witness

/-- info: 'MinervaOrder.FutureEvidence.Assignment.LateWitness.no_root_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.LateWitness.no_root_witness

/-- info: 'MinervaOrder.FutureEvidence.Assignment.LateWitness.lookup_future' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.LateWitness.lookup_future

/-- info: 'MinervaOrder.FutureEvidence.Assignment.LateWitness.filled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.LateWitness.filled

/-- info: 'MinervaOrder.FutureEvidence.Assignment.LateWitness.filled_entry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.LateWitness.filled_entry

/-- info: 'MinervaOrder.FutureEvidence.Assignment.LateWitness.root_evidence_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.LateWitness.root_evidence_empty

/-- info: 'MinervaOrder.FutureEvidence.Assignment.LateWitness.future_evidence_member' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.LateWitness.future_evidence_member

/-- info: 'MinervaOrder.FutureEvidence.Assignment.LateWitness.root_tail_member' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.LateWitness.root_tail_member

/-- info: 'MinervaOrder.FutureEvidence.Assignment.LateWitness.root_extension_member' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.LateWitness.root_extension_member
