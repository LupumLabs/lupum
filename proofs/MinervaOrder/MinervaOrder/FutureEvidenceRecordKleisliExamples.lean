import MinervaOrder.FutureEvidenceRecordKleisli
import MinervaOrder.FutureEvidenceControlledGraphExamples

/-! A late outer witness produces two successful records and two distinct stops. -/

namespace MinervaOrder.FutureEvidence.RecordControl.KleisliExamples

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement Assignment FreeTransport
  DependentExtension

abbrev inputs : Fin 2 ⥤ Type := (Functor.const (Fin 2)).obj PUnit

def producer : inputs ⟶ FutureEvidence.diagram Examples.records where
  app c := ↾fun _ => Examples.lateRecords.restrict (homOfLE (Fin.zero_le c))
  naturality _ _ _ := rfl

def lateInput : Behavior inputs 0 where
  app {d} _ := if d = 1 then {PUnit.unit} else ∅
  transport := by
    intro d e f g a member
    by_cases hd : d = 1
    · subst hd
      have he : e = 1 := le_antisymm (Fin.le_last e) (leOfHom g)
      subst he
      exact member
    · rw [if_neg hd] at member
      exact absurd member (Finset.notMem_empty a)

theorem input_current_empty : lateInput.app (𝟙 0) = ∅ := rfl

theorem input_future_member : PUnit.unit ∈ lateInput.app (toLast 0) :=
  Finset.mem_singleton_self _

theorem producer_success (mode : Bool) :
    Sum.inl (7, mode) ∈ (producer.app 1 PUnit.unit).app (𝟙 1) :=
  (Examples.success mode).property

theorem producer_stop (kind : Bool) :
    Sum.inr kind ∈ (producer.app 1 PUnit.unit).app (𝟙 1) :=
  (Examples.stopped kind).property

theorem producer_not_pure (r : Examples.records.obj 1) :
    producer.app 1 PUnit.unit ≠ Behavior.pure r := by
  intro same
  have success := producer_success false
  have stop := producer_stop false
  rw [same] at success stop
  change Sum.inl (7, false) ∈ ({Examples.records.map (𝟙 1) r} : Finset _) at success
  change Sum.inr false ∈ ({Examples.records.map (𝟙 1) r} : Finset _) at stop
  have impossible := (Finset.mem_singleton.mp success).trans (Finset.mem_singleton.mp stop).symm
  cases impossible

theorem producer_output : (Safety.kleisli producer).app 0 lateInput = Examples.lateRecords := by
  classical
  letI : DecidableEq ((Nat × Bool) ⊕ Bool) := Classical.decEq _
  apply Behavior.ext
  intro d f
  rw [Safety.kleisli_component]
  change ((if d = 1 then {PUnit.unit} else ∅) : Finset (inputs.obj d)).biUnion
    (fun a => (producer.app d a).app (𝟙 d)) = Examples.lateRecords.app f
  by_cases hd : d = 1
  · subst hd
    simp only [ite_true]
    exact Finset.singleton_biUnion
  · simp only [if_neg hd, Finset.biUnion_empty]
    exact (if_neg hd).symm

private def mode : ((Nat × Bool) ⊕ Bool) → Nat
  | .inl (_, b) => b.toNat
  | .inr _ => 0

noncomputable def modes : Assignment ((Safety.kleisli producer).app 0 lateInput) where
  app _ r _ := mode r
  coherent _ _ _ _ := rfl

noncomputable def controls : Control Examples.readout ((Safety.kleisli producer).app 0 lateInput) :=
  ⟨{ values := modes
     bounded _ r _ := by
       rcases r with ⟨n, b⟩ | b
       · change b.toNat ≤ 1
         cases b <;> decide
       · exact Nat.le_refl 0 }, Selection.diagonal modes⟩

noncomputable def root : (totalFunctor (kleisliContext producer Examples.readout)).Elements :=
  ⟨0, ⟨lateInput, controls⟩⟩

theorem no_root_record (r : (kleisliRecord producer Examples.readout).obj root) : False := by
  have member := (congrArg (fun R => r.1.val ∈ R.app (𝟙 0)) producer_output).mp r.1.property
  exact Finset.notMem_empty _ member

noncomputable def future : (totalFunctor (kleisliContext producer Examples.readout)).Elements :=
  ⟨1, (totalFunctor (kleisliContext producer Examples.readout)).map (toLast 0) root.2⟩

noncomputable def step : root ⟶ future := CategoryOfElements.homMk _ _ (toLast 0) rfl

private noncomputable def mappedFuture : (totalFunctor (context Examples.readout)).Elements :=
  (CategoryOfElements.map (KleisliRefinement.lift producer (context Examples.readout))).obj future

noncomputable def success (b : Bool) :
    (MembershipTransport.generators (context Examples.readout)).obj mappedFuture :=
  ⟨Sum.inl (7, b), by
    classical
    letI : DecidableEq ((Nat × Bool) ⊕ Bool) := Classical.decEq _
    change Sum.inl (7, b) ∈
      ((Safety.kleisli producer).app 1 (lateInput.restrict (toLast 0))).app (𝟙 1)
    apply (congrArg (fun S => Sum.inl (7, b) ∈ S)
      (Safety.kleisli_component producer (lateInput.restrict (toLast 0)) (𝟙 1))).mpr
    exact Finset.mem_biUnion.mpr ⟨PUnit.unit, Finset.mem_singleton_self _, producer_success b⟩⟩

noncomputable def stopped (kind : Bool) :
    (MembershipTransport.generators (context Examples.readout)).obj mappedFuture :=
  ⟨Sum.inr kind, by
    classical
    letI : DecidableEq ((Nat × Bool) ⊕ Bool) := Classical.decEq _
    change Sum.inr kind ∈
      ((Safety.kleisli producer).app 1 (lateInput.restrict (toLast 0))).app (𝟙 1)
    apply (congrArg (fun S => Sum.inr kind ∈ S)
      (Safety.kleisli_component producer (lateInput.restrict (toLast 0)) (𝟙 1))).mpr
    exact Finset.mem_biUnion.mpr ⟨PUnit.unit, Finset.mem_singleton_self _, producer_stop kind⟩⟩

noncomputable def filled (b : Bool) : (kleisliRecord producer Examples.readout).obj future :=
  ⟨success b, fun _ => ⟨false⟩⟩

noncomputable def stoppedRecord (kind : Bool) : (kleisliRecord producer Examples.readout).obj future :=
  RecordControl.stoppedRecord Examples.readout mappedFuture (stopped kind) rfl

theorem false_mode_length : lookup (lengths Examples.readout mappedFuture.2.2) (success false) = 7 := rfl

theorem true_mode_length : lookup (lengths Examples.readout mappedFuture.2.2) (success true) = 8 := rfl

theorem distinct_stops : stoppedRecord false ≠ stoppedRecord true := by
  intro same
  have impossible := congrArg (fun r => r.1.val) same
  cases impossible

noncomputable def extended : KleisliGraph producer Examples.readout root :=
  (extend (kleisliMotive producer Examples.readout)
    (kleisliBody producer Examples.readout (fillBody Examples.readout Examples.entry))).app root PUnit.unit

private theorem extension_witness
    (w : (MembershipTransport.generators (context Examples.readout)).obj mappedFuture) :
    (fill Examples.readout Examples.entry).app mappedFuture w ∈ extended.app step := by
  classical
  change _ ∈ ((extend (kleisliMotive producer Examples.readout)
    (kleisliBody producer Examples.readout (fillBody Examples.readout Examples.entry))).app root PUnit.unit).app step
  rw [kleisliBody_extend_future]
  let r := (fill Examples.readout Examples.entry).app mappedFuture w
  refine Finset.mem_biUnion.mpr ⟨Behavior.pure r, ?_, ?_⟩
  · exact (mem_fill_evidence_iff Examples.readout Examples.entry mappedFuture _).mpr ⟨w, rfl⟩
  · change r ∈ ({(record Examples.readout).map (𝟙 mappedFuture) r} : Finset _)
    rw [(record Examples.readout).map_id_apply]
    exact Finset.mem_singleton_self r

theorem extension_success (b : Bool) : filled b ∈ extended.app step :=
  extension_witness (success b)

theorem extension_stop (kind : Bool) : stoppedRecord kind ∈ extended.app step := by
  have member := extension_witness (stopped kind)
  have same : (fill Examples.readout Examples.entry).app mappedFuture (stopped kind) =
      stoppedRecord kind :=
    Sigma.ext rfl (heq_of_eq (stop_payload_unique Examples.readout mappedFuture (stopped kind) rfl _ _))
  exact same ▸ member

theorem target_success (b : Bool) :
    (complement Examples.readout).app mappedFuture (filled b) ∈
      ((kleisliTargetMap producer Examples.readout).map.f.app root extended).app step := by
  classical
  exact Finset.mem_image.mpr ⟨filled b, extension_success b, rfl⟩

theorem target_payload (b : Bool)
    (i : Fin (lookup (lengths Examples.readout mappedFuture.2.2) (success b))) :
    (((complement Examples.readout).app mappedFuture (filled b)).2 i).down = true := rfl

theorem target_stop (kind : Bool) : stoppedRecord kind ∈
    ((kleisliTargetMap producer Examples.readout).map.f.app root extended).app step := by
  classical
  exact Finset.mem_image.mpr ⟨stoppedRecord kind, extension_stop kind,
    complement_stop Examples.readout mappedFuture _ rfl⟩

end MinervaOrder.FutureEvidence.RecordControl.KleisliExamples

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.KleisliExamples.inputs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.KleisliExamples.inputs

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.KleisliExamples.producer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.KleisliExamples.producer

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.KleisliExamples.lateInput' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.KleisliExamples.lateInput

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.KleisliExamples.input_current_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.KleisliExamples.input_current_empty

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.KleisliExamples.input_future_member' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.KleisliExamples.input_future_member

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.KleisliExamples.producer_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.KleisliExamples.producer_success

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.KleisliExamples.producer_stop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.KleisliExamples.producer_stop

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.KleisliExamples.producer_not_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.KleisliExamples.producer_not_pure

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.KleisliExamples.producer_output' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.KleisliExamples.producer_output

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.KleisliExamples.modes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.KleisliExamples.modes

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.KleisliExamples.controls' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.KleisliExamples.controls

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.KleisliExamples.root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.KleisliExamples.root

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.KleisliExamples.no_root_record' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.KleisliExamples.no_root_record

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.KleisliExamples.future' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.KleisliExamples.future

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.KleisliExamples.step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.KleisliExamples.step

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.KleisliExamples.success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.KleisliExamples.success

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.KleisliExamples.stopped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.KleisliExamples.stopped

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.KleisliExamples.filled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.KleisliExamples.filled

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.KleisliExamples.stoppedRecord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.KleisliExamples.stoppedRecord

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.KleisliExamples.false_mode_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.KleisliExamples.false_mode_length

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.KleisliExamples.true_mode_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.KleisliExamples.true_mode_length

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.KleisliExamples.distinct_stops' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.KleisliExamples.distinct_stops

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.KleisliExamples.extended' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.KleisliExamples.extended

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.KleisliExamples.extension_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.KleisliExamples.extension_success

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.KleisliExamples.extension_stop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.KleisliExamples.extension_stop

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.KleisliExamples.target_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.KleisliExamples.target_success

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.KleisliExamples.target_payload' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.KleisliExamples.target_payload

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.KleisliExamples.target_stop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.KleisliExamples.target_stop
