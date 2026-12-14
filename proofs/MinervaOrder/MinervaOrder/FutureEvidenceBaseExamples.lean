import MinervaOrder.FutureEvidenceExtensionBase
import MinervaOrder.FutureEvidenceControlledGraphExamples

/-! Fresh filling extensions agree under a noninjective map, including late modes and stops. -/

namespace MinervaOrder.FutureEvidence.RecordControl.BaseExamples

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement Assignment FreeTransport
  DependentExtension

abbrev names : Fin 2 ⥤ Type := (Functor.const (Fin 2)).obj Bool
abbrev erased : Fin 2 ⥤ Type := (Functor.const (Fin 2)).obj PUnit

def erase : names ⟶ erased where
  app _ := ↾fun _ => PUnit.unit
  naturality _ _ _ := rfl

theorem erase_noninjective (c : Fin 2) : ¬ Function.Injective (erase.app c) := by
  intro injective
  have same := injective (show erase.app c false = erase.app c true from rfl)
  cases same

abbrev records : erased.Elements ⥤ Type := CategoryOfElements.π erased ⋙ Examples.records

def readout : Readout records := Functor.whiskerLeft (CategoryOfElements.π erased) Examples.readout

private def origin : names.Elements := ⟨0, true⟩
private def endpoint : names.Elements := ⟨1, true⟩

def late : Behavior (reindex erase records) origin :=
  Examples.lateRecords.precompose (c := origin) (CategoryOfElements.π names)

def controls : Control (baseReadout erase readout) late :=
  ⟨{ values := Examples.controls.1.values.precompose (c := origin) (CategoryOfElements.π names)
     bounded f a member := Examples.controls.1.bounded f.val a member },
   { values := Examples.controls.2.values.precompose (c := origin) (CategoryOfElements.π names)
     bounded f a member := Examples.controls.2.bounded f.val a member }⟩

def root : (totalFunctor (context (baseReadout erase readout))).Elements :=
  ⟨origin, ⟨late, controls⟩⟩

private def later : origin ⟶ endpoint :=
  CategoryOfElements.homMk _ _ (toLast 0) rfl

def future : (totalFunctor (context (baseReadout erase readout))).Elements :=
  ⟨endpoint, (totalFunctor (context (baseReadout erase readout))).map later root.2⟩

def step : root ⟶ future := CategoryOfElements.homMk root future later rfl

def success (mode : Bool) : (MembershipTransport.generators (context (baseReadout erase readout))).obj future :=
  ⟨.inl (7, mode), (Examples.success mode).property⟩

def stopped (kind : Bool) : (MembershipTransport.generators (context (baseReadout erase readout))).obj future :=
  ⟨.inr kind, (Examples.stopped kind).property⟩

theorem root_empty (r : (record (baseReadout erase readout)).obj root) : False :=
  Finset.notMem_empty _ r.1.property

theorem base_false_length : lookup (lengths readout (extendControl erase readout future.2.2))
    (baseWitness erase (success false)) = 7 :=
  length_baseWitness erase readout future.2.2 (success false)

theorem base_true_length : lookup (lengths readout (extendControl erase readout future.2.2))
    (baseWitness erase (success true)) = 8 :=
  length_baseWitness erase readout future.2.2 (success true)

theorem base_distinct_stops : baseWitness erase (stopped false) ≠ baseWitness erase (stopped true) := by
  intro same
  have values := congrArg Subtype.val same
  cases values

def baseEntry : records ⟶ bits erased.Elements where
  app _ := ↾fun _ => ⟨false⟩
  naturality _ _ _ := rfl

def entry : reindex erase records ⟶ bits names.Elements :=
  Functor.whiskerLeft (CategoryOfElements.map erase) baseEntry

noncomputable def extended : Graph (baseReadout erase readout) root :=
  (extend (motive (baseReadout erase readout)) (fillBody (baseReadout erase readout) entry)).app root PUnit.unit

def filled (mode : Bool) : (record (baseReadout erase readout)).obj future :=
  ⟨success mode, fun _ => ⟨false⟩⟩

theorem extension_witness
    (w : (MembershipTransport.generators (context (baseReadout erase readout))).obj future) :
    (fill (baseReadout erase readout) entry).app future w ∈ extended.app step := by
  classical
  let r := (fill (baseReadout erase readout) entry).app future w
  refine Finset.mem_biUnion.mpr ⟨Behavior.pure r, ?_, ?_⟩
  · exact (mem_fill_evidence_iff (baseReadout erase readout) entry future _).mpr ⟨w, rfl⟩
  · change r ∈ ({(record (baseReadout erase readout)).map (𝟙 future) r} : Finset _)
    rw [(record (baseReadout erase readout)).map_id_apply]
    exact Finset.mem_singleton_self _

theorem extension_late (mode : Bool) : filled mode ∈ extended.app step :=
  extension_witness (success mode)

theorem base_extension_late (mode : Bool) :
    (recordBaseIso erase readout).hom.app future (filled mode) ∈
      (graphBase erase readout root extended).app ((baseValues erase readout).map step) := by
  classical
  rw [graphBase_future]
  exact Finset.mem_image.mpr ⟨filled mode, extension_late mode, rfl⟩

theorem base_extension_stopped (kind : Bool) :
    (recordBaseIso erase readout).hom.app future
      ((fill (baseReadout erase readout) entry).app future (stopped kind)) ∈
      (graphBase erase readout root extended).app ((baseValues erase readout).map step) := by
  classical
  rw [graphBase_future]
  exact Finset.mem_image.mpr ⟨_, extension_witness (stopped kind), rfl⟩

noncomputable def baseExtended : Graph readout ((baseValues erase readout).obj root) :=
  (extend (motive readout) (fillBody readout baseEntry)).app ((baseValues erase readout).obj root) PUnit.unit

theorem reconstructed_extension : graphBase erase readout root extended = baseExtended :=
  fill_extend_base erase readout baseEntry root

theorem reconstructed_late (mode : Bool) :
    (recordBaseIso erase readout).hom.app future (filled mode) ∈
      baseExtended.app ((baseValues erase readout).map step) := by
  rw [← reconstructed_extension]
  exact base_extension_late mode

theorem reconstructed_stopped (kind : Bool) :
    (recordBaseIso erase readout).hom.app future
      ((fill (baseReadout erase readout) entry).app future (stopped kind)) ∈
      baseExtended.app ((baseValues erase readout).map step) := by
  rw [← reconstructed_extension]
  exact base_extension_stopped kind

end MinervaOrder.FutureEvidence.RecordControl.BaseExamples

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.BaseExamples.names' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.BaseExamples.names

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.BaseExamples.erased' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.BaseExamples.erased

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.BaseExamples.erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.BaseExamples.erase

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.BaseExamples.erase_noninjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.BaseExamples.erase_noninjective

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.BaseExamples.records' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.BaseExamples.records

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.BaseExamples.readout' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.BaseExamples.readout

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.BaseExamples.late' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.BaseExamples.late

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.BaseExamples.controls' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.BaseExamples.controls

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.BaseExamples.root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.BaseExamples.root

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.BaseExamples.future' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.BaseExamples.future

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.BaseExamples.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.BaseExamples.step

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.BaseExamples.success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.BaseExamples.success

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.BaseExamples.stopped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.BaseExamples.stopped

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.BaseExamples.root_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.BaseExamples.root_empty

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.BaseExamples.base_false_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.BaseExamples.base_false_length

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.BaseExamples.base_true_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.BaseExamples.base_true_length

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.BaseExamples.base_distinct_stops' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.BaseExamples.base_distinct_stops

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.BaseExamples.entry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.BaseExamples.entry

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.BaseExamples.extended' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.BaseExamples.extended

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.BaseExamples.filled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.BaseExamples.filled

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.BaseExamples.extension_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.BaseExamples.extension_witness

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.BaseExamples.extension_late' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.BaseExamples.extension_late

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.BaseExamples.base_extension_late' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.BaseExamples.base_extension_late

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.BaseExamples.base_extension_stopped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.BaseExamples.base_extension_stopped

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.BaseExamples.baseEntry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.BaseExamples.baseEntry

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.BaseExamples.baseExtended' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.BaseExamples.baseExtended

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.BaseExamples.reconstructed_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.BaseExamples.reconstructed_extension

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.BaseExamples.reconstructed_late' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.BaseExamples.reconstructed_late

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.BaseExamples.reconstructed_stopped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.BaseExamples.reconstructed_stopped
