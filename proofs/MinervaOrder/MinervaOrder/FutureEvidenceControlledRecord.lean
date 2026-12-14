import MinervaOrder.FutureEvidenceRecordControl
import MinervaOrder.FutureEvidenceDependentExtensionMaps

/-! Result generators retain their original record and use its controlled length. -/

namespace MinervaOrder.FutureEvidence.RecordControl

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement Assignment

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}

abbrev bits (C : Type u) [Category.{u} C] : C ⥤ Type u :=
  (Functor.const C).obj (ULift.{u} Bool)

variable (view : Readout A)

def record : (totalFunctor (context view)).Elements ⥤ Type u :=
  reindex (totalNatTrans (lengthMap view).map) (Assignment.record (bits C))

def transport : PositiveValueTransport (tail view) (record view) where
  app p := ↾fun r =>
    ⟨(MembershipTransport.inclusion (context view) (tail view)).app p r.1, r.2⟩
  naturality _ _ _ := rfl

def recordFamily : PositiveValueFamily (tail view) (record view) where
  transport := transport view
  identity := (PositiveValueTransport.identity_apply_iff _).mpr (fun _ _ => HEq.rfl)
  composition := by
    apply (PositiveValueTransport.composition_apply_iff _).mpr
    intro x r
    rfl

noncomputable def motive : PositiveFamily (tail view) (monad.free.obj (record view)) :=
  (recordFamily view).free

def complement : record view ⟶ record view where
  app _ := ↾fun r => ⟨r.1, fun i => ⟨!(r.2 i).down⟩⟩
  naturality _ _ _ := rfl

def complementMap : PositiveValueMap (recordFamily view) (recordFamily view) where
  map := complement view
  preserves := rfl

theorem complement_record (x : (totalFunctor (context view)).Elements)
    (r : (record view).obj x) : ((complement view).app x r).1 = r.1 := rfl

def fill (entry : A ⟶ bits C) :
    MembershipTransport.generators (context view) ⟶ record view where
  app x := ↾fun w => ⟨w, fun _ => entry.app x.1 w.val⟩
  naturality x y f := by
    apply ConcreteCategory.hom_ext
    intro w
    refine Sigma.ext rfl (heq_of_eq ?_)
    funext _
    exact entry.naturality_apply f.val w.val

def fillingMap (entry : A ⟶ bits C) :
    PositiveValueMap (MembershipTransport.valueFamily (context view) (tail view))
      (recordFamily view) where
  map := fill view entry
  preserves := by ext x w; rfl

theorem complement_involutive (x : (totalFunctor (context view)).Elements)
    (r : (record view).obj x) :
    (complement view).app x ((complement view).app x r) = r := by
  rcases r with ⟨w, v⟩
  change (⟨w, fun i => ⟨!(!(v i).down)⟩⟩ : (record view).obj x) = ⟨w, v⟩
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext i
  apply ULift.ext
  exact Bool.not_not _

theorem transport_record (p : (tailContext (context view)).Elements)
    (r : (record view).obj ((CategoryOfElements.map (smallerTail (context view) (tail view))).obj p)) :
    ((transport view).app p r).1.val = r.1.val := rfl

theorem transport_payload (p : (tailContext (context view)).Elements)
    (r : (record view).obj ((CategoryOfElements.map (smallerTail (context view) (tail view))).obj p)) :
    ((transport view).app p r).2 = r.2 := rfl

theorem stop_payload_unique (x : (totalFunctor (context view)).Elements)
    (w : (MembershipTransport.generators (context view)).obj x)
    (stop : (view.app x.1 w.val).down = none)
    (v t : Fin (lookup (lengths view x.2.2) w) → ULift.{u} Bool) : v = t := by
  funext i
  have empty : i.val < 0 := (stop_length view x.2.2 w stop) ▸ i.isLt
  exact False.elim (Nat.not_lt_zero _ empty)

theorem complement_stop (x : (totalFunctor (context view)).Elements)
    (r : (record view).obj x) (stop : (view.app x.1 r.1.val).down = none) :
    (complement view).app x r = r := by
  rcases r with ⟨w, v⟩
  change (⟨w, fun i => ⟨!(v i).down⟩⟩ : (record view).obj x) = ⟨w, v⟩
  exact Sigma.ext rfl (heq_of_eq (stop_payload_unique view x w stop _ _))

def stoppedRecord (x : (totalFunctor (context view)).Elements)
    (w : (MembershipTransport.generators (context view)).obj x)
    (stop : (view.app x.1 w.val).down = none) : (record view).obj x := by
  refine ⟨w, fun i => ?_⟩
  have bound : i.val < lookup (lengths view x.2.2) w := i.isLt
  rw [stop_length view x.2.2 w stop] at bound
  exact False.elim (Nat.not_lt_zero _ bound)

def Classified (x : (totalFunctor (context view)).Elements) :=
  (Σ w : {w : (MembershipTransport.generators (context view)).obj x //
      (view.app x.1 w.val).down ≠ none},
    Fin (lookup (lengths view x.2.2) w.val) → ULift.{u} Bool) ⊕
  {w : (MembershipTransport.generators (context view)).obj x //
    (view.app x.1 w.val).down = none}

private def classifyRecord (x : (totalFunctor (context view)).Elements)
    (r : (record view).obj x) : Classified view x :=
  if stop : (view.app x.1 r.1.val).down = none then .inr ⟨r.1, stop⟩
  else .inl ⟨⟨r.1, stop⟩, r.2⟩

private def restoreRecord (x : (totalFunctor (context view)).Elements) :
    Classified view x → (record view).obj x
  | .inl ⟨w, v⟩ => ⟨w.val, v⟩
  | .inr w => stoppedRecord view x w.val w.property

def classifiedEquiv (x : (totalFunctor (context view)).Elements) :
    (record view).obj x ≃ Classified view x where
  toFun := classifyRecord view x
  invFun := restoreRecord view x
  left_inv r := by
    rcases r with ⟨w, v⟩
    dsimp only [classifyRecord]
    split
    · exact Sigma.ext rfl (heq_of_eq (stop_payload_unique view x w ‹_› _ _))
    · rfl
  right_inv r := by
    rcases r with ⟨⟨w, success⟩, v⟩ | ⟨w, stop⟩
    · simp only [restoreRecord, classifyRecord, dif_neg success]
    · simp only [restoreRecord, classifyRecord, stoppedRecord, dif_pos stop]

end MinervaOrder.FutureEvidence.RecordControl

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.bits

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.record

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.transport

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.recordFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.recordFamily

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.motive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.motive

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.complement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.complement

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.complementMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.complementMap

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.complement_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.complement_record

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.fill' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.fill

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.fillingMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.fillingMap

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.complement_involutive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.complement_involutive

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.transport_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.transport_record

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.transport_payload' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.transport_payload

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.stop_payload_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.stop_payload_unique

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.complement_stop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.complement_stop

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.stoppedRecord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.stoppedRecord

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.Classified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.Classified

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.classifiedEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.classifiedEquiv
