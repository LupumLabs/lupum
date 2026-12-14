import Minerva.Verification.DependentPayload.Sequential.PacketContinuation
import Minerva.Affect.StableAppend.NestedAssignment

/-! A scheduled continuation supplies the actual dependent child bank for a
nested signed call. Event refinement retains every compiler occurrence; the
original Packet and Answer remain the generated-return evidence carriers. -/

namespace Minerva.Verification.DependentPayload.Sequential.NestedPacketContinuation

open CategoryTheory MinervaOrder FunctorToTypesSlice RestrictedEvidence
open Minerva.Affect.DependentCode Minerva.Affect.ScheduleBank Minerva.Affect.StableAppend
open FutureEvidence Refinement
open scoped Classical

/-- The existing vector fibre is indexed by this complete actual return. -/
abbrev Child (packet : ClosedContinuation.Packet) :=
  Family.Child .bits (PacketContinuation.actualOrdinal packet)

noncomputable local instance : DecidableEq (Σ packet : ClosedContinuation.Packet, Child packet) :=
  Classical.decEq _

/-- Reassemble the actual whole ordinal and every child coordinate. -/
def whole (packet : ClosedContinuation.Packet) (child : Child packet) : Packet .bits :=
  ⟨PacketContinuation.actualOrdinal packet, child⟩

private theorem event_origin (program : PacketContinuation.Program)
    (packet : ClosedContinuation.Packet)
    (event : {event // event ∈ Scheduled.compile program.formed PacketContinuation.returnedEnv packet}) :
    event.val.value.1 = PacketContinuation.actualOrdinal packet := by
  apply PacketContinuation.query_origin (PacketContinuation.Summary.certified packet program)
  exact Bank.mem_query.mpr ⟨event.val, event.property, Nat.le_refl _, rfl⟩

private def refineEvent (program : PacketContinuation.Program)
    (packet : ClosedContinuation.Packet)
    (event : {event // event ∈ Scheduled.compile program.formed PacketContinuation.returnedEnv packet}) :
    Event (Child packet) :=
  ⟨event.val.release,
    cast (congrArg (Family.Child .bits) (event_origin program packet event)) event.val.value.2⟩

private theorem refineEvent_whole (program : PacketContinuation.Program)
    (packet : ClosedContinuation.Packet)
    (event : {event // event ∈ Scheduled.compile program.formed PacketContinuation.returnedEnv packet}) :
    whole packet (refineEvent program packet event).value = event.val.value :=
  Sigma.ext (event_origin program packet event).symm (cast_heq _ _)

/-- Refine existing compiler occurrences without changing their timestamps or order. -/
def bank (program : PacketContinuation.Program) (packet : ClosedContinuation.Packet) :
    Bank (Child packet) :=
  (Scheduled.compile program.formed PacketContinuation.returnedEnv packet).attach.map
    (refineEvent program packet)

/-- Whole-packet reconstruction recovers every original event, including duplicates. -/
theorem bank_whole (program : PacketContinuation.Program) (packet : ClosedContinuation.Packet) :
    Bank.map (whole packet) (bank program packet) =
      Scheduled.compile program.formed PacketContinuation.returnedEnv packet := by
  unfold bank Bank.map
  rw [List.map_map]
  simp only [Function.comp_def]
  have same : (fun event : {event // event ∈
      Scheduled.compile program.formed PacketContinuation.returnedEnv packet} =>
      (⟨(refineEvent program packet event).release,
        whole packet (refineEvent program packet event).value⟩ : Event (Packet .bits))) =
      (fun event => event.val) := by
    funext event
    have value := refineEvent_whole program packet event
    change (⟨event.val.release, _⟩ : Event (Packet .bits)) = event.val
    rw [value]
  rw [same]
  simpa only [id, List.map_id] using List.attach_map_val
    (l := Scheduled.compile program.formed PacketContinuation.returnedEnv packet) (f := id)

/-- Tagging retains the entire invocation, completion, and successful prefix. -/
def answer (packet : ClosedContinuation.Packet) (child : Child packet) : PacketContinuation.Answer :=
  ⟨packet, whole packet child⟩

/-- Every accepted summary has the same complete ordered answers at every endpoint. -/
theorem query_answers {program : PacketContinuation.Program} {packet : ClosedContinuation.Packet}
    (summary : PacketContinuation.Summary packet program) (endpoint : Nat) :
    ((bank program packet).query endpoint).map (answer packet) =
      (PacketContinuation.answerBank summary).query endpoint := by
  have values := congrArg (fun compiled : Bank (Packet .bits) => compiled.query endpoint)
    (bank_whole program packet)
  rw [Bank.query_map, Scheduled.compile_correct] at values
  rw [PacketContinuation.tagged_query_sound]
  calc
    _ = (((bank program packet).query endpoint).map (whole packet)).map
        (fun value => (⟨packet, value⟩ : PacketContinuation.Answer)) := by
      rw [List.map_map]
      rfl
    _ = _ := congrArg
      (List.map (fun value => (⟨packet, value⟩ : PacketContinuation.Answer))) values

/-- The semantic output retains the full packet at every history point. -/
def answerMap : NestedAssignment.valueDiagram (C := Nat) Child ⟶
    CategoryOfElements.π (NestedAssignment.history (C := Nat) (D := ClosedContinuation.Packet)) ⋙
      values PacketContinuation.Answer where
  app x := ↾answer x.2
  naturality x y f := by
    apply ConcreteCategory.hom_ext
    intro child
    cases x with
    | mk n packet =>
      cases y with
      | mk m other =>
        have same : packet = other := f.property
        subst other
        rfl

/-- Evaluate the constructed signed inner call, then retain its existing tagged answer. -/
noncomputable def interpret (program : PacketContinuation.Program) :
    Section (FutureEvidence.diagram
      (CategoryOfElements.π (NestedAssignment.history (C := Nat) (D := ClosedContinuation.Packet)) ⋙
        values PacketContinuation.Answer)) :=
  NestedAssignment.evaluate (𝟭 Nat) Child (bank program) ≫ functor.map answerMap

/-- The constructed signed call has exactly the support of every endpoint's complete answers. -/
theorem interpret_app (program : PacketContinuation.Program)
    {x y : (NestedAssignment.history (C := Nat) (D := ClosedContinuation.Packet)).Elements} (f : x ⟶ y)
    (summary : PacketContinuation.Summary y.2 program) :
    (((interpret program).app x PUnit.unit).app f) =
      ((PacketContinuation.answerBank summary).query y.1).toFinset := by
  classical
  change ((((NestedAssignment.evaluate (𝟭 Nat) Child (bank program)).app x PUnit.unit).app f).image
    (answer y.2)) = _
  rw [NestedAssignment.evaluate_app, ← query_answers summary y.1]
  ext result
  simp only [Finset.mem_image, List.mem_toFinset, List.mem_map]
  all_goals rfl

/-- Form and evaluate the inner signed boundary over the actual retained outer context. -/
noncomputable def localInterpret (program : PacketContinuation.Program)
    {A : Nat ⥤ Type} (outer : Minerva.Affect.Formation.Tail A) :
    Section (FutureEvidence.diagram
      (reindex (NestedAssignment.historyMap (D := ClosedContinuation.Packet) outer)
        (CategoryOfElements.π (NestedAssignment.history (C := Nat) (D := ClosedContinuation.Packet)) ⋙
          values PacketContinuation.Answer))) :=
  NestedAssignment.localEvaluate (𝟭 Nat) Child outer (bank program) ≫
    functor.map (Functor.whiskerLeft
      (CategoryOfElements.map (NestedAssignment.historyMap (D := ClosedContinuation.Packet) outer))
      answerMap)

/-- Every future of the changed packet base retains exactly the existing answer support. -/
theorem localInterpret_app (program : PacketContinuation.Program)
    {A : Nat ⥤ Type} (outer : Minerva.Affect.Formation.Tail A)
    {x y : (NestedAssignment.retainedContext (D := ClosedContinuation.Packet) outer).Elements}
    (f : x ⟶ y) (summary : PacketContinuation.Summary y.2.2.2 program) :
    (((localInterpret program outer).app x PUnit.unit).app f) =
      ((PacketContinuation.answerBank summary).query y.1).toFinset := by
  classical
  change ((((NestedAssignment.localEvaluate (𝟭 Nat) Child outer (bank program)).app x PUnit.unit).app f).image
    (answer y.2.2.2)) = _
  rw [NestedAssignment.localEvaluate_app, ← query_answers summary y.1]
  ext result
  simp only [Finset.mem_image, List.mem_toFinset, List.mem_map]
  all_goals rfl

/-- The directly formed call agrees with the specified context-base profile comparison. -/
theorem localInterpret_pullback (program : PacketContinuation.Program)
    {A : Nat ⥤ Type} (outer : Minerva.Affect.Formation.Tail A) :
    localInterpret program outer =
      (interpret program).precompose
          (CategoryOfElements.map (NestedAssignment.historyMap (D := ClosedContinuation.Packet) outer)) ≫
        (FutureEvidence.contextIso (NestedAssignment.historyMap (D := ClosedContinuation.Packet) outer)
          (CategoryOfElements.π (NestedAssignment.history (C := Nat) (D := ClosedContinuation.Packet)) ⋙
            values PacketContinuation.Answer)).hom := by
  ext x u
  cases u
  apply Behavior.ext
  intro y f
  exact (localInterpret_app program outer f
    (PacketContinuation.Summary.certified y.2.2.2 program)).trans
      (interpret_app program
        ((CategoryOfElements.map (NestedAssignment.historyMap (D := ClosedContinuation.Packet) outer)).map f)
        (PacketContinuation.Summary.certified y.2.2.2 program)).symm

private def tagValues {A : Nat ⥤ Type} (outer : Minerva.Affect.Formation.Tail A) :
    PositiveValueMap
      (PositiveValueFamily.constant outer.negative
        (NestedAssignment.history (C := Nat) (D := Σ packet : ClosedContinuation.Packet, Child packet)))
      (PositiveValueFamily.constant outer.negative (values PacketContinuation.Answer)) where
  map := Functor.whiskerLeft (CategoryOfElements.π (totalFunctor outer.context))
    ((Functor.const Nat).map (↾fun value : Σ packet : ClosedContinuation.Packet, Child packet =>
      answer value.1 value.2))
  preserves := by ext x value; rfl

/-- The scheduled source constructs the old-boundary map from the actual nested call. -/
noncomputable def call (program : PacketContinuation.Program)
    {A : Nat ⥤ Type} (outer : Minerva.Affect.Formation.Tail A) :
    PositiveValueMap (NestedAssignment.packetFamily (D := ClosedContinuation.Packet) outer)
      (PositiveValueFamily.constant outer.negative (values PacketContinuation.Answer)).free.toValue :=
  (NestedAssignment.generator (𝟭 Nat) Child outer (bank program)).comp (tagValues outer).free.toValue

/-- All futures of the old boundary agree with the existing complete-answer observation. -/
theorem call_app (program : PacketContinuation.Program)
    {A : Nat ⥤ Type} (outer : Minerva.Affect.Formation.Tail A)
    {x y : (totalFunctor outer.context).Elements} (f : x ⟶ y)
    (packet : ClosedContinuation.Packet) (summary : PacketContinuation.Summary packet program) :
    (((call program outer).map.app x packet).app f) =
      ((PacketContinuation.answerBank summary).query y.1).toFinset := by
  classical
  change ((((NestedAssignment.generator (𝟭 Nat) Child outer (bank program)).map.app x packet).app f).image
    (fun value : Σ packet : ClosedContinuation.Packet, Child packet => answer value.1 value.2)) = _
  rw [NestedAssignment.generator_future, Finset.image_image, ← query_answers summary y.1]
  ext result
  simp only [Finset.mem_image, List.mem_toFinset, List.mem_map, Function.comp_apply]
  all_goals rfl

/-- The existing free adjunction extends the constructed map to all packet behaviours. -/
noncomputable def freeCall (program : PacketContinuation.Program)
    {A : Nat ⥤ Type} (outer : Minerva.Affect.Formation.Tail A) :
    PositiveMap (NestedAssignment.packetFamily (D := ClosedContinuation.Packet) outer).free
      (PositiveValueFamily.constant outer.negative (values PacketContinuation.Answer)).free :=
  (call program outer).extend

/-- The full free map agrees with the same source observation on every actual returned packet. -/
theorem freeCall_pure_app (program : PacketContinuation.Program)
    {A : Nat ⥤ Type} (outer : Minerva.Affect.Formation.Tail A)
    {x y : (totalFunctor outer.context).Elements} (f : x ⟶ y)
    (packet : ClosedContinuation.Packet) (summary : PacketContinuation.Summary packet program) :
    ((((freeCall program outer).map.f.app x (Behavior.pure packet)).app f)) =
      ((PacketContinuation.answerBank summary).query y.1).toFinset := by
  change ((((call program outer).extend.map.f.app x (Behavior.pure packet)).app f)) = _
  rw [PositiveValueMap.extend_pure]
  exact call_app program outer f packet summary

/-- The constructed source call preserves the chosen outer signed extension. -/
theorem preserves_outer_extension (program : PacketContinuation.Program)
    {A : Nat ⥤ Type} (outer : Minerva.Affect.Formation.Tail A)
    (boundary : DependentExtension.Body
      (monad.free.obj (NestedAssignment.packetValues (D := ClosedContinuation.Packet) outer))) :
    DependentExtension.extend (NestedAssignment.packetFamily (D := ClosedContinuation.Packet) outer).free
        boundary ≫ (freeCall program outer).map.f =
      DependentExtension.extend
        (PositiveValueFamily.constant outer.negative (values PacketContinuation.Answer)).free
        (DependentExtension.mapBody (freeCall program outer).map boundary) :=
  AlgebraicSection.extend_map_of_algebraic (freeCall program outer) boundary

end Minerva.Verification.DependentPayload.Sequential.NestedPacketContinuation

/-- info: 'Minerva.Verification.DependentPayload.Sequential.NestedPacketContinuation.Child' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NestedPacketContinuation.Child

/-- info: 'Minerva.Verification.DependentPayload.Sequential.NestedPacketContinuation.whole' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NestedPacketContinuation.whole

/-- info: 'Minerva.Verification.DependentPayload.Sequential.NestedPacketContinuation.bank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NestedPacketContinuation.bank

/-- info: 'Minerva.Verification.DependentPayload.Sequential.NestedPacketContinuation.bank_whole' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NestedPacketContinuation.bank_whole

/-- info: 'Minerva.Verification.DependentPayload.Sequential.NestedPacketContinuation.answer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NestedPacketContinuation.answer

/-- info: 'Minerva.Verification.DependentPayload.Sequential.NestedPacketContinuation.query_answers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NestedPacketContinuation.query_answers

/-- info: 'Minerva.Verification.DependentPayload.Sequential.NestedPacketContinuation.answerMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NestedPacketContinuation.answerMap

/-- info: 'Minerva.Verification.DependentPayload.Sequential.NestedPacketContinuation.interpret' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NestedPacketContinuation.interpret

/-- info: 'Minerva.Verification.DependentPayload.Sequential.NestedPacketContinuation.interpret_app' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NestedPacketContinuation.interpret_app

/-- info: 'Minerva.Verification.DependentPayload.Sequential.NestedPacketContinuation.localInterpret' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NestedPacketContinuation.localInterpret

/-- info: 'Minerva.Verification.DependentPayload.Sequential.NestedPacketContinuation.localInterpret_app' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NestedPacketContinuation.localInterpret_app

/-- info: 'Minerva.Verification.DependentPayload.Sequential.NestedPacketContinuation.localInterpret_pullback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NestedPacketContinuation.localInterpret_pullback

/-- info: 'Minerva.Verification.DependentPayload.Sequential.NestedPacketContinuation.call' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NestedPacketContinuation.call

/-- info: 'Minerva.Verification.DependentPayload.Sequential.NestedPacketContinuation.call_app' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NestedPacketContinuation.call_app

/-- info: 'Minerva.Verification.DependentPayload.Sequential.NestedPacketContinuation.freeCall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NestedPacketContinuation.freeCall

/-- info: 'Minerva.Verification.DependentPayload.Sequential.NestedPacketContinuation.freeCall_pure_app' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NestedPacketContinuation.freeCall_pure_app

/-- info: 'Minerva.Verification.DependentPayload.Sequential.NestedPacketContinuation.preserves_outer_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NestedPacketContinuation.preserves_outer_extension
