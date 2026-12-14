import Minerva.Affect.DependentCode.NestedAdmission
import Minerva.Affect.DependentCode.NestedFormation
import Minerva.Verification.DependentPayload.Sequential.CompletedPacketContext
import Minerva.Verification.DependentPayload.Sequential.NestedPacketContinuation

/-! Finite logical continuations start from the original generated-return Packet.
The existing lawful snapshot retains all dependent logical fields; the original
Packet remains alongside every result. These calls assert no further native
producer completion, custody, or operational progress. -/

namespace Minerva.Verification.DependentPayload.Sequential.RecursivePacketContinuation

open Aeneas Aeneas.Std Result CategoryTheory MinervaOrder FunctorToTypesSlice
open Minerva.Affect.DependentCode Minerva.Affect.ScheduleBank
open FutureEvidence Refinement
open scoped Classical

abbrev Program := Nested.Program PacketContinuation.context

def Program.admit (raw : Nested.Code) :
    Except Nested.Admission.Error {program : Program // program.raw = raw} :=
  Nested.Admission.admit PacketContinuation.context raw

theorem Program.admit_complete (program : Program) :
    ∃ checked, Program.admit program.raw = .ok checked :=
  Nested.Admission.admit_complete program

/-- Tag the existing complete logical snapshots with the unchanged native return evidence. -/
def run (program : Program) (packet : ClosedContinuation.Packet) :
    Bank (ClosedContinuation.Packet × LawfulPackets (program.raw.finalContext PacketContinuation.context)) :=
  Bank.map (Prod.mk packet) (Nested.compile program.formed (CompletedPacketContext.snapshot packet))

/-- Full ordered answers, not merely support, come from that exact generated packet's snapshot. -/
theorem query_run (program : Program) (packet : ClosedContinuation.Packet) (endpoint : Nat) :
    (run program packet).query endpoint =
      (Nested.queryDen program.formed (CompletedPacketContext.snapshot packet) endpoint).map
        (Prod.mk packet) := by
  rw [run, Bank.query_map, Nested.compile_correct]

theorem run_packet (program : Program) (packet : ClosedContinuation.Packet)
    {event : Event (ClosedContinuation.Packet ×
      LawfulPackets (program.raw.finalContext PacketContinuation.context))}
    (member : event ∈ run program packet) : event.value.1 = packet := by
  obtain ⟨source, _, same⟩ := List.mem_map.mp member
  exact (congrArg (fun event => event.value.1) same).symm

/-- Every returned occurrence carries the original actual generated caller equation. -/
theorem run_actual_return (program : Program) (packet : ClosedContinuation.Packet)
    {event : Event (ClosedContinuation.Packet ×
      LawfulPackets (program.raw.finalContext PacketContinuation.context))}
    (member : event ∈ run program packet) :
    dependent_sequential.Program.run event.value.1.call.program event.value.1.call.head
        event.value.1.call.before = ok (.Ok packet.completion, packet.after) := by
  rw [run_packet program packet member]
  exact packet.program_return

/-- The one-call embedding uses the current admitted source, including its original certificates. -/
def oneCall (program : PacketContinuation.Program) : Program where
  raw := .call .bits PacketContinuation.originExpr program.raw .done
  context := program.context
  formed := .call program.originTyping program.formed .done

private theorem snapshot_query {family : Family} {origin : Expr} {source : Scheduled.Code}
    (formed : Scheduled.Formed PacketContinuation.context family origin source)
    (packet : ClosedContinuation.Packet) (endpoint : Nat) :
    Scheduled.queryDen formed (CompletedPacketContext.snapshot packet).env () endpoint =
      Scheduled.queryDen formed PacketContinuation.returnedEnv packet endpoint := by
  induction formed with
  | empty => rw [Scheduled.queryDen_empty, Scheduled.queryDen_empty]
  | @emit release expression value =>
      have same : evalOperation value (CompletedPacketContext.snapshot packet).env () =
          evalOperation value PacketContinuation.returnedEnv packet :=
        CompletedPacketContext.snapshot_eval packet value
      rw [Scheduled.queryDen_emit, Scheduled.queryDen_emit]
      exact congrArg (fun result : Packet family =>
        if release ≤ endpoint then [result] else []) same
  | choice first second ihFirst ihSecond =>
      rw [Scheduled.queryDen_choice, Scheduled.queryDen_choice, ihFirst, ihSecond]
  | gate child ih => rw [Scheduled.queryDen_gate, Scheduled.queryDen_gate, ih]
  | @joinCaptured children formed ih =>
      rw [Scheduled.queryDen_joinCaptured, Scheduled.queryDen_joinCaptured]
      unfold Scheduled.queryCaptured
      congr 1
      funext child
      rw [ih child.val child.property]

private def firstAnswer (packet : ClosedContinuation.Packet)
    (snapshot : LawfulPackets CompletedPacketContext.bitsContext) : PacketContinuation.Answer :=
  ⟨packet, snapshot.lookup .bits 1 PacketContinuation.originExpr rfl⟩

/-- The recursive representation's one-call case agrees with every accepted existing summary. -/
theorem oneCall_query {program : PacketContinuation.Program} {packet : ClosedContinuation.Packet}
    (summary : PacketContinuation.Summary packet program) (endpoint : Nat) :
    (Nested.queryDen (oneCall program).formed (CompletedPacketContext.snapshot packet) endpoint).map
        (firstAnswer packet) = (PacketContinuation.answerBank summary).query endpoint := by
  rw [PacketContinuation.tagged_query_sound]
  change ((Nested.queryChildren program.originTyping program.formed
      (CompletedPacketContext.snapshot packet) endpoint).flatMap (fun child =>
        [Nested.extend program.originTyping (CompletedPacketContext.snapshot packet) child])).map
      (firstAnswer packet) = _
  dsimp only [firstAnswer, CompletedPacketContext.bitsContext]
  rw [List.map_flatMap]
  change (Nested.queryChildren program.originTyping program.formed
      (CompletedPacketContext.snapshot packet) endpoint).flatMap
      (fun child => [(⟨packet, Nested.whole program.originTyping
        (CompletedPacketContext.snapshot packet) child⟩ : PacketContinuation.Answer)]) = _
  rw [← List.map_eq_flatMap]
  have same := Nested.queryChildren_whole program.originTyping program.formed
    (CompletedPacketContext.snapshot packet) endpoint
  rw [snapshot_query program.formed packet endpoint] at same
  rw [← same, List.map_map]
  rfl

private abbrev ResultValues (program : Program) := ClosedContinuation.Packet ×
  LawfulPackets (program.raw.finalContext PacketContinuation.context)

private def tagSnapshot (program : Program) {A : Nat ⥤ Type}
    (outer : Minerva.Affect.Formation.Tail A) (packet : ClosedContinuation.Packet) :
    Nested.snapshotValues (program.raw.finalContext PacketContinuation.context) outer ⟶
      CategoryOfElements.π (totalFunctor outer.context) ⋙ values (ResultValues program) where
  app _ := ↾Prod.mk packet
  naturality _ _ _ := rfl

private noncomputable def callProfile (program : Program) {A : Nat ⥤ Type}
    (outer : Minerva.Affect.Formation.Tail A) (x : (totalFunctor outer.context).Elements)
    (packet : ClosedContinuation.Packet) :=
  ((Nested.signed program.formed (𝟭 Nat) outer).map.app x
    (CompletedPacketContext.snapshot packet)).map (tagSnapshot program outer packet)

private theorem callProfile_future (program : Program) {A : Nat ⥤ Type}
    (outer : Minerva.Affect.Formation.Tail A)
    {x y : (totalFunctor outer.context).Elements} (f : x ⟶ y) (packet : ClosedContinuation.Packet) :
    (callProfile program outer x packet).app f =
      (Nested.queryDen program.formed (CompletedPacketContext.snapshot packet) y.1).toFinset.image
        (Prod.mk packet) := by
  have future :
      ((Nested.signed program.formed (𝟭 Nat) outer).map.app x
        (CompletedPacketContext.snapshot packet)).app f =
        (Nested.queryDen program.formed (CompletedPacketContext.snapshot packet) y.1).toFinset :=
    Nested.signed_future program.formed (𝟭 Nat) outer f (CompletedPacketContext.snapshot packet)
  unfold callProfile tagSnapshot Behavior.map
  ext result
  constructor
  · intro member
    obtain ⟨snapshot, member, same⟩ := Finset.mem_image.mp member
    exact (Finset.mem_image (β := ClosedContinuation.Packet ×
      LawfulPackets (program.raw.finalContext PacketContinuation.context))).mpr
        ⟨snapshot, future ▸ member, same⟩
  · intro member
    obtain ⟨snapshot, member, same⟩ :=
      (Finset.mem_image (β := ClosedContinuation.Packet ×
        LawfulPackets (program.raw.finalContext PacketContinuation.context))).mp member
    exact Finset.mem_image.mpr ⟨snapshot, future.symm ▸ member, same⟩

/-- The actual generated Packet supplies the root snapshot to the constructed recursive signed map. -/
noncomputable def call (program : Program) {A : Nat ⥤ Type}
    (outer : Minerva.Affect.Formation.Tail A) :
    PositiveValueMap
      (Minerva.Affect.StableAppend.NestedAssignment.packetFamily (D := ClosedContinuation.Packet) outer)
      (PositiveValueFamily.constant outer.negative (values (ResultValues program))).free.toValue where
  map := {
    app x := ↾fun packet => callProfile program outer x packet
    naturality x y f := by
      ext packet
      apply Behavior.ext
      intro z g
      change (callProfile program outer y packet).app g =
        (callProfile program outer x packet).app (f ≫ g)
      rw [callProfile_future, callProfile_future] }
  preserves := by
    ext x packet
    let lower := CategoryOfElements.map (smallerTail outer.context outer.negative)
    let upper := CategoryOfElements.map (largerTail outer.context)
    have same :
        ((callProfile program outer (lower.obj x) packet).precompose lower).map
            (PositiveValueFamily.constant outer.negative (values (ResultValues program))).transport =
          (callProfile program outer (upper.obj x) packet).precompose upper := by
      apply Behavior.ext
      intro y f
      change ((callProfile program outer (lower.obj x) packet).app (lower.map f)).image id =
        (callProfile program outer (upper.obj x) packet).app (upper.map f)
      rw [callProfile_future, callProfile_future]
      exact Finset.image_id
    change (((callProfile program outer (lower.obj x) packet).precompose lower).map
        (PositiveValueFamily.constant outer.negative (values (ResultValues program))).transport).extendContext
          (largerTail outer.context) = callProfile program outer (upper.obj x) packet
    rw [same, Behavior.extendContext_precompose]

/-- Ordered compilation and actual signed formation meet at the same retained-Packet observation. -/
theorem call_app (program : Program) {A : Nat ⥤ Type}
    (outer : Minerva.Affect.Formation.Tail A)
    {x y : (totalFunctor outer.context).Elements} (f : x ⟶ y) (packet : ClosedContinuation.Packet) :
    ((call program outer).map.app x packet).app f = ((run program packet).query y.1).toFinset := by
  rw [query_run]
  change (callProfile program outer x packet).app f = _
  rw [callProfile_future]
  ext result
  simp only [Finset.mem_image, List.mem_toFinset, List.mem_map]

noncomputable def freeCall (program : Program) {A : Nat ⥤ Type}
    (outer : Minerva.Affect.Formation.Tail A) :
    PositiveMap
      (Minerva.Affect.StableAppend.NestedAssignment.packetFamily (D := ClosedContinuation.Packet) outer).free
      (PositiveValueFamily.constant outer.negative (values (ResultValues program))).free :=
  (call program outer).extend

theorem preserves_outer_extension (program : Program) {A : Nat ⥤ Type}
    (outer : Minerva.Affect.Formation.Tail A)
    (boundary : DependentExtension.Body
      (monad.free.obj
        (Minerva.Affect.StableAppend.NestedAssignment.packetValues (D := ClosedContinuation.Packet) outer))) :
    DependentExtension.extend
        (Minerva.Affect.StableAppend.NestedAssignment.packetFamily (D := ClosedContinuation.Packet) outer).free
        boundary ≫ (freeCall program outer).map.f =
      DependentExtension.extend
        (PositiveValueFamily.constant outer.negative (values (ResultValues program))).free
        (DependentExtension.mapBody (freeCall program outer).map boundary) :=
  AlgebraicSection.extend_map_of_algebraic (freeCall program outer) boundary

/-- The existing Answer is the original Packet paired with the complete first bits packet. -/
def observeOne (program : PacketContinuation.Program) {A : Nat ⥤ Type}
    (outer : Minerva.Affect.Formation.Tail A) :
    PositiveValueMap
      (PositiveValueFamily.constant outer.negative (values (ResultValues (oneCall program))))
      (PositiveValueFamily.constant outer.negative (values PacketContinuation.Answer)) where
  map := {
    app _ := ↾fun result => firstAnswer result.1 result.2
    naturality _ _ _ := rfl }
  preserves := by ext x result; rfl

/-- The one-call embedding recovers the existing constructed signed map, on every future. -/
theorem oneCall_signed (program : PacketContinuation.Program) {A : Nat ⥤ Type}
    (outer : Minerva.Affect.Formation.Tail A) :
    (call (oneCall program) outer).comp (observeOne program outer).free.toValue =
      NestedPacketContinuation.call program outer := by
  apply PositiveValueMap.ext
  ext x packet
  apply Behavior.ext
  intro y f
  change (((call (oneCall program) outer).map.app x packet).app f).image
      (fun result => firstAnswer result.1 result.2) = _
  have old :
      ((NestedPacketContinuation.call program outer).map.app x packet).app f =
        ((PacketContinuation.answerBank
          (PacketContinuation.Summary.certified packet program)).query y.1).toFinset :=
    NestedPacketContinuation.call_app program outer f packet
      (PacketContinuation.Summary.certified packet program)
  refine Eq.trans ?_ old.symm
  rw [call_app, query_run]
  have same := oneCall_query (PacketContinuation.Summary.certified packet program) y.1
  rw [← same]
  ext answer
  constructor
  · intro member
    obtain ⟨result, resultMember, observed⟩ := Finset.mem_image.mp member
    obtain ⟨snapshot, snapshotMember, tagged⟩ := List.mem_map.mp
      ((List.mem_toFinset (α := ClosedContinuation.Packet ×
        LawfulPackets ((oneCall program).raw.finalContext PacketContinuation.context))).mp resultMember)
    subst result
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨snapshot, snapshotMember, observed⟩)
  · intro member
    obtain ⟨snapshot, snapshotMember, observed⟩ := List.mem_map.mp (List.mem_toFinset.mp member)
    exact Finset.mem_image.mpr ⟨(packet, snapshot),
      (List.mem_toFinset (α := ClosedContinuation.Packet ×
        LawfulPackets ((oneCall program).raw.finalContext PacketContinuation.context))).mpr
          (List.mem_map.mpr ⟨snapshot, snapshotMember, rfl⟩), observed⟩

/-- Equality reaches the existing algebraic free map, rather than stopping at answer support. -/
theorem oneCall_free (program : PacketContinuation.Program) {A : Nat ⥤ Type}
    (outer : Minerva.Affect.Formation.Tail A) :
    ((call (oneCall program) outer).comp (observeOne program outer).free.toValue).extend =
      NestedPacketContinuation.freeCall program outer :=
  congrArg PositiveValueMap.extend (oneCall_signed program outer)

end Minerva.Verification.DependentPayload.Sequential.RecursivePacketContinuation

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketContinuation.Program' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketContinuation.Program

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketContinuation.Program.admit' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketContinuation.Program.admit

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketContinuation.Program.admit_complete' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketContinuation.Program.admit_complete

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketContinuation.run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketContinuation.run

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketContinuation.query_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketContinuation.query_run

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketContinuation.run_packet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketContinuation.run_packet

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketContinuation.run_actual_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketContinuation.run_actual_return

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketContinuation.oneCall' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketContinuation.oneCall

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketContinuation.oneCall_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketContinuation.oneCall_query

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketContinuation.call' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketContinuation.call

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketContinuation.call_app' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketContinuation.call_app

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketContinuation.freeCall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketContinuation.freeCall

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketContinuation.preserves_outer_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketContinuation.preserves_outer_extension

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketContinuation.observeOne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketContinuation.observeOne

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketContinuation.oneCall_signed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketContinuation.oneCall_signed

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketContinuation.oneCall_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketContinuation.oneCall_free
