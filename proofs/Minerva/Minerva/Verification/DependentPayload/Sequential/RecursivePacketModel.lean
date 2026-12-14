import Minerva.Integration.DependentCodeDcbpvMinus
import Minerva.Verification.DependentPayload.Sequential.RecursivePacketContinuation

/-! The chosen minus-model term is evaluated at the existing actual-return
packet's complete snapshot. Tagging retains that original packet. Later answers
remain logical; membership gives no new producer invocation or native custody. -/

namespace Minerva.Verification.DependentPayload.Sequential.RecursivePacketModel

open Aeneas Aeneas.Std Result CategoryTheory MinervaOrder FunctorToTypesSlice
open Minerva.Affect.DependentCode Minerva.Affect.ScheduleBank
open Minerva.Integration FutureEvidence Refinement
open scoped Classical

abbrev ResultValues (program : RecursivePacketContinuation.Program) :=
  ClosedContinuation.Packet × LawfulPackets (program.raw.finalContext PacketContinuation.context)

variable {A : Nat ⥤ Type}

/-- The input retains the actual signed parent and the whole snapshot of this exact Packet. -/
def inputPoint (outer : Minerva.Affect.Formation.Tail A)
    (point : (totalFunctor outer.context).Elements) (packet : ClosedContinuation.Packet) :
    (DependentCodeDcbpvMinus.inputContext PacketContinuation.context outer).Elements :=
  ⟨point.1, ⟨point.2, CompletedPacketContext.snapshot packet⟩⟩

def tag (program : RecursivePacketContinuation.Program) (outer : Minerva.Affect.Formation.Tail A)
    (packet : ClosedContinuation.Packet) :
    Nested.snapshotValues (program.raw.finalContext PacketContinuation.context) outer ⟶
      CategoryOfElements.π (totalFunctor outer.context) ⋙ values (ResultValues program) where
  app _ := ↾Prod.mk packet
  naturality _ _ _ := rfl

/-- Transpose the actual model term before observing its complete future profile. -/
noncomputable def profile (program : RecursivePacketContinuation.Program)
    (outer : Minerva.Affect.Formation.Tail A) (point : (totalFunctor outer.context).Elements)
    (packet : ClosedContinuation.Packet) :
    Behavior (CategoryOfElements.π (totalFunctor outer.context) ⋙ values (ResultValues program)) point :=
  (((dcbpvMinus Nat).termHomEquiv _
      (DependentCodeDcbpvMinus.term program.formed (𝟭 Nat) outer)).app
        (inputPoint outer point packet) PUnit.unit).map (tag program outer packet)

/-- Equality of full future profiles connects the model term to the existing actual-Packet adapter. -/
theorem profile_eq_call (program : RecursivePacketContinuation.Program)
    (outer : Minerva.Affect.Formation.Tail A) (point : (totalFunctor outer.context).Elements)
    (packet : ClosedContinuation.Packet) :
    profile program outer point packet = (RecursivePacketContinuation.call program outer).map.app point packet := by
  change (((dcbpvMinus Nat).termHomEquiv _
      (DependentCodeDcbpvMinus.term program.formed (𝟭 Nat) outer)).app
        (inputPoint outer point packet) PUnit.unit).map (tag program outer packet) =
    ((Nested.signed program.formed (𝟭 Nat) outer).map.app point
      (CompletedPacketContext.snapshot packet)).map (tag program outer packet)
  exact congrArg (fun answer => answer.map (tag program outer packet))
    (DependentCodeDcbpvMinus.term_apply program.formed (𝟭 Nat) outer point
      (CompletedPacketContext.snapshot packet))

/-- Finite-set observation is stated separately from the ordered occurrence equation below. -/
theorem profile_future (program : RecursivePacketContinuation.Program)
    (outer : Minerva.Affect.Formation.Tail A)
    {first last : (totalFunctor outer.context).Elements} (arrow : first ⟶ last)
    (packet : ClosedContinuation.Packet) :
    (profile program outer first packet).app arrow =
      ((RecursivePacketContinuation.run program packet).query last.1).toFinset := by
  rw [profile_eq_call]
  exact RecursivePacketContinuation.call_app program outer arrow packet

/-- The original ordered list retains complete snapshots, duplicates, and the unchanged actual Packet. -/
theorem ordered_query (program : RecursivePacketContinuation.Program) (packet : ClosedContinuation.Packet)
    (endpoint : Nat) :
    (RecursivePacketContinuation.run program packet).query endpoint =
      (Nested.queryDen program.formed (CompletedPacketContext.snapshot packet) endpoint).map (Prod.mk packet) :=
  RecursivePacketContinuation.query_run program packet endpoint

/-- A model-supported answer retains a scheduled-source occurrence and the initial generated return equation. -/
theorem profile_actual_occurrence (program : RecursivePacketContinuation.Program)
    (outer : Minerva.Affect.Formation.Tail A)
    {first last : (totalFunctor outer.context).Elements} (arrow : first ⟶ last)
    (packet : ClosedContinuation.Packet) {answer : ResultValues program}
    (member : answer ∈ (profile program outer first packet).app arrow) :
    ∃ event ∈ RecursivePacketContinuation.run program packet,
      event.release ≤ last.1 ∧ event.value = answer ∧ answer.1 = packet ∧
        dependent_sequential.Program.run answer.1.call.program answer.1.call.head answer.1.call.before =
          ok (.Ok packet.completion, packet.after) := by
  have observed := (congrArg (fun supported => answer ∈ supported)
    (profile_future program outer arrow packet)).mp member
  obtain ⟨event, retained, released, same⟩ := Bank.mem_query.mp (List.mem_toFinset.mp observed)
  rcases same with rfl
  exact ⟨event, retained, released, rfl,
    RecursivePacketContinuation.run_packet program packet retained,
    RecursivePacketContinuation.run_actual_return program packet retained⟩

end Minerva.Verification.DependentPayload.Sequential.RecursivePacketModel

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketModel.ResultValues' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketModel.ResultValues

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketModel.inputPoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketModel.inputPoint

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketModel.tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketModel.tag

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketModel.profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketModel.profile

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketModel.profile_eq_call' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketModel.profile_eq_call

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketModel.profile_future' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketModel.profile_future

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketModel.ordered_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketModel.ordered_query

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketModel.profile_actual_occurrence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketModel.profile_actual_occurrence
