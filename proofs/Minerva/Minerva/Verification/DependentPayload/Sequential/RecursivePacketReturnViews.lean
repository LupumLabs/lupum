import Minerva.Integration.OrderedReturnKernel
import Minerva.Verification.DependentPayload.Sequential.RecursiveCanonicalSuppliedPacketModel

/-! Selected displayed answers retain the original Packet and the exact supplied
token. Their parents come from actual cut banks, including delayed and dead-tail
prefixes. Erasing tokens is explicit and yields only an inclusion in model support. -/

namespace Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews

open Aeneas Aeneas.Std Result CategoryTheory MinervaOrder FunctorToTypesSlice
open Minerva.Affect.DependentCode Minerva.Affect.ScheduleBank
open FutureEvidence Refinement
open scoped Classical

set_option backward.isDefEq.respectTransparency false

def snapshotData {ctx : Context} (snapshot : LawfulPackets ctx) : Fin 3 × PacketData ctx :=
  ⟨snapshot.root, snapshot.packets⟩

variable {code : Nested.Code} {formed : Nested.Formed PacketContinuation.context code}
  {packet : ClosedContinuation.Packet}

/-- Observe the whole actual cut without comparing its formation presentation. -/
def cutData (supplied : Nested.Supplied formed (CompletedPacketContext.snapshot packet))
    (depth : Nat) (token : (supplied.take depth).Token) :
    Fin 3 × PacketData (code.prefixContext PacketContinuation.context depth) :=
  snapshotData (cast (congrArg LawfulPackets (code.prefix_finalContext PacketContinuation.context depth))
    ((supplied.take depth).final token))

def parentBank (supplied : Nested.Supplied formed (CompletedPacketContext.snapshot packet))
    (depth : Nat) : Bank (Fin 3 × PacketData (code.prefixContext PacketContinuation.context depth)) :=
  Bank.map (cutData supplied depth) (supplied.take depth).bank

def parentValue (supplied : Nested.Supplied formed (CompletedPacketContext.snapshot packet))
    (depth : Nat) (answer : ClosedContinuation.Packet × supplied.Token) :
    Fin 3 × PacketData (code.prefixContext PacketContinuation.context depth) :=
  cutData supplied depth (supplied.cut depth answer.2)

theorem parentValue_prefix (supplied : Nested.Supplied formed (CompletedPacketContext.snapshot packet))
    (depth : Nat) (answer : ClosedContinuation.Packet × supplied.Token) :
    parentValue supplied depth answer = snapshotData (supplied.prefixSnapshot answer.2 depth) :=
  congrArg snapshotData (supplied.prefix_final answer.2 depth)

theorem mem_raw_query (supplied : Nested.Supplied formed (CompletedPacketContext.snapshot packet))
    (answer : ClosedContinuation.Packet × supplied.Token) (endpoint : Nat) :
    answer ∈ (RecursiveSuppliedPacketModel.run packet supplied).query endpoint ↔
      answer.1 = packet ∧ answer.2 ∈ supplied.bank.query endpoint := by
  rw [RecursiveSuppliedPacketModel.ordered_query]
  constructor
  · intro member
    obtain ⟨token, retained, same⟩ := List.mem_map.mp member
    exact ⟨(congrArg Prod.fst same).symm, congrArg Prod.snd same ▸ retained⟩
  · rintro ⟨same, retained⟩
    exact List.mem_map.mpr ⟨answer.2, retained, Prod.ext same.symm rfl⟩

/-- Complete-token availability includes its actual parent at every lexical cut. -/
theorem parent_available (supplied : Nested.Supplied formed (CompletedPacketContext.snapshot packet))
    (depth endpoint : Nat) (answer : ClosedContinuation.Packet × supplied.Token)
    (member : answer ∈ (RecursiveSuppliedPacketModel.run packet supplied).query endpoint) :
    parentValue supplied depth answer ∈ (parentBank supplied depth).query endpoint := by
  have released := (supplied.mem_query_iff answer.2 endpoint).mp
    ((mem_raw_query supplied answer endpoint).mp member).2
  rw [parentBank, Bank.query_map]
  exact List.mem_map.mpr ⟨supplied.cut depth answer.2,
    ((supplied.take depth).mem_query_iff _ endpoint).mpr
      ((supplied.cut_release_le depth answer.2).trans released), rfl⟩

def Survives (supplied : Nested.Supplied formed (CompletedPacketContext.snapshot packet))
    (depth : Nat) (answer : ClosedContinuation.Packet × supplied.Token) : Prop :=
  Minerva.Integration.OrderedReturnKernel.SourceView.Survives (parentBank supplied depth) id
    (parentValue supplied depth) answer

noncomputable def selected (supplied : Nested.Supplied formed (CompletedPacketContext.snapshot packet))
    (depth : Nat) : Bank (ClosedContinuation.Packet × supplied.Token) :=
  Minerva.Integration.OrderedReturnKernel.SourceView.selected (parentBank supplied depth)
    (RecursiveSuppliedPacketModel.run packet supplied) id (parentValue supplied depth)

theorem selected_query (supplied : Nested.Supplied formed (CompletedPacketContext.snapshot packet))
    (depth endpoint : Nat) :
    (selected supplied depth).query endpoint =
      ((RecursiveSuppliedPacketModel.run packet supplied).query endpoint).filter
        (fun answer => decide (Survives supplied depth answer)) :=
  Minerva.Integration.OrderedReturnKernel.SourceView.selected_query _ _ _ _ endpoint

theorem mem_selected_query (supplied : Nested.Supplied formed (CompletedPacketContext.snapshot packet))
    (depth : Nat) (answer : ClosedContinuation.Packet × supplied.Token) (endpoint : Nat) :
    answer ∈ (selected supplied depth).query endpoint ↔
      answer ∈ (RecursiveSuppliedPacketModel.run packet supplied).query endpoint ∧
        Survives supplied depth answer :=
  Minerva.Integration.OrderedReturnKernel.SourceView.mem_selected_query _ _ _ _ answer endpoint

theorem selected_sublist (supplied : Nested.Supplied formed (CompletedPacketContext.snapshot packet))
    (depth : Nat) : (selected supplied depth).Sublist (RecursiveSuppliedPacketModel.run packet supplied) :=
  Minerva.Integration.OrderedReturnKernel.SourceView.selected_sublist _ _ _ _

theorem selected_query_sublist (supplied : Nested.Supplied formed (CompletedPacketContext.snapshot packet))
    (depth endpoint : Nat) : ((selected supplied depth).query endpoint).Sublist
      ((RecursiveSuppliedPacketModel.run packet supplied).query endpoint) :=
  Minerva.Integration.OrderedReturnKernel.SourceView.selected_query_sublist _ _ _ _ endpoint

theorem selected_singleton (supplied : Nested.Supplied formed (CompletedPacketContext.snapshot packet))
    (depth : Nat) (answer : ClosedContinuation.Packet × supplied.Token) (endpoint : Nat)
    (member : answer ∈ (selected supplied depth).query endpoint) :
    (parentBank supplied depth).behavior endpoint = Behavior.pure (parentValue supplied depth answer) :=
  Minerva.Integration.OrderedReturnKernel.SourceView.selected_singleton _ _ _ _
    (parent_available supplied depth) answer endpoint member

theorem selected_release (supplied : Nested.Supplied formed (CompletedPacketContext.snapshot packet))
    (depth : Nat) (answer : ClosedContinuation.Packet × supplied.Token) (endpoint : Nat)
    (member : answer ∈ (selected supplied depth).query endpoint) :
    supplied.release answer.2 ≤ endpoint :=
  (supplied.mem_query_iff answer.2 endpoint).mp
    ((mem_raw_query supplied answer endpoint).mp ((mem_selected_query supplied depth answer endpoint).mp member).1).2

noncomputable def display (supplied : Nested.Supplied formed (CompletedPacketContext.snapshot packet))
    (depth endpoint : Nat)
    (answer : { answer : ClosedContinuation.Packet × supplied.Token //
      answer ∈ (selected supplied depth).query endpoint }) :
    { answer : ClosedContinuation.Packet × supplied.Token //
      (parentBank supplied depth).behavior endpoint = Behavior.pure (parentValue supplied depth answer) } :=
  Minerva.Integration.OrderedReturnKernel.SourceView.display (parentBank supplied depth)
    (RecursiveSuppliedPacketModel.run packet supplied) id (parentValue supplied depth)
    (parent_available supplied depth) endpoint answer

noncomputable def displayedQuery (supplied : Nested.Supplied formed (CompletedPacketContext.snapshot packet))
    (depth endpoint : Nat) :
    List { answer : ClosedContinuation.Packet × supplied.Token //
      (parentBank supplied depth).behavior endpoint = Behavior.pure (parentValue supplied depth answer) } :=
  Minerva.Integration.OrderedReturnKernel.SourceView.displayedQuery (parentBank supplied depth)
    (RecursiveSuppliedPacketModel.run packet supplied) id (parentValue supplied depth)
    (parent_available supplied depth) endpoint

/-- Erasing only singleton proofs leaves every exact Packet/token in source order. -/
theorem displayedQuery_values (supplied : Nested.Supplied formed (CompletedPacketContext.snapshot packet))
    (depth endpoint : Nat) :
    (displayedQuery supplied depth endpoint).map Subtype.val = (selected supplied depth).query endpoint := by
  have shared := Minerva.Integration.OrderedReturnKernel.SourceView.displayedQuery_values
    (parentBank supplied depth) (RecursiveSuppliedPacketModel.run packet supplied) id
    (parentValue supplied depth) (parent_available supplied depth) endpoint
  change (displayedQuery supplied depth endpoint).map Subtype.val =
    ((selected supplied depth).query endpoint).map id at shared
  exact shared.trans (List.map_id _)

/-- Token erasure is a separate projection from the exact displayed answer. -/
theorem displayedQuery_erase (supplied : Nested.Supplied formed (CompletedPacketContext.snapshot packet))
    (depth endpoint : Nat) :
    (displayedQuery supplied depth endpoint).map
        (fun answer => RecursiveSuppliedPacketModel.erase supplied answer.val) =
      ((selected supplied depth).query endpoint).map (RecursiveSuppliedPacketModel.erase supplied) := by
  have mapped := congrArg (List.map (RecursiveSuppliedPacketModel.erase supplied))
    (displayedQuery_values supplied depth endpoint)
  simpa only [List.map_map, Function.comp_def] using mapped

/-- Selection only removes raw answers; arbitrary model support does not select a token. -/
theorem selected_support {A : Nat ⥤ Type} (program : RecursivePacketContinuation.Program)
    (outer : Minerva.Affect.Formation.Tail A)
    {first last : (totalFunctor outer.context).Elements} (arrow : first ⟶ last)
    (packet : ClosedContinuation.Packet)
    (supplied : Nested.Supplied program.formed (CompletedPacketContext.snapshot packet)) (depth : Nat) :
    (((selected supplied depth).query last.1).map (RecursiveSuppliedPacketModel.erase supplied)).toFinset ⊆
      (RecursivePacketModel.profile program outer first packet).app arrow := by
  rw [RecursiveSuppliedPacketModel.profile_support program outer arrow packet supplied]
  intro answer member
  obtain ⟨original, retained, same⟩ := List.mem_map.mp (List.mem_toFinset.mp member)
  exact List.mem_toFinset.mpr (List.mem_map.mpr
    ⟨original, (selected_query_sublist supplied depth last.1).subset retained, same⟩)

theorem selected_actual_return (supplied : Nested.Supplied formed (CompletedPacketContext.snapshot packet))
    (depth : Nat) (answer : ClosedContinuation.Packet × supplied.Token) (endpoint : Nat)
    (member : answer ∈ (selected supplied depth).query endpoint) :
    answer.1 = packet ∧
      dependent_sequential.Program.run answer.1.call.program answer.1.call.head answer.1.call.before =
        ok (.Ok packet.completion, packet.after) := by
  have same := ((mem_raw_query supplied answer endpoint).mp
    ((mem_selected_query supplied depth answer endpoint).mp member).1).1
  refine ⟨same, ?_⟩
  rw [same]
  exact packet.program_return

/-- The existing equivalence transports this given occurrence, without choosing from support. -/
theorem canonical_given_occurrence (program : RecursivePacketContinuation.Program)
    (packet : ClosedContinuation.Packet) (witness : RecursivePacketOccurrences.Witness program packet)
    (depth endpoint : Nat)
    (member : (packet, witness) ∈ (RecursivePacketOccurrences.run program packet).query endpoint)
    (survives : Survives (Nested.Supplied.canonical program.formed (CompletedPacketContext.snapshot packet)) depth
      (packet, RecursiveCanonicalSuppliedPacketModel.canonicalTokenEquiv program packet witness)) :
    let supplied := Nested.Supplied.canonical program.formed (CompletedPacketContext.snapshot packet)
    let token := RecursiveCanonicalSuppliedPacketModel.canonicalTokenEquiv program packet witness
    (packet, token) ∈ (selected supplied depth).query endpoint ∧
      (RecursiveCanonicalSuppliedPacketModel.canonicalTokenEquiv program packet).symm token = witness ∧
      RecursiveSuppliedPacketModel.erase supplied (packet, token) = (packet, witness.final) ∧
      (∀ cut, supplied.prefixSnapshot token cut = witness.prefix cut) ∧
      supplied.release token = witness.trace.release ∧
      dependent_sequential.Program.run packet.call.program packet.call.head packet.call.before =
        ok (.Ok packet.completion, packet.after) := by
  have retained := RecursiveCanonicalSuppliedPacketModel.canonical_given_token program packet witness endpoint member
  exact ⟨(mem_selected_query _ depth _ endpoint).mpr ⟨retained.1, survives⟩,
    (RecursiveCanonicalSuppliedPacketModel.canonicalTokenEquiv program packet).symm_apply_apply witness,
    retained.2⟩

section Transport

variable {left right : Nested.Supplied formed (CompletedPacketContext.snapshot packet)}

theorem transport_cutData (transport : left.Transport right) (depth : Nat) (token : (left.take depth).Token) :
    cutData right depth (transport.cutEquiv depth token) = cutData left depth token := by
  unfold cutData
  rw [transport.cut_final]

theorem transport_parentBank (transport : left.Transport right) (depth : Nat) :
    parentBank right depth = parentBank left depth := by
  rw [parentBank, ← transport.cut_bank depth, Bank.map_map]
  apply congrArg (fun function => Bank.map function (left.take depth).bank)
  funext token
  exact transport_cutData transport depth token

theorem transport_parentValue (transport : left.Transport right) (depth : Nat)
    (answer : ClosedContinuation.Packet × left.Token) :
    parentValue right depth (RecursiveSuppliedPacketModel.transportTaggedEquiv transport answer) =
      parentValue left depth answer := by
  change cutData right depth (right.cut depth (transport.tokenEquiv answer.2)) = _
  rw [← transport.cut]
  exact transport_cutData transport depth (left.cut depth answer.2)

/-- Selection commutes with the exact tagged-token map through its parent projection. -/
theorem transport_selected (transport : left.Transport right) (depth : Nat) :
    Bank.map (RecursiveSuppliedPacketModel.transportTaggedEquiv transport) (selected left depth) =
      selected right depth := by
  unfold selected
  rw [transport_parentBank transport depth]
  have mapped := Minerva.Integration.OrderedReturnKernel.SourceView.selected_map
    (parentBank left depth) (RecursiveSuppliedPacketModel.run packet left) id id
    (parentValue left depth) (parentValue right depth)
    (RecursiveSuppliedPacketModel.transportTaggedEquiv transport) (transport_parentValue transport depth)
  rw [RecursiveSuppliedPacketModel.transport_bank transport] at mapped
  exact mapped

theorem transport_selected_query (transport : left.Transport right) (depth endpoint : Nat) :
    ((selected left depth).query endpoint).map (RecursiveSuppliedPacketModel.transportTaggedEquiv transport) =
      (selected right depth).query endpoint := by
  rw [← Bank.query_map, transport_selected transport depth]

/-- Displayed proof erasure commutes with transport while preserving the exact tokens. -/
theorem transport_displayedQuery_values (transport : left.Transport right) (depth endpoint : Nat) :
    ((displayedQuery left depth endpoint).map Subtype.val).map
        (RecursiveSuppliedPacketModel.transportTaggedEquiv transport) =
      (displayedQuery right depth endpoint).map Subtype.val := by
  rw [displayedQuery_values, displayedQuery_values, transport_selected_query transport depth endpoint]

end Transport

end Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews.snapshotData' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews.snapshotData

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews.cutData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews.cutData

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews.parentBank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews.parentBank

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews.parentValue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews.parentValue

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews.parentValue_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews.parentValue_prefix

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews.mem_raw_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews.mem_raw_query

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews.parent_available' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews.parent_available

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews.Survives' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews.Survives

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews.selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews.selected

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews.selected_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews.selected_query

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews.mem_selected_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews.mem_selected_query

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews.selected_sublist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews.selected_sublist

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews.selected_query_sublist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews.selected_query_sublist

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews.selected_singleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews.selected_singleton

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews.selected_release' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews.selected_release

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews.display' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews.display

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews.displayedQuery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews.displayedQuery

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews.displayedQuery_values' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews.displayedQuery_values

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews.displayedQuery_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews.displayedQuery_erase

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews.selected_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews.selected_support

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews.selected_actual_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews.selected_actual_return

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews.canonical_given_occurrence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews.canonical_given_occurrence

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews.transport_cutData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews.transport_cutData

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews.transport_parentBank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews.transport_parentBank

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews.transport_parentValue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews.transport_parentValue

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews.transport_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews.transport_selected

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews.transport_selected_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews.transport_selected_query

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews.transport_displayedQuery_values' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews.transport_displayedQuery_values
