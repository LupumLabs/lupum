import Minerva.Affect.DependentCode.NestedSuppliedHeadRewrites
import Minerva.Affect.DependentCode.NestedSuppliedTransport
import Minerva.Verification.DependentPayload.Sequential.RecursivePacketModel

/-! Supplied logical tokens retain the existing generated-return Packet.
Rewriting their head transports the given token and its dependent plan. -/

namespace Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModel

open Aeneas Aeneas.Std Result CategoryTheory MinervaOrder FunctorToTypesSlice
open Minerva.Affect.DependentCode Minerva.Affect.ScheduleBank
open FutureEvidence Refinement
open scoped Classical

set_option backward.isDefEq.respectTransparency false

variable {code : Nested.Code} {formed : Nested.Formed PacketContinuation.context code}

private theorem mapped_support {α β : Type} [DecidableEq α] [DecidableEq β]
    (values : List α) (function : α → β) :
    (values.map function).toFinset = values.toFinset.image function := by
  ext value
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]

def run (packet : ClosedContinuation.Packet)
    (supplied : Nested.Supplied formed (CompletedPacketContext.snapshot packet)) :
    Bank (ClosedContinuation.Packet × supplied.Token) :=
  Bank.map (Prod.mk packet) supplied.bank

def erase {packet : ClosedContinuation.Packet}
    (supplied : Nested.Supplied formed (CompletedPacketContext.snapshot packet))
    (answer : ClosedContinuation.Packet × supplied.Token) :
    ClosedContinuation.Packet × LawfulPackets (code.finalContext PacketContinuation.context) :=
  ⟨answer.1, supplied.final answer.2⟩

theorem ordered_query (packet : ClosedContinuation.Packet)
    (supplied : Nested.Supplied formed (CompletedPacketContext.snapshot packet)) (endpoint : Nat) :
    (run packet supplied).query endpoint = (supplied.bank.query endpoint).map (Prod.mk packet) :=
  Bank.query_map _ _ _

/-- Compatibility supplies model support, while the supplied list retains its own order and multiplicities. -/
theorem profile_support {A : Nat ⥤ Type} (program : RecursivePacketContinuation.Program)
    (outer : Minerva.Affect.Formation.Tail A)
    {first last : (totalFunctor outer.context).Elements} (arrow : first ⟶ last)
    (packet : ClosedContinuation.Packet)
    (supplied : Nested.Supplied program.formed (CompletedPacketContext.snapshot packet)) :
    (RecursivePacketModel.profile program outer first packet).app arrow =
      (((run packet supplied).query last.1).map (erase supplied)).toFinset := by
  rw [RecursivePacketModel.profile_future, RecursivePacketContinuation.query_run,
    ordered_query, List.map_map]
  have compatible := congrArg (fun support => support.image (Prod.mk packet))
    (supplied.compatible_support last.1)
  simpa only [mapped_support, Finset.image_image, Function.comp_def, erase] using compatible.symm

theorem run_actual_return (packet : ClosedContinuation.Packet)
    (supplied : Nested.Supplied formed (CompletedPacketContext.snapshot packet))
    {event : Event (ClosedContinuation.Packet × supplied.Token)}
    (member : event ∈ run packet supplied) :
    event.value.1 = packet ∧
      dependent_sequential.Program.run event.value.1.call.program event.value.1.call.head
        event.value.1.call.before = ok (.Ok packet.completion, packet.after) := by
  obtain ⟨original, _, same⟩ := List.mem_map.mp member
  have retained := (congrArg (fun item => item.value.1) same).symm
  exact ⟨retained, retained ▸ packet.program_return⟩

/-- A model answer has an actual token of this supplied plan and the original generated caller equation. -/
theorem profile_actual_token {A : Nat ⥤ Type} (program : RecursivePacketContinuation.Program)
    (outer : Minerva.Affect.Formation.Tail A)
    {first last : (totalFunctor outer.context).Elements} (arrow : first ⟶ last)
    (packet : ClosedContinuation.Packet)
    (supplied : Nested.Supplied program.formed (CompletedPacketContext.snapshot packet))
    {answer : RecursivePacketModel.ResultValues program}
    (member : answer ∈ (RecursivePacketModel.profile program outer first packet).app arrow) :
    ∃ token ∈ supplied.bank.query last.1, answer = (packet, supplied.final token) ∧
      dependent_sequential.Program.run packet.call.program packet.call.head packet.call.before =
        ok (.Ok packet.completion, packet.after) := by
  rw [profile_support program outer arrow packet supplied] at member
  obtain ⟨tagged, retained, same⟩ := List.mem_map.mp (List.mem_toFinset.mp member)
  rw [ordered_query] at retained
  obtain ⟨token, tokenMember, rfl⟩ := List.mem_map.mp retained
  exact ⟨token, tokenMember, same.symm, packet.program_return⟩

/-- A given supplied token has the model answer tagged by the same initial Packet. -/
theorem token_model_support {A : Nat ⥤ Type} (program : RecursivePacketContinuation.Program)
    (outer : Minerva.Affect.Formation.Tail A)
    {first last : (totalFunctor outer.context).Elements} (arrow : first ⟶ last)
    (packet : ClosedContinuation.Packet)
    (supplied : Nested.Supplied program.formed (CompletedPacketContext.snapshot packet))
    (token : supplied.Token) (member : token ∈ supplied.bank.query last.1) :
    (packet, supplied.final token) ∈ (RecursivePacketModel.profile program outer first packet).app arrow ∧
      dependent_sequential.Program.run packet.call.program packet.call.head packet.call.before =
        ok (.Ok packet.completion, packet.after) := by
  constructor
  · rw [profile_support program outer arrow packet supplied, ordered_query, List.map_map]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨token, member, rfl⟩)
  · exact packet.program_return

section Transport

variable {packet : ClosedContinuation.Packet}
  {left right : Nested.Supplied formed (CompletedPacketContext.snapshot packet)}

/-- Transport changes only the logical token; every row retains its captured Packet. -/
def transportTaggedEquiv (transport : Nested.Supplied.Transport left right) :
    (ClosedContinuation.Packet × left.Token) ≃ (ClosedContinuation.Packet × right.Token) :=
  Equiv.prodCongr (Equiv.refl _) transport.tokenEquiv

theorem transport_bank (transport : Nested.Supplied.Transport left right) :
    Bank.map (transportTaggedEquiv transport) (run packet left) = run packet right := by
  rw [run, run, ← transport.bank, Bank.map_map, Bank.map_map]
  rfl

theorem transport_query (transport : Nested.Supplied.Transport left right) (endpoint : Nat) :
    ((run packet left).query endpoint).map (transportTaggedEquiv transport) =
      (run packet right).query endpoint := by
  rw [← Bank.query_map, transport_bank]

theorem transport_erase (transport : Nested.Supplied.Transport left right)
    (answer : ClosedContinuation.Packet × left.Token) :
    erase right (transportTaggedEquiv transport answer) = erase left answer :=
  Prod.ext rfl (transport.final answer.2)

theorem transport_observations (transport : Nested.Supplied.Transport left right) (endpoint : Nat) :
    ((run packet right).query endpoint).map (erase right) =
      ((run packet left).query endpoint).map (erase left) := by
  rw [← transport_query transport endpoint, List.map_map]
  exact List.map_congr_left (fun answer _ => transport_erase transport answer)

/-- Cut maps include parents whose remaining supplied program has no complete token. -/
def transportCutTaggedEquiv (transport : Nested.Supplied.Transport left right) (depth : Nat) :
    (ClosedContinuation.Packet × (left.take depth).Token) ≃
      (ClosedContinuation.Packet × (right.take depth).Token) :=
  Equiv.prodCongr (Equiv.refl _) (transport.cutEquiv depth)

theorem transport_cut_bank (transport : Nested.Supplied.Transport left right) (depth : Nat) :
    Bank.map (transportCutTaggedEquiv transport depth) (run packet (left.take depth)) =
      run packet (right.take depth) := by
  rw [run, run, ← transport.cut_bank depth, Bank.map_map, Bank.map_map]
  rfl

theorem transport_cut_query (transport : Nested.Supplied.Transport left right) (depth endpoint : Nat) :
    ((run packet (left.take depth)).query endpoint).map (transportCutTaggedEquiv transport depth) =
      (run packet (right.take depth)).query endpoint := by
  rw [← Bank.query_map, transport_cut_bank]

/-- Restriction commutes for every cut row, without requiring a complete descendant. -/
theorem transport_cut_naturality (transport : Nested.Supplied.Transport left right)
    {first last : Nat} (bounded : first ≤ last)
    (answer : ClosedContinuation.Packet × (left.take last).Token) :
    ((transportCutTaggedEquiv transport last answer).1,
        right.restrictCut first last bounded (transportCutTaggedEquiv transport last answer).2) =
      transportCutTaggedEquiv transport first
        (answer.1, left.restrictCut first last bounded answer.2) :=
  Prod.ext rfl (transport.naturality bounded answer.2)

/-- The given token reaches the new ordered bank and keeps the original native caller. -/
theorem transport_given_token (transport : Nested.Supplied.Transport left right)
    (token : left.Token) (endpoint : Nat) (member : token ∈ left.bank.query endpoint) :
    transport.tokenEquiv token ∈ right.bank.query endpoint ∧
      (packet, transport.tokenEquiv token) ∈ (run packet right).query endpoint ∧
      erase right (packet, transport.tokenEquiv token) = (packet, left.final token) ∧
      dependent_sequential.Program.run packet.call.program packet.call.head packet.call.before =
        ok (.Ok packet.completion, packet.after) := by
  have retained : transport.tokenEquiv token ∈ right.bank.query endpoint := by
    rw [← transport.query endpoint]
    exact List.mem_map.mpr ⟨token, member, rfl⟩
  refine ⟨retained, ?_, Prod.ext rfl (transport.final token), packet.program_return⟩
  rw [ordered_query]
  exact List.mem_map.mpr ⟨_, retained, rfl⟩

end Transport

/-- Model support follows the exact mapped token, rather than a token selected from support. -/
theorem transport_model_given_token {A : Nat ⥤ Type} (program : RecursivePacketContinuation.Program)
    (outer : Minerva.Affect.Formation.Tail A)
    {first last : (totalFunctor outer.context).Elements} (arrow : first ⟶ last)
    {packet : ClosedContinuation.Packet}
    {left right : Nested.Supplied program.formed (CompletedPacketContext.snapshot packet)}
    (transport : Nested.Supplied.Transport left right) (token : left.Token)
    (member : token ∈ left.bank.query last.1) :
    (packet, right.final (transport.tokenEquiv token)) ∈
        (RecursivePacketModel.profile program outer first packet).app arrow ∧
      dependent_sequential.Program.run packet.call.program packet.call.head packet.call.before =
        ok (.Ok packet.completion, packet.after) :=
  token_model_support program outer arrow packet right (transport.tokenEquiv token)
    (transport_given_token transport token last.1 member).1

section Head

variable {family : Family} {origin : Expr} {source : Scheduled.Code} {continuation : Nested.Code}
  {annotation : Has PacketContinuation.context origin (.read family.domain)}
  {prescribed : Scheduled.Formed PacketContinuation.context family origin source}
  {body : Nested.Formed (PacketContinuation.context ++ [⟨family, origin⟩]) continuation}
  {packet : ClosedContinuation.Packet}

def rewriteToken
    (supplied : Nested.Supplied (.call annotation prescribed body) (CompletedPacketContext.snapshot packet)) :
    (ClosedContinuation.Packet × supplied.Token) ≃
      (ClosedContinuation.Packet × supplied.reassociateHead.Token) :=
  Equiv.prodCongr (Equiv.refl _) supplied.reassociateHeadEquiv

theorem rewrite_query
    (supplied : Nested.Supplied (.call annotation prescribed body) (CompletedPacketContext.snapshot packet))
    (endpoint : Nat) :
    ((run packet supplied).query endpoint).map (rewriteToken supplied) =
      (run packet supplied.reassociateHead).query endpoint := by
  have transported := transport_query supplied.reassociateHeadTransport endpoint
  simpa only [transportTaggedEquiv, supplied.reassociateHeadTransport_tokenEquiv, rewriteToken]
    using transported

theorem rewrite_erase
    (supplied : Nested.Supplied (.call annotation prescribed body) (CompletedPacketContext.snapshot packet))
    (answer : ClosedContinuation.Packet × supplied.Token) :
    erase supplied.reassociateHead (rewriteToken supplied answer) = erase supplied answer := by
  have transported := transport_erase supplied.reassociateHeadTransport answer
  simpa only [transportTaggedEquiv, supplied.reassociateHeadTransport_tokenEquiv, rewriteToken]
    using transported

theorem rewrite_observations
    (supplied : Nested.Supplied (.call annotation prescribed body) (CompletedPacketContext.snapshot packet))
    (endpoint : Nat) :
    ((run packet supplied.reassociateHead).query endpoint).map (erase supplied.reassociateHead) =
      ((run packet supplied).query endpoint).map (erase supplied) := by
  exact transport_observations supplied.reassociateHeadTransport endpoint

/-- The given occurrence keeps its caller, every cut, full lexical prefix, release, and final snapshot. -/
theorem rewrite_given_token
    (supplied : Nested.Supplied (.call annotation prescribed body) (CompletedPacketContext.snapshot packet))
    (token : supplied.Token) (endpoint : Nat) (member : token ∈ supplied.bank.query endpoint) :
    (packet, supplied.reassociateHeadEquiv token) ∈ (run packet supplied.reassociateHead).query endpoint ∧
      supplied.reassociateHeadEquiv.symm (supplied.reassociateHeadEquiv token) = token ∧
      supplied.reassociateHead.release (supplied.reassociateHeadEquiv token) = supplied.release token ∧
      (∀ depth, supplied.reassociateHeadCutEquiv depth (supplied.cut depth token) =
        supplied.reassociateHead.cut depth (supplied.reassociateHeadEquiv token)) ∧
      (∀ depth, supplied.reassociateHead.prefixSnapshot (supplied.reassociateHeadEquiv token) depth =
        supplied.prefixSnapshot token depth) ∧
      erase supplied.reassociateHead (packet, supplied.reassociateHeadEquiv token) = (packet, supplied.final token) ∧
      dependent_sequential.Program.run packet.call.program packet.call.head packet.call.before =
        ok (.Ok packet.completion, packet.after) := by
  let transport := supplied.reassociateHeadTransport
  have retained := transport_given_token transport token endpoint member
  have released := transport.release token
  have cut := transport.cut token
  have prefixes := transport.prefix token
  dsimp only [transport] at retained released cut prefixes
  rw [supplied.reassociateHeadTransport_tokenEquiv] at retained released cut prefixes
  exact ⟨retained.2.1, supplied.reassociateHeadEquiv.symm_apply_apply token, released,
    cut, prefixes, retained.2.2.1, retained.2.2.2⟩

end Head

end Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModel

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModel.run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModel.run

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModel.erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModel.erase

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModel.ordered_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModel.ordered_query

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModel.profile_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModel.profile_support

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModel.run_actual_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModel.run_actual_return

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModel.profile_actual_token' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModel.profile_actual_token

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModel.token_model_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModel.token_model_support

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModel.transportTaggedEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModel.transportTaggedEquiv

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModel.transport_bank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModel.transport_bank

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModel.transport_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModel.transport_query

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModel.transport_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModel.transport_erase

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModel.transport_observations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModel.transport_observations

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModel.transportCutTaggedEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModel.transportCutTaggedEquiv

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModel.transport_cut_bank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModel.transport_cut_bank

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModel.transport_cut_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModel.transport_cut_query

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModel.transport_cut_naturality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModel.transport_cut_naturality

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModel.transport_given_token' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModel.transport_given_token

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModel.transport_model_given_token' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModel.transport_model_given_token

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModel.rewriteToken' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModel.rewriteToken

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModel.rewrite_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModel.rewrite_query

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModel.rewrite_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModel.rewrite_erase

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModel.rewrite_observations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModel.rewrite_observations

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModel.rewrite_given_token' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModel.rewrite_given_token
