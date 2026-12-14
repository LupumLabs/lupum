import Minerva.Affect.DependentCode.NestedSuppliedHeadRewriteSubstitution
import Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModel

/-! The two concrete transformed routes retain a given supplied occurrence and
the original generated-return Packet. Later answers remain logical. -/

namespace Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitution

open Aeneas Aeneas.Std Result CategoryTheory MinervaOrder FunctorToTypesSlice
open Minerva.Affect.DependentCode Minerva.Affect.ScheduleBank
open FutureEvidence Refinement
open scoped Classical

set_option backward.isDefEq.respectTransparency false

variable {target : Context} {family : Family} {origin : Expr}
  {code : Scheduled.Code} {continuation : Nested.Code}
  {annotation : Has target origin (.read family.domain)}
  {prescribed : Scheduled.Formed target family origin code}
  {body : Nested.Formed (target ++ [⟨family, origin⟩]) continuation}

def comparison (σ : TypedSubst PacketContinuation.context target) (packet : ClosedContinuation.Packet)
    (supplied : Nested.Supplied (.call annotation prescribed body)
      (Nested.pullSnapshot σ (CompletedPacketContext.snapshot packet))) :
    (ClosedContinuation.Packet × (supplied.substThenReassociateHead σ (CompletedPacketContext.snapshot packet)).Token) ≃
      (ClosedContinuation.Packet × (supplied.reassociateHeadThenSubst σ (CompletedPacketContext.snapshot packet)).Token) :=
  Equiv.prodCongr (Equiv.refl _) (supplied.reassociateHeadSubstEquiv σ (CompletedPacketContext.snapshot packet))

theorem ordered_query (σ : TypedSubst PacketContinuation.context target) (packet : ClosedContinuation.Packet)
    (supplied : Nested.Supplied (.call annotation prescribed body)
      (Nested.pullSnapshot σ (CompletedPacketContext.snapshot packet))) (endpoint : Nat) :
    ((RecursiveSuppliedPacketModel.run packet
        (supplied.substThenReassociateHead σ (CompletedPacketContext.snapshot packet))).query endpoint).map
        (comparison σ packet supplied) =
      (RecursiveSuppliedPacketModel.run packet
        (supplied.reassociateHeadThenSubst σ (CompletedPacketContext.snapshot packet))).query endpoint := by
  have transported := RecursiveSuppliedPacketModel.transport_query
    (supplied.reassociateHeadSubstTransport σ (CompletedPacketContext.snapshot packet)) endpoint
  simpa only [RecursiveSuppliedPacketModel.transportTaggedEquiv,
    supplied.reassociateHeadSubstTransport_tokenEquiv, comparison] using transported

theorem observations (σ : TypedSubst PacketContinuation.context target) (packet : ClosedContinuation.Packet)
    (supplied : Nested.Supplied (.call annotation prescribed body)
      (Nested.pullSnapshot σ (CompletedPacketContext.snapshot packet))) (endpoint : Nat) :
    ((RecursiveSuppliedPacketModel.run packet
        (supplied.reassociateHeadThenSubst σ (CompletedPacketContext.snapshot packet))).query endpoint).map
        (RecursiveSuppliedPacketModel.erase
          (supplied.reassociateHeadThenSubst σ (CompletedPacketContext.snapshot packet))) =
      ((RecursiveSuppliedPacketModel.run packet
        (supplied.substThenReassociateHead σ (CompletedPacketContext.snapshot packet))).query endpoint).map
        (RecursiveSuppliedPacketModel.erase
          (supplied.substThenReassociateHead σ (CompletedPacketContext.snapshot packet))) := by
  exact RecursiveSuppliedPacketModel.transport_observations
    (supplied.reassociateHeadSubstTransport σ (CompletedPacketContext.snapshot packet)) endpoint

private def composedTransport (σ : TypedSubst PacketContinuation.context target) (packet : ClosedContinuation.Packet)
    (supplied : Nested.Supplied (.call annotation prescribed body)
      (Nested.pullSnapshot σ (CompletedPacketContext.snapshot packet))) :
    (supplied.subst σ (CompletedPacketContext.snapshot packet)).Transport
      (supplied.reassociateHeadThenSubst σ (CompletedPacketContext.snapshot packet)) :=
  (supplied.subst σ (CompletedPacketContext.snapshot packet)).reassociateHeadTransport.trans
    (supplied.reassociateHeadSubstTransport σ (CompletedPacketContext.snapshot packet))

private theorem composedTransport_tokenEquiv (σ : TypedSubst PacketContinuation.context target)
    (packet : ClosedContinuation.Packet)
    (supplied : Nested.Supplied (.call annotation prescribed body)
      (Nested.pullSnapshot σ (CompletedPacketContext.snapshot packet))) :
    (composedTransport σ packet supplied).tokenEquiv =
      (supplied.subst σ (CompletedPacketContext.snapshot packet)).reassociateHeadEquiv.trans
        (supplied.reassociateHeadSubstEquiv σ (CompletedPacketContext.snapshot packet)) := by
  rw [composedTransport, Nested.Supplied.Transport.trans_tokenEquiv,
    Nested.Supplied.reassociateHeadTransport_tokenEquiv, Nested.Supplied.reassociateHeadSubstTransport_tokenEquiv]

theorem given_token (σ : TypedSubst PacketContinuation.context target) (packet : ClosedContinuation.Packet)
    (supplied : Nested.Supplied (.call annotation prescribed body)
      (Nested.pullSnapshot σ (CompletedPacketContext.snapshot packet)))
    (token : (supplied.subst σ (CompletedPacketContext.snapshot packet)).Token) (endpoint : Nat)
    (member : token ∈ (supplied.subst σ (CompletedPacketContext.snapshot packet)).bank.query endpoint) :
    let snapshot := CompletedPacketContext.snapshot packet
    let S := supplied.subst σ snapshot
    let A := supplied.reassociateHeadThenSubst σ snapshot
    let B := supplied.substThenReassociateHead σ snapshot
    let rewritten := S.reassociateHeadEquiv token
    let compared := supplied.reassociateHeadSubstEquiv σ snapshot rewritten
    (packet, compared) ∈ (RecursiveSuppliedPacketModel.run packet A).query endpoint ∧
      RecursiveSuppliedPacketModel.erase A (packet, compared) = (packet, S.final token) ∧
      (∀ depth, A.prefixSnapshot compared depth = S.prefixSnapshot token depth) ∧
      (∀ depth, supplied.reassociateHeadSubstCutEquiv σ snapshot depth (B.cut depth rewritten) =
        A.cut depth compared) ∧
      A.release compared = S.release token ∧
      dependent_sequential.Program.run packet.call.program packet.call.head packet.call.before =
        ok (.Ok packet.completion, packet.after) := by
  dsimp only
  let transport := composedTransport σ packet supplied
  have mapped := congrArg (fun equivalence => equivalence token) (composedTransport_tokenEquiv σ packet supplied)
  change transport.tokenEquiv token =
    supplied.reassociateHeadSubstEquiv σ (CompletedPacketContext.snapshot packet)
      ((supplied.subst σ (CompletedPacketContext.snapshot packet)).reassociateHeadEquiv token) at mapped
  simp only [← mapped]
  have retained := RecursiveSuppliedPacketModel.transport_given_token transport token endpoint member
  refine ⟨retained.2.1, retained.2.2.1, transport.prefix token, ?_, transport.release token, retained.2.2.2⟩
  intro depth
  rw [mapped]
  have cuts := (supplied.reassociateHeadSubstTransport σ (CompletedPacketContext.snapshot packet)).cut
    ((supplied.subst σ (CompletedPacketContext.snapshot packet)).reassociateHeadEquiv token) depth
  rw [supplied.reassociateHeadSubstTransport_tokenEquiv σ (CompletedPacketContext.snapshot packet)] at cuts
  exact cuts

/-- The selected model answer is observed at the same actual packet snapshot on both routes. -/
theorem model_given_token {V : Nat ⥤ Type}
    (σ : TypedSubst PacketContinuation.context target) (packet : ClosedContinuation.Packet)
    (supplied : Nested.Supplied (.call annotation prescribed body)
      (Nested.pullSnapshot σ (CompletedPacketContext.snapshot packet)))
    (outer : Minerva.Affect.Formation.Tail V)
    {first last : (totalFunctor outer.context).Elements} (arrow : first ⟶ last)
    (token : (supplied.subst σ (CompletedPacketContext.snapshot packet)).Token)
    (member : token ∈ (supplied.subst σ (CompletedPacketContext.snapshot packet)).bank.query last.1) :
    let snapshot := CompletedPacketContext.snapshot packet
    let program : RecursivePacketContinuation.Program :=
      ⟨(Nested.Code.call family origin code continuation).subst σ.data,
        σ.sourceFormed, (Nested.Formed.call annotation prescribed body).subst σ⟩
    let S := supplied.subst σ snapshot
    let A := supplied.reassociateHeadThenSubst σ snapshot
    let compared := supplied.reassociateHeadSubstEquiv σ snapshot (S.reassociateHeadEquiv token)
    (packet, A.final compared) ∈ (RecursivePacketModel.profile program outer first packet).app arrow ∧
      dependent_sequential.Program.run packet.call.program packet.call.head packet.call.before =
        ok (.Ok packet.completion, packet.after) := by
  dsimp only
  let program : RecursivePacketContinuation.Program :=
    ⟨(Nested.Code.call family origin code continuation).subst σ.data,
      σ.sourceFormed, (Nested.Formed.call annotation prescribed body).subst σ⟩
  have supported := RecursiveSuppliedPacketModel.transport_model_given_token program outer arrow
    (composedTransport σ packet supplied) token member
  rw [composedTransport_tokenEquiv] at supported
  exact supported

end Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitution

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitution.comparison' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitution.comparison

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitution.ordered_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitution.ordered_query

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitution.observations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitution.observations

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitution.given_token' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitution.given_token

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitution.model_given_token' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitution.model_given_token
