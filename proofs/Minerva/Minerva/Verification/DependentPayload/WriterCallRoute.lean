import Minerva.Verification.DependentPayload.WriterCorrespondence
import Minerva.Verification.Issy.LifecycleOrigins

/-! A closed syntactic certificate for the retained `write_from_retiring` caller.

The Horatio projector checks the complete caller, including cleanup trees, before
constructing this evidence. Its decoding, source contact, and sealed-shape digest
remain trusted. These propositions check the emitted route independently; they
do not interpret native execution, permissions, inference regions, or destructors.
Exact types and cleanup syntax remain in the companion typed context. Numeric
region occurrences below are retained names, not equations between lifetimes.
-/

namespace Minerva.Verification.DependentPayload.WriterCallRoute

inductive Mode where
  | copy | move | reserved
  deriving DecidableEq

inductive Source where
  | local (slot : Nat)
  | dereference (slot : Nat)
  | payload (slot declaration variant field : Nat)
  deriving DecidableEq

structure LinkShape where
  mode : Mode
  source : Source
  destination : Nat
  deriving DecidableEq

structure Link where
  statement : Nat
  shape : LinkShape

structure CallSite where
  statement : Nat
  callee : Nat
  arguments : List Nat
  destination : Nat
  regions : List Nat
  /-- Normalized source-type roles: parameter S, u32, parameter X. The
  companion context retains the complete original instantiated type syntax. -/
  typeArguments : List Nat

structure ResultMatch where
  statement : Nat
  scrutinee : Nat
  variants : List Nat
  hasFallback : Bool

structure AggregateShape where
  destination : Nat
  declaration : Nat
  variant : Nat
  moved : List Nat
  deriving DecidableEq

structure Aggregate where
  statement : Nat
  shape : AggregateShape

/-- Source coordinates only. This introduces no writer, packet, or owner value. -/
structure Evidence where
  caller : Nat
  accessorDeclaration : Nat
  producerDeclaration : Nat
  writerDeclaration : Nat
  resultDeclaration : Nat
  /-- Roles 0..18: return, five arguments, store, accessor receiver, producer
  result, five producer operands, Ok payload, write result, write receiver,
  Err payload, Err operand. Temporary slots may be coherently renamed. -/
  slots : List Nat
  links : List Link
  accessor : CallSite
  producer : CallSite
  writer : CallSite
  resultMatch : ResultMatch
  aggregates : List Aggregate
  /-- Actual body-region names in the projector's deterministic occurrence order. -/
  regionNames : List Nat
  boundBodyRegions : Nat
  /-- Digest of the complete reviewed structural profile after nominal and
  coordinate normalization. Computing this digest is a projector obligation. -/
  shapeSha256 : String

def slot (evidence : Evidence) (role : Nat) : Nat := evidence.slots[role]?.getD 0

def region (evidence : Evidence) (role : Nat) : Nat := evidence.regionNames[role]?.getD 0

def expectedLinks (e : Evidence) : List LinkShape :=
  [⟨.reserved, .dereference (slot e 5), slot e 7⟩,
   ⟨.copy, .local (slot e 1), slot e 9⟩,
   ⟨.copy, .local (slot e 2), slot e 10⟩,
   ⟨.copy, .local (slot e 3), slot e 11⟩,
   ⟨.reserved, .dereference (slot e 4), slot e 12⟩,
   ⟨.reserved, .dereference (slot e 6), slot e 13⟩,
   ⟨.move, .payload (slot e 8) e.resultDeclaration 0 0, slot e 14⟩,
   ⟨.move, .local (slot e 14), slot e 16⟩,
   ⟨.move, .payload (slot e 8) e.resultDeclaration 1 0, slot e 17⟩,
   ⟨.move, .local (slot e 17), slot e 18⟩]

def expectedAggregates (e : Evidence) : List AggregateShape :=
  [⟨slot e 0, e.resultDeclaration, 0, [slot e 15]⟩,
   ⟨slot e 0, e.resultDeclaration, 1, [slot e 18]⟩]

def observedStatements (e : Evidence) : List Nat :=
  e.links.map Link.statement ++ [e.accessor.statement, e.producer.statement,
    e.writer.statement, e.resultMatch.statement] ++ e.aggregates.map Aggregate.statement

/-- The reviewed complete structural profile, not an arbitrary caller-supplied pin. -/
def approvedShape : String := "6d66ae2d9563682ed3dba3845bd163616c68a8745c3faa01532b4087876932ef"

/-- A deliberately closed route predicate. No other branch or operation is
admitted by the projector's sealed whole-body profile. -/
def Accepted (e : Evidence) : Prop :=
  e.slots.length = 19 ∧ e.slots.Nodup ∧
  e.slots.take 6 = [0, 1, 2, 3, 4, 5] ∧
  [e.caller, e.accessorDeclaration, e.producerDeclaration, e.writerDeclaration].Nodup ∧
  (e.links.map Link.shape = expectedLinks e) ∧
  e.accessor.callee = e.accessorDeclaration ∧
  e.accessor.arguments = [slot e 7] ∧ e.accessor.destination = slot e 6 ∧
  e.accessor.typeArguments = [0, 1, 2] ∧
  e.producer.callee = e.producerDeclaration ∧
  e.producer.arguments = [slot e 9, slot e 10, slot e 11, slot e 12, slot e 13] ∧
  e.producer.destination = slot e 8 ∧ e.producer.typeArguments = [] ∧
  e.writer.callee = e.writerDeclaration ∧
  e.writer.arguments = [slot e 16] ∧ e.writer.destination = slot e 15 ∧
  e.writer.typeArguments = [] ∧
  e.resultMatch.scrutinee = slot e 8 ∧ e.resultMatch.variants = [0, 1] ∧
  e.resultMatch.hasFallback = false ∧
  e.aggregates.map Aggregate.shape = expectedAggregates e ∧
  e.regionNames.length = 41 ∧ e.regionNames.Nodup ∧
  e.regionNames.all (fun regionName : Nat => decide (regionName < e.boundBodyRegions)) = true ∧
  e.accessor.regions = [region e 17, region e 18, region e 19] ∧
  e.producer.regions = [region e 20, region e 21] ∧
  e.writer.regions = [region e 23] ∧
  (observedStatements e).Nodup ∧ e.shapeSha256 = approvedShape

instance (e : Evidence) : Decidable (Accepted e) := by
  unfold Accepted
  infer_instance

/-- Acceptance checks local and projection identity. No scalar comparison occurs. -/
theorem accepted_links (e : Evidence) (accepted : Accepted e) :
    e.links.map Link.shape = expectedLinks e := accepted.2.2.2.2.1

/-- Accepted routes use the actual accessor destination and exactly the selected
producer Ok payload as the write receiver, with the reviewed Err construction. -/
theorem accepted_route (e : Evidence) (accepted : Accepted e) :
    e.links.map Link.shape = expectedLinks e ∧
    e.accessor.destination = slot e 6 ∧
    e.producer.arguments = [slot e 9, slot e 10, slot e 11, slot e 12, slot e 13] ∧
    e.writer.arguments = [slot e 16] ∧
    e.aggregates.map Aggregate.shape = expectedAggregates e := by
  rcases accepted with ⟨_, _, _, _, links, _, _, destination, _, _, arguments,
    _, _, _, receiver, _, _, _, _, _, aggregates, _⟩
  exact ⟨links, destination, arguments, receiver, aggregates⟩

/-- The nominal opaque accessor summary is imported explicitly. Source and impl
identity binding to this summary is the projector/runner's obligation. -/
def AccessorSummary (e : Evidence) (calls : Minerva.Verification.Issy.BorrowOrigins.Calls)
    (references : Minerva.Verification.Issy.BorrowOrigins.References) : Prop :=
  ∀ receiver, calls e.accessorDeclaration receiver =
    Minerva.Verification.Issy.BorrowOrigins.evaluate Issy.Lifecycle.ReferenceBodies.retiring
      (Minerva.Verification.Issy.LifecycleOrigins.helper references) references receiver

theorem accessor_from_checked_summary (e : Evidence)
    (calls : Minerva.Verification.Issy.BorrowOrigins.Calls)
    (references : Minerva.Verification.Issy.BorrowOrigins.References)
    (receiver resource : Minerva.Verification.Issy.BorrowOrigins.Location)
    (summary : AccessorSummary e calls references)
    (associated : references (Minerva.Verification.Issy.LifecycleOrigins.borrowedField
      (Minerva.Verification.Issy.LifecycleOrigins.retiringField receiver)) = some resource) :
    calls e.accessorDeclaration receiver = some resource := by
  rw [summary receiver]
  exact Minerva.Verification.Issy.LifecycleOrigins.retiring_origin references receiver resource associated

/-- Scalar meaning still comes from an actual canonical producer equation.
The certificate contributes only its checked source route. -/
theorem accepted_links_and_producer_write (e : Evidence) (accepted : Accepted e)
    {input : dependent_payload.collection.Input}
    {capacity index remaining after : Aeneas.Std.Usize} {before : Aeneas.Std.U32}
    {owner : dependent_writer.Produced}
    {back : Aeneas.Std.core.result.Result dependent_writer.Produced dependent_payload.continuation.Error →
      Aeneas.Std.U32}
    (returned : dependent_writer.produce input capacity index remaining before =
      Aeneas.Std.Result.ok (.Ok owner, back, after)) :
    e.links.map Link.shape = expectedLinks e ∧
    ∃ next writeBack,
      dependent_writer.Produced.write owner = Aeneas.Std.Result.ok (.Written next, writeBack) ∧
      next.packet = owner.packet ∧
      next.writer.resource = WriterModel.numeral owner.packet.completion := by
  obtain ⟨_, _, _, _, valid, _⟩ := WriterCorrespondence.produce_actual returned
  obtain ⟨next, writeBack, written, _, packet, _, scalar, _⟩ :=
    WriterCorrespondence.write_refines owner valid
  refine ⟨accepted_links e accepted, next, writeBack, written, packet, ?_⟩
  simpa only [WriterModel.State.store, packet] using scalar

end Minerva.Verification.DependentPayload.WriterCallRoute

/-- info: 'Minerva.Verification.DependentPayload.WriterCallRoute.accepted_links' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCallRoute.accepted_links

/-- info: 'Minerva.Verification.DependentPayload.WriterCallRoute.accessor_from_checked_summary' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCallRoute.accessor_from_checked_summary

/-- info: 'Minerva.Verification.DependentPayload.WriterCallRoute.accepted_route' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCallRoute.accepted_route

/-- info: 'Minerva.Verification.DependentPayload.WriterCallRoute.accepted_links_and_producer_write' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCallRoute.accepted_links_and_producer_write
