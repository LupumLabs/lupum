import Minerva.Verification.IssuedProjection
import Minerva.Experiments.FutureEvidence.FutureEvidenceGateLastUseExamples

/-!
# Certified clients of the generated Short projection

The existing Short replay has one installed producer and one pending native
append. Its authenticated issued view provides the scalar for the finite
last-use interpreter. The native equations here concern the original public
residual, which still owns its journal and offers its receipt getters. The
model runs a restricted client interface and makes no native release claim.
-/

namespace Minerva.Verification.IssuedProjectionLastUse

open Aeneas Aeneas.Std Result affectio vav_core
open vave.continuation.sequence
open Minerva.Experiments.FutureEvidence.GateSource
open Minerva.Verification.IssuedProjection
open Minerva.Verification.Vave.ReceiptIndexedBind

variable {selection : Origin.Selection} {capture : Bool} {invocation : Nat}

private def program : LastUse.Code [.receipt] .bit LastUse.Reply :=
  LastUse.suffix .here .last

private def bindings (run : ShortIssuedRun selection capture invocation) :
    LastUse.Env [.receipt] :=
  .cons run.producer.anchor .empty

private def source (run : ShortIssuedRun selection capture invocation) : LastUse.Backend :=
  ⟨run.producer.anchor, some ⟨some (run.view.read .first), some (run.view.read .last)⟩,
    ⟨none, none⟩, []⟩

private def detached (run : ShortIssuedRun selection capture invocation) : LastUse.Backend :=
  ⟨run.producer.anchor, none, ⟨none, some (run.view.read .last)⟩, []⟩

private theorem materialized (run : ShortIssuedRun selection capture invocation) :
    program.materialize (source run) (bindings run) [.bit] [LastUse.scalarReply .last] =
      some (detached run) := by
  let origin := run.producer.anchor
  have needs : program.contacts (bindings run) [.bit] [LastUse.scalarReply .last] =
      [(origin, .field .last)] := rfl
  simp only [LastUse.Code.materialize, needs]
  simp [LastUse.Env.captures, LastUse.Ty.captures,
    LastUse.Backend.detach, LastUse.Backend.read, LastUse.Fields.read, bindings, source, detached, origin]

/-- The selected scalar is read from the authenticated producer's installed
record. The declared clients agree with the old representation for every
finite interaction on its observed prefix and terminal outcome, including
refusal followed by a delayed denial query. -/
theorem issued_client_agreement (run : ShortIssuedRun selection capture invocation) :
    Residual.record_for_tail run.native.paused 0#usize = ok (some run.native.value) ∧
    get_record run.native.value (fieldIndex .last) = ok ((detached run).saved.last) ∧
    (detached run).live run.producer.anchor = false ∧
    ∀ client : LastUse.Interaction .bit LastUse.Reply,
      client.Allowed [.bit] [LastUse.scalarReply .last] →
      client.play (source run) (program.run (source run) (bindings run)) none =
        client.play (detached run) (program.run (detached run) (bindings run)) none := by
  have agreement := program.materialize_sound _ _ _ _ (materialized run)
  exact ⟨(run.getter .last).1, (run.getter .last).2, agreement.1, agreement.2.2⟩

/-- The modeled two refusals followed by a grant use the scalar of the actual
native operand. The generated refusal returns the exact same residual,
provider and store, so the same refusal equation applies on the next retry.
A later native grant uses the current attempted handle. -/
theorem issued_retry_agreement (run : ShortIssuedRun selection capture invocation) :
    let native := run.native
    let bit := run.view.read .last
    (LastUse.twoDenialsThenGrant (LastUse.scalarReply .last)).play (detached run)
        (program.run (detached run) (bindings run)) none =
      ⟨[.denial, .denial, .commit bit, .resultAnswer (.bit bit), .denialAnswer (.bit bit)], .stopped⟩ ∧
    Residual.resume_with Examples.invoker native.paused native.middle Examples.small () =
      ok (.Paused .PrefixLimit native.paused, native.middle, ()) ∧
    Examples.invoker.invoke () native.middle (Desc.Source.primitive .Append bit)
      native.paused.attempted Examples.large = ok (.Ok native.second, (), native.after) ∧
    Residual.resume_with Examples.invoker native.paused native.middle Examples.large () =
      ok (.Stopped native.execution, native.after, ()) := by
  refine ⟨?_, run.retry.2.1, run.retry.2.2.1, run.retry.2.2.2.1⟩
  simp [LastUse.twoDenialsThenGrant, LastUse.scalarReply, LastUse.Interaction.play,
    LastUse.Code.run, LastUse.suffix, LastUse.Run.thenDo, LastUse.Expr.eval, LastUse.Ref.lookup,
    LastUse.Path.observe, LastUse.Backend.read, LastUse.Fields.read, LastUse.Trace.prepend,
    program, detached, bindings]

end Minerva.Verification.IssuedProjectionLastUse

/-- info: 'Minerva.Verification.IssuedProjectionLastUse.issued_client_agreement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.IssuedProjectionLastUse.issued_client_agreement

/-- info: 'Minerva.Verification.IssuedProjectionLastUse.issued_retry_agreement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.IssuedProjectionLastUse.issued_retry_agreement
