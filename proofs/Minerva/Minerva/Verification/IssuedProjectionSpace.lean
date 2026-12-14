import Minerva.Verification.IssuedProjection
import Minerva.Experiments.FutureEvidence.FutureEvidenceGateProjectionSpace

/-! Actual issued reads supply the observations in the representation bound.
The one-receipt Short replay is instantiated twice, once for each capture.
Its projection-only decoder has fixed configuration and side information.
Giving the decoder the public pending program yields a different contract on
the same executions. Width counts the normalized additional payload. -/

namespace Minerva.Verification.IssuedProjectionSpace

open Aeneas Aeneas.Std Result affectio vav_core
open vave.continuation.sequence
open Minerva.Experiments.FutureEvidence.GateProjectionSpace
open Minerva.Experiments.FutureEvidence.GateSource
open Minerva.Verification.IssuedProjection
open Minerva.Verification.NestedLetReplay
open Minerva.Verification.VavSequenceFamily

universe u v w

/-- One rooted issuance fixes the reached lexical request, its native cut and
the selected producer/ordinal. Its observation is computed by that issuance. -/
structure IssuedObservation (I E : Type) (sort : Origin.Ty) where
  root : Root I E sort
  pairs : List Contact
  request : Origin.Request
  cut : Live I
  ref : Origin.Ref request.context .binding
  producer : Origin.Commit
  ordinal : Usize
  permit : CanIssue root pairs request cut ref producer ordinal

def IssuedObservation.ofPermit {I E : Type} {sort : Origin.Ty} {root : Root I E sort}
    {pairs : List Contact} {request : Origin.Request} {cut : Live I} {ref : Origin.Ref request.context .binding}
    {producer : Origin.Commit} {ordinal : Usize} (permit : CanIssue root pairs request cut ref producer ordinal) :
    IssuedObservation I E sort :=
  ⟨root, pairs, request, cut, ref, producer, ordinal, permit⟩

def IssuedObservation.view {I E : Type} {sort : Origin.Ty} (observation : IssuedObservation I E sort) :
    View observation.root observation.producer := issue observation.permit

def IssuedObservation.fields {I E : Type} {sort : Origin.Ty} (observation : IssuedObservation I E sort) :
    Bool × Bool :=
  (observation.view.read .first, observation.view.read .last)

section Family

variable {n k : Nat} {I E : Type} {sort : Origin.Ty}
variable {Prefix : Type u} {Configuration : Type v} {SideInfo : Type w}

def issuedFamily (realize : Bits n → Prefix) (configuration : Prefix → Configuration)
    (sideInfo : Prefix → SideInfo) (observe : Prefix → Fin n → IssuedObservation I E sort)
    (signed : ∀ bits slot, (observe (realize bits) slot).fields = (bits slot, !(bits slot))) :
    CutFamily n Prefix Configuration SideInfo where
  realize := realize
  configuration := configuration
  sideInfo := sideInfo
  receipts := fun cut slot => (observe cut slot).fields
  signed := signed

variable {realize : Bits n → Prefix} {configuration : Prefix → Configuration} {sideInfo : Prefix → SideInfo}
  {observe : Prefix → Fin n → IssuedObservation I E sort}
  {signed : ∀ bits slot, (observe (realize bits) slot).fields = (bits slot, !(bits slot))}

/-- The selected source observation is a read of the actual native record at the
supplied ordinal, at either endpoint. -/
theorem issued_lookup (cut : Prefix) (selector : Selector n) :
    let sample := observe cut selector.slot
    let endpoint : Origin.Endpoint := if selector.last then .last else .first
    let value := selector.read ((issuedFamily realize configuration sideInfo observe signed).receipts cut)
    ∃ native : record.Record desc.prepared.Receipt,
      Residual.record_for_tail sample.cut.residual sample.ordinal = ok (some native) ∧
      Journal.receipt sample.cut.residual.journal sample.ordinal = ok (some native.witness) ∧
      native.witness.outcome.tag = .Ok ∧ Retains sample.producer native.witness ∧
      get_record native (fieldIndex endpoint) = ok (some value) ∧
      Origin.Eval (.project endpoint sample.ref) sample.request.env sample.request.before
        ⟨value, none⟩ sample.request.before [] := by
  rcases selector with ⟨slot, last⟩
  cases last <;> exact issue_lookup (observe cut slot).permit _

/-- Conditional bound for any supplied family of actual native observations.
The caller supplies independent signed realizations and fixes both visible
context inputs. -/
theorem issued_fixed_width_iff {sharedConfiguration : Configuration} {sharedSideInfo : SideInfo}
    (fixed : (issuedFamily realize configuration sideInfo observe signed).Fixed sharedConfiguration sharedSideInfo) :
    let family := issuedFamily realize configuration sideInfo observe signed
    (∃ (encode : Prefix → BitVec k) (decode : Configuration → SideInfo → BitVec k → Selector n → Bool),
      family.Exact encode decode) ↔ n ≤ k :=
  CutFamily.fixed_width_iff fixed

end Family

private def shortObservation {selection : Origin.Selection} {capture : Bool} {invocation : Nat}
    (run : ShortIssuedRun selection capture invocation) : IssuedObservation Unit Unit .record :=
  IssuedObservation.ofPermit run.permit

abbrev ShortCut (selection : Origin.Selection) (invocation : Nat) :=
  Σ capture : Bool, ShortIssuedRun selection capture invocation

private noncomputable def realizeShort (selection : Origin.Selection) (short : selection.display = .short)
    (invocation : Nat) (bits : Bits 1) : ShortCut selection invocation :=
  ⟨bits 0, Classical.choice (short_retry_projection selection short (bits 0) invocation)⟩

noncomputable def shortProjectionFamily (selection : Origin.Selection) (short : selection.display = .short)
    (invocation : Nat) : CutFamily 1 (ShortCut selection invocation) Unit Unit :=
  issuedFamily (realizeShort selection short invocation) (fun _ => ()) (fun _ => ())
    (fun cut _ => shortObservation cut.2) (by
      intro bits slot
      have zero : slot = 0 := Subsingleton.elim _ _
      subst slot
      let run := (realizeShort selection short invocation bits).2
      exact Prod.ext run.projections.1 run.projections.2.1)

def shortPayload {selection : Origin.Selection} {invocation : Nat} (cut : ShortCut selection invocation) :
    BitVec 1 := BitVec.ofBool (cut.2.view.read .first)

/-- The concrete encoder reads the materialized issued projection. Its decoder
receives only that payload and the late selector. -/
theorem short_payload_exact (selection : Origin.Selection) (short : selection.display = .short)
    (invocation : Nat) :
    let family := shortProjectionFamily selection short invocation
    family.Exact shortPayload (fun _ _ payload selector => selector.readPacked payload) ∧
      ∀ (bits : Bits 1) (selector : Selector 1),
        let run := (family.realize bits).2
        let endpoint : Origin.Endpoint := if selector.last then .last else .first
        Residual.record_for_tail run.native.paused 0#usize = ok (some run.native.value) ∧
          get_record run.native.value (fieldIndex endpoint) =
            ok (some (selector.readPacked (shortPayload (family.realize bits)))) := by
  let family := shortProjectionFamily selection short invocation
  have exactness : family.Exact shortPayload (fun _ _ payload selector => selector.readPacked payload) := by
    intro bits selector
    let run := (family.realize bits).2
    change selector.readPacked (BitVec.ofBool (run.view.read .first)) =
      selector.read (fun _ => (run.view.read .first, run.view.read .last))
    simp [Selector.readPacked, Selector.read, run.projections.1, run.projections.2.1]
  refine ⟨exactness, ?_⟩
  intro bits selector
  let run := (family.realize bits).2
  let endpoint : Origin.Endpoint := if selector.last then .last else .first
  have readout := exactness bits selector
  change selector.readPacked (shortPayload (family.realize bits)) = selector.read (family.receipts (family.realize bits))
    at readout
  refine ⟨(run.getter endpoint).1, (run.getter endpoint).2.trans (congrArg (fun value => ok (some value)) ?_)⟩
  rw [readout]
  change run.view.read endpoint = selector.read (fun _ => (run.view.read .first, run.view.read .last))
  rcases selector with ⟨slot, last⟩
  cases last <;> rfl

theorem short_projection_width (selection : Origin.Selection) (short : selection.display = .short)
    (invocation k : Nat) :
    let family := shortProjectionFamily selection short invocation
    (∃ (encode : ShortCut selection invocation → BitVec k) (decode : Unit → Unit → BitVec k → Selector 1 → Bool),
      family.Exact encode decode) ↔ 1 ≤ k :=
  CutFamily.fixed_width_iff (configuration := ()) (sideInfo := ()) (fun _ => ⟨rfl, rfl⟩)

/-- Read the exact public pending program, then recognize the constant Append
from its public `Program::steps()` sequence, represented by `steps.val`. -/
def pendingAppendLiteral (residual : Residual) : Result (Option Bool) := do
  let program ← Residual.pending residual
  ok (match program.steps.val with
    | [⟨.Append, .Constant bit, false⟩] => some bit
    | _ => none)

/-- The public pending-call observation recovers the saved selection in the
actual native Short run. -/
theorem short_pending_operand {selection : Origin.Selection} {capture : Bool} {invocation : Nat}
    (run : ShortIssuedRun selection capture invocation) :
    pendingAppendLiteral run.native.paused = ok (some run.native.paused.selected) ∧
      run.native.paused.selected = !capture := by
  obtain ⟨_, last, saved, pending⟩ := run.projections
  rw [saved] at pending
  refine ⟨?_, saved.symm.trans last⟩
  rw [pendingAppendLiteral, pending, bind_tc_ok]
  rfl

private noncomputable def shortWithSide {selection : Origin.Selection} (short : selection.display = .short)
    {invocation : Nat} {SideInfo : Type w} (side : ShortCut selection invocation → SideInfo) :
    CutFamily 1 (ShortCut selection invocation) Unit SideInfo :=
  let projection := shortProjectionFamily selection short invocation
  ⟨projection.realize, projection.configuration, side, projection.receipts, projection.signed⟩

noncomputable def shortSelectedFamily (selection : Origin.Selection) (short : selection.display = .short)
    (invocation : Nat) : CutFamily 1 (ShortCut selection invocation) Unit Bool :=
  shortWithSide short (fun cut => cut.2.native.paused.selected)

noncomputable def shortPendingFamily (selection : Origin.Selection) (short : selection.display = .short)
    (invocation : Nat) : CutFamily 1 (ShortCut selection invocation) Unit (Result (Option Bool)) :=
  shortWithSide short (fun cut => pendingAppendLiteral cut.2.native.paused)

def decodeSelected (saved : Bool) (selector : Selector 1) : Bool :=
  if selector.last then saved else !saved

def decodePending : Result (Option Bool) → Selector 1 → Bool
  | .ok (some saved) => decodeSelected saved
  | _ => fun _ => false

private theorem read_selected {selection : Origin.Selection} {capture : Bool} {invocation : Nat}
    (run : ShortIssuedRun selection capture invocation) (selector : Selector 1) :
    decodeSelected run.native.paused.selected selector =
      selector.read (fun _ => (run.view.read .first, run.view.read .last)) := by
  obtain ⟨first, last, saved, _⟩ := run.projections
  rw [← saved]
  simp [decodeSelected, Selector.read, first, last]

/-- Both richer observation families reuse the issued family’s runs and receipt
observations. The explicit saved bit and the operand read from the emitted
pending program each suffice with one additional state. -/
theorem short_visible_zero_payload (selection : Origin.Selection) (short : selection.display = .short)
    (invocation : Nat) :
    (shortSelectedFamily selection short invocation).Exact (fun _ => ()) (fun _ side _ => decodeSelected side) ∧
      (shortPendingFamily selection short invocation).Exact (fun _ => ()) (fun _ side _ => decodePending side) ∧
      Fintype.card Unit = 1 := by
  refine ⟨?_, ?_, Fintype.card_unique⟩
  · intro bits selector
    exact read_selected (realizeShort selection short invocation bits).2 selector
  · intro bits selector
    let run := (realizeShort selection short invocation bits).2
    change decodePending (pendingAppendLiteral run.native.paused) selector =
      selector.read (fun _ => (run.view.read .first, run.view.read .last))
    rw [(short_pending_operand run).1]
    exact read_selected run selector

example (selection : Origin.Selection) (short : selection.display = .short) (invocation : Nat) :
    let projection := shortProjectionFamily selection short invocation
    let selected := shortSelectedFamily selection short invocation
    let pending := shortPendingFamily selection short invocation
    selected.realize = projection.realize ∧ pending.realize = projection.realize ∧
      selected.receipts = projection.receipts ∧ pending.receipts = projection.receipts :=
  ⟨rfl, rfl, rfl, rfl⟩

end Minerva.Verification.IssuedProjectionSpace

/-- info: 'Minerva.Verification.IssuedProjectionSpace.issued_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.IssuedProjectionSpace.issued_lookup

/-- info: 'Minerva.Verification.IssuedProjectionSpace.issued_fixed_width_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.IssuedProjectionSpace.issued_fixed_width_iff

/-- info: 'Minerva.Verification.IssuedProjectionSpace.short_payload_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.IssuedProjectionSpace.short_payload_exact

/-- info: 'Minerva.Verification.IssuedProjectionSpace.short_projection_width' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.IssuedProjectionSpace.short_projection_width

/-- info: 'Minerva.Verification.IssuedProjectionSpace.short_pending_operand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.IssuedProjectionSpace.short_pending_operand

/-- info: 'Minerva.Verification.IssuedProjectionSpace.short_visible_zero_payload' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.IssuedProjectionSpace.short_visible_zero_payload
