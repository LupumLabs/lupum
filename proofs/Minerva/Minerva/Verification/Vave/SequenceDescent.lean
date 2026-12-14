import Minerva.Verification.Vave.SequenceReadout

/-! Finite `Fin` families descending through the exact frozen selector quotient.
The checker reads ordinary widths; all correspondence uses its actual result and
the same complete source/build. Supplied payloads grant no native authority. -/

open Aeneas Aeneas.Std Result ControlFlow WP affectio vav_core
open vave.continuation.sequence

namespace Minerva.Verification.Vave.Sequence.Descent

/-- Two ordinary finite widths, indexed by the actual snapshot's parity. -/
structure Widths where
  even : Nat
  odd : Nat
  deriving DecidableEq

def Widths.at (widths : Widths) (bit : Bool) : Nat :=
  if bit then widths.odd else widths.even

/-- Collapsing both selector rows is compatible exactly when their `Fin` widths agree. -/
def check {source : owned.sequence.Captured} (profile : Readout.Profile source)
    (widths : Widths) : Bool :=
  if profile.even = profile.odd then widths.even == widths.odd else true

theorem check_iff {source : owned.sequence.Captured} (profile : Readout.Profile source)
    (widths : Widths) :
    check profile widths = true ↔ (profile.even = profile.odd → widths.even = widths.odd) := by
  by_cases same : profile.even = profile.odd <;> simp [check, same]

theorem rejected_iff {source : owned.sequence.Captured} (profile : Readout.Profile source)
    (widths : Widths) :
    check profile widths = false ↔ profile.even = profile.odd ∧ widths.even ≠ widths.odd := by
  by_cases same : profile.even = profile.odd <;> simp [check, same]

/-- Row equality preserves this finite test; it is not an equality of sources. -/
theorem check_rows {left right : owned.sequence.Captured}
    (a : Readout.Profile left) (b : Readout.Profile right) (widths : Widths)
    (even : a.even = b.even) (odd : a.odd = b.odd) : check a widths = check b widths := by
  simp only [check, even, odd]

/-- The target family uses the quotient state's canonical representative. -/
def stateWidth {source : owned.sequence.Captured} (profile : Readout.Profile source)
    (widths : Widths) (state : Readout.State profile) : Nat :=
  widths.at (Readout.odd state.val)

theorem width_decode {source : owned.sequence.Captured} (profile : Readout.Profile source)
    (widths : Widths) (accepted : check profile widths = true) (n : Nat) :
    stateWidth profile widths (Readout.decode profile n) = widths.at (Readout.odd n) := by
  by_cases same : profile.even = profile.odd
  · have equal := (check_iff profile widths).mp accepted same
    simp [stateWidth, Readout.decode, same, Widths.at, Readout.odd, equal]
  · simp [stateWidth, Readout.decode, same, Readout.odd]

/-- Equality transport consumes an already supplied value, including in empty fibres. -/
def descend {source : owned.sequence.Captured} (profile : Readout.Profile source)
    (widths : Widths) (accepted : check profile widths = true) (n : Nat)
    (value : Fin (widths.at (Readout.odd n))) :
    Fin (stateWidth profile widths (Readout.decode profile n)) :=
  Fin.cast (width_decode profile widths accepted n).symm value

def restore {source : owned.sequence.Captured} (profile : Readout.Profile source)
    (widths : Widths) (accepted : check profile widths = true) (n : Nat)
    (value : Fin (stateWidth profile widths (Readout.decode profile n))) :
    Fin (widths.at (Readout.odd n)) :=
  Fin.cast (width_decode profile widths accepted n) value

theorem descend_val {source : owned.sequence.Captured} (profile : Readout.Profile source)
    (widths : Widths) (accepted : check profile widths = true) (n : Nat)
    (value : Fin (widths.at (Readout.odd n))) :
    (descend profile widths accepted n value).val = value.val := rfl

theorem restore_descend {source : owned.sequence.Captured} (profile : Readout.Profile source)
    (widths : Widths) (accepted : check profile widths = true) (n : Nat)
    (value : Fin (widths.at (Readout.odd n))) :
    restore profile widths accepted n (descend profile widths accepted n value) = value := by
  apply Fin.ext
  rfl

theorem descend_restore {source : owned.sequence.Captured} (profile : Readout.Profile source)
    (widths : Widths) (accepted : check profile widths = true) (n : Nat)
    (value : Fin (stateWidth profile widths (Readout.decode profile n))) :
    descend profile widths accepted n (restore profile widths accepted n value) = value := by
  apply Fin.ext
  rfl

/-- Reindex only along equality of the admitted observation indices. -/
def reindex {source : owned.sequence.Captured} (profile : Readout.Profile source)
    (widths : Widths) (accepted : check profile widths = true) {m n : Nat}
    (same : Readout.decode profile m = Readout.decode profile n)
    (value : Fin (widths.at (Readout.odd m))) : Fin (widths.at (Readout.odd n)) :=
  Fin.cast ((width_decode profile widths accepted m).symm.trans
    ((congrArg (stateWidth profile widths) same).trans
      (width_decode profile widths accepted n))) value

theorem reindex_val {source : owned.sequence.Captured} (profile : Readout.Profile source)
    (widths : Widths) (accepted : check profile widths = true) {m n : Nat}
    (same : Readout.decode profile m = Readout.decode profile n)
    (value : Fin (widths.at (Readout.odd m))) :
    (reindex profile widths accepted same value).val = value.val := rfl

theorem reindex_id {source : owned.sequence.Captured} (profile : Readout.Profile source)
    (widths : Widths) (accepted : check profile widths = true) (n : Nat)
    (value : Fin (widths.at (Readout.odd n))) :
    reindex profile widths accepted rfl value = value := by
  apply Fin.ext
  rfl

theorem reindex_comp {source : owned.sequence.Captured} (profile : Readout.Profile source)
    (widths : Widths) (accepted : check profile widths = true) {l m n : Nat}
    (first : Readout.decode profile l = Readout.decode profile m)
    (second : Readout.decode profile m = Readout.decode profile n)
    (value : Fin (widths.at (Readout.odd l))) :
    reindex profile widths accepted second (reindex profile widths accepted first value) =
      reindex profile widths accepted (first.trans second) value := by
  apply Fin.ext
  rfl

theorem descend_reindex {source : owned.sequence.Captured} (profile : Readout.Profile source)
    (widths : Widths) (accepted : check profile widths = true) {m n : Nat}
    (same : Readout.decode profile m = Readout.decode profile n)
    (value : Fin (widths.at (Readout.odd m))) :
    Fin.cast (congrArg (stateWidth profile widths) same)
        (descend profile widths accepted m value) =
      descend profile widths accepted n (reindex profile widths accepted same value) := by
  apply Fin.ext
  rfl

/-- Build the actual submitted rows before deciding compatibility. Outer failures propagate. -/
def checkSource (source : owned.sequence.Captured) (widths : Widths) : Result Bool := do
  let profile ← Readout.build source
  ok (check profile widths)

theorem checkSource_of_build (source : owned.sequence.Captured) (widths : Widths)
    (profile : Readout.Profile source) (built : Readout.build source = ok profile) :
    checkSource source widths = ok (check profile widths) := by
  simp [checkSource, built]

theorem checkSource_accepted (source : owned.sequence.Captured) (widths : Widths) :
    checkSource source widths = ok true ↔
      ∃ profile : Readout.Profile source,
        Readout.build source = ok profile ∧ check profile widths = true := by
  cases built : Readout.build source with
  | ok profile => simp [checkSource, built]
  | fail error => simp [checkSource, built]
  | div => simp [checkSource, built]

theorem checkSource_failed (source : owned.sequence.Captured) (widths : Widths) (error : Error)
    (built : Readout.build source = fail error) : checkSource source widths = fail error := by
  simp [checkSource, built]

theorem checkSource_diverged (source : owned.sequence.Captured) (widths : Widths)
    (built : Readout.build source = div) : checkSource source widths = div := by
  simp [checkSource, built]

/-- A supplied snapshot value is transported at the exact generated selector contact. -/
theorem prepared_value (prepared : Prepared) (checked : RecordsChecked prepared.source)
    (profile : Readout.Profile prepared.source) (built : Readout.build prepared.source = ok profile)
    (widths : Widths) (accepted : check profile widths = true)
    (index : Usize) (receipt : desc.prepared.Receipt) (state : desc.State)
    (within : index.val < prepared.source.program.source.tails.val.length)
    (snapshot : receipt.outcome.resource = some state) (bit : Bool)
    (value : Fin (widths.at (Readout.odd state.prefix.val.length))) :
    (Prepared.selected prepared index receipt = ok bit ↔
      (Readout.out profile (Readout.decode profile state.prefix.val.length))[index.val]? = some bit) ∧
    (descend profile widths accepted state.prefix.val.length value).val = value.val :=
  ⟨Readout.prepared_selected prepared checked profile built index receipt state within snapshot bit, rfl⟩

/-- The same actual run retains all branch evidence and transports supplied successful payloads. -/
theorem run_descent {I E : Type} {invoker : vave.continuation.protected.Invoker I E}
    {limits : desc.prepared.Limits} {residual : Residual} {before after : desc.Store}
    {provider final : I} {progress : Progress E} {receipts : List desc.prepared.Receipt} {attempts : Nat}
    (run : Run invoker limits residual before provider progress after final receipts attempts)
    (prepared : Prepared) (entry : desc.Handle) (history : List desc.prepared.Receipt)
    (cut : AtCut prepared entry history residual)
    (checked : RecordsChecked prepared.source) (profile : Readout.Profile prepared.source)
    (built : Readout.build prepared.source = ok profile) (widths : Widths)
    (accepted : check profile widths = true) :
    Readout.RunReadout prepared profile run ∧ EndAt prepared entry (history ++ receipts) progress ∧
      ∀ receipt, receipt ∈ receipts → receipt.outcome.tag = .Ok →
        ∀ state, receipt.outcome.resource = some state →
          ∀ value : Fin (widths.at (Readout.odd state.prefix.val.length)),
            receipt ∈ receipts ∧ receipt.outcome.tag = .Ok ∧
            (descend profile widths accepted state.prefix.val.length value).val = value.val := by
  exact ⟨Readout.run_readout run prepared cut.compiled cut.prepared_eq checked profile built,
    run.end_at prepared entry history cut,
    fun _ member tagged _ _ _ => ⟨member, tagged, rfl⟩⟩

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Source checking and every fibre contact concern the same actual complete caller return. -/
theorem caller_descent {S I E : Type} (storage : Storage S) (contents : StorageContents storage)
    (invoker : vave.continuation.protected.Invoker I E) (law : InvocationLaw invoker)
    (raw : owned.sequence.Source) (limit : Usize) (captures : alloc.vec.Vec Bool)
    (checked : RecordsChecked ⟨⟨raw⟩, captures⟩) (widths : Widths)
    (sourceAccepted : checkSource ⟨⟨raw⟩, captures⟩ widths = ok true)
    (slot returnedSlot : Option Prepared) (before : desc.Store) (wf : Desc.Wf before)
    (entry : desc.Handle) (limits : desc.prepared.Limits) (initial nextStorage : S)
    (provider final : I) (progress : Progress E) (after : desc.Store)
    (call : sequence_caller_with storage invoker raw limit captures slot before entry limits initial provider =
      ok (.Ok progress, returnedSlot, after, nextStorage, final)) :
    ∃ program captured prepared middle count journal receipts attempts,
      ∃ profile : Readout.Profile prepared.source, ∃ accepted : check profile widths = true,
      owned.sequence.Program.admit raw limit = ok (.Ok program) ∧
      owned.sequence.Program.capture program captures = ok (.Ok captured) ∧
      Prepared.new_with storage captured initial = ok (.Ok prepared, middle) ∧
      returnedSlot = some prepared ∧ prepared.source = ⟨⟨raw⟩, captures⟩ ∧
      Compiled prepared ∧ Prepared.invocations prepared = ok count ∧
      Journal.new_with storage count middle = ok (.Ok journal, nextStorage) ∧
      AtCut prepared entry [] ⟨prepared, 0#usize, false, entry, journal⟩ ∧
      (∃ run : Run invoker limits ⟨prepared, 0#usize, false, entry, journal⟩ before provider
        progress after final receipts attempts, Readout.RunReadout prepared profile run) ∧
      EndAt prepared entry receipts progress ∧ attempts ≤ count.val ∧
      Desc.Wf after ∧ after.trace.val = before.trace.val ++ receiptTrace receipts ∧
      Readout.build prepared.source = ok profile ∧ checkSource prepared.source widths = ok true ∧
      (∀ index receipt state, index.val < prepared.source.program.source.tails.val.length →
        receipt.outcome.resource = some state → ∀ bit,
        Prepared.selected prepared index receipt = ok bit ↔
          (Readout.out profile (Readout.decode profile state.prefix.val.length))[index.val]? = some bit) ∧
      (∀ receipt, receipt ∈ receipts → receipt.outcome.tag = .Ok →
        ∀ state, receipt.outcome.resource = some state →
          ∀ value : Fin (widths.at (Readout.odd state.prefix.val.length)),
            receipt ∈ receipts ∧ receipt.outcome.tag = .Ok ∧
            (descend profile widths accepted state.prefix.val.length value).val = value.val) := by
  obtain ⟨program, captured, prepared, middle, count, journal, receipts, attempts, profile,
    admitted, captureEq, constructed, slotEq, sourceEq, compiled, size, initialized, cut, observed,
    ended, bound, afterWf, trace, built, selected⟩ :=
      Readout.caller_readout storage contents invoker law raw limit captures checked slot returnedSlot
        before wf entry limits initial nextStorage provider final progress after call
  have sourceCheck : checkSource prepared.source widths = ok true := by
    simpa only [sourceEq] using sourceAccepted
  have accepted : check profile widths = true := Result.ok.inj
    ((checkSource_of_build prepared.source widths profile built).symm.trans sourceCheck)
  exact ⟨program, captured, prepared, middle, count, journal, receipts, attempts, profile, accepted,
    admitted, captureEq, constructed, slotEq, sourceEq, compiled, size, initialized, cut, observed,
    ended, bound, afterWf, trace, built, sourceCheck, selected,
    fun _ member tagged _ _ _ => ⟨member, tagged, rfl⟩⟩

end Minerva.Verification.Vave.Sequence.Descent

/-- info: 'Minerva.Verification.Vave.Sequence.Descent.Widths' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Descent.Widths

/-- info: 'Minerva.Verification.Vave.Sequence.Descent.Widths.at' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Descent.Widths.at

/-- info: 'Minerva.Verification.Vave.Sequence.Descent.check' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Descent.check

/-- info: 'Minerva.Verification.Vave.Sequence.Descent.check_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Descent.check_iff

/-- info: 'Minerva.Verification.Vave.Sequence.Descent.rejected_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Descent.rejected_iff

/-- info: 'Minerva.Verification.Vave.Sequence.Descent.check_rows' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Descent.check_rows

/-- info: 'Minerva.Verification.Vave.Sequence.Descent.stateWidth' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Descent.stateWidth

/-- info: 'Minerva.Verification.Vave.Sequence.Descent.width_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Descent.width_decode

/-- info: 'Minerva.Verification.Vave.Sequence.Descent.descend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Descent.descend

/-- info: 'Minerva.Verification.Vave.Sequence.Descent.restore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Descent.restore

/-- info: 'Minerva.Verification.Vave.Sequence.Descent.descend_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Descent.descend_val

/-- info: 'Minerva.Verification.Vave.Sequence.Descent.restore_descend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Descent.restore_descend

/-- info: 'Minerva.Verification.Vave.Sequence.Descent.descend_restore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Descent.descend_restore

/-- info: 'Minerva.Verification.Vave.Sequence.Descent.reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Descent.reindex

/-- info: 'Minerva.Verification.Vave.Sequence.Descent.reindex_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Descent.reindex_val

/-- info: 'Minerva.Verification.Vave.Sequence.Descent.reindex_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Descent.reindex_id

/-- info: 'Minerva.Verification.Vave.Sequence.Descent.reindex_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Descent.reindex_comp

/-- info: 'Minerva.Verification.Vave.Sequence.Descent.descend_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Descent.descend_reindex

/-- info: 'Minerva.Verification.Vave.Sequence.Descent.checkSource' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Descent.checkSource

/-- info: 'Minerva.Verification.Vave.Sequence.Descent.checkSource_of_build' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Descent.checkSource_of_build

/-- info: 'Minerva.Verification.Vave.Sequence.Descent.checkSource_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Descent.checkSource_accepted

/-- info: 'Minerva.Verification.Vave.Sequence.Descent.checkSource_failed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Descent.checkSource_failed

/-- info: 'Minerva.Verification.Vave.Sequence.Descent.checkSource_diverged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Descent.checkSource_diverged

/-- info: 'Minerva.Verification.Vave.Sequence.Descent.prepared_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Descent.prepared_value

/-- info: 'Minerva.Verification.Vave.Sequence.Descent.run_descent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Descent.run_descent

/-- info: 'Minerva.Verification.Vave.Sequence.Descent.caller_descent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Descent.caller_descent
