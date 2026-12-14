import Minerva.Verification.Intuitif.OperationalCore
import Intuitif.OperationalCapture

/-!
The checked operational certificate for the presented ordinary-LLBC reuse root.
The public actual-byte theorem retains semantic decoding, complete observed-entry
coverage and exact primitive adequacy as explicit assumptions. It excludes entry
to the designated service for every receiver during reuse preparation.

This proof has no functional endpoint or native-execution conclusion. In particular,
the existing preparation value/effect theorems and evaluation allowance fields do
not supply an invocation trace. Positive summaries express possible entry only.
-/

namespace Minerva.Verification.Intuitif.Operational

open OperationalCore
open _root_.Intuitif.OperationalCapture

theorem reuse_phase : presented.scope.phase = .reusePreparation := by decide +kernel

theorem presented_reuse_no_entry {behavior : PrimitiveBehavior}
    (adequate : PrimitiveAdequacy primitives behavior) {entries : List Entry}
    (trace : ObservedPrefix presented behavior entries) :
    ¬ Enter presented.scope.service .reusePreparation entries := by
  have safe := check_no_entry certificateAccepted adequate rootSummary trace
  rwa [reuse_phase] at safe

theorem captured_reuse_no_entry {ActualLLBC : Type} (model : CaptureModel ActualLLBC)
    {actualBytes : List UInt8} {behavior : PrimitiveBehavior}
    (decoded : DecodeAdequate model actualBytes presented)
    (coverage : PrefixEntryCoverage model presented behavior)
    (adequate : PrimitiveAdequacy primitives behavior) {entries : List Entry}
    (captured : CapturedPrefix model actualBytes presented.scope.rootIdentity .reusePreparation entries) :
    ¬ Enter presented.scope.service .reusePreparation entries :=
  captured_no_entry model decoded coverage adequate certificateAccepted rfl rfl reuse_phase rootSummary captured

end Minerva.Verification.Intuitif.Operational

/-- info: 'Minerva.Verification.Intuitif.Operational.reuse_phase' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Operational.reuse_phase

/-- info: 'Minerva.Verification.Intuitif.Operational.presented_reuse_no_entry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Operational.presented_reuse_no_entry

/-- info: 'Minerva.Verification.Intuitif.Operational.captured_reuse_no_entry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.Operational.captured_reuse_no_entry
