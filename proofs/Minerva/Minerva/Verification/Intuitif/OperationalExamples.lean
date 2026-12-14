import Minerva.Verification.Intuitif.Operational

/-!
Private kernel controls for the operational certificate. These small presented
fixtures exercise binding rejection, all control dependencies, callbacks, primitive
internal entries, recursion and entry before an aborting callee body. They do not
stand in for the producer's serialized captured-LLBC controls.
-/

namespace Minerva.Verification.Intuitif.OperationalExamples

open OperationalCore

private def unitTy : Payload := .string "unit"
private def signature : Signature := ⟨[], unitTy⟩
private def identity (name : String) : CallableIdentity :=
  ⟨name, .null, signature, .null, .null⟩
private def service : CallableIdentity := identity "Query.evaluate"
private def exit : Statement := .exit .return .null
private def site (target : Nat) (name : String) : CallSite :=
  ⟨target, identity name, [], ⟨unitTy, .null⟩, .null⟩
private def call (target : Nat) (name : String) : Statement :=
  .call (site target name) exit
private def root (body : Statement) : Callable := ⟨0, 10, identity "reuse", .structured body⟩
private def helper (body : Statement) : Callable := ⟨2, 20, identity "From", .structured body⟩
private def evaluator : Callable := ⟨1, 30, service, .structured (.exit .abort .null)⟩
private def program (body : Statement) (helperBody : Statement := exit) : PresentedLLBC :=
  ⟨⟨0, identity "reuse", .reusePreparation, service⟩,
    [root body, helper helperBody, evaluator], .string "kernel control"⟩
private def certificate (presented : PresentedLLBC) (rootMayEnter helperMayEnter : Bool) :
    SummaryCertificate :=
  ⟨presented.scope, presented.callables.map (fun callable =>
    ⟨callable.instanceId, presented.scope.phase,
      if callable.instanceId = 0 then rootMayEnter
      else if callable.instanceId = 2 then helperMayEnter else true⟩)⟩
private def emptyRegistry : PrimitiveRegistry := ⟨[]⟩
private def primitive : PrimitiveIdentity := .builtin "Result::from_residual" signature .null
private def operation : Operation := ⟨primitive, [], ⟨unitTy, .null⟩, .null⟩
private def callbackRegistry : PrimitiveRegistry :=
  ⟨[⟨primitive, [], [site 2 "From"]⟩]⟩
private def callbackProgram (body : Statement) : PresentedLLBC := program (.atom operation) body
private def noPrimitive : PrimitiveBehavior := fun _ _ => False
private theorem noPrimitiveAdequate (registry : PrimitiveRegistry) :
    PrimitiveAdequacy registry noPrimitive := by intro key action impossible; cases impossible

theorem kernel_baseline_zero :
    (check (program exit) emptyRegistry (certificate (program exit) false false)).isOk = true ∧
      summary (certificate (program exit) false false) 0 = false := by decide +kernel

theorem kernel_discarded_call_positive :
    (check (program (call 1 "Query.evaluate")) emptyRegistry
      (certificate (program (call 1 "Query.evaluate")) true false)).isOk = true ∧
      summary (certificate (program (call 1 "Query.evaluate")) true false) 0 = true := by decide +kernel

theorem kernel_stale_zero_rejected :
    (check (program (call 1 "Query.evaluate")) emptyRegistry
      (certificate (program (call 1 "Query.evaluate")) false false)).isOk = false := by decide +kernel

theorem kernel_callback_dependencies :
    (check (callbackProgram exit) callbackRegistry
      (certificate (callbackProgram exit) false false)).isOk = true ∧
    (check (callbackProgram (call 1 "Query.evaluate")) callbackRegistry
      (certificate (callbackProgram (call 1 "Query.evaluate")) true true)).isOk = true ∧
    (check (callbackProgram (call 1 "Query.evaluate")) callbackRegistry
      (certificate (callbackProgram (call 1 "Query.evaluate")) false true)).isOk = false ∧
    (check (callbackProgram exit) emptyRegistry
      (certificate (callbackProgram exit) false false)).isOk = false := by decide +kernel

theorem kernel_branch_unwind_loop_dependencies :
    (check (program (.switch [exit, call 1 "Query.evaluate"] .null)) emptyRegistry
      (certificate (program (.switch [exit, call 1 "Query.evaluate"] .null)) false false)).isOk = false ∧
    (check (program (.call (site 2 "From") (call 1 "Query.evaluate"))) emptyRegistry
      (certificate (program (.call (site 2 "From") (call 1 "Query.evaluate"))) false false)).isOk = false ∧
    (check (program (.loop (call 1 "Query.evaluate") .null)) emptyRegistry
      (certificate (program (.loop (call 1 "Query.evaluate") .null)) false false)).isOk = false := by decide +kernel

private def absent (presented : PresentedLLBC) (instanceId : Nat) : PresentedLLBC :=
  { presented with callables := presented.callables.filter (fun callable =>
    decide (callable.instanceId ≠ instanceId)) }
private def badPhase (presented : PresentedLLBC) : SummaryCertificate :=
  { certificate presented false false with scope := { presented.scope with phase := .applicableStep } }
private def badService (presented : PresentedLLBC) : SummaryCertificate :=
  { certificate presented false false with scope := { presented.scope with service := identity "other" } }
private def badRoot (presented : PresentedLLBC) : SummaryCertificate :=
  { certificate presented false false with scope := { presented.scope with root := 2 } }
private def badSignature : Statement := .call
  { site 2 "From" with destination := ⟨.string "wrong", .null⟩ } exit
private def badInstance : Statement := .call { site 2 "From" with expected := identity "other" } exit
private def badTrait : Statement := .call
  { site 2 "From" with expected := { identity "From" with traitBindings := .string "wrong" } } exit
private def duplicate : PresentedLLBC :=
  { program exit with callables := (program exit).callables ++ [root exit] }
private def duplicateIdentity : PresentedLLBC :=
  { program exit with callables := (program exit).callables ++ [{ root exit with instanceId := 3 }] }
private def opaqueCallbackProgram : PresentedLLBC :=
  { callbackProgram exit with callables := [root (.atom operation),
      { helper exit with body := .opaque (.opaque (identity "From")) }, evaluator] }
private def primitiveEntryRegistry : PrimitiveRegistry := ⟨[⟨primitive, [service], []⟩]⟩

theorem kernel_primitive_internal_entries :
    (check (callbackProgram exit) primitiveEntryRegistry
      (certificate (callbackProgram exit) false false)).isOk = false ∧
    (check (callbackProgram exit) primitiveEntryRegistry
      (certificate (callbackProgram exit) true false)).isOk = true := by decide +kernel

theorem kernel_malformed_capture_rejected :
    (check (program exit) emptyRegistry (badPhase (program exit))).isOk = false ∧
    (check (program exit) emptyRegistry (badService (program exit))).isOk = false ∧
    (check (program exit) emptyRegistry (badRoot (program exit))).isOk = false ∧
    (check (absent (program (call 1 "Query.evaluate")) 1) emptyRegistry
      (certificate (absent (program (call 1 "Query.evaluate")) 1) true false)).isOk = false ∧
    (check (absent (callbackProgram exit) 2) callbackRegistry
      (certificate (absent (callbackProgram exit) 2) false false)).isOk = false ∧
    (check (program badSignature) emptyRegistry
      (certificate (program badSignature) false false)).isOk = false ∧
    (check (program badInstance) emptyRegistry
      (certificate (program badInstance) false false)).isOk = false ∧
    (check (program badTrait) emptyRegistry
      (certificate (program badTrait) false false)).isOk = false ∧
    (check duplicate emptyRegistry (certificate duplicate false false)).isOk = false ∧
    (check (program (.break 0 .null)) emptyRegistry
      (certificate (program (.break 0 .null)) false false)).isOk = false ∧
    (check (program (.loop (.continue 1 .null) .null)) emptyRegistry
      (certificate (program (.loop (.continue 1 .null) .null)) false false)).isOk = false ∧
    (check (program (.unsupported .null)) emptyRegistry
      (certificate (program (.unsupported .null)) false false)).isOk = false ∧
    (check duplicateIdentity emptyRegistry
      (certificate duplicateIdentity false false)).isOk = false ∧
    (check opaqueCallbackProgram callbackRegistry
      (certificate opaqueCallbackProgram false false)).isOk = false ∧
    (check (program exit) emptyRegistry
      { certificate (program exit) false false with entries := [] }).isOk = false ∧
    (check (program exit) emptyRegistry
      { certificate (program exit) false false with
        entries := (certificate (program exit) false false).entries ++
          (certificate (program exit) false false).entries }).isOk = false := by decide +kernel

private def cycleProgram : PresentedLLBC := program (call 2 "From") (call 0 "reuse")
private def cycleCertificate : SummaryCertificate := certificate cycleProgram false false

theorem kernel_recursive_zero_checked : (check cycleProgram emptyRegistry cycleCertificate).isOk = true := by
  decide +kernel

theorem kernel_recursive_prefix :
    ObservedPrefix cycleProgram noPrimitive
      [⟨identity "reuse", .reusePreparation, .null⟩,
       ⟨identity "From", .reusePreparation, .null⟩,
       ⟨identity "reuse", .reusePreparation, .null⟩] := by
  refine ⟨[0, 2, 0], ?_⟩
  apply PresentedPrefix.call
    (PresentedPrefix.call
      (PresentedPrefix.start (root (call 2 "From")) rfl .null)
      (root (call 2 "From")) (helper (call 0 "reuse")) 2 rfl
      (.direct (site 2 "From") (by decide +kernel)) rfl .null)
    (helper (call 0 "reuse")) (root (call 2 "From")) 0 rfl
    (.direct (site 0 "reuse") (by decide +kernel)) rfl .null

theorem kernel_recursive_no_entry {entries : List Entry}
    (trace : ObservedPrefix cycleProgram noPrimitive entries) :
    ¬ Enter service .reusePreparation entries :=
  check_no_entry kernel_recursive_zero_checked (noPrimitiveAdequate emptyRegistry) (by decide +kernel) trace

theorem kernel_entry_before_abort :
    ∃ entries, ObservedPrefix (program (call 1 "Query.evaluate")) noPrimitive entries ∧
      Enter service .reusePreparation entries := by
  refine ⟨[⟨identity "reuse", .reusePreparation, .null⟩,
    ⟨service, .reusePreparation, .number "17"⟩], ?_, ?_⟩
  · refine ⟨[1, 0], ?_⟩
    exact PresentedPrefix.call
      (PresentedPrefix.start (root (call 1 "Query.evaluate")) rfl .null)
      (root (call 1 "Query.evaluate")) evaluator 1 rfl
      (.direct (site 1 "Query.evaluate") (by decide +kernel)) rfl (.number "17")
  · exact ⟨⟨service, .reusePreparation, .number "17"⟩, by simp, rfl, rfl⟩

private def callbackBehavior : PrimitiveBehavior := fun key action =>
  key = primitive ∧ action = .callback 2

private theorem callbackAdequate : PrimitiveAdequacy callbackRegistry callbackBehavior := by
  intro key action observed
  obtain ⟨sameKey, sameAction⟩ := observed
  subst key action
  refine ⟨⟨primitive, [], [site 2 "From"]⟩, by decide +kernel, rfl, ?_⟩
  exact ⟨site 2 "From", by decide +kernel, rfl⟩

theorem kernel_callback_prefix :
    ∃ entries, ObservedPrefix (callbackProgram (call 1 "Query.evaluate")) callbackBehavior entries ∧
      Enter service .reusePreparation entries := by
  refine ⟨[⟨identity "reuse", .reusePreparation, .null⟩,
    ⟨identity "From", .reusePreparation, .null⟩,
    ⟨service, .reusePreparation, .null⟩], ?_, ?_⟩
  · refine ⟨[1, 2, 0], ?_⟩
    exact PresentedPrefix.call
      (PresentedPrefix.call
        (PresentedPrefix.start (root (.atom operation)) rfl .null)
        (root (.atom operation)) (helper (call 1 "Query.evaluate")) 2 rfl
        (.callback primitive 2 (by decide +kernel) ⟨rfl, rfl⟩) rfl .null)
      (helper (call 1 "Query.evaluate")) evaluator 1 rfl
      (.direct (site 1 "Query.evaluate") (by decide +kernel)) rfl .null
  · exact ⟨⟨service, .reusePreparation, .null⟩, by simp, rfl, rfl⟩

theorem kernel_callback_no_entry {entries : List Entry}
    (trace : ObservedPrefix (callbackProgram exit) callbackBehavior entries) :
    ¬ Enter service .reusePreparation entries :=
  check_no_entry kernel_callback_dependencies.1 callbackAdequate (by decide +kernel) trace

private def detailedOperation : Operation :=
  { operation with destination := ⟨unitTy, .string "destination"⟩, payload := .string "source" }
private def detailedSite : CallSite :=
  { site 2 "From" with destination := ⟨unitTy, .string "receiver"⟩, payload := .string "site" }
private def validationBaseline : Statement :=
  .loop (.block [.atom operation, .call (site 2 "From") exit, .break 0 .null] .null) .null
private def validationDetailed : Statement :=
  .loop (.block [.atom detailedOperation,
    .call detailedSite (.exit .abort (.string "abort")),
    .break 0 (.string "break")] (.string "block")) (.string "loop")

theorem kernel_validation_view_transport :
    OperationValid callbackRegistry detailedOperation ∧
    CallValid (program validationBaseline) detailedSite ∧
    StatementGood (program validationBaseline) callbackRegistry 0 validationDetailed := by
  have validOperation : OperationValid callbackRegistry operation := by decide +kernel
  have validSite : CallValid (program validationBaseline) (site 2 "From") := by decide +kernel
  have good : StatementGood (program validationBaseline) callbackRegistry 0 validationBaseline :=
    StatementGood.loop (StatementGood.block
      (StatementsGood.cons (StatementGood.atom validOperation)
        (StatementsGood.cons (StatementGood.call validSite StatementGood.exit)
          (StatementsGood.cons (StatementGood.break (by decide +kernel)) StatementsGood.nil))))
  exact ⟨OperationValid.of_validationViewEq rfl validOperation,
    CallValid.of_validationViewEq rfl validSite,
    StatementGood.of_validationViewEq (known := validationBaseline) rfl good⟩

theorem kernel_validation_view_sensitive :
    detailedOperation.validationView ≠
      ({ detailedOperation with primitive := .builtin "different" signature .null }).validationView ∧
    detailedOperation.validationView ≠
      ({ detailedOperation with destination := ⟨.string "different-type", .null⟩ }).validationView ∧
    detailedSite.validationView ≠
      ({ detailedSite with expected := identity "different" }).validationView := by decide +kernel

theorem kernel_entry_dependency_transport (caller : Nat) :
    StatementBound (program (call 2 "From")) emptyRegistry
      (certificate (program (call 2 "From")) false false) caller
      (.switch [.loop (.call detailedSite (.exit .abort .null)) (.string "loop"),
        .exit .undefinedBehavior (.string "stop")] (.string "switch")) := by
  have quiet : StatementBound (program (call 2 "From")) emptyRegistry
      (certificate (program (call 2 "From")) false false) caller (call 2 "From") :=
    StatementBound.call (by intro positive; contradiction) StatementBound.exit
  exact StatementBound.of_entryDependenciesEq (known := call 2 "From") rfl quiet

end Minerva.Verification.Intuitif.OperationalExamples

/-- info: 'Minerva.Verification.Intuitif.OperationalExamples.kernel_baseline_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalExamples.kernel_baseline_zero

/-- info: 'Minerva.Verification.Intuitif.OperationalExamples.kernel_discarded_call_positive' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalExamples.kernel_discarded_call_positive

/-- info: 'Minerva.Verification.Intuitif.OperationalExamples.kernel_stale_zero_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalExamples.kernel_stale_zero_rejected

/-- info: 'Minerva.Verification.Intuitif.OperationalExamples.kernel_callback_dependencies' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalExamples.kernel_callback_dependencies

/-- info: 'Minerva.Verification.Intuitif.OperationalExamples.kernel_branch_unwind_loop_dependencies' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalExamples.kernel_branch_unwind_loop_dependencies

/-- info: 'Minerva.Verification.Intuitif.OperationalExamples.kernel_primitive_internal_entries' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalExamples.kernel_primitive_internal_entries

/-- info: 'Minerva.Verification.Intuitif.OperationalExamples.kernel_malformed_capture_rejected' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalExamples.kernel_malformed_capture_rejected

/-- info: 'Minerva.Verification.Intuitif.OperationalExamples.kernel_recursive_zero_checked' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalExamples.kernel_recursive_zero_checked

/-- info: 'Minerva.Verification.Intuitif.OperationalExamples.kernel_recursive_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalExamples.kernel_recursive_prefix

/-- info: 'Minerva.Verification.Intuitif.OperationalExamples.kernel_recursive_no_entry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalExamples.kernel_recursive_no_entry

/-- info: 'Minerva.Verification.Intuitif.OperationalExamples.kernel_entry_before_abort' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalExamples.kernel_entry_before_abort

/-- info: 'Minerva.Verification.Intuitif.OperationalExamples.kernel_callback_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalExamples.kernel_callback_prefix

/-- info: 'Minerva.Verification.Intuitif.OperationalExamples.kernel_callback_no_entry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalExamples.kernel_callback_no_entry

/-- info: 'Minerva.Verification.Intuitif.OperationalExamples.kernel_validation_view_transport' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalExamples.kernel_validation_view_transport

/-- info: 'Minerva.Verification.Intuitif.OperationalExamples.kernel_validation_view_sensitive' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalExamples.kernel_validation_view_sensitive

/-- info: 'Minerva.Verification.Intuitif.OperationalExamples.kernel_entry_dependency_transport' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.OperationalExamples.kernel_entry_dependency_transport
