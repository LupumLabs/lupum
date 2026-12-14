import Minerva.Verification.Vave.SequenceReadout
import Vav.Checker.Canonical
import Desc.Provenance
import Desc.Frame

/-! Generated-source controls distinguish complete ordered rows and exact binding.
These arithmetic examples are not a runtime optimization or an authority theorem.

`parity_trace` and `exhausted_trace` instantiate `run_trace_bounded` and `run_trace` on actual
driver runs of the parity source from a fresh resource. `checkedInvoker` runs the generated store
and returns a receipt only after checking the commit contract; it is a logical fixture, not the
canonical factory. With allowance two the run writes `false` then `true` and completes. With
allowance one it writes `false` and stops `Refused` on the spent allowance, without a write.

`checkedInvoker` answers from the store, program and handle alone, so a pause there recurs at
every resume at the same store. `budgeted` adds a budget of accepted calls as the provider.
`paused_parity_trace` runs the parity source at budget one: the first run appends `false` and
pauses at the tail; resumed at the store it left with budget one, the residual appends `true`
and completes, and `session_trace_same` gives the trace of `parity_trace`. `fenced_resume`
writes through a copy of the paused residual's handle; a resume through `checkedInvoker` then
pauses at once, and by `resume_after_copy` every such resume commits nothing. -/

open Aeneas Aeneas.Std Result ControlFlow WP affectio vav_core
open vave.continuation.sequence

namespace Minerva.Verification.Vave.Sequence.Readout.Examples

open Vav Vav.Indexed

@[simp] private theorem one_sub_one : 1#usize - 1#usize = ok 0#usize := by
  obtain ⟨value, actual, distance⟩ := spec_imp_exists
    (Usize.sub_spec (x := 1#usize) (y := 1#usize) (by scalar_tac))
  have same : value = 0#usize := UScalar.eq_of_val_eq (by scalar_tac)
  simpa only [same] using actual

attribute [local simp] Array.to_slice lift Slice.index_usize alloc.vec.Vec.deref

private def quotation (arity : Usize) (body : core.Term)
    (bound : (targetCanonicalBytes body).length ≤ Usize.max) : encoding.Quotation :=
  ⟨⟨arity, quoteTarget body⟩, ⟨arity, body⟩, ⟨targetCanonicalBytes body, bound⟩⟩

private def literal (bit : Bool) : encoding.Quotation :=
  quotation 2#usize (.Literal bit) (by
    cases bit
    · change 11 ≤ Usize.max; scalar_tac
    · change 10 ≤ Usize.max; scalar_tac)

private def parity : encoding.Quotation := quotation 2#usize (.Parameter 0#usize) (by
  change 13 ≤ Usize.max; scalar_tac)

private def complement : encoding.Quotation :=
  quotation 2#usize (.Choose (.Parameter 0#usize) (.Literal false) (.Literal true)) (by
    change 45 ≤ Usize.max; scalar_tac)

private def template : record.Program :=
  ⟨⟨quotation 1#usize (.Parameter 0#usize) (by change 13 ≤ Usize.max; scalar_tac), 0#usize, ⟨1#usize, 1#usize⟩⟩,
    ⟨1#usize, .Value ⟨1#usize, .Parameter 0#usize⟩ ⟨1#usize, .Parameter 0#usize⟩, 1#usize, 1#usize⟩⟩

private def tail (selector : encoding.Quotation) : owned.sequence.Tail :=
  ⟨.Append, template, ⟨false, selector⟩⟩

private def source (tails : List owned.sequence.Tail) (bound : tails.length ≤ Usize.max) :
    owned.sequence.Captured :=
  ⟨⟨⟨0#u8, ⟨.Append, .Constant false⟩, ⟨tails, bound⟩⟩⟩, alloc.vec.Vec.new Bool⟩

private def constantSource (bit : Bool) := source [tail (literal bit)] (by simp; scalar_tac)
private def paritySource := source [tail parity] (by change 1 ≤ Usize.max; scalar_tac)
private def complementSource := source [tail complement] (by change 1 ≤ Usize.max; scalar_tac)
private def jointSource := source [tail parity, tail complement] (by change 2 ≤ Usize.max; scalar_tac)
private def reversedSource := source [tail complement, tail parity] (by change 2 ≤ Usize.max; scalar_tac)
private def emptySource := source [] (by decide)

private theorem quotation_valid (arity : Usize) (body : core.Term)
    (bound : (targetCanonicalBytes body).length ≤ Usize.max)
    (budget : (targetCanonicalBytes body).length ≤ 262144) :
    quote_encoding ⟨arity, body⟩ ⟨targetCanonicalBytes body, bound⟩ = ok (.Ok (quotation arity body bound)) :=
  (Vav.Quotation.construct_iff _ _ _).mpr
    ⟨Vav.Checker.validate_canonical _ _ _ rfl budget, rfl⟩

private def declaration : assignment.Declaration :=
  ⟨⟨⟨1#usize, .Parameter 0#usize⟩, alloc.vec.Vec.deref template.assignment.condition.bytes⟩,
    0#usize, ⟨1#usize, 1#usize⟩⟩

private theorem declaration_realized :
    Vav.AssignmentRealization.Realizes (.Parameter 0#usize) ⟨1, by decide⟩ declaration :=
  Vav.Quotation.realizes ⟨1#usize, .Parameter 0#usize⟩ _ (quotation 1#usize (.Parameter 0#usize) _)
    ⟨1, by decide⟩ rfl (by change 0 < 1; decide)
    (quotation_valid 1#usize (.Parameter 0#usize) _ (by change 13 ≤ 262144; decide)) _ rfl _ _
    ((Vav.AssignmentAdmission.admit_iff _ _ _).mpr ⟨rfl, rfl, rfl, by decide⟩)

private def checked (selector : encoding.Quotation) (code : Vav.Indexed.Term 2)
    (realizes : Vav.RecordContinuation.Realizes ⟨false, selector⟩ ⟨false, code⟩) :
    Desc.Vave.Record.Checked template ⟨false, selector⟩ where
  declaration := declaration
  view := rfl
  scope := ⟨1, by decide⟩
  realized := declaration_realized
  entry := .value (.param ⟨0, by decide⟩)
  body := ⟨rfl, .value _ _ _ (by simp [program.Program.lower, term.Term.lower, core.lower])
    (by change 0 < 1; decide) rfl (.parameter _ (by decide)), rfl, rfl,
    by decide, by decide, by decide⟩
  cases := ⟨false, code⟩
  selector := realizes

/-- Totality is inhabited by checked nonconstant generated consumers with the original empty captures. -/
theorem joint_records_checked : RecordsChecked jointSource := by
  intro item member
  simp only [jointSource, source, List.mem_cons, List.mem_nil_iff, or_false] at member
  rcases member with rfl | rfl
  · exact ⟨checked parity (.param ⟨0, by decide⟩)
      ⟨rfl, rfl, .parameter _ (by decide), quotation_valid 2#usize (.Parameter 0#usize) _
        (by change 13 ≤ 262144; decide)⟩,
      (), rfl, fun slot => Fin.elim0 slot⟩
  · exact ⟨checked complement (.branch (.param ⟨0, by decide⟩) (.lit false) (.lit true))
      ⟨rfl, rfl, .conditional (.parameter _ (by decide)) (.literal _) (.literal _),
        quotation_valid 2#usize (.Choose (.Parameter 0#usize) (.Literal false) (.Literal true)) _
          (by change 45 ≤ 262144; decide)⟩, (), rfl, fun slot => Fin.elim0 slot⟩

/-- Literal consumers remain constant through the actual generated selector. -/
theorem generated_constants (bit : Bool) :
    build (constantSource bit) = ok ⟨[bit], [bit]⟩ ∧
    states (⟨[bit], [bit]⟩ : Profile (constantSource bit)) = 1 := by
  cases bit <;> simp [build, row, constantSource, source, tail, literal, template, quotation,
    owned.continuation.TailView.select, owned.continuation.TailView.bind, record.Program.bind_captures,
    assignment.Quotation.declaration, encoding.Quotation.checked_bytes, assignment.Declaration.impl.condition,
    encoding.CheckedBytes.impl.term, term.Term.evaluate, core.evaluate,
    assignment.Declaration.impl.lengths, record.continuation.Continuation.apply, record.evaluate, states]

theorem generated_parity_and_complement :
    build paritySource = ok ⟨[false], [true]⟩ ∧
    build complementSource = ok ⟨[true], [false]⟩ ∧
    states (⟨[false], [true]⟩ : Profile paritySource) = 2 ∧
    states (⟨[true], [false]⟩ : Profile complementSource) = 2 := by
  simp [build, row, paritySource, complementSource, source, tail, parity, complement, template, quotation,
    owned.continuation.TailView.select, owned.continuation.TailView.bind, record.Program.bind_captures,
    assignment.Quotation.declaration, encoding.Quotation.checked_bytes, assignment.Declaration.impl.condition,
    encoding.CheckedBytes.impl.term, term.Term.evaluate, core.evaluate,
    assignment.Declaration.impl.lengths, record.continuation.Continuation.apply, record.evaluate, states]

/-- OR is always true, while the complete ordered observation still has two states. -/
theorem joint_vector_not_aggregate :
    build jointSource = ok ⟨[false, true], [true, false]⟩ ∧
    states (⟨[false, true], [true, false]⟩ : Profile jointSource) = 2 ∧
    ([false, true].any id = true ∧ [true, false].any id = true) ∧
    firstDifference [false, true] [true, false] = some 0 := by
  simp [build, row, jointSource, source, tail, parity, complement, template, quotation,
    owned.continuation.TailView.select, owned.continuation.TailView.bind, record.Program.bind_captures,
    assignment.Quotation.declaration, encoding.Quotation.checked_bytes, assignment.Declaration.impl.condition,
    encoding.CheckedBytes.impl.term, term.Term.evaluate, core.evaluate,
    assignment.Declaration.impl.lengths, record.continuation.Continuation.apply, record.evaluate, states,
    firstDifference]

theorem empty_one_state :
    build emptySource = ok ⟨[], []⟩ ∧ states (⟨[], []⟩ : Profile emptySource) = 1 := by
  simp [build, row, emptySource, source, states]

private def guardedTemplate : record.Program :=
  ⟨⟨quotation 2#usize (.Parameter 1#usize) (by change 20 ≤ Usize.max; scalar_tac), 1#usize, ⟨1#usize, 1#usize⟩⟩,
    ⟨2#usize, .Value ⟨2#usize, .Parameter 0#usize⟩ ⟨2#usize, .Parameter 0#usize⟩, 1#usize, 1#usize⟩⟩

private def guarded (bit : Bool) : owned.sequence.Captured :=
  ⟨⟨⟨1#u8, ⟨.Append, .Constant false⟩,
    ⟨[⟨.Append, guardedTemplate, ⟨false, parity⟩⟩], by change 1 ≤ Usize.max; scalar_tac⟩⟩⟩,
    ⟨[bit], by change 1 ≤ Usize.max; scalar_tac⟩⟩

private def AdmittedFixture (captured : owned.sequence.Captured) : Prop :=
  owned.sequence.Program.admit captured.program.source 3#usize = ok (.Ok captured.program) ∧
    owned.sequence.Program.capture captured.program captured.captures = ok (.Ok captured)

private theorem admitted_fixture (captured : owned.sequence.Captured)
    (scope : SourceScoped captured.program.source)
    (bound : captured.program.source.tails.val.length + 1 ≤ 3)
    (captures : captured.captures.val.length = captured.program.source.«parameters».val) :
    AdmittedFixture captured := by
  exact ⟨(admission_iff _ _ _).mpr ⟨bound, scope, rfl⟩,
    (capture_iff _ _ _).mpr ⟨captures, rfl⟩⟩

/-- Every named generated fixture also crosses the actual admission and capture entry points. -/
theorem named_fixture_admission (bit : Bool) :
    AdmittedFixture (constantSource bit) ∧ AdmittedFixture paritySource ∧
    AdmittedFixture complementSource ∧ AdmittedFixture jointSource ∧ AdmittedFixture reversedSource ∧
    AdmittedFixture emptySource ∧ AdmittedFixture (guarded bit) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply admitted_fixture
    · simp [SourceScoped, TailScoped, Vav.Owned.PureScoped, constantSource, paritySource,
        complementSource, jointSource, reversedSource, emptySource, source, tail, template, guarded,
        guardedTemplate]
    · simp [constantSource, paritySource, complementSource, jointSource, reversedSource,
        emptySource, source, guarded]
    · rfl

/-- Rebuilding with a changed captured guard changes this discriminating observation. -/
theorem changed_capture_rebuilds :
    build (guarded false) = ok ⟨[false], [false]⟩ ∧
    build (guarded true) = ok ⟨[true], [true]⟩ ∧
    ¬ build (guarded true) = ok ⟨[false], [false]⟩ := by
  simp [build, row, guarded, guardedTemplate, parity, quotation,
    owned.continuation.TailView.select, owned.continuation.TailView.bind, record.Program.bind_captures,
    assignment.Quotation.declaration, encoding.Quotation.checked_bytes, assignment.Declaration.impl.condition,
    encoding.CheckedBytes.impl.term, term.Term.evaluate, core.evaluate,
    assignment.Declaration.impl.lengths, record.continuation.Continuation.apply, record.evaluate]

/-- Equal type shape is insufficient: the exact build result is tied to this source and captures. -/
theorem reordered_source_rejected :
    build reversedSource = ok ⟨[true, false], [false, true]⟩ ∧
    ¬ build reversedSource = ok ⟨[false, true], [true, false]⟩ ∧
    ¬ build complementSource = ok ⟨[false], [true]⟩ := by
  simp [build, row, reversedSource, complementSource, source, tail, parity, complement, template, quotation,
    owned.continuation.TailView.select, owned.continuation.TailView.bind, record.Program.bind_captures,
    assignment.Quotation.declaration, encoding.Quotation.checked_bytes, assignment.Declaration.impl.condition,
    encoding.CheckedBytes.impl.term, term.Term.evaluate, core.evaluate,
    assignment.Declaration.impl.lengths, record.continuation.Continuation.apply, record.evaluate]

/-- Source admission and capture do not drop the second, possibly unreachable, tail. -/
theorem joint_source_admitted :
    owned.sequence.Program.admit jointSource.program.source 3#usize = ok (.Ok jointSource.program) ∧
    owned.sequence.Program.capture jointSource.program jointSource.captures = ok (.Ok jointSource) := by
  constructor
  · apply (admission_iff _ _ _).mpr
    exact ⟨by decide, by simp [SourceScoped, TailScoped, jointSource, source, tail, template,
      Vav.Owned.PureScoped], rfl⟩
  · exact (capture_iff _ _ _).mpr ⟨rfl, rfl⟩

theorem generated_future_exact (m n : Nat) :
    decode (⟨[false, true], [true, false]⟩ : Profile jointSource) m =
      decode (⟨[false, true], [true, false]⟩ : Profile jointSource) n ↔
    ∀ r, observe jointSource (m + r) = observe jointSource (n + r) :=
  decode_exact jointSource _ joint_vector_not_aggregate.1 m n

/-- Actual successful append provenance advances precisely one prefix position. -/
theorem append_toggles (before after : desc.State) (bit : Bool)
    (transition : Desc.AppendTransition before bit after) :
    decode (⟨[false, true], [true, false]⟩ : Profile jointSource) after.prefix.val.length =
      generator (⟨[false, true], [true, false]⟩ : Profile jointSource)
        (decode (⟨[false, true], [true, false]⟩ : Profile jointSource) before.prefix.val.length) ∧
    decode (⟨[false, true], [true, false]⟩ : Profile jointSource) after.prefix.val.length ≠
      decode (⟨[false, true], [true, false]⟩ : Profile jointSource) before.prefix.val.length := by
  have length : after.prefix.val.length = before.prefix.val.length + 1 := by
    simp [transition.2.2.1]
  constructor
  · rw [length]
    exact decode_succ _ _
  · intro equal
    have values := congrArg (fun s : State (⟨[false, true], [true, false]⟩ : Profile jointSource) => s.val) equal
    simp [decode, length] at values
    omega

/-- The generated admitted append actually returns the snapshot whose profile toggles. -/
theorem actual_append_toggles (before : desc.State) (bit : Bool) (env : Slice Bool)
    (allowance : before.allowance ≠ 0#u64) (epoch : before.epoch ≠ core.num.U64.MAX)
    (room : before.prefix.val.length < Usize.max) :
    ∃ outcome after, desc.run_admitted (Desc.Frame.write bit) env before = ok outcome ∧
      outcome.resource = some after ∧ Desc.AppendTransition before bit after ∧
      decode (⟨[false, true], [true, false]⟩ : Profile jointSource) after.prefix.val.length =
        generator (⟨[false, true], [true, false]⟩ : Profile jointSource)
          (decode (⟨[false, true], [true, false]⟩ : Profile jointSource) before.prefix.val.length) ∧
      decode (⟨[false, true], [true, false]⟩ : Profile jointSource) after.prefix.val.length ≠
        decode (⟨[false, true], [true, false]⟩ : Profile jointSource) before.prefix.val.length := by
  obtain ⟨outcome, after, actual, snapshot, _, transition⟩ := Desc.Frame.write_returns bit env before allowance epoch room
  exact ⟨outcome, after, actual, snapshot, transition, append_toggles before after bit transition⟩

/-- Preparation denial returns the very same residual, including its pending selection. -/
theorem denial_keeps_readout {I E : Type} (invoker : vave.continuation.protected.Invoker I E)
    (residual : Residual) (before after : desc.Store) (limits : desc.prepared.Limits)
    (provider next : I) (error : desc.prepared.PrepareError E) (count : Usize) (program : desc.Program)
    (size : Prepared.invocations residual.prepared = ok count) (within : residual.next < count)
    (picked : Residual.pending residual = ok program)
    (call : invoker.invoke provider before program residual.attempted limits = ok (.Err error, next, after))
    (profile : Profile residual.prepared.source) (built : build residual.prepared.source = ok profile) :
    Residual.resume_with invoker residual before limits provider = ok (.Paused error residual, after, next) ∧
      build residual.prepared.source = ok profile ∧ Residual.pending residual = ok program :=
  ⟨resume_denied invoker residual before after limits provider next error count program size within picked call,
    built, picked⟩

/-! ### Actual runs that instantiate `run_trace` -/

/-- Event equality as a Boolean test, so that the fixture invoker needs no event instance. -/
private def sameEvent : desc.Event → desc.Event → Bool
  | .Write key bit, .Write key' bit' => decide (key = key') && decide (bit = bit')
  | .RefuseAllowance, .RefuseAllowance => true
  | .RefuseEpoch, .RefuseEpoch => true
  | .RefuseDomain, .RefuseDomain => true
  | .Fault, .Fault => true
  | .Close key written, .Close key' written' =>
    decide (key = key') && decide (written = written')
  | _, _ => false

private theorem sameEvent_iff (a b : desc.Event) : sameEvent a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [sameEvent]

private def sameEvents : List desc.Event → List desc.Event → Bool
  | [], [] => true
  | a :: left, b :: right => sameEvent a b && sameEvents left right
  | _, _ => false

private theorem sameEvents_iff :
    ∀ (left right : List desc.Event), sameEvents left right = true ↔ left = right
  | [], [] => by simp [sameEvents]
  | [], _ :: _ => by simp [sameEvents]
  | _ :: _, [] => by simp [sameEvents]
  | a :: left, b :: right => by simp [sameEvents, sameEvent_iff, sameEvents_iff left right]

/-- The protocol invocation that a raw store outcome and renewed handle represent, if any. -/
def invocationOf (outcome : desc.Outcome) (renewed : Option desc.Handle) :
    Option vave.Invocation :=
  match outcome.tag, outcome.resource, renewed with
  | .Ok, some state, some owner =>
    some (.Returned ⟨owner, state, ⟨outcome.history, outcome.trace⟩⟩)
  | .Refusal, some state, some owner =>
    some (.Refused ⟨owner, state, ⟨outcome.history, outcome.trace⟩⟩)
  | .Fault, none, none => some (.Faulted ⟨outcome.history, outcome.trace⟩)
  | _, _, _ => none

/-- A classified outcome is represented by the receipt that carries it. -/
theorem invocationOf_represents (outcome : desc.Outcome) (renewed : Option desc.Handle)
    (invocation : vave.Invocation) (classified : invocationOf outcome renewed = some invocation)
    (state : desc.State) (trace : alloc.vec.Vec desc.Event) :
    Desc.Vave.Protected.Represents ⟨outcome, renewed, state, trace⟩ invocation := by
  obtain ⟨tag, history, resource, events⟩ := outcome
  unfold invocationOf at classified
  split at classified <;> simp only [Option.some.injEq, reduceCtorEq] at classified <;>
    subst classified <;> simp_all [Desc.Vave.Protected.Represents, Desc.Vave.invocationRaw,
      Desc.Vave.endpointOutcome, Desc.Vave.faultOutcome]

/-- A store-backed fixture invoker, not the canonical factory: it runs the program on the store
and returns the receipt only when the commit contract checks; otherwise it answers a preparation
error and keeps the store. -/
def checkedInvoker : vave.continuation.protected.Invoker Unit Unit where
  invoke provider store program owner _ :=
    match desc.Store.view store owner, desc.Store.run store program owner (Slice.new Bool) with
    | ok (.Ok state), ok (.Ok (outcome, renewed), after) =>
      match desc.Store.view after owner, invocationOf outcome renewed with
      | ok (.Err .Stale), some _ =>
        if after.leases.val.length = after.resources.val.length ∧
            sameEvents after.trace.val (store.trace.val ++ outcome.trace.val) = true then
          ok (.Ok ⟨outcome, renewed, state, store.trace⟩, provider, after)
        else ok (.Err .StepCount, provider, store)
      | _, _ => ok (.Err .StepCount, provider, store)
    | _, _ => ok (.Err .StepCount, provider, store)

/-- The checked invoker satisfies the existing local invocation law. -/
theorem checked_law : InvocationLaw checkedInvoker := by
  constructor
  · intro provider before program owner limits error next after call
    simp only [checkedInvoker] at call
    split at call
    · split at call
      · split at call
        · simp at call
        · simp only [Result.ok.injEq, Prod.mk.injEq] at call
          exact call.2.2.symm
      · simp only [Result.ok.injEq, Prod.mk.injEq] at call
        exact call.2.2.symm
    · simp only [Result.ok.injEq, Prod.mk.injEq] at call
      exact call.2.2.symm
  · intro provider before request owner limits receipt next after _ _ call
    simp only [checkedInvoker] at call
    split at call
    · rename_i state outcome renewed middle viewed ran
      split at call
      · rename_i invocation stale classified
        split at call
        · rename_i checks
          simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at call
          obtain ⟨rfl, -, rfl⟩ := call
          exact ⟨⟨ran, viewed, rfl, checks.1, stale⟩, (sameEvents_iff _ _).mp checks.2, invocation,
            invocationOf_represents outcome renewed invocation classified state before.trace⟩
        · simp at call
      · simp at call
    · simp at call

/-- From an owned claim with room and a lease below the ceiling, the checked invoker returns a
receipt for a primitive program; a renewed handle carries the next lease. -/
theorem checked_call (before : desc.Store) (origin : Desc.Claim) (frame : List Desc.Claim)
    (owns : Desc.Owns before (origin :: frame)) (operation : owned.Operation) (bit : Bool)
    (room : Desc.StoreRunRoom before (Desc.Source.primitive operation bit) origin.state)
    (lease : origin.handle.lease.val < U64.max) (limits : desc.prepared.Limits) :
    ∃ receipt after, checkedInvoker.invoke () before (Desc.Source.primitive operation bit)
        origin.handle limits = ok (.Ok receipt, (), after) ∧
      ∀ renewed, receipt.owner = some renewed →
        renewed.lease.val = origin.handle.lease.val + 1 := by
  have inScope : Desc.Scoped (Desc.Source.primitive operation bit) :=
    Desc.admitted_scoped (Desc.Source.request operation bit).admitted
  obtain ⟨current, stateEq, live⟩ := Desc.view_ok owns.invariant.shape owns.head
  have liveSlot : (Desc.slot before origin.handle owns.invariant.shape current).live = true := by
    rw [← stateEq]
    exact live
  have roomSlot : Desc.StoreRunRoom before (Desc.Source.primitive operation bit)
      (Desc.slot before origin.handle owns.invariant.shape current) := by
    rw [← stateEq]
    exact room
  obtain ⟨outcome, stored, nextLease, events, _, _, _, _, leaseEq, _, ran, _, _⟩ :=
    Desc.run_live_spec owns.invariant.shape current liveSlot (env := Slice.new Bool) rfl lease
      inScope roomSlot
  have judgment := owns.run_judgment (Desc.Source.primitive operation bit) (Slice.new Bool)
    inScope room
  rw [ran] at judgment
  have post := judgment
  simp only [Desc.RunJudgment] at post
  obtain ⟨invocation, classified⟩ : ∃ invocation, invocationOf outcome (outcome.resource.map
      (fun _ => { store := before.identity, key := origin.handle.key, lease := nextLease })) =
      some invocation := by
    have shape := post.shape
    unfold invocationOf
    cases tag : outcome.tag <;> cases resource : outcome.resource <;>
      simp_all [Desc.OutcomeShape]
  refine ⟨⟨outcome, outcome.resource.map
      (fun _ => { store := before.identity, key := origin.handle.key, lease := nextLease }),
      origin.state, before.trace⟩,
    ⟨before.identity, before.resources.set origin.handle.key stored,
      before.leases.set origin.handle.key nextLease, events⟩, ?_, ?_⟩
  · simp only [checkedInvoker, owns.head, ran, post.stale, classified]
    rw [if_pos ⟨post.frame.invariant.shape, (sameEvents_iff _ _).mpr post.trace⟩]
  · intro renewed owner
    cases resource : outcome.resource <;> simp only [resource, Option.map_none, Option.map_some,
      reduceCtorEq, Option.some.injEq] at owner
    rw [← owner]
    exact leaseEq

/-- The parity source has checked record evidence for its one tail. -/
theorem parity_records_checked : RecordsChecked paritySource := by
  intro item member
  simp only [paritySource, source, List.mem_cons, List.mem_nil_iff, or_false] at member
  subst member
  exact ⟨checked parity (.param ⟨0, by decide⟩)
      ⟨rfl, rfl, .parameter _ (by decide), quotation_valid 2#usize (.Parameter 0#usize) _
        (by change 13 ≤ 262144; decide)⟩,
    (), rfl, fun slot => Fin.elim0 slot⟩

private def parityPlan : Prepared :=
  ⟨paritySource, Desc.Source.primitive .Append false, ⟨[compiledTail (tail parity)], by scalar_tac⟩⟩

/-- The hand-built plan is the compiled plan of the parity source. -/
theorem parity_compiled : Compiled parityPlan := by
  refine ⟨⟨?_, rfl⟩, by change 2 ≤ Usize.max; scalar_tac, rfl, false, rfl, rfl⟩
  simp [SourceScoped, TailScoped, Vav.Owned.PureScoped, parityPlan, paritySource, source, tail,
    template, quotation]

private def startState (allowance : U64) : desc.State :=
  ⟨0#usize, 0#u64, alloc.vec.Vec.new Bool, allowance, true⟩

private def startStore (allowance : U64) : desc.Store :=
  ⟨0#u32, ⟨[startState allowance], by scalar_tac⟩, ⟨[0#u64], by scalar_tac⟩,
    alloc.vec.Vec.new desc.Event⟩

private def entry : desc.Handle := ⟨0#u32, 0#usize, 0#u64⟩

private def emptyJournal : Journal := ⟨⟨[none, none], by scalar_tac⟩, 0#usize⟩

/-- The entry handle owns the one fresh resource of the fixture store. -/
theorem start_owns (allowance : U64) :
    Desc.Owns (startStore allowance) [⟨entry, startState allowance⟩] := by
  have wf : Desc.Wf (startStore allowance) := rfl
  have current : Desc.Current (startStore allowance) entry := ⟨rfl, rfl⟩
  refine ⟨⟨wf, ?_⟩, by simp, ?_⟩
  · intro i bound
    simp only [startStore, List.length_singleton, Nat.lt_one_iff] at bound
    subst bound
    rfl
  · intro claim member
    simp only [List.mem_singleton] at member
    subst member
    exact Desc.view_live wf current rfl

private theorem small_successor (index next : Usize) (distance : next.val = index.val + 1) :
    index + 1#usize = ok next := by
  obtain ⟨value, actual, added⟩ := spec_imp_exists
    (Usize.add_spec (x := index) (y := 1#usize) (by have := next.hmax; scalar_tac))
  have same : value = next := UScalar.eq_of_val_eq (by scalar_tac)
  simpa only [same] using actual

private theorem plan_count : Prepared.invocations parityPlan = ok 2#usize := by
  obtain ⟨count, size, value, _⟩ := compiled_count parityPlan parity_compiled
  have same : count = 2#usize := UScalar.eq_of_val_eq value
  simpa only [same] using size

/-- The first call from a fresh resource with a positive allowance: an actual returning append
of `false`, whose renewed handle owns the written resource. -/
private theorem first_step (allowance : U64) (positive : allowance ≠ 0#u64)
    (limits : desc.prepared.Limits) :
    ∃ first middle written owner,
      checkedInvoker.invoke () (startStore allowance) (Desc.Source.primitive .Append false) entry
        limits = ok (.Ok first, (), middle) ∧
      first.outcome.tag = .Ok ∧ first.outcome.resource = some written ∧ first.owner = some owner ∧
      written.prefix.val = [false] ∧ written.epoch.val = 1 ∧
      written.allowance.val + 1 = allowance.val ∧
      middle.trace.val = [.Write 0#usize false] ∧ owner.lease.val = 1 ∧
      Desc.Owns middle [⟨owner, written⟩] ∧
      Prepared.selected parityPlan 0#usize first = ok true := by
  have owns := start_owns allowance
  have room : Desc.StoreRunRoom (startStore allowance) (Desc.Source.primitive .Append false)
      (startState allowance) := by
    constructor
    · change 0 + 1 ≤ Usize.max
      scalar_tac
    · change 0 + 2 * 1 ≤ Usize.max
      scalar_tac
  obtain ⟨first, middle, call, lease⟩ := checked_call (startStore allowance)
    ⟨entry, startState allowance⟩ [] owns .Append false room (by change 0 < U64.max; scalar_tac)
    limits
  obtain ⟨post, _, _, wrote⟩ := call_outcome checked_law () _ .Append false
    ⟨entry, startState allowance⟩ [] limits first () middle call owns room
  obtain ⟨written, transition, appended, -, -⟩ := wrote positive
    (epoch_below _ (by change 0 + 1 ≤ U64.max; scalar_tac))
  obtain ⟨tag, resource, trace⟩ := appended rfl
  let packet := post.returned (.inl tag)
  have state : packet.claim.state = written := Option.some.inj (packet.resource.symm.trans resource)
  have prefixEq : written.prefix.val = [false] := by simpa [startState] using transition.2.2.1
  have ownsAfter : Desc.Owns middle [⟨packet.claim.handle, written⟩] := by
    rw [← state]
    exact (post.returned_owns packet).1
  refine ⟨first, middle, written, packet.claim.handle, call, tag, resource, packet.handle, prefixEq,
    by simpa [startState] using transition.2.2.2.1, by simpa [startState] using transition.2.2.2.2,
    by rw [post.trace, trace]; rfl, by rw [lease _ packet.handle]; rfl, ownsAfter, ?_⟩
  apply (prepared_selected parityPlan parity_records_checked _ generated_parity_and_complement.1
    0#usize first written (by decide) resource true).mpr
  simp [out_decode, output, odd, prefixEq]

/-- The fixture's first bit, and its room and epoch premises, for any allowance. -/
theorem fixture_premises (allowance : U64) :
    owned.sequence.Captured.first parityPlan.source =
        ok (parityPlan.source.program.source.first.operation, false) ∧
      ResumeRoom parityPlan 0#usize (startStore allowance) (startState allowance) ∧
      (startState allowance).epoch.val + min (startState allowance).allowance.val
        (effective (⟨[false], [true]⟩ : Profile parityPlan.source) false) ≤ U64.max := by
  refine ⟨rfl, ⟨by change 0 + (1 + 1 - 0) ≤ Usize.max; scalar_tac,
    by change 0 + 2 * (1 + 1 - 0) ≤ Usize.max; scalar_tac⟩, ?_⟩
  have effectiveTwo : effective (⟨[false], [true]⟩ : Profile parityPlan.source) false = 2 := rfl
  rw [effectiveTwo]
  change 0 + min allowance.val 2 ≤ U64.max
  scalar_tac

/-- **An actual completed run.** From a fresh resource with allowance two, the driver appends
`false`, then the parity tail reads the odd cursor and appends `true`, and the run completes. -/
theorem parity_run (limits : desc.prepared.Limits) :
    ∃ execution after receipts attempts,
      Run checkedInvoker limits ⟨parityPlan, 0#usize, false, entry, emptyJournal⟩
        (startStore 2#u64) () (.Stopped execution) after () receipts attempts := by
  obtain ⟨first, middle, written, owner, call0, tag0, resource0, owner0, prefix0, epoch0,
    allowance0, middleTrace, lease0, owns1, selection0⟩ := first_step 2#u64 (by decide) limits
  have room1 : Desc.StoreRunRoom middle (Desc.Source.primitive .Append true) written := by
    constructor
    · change written.prefix.val.length + 1 ≤ Usize.max
      rw [prefix0]
      scalar_tac
    · change middle.trace.val.length + 2 * 1 ≤ Usize.max
      rw [middleTrace]
      scalar_tac
  obtain ⟨second, final, call1, _⟩ := checked_call middle ⟨owner, written⟩ [] owns1 .Append true
    room1 (by rw [lease0]; scalar_tac) limits
  obtain ⟨post1, _, _, wrote1⟩ := call_outcome checked_law () middle .Append true ⟨owner, written⟩
    [] limits second () final call1 owns1 room1
  have positive1 : written.allowance ≠ 0#u64 := by
    intro zero
    rw [zero] at allowance0
    simp at allowance0
  have below1 : written.epoch ≠ core.num.U64.MAX := by
    apply epoch_below
    rw [epoch0]
    scalar_tac
  obtain ⟨_, _, appended1, -, -⟩ := wrote1 positive1 below1
  obtain ⟨tag1, _, _⟩ := appended1 rfl
  let packet1 := post1.returned (.inl tag1)
  let start : Residual := ⟨parityPlan, 0#usize, false, entry, emptyJournal⟩
  let advanced := nextResidual start 1#usize true owner first
  let done := nextResidual advanced 2#usize true packet1.claim.handle second
  have picked1 : Residual.pending advanced = ok (Desc.Source.primitive .Append true) :=
    pending_tail parityPlan 1#usize true owner advanced.journal 0#usize _ (by decide)
      (successor_predecessor 0#usize 1#usize rfl)
      (Desc.vec_index parityPlan.tails 0#usize (by change 0 < 1; decide))
  have finished := Run.completed (invoker := checkedInvoker) (limits := limits) done final ()
    2#usize plan_count (by change ¬ (2 < 2); decide)
  have later := Run.continued advanced middle () 2#usize 2#usize _ final () second
    packet1.claim.handle true _ final () [] 0 plan_count (by change 1 < 2; decide)
    (by simp [advanced, start, nextResidual, emptyJournal]) rfl
    (small_successor 1#usize 2#usize rfl) rfl picked1 call1 tag1 packet1.handle
    (by intro impossible; change 2 < 2 at impossible; omega) (fun _ => rfl) finished
  exact ⟨_, _, _, _, Run.continued start (startStore 2#u64) () 2#usize 1#usize _ middle () first
    owner true _ final () [second] 1 plan_count (by change 0 < 2; decide) rfl rfl
    (small_successor 0#usize 1#usize rfl) rfl rfl call0 tag0 owner0 (fun _ => selection0)
    (by intro impossible; change 2 ≤ 1 at impossible; omega) later⟩

/-- **An actual exhausted run.** From a fresh resource with allowance one, the driver appends
`false`; the parity tail then refuses on the spent allowance without writing. -/
theorem exhausted_run (limits : desc.prepared.Limits) :
    ∃ execution after receipts attempts,
      Run checkedInvoker limits ⟨parityPlan, 0#usize, false, entry, emptyJournal⟩
        (startStore 1#u64) () (.Stopped execution) after () receipts attempts := by
  obtain ⟨first, middle, written, owner, call0, tag0, _, owner0, prefix0, _, allowance0,
    middleTrace, lease0, owns1, selection0⟩ := first_step 1#u64 (by decide) limits
  have room1 : Desc.StoreRunRoom middle (Desc.Source.primitive .Append true) written := by
    constructor
    · change written.prefix.val.length + 1 ≤ Usize.max
      rw [prefix0]
      scalar_tac
    · change middle.trace.val.length + 2 * 1 ≤ Usize.max
      rw [middleTrace]
      scalar_tac
  obtain ⟨second, final, call1, _⟩ := checked_call middle ⟨owner, written⟩ [] owns1 .Append true
    room1 (by rw [lease0]; scalar_tac) limits
  obtain ⟨_, zero1, _, _⟩ := call_outcome checked_law () middle .Append true ⟨owner, written⟩ []
    limits second () final call1 owns1 room1
  have spent : written.allowance = 0#u64 := by
    apply UScalar.eq_of_val_eq
    have : written.allowance.val = 0 := by
      change written.allowance.val + 1 = 1 at allowance0
      omega
    simpa using this
  obtain ⟨tag1, _, _⟩ := zero1 spent
  let start : Residual := ⟨parityPlan, 0#usize, false, entry, emptyJournal⟩
  let advanced := nextResidual start 1#usize true owner first
  have picked1 : Residual.pending advanced = ok (Desc.Source.primitive .Append true) :=
    pending_tail parityPlan 1#usize true owner advanced.journal 0#usize _ (by decide)
      (successor_predecessor 0#usize 1#usize rfl)
      (Desc.vec_index parityPlan.tails 0#usize (by change 0 < 1; decide))
  have later := Run.stopped (invoker := checkedInvoker) (limits := limits) advanced middle ()
    2#usize 2#usize _ final () second .Refused plan_count (by change 1 < 2; decide)
    (by simp [advanced, start, nextResidual, emptyJournal]) rfl
    (small_successor 1#usize 2#usize rfl) rfl picked1 call1 (.inl ⟨rfl, tag1⟩)
  exact ⟨_, _, _, _, Run.continued start (startStore 1#u64) () 2#usize 1#usize _ middle () first
    owner true _ final () [second] 1 plan_count (by change 0 < 2; decide) rfl rfl
    (small_successor 0#usize 1#usize rfl) rfl rfl call0 tag0 owner0 (fun _ => selection0)
    (by intro impossible; change 2 ≤ 1 at impossible; omega) later⟩

/-- **`run_trace` on the completed run.** The store receives `false` then `true`, the run
completes, and the renewed handle owns the prefix `[false, true]`. -/
theorem parity_trace (limits : desc.prepared.Limits) :
    ∃ execution after receipts attempts,
      Run checkedInvoker limits ⟨parityPlan, 0#usize, false, entry, emptyJournal⟩
        (startStore 2#u64) () (.Stopped execution) after () receipts attempts ∧
      receiptTrace receipts = [.Write 0#usize false, .Write 0#usize true] ∧
      after.trace.val = [.Write 0#usize false, .Write 0#usize true] ∧
      execution.stop = .Completed ∧
      ∃ last owner returned, receipts.getLast? = some last ∧ last.owner = some owner ∧
        Desc.Owns after [⟨owner, returned⟩] ∧ returned.prefix.val = [false, true] := by
  obtain ⟨execution, after, receipts, attempts, run⟩ := parity_run limits
  obtain ⟨firstCall, room, -⟩ := fixture_premises 2#u64
  obtain ⟨traceEq, storeEq, stopEq, last, latest, _, live⟩ := run_trace_bounded checked_law
    parityPlan parity_compiled parity_records_checked ⟨[false], [true]⟩
    generated_parity_and_complement.1 false firstCall entry emptyJournal (startStore 2#u64)
    (startState 2#u64) [] (start_owns 2#u64) room (by change 0 + 2 ≤ U64.max; scalar_tac) run
  have model : trace (⟨[false], [true]⟩ : Profile parityPlan.source) false
      (odd (startState 2#u64).prefix.val.length) (startState 2#u64).allowance.val =
      (.completed, [false, true]) := rfl
  rw [model] at traceEq storeEq stopEq live
  obtain ⟨owner, returned, ownerEq, _, owns, prefixEq⟩ := live nofun
  exact ⟨execution, after, receipts, attempts, run, traceEq, storeEq, stopEq, last, owner,
    returned, latest, ownerEq, owns, prefixEq⟩

/-- **`run_trace` on the exhausted run.** The model ends `exhausted`; the runtime reports
`Refused`, and the store records the one write and then the allowance refusal with no write. -/
theorem exhausted_trace (limits : desc.prepared.Limits) :
    ∃ execution after receipts attempts,
      Run checkedInvoker limits ⟨parityPlan, 0#usize, false, entry, emptyJournal⟩
        (startStore 1#u64) () (.Stopped execution) after () receipts attempts ∧
      receiptTrace receipts = [.Write 0#usize false, .RefuseAllowance] ∧
      after.trace.val = [.Write 0#usize false, .RefuseAllowance] ∧
      execution.stop = .Refused ∧
      ∃ last owner returned, receipts.getLast? = some last ∧ last.owner = some owner ∧
        Desc.Owns after [⟨owner, returned⟩] ∧ returned.prefix.val = [false] := by
  obtain ⟨execution, after, receipts, attempts, run⟩ := exhausted_run limits
  obtain ⟨firstCall, room, epoch⟩ := fixture_premises 1#u64
  obtain ⟨traceEq, storeEq, stopEq, last, latest, _, live⟩ := run_trace checked_law parityPlan
    parity_compiled parity_records_checked ⟨[false], [true]⟩ generated_parity_and_complement.1
    false firstCall entry emptyJournal (startStore 1#u64) (startState 1#u64) [] (start_owns 1#u64)
    room epoch run
  have model : trace (⟨[false], [true]⟩ : Profile parityPlan.source) false
      (odd (startState 1#u64).prefix.val.length) (startState 1#u64).allowance.val =
      (.exhausted, [false]) := rfl
  rw [model] at traceEq storeEq stopEq live
  obtain ⟨owner, returned, ownerEq, _, owns, prefixEq⟩ := live nofun
  exact ⟨execution, after, receipts, attempts, run, traceEq, storeEq, stopEq, last, owner,
    returned, latest, ownerEq, owns, prefixEq⟩


/-! ### A session with a pause in the middle, and a fenced resume -/

/-- The invoker with a budget of accepted calls as its provider: at zero it denies with a
storage error and keeps the store; otherwise it spends one and calls `invoker`. -/
def budgeted {E : Type} (invoker : vave.continuation.protected.Invoker Unit E) (error : E) :
    vave.continuation.protected.Invoker Nat E where
  invoke budget store program owner limits :=
    match budget with
    | 0 => ok (.Err (.Storage error), 0, store)
    | spent + 1 => do
      let (result, _, after) ← invoker.invoke () store program owner limits
      ok (result, spent, after)

/-- A budget keeps the invocation law. -/
theorem budgeted_law {E : Type} {invoker : vave.continuation.protected.Invoker Unit E}
    (law : InvocationLaw invoker) (error : E) : InvocationLaw (budgeted invoker error) := by
  constructor
  · intro budget before program owner limits refusal next after call
    cases budget with
    | zero => exact (Prod.mk.inj (Prod.mk.inj (ok.inj call)).2).2.symm
    | succ spent =>
      simp only [budgeted] at call
      cases inner : invoker.invoke () before program owner limits with
      | ok value =>
        obtain ⟨result, _, middle⟩ := value
        rw [inner] at call
        have parts := ok.inj call
        simp only [Prod.mk.injEq] at parts
        obtain ⟨rfl, -, rfl⟩ := parts
        exact law.denied () before program owner limits _ () _ inner
      | fail _ => simp [inner] at call
      | div => simp [inner] at call
  · intro budget before request owner limits receipt next after empty wf call
    cases budget with
    | zero => cases call
    | succ spent =>
      simp only [budgeted] at call
      cases inner : invoker.invoke () before request.program owner limits with
      | ok value =>
        obtain ⟨result, _, middle⟩ := value
        rw [inner] at call
        have parts := ok.inj call
        simp only [Prod.mk.injEq] at parts
        obtain ⟨rfl, -, rfl⟩ := parts
        exact law.returned () before request owner limits _ () _ empty wf inner
      | fail _ => simp [inner] at call
      | div => simp [inner] at call

/-- The checked fixture with a budget of accepted calls. -/
private abbrev budgetInvoker : vave.continuation.protected.Invoker Nat Unit :=
  budgeted checkedInvoker ()

/-- A budgeted call with budget left is the checked call. -/
private theorem budget_call {store after : desc.Store} {program : desc.Program}
    {owner : desc.Handle} {limits : desc.prepared.Limits}
    {result : core.result.Result desc.prepared.Receipt (desc.prepared.PrepareError Unit)}
    (spent : Nat) (call : checkedInvoker.invoke () store program owner limits =
      ok (result, (), after)) :
    budgetInvoker.invoke (spent + 1) store program owner limits = ok (result, spent, after) := by
  simp only [budgetInvoker, budgeted, call, bind_tc_ok]
  rfl

/-- The first run at budget one: the driver appends `false`, then the parity tail is denied on
the spent budget, and the run pauses at the second call with the store it wrote. -/
private theorem budget_first_run (limits : desc.prepared.Limits) :
    ∃ (first : desc.prepared.Receipt) (middle : desc.Store) (owner : desc.Handle)
      (written : desc.State),
      Run budgetInvoker limits ⟨parityPlan, 0#usize, false, entry, emptyJournal⟩
        (startStore 2#u64) 1
        (.Paused (.Storage ()) (nextResidual ⟨parityPlan, 0#usize, false, entry, emptyJournal⟩
          1#usize true owner first)) middle 0 [first] 2 ∧
      middle.trace.val = [.Write 0#usize false] ∧ owner.lease.val = 1 ∧
      Desc.Owns middle [⟨owner, written⟩] ∧ written.prefix.val = [false] ∧
      written.epoch.val = 1 ∧ written.allowance.val + 1 = 2 := by
  obtain ⟨first, middle, written, owner, call0, tag0, _, owner0, prefix0, epoch0,
    allowance0, middleTrace, lease0, owns1, selection0⟩ := first_step 2#u64 (by decide) limits
  let start : Residual := ⟨parityPlan, 0#usize, false, entry, emptyJournal⟩
  let advanced := nextResidual start 1#usize true owner first
  have picked1 : Residual.pending advanced = ok (Desc.Source.primitive .Append true) :=
    pending_tail parityPlan 1#usize true owner advanced.journal 0#usize _ (by decide)
      (successor_predecessor 0#usize 1#usize rfl)
      (Desc.vec_index parityPlan.tails 0#usize (by change 0 < 1; decide))
  have denied : budgetInvoker.invoke 0 middle (Desc.Source.primitive .Append true) owner limits =
      ok (.Err (.Storage ()), 0, middle) := rfl
  have paused := Run.denied (invoker := budgetInvoker) (limits := limits) advanced middle 0
    2#usize _ middle 0 (.Storage ()) plan_count (by change 1 < 2; decide) picked1 denied
  exact ⟨first, middle, owner, written, Run.continued start (startStore 2#u64) 1 2#usize 1#usize _
    middle 0 first owner true _ middle 0 [] 1 plan_count (by change 0 < 2; decide) rfl rfl
    (small_successor 0#usize 1#usize rfl) rfl rfl (budget_call 0 call0) tag0 owner0
    (fun _ => selection0) (by intro impossible; change 2 ≤ 1 at impossible; omega) paused,
    middleTrace, lease0, owns1, prefix0, epoch0, allowance0⟩

/-- **A session with a pause in the middle.** With budget one, the first run appends `false` and
pauses at the parity tail; resumed at the store it left with budget one, the residual appends
`true` and completes. The two runs write exactly the trace of the unpaused run, `parity_trace`. -/
theorem paused_parity_trace (limits : desc.prepared.Limits) :
    ∃ (paused : Residual) (middle after : desc.Store) (first : desc.prepared.Receipt)
      (execution : Execution) (later : List desc.prepared.Receipt) (attempts : Nat),
      Run budgetInvoker limits ⟨parityPlan, 0#usize, false, entry, emptyJournal⟩
        (startStore 2#u64) 1 (.Paused (.Storage ()) paused) middle 0 [first] 2 ∧
      Run budgetInvoker limits paused middle 1 (.Stopped execution) after 0 later attempts ∧
      receiptTrace ([first] ++ later) = [.Write 0#usize false, .Write 0#usize true] ∧
      after.trace.val = [.Write 0#usize false, .Write 0#usize true] ∧
      execution.stop = .Completed := by
  obtain ⟨first, middle, owner, written, run1, middleTrace, lease0, owns1, prefix0, epoch0,
    allowance0⟩ := budget_first_run limits
  let start : Residual := ⟨parityPlan, 0#usize, false, entry, emptyJournal⟩
  let advanced := nextResidual start 1#usize true owner first
  have room1 : Desc.StoreRunRoom middle (Desc.Source.primitive .Append true) written := by
    constructor
    · change written.prefix.val.length + 1 ≤ Usize.max
      rw [prefix0]
      scalar_tac
    · change middle.trace.val.length + 2 * 1 ≤ Usize.max
      rw [middleTrace]
      scalar_tac
  obtain ⟨second, final, call1, _⟩ := checked_call middle ⟨owner, written⟩ [] owns1 .Append
    true room1 (by rw [lease0]; scalar_tac) limits
  obtain ⟨post1, _, _, wrote1⟩ := call_outcome checked_law () middle .Append true
    ⟨owner, written⟩ [] limits second () final call1 owns1 room1
  have positive1 : written.allowance ≠ 0#u64 := by
    intro zero
    rw [zero] at allowance0
    simp at allowance0
  have below1 : written.epoch ≠ core.num.U64.MAX := by
    apply epoch_below
    rw [epoch0]
    scalar_tac
  obtain ⟨_, _, appended1, -, -⟩ := wrote1 positive1 below1
  obtain ⟨tag1, _, _⟩ := appended1 rfl
  let packet1 := post1.returned (.inl tag1)
  let done := nextResidual advanced 2#usize true packet1.claim.handle second
  have picked1 : Residual.pending advanced = ok (Desc.Source.primitive .Append true) :=
    pending_tail parityPlan 1#usize true owner advanced.journal 0#usize _ (by decide)
      (successor_predecessor 0#usize 1#usize rfl)
      (Desc.vec_index parityPlan.tails 0#usize (by change 0 < 1; decide))
  have finished := Run.completed (invoker := budgetInvoker) (limits := limits) done final 0
    2#usize plan_count (by change ¬ (2 < 2); decide)
  have run2 := Run.continued advanced middle 1 2#usize 2#usize _ final 0 second
    packet1.claim.handle true _ final 0 [] 0 plan_count (by change 1 < 2; decide)
    (by simp [advanced, start, nextResidual, emptyJournal]) rfl
    (small_successor 1#usize 2#usize rfl) rfl picked1 (budget_call 0 call1) tag1 packet1.handle
    (by intro impossible; change 2 < 2 at impossible; omega) (fun _ => rfl) finished
  have session : Session budgetInvoker Same start (startStore 2#u64) (.Stopped _) final
      ([first] ++ [second]) := .pause run1 rfl (.last run2)
  obtain ⟨firstCall, room, -⟩ := fixture_premises 2#u64
  obtain ⟨traceEq, storeEq, stopEq, -⟩ := session_trace_same (budgeted_law checked_law ())
    parityPlan parity_compiled parity_records_checked ⟨[false], [true]⟩
    generated_parity_and_complement.1 false firstCall entry emptyJournal (startStore 2#u64)
    (startState 2#u64) [] (start_owns 2#u64) room (by change 0 + 2 ≤ U64.max; scalar_tac)
    session
  have model : trace (⟨[false], [true]⟩ : Profile parityPlan.source) false
      (odd (startState 2#u64).prefix.val.length) (startState 2#u64).allowance.val =
      (.completed, [false, true]) := rfl
  rw [model] at traceEq storeEq stopEq
  exact ⟨advanced, middle, final, first, _, [second], 1, run1, run2, traceEq, storeEq, stopEq⟩

private theorem fenced_resume_with_write (limits : desc.prepared.Limits) :
    ∃ (paused : Residual) (middle interfered : desc.Store) (first : desc.prepared.Receipt)
      (outcome : desc.Outcome) (renewed : Option desc.Handle),
      Run budgetInvoker limits ⟨parityPlan, 0#usize, false, entry, emptyJournal⟩
        (startStore 2#u64) 1 (.Paused (.Storage ()) paused) middle 0 [first] 2 ∧
      desc.Store.run middle (Desc.Source.primitive .Append true) paused.attempted
        (Slice.new Bool) = ok (.Ok (outcome, renewed), interfered) ∧
      outcome.trace.val = [.Write paused.attempted.key true] ∧
      desc.Store.view interfered paused.attempted = ok (.Err .Stale) ∧
      Run checkedInvoker limits paused interfered () (.Paused .StepCount paused) interfered ()
        [] 1 ∧
      ∀ progress after receipts attempts,
        Run checkedInvoker limits paused interfered () progress after () receipts attempts →
          (∃ error, progress = .Paused error paused) ∧ after = interfered ∧
            receipts = [] := by
  obtain ⟨first, middle, owner, written, run1, middleTrace, lease0, owns1, prefix0, epoch0,
    allowance0⟩ :=
    budget_first_run limits
  let start : Residual := ⟨parityPlan, 0#usize, false, entry, emptyJournal⟩
  let advanced := nextResidual start 1#usize true owner first
  have inScope : Desc.Scoped (Desc.Source.primitive .Append true) :=
    Desc.admitted_scoped (Desc.Source.request .Append true).admitted
  have room : ∀ state, desc.Store.view middle owner = ok (.Ok state) →
      Desc.StoreRunRoom middle (Desc.Source.primitive .Append true) state := by
    intro state viewed
    rw [owns1.head] at viewed
    cases core.result.Result.Ok.inj (ok.inj viewed)
    constructor
    · change written.prefix.val.length + 1 ≤ Usize.max
      rw [prefix0]
      scalar_tac
    · change middle.trace.val.length + 2 * 1 ≤ Usize.max
      rw [middleTrace]
      scalar_tac
  obtain ⟨result, interfered, copied, wfAfter, shape⟩ := Desc.store_run_total middle owner
    (Desc.Source.primitive .Append true) (Slice.new Bool) owns1.invariant.shape inScope room
  obtain ⟨current, stateEq, live⟩ := Desc.view_ok owns1.invariant.shape owns1.head
  have liveSlot : (Desc.slot middle owner owns1.invariant.shape current).live = true := by
    rw [← stateEq]
    exact live
  obtain ⟨outcome, _, _, _, evaluated, _, _, _, _, _, ran, _, _⟩ := Desc.run_live_spec
    owns1.invariant.shape current liveSlot (env := Slice.new Bool) rfl
    (by rw [lease0]; scalar_tac) inScope (by rw [← stateEq]; exact room written owns1.head)
  obtain ⟨resultEq, -⟩ := Prod.mk.inj (ok.inj (copied.symm.trans ran))
  subst resultEq
  have positive : written.allowance ≠ 0#u64 := by
    intro zero
    rw [zero] at allowance0
    simp at allowance0
  have below : written.epoch ≠ core.num.U64.MAX := by
    apply epoch_below
    rw [epoch0]
    scalar_tac
  obtain ⟨writeOutcome, _, writtenCall, _, events, _⟩ :=
    Desc.Frame.write_returns true (Slice.new Bool) written positive below
      (by rw [prefix0]; scalar_tac)
  rw [← stateEq] at evaluated
  have sameOutcome : outcome = writeOutcome := ok.inj (evaluated.symm.trans writtenCall)
  have keyEq : written.key = owner.key := (owns1.invariant.view_ok owns1.head).1
  have writeTrace : outcome.trace.val = [.Write owner.key true] := by
    rw [sameOutcome, ← keyEq]
    exact events
  obtain ⟨_, _, _, stale⟩ := shape
  have picked1 : Residual.pending advanced = ok (Desc.Source.primitive .Append true) :=
    pending_tail parityPlan 1#usize true owner advanced.journal 0#usize _ (by decide)
      (successor_predecessor 0#usize 1#usize rfl)
      (Desc.vec_index parityPlan.tails 0#usize (by change 0 < 1; decide))
  have refused : checkedInvoker.invoke () interfered (Desc.Source.primitive .Append true) owner
      limits = ok (.Err .StepCount, (), interfered) := by
    simp only [checkedInvoker, stale]
  have fencedRun := Run.denied (invoker := checkedInvoker) (limits := limits) advanced interfered
    () 2#usize _ interfered () .StepCount plan_count (by change 1 < 2; decide) picked1 refused
  refine ⟨advanced, middle, interfered, first, outcome, _, run1, copied, writeTrace, stale,
    fencedRun, ?_⟩
  intro progress after receipts attempts run
  obtain ⟨_, paused, same, none⟩ := resume_after_copy checked_law parity_compiled
    (by change 1 < 1 + 1; decide) owns1.invariant.shape _ _ inScope room _ _ copied run
  exact ⟨paused, same, none⟩

/-- **A fenced resume.** At the pause of `paused_parity_trace`, a write through a copy of the
residual's handle makes it stale. A resume through `checkedInvoker` at the written store then
pauses at once, and every such resume leaves that store unchanged and commits nothing. -/
theorem fenced_resume (limits : desc.prepared.Limits) :
    ∃ (paused : Residual) (middle interfered : desc.Store) (first : desc.prepared.Receipt)
      (outcome : desc.Outcome) (renewed : Option desc.Handle),
      Run budgetInvoker limits ⟨parityPlan, 0#usize, false, entry, emptyJournal⟩
        (startStore 2#u64) 1 (.Paused (.Storage ()) paused) middle 0 [first] 2 ∧
      desc.Store.run middle (Desc.Source.primitive .Append true) paused.attempted
        (Slice.new Bool) = ok (.Ok (outcome, renewed), interfered) ∧
      desc.Store.view interfered paused.attempted = ok (.Err .Stale) ∧
      Run checkedInvoker limits paused interfered () (.Paused .StepCount paused) interfered ()
        [] 1 ∧
      ∀ progress after receipts attempts,
        Run checkedInvoker limits paused interfered () progress after () receipts attempts →
          (∃ error, progress = .Paused error paused) ∧ after = interfered ∧
            receipts = [] := by
  obtain ⟨paused, middle, interfered, first, outcome, renewed, initial, copied, _, stale, fenced,
    retries⟩ := fenced_resume_with_write limits
  exact ⟨paused, middle, interfered, first, outcome, renewed, initial, copied, stale, fenced,
    retries⟩

/-- The same delivered pause resumes to completion at its quiet store. An accepted write through
its copied handle makes the same retry pause without effect at the changed store. Further retries
at that store keep the residual and commit nothing at every budget. -/
theorem same_pause_quiet_or_fenced (limits : desc.prepared.Limits) :
    ∃ (paused : Residual) (middle interfered after : desc.Store) (execution : Execution)
      (outcome : desc.Outcome) (renewed : Option desc.Handle),
      Residual.resume_with budgetInvoker ⟨parityPlan, 0#usize, false, entry, emptyJournal⟩
        (startStore 2#u64) limits 1 = ok (.Paused (.Storage ()) paused, middle, 0) ∧
      Residual.resume_with budgetInvoker paused middle limits 1 = ok (.Stopped execution, after, 0) ∧
      execution.stop = .Completed ∧ after.trace.val = [.Write 0#usize false, .Write 0#usize true] ∧
      desc.Store.run middle (Desc.Source.primitive .Append true) paused.attempted
        (Slice.new Bool) = ok (.Ok (outcome, renewed), interfered) ∧
      outcome.trace.val = [.Write paused.attempted.key true] ∧
      desc.Store.view interfered paused.attempted = ok (.Err .Stale) ∧
      Residual.resume_with budgetInvoker paused interfered limits 1 =
        ok (.Paused .StepCount paused, interfered, 0) ∧
      ∀ budget, Run budgetInvoker limits paused interfered budget
        (.Paused (if budget = 0 then .Storage () else .StepCount) paused)
        interfered budget.pred [] 1 := by
  obtain ⟨paused, middle, after, _, execution, _, _, initial, quiet, _, trace, stop⟩ :=
    paused_parity_trace limits
  obtain ⟨copiedPause, copiedMiddle, interfered, _, outcome, renewed, copiedInitial, copied, write,
    stale, fenced, _⟩ := fenced_resume_with_write limits
  obtain ⟨samePause, sameMiddle, _⟩ := initial.return_unique copiedInitial
  have pausedEq : paused = copiedPause := (Progress.Paused.inj samePause).2
  subst copiedPause
  subst copiedMiddle
  have retries : ∀ budget, Run budgetInvoker limits paused interfered budget
      (.Paused (if budget = 0 then .Storage () else .StepCount) paused)
      interfered budget.pred [] 1 := by
    intro budget
    cases fenced with
    | denied residual store provider count program returned next error size within picked call =>
      cases budget with
      | zero =>
        exact Run.denied paused interfered 0 count program interfered 0 (.Storage ()) size within
          picked rfl
      | succ spent =>
        exact Run.denied paused interfered (spent + 1) count program interfered spent .StepCount
          size within picked (budget_call spent call)
  exact ⟨paused, middle, interfered, after, execution, outcome, renewed, initial.emitted,
    quiet.emitted, stop, trace, copied, write, stale, (retries 1).emitted, retries⟩

end Minerva.Verification.Vave.Sequence.Readout.Examples


/-- info: 'Minerva.Verification.Vave.Sequence.Readout.Examples.joint_records_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.Examples.joint_records_checked

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.Examples.generated_constants' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.Examples.generated_constants

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.Examples.generated_parity_and_complement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.Examples.generated_parity_and_complement

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.Examples.joint_vector_not_aggregate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.Examples.joint_vector_not_aggregate

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.Examples.empty_one_state' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.Examples.empty_one_state

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.Examples.changed_capture_rebuilds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.Examples.changed_capture_rebuilds

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.Examples.reordered_source_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.Examples.reordered_source_rejected

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.Examples.joint_source_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.Examples.joint_source_admitted

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.Examples.generated_future_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.Examples.generated_future_exact

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.Examples.append_toggles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.Examples.append_toggles

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.Examples.denial_keeps_readout' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.Examples.denial_keeps_readout

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.Examples.actual_append_toggles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.Examples.actual_append_toggles

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.Examples.named_fixture_admission' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.Examples.named_fixture_admission

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.Examples.invocationOf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.Examples.invocationOf

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.Examples.invocationOf_represents' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.Examples.invocationOf_represents

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.Examples.checkedInvoker' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.Examples.checkedInvoker

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.Examples.checked_law' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.Examples.checked_law

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.Examples.checked_call' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.Examples.checked_call

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.Examples.parity_records_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.Examples.parity_records_checked

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.Examples.parity_compiled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.Examples.parity_compiled

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.Examples.start_owns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.Examples.start_owns

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.Examples.fixture_premises' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.Examples.fixture_premises

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.Examples.parity_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.Examples.parity_run

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.Examples.exhausted_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.Examples.exhausted_run

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.Examples.parity_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.Examples.parity_trace

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.Examples.exhausted_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.Examples.exhausted_trace

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.Examples.budgeted' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.Examples.budgeted

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.Examples.budgeted_law' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.Examples.budgeted_law

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.Examples.paused_parity_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.Examples.paused_parity_trace

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.Examples.fenced_resume' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.Examples.fenced_resume

/-- info: 'Minerva.Verification.Vave.Sequence.Readout.Examples.same_pause_quiet_or_fenced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Readout.Examples.same_pause_quiet_or_fenced
