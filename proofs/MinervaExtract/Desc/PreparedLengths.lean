import Desc.PreparedSchedule

open Aeneas Aeneas.Std Result
open affectio

namespace Desc.Prepared.Lengths

private theorem bind_ok {A B : Type} (x : Result A) (f : A → Result B) (b : B) :
    (x >>= f) = ok b ↔ ∃ a, x = ok a ∧ f a = ok b := by
  cases x <;> simp

theorem bounded (length extra limit total : Usize)
    (call : desc.prepared.bounded_length length extra limit = ok (some total)) :
    total.val = length.val + extra.val ∧ total.val ≤ limit.val := by
  unfold desc.prepared.bounded_length at call
  cases added : Usize.checked_add length extra with
  | none => simp [lift, added] at call
  | some sum =>
    simp only [lift, added, bind_tc_ok] at call
    split at call
    · rename_i within
      cases call
      have arithmetic := Usize.checked_add_bv_spec length extra
      rw [added] at arithmetic
      exact ⟨arithmetic.2.1, by simpa using within⟩
    · simp at call

structure Admitted (store : desc.Store) (before : desc.State) (limits : desc.prepared.Limits)
    (admission : desc.prepared.Admission) : Prop where
  prefix_length : admission.prefix_length.val = before.prefix.val.length +
    (if admission.refusal.isNone then 1 else 0)
  prefix_limit : admission.prefix_length.val ≤ limits.prefix.val
  events : desc.prepared.event_count admission.refusal.isNone admission.step.kind = ok admission.event_count
  trace : admission.trace_length.val = store.trace.val.length + admission.event_count.val
  trace_limit : admission.trace_length.val ≤ limits.trace.val

/-- Admission fixes the sizes before the first provider call. -/
theorem admit (E : Type) (store : desc.Store) (program : desc.Program)
    (handle : desc.Handle) (env : Slice Bool) (limits : desc.prepared.Limits)
    (admission : desc.prepared.Admission)
    (call : desc.prepared.admit E store program handle env limits = ok (.Ok admission)) :
    ∃ before, desc.Store.view store handle = ok (.Ok before) ∧ Admitted store before limits admission := by
  unfold desc.prepared.admit at call
  obtain ⟨view, hv, call⟩ := (bind_ok _ _ _).mp call
  cases view with
  | Err error => simp at call
  | Ok before =>
    dsimp only at call
    split at call
    · simp at call
    · cases generation : U64.checked_add handle.lease 1#u64 with
      | none => simp [lift, generation] at call
      | some lease =>
        simp only [lift, generation, bind_tc_ok] at call
        split at call
        · simp at call
        · obtain ⟨step, _, call⟩ := (bind_ok _ _ _).mp call
          obtain ⟨bit, _, call⟩ := (bind_ok _ _ _).mp call
          obtain ⟨refusal, _, call⟩ := (bind_ok _ _ _).mp call
          obtain ⟨events, he, call⟩ := (bind_ok _ _ _).mp call
          obtain ⟨length, hp, call⟩ := (bind_ok _ _ _).mp call
          cases length with
          | none => simp at call
          | some length =>
            obtain ⟨traceLength, ht, call⟩ := (bind_ok _ _ _).mp call
            cases traceLength with
            | none => simp at call
            | some traceLength =>
              cases call
              have prefixLength := bounded _ _ _ _ hp
              have traceLength := bounded _ _ _ _ ht
              refine ⟨before, hv, ?_, prefixLength.2, he, traceLength.1, traceLength.2⟩
              cases refusal <;> simpa [core.convert.num.FromUsizeBool.from] using prefixLength.1

theorem trace_shape (refusal : Option desc.Event) (key : Usize) (kind : desc.Kind)
    (bit : Bool) (tag : desc.Tag) (trace : alloc.vec.Vec desc.Event) (count : Usize)
    (shape : TraceShape refusal key kind bit tag trace)
    (events : desc.prepared.event_count refusal.isNone kind = ok count) :
    trace.val.length = count.val := by
  cases refusal <;> cases kind <;>
    simp_all [TraceShape, desc.prepared.event_count, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      desc.Kind.Insts.CoreCmpPartialEqKind.eq, desc.Kind.read_discriminant] <;> subst count <;> rfl

structure Filled (admission : desc.prepared.Admission) (ready : desc.prepared.Materialized) : Prop where
  prefix_length : ready.state.prefix.val.length = admission.prefix_length.val
  events : ready.outcome.trace.val.length = admission.event_count.val
  trace : ready.trace.val.length = admission.trace_length.val

/-- Logical contents establish exact fill lengths, independently of physical capacity. -/
theorem materialize {R E : Type} (reserve : desc.prepared.Reservation R E)
    (law : ReservationContents reserve) (store : desc.Store) (wf : Wf store)
    (program : desc.Program) (handle : desc.Handle) (env : Slice Bool)
    (limits : desc.prepared.Limits) (storage next : R) (ready : desc.prepared.Materialized)
    (call : desc.prepared.materialize reserve store program handle env limits storage = ok (.Ok ready, next)) :
    ∃ before admission, desc.prepared.admit E store program handle env limits = ok (.Ok admission) ∧
      Admitted store before limits admission ∧ Filled admission ready ∧
      StepImage before admission ready.state ready.outcome := by
  obtain ⟨before, admission, admitted, semantic, _, image, cumulative⟩ :=
    materialize_success reserve law store wf program handle env limits storage next ready call
  obtain ⟨observed, view, sizes⟩ := admit E store program handle env limits admission admitted
  have same : before = observed := by simpa [semantic.view] using view
  subst observed
  have prefixLength : ready.state.prefix.val.length = admission.prefix_length.val := by
    rw [sizes.prefix_length]
    cases refusal : admission.refusal with
    | none =>
      have pushed : alloc.vec.Vec.push before.prefix admission.bit = ok ready.state.prefix := by
        simpa [refusal] using image.prefix_call
      simp [push_success _ _ _ pushed]
    | some event =>
      have equal : before.prefix = ready.state.prefix := by simpa [refusal] using image.prefix_call
      simp [← equal]
  have events := trace_shape _ _ _ _ _ _ _ image.trace sizes.events
  refine ⟨before, admission, admitted, sizes, ⟨prefixLength, events, ?_⟩, image⟩
  simp [cumulative, sizes.trace, events]

def fault (admission : desc.prepared.Admission) : Bool :=
  match admission.refusal, admission.step.kind with
  | none, .FaultAfterAppend => true
  | _, _ => false

/-- A reservation plan fixed by admission, before any reservation succeeds. -/
def requests (admission : desc.prepared.Admission) : List Schedule.Request :=
  Schedule.requests admission admission.prefix_length (fault admission)

theorem predicted_fault {before : desc.State} {admission : desc.prepared.Admission}
    {ready : desc.prepared.Materialized} (image : StepImage before admission ready.state ready.outcome) :
    Schedule.faulted ready.outcome.tag = fault admission := by
  have trace := image.trace
  cases refusal : admission.refusal <;> cases kind : admission.step.kind <;>
    simp [TraceShape, refusal, kind] at trace <;> simp [trace.1, Schedule.faulted, fault, refusal, kind]

theorem request_demand (admission : desc.prepared.Admission) :
    Schedule.demand (requests admission) =
      ⟨(if fault admission then 1 else 3) * admission.prefix_length.val,
       admission.event_count.val + admission.trace_length.val, if fault admission then 0 else 1⟩ := by
  rw [requests, Schedule.requests_demand]
  cases fault admission <;> simp [Nat.succ_mul, Nat.add_assoc]

/-- Successful construction realizes the independently computed request plan. -/
theorem successful_requests {R E : Type} (reserve : desc.prepared.Reservation R E)
    (law : ReservationContents reserve) (log : R → List Schedule.Attempt)
    (tracks : Schedule.Tracks reserve log) (store : desc.Store) (wf : Wf store)
    (program : desc.Program) (handle : desc.Handle) (env : Slice Bool)
    (limits : desc.prepared.Limits) (storage next : R) (ready : desc.prepared.Materialized)
    (call : desc.prepared.materialize reserve store program handle env limits storage = ok (.Ok ready, next)) :
    ∃ before admission, desc.prepared.admit E store program handle env limits = ok (.Ok admission) ∧
      Admitted store before limits admission ∧ Filled admission ready ∧
      log next = log storage ++ Schedule.accepted (requests admission) := by
  obtain ⟨before, admission, admitted, sizes, filled, image⟩ :=
    materialize reserve law store wf program handle env limits storage next ready call
  obtain ⟨added, calls, path⟩ :=
    Schedule.materialize_path reserve store program handle env limits storage next (.Ok ready) call
  have recorded := calls.trace log tracks
  cases path with
  | complete a ready admitted' =>
    have same : admission = a := by simpa [admitted] using admitted'
    subst a
    have copyLength : alloc.vec.Vec.len ready.state.prefix = admission.prefix_length :=
      UScalar.eq_of_val_eq filled.prefix_length
    exact ⟨before, admission, admitted, sizes, filled,
      by simpa [requests, copyLength, predicted_fault image] using recorded⟩

end Desc.Prepared.Lengths

/-- info: 'Desc.Prepared.Lengths.bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Lengths.bounded
/-- info: 'Desc.Prepared.Lengths.Admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Lengths.Admitted
/-- info: 'Desc.Prepared.Lengths.admit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Lengths.admit
/-- info: 'Desc.Prepared.Lengths.trace_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Lengths.trace_shape
/-- info: 'Desc.Prepared.Lengths.Filled' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Lengths.Filled
/-- info: 'Desc.Prepared.Lengths.materialize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Lengths.materialize
/-- info: 'Desc.Prepared.Lengths.fault' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.Lengths.fault
/-- info: 'Desc.Prepared.Lengths.requests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Lengths.requests
/-- info: 'Desc.Prepared.Lengths.predicted_fault' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Lengths.predicted_fault
/-- info: 'Desc.Prepared.Lengths.request_demand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Lengths.request_demand
/-- info: 'Desc.Prepared.Lengths.successful_requests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Lengths.successful_requests
