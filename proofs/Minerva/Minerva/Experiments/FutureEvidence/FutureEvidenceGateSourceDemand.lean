import Minerva.Experiments.FutureEvidence.FutureEvidenceGateSourceOriginEndpoint

/-! A request exposes the current append and its typed environment.
Advancing through `Demand.attempt` or `Demand.Commits` accounts for the
issued commit and reaches the continuation of that request. -/

namespace Minerva.Experiments.FutureEvidence.GateSource.Origin

structure Request where
  context : List Ty
  env : Env context
  before : Journal
  entry : Entry

def Request.commit (request : Request) : Commit := request.before.issued request.entry

inductive Demand (sort : Ty) where
  | done (result : Returned sort) (journal : Journal)
  | refused (reason : Refusal) (journal : Journal)
  | request (pending : Request) (resume : Unit → Demand sort)

namespace Demand

variable {sort a b : Ty}

def journal : Demand sort → Journal
  | .done _ journal | .refused _ journal => journal
  | .request pending _ => pending.before

def thenDo (body : Returned a → Journal → Demand b) : Demand a → Demand b
  | .done result journal => body result journal
  | .refused reason journal => .refused reason journal
  | .request pending resume => .request pending fun () => thenDo body (resume ())

def prepend (committed : List Commit) : Outcome sort → Outcome sort
  | .error rejection => .error { rejection with events := committed ++ rejection.events }
  | .ok output => .ok { output with events := committed ++ output.events }

private theorem prepend_append (first second : List Commit) (outcome : Outcome sort) :
    prepend first (prepend second outcome) = prepend (first ++ second) outcome := by
  cases outcome <;> simp [prepend, List.append_assoc]

/-- Complete the supplied demand and report its events. An extracted
continuation reports its own suffix. Use `Commits.completes` to combine it
with the earlier recorded prefix. -/
def complete : Demand sort → Outcome sort
  | .done result journal => .ok ⟨result, journal, []⟩
  | .refused reason journal => .error ⟨reason, journal, []⟩
  | .request pending resume => prepend [pending.commit] (complete (resume ()))

private def finishThen (body : Returned a → Journal → Outcome b) : Outcome a → Outcome b
  | .error rejection => .error rejection
  | .ok output => prepend output.events (body output.result output.finish)

private theorem complete_thenDo (body : Returned a → Journal → Demand b) (demand : Demand a) :
    (demand.thenDo body).complete = finishThen (fun result journal => (body result journal).complete)
      demand.complete := by
  induction demand with
  | done result journal =>
    cases completed : (body result journal).complete <;> simp [thenDo, complete, finishThen, prepend, completed]
  | refused => rfl
  | request pending resume ih =>
    simp only [thenDo, complete, ih]
    cases (resume ()).complete with
    | error => rfl
    | ok first =>
      exact prepend_append [pending.commit] first.events ((body first.result first.finish).complete)

private def observe (binding : Binding) (journal : Journal) (value : Commit → Returned sort) :
    Demand sort :=
  match binding.resolve journal with
  | .ok commit => .done (value commit) journal
  | .error reason => .refused reason journal

private theorem complete_observe (binding : Binding) (journal : Journal)
    (value : Commit → Returned sort) :
    (observe binding journal value).complete = match binding.resolve journal with
      | .error reason => .error ⟨reason, journal, []⟩
      | .ok commit => .ok ⟨value commit, journal, []⟩ := by
  unfold observe
  cases binding.resolve journal <;> rfl

/-- A denied preparation reports no commit and does not force the thunk. A
successful preparation supplies exactly this issued commit to the trace. -/
def attempt (accept : Bool) (demand : Demand sort) : Demand sort × List Commit :=
  if accept then
    match demand with
    | .request pending resume => (resume (), [pending.commit])
    | .done .. | .refused .. => (demand, [])
  else (demand, [])

theorem attempt_denied (demand : Demand sort) :
    demand.attempt false = (demand, []) := rfl

theorem attempt_accepted (pending : Request) (resume : Unit → Demand sort) :
    (Demand.request pending resume).attempt true = (resume (), [pending.commit]) := rfl

/-- The reached demand follows the committed prefix of this particular
suspended computation. No alternate continuation can be supplied here. -/
inductive Commits {sort : Ty} : Demand sort → List Commit → Demand sort → Prop where
  | nil (demand : Demand sort) : Commits demand [] demand
  | cons (pending : Request) (resume : Unit → Demand sort) {events residual} :
      Commits (resume ()) events residual →
      Commits (.request pending resume) (pending.commit :: events) residual

theorem attempt_commits (accept : Bool) (demand : Demand sort) :
    Commits demand (demand.attempt accept).2 (demand.attempt accept).1 := by
  cases accept with
  | false => exact .nil demand
  | true =>
    cases demand with
    | done => exact .nil _
    | refused => exact .nil _
    | request pending resume => exact .cons pending resume (.nil _)

theorem Commits.append {current middle residual : Demand sort} {earlier suffix}
    (first : Commits current earlier middle) (last : Commits middle suffix residual) :
    Commits current (earlier ++ suffix) residual := by
  induction first with
  | nil => exact last
  | cons pending resume _ ih => exact .cons pending resume (ih last)

theorem Commits.completes {current residual : Demand sort} {events}
    (steps : Commits current events residual) :
    current.complete = prepend events residual.complete := by
  induction steps with
  | nil demand =>
    cases demand.complete <;> rfl
  | cons pending resume _ ih =>
    rw [complete, ih, prepend_append]
    rfl

theorem Commits.done_exact {current : Demand sort} {result journal events}
    (steps : Commits current events (.done result journal)) :
    current.complete = .ok ⟨result, journal, events⟩ := by
  simpa [complete, prepend] using steps.completes

theorem Commits.refused_exact {current : Demand sort} {reason journal events}
    (steps : Commits current events (.refused reason journal)) :
    current.complete = .error ⟨reason, journal, events⟩ := by
  simpa [complete, prepend] using steps.completes

/-- The current journal is the exact state the pending request will extend.
This invariant rules out thunks which resume from a fabricated journal. -/
inductive AtJournal {sort : Ty} : Journal → Demand sort → Prop where
  | done (result : Returned sort) (journal : Journal) : AtJournal journal (.done result journal)
  | refused (reason : Refusal) (journal : Journal) : AtJournal journal (.refused reason journal)
  | request (pending : Request) (resume : Unit → Demand sort) :
      AtJournal (pending.before.append pending.entry) (resume ()) →
      AtJournal pending.before (.request pending resume)

theorem AtJournal.exact {start : Journal} {demand : Demand sort}
    (valid : AtJournal start demand) : demand.journal = start := by
  cases valid <;> rfl

private theorem AtJournal.thenDo {start : Journal} {demand : Demand a}
    (valid : AtJournal start demand) (body : Returned a → Journal → Demand b)
    (validBody : ∀ result journal, AtJournal journal (body result journal)) :
    AtJournal start (demand.thenDo body) := by
  induction valid with
  | done result journal => exact validBody result journal
  | refused reason journal => exact .refused reason journal
  | request pending resume _ ih => exact .request pending _ ih

private theorem AtJournal.observe (binding : Binding) (journal : Journal)
    (value : Commit → Returned sort) : AtJournal journal (Demand.observe binding journal value) := by
  unfold Demand.observe
  split
  · exact .done _ _
  · exact .refused _ _

theorem Commits.reaches {current residual : Demand sort} {events start}
    (steps : Commits current events residual) (valid : AtJournal start current) :
    ∃ middle, Trace start events middle ∧ AtJournal middle residual := by
  induction steps generalizing start with
  | nil => exact ⟨start, .nil start, valid⟩
  | cons pending resume _ ih =>
    cases valid with
    | request _ _ tail =>
      obtain ⟨middle, trace, residualValid⟩ := ih tail
      exact ⟨middle, .cons pending.entry trace, residualValid⟩

end Demand

def Code.demand {context : List Ty} {sort : Ty} (code : Code context sort)
    (env : Env context) (start : Journal) : Demand sort :=
  match code with
  | .pure expression => .done ⟨expression.eval env, none⟩ start
  | .append selection capture =>
    let entry := selection.entry (capture.eval env)
    .request ⟨_, env, start, entry⟩ fun () =>
      .done ⟨selection.display, some (start.issued entry)⟩ (start.append entry)
  | .choose test left right =>
    if test.eval env then left.demand env start else right.demand env start
  | .bind producer body =>
    (producer.demand env start).thenDo fun first middle =>
      body.demand (.cons first.value env) middle
  | .letOrigin producer body =>
    (producer.demand env start).thenDo fun first middle =>
      body.demand (.cons first.binding env) middle
  | .read ref =>
    Demand.observe (ref.lookup env) start fun commit => ⟨borrowed commit, none⟩
  | .project endpoint ref =>
    Demand.observe (ref.lookup env) start fun commit => ⟨endpoint.select (borrowed commit), none⟩
  | .forward ref =>
    Demand.observe (ref.lookup env) start fun commit => ⟨(ref.lookup env).value, some commit⟩

/-- Draining a demand agrees with interpretation for every open source term.
At a bind the proof applies the continuation induction hypothesis only at
the producer's actual result and journal. -/
theorem Code.complete_demand {context sort} (code : Code context sort) (env : Env context)
    (start : Journal) : (code.demand env start).complete = code.run env start := by
  induction code generalizing start with
  | pure => rfl
  | append => rfl
  | choose test left right leftIH rightIH =>
    cases evaluated : test.eval env <;> simp [demand, run, evaluated, leftIH, rightIH]
  | bind producer body producerIH bodyIH =>
    rw [demand, Demand.complete_thenDo, producerIH, run]
    simp only [bodyIH]
    cases producer.run env start <;> rfl
  | letOrigin producer body producerIH bodyIH =>
    rw [demand, Demand.complete_thenDo, producerIH, run]
    simp only [bodyIH]
    cases producer.run env start <;> rfl
  | read ref =>
    rw [demand, run]
    exact Demand.complete_observe (sort := .record) (ref.lookup env) start
      (fun commit => ⟨borrowed commit, none⟩)
  | project endpoint ref =>
    rw [demand, run]
    exact Demand.complete_observe (sort := .bit) (ref.lookup env) start
      (fun commit => ⟨endpoint.select (borrowed commit), none⟩)
  | forward ref =>
    rw [demand, run]
    exact Demand.complete_observe (sort := .display) (ref.lookup env) start
      (fun commit => ⟨(ref.lookup env).value, some commit⟩)

theorem Code.demand_ok_iff {context : List Ty} {sort : Ty} {code : Code context sort}
    {env start output} :
    (code.demand env start).complete = .ok output ↔
      Eval code env start output.result output.finish output.events := by
  rw [code.complete_demand, Code.run_ok_iff]

theorem Code.demand_refusal_trace {context : List Ty} {sort : Ty} (code : Code context sort)
    {env start refused} (failure : (code.demand env start).complete = .error refused) :
    Trace start refused.events refused.finish :=
  code.refusal_trace ((code.complete_demand env start).symm.trans failure)

theorem Code.demand_atJournal {context sort} (code : Code context sort) (env : Env context)
    (start : Journal) : Demand.AtJournal start (code.demand env start) := by
  induction code generalizing start with
  | pure => exact .done _ _
  | append selection capture =>
    refine .request ⟨_, env, start, selection.entry (capture.eval env)⟩ _ ?_
    exact .done _ _
  | choose test left right leftIH rightIH =>
    cases evaluated : test.eval env <;> simp [demand, evaluated, leftIH, rightIH]
  | bind producer body producerIH bodyIH =>
    exact (producerIH env start).thenDo _ (fun first middle => bodyIH (.cons first.value env) middle)
  | letOrigin producer body producerIH bodyIH =>
    exact (producerIH env start).thenDo _ (fun first middle => bodyIH (.cons first.binding env) middle)
  | read ref => exact .observe (ref.lookup env) start _
  | project endpoint ref => exact .observe (ref.lookup env) start _
  | forward ref => exact .observe (ref.lookup env) start _

/-- A paused prefix extends its own source journal. Completing that particular
residual, with the observed prefix prepended, gives the original outcome. -/
theorem Code.demand_prefix {context sort} (code : Code context sort) (env : Env context)
    (start : Journal) {events residual}
    (steps : Demand.Commits (code.demand env start) events residual) :
    Trace start events residual.journal ∧
      code.run env start = Demand.prepend events residual.complete := by
  obtain ⟨middle, trace, valid⟩ := steps.reaches (code.demand_atJournal env start)
  exact ⟨valid.exact.symm ▸ trace, (code.complete_demand env start).symm.trans steps.completes⟩

/-- The concrete endpoint program exposes its first append before computing
the second request. The second environment retains the projected bit and
the first lexical receipt. -/
theorem endpointProgram_demand (endpoint : Endpoint) (capture : Bool)
    (selection : Selection) (start : Journal) :
    let entry := selection.entry capture
    let first := start.issued entry
    let middle := start.append entry
    let bound : Binding := ⟨selection.display, some first⟩
    let bit := endpoint.select (borrowed first)
    let nextEntry := selection.entry bit
    (endpointProgram endpoint capture selection).demand .empty start =
      .request ⟨[], .empty, start, entry⟩ (fun () =>
        .request ⟨[.bit, .binding], .cons bit (.cons bound .empty), middle, nextEntry⟩ (fun () =>
          .done ⟨borrowed first, none⟩ (middle.append nextEntry))) := by
  let entry := selection.entry capture
  let first := start.issued entry
  let middle := start.append entry
  let bound : Binding := ⟨selection.display, some first⟩
  let bit := endpoint.select (borrowed first)
  let nextEntry := selection.entry bit
  have valid := Journal.contains_issued start entry
  have opened : bound.resolve middle = .ok first :=
    Binding.resolve_ok_iff.mpr ⟨rfl, rfl, valid⟩
  have openedLater : bound.resolve (middle.append nextEntry) = .ok first :=
    Binding.resolve_ok_iff.mpr ⟨rfl, rfl, Journal.contains_extend valid (Journal.extends_append _ _)⟩
  dsimp [bound, first, middle, entry] at opened
  dsimp [bound, first, middle, entry, bit, nextEntry] at openedLater
  simp [endpointProgram, Code.demand, Demand.thenDo, Demand.observe, Expr.eval, Ref.lookup,
    Returned.binding, opened, openedLater]

end Minerva.Experiments.FutureEvidence.GateSource.Origin

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Demand' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Demand

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Code.demand' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Code.demand

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Demand.attempt_denied' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Demand.attempt_denied

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Demand.attempt_accepted' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Demand.attempt_accepted

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Demand.attempt_commits' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Demand.attempt_commits

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Demand.Commits.append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Demand.Commits.append

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Demand.Commits.completes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Demand.Commits.completes

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Demand.Commits.done_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Demand.Commits.done_exact

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Demand.Commits.refused_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Demand.Commits.refused_exact

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Demand.AtJournal.exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Demand.AtJournal.exact

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Demand.Commits.reaches' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Demand.Commits.reaches

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Code.complete_demand' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Code.complete_demand

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Code.demand_ok_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Code.demand_ok_iff

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Code.demand_refusal_trace' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Code.demand_refusal_trace

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Code.demand_atJournal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Code.demand_atJournal

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Code.demand_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Code.demand_prefix

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.endpointProgram_demand' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.endpointProgram_demand
