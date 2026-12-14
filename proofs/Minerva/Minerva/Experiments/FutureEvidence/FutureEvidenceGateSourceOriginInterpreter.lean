import Minerva.Experiments.FutureEvidence.FutureEvidenceGateSourceOrigin

/-! A total interpreter for the scoped origin calculus and its exact evaluation judgment. -/

namespace Minerva.Experiments.FutureEvidence.GateSource.Origin

instance (journal : Journal) (commit : Commit) : Decidable (journal.Contains commit) := by
  unfold Journal.Contains
  infer_instance

instance (expected : Anchor) (journal : Journal) (commit : Commit) :
    Decidable (Compatible expected journal commit) := by
  unfold Compatible
  infer_instance

inductive Refusal where
  | missingCommit
  | mismatchedDisplay
  | foreignCommit
  deriving DecidableEq, Repr

/-- A typed lexical binding is permitted to contain a pure return.
Opening it for a receipt-sensitive operation can therefore refuse. -/
def Binding.resolve (binding : Binding) (journal : Journal) : Except Refusal Commit :=
  match binding.origin with
  | none => .error .missingCommit
  | some commit =>
      if binding.value = commit.entry.display then
        if journal.Contains commit then .ok commit else .error .foreignCommit
      else .error .mismatchedDisplay

theorem Binding.resolve_ok_iff {binding : Binding} {journal : Journal} {commit : Commit} :
    binding.resolve journal = .ok commit ↔
      binding.origin = some commit ∧ binding.value = commit.entry.display ∧ journal.Contains commit :=
  by
    cases known : binding.origin with
    | none => simp [Binding.resolve, known]
    | some actual =>
      by_cases display : binding.value = actual.entry.display <;>
        by_cases valid : journal.Contains actual <;>
        simp [Binding.resolve, known, display, valid] <;>
        aesop

structure Execution (sort : Ty) where
  result : Returned sort
  finish : Journal
  events : List Commit

structure Rejected where
  reason : Refusal
  finish : Journal
  events : List Commit
  deriving DecidableEq, Repr

abbrev Outcome (sort : Ty) := Except Rejected (Execution sort)

private def sequence {a b : Ty} (producer : Outcome a)
    (body : Execution a → Outcome b) : Outcome b :=
  match producer with
  | .error refused => .error refused
  | .ok first =>
      match body first with
      | .error refused => .error { refused with events := first.events ++ refused.events }
      | .ok last => .ok { last with events := first.events ++ last.events }

private def readBinding {sort : Ty} (binding : Binding) (journal : Journal)
    (value : Commit → Returned sort) : Outcome sort :=
  match binding.resolve journal with
  | .error reason => .error ⟨reason, journal, []⟩
  | .ok commit => .ok ⟨value commit, journal, []⟩

def Code.run {context : List Ty} {sort : Ty} (code : Code context sort) (env : Env context)
    (start : Journal) : Outcome sort :=
  match code with
  | .pure expression => .ok ⟨⟨expression.eval env, none⟩, start, []⟩
  | .append selection capture =>
      let entry := selection.entry (capture.eval env)
      let commit := start.issued entry
      .ok ⟨⟨selection.display, some commit⟩, start.append entry, [commit]⟩
  | .choose test left right =>
      if test.eval env = true then left.run env start else right.run env start
  | .bind producer body =>
      sequence (producer.run env start) fun first =>
        body.run (.cons first.result.value env) first.finish
  | .letOrigin producer body =>
      sequence (producer.run env start) fun first =>
        body.run (.cons first.result.binding env) first.finish
  | .read ref =>
      readBinding (ref.lookup env) start fun commit => ⟨borrowed commit, none⟩
  | .project endpoint ref =>
      readBinding (ref.lookup env) start fun commit => ⟨endpoint.select (borrowed commit), none⟩
  | .forward ref =>
      readBinding (ref.lookup env) start fun commit => ⟨(ref.lookup env).value, some commit⟩

theorem Eval.run_ok {context sort} {code : Code context sort} {env start result finish events}
    (evaluation : Eval code env start result finish events) :
    code.run env start = .ok ⟨result, finish, events⟩ := by
  induction evaluation with
  | pure => rfl
  | append => rfl
  | choose _ ih =>
      split at ih <;> simp [Code.run, *]
  | bind _ _ first last => simp [Code.run, sequence, first, last]
  | letOrigin _ _ first last => simp [Code.run, sequence, first, last]
  | read selected display valid =>
      simp [Code.run, readBinding, Binding.resolve_ok_iff.mpr ⟨selected, display, valid⟩]
  | project selected display valid =>
      simp [Code.run, readBinding, Binding.resolve_ok_iff.mpr ⟨selected, display, valid⟩]
  | forward selected display valid =>
      simp [Code.run, readBinding, Binding.resolve_ok_iff.mpr ⟨selected, display, valid⟩]

theorem Code.eval_of_run {context sort} (code : Code context sort) {env start output}
    (success : code.run env start = .ok output) :
    Eval code env start output.result output.finish output.events := by
  induction code generalizing start with
  | pure expression =>
      simp only [Code.run, Except.ok.injEq] at success
      subst output
      exact .pure expression _ _
  | append selection capture =>
      simp only [Code.run, Except.ok.injEq] at success
      subst output
      exact .append selection capture _ _
  | choose test left right leftIH rightIH =>
      rw [Code.run] at success
      split at success
      next branch =>
        exact .choose (by simpa [branch] using leftIH success)
      next branch =>
        exact .choose (by simpa [branch] using rightIH success)
  | bind producer body firstIH bodyIH =>
      cases firstRun : producer.run env start with
      | error reason => simp [Code.run, sequence, firstRun] at success
      | ok first =>
        cases bodyRun : body.run (.cons first.result.value env) first.finish with
        | error reason => simp [Code.run, sequence, firstRun, bodyRun] at success
        | ok last =>
          simp only [Code.run, sequence, firstRun, bodyRun, Except.ok.injEq] at success
          subst output
          exact .bind (firstIH firstRun) (bodyIH bodyRun)
  | letOrigin producer body firstIH bodyIH =>
      cases firstRun : producer.run env start with
      | error reason => simp [Code.run, sequence, firstRun] at success
      | ok first =>
        cases bodyRun : body.run (.cons first.result.binding env) first.finish with
        | error reason => simp [Code.run, sequence, firstRun, bodyRun] at success
        | ok last =>
          simp only [Code.run, sequence, firstRun, bodyRun, Except.ok.injEq] at success
          subst output
          exact .letOrigin (firstIH firstRun) (bodyIH bodyRun)
  | read ref =>
      cases opened : (ref.lookup env).resolve start with
      | error reason => simp [Code.run, readBinding, opened] at success
      | ok commit =>
        simp only [Code.run, readBinding, opened, Except.ok.injEq] at success
        subst output
        obtain ⟨selected, display, valid⟩ := Binding.resolve_ok_iff.mp opened
        exact .read selected display valid
  | project endpoint ref =>
      cases opened : (ref.lookup env).resolve start with
      | error reason => simp [Code.run, readBinding, opened] at success
      | ok commit =>
        simp only [Code.run, readBinding, opened, Except.ok.injEq] at success
        subst output
        obtain ⟨selected, display, valid⟩ := Binding.resolve_ok_iff.mp opened
        exact .project selected display valid
  | forward ref =>
      cases opened : (ref.lookup env).resolve start with
      | error reason => simp [Code.run, readBinding, opened] at success
      | ok commit =>
        simp only [Code.run, readBinding, opened, Except.ok.injEq] at success
        subst output
        obtain ⟨selected, display, valid⟩ := Binding.resolve_ok_iff.mp opened
        exact .forward selected display valid

theorem Code.run_ok_iff {context sort} {code : Code context sort} {env start output} :
    code.run env start = .ok output ↔
      Eval code env start output.result output.finish output.events :=
  ⟨code.eval_of_run, fun evaluation => evaluation.run_ok⟩

/-- A refusal returns the journal and the exact ordered prefix committed
before the refusal. A failed body retains its producer's events. -/
theorem Code.refusal_trace {context sort} (code : Code context sort) {env start refused}
    (failure : code.run env start = .error refused) :
    Trace start refused.events refused.finish := by
  induction code generalizing start refused with
  | pure expression => simp [Code.run] at failure
  | append selection capture => simp [Code.run] at failure
  | choose test left right leftIH rightIH =>
      rw [Code.run] at failure
      split at failure
      · exact leftIH failure
      · exact rightIH failure
  | bind producer body firstIH bodyIH =>
      cases firstRun : producer.run env start with
      | error stopped =>
        simp only [Code.run, sequence, firstRun, Except.error.injEq] at failure
        subst refused
        exact firstIH firstRun
      | ok first =>
        cases bodyRun : body.run (.cons first.result.value env) first.finish with
        | ok last => simp [Code.run, sequence, firstRun, bodyRun] at failure
        | error stopped =>
          simp only [Code.run, sequence, firstRun, bodyRun, Except.error.injEq] at failure
          subst refused
          exact (producer.eval_of_run firstRun).trace.append (bodyIH bodyRun)
  | letOrigin producer body firstIH bodyIH =>
      cases firstRun : producer.run env start with
      | error stopped =>
        simp only [Code.run, sequence, firstRun, Except.error.injEq] at failure
        subst refused
        exact firstIH firstRun
      | ok first =>
        cases bodyRun : body.run (.cons first.result.binding env) first.finish with
        | ok last => simp [Code.run, sequence, firstRun, bodyRun] at failure
        | error stopped =>
          simp only [Code.run, sequence, firstRun, bodyRun, Except.error.injEq] at failure
          subst refused
          exact (producer.eval_of_run firstRun).trace.append (bodyIH bodyRun)
  | read ref =>
      cases opened : (ref.lookup env).resolve start with
      | ok commit => simp [Code.run, readBinding, opened] at failure
      | error reason =>
        simp only [Code.run, readBinding, opened, Except.error.injEq] at failure
        subst refused
        exact .nil _
  | project endpoint ref =>
      cases opened : (ref.lookup env).resolve start with
      | ok commit => simp [Code.run, readBinding, opened] at failure
      | error reason =>
        simp only [Code.run, readBinding, opened, Except.error.injEq] at failure
        subst refused
        exact .nil _
  | forward ref =>
      cases opened : (ref.lookup env).resolve start with
      | ok commit => simp [Code.run, readBinding, opened] at failure
      | error reason =>
        simp only [Code.run, readBinding, opened, Except.error.injEq] at failure
        subst refused
        exact .nil _

theorem Code.refusal_entries {context sort} {code : Code context sort} {env start refused}
    (failure : code.run env start = .error refused) :
    refused.finish.entries = start.entries ++ refused.events.map Commit.entry :=
  (code.refusal_trace failure).final_entries

/-- The refused read itself does not modify the journal or emit a commit. -/
theorem Code.read_refusal_stays {context : List Ty} {ref : Ref context .binding} {env start refused}
    (failure : (Code.read ref).run env start = .error refused) :
    refused.finish = start ∧ refused.events = [] := by
  cases opened : (ref.lookup env).resolve start with
  | ok commit => simp [Code.run, readBinding, opened] at failure
  | error reason =>
    simp only [Code.run, readBinding, opened, Except.error.injEq] at failure
    subst refused
    exact ⟨rfl, rfl⟩

/-- Endpoint projection refuses with precisely the same binding check as a read. -/
theorem Code.project_refusal_iff {context : List Ty} {endpoint : Endpoint}
    {ref : Ref context .binding} {env start refused} :
    (Code.project endpoint ref).run env start = .error refused ↔
      ∃ reason, (ref.lookup env).resolve start = .error reason ∧
        refused = ⟨reason, start, []⟩ := by
  cases opened : (ref.lookup env).resolve start with
  | ok commit => simp [Code.run, readBinding, opened]
  | error reason => simp [Code.run, readBinding, opened, eq_comm]

end Minerva.Experiments.FutureEvidence.GateSource.Origin

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Binding.resolve' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Binding.resolve

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Binding.resolve_ok_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Binding.resolve_ok_iff

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Code.run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Code.run

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Code.run_ok_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Code.run_ok_iff

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Code.refusal_trace' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Code.refusal_trace

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Code.refusal_entries' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Code.refusal_entries

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Code.read_refusal_stays' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Code.read_refusal_stays

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Code.project_refusal_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Code.project_refusal_iff
