import DependentPayload.ContinuationFormation
import ResultModel.SourceExecution

/-! A finite source instance retains each actual prefix in the next history type. -/

namespace DependentPayload.RetainedSource

open Aeneas Aeneas.Std Result
open dependent_payload.collection dependent_payload.continuation
open MinervaExtract.ResultModel.State Vav.Sequential Vav.Indexed

inductive Stage where
  | start | collected | selected | advanced
  deriving DecidableEq

abbrev Collected := {c : dependent_payload.collection.Collection // Collection.Checked c.input c}
abbrev Selected := Σ c : Collected, {p : Payload // p ∈ c.val.values.val}
abbrev AdvancedHistory := Σ h : Selected, Fin ((Collection.decode h.2.val).1.val + 2)

def History : Stage → Type
  | .start => Unit
  | .collected => Collected
  | .selected => Selected
  | .advanced => AdvancedHistory

/-- No operation moves backwards or discards a successful prefix. -/
inductive Operation : Stage → Stage → Type where
  | collect (input : Input) (capacity : Usize) : Operation .start .collected
  | select (index : Usize) : Operation .collected .selected
  | advance : Operation .selected .advanced

abbrev Command := Program Operation

def collect (input : Input) (capacity remaining : Usize) :
    Computation Collected dependent_payload.continuation.Error Usize :=
  match returned : Collection.model input capacity remaining with
  | (.Err e, after) => ok (.Err (.Collection e), after)
  | (.Ok c, after) => ok (.Ok ⟨c, by
      have checked := Collection.formed
        ((Collection.collect_exact input capacity remaining).trans (congrArg ok returned))
      rw [checked.1]
      exact checked⟩, after)

def select (index : Usize) (c : Collected) (remaining : Usize) :
    Computation Selected dependent_payload.continuation.Error Usize :=
  match found : c.val.values.val[index.val]? with
  | none => ok (.Err (.Selection c.val index), remaining)
  | some p => ok (.Ok ⟨c, ⟨p, List.mem_of_getElem? found⟩⟩, remaining)

def advance (h : Selected) (remaining : Usize) :
    Computation AdvancedHistory dependent_payload.continuation.Error Usize :=
  Chronological.map (Sigma.mk h) (fun _ => .Tail h.1.val h.2.val)
    (Continuation.advanceMeaning (Collection.decode h.2.val) remaining)

def atom : {i j : Stage} → Operation i j → History i → Usize →
    Computation (History j) dependent_payload.continuation.Error Usize
  | _, _, .collect input capacity, _, remaining => collect input capacity remaining
  | _, _, .select index, h, remaining => select index h remaining
  | _, _, .advance, h, remaining => advance h remaining

def execute {arity : Nat} (env : Env arity) {i j : Stage} (p : Command arity i j)
    (h : History i) (remaining : Usize) := Source.execute @atom env p h remaining

def Retains : {i j : Stage} → History i → History j → Prop
  | .start, _, _, _ => True
  | .collected, .collected, a, b => a = b
  | .collected, .selected, a, b => a = b.1
  | .collected, .advanced, a, b => a = b.1.1
  | .selected, .selected, a, b => a = b
  | .selected, .advanced, a, b => a = b.1
  | .advanced, .advanced, a, b => a = b
  | _, _, _, _ => False

theorem retains_identity {i : Stage} (h : History i) : Retains h h := by
  cases i <;> simp [Retains]

theorem retains_comp {i j k : Stage} {a : History i} {b : History j} {c : History k}
    (first : Retains a b) (second : Retains b c) : Retains a c := by
  cases i <;> cases j <;> cases k <;> simp_all [Retains]

theorem atom_retains {i j : Stage} (op : Operation i j) (h : History i)
    (remaining : Usize) (out : History j) (after : Usize)
    (returned : atom op h remaining = ok (.Ok out, after)) : Retains h out := by
  cases op with
  | collect => trivial
  | select index =>
    simp only [atom, select] at returned
    split at returned
    · cases returned
    · cases returned; rfl
  | advance =>
    simp only [atom, advance, Continuation.advanceMeaning] at returned
    split at returned
    · cases returned
    · cases returned; rfl

theorem execute_retains {arity : Nat} (env : Env arity) {i j : Stage}
    (p : Command arity i j) (h : History i) (remaining : Usize) (out : History j) (after : Usize)
    (returned : execute env p h remaining = ok (.Ok out, after)) : Retains h out :=
  Source.execute_retains @atom @Retains @retains_identity @retains_comp @atom_retains
    env p h remaining out after returned

theorem execute_substitute {source target : Nat} (σ : Substitution source target) (env : Env target)
    {i j : Stage} (p : Command source i j) (h : History i) (remaining : Usize) :
    execute env (p.substitute σ) h remaining = execute (σ.inputs env) p h remaining :=
  Source.execute_substitute @atom σ env p h remaining

theorem step_execute {arity : Nat} (env : Env arity) {i j : Stage} {p q : Command arity i j}
    (step : Step p q) (h : History i) (remaining : Usize) :
    execute env p h remaining = execute env q h remaining :=
  Source.step_execute @atom env step h remaining

def caller {arity : Nat} (input : Input) (capacity index : Usize) : Command arity .start .advanced :=
  .seq (.seq (.atom (.collect input capacity)) (.atom (.select index))) (.atom .advance)

def observe (h : AdvancedHistory) : Continuation.Observation :=
  ⟨h.1.1.val, h.1.2.val, (Collection.decode h.1.2.val).1, h.2⟩

private theorem collect_refused {input : Input} {capacity remaining after : Usize} {e : Refusal}
    (returned : Collection.model input capacity remaining = (.Err e, after)) :
    collect input capacity remaining = ok (.Err (.Collection e), after) := by
  unfold collect
  split <;> simp_all

private theorem collect_returned {input : Input} {capacity remaining after : Usize}
    (c : Collected) (returned : Collection.model input capacity remaining = (.Ok c.val, after)) :
    collect input capacity remaining = ok (.Ok c, after) := by
  unfold collect
  split <;> simp_all

private theorem select_refused (c : Collected) (index remaining : Usize)
    (found : c.val.values.val[index.val]? = none) :
    select index c remaining = ok (.Err (.Selection c.val index), remaining) := by
  unfold select
  split <;> simp_all

private theorem select_returned (c : Collected) (index remaining : Usize)
    (p : {p : Payload // p ∈ c.val.values.val}) (found : c.val.values.val[index.val]? = some p.val) :
    select index c remaining = ok (.Ok ⟨c, p⟩, remaining) := by
  unfold select
  split <;> simp_all

theorem caller_interprets {arity : Nat} (env : Env arity) (input : Input)
    (capacity index remaining : Usize) :
    Chronological.map observe id (execute env (caller input capacity index) () remaining) =
      Chronological.map Continuation.observe id
        (dependent_payload.continuation.run input capacity index remaining) := by
  rw [Continuation.run_exact]
  simp only [execute, caller, Source.execute, atom, History]
  cases first : Collection.model input capacity remaining with
  | mk result middle =>
    cases result with
    | Err e =>
      rw [collect_refused first]
      simp [chain_refusal, Continuation.model, first, Chronological.map]
    | Ok c =>
      have checked := Collection.formed
        ((Collection.collect_exact input capacity remaining).trans (congrArg ok first))
      let collected : Collected := ⟨c, by rw [checked.1]; exact checked⟩
      rw [collect_returned collected first, chain_return]
      cases selected : c.values.val[index.val]? with
      | none =>
        rw [select_refused collected index middle selected]
        simp [chain_refusal, Continuation.model, first, selected, Chronological.map, collected]
      | some p =>
        let payload : {p : Payload // p ∈ collected.val.values.val} :=
          ⟨p, List.mem_of_getElem? selected⟩
        rw [select_returned collected index middle payload selected, chain_return]
        by_cases zero : middle.val = 0 <;>
          simp [advance, Continuation.advanceMeaning, Continuation.advanceModel,
            zero, Continuation.model, first, selected, Chronological.map, observe,
            Continuation.observe, Continuation.next_dependent, Continuation.successor,
            collected, payload]

end DependentPayload.RetainedSource

/-- info: 'DependentPayload.RetainedSource.Stage' does not depend on any axioms -/
#guard_msgs in
#print axioms DependentPayload.RetainedSource.Stage

/-- info: 'DependentPayload.RetainedSource.Collected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.RetainedSource.Collected

/-- info: 'DependentPayload.RetainedSource.Selected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.RetainedSource.Selected

/-- info: 'DependentPayload.RetainedSource.AdvancedHistory' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.RetainedSource.AdvancedHistory

/-- info: 'DependentPayload.RetainedSource.History' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.RetainedSource.History

/-- info: 'DependentPayload.RetainedSource.Operation' does not depend on any axioms -/
#guard_msgs in
#print axioms DependentPayload.RetainedSource.Operation

/-- info: 'DependentPayload.RetainedSource.Command' does not depend on any axioms -/
#guard_msgs in
#print axioms DependentPayload.RetainedSource.Command

/-- info: 'DependentPayload.RetainedSource.collect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.RetainedSource.collect

/-- info: 'DependentPayload.RetainedSource.select' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.RetainedSource.select

/-- info: 'DependentPayload.RetainedSource.advance' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.RetainedSource.advance

/-- info: 'DependentPayload.RetainedSource.atom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.RetainedSource.atom

/-- info: 'DependentPayload.RetainedSource.execute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.RetainedSource.execute

/-- info: 'DependentPayload.RetainedSource.Retains' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.RetainedSource.Retains

/-- info: 'DependentPayload.RetainedSource.retains_identity' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.RetainedSource.retains_identity

/-- info: 'DependentPayload.RetainedSource.retains_comp' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.RetainedSource.retains_comp

/-- info: 'DependentPayload.RetainedSource.atom_retains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.RetainedSource.atom_retains

/-- info: 'DependentPayload.RetainedSource.execute_retains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.RetainedSource.execute_retains

/-- info: 'DependentPayload.RetainedSource.execute_substitute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.RetainedSource.execute_substitute

/-- info: 'DependentPayload.RetainedSource.step_execute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.RetainedSource.step_execute

/-- info: 'DependentPayload.RetainedSource.caller' does not depend on any axioms -/
#guard_msgs in
#print axioms DependentPayload.RetainedSource.caller

/-- info: 'DependentPayload.RetainedSource.observe' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.RetainedSource.observe

/-- info: 'DependentPayload.RetainedSource.caller_interprets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.RetainedSource.caller_interprets
