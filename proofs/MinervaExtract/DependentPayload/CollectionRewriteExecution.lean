import DependentPayload.CollectionRewrite
import DependentPayload.CollectionSemantics
import Vav.Evaluation

/-!
A proof-level dispatcher composes the generated Boolean evaluator and collector.
It is not an extracted recursive Rust caller or a production source admission rule.
-/

namespace DependentPayload.Collection.Rewrite

open Aeneas Aeneas.Std Result dependent_payload.collection
open Vav.Indexed

inductive Source where
  | collect : Input → Source
  | branch : vav_core.core.Term → Source → Source → Source

/-- Formation relates concrete guard syntax to its exact intrinsically scoped term. -/
inductive Represents {arity : Nat} : Source → Program arity → Prop where
  | collect (input) : Represents (.collect input) (.collect input)
  | branch {raw c left right y n} : Encodes raw c → Represents left y → Represents right n →
      Represents (.branch raw left right) (.branch c y n)

theorem Step.realize {arity : Nat} {a b : Program arity} (h : Step a b)
    {source : Source} (rep : Represents source a) : ∃ result, Represents result b := by
  induction h generalizing source with
  | yes | no | same =>
      cases rep with
      | branch hc hy hn => first | exact ⟨_, hy⟩ | exact ⟨_, hn⟩
  | condition _ _ step =>
      cases rep with
      | branch hc hy hn =>
          obtain ⟨result, encoded⟩ := step.realize hc
          exact ⟨_, .branch encoded hy hn⟩
  | left _ _ _ ih =>
      cases rep with
      | branch hc hy hn =>
          obtain ⟨result, encoded⟩ := ih hy
          exact ⟨_, .branch hc encoded hn⟩
  | right _ _ _ ih =>
      cases rep with
      | branch hc hy hn =>
          obtain ⟨result, encoded⟩ := ih hn
          exact ⟨_, .branch hc hy encoded⟩

theorem Steps.realize {arity : Nat} {a b : Program arity} (h : Steps a b)
    {source : Source} (rep : Represents source a) : ∃ result, Represents result b := by
  induction h with
  | refl => exact ⟨source, rep⟩
  | tail _ step ih => obtain ⟨result, encoded⟩ := ih; exact step.realize encoded

def execute (source : Source) (head : Bool) (captures : Slice Bool) (capacity remaining : Usize) :
    Result ((core.result.Result dependent_payload.collection.Collection Refusal) × Usize) :=
  match source with
  | .collect input => collect input capacity remaining
  | .branch condition yes no => do
      let value ← vav_core.core.evaluate condition head captures
      if value then execute yes head captures capacity remaining
      else execute no head captures capacity remaining

theorem execute_represents {arity : Nat} {source : Source} {program : Program (arity + 1)}
    (rep : Represents source program) (env : Env arity) (captures : Slice Bool)
    (agree : Vav.Evaluation.Captures env captures) (head : Bool) (capacity remaining : Usize) :
    execute source head captures capacity remaining = run program (head, env) capacity remaining := by
  induction rep with
  | collect => rfl
  | branch encoded _ _ ihy ihn =>
      simp only [execute, Vav.Evaluation.evaluate encoded env captures agree head, bind_tc_ok,
        run, ihy, ihn]

/-- No readiness premise: equality includes typed refusals and returned allowance. -/
theorem execute_rewrite {arity : Nat} {left right : Source} {a b : Program (arity + 1)}
    (leftRep : Represents left a) (rightRep : Represents right b) (steps : Steps a b)
    (env : Env arity) (captures : Slice Bool) (agree : Vav.Evaluation.Captures env captures)
    (head : Bool) (capacity remaining : Usize) :
    execute left head captures capacity remaining = execute right head captures capacity remaining := by
  rw [execute_represents leftRep env captures agree head,
    execute_represents rightRep env captures agree head]
  exact steps.run _ _ _

/-- The target representation is constructed from the source and its reduction. -/
theorem normalization_realized {arity : Nat} {source : Source} {program : Program (arity + 1)}
    (rep : Represents source program) :
    ∃ target, Represents target (normal program) ∧
      ∀ (env : Env arity) (captures : Slice Bool), Vav.Evaluation.Captures env captures →
        ∀ (head : Bool) (capacity remaining : Usize),
          execute source head captures capacity remaining =
            execute target head captures capacity remaining := by
  obtain ⟨target, represented⟩ := (normal_reachable program).realize rep
  exact ⟨target, represented, fun env captures agree head capacity remaining =>
    execute_rewrite rep represented (normal_reachable program) env captures agree head capacity remaining⟩

def selected {arity : Nat} : Program arity → Env arity → Input
  | .collect input, _ => input
  | .branch c y n, env => if eval c env then selected y env else selected n env

theorem Step.selected {arity : Nat} {a b : Program arity} (h : Step a b) (env : Env arity) :
    selected a env = selected b env := by
  induction h with
  | yes | no | same => simp [Rewrite.selected, eval]
  | condition _ _ h => simp only [Rewrite.selected, h.eval env]
  | left _ _ _ ih | right _ _ _ ih => simp only [Rewrite.selected, ih]

theorem Steps.selected {arity : Nat} {a b : Program arity} (h : Steps a b) (env : Env arity) :
    selected a env = selected b env := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans (h.selected env)

theorem run_selected {arity : Nat} (p : Program arity) (env : Env arity) (capacity remaining : Usize) :
    run p env capacity remaining = collect (selected p env) capacity remaining := by
  induction p with
  | collect => rfl
  | branch c y n ihy ihn => simp only [run, selected]; split <;> assumption

theorem execute_formed {arity : Nat} {source : Source} {program : Program (arity + 1)}
    (rep : Represents source program) (env : Env arity) (captures : Slice Bool)
    (agree : Vav.Evaluation.Captures env captures) (head : Bool) (capacity remaining after : Usize)
    (result : dependent_payload.collection.Collection)
    (returned : execute source head captures capacity remaining = ok (.Ok result, after)) :
    Checked (selected program (head, env)) result := by
  rw [execute_represents rep env captures agree head, run_selected] at returned
  exact formed returned

theorem execute_rows {arity : Nat} {source : Source} {program : Program (arity + 1)}
    (rep : Represents source program) (env : Env arity) (captures : Slice Bool)
    (agree : Vav.Evaluation.Captures env captures) (head : Bool) (capacity remaining after : Usize)
    (result : dependent_payload.collection.Collection)
    (returned : execute source head captures capacity remaining = ok (.Ok result, after)) :
    decoded result = MinervaExtract.ResultModel.FiniteCollection.Examples.substitutedRows
      (inputValue (selected program (head, env))) :=
  checked_rows (execute_formed rep env captures agree head capacity remaining after result returned)

/-- The overlap erases an unselected program after reducing inside it. -/
theorem erased_branch_join (left right : Program 1) :
    ∃ p, Steps left p ∧ Steps (.branch (.lit true) left right) p := by
  let start := Program.branch (.lit true) left (.branch (.lit false) left right)
  exact local_join (a := start) (.yes _ _) (.right _ _ (.no _ _))

/-- Equal-branch elimination overlaps reduction of just one duplicate. -/
theorem duplicate_branch_join {arity : Nat} {p q : Program arity}
    (step : Step p q) (condition : Term arity) :
    ∃ r, Steps p r ∧ Steps (.branch condition q p) r :=
  local_join (.same condition p) (.left condition p step)

namespace Examples

open MinervaExtract.ResultModel

def guarded : Program 1 :=
  .branch (.branch (.lit true) (.param 0) (.lit false)) (.collect .One) (.collect .Two)

def simplified : Program 1 := .branch (.param 0) (.collect .One) (.collect .Two)

def guardedSource : Source :=
  .branch (.Choose (.Literal true) (.Parameter 0#usize) (.Literal false))
    (.collect .One) (.collect .Two)

def simplifiedSource : Source := .branch (.Parameter 0#usize) (.collect .One) (.collect .Two)

theorem guarded_represents : Represents guardedSource guarded :=
  .branch (.conditional (.literal true) (.parameter _ (by decide)) (.literal false))
    (.collect _) (.collect _)

theorem simplified_represents : Represents simplifiedSource simplified :=
  .branch (.parameter _ (by decide)) (.collect _) (.collect _)

theorem guarded_step : Step guarded simplified := .condition _ _ (.yes _ _)

theorem guarded_execution (head : Bool) (capacity remaining : Usize) :
    execute guardedSource head ⟨[], by simp⟩ capacity remaining =
      execute simplifiedSource head ⟨[], by simp⟩ capacity remaining := by
  apply execute_rewrite guarded_represents simplified_represents (.single guarded_step) () _ _
  exact ⟨rfl, fun slot => Fin.elim0 slot⟩

/-- Collapsing substitution may expose a new root reduction. -/
theorem substituted_guard (capacity remaining : Usize) :
    run (guarded.substitute (fun _ => .lit true) : Program 0) () capacity remaining =
      collect .One capacity remaining := by
  have first := guarded_step.substitute (fun _ => (Term.lit true : Term 0))
  have second : Step (simplified.substitute (fun _ => (Term.lit true : Term 0))) (.collect .One) :=
    .yes _ _
  exact Steps.run (Relation.ReflTransGen.single first |>.tail second) _ _ _

def charged (remaining : Usize) :=
  State.chain (collect .One 5#usize remaining)
    (fun _ after => collect .Zero 1#usize after)

theorem charged_six : charged 6#usize = ok (.Ok ⟨.Zero, vector .Zero⟩, 0#usize) := by
  simp [charged, collect_exact, model, required, State.chain_return]
  rfl

theorem bypass_six : collect .Zero 1#usize 6#usize = ok (.Ok ⟨.Zero, vector .Zero⟩, 5#usize) := by
  simp [collect_exact, model, required]
  rfl

theorem erasure_changes_allowance : charged 6#usize ≠ collect .Zero 1#usize 6#usize := by
  rw [charged_six, bypass_six]
  intro h
  have same := congrArg (fun r => match r with | .ok (_, s) => some s.val | _ => none) h
  contradiction

theorem charged_five : charged 5#usize = ok (.Err .Work, 0#usize) := by
  simp [charged, collect_exact, model, required, State.chain_return]
  rfl

theorem erasure_changes_refusal : charged 5#usize ≠ collect .Zero 1#usize 5#usize := by
  rw [charged_five, collect_exact]
  simp [model, required]

end Examples
end DependentPayload.Collection.Rewrite

/-- info: 'DependentPayload.Collection.Rewrite.Source' does not depend on any axioms -/
#guard_msgs in
#print axioms DependentPayload.Collection.Rewrite.Source

/-- info: 'DependentPayload.Collection.Rewrite.Represents' does not depend on any axioms -/
#guard_msgs in
#print axioms DependentPayload.Collection.Rewrite.Represents

/-- info: 'DependentPayload.Collection.Rewrite.Step.realize' does not depend on any axioms -/
#guard_msgs in
#print axioms DependentPayload.Collection.Rewrite.Step.realize

/-- info: 'DependentPayload.Collection.Rewrite.Steps.realize' does not depend on any axioms -/
#guard_msgs in
#print axioms DependentPayload.Collection.Rewrite.Steps.realize

/-- info: 'DependentPayload.Collection.Rewrite.execute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Collection.Rewrite.execute

/-- info: 'DependentPayload.Collection.Rewrite.execute_represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Collection.Rewrite.execute_represents

/-- info: 'DependentPayload.Collection.Rewrite.execute_rewrite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Collection.Rewrite.execute_rewrite

/-- info: 'DependentPayload.Collection.Rewrite.normalization_realized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Collection.Rewrite.normalization_realized

/-- info: 'DependentPayload.Collection.Rewrite.selected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Collection.Rewrite.selected

/-- info: 'DependentPayload.Collection.Rewrite.run_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Collection.Rewrite.run_selected

/-- info: 'DependentPayload.Collection.Rewrite.execute_formed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Collection.Rewrite.execute_formed

/-- info: 'DependentPayload.Collection.Rewrite.erased_branch_join' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Collection.Rewrite.erased_branch_join

/-- info: 'DependentPayload.Collection.Rewrite.duplicate_branch_join' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Collection.Rewrite.duplicate_branch_join

/-- info: 'DependentPayload.Collection.Rewrite.Examples.guarded' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Collection.Rewrite.Examples.guarded

/-- info: 'DependentPayload.Collection.Rewrite.Examples.simplified' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Collection.Rewrite.Examples.simplified

/-- info: 'DependentPayload.Collection.Rewrite.Examples.guardedSource' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Collection.Rewrite.Examples.guardedSource

/-- info: 'DependentPayload.Collection.Rewrite.Examples.simplifiedSource' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Collection.Rewrite.Examples.simplifiedSource

/-- info: 'DependentPayload.Collection.Rewrite.Examples.guarded_represents' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Collection.Rewrite.Examples.guarded_represents

/-- info: 'DependentPayload.Collection.Rewrite.Examples.simplified_represents' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Collection.Rewrite.Examples.simplified_represents

/-- info: 'DependentPayload.Collection.Rewrite.Examples.guarded_step' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Collection.Rewrite.Examples.guarded_step

/-- info: 'DependentPayload.Collection.Rewrite.Examples.guarded_execution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Collection.Rewrite.Examples.guarded_execution

/-- info: 'DependentPayload.Collection.Rewrite.Examples.substituted_guard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Collection.Rewrite.Examples.substituted_guard

/-- info: 'DependentPayload.Collection.Rewrite.Examples.charged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Collection.Rewrite.Examples.charged

/-- info: 'DependentPayload.Collection.Rewrite.Examples.charged_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Collection.Rewrite.Examples.charged_six

/-- info: 'DependentPayload.Collection.Rewrite.Examples.bypass_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Collection.Rewrite.Examples.bypass_six

/-- info: 'DependentPayload.Collection.Rewrite.Examples.erasure_changes_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Collection.Rewrite.Examples.erasure_changes_allowance

/-- info: 'DependentPayload.Collection.Rewrite.Examples.charged_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Collection.Rewrite.Examples.charged_five

/-- info: 'DependentPayload.Collection.Rewrite.Examples.erasure_changes_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Collection.Rewrite.Examples.erasure_changes_refusal

/-- info: 'DependentPayload.Collection.Rewrite.Step.selected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Collection.Rewrite.Step.selected

/-- info: 'DependentPayload.Collection.Rewrite.Steps.selected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Collection.Rewrite.Steps.selected

/-- info: 'DependentPayload.Collection.Rewrite.execute_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Collection.Rewrite.execute_rows
