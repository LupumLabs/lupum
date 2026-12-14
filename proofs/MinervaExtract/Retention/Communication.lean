import Retention.Funs
import MinervaOrder.CommunicationBaseline

/-!
# Generated retention over exact communication effects

The adapter supplies complete semantic availability and consumption sets to the
existing generated functions. It is an observer, not a Rust occurrence producer.
The baseline result exhibits the boundary identities that retention forgets.
-/

namespace Retention.Communication

open Aeneas.Std Result
open MinervaOrder.CommunicationHistory

variable {O I B Name : Type*} [DecidableEq O] [DecidableEq I] [DecidableEq B]
  [DecidableEq Name] [Fintype O] [Fintype I]

def effect (C : Configuration O I B Name) (done : Finset B) (b : B) (u : Opportunity C) :
    retention.Effect :=
  if .offer u (some b) ∈ C.delta done b then .Offered
  else if .lost u b ∈ C.delta done b then .Lost
  else .Unchanged

theorem between (C : Configuration O I B Name) (done : Finset B) (b : B) (u : Opportunity C) :
    retention.Effect.between (decide (u ∈ C.available done))
      (decide (u ∈ C.available (insert b done))) (decide (u ∈ C.consumed b)) =
      ok (effect C done b u) := by
  by_cases before : u ∈ C.available done <;>
    by_cases after : u ∈ C.available (insert b done) <;>
    by_cases consumed : u ∈ C.consumed b
  all_goals
    simp only [Configuration.mem_available] at before after
  all_goals
    simp [retention.Effect.between, effect, Configuration.delta, before, after, consumed]

def advance (C : Configuration O I B Name) (done : Finset B) (b : B) (u : Opportunity C)
    (diagnostic : retention.Diagnostic) : Result retention.Diagnostic := do
  let change ← retention.Effect.between (decide (u ∈ C.available done))
    (decide (u ∈ C.available (insert b done))) (decide (u ∈ C.consumed b))
  diagnostic.observe change

theorem advance_eq (C : Configuration O I B Name) (done : Finset B) (b : B) (u : Opportunity C)
    (diagnostic : retention.Diagnostic) :
    advance C done b u diagnostic = diagnostic.observe (effect C done b u) := by
  simp only [advance, between, bind_tc_ok]

def run (C : Configuration O I B Name) (u : Opportunity C) :
    Finset B → retention.Diagnostic → List B → Result retention.Diagnostic
  | _, diagnostic, [] => ok diagnostic
  | done, diagnostic, b :: rest => do
    let next ← advance C done b u diagnostic
    run C u (insert b done) next rest

section Baseline

variable {E K : Type*} [DecidableEq E] [DecidableEq K] [Fintype K]
variable (families : K → Finset E)

def pending (available : Bool) : retention.Diagnostic :=
  ⟨if available then .Single false else .Absent, false⟩

theorem baseline_advance (done : Finset E) (b : E)
    (u : Opportunity (Baseline.assembly families)) :
    advance (Baseline.assembly families) done b u
      (pending (decide (u ∈ (Baseline.assembly families).available done))) =
    ok (pending (decide (u ∈ (Baseline.assembly families).available (insert b done)))) := by
  have monotone := Baseline.available_mono families (Finset.subset_insert b done)
  by_cases before : u ∈ (Baseline.assembly families).available done <;>
    by_cases after : u ∈ (Baseline.assembly families).available (insert b done)
  all_goals
    first
    | exact False.elim (after (monotone before))
    | simp_all [advance, pending, retention.Effect.between, retention.Diagnostic.observe,
        Baseline.assembly, bind_tc_ok]

theorem baseline_run (done : Finset E) (word : List E)
    (u : Opportunity (Baseline.assembly families)) :
    run (Baseline.assembly families) u done
      (pending (decide (u ∈ (Baseline.assembly families).available done))) word =
    ok (pending (decide (u ∈ (Baseline.assembly families).available (done ∪ word.toFinset)))) := by
  induction word generalizing done with
  | nil => simp [run]
  | cons b rest ih =>
    simp only [run, baseline_advance, bind_tc_ok, ih]
    simp [Finset.insert_union, Finset.union_insert]

def observeBaseline (word : List E) (u : Opportunity (Baseline.assembly families)) :
    Result retention.Diagnostic := do
  let initial ← retention.Diagnostic.initial
    (decide (u ∈ (Baseline.assembly families).available ∅))
  run (Baseline.assembly families) u ∅ initial word

theorem baseline_observation (word : List E) (u : Opportunity (Baseline.assembly families)) :
    observeBaseline families word u =
      ok (pending (decide (u ∈ (Baseline.assembly families).available word.toFinset))) := by
  have absent : u ∉ (Baseline.assembly families).available ∅ := by
    cases u with
    | pair o k => simp [Configuration.Available]
    | site e => cases e <;> simp
  simp only [observeBaseline, absent, decide_false, retention.Diagnostic.initial,
    Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
  change run (Baseline.assembly families) u ∅ (pending false) word = _
  rw [← show decide (u ∈ (Baseline.assembly families).available ∅) = false from
    decide_eq_false absent, baseline_run]
  simp

theorem baseline_same_events (left right : List E) (same : left.toFinset = right.toFinset) :
    observeBaseline families left = observeBaseline families right := by
  funext u
  simp [baseline_observation, same]

end Baseline

namespace Counterexample

private def families : Unit → Finset (Fin 2) := fun _ => {0, 1}

theorem retained_equal_exact_different :
    ((Baseline.assembly families).replay [0, 1] (Baseline.assembly families).initial).isSome ∧
    ((Baseline.assembly families).replay [1, 0] (Baseline.assembly families).initial).isSome ∧
    observeBaseline families [0, 1] = observeBaseline families [1, 0] ∧
    (Baseline.assembly families).replay [0, 1] (Baseline.assembly families).initial ≠
      (Baseline.assembly families).replay [1, 0] (Baseline.assembly families).initial := by
  exact ⟨by decide, by decide, baseline_same_events families _ _ (by decide), by decide⟩

end Counterexample

end Retention.Communication

/-- info: 'Retention.Communication.between' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Retention.Communication.between

/-- info: 'Retention.Communication.advance_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Retention.Communication.advance_eq

/-- info: 'Retention.Communication.baseline_advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Retention.Communication.baseline_advance

/-- info: 'Retention.Communication.baseline_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Retention.Communication.baseline_run

/-- info: 'Retention.Communication.baseline_observation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Retention.Communication.baseline_observation

/-- info: 'Retention.Communication.baseline_same_events' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Retention.Communication.baseline_same_events

/-- info: 'Retention.Communication.Counterexample.retained_equal_exact_different' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Retention.Communication.Counterexample.retained_equal_exact_different
