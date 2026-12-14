import Minerva.Verification.Issy.RecordContext

/-!
Two-phase worklist specification for shared contextual checks. Scheduling a key
does not prove its obligation. Successful exhaustion validates reachable keys.
The relation between the Rust JSON walk and this graph is a separate obligation.
-/

namespace Minerva.Verification.Issy.RecordTraversal

structure Key where
  node : Nat
  parameters : Nat
  deriving DecidableEq

structure Graph where
  children : Key → List Key
  admissible : Key → Prop

inductive Task where
  | visit : Key → Task
  | check : Key → Task
  deriving DecidableEq

structure State where
  pending : List Task
  scheduled : List Key
  checked : List Key

def State.covers (state : State) (key : Key) : Prop :=
  key ∈ state.scheduled ∨ Task.visit key ∈ state.pending

structure Invariant (graph : Graph) (roots : List Key) (state : State) : Prop where
  roots : ∀ key ∈ roots, state.covers key
  scheduled : ∀ key ∈ state.scheduled, key ∈ state.checked ∨ Task.check key ∈ state.pending
  checked : ∀ key ∈ state.checked,
    graph.admissible key ∧ ∀ child ∈ graph.children key, state.covers child

def initial (roots : List Key) : State := ⟨roots.map Task.visit, [], []⟩

theorem initial_invariant (graph : Graph) (roots : List Key) :
    Invariant graph roots (initial roots) := by
  constructor
  · intro key member
    exact Or.inr (List.mem_map.mpr ⟨key, member, rfl⟩)
  · intro key member
    cases member
  · intro key member
    cases member

inductive Step (graph : Graph) : State → State → Prop where
  | schedule (key : Key) (pending : List Task) (scheduled checked : List Key)
      (fresh : key ∉ scheduled) :
      Step graph ⟨.visit key :: pending, scheduled, checked⟩
        ⟨.check key :: pending, key :: scheduled, checked⟩
  | skip (key : Key) (pending : List Task) (scheduled checked : List Key)
      (known : key ∈ scheduled) :
      Step graph ⟨.visit key :: pending, scheduled, checked⟩
        ⟨pending, scheduled, checked⟩
  | check (key : Key) (pending : List Task) (scheduled checked : List Key)
      (accepted : graph.admissible key) :
      Step graph ⟨.check key :: pending, scheduled, checked⟩
        ⟨(graph.children key).map .visit ++ pending, scheduled, key :: checked⟩

theorem step_preserves {graph : Graph} {roots : List Key} {before after : State}
    (step : Step graph before after) (invariant : Invariant graph roots before) :
    Invariant graph roots after := by
  rcases invariant with ⟨rootCoverage, scheduledCoverage, checkedValidity⟩
  cases step <;> constructor <;> simp_all [State.covers] <;> grind

inductive Run (graph : Graph) : State → State → Prop where
  | done (state : State) : Run graph state state
  | step {before middle after : State} :
      Step graph before middle → Run graph middle after → Run graph before after

theorem run_preserves {graph : Graph} {roots : List Key} {before after : State}
    (run : Run graph before after) (invariant : Invariant graph roots before) :
    Invariant graph roots after := by
  induction run with
  | done => exact invariant
  | step first rest ih => exact ih (step_preserves first invariant)

inductive Reachable (graph : Graph) (root : Key) : Key → Prop where
  | root : Reachable graph root root
  | child {parent next : Key} :
      Reachable graph root parent → next ∈ graph.children parent → Reachable graph root next

theorem exhausted_coverage {graph : Graph} {roots : List Key} {state : State}
    (invariant : Invariant graph roots state) (finished : state.pending = [])
    {key : Key} (covered : state.covers key) : key ∈ state.checked := by
  rcases covered with scheduled | pending
  · rcases invariant.scheduled key scheduled with checked | pending
    · exact checked
    · simp [finished] at pending
  · simp [finished] at pending

theorem exhausted_reachable {graph : Graph} {roots : List Key} {state : State}
    (invariant : Invariant graph roots state) (finished : state.pending = [])
    {root key : Key} (member : root ∈ roots) (reachable : Reachable graph root key) :
    key ∈ state.checked := by
  induction reachable with
  | root => exact exhausted_coverage invariant finished (invariant.roots root member)
  | child path edge ih =>
      exact exhausted_coverage invariant finished ((invariant.checked _ ih).2 _ edge)

theorem successful_run_checks_reachable {graph : Graph} {roots : List Key} {state : State}
    (run : Run graph (initial roots) state) (finished : state.pending = [])
    {root key : Key} (member : root ∈ roots) (reachable : Reachable graph root key) :
    graph.admissible key := by
  have invariant := run_preserves run (initial_invariant graph roots)
  exact (invariant.checked key (exhausted_reachable invariant finished member reachable)).1

def contexts (inventory : RecordContext.Inventory)
    (nodes : Nat → Option RecordContext.RawField) (children : Key → List Key) : Graph where
  children := children
  admissible key := ∃ field, nodes key.node = some field ∧ field.Scoped inventory key.parameters

theorem successful_context_run {inventory : RecordContext.Inventory}
    {nodes : Nat → Option RecordContext.RawField} {children : Key → List Key}
    {roots : List Key} {state : State}
    (run : Run (contexts inventory nodes children) (initial roots) state)
    (finished : state.pending = []) {root key : Key} (member : root ∈ roots)
    (reachable : Reachable (contexts inventory nodes children) root key) :
    ∃ field, nodes key.node = some field ∧ field.check inventory key.parameters = true := by
  obtain ⟨field, resolved, admitted⟩ := successful_run_checks_reachable run finished member reachable
  exact ⟨field, resolved, (RecordContext.RawField.check_iff _ _ _).mpr admitted⟩

/-- A pending check can be invalid even though scheduling preserves the invariant. -/
theorem scheduled_is_not_checked :
    let key : Key := ⟨0, 0⟩
    let graph : Graph := ⟨fun _ => [], fun _ => False⟩
    let state : State := ⟨[.check key], [key], []⟩
    Invariant graph [key] state ∧ ¬ graph.admissible key := by
  constructor
  · constructor <;> simp [State.covers]
  · exact not_false

/-- info: 'Minerva.Verification.Issy.RecordTraversal.initial_invariant' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.RecordTraversal.initial_invariant

/-- info: 'Minerva.Verification.Issy.RecordTraversal.step_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.RecordTraversal.step_preserves

/-- info: 'Minerva.Verification.Issy.RecordTraversal.run_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.RecordTraversal.run_preserves

/-- info: 'Minerva.Verification.Issy.RecordTraversal.exhausted_coverage' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.RecordTraversal.exhausted_coverage

/-- info: 'Minerva.Verification.Issy.RecordTraversal.exhausted_reachable' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.RecordTraversal.exhausted_reachable

/-- info: 'Minerva.Verification.Issy.RecordTraversal.successful_run_checks_reachable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.RecordTraversal.successful_run_checks_reachable

/-- info: 'Minerva.Verification.Issy.RecordTraversal.successful_context_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.RecordTraversal.successful_context_run

/-- info: 'Minerva.Verification.Issy.RecordTraversal.scheduled_is_not_checked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.RecordTraversal.scheduled_is_not_checked

end Minerva.Verification.Issy.RecordTraversal
