import MinervaOrder.Spine
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Closed finite synchronous sources

Scope is indexed by the number of enclosing binders. Prefix identities survive
parallel rearrangement; restriction origins identify names across every use.
Exposure allocates unguarded restrictions without a separate physical step.
-/

namespace Minerva.Process.Scoped

structure SilentId where
  index : ℕ
  deriving DecidableEq

structure OutputId where
  index : ℕ
  deriving DecidableEq

structure InputId where
  index : ℕ
  deriving DecidableEq

structure Origin where
  index : ℕ
  deriving DecidableEq

inductive Prefix
  | silent (id : SilentId)
  | output (id : OutputId)
  | input (id : InputId)
  deriving DecidableEq

inductive Process : ℕ → Type
  | zero {n} : Process n
  | parallel {n} (left right : Process n) : Process n
  | restrict {n} (origin : Origin) (body : Process (n + 1)) : Process n
  | silent {n} (id : SilentId) (body : Process n) : Process n
  | output {n} (id : OutputId) (subject payload : Fin n) (body : Process n) : Process n
  | input {n} (id : InputId) (subject : Fin n) (body : Process (n + 1)) : Process n

namespace Process

def prefixes {n : ℕ} : Process n → Multiset Prefix
  | .zero => 0
  | .parallel left right => left.prefixes + right.prefixes
  | .restrict _ body => body.prefixes
  | .silent id body => .silent id ::ₘ body.prefixes
  | .output id _ _ body => .output id ::ₘ body.prefixes
  | .input id _ body => .input id ::ₘ body.prefixes

def origins {n : ℕ} : Process n → Multiset Origin
  | .zero => 0
  | .parallel left right => left.origins + right.origins
  | .restrict origin body => origin ::ₘ body.origins
  | .silent _ body => body.origins
  | .output _ _ _ body => body.origins
  | .input _ _ body => body.origins

end Process

structure Source where
  process : Process 0
  prefixes_unique : process.prefixes.Nodup
  origins_unique : process.origins.Nodup

abbrev Environment (n : ℕ) := Fin n → Origin

def Environment.extend {n : ℕ} (env : Environment n) (value : Origin) : Environment (n + 1) :=
  Fin.cases value env

inductive Closure
  | silent {n} (id : SilentId) (body : Process n) (env : Environment n)
  | output {n} (id : OutputId) (subject payload : Fin n) (body : Process n) (env : Environment n)
  | input {n} (id : InputId) (subject : Fin n) (body : Process (n + 1)) (env : Environment n)

namespace Closure

def head : Closure → Prefix
  | .silent id _ _ => .silent id
  | .output id _ _ _ _ => .output id
  | .input id _ _ _ => .input id

def prefixes : Closure → Multiset Prefix
  | .silent id body _ => .silent id ::ₘ body.prefixes
  | .output id _ _ body _ => .output id ::ₘ body.prefixes
  | .input id _ body _ => .input id ::ₘ body.prefixes

def origins : Closure → Multiset Origin
  | .silent _ body _ => body.origins
  | .output _ _ _ body _ => body.origins
  | .input _ _ body _ => body.origins

end Closure

structure State where
  active : Multiset Closure
  allocated : Multiset Origin

namespace State

def merge (left right : State) : State :=
  ⟨left.active + right.active, left.allocated + right.allocated⟩

def pending (closure : Closure) : State := ⟨{closure}, 0⟩

def prefixes (state : State) : Multiset Prefix := state.active.bind Closure.prefixes

def frontier (state : State) : Multiset Prefix := state.active.map Closure.head

def originInventory (state : State) : Multiset Origin :=
  state.allocated + state.active.bind Closure.origins

def rank (state : State) : ℕ := state.prefixes.card

@[simp] theorem prefixes_merge (left right : State) :
    (left.merge right).prefixes = left.prefixes + right.prefixes := by
  simp [prefixes, merge]

@[simp] theorem origin_inventory_merge (left right : State) :
    (left.merge right).originInventory = left.originInventory + right.originInventory := by
  simp [originInventory, merge, add_left_comm, add_assoc]

@[simp] theorem prefixes_pending (closure : Closure) :
    (pending closure).prefixes = closure.prefixes := by simp [prefixes, pending]

@[simp] theorem origin_inventory_pending (closure : Closure) :
    (pending closure).originInventory = closure.origins := by simp [originInventory, pending]

theorem merge_assoc (first second third : State) :
    (first.merge second).merge third = first.merge (second.merge third) := by
  simp [merge, add_assoc]

theorem merge_comm (left right : State) : left.merge right = right.merge left := by
  simp [merge, add_comm]

end State

def expose {n : ℕ} (process : Process n) (env : Environment n) : State :=
  match process with
  | .zero => ⟨0, 0⟩
  | .parallel left right => (expose left env).merge (expose right env)
  | .restrict origin body =>
      let exposed := expose body (env.extend origin)
      ⟨exposed.active, origin ::ₘ exposed.allocated⟩
  | .silent id body => .pending (.silent id body env)
  | .output id subject payload body => .pending (.output id subject payload body env)
  | .input id subject body => .pending (.input id subject body env)

theorem expose_prefixes {n : ℕ} (process : Process n) (env : Environment n) :
    (expose process env).prefixes = process.prefixes := by
  induction process with
  | zero => rfl
  | parallel left right ihLeft ihRight => simp [expose, Process.prefixes, ihLeft, ihRight]
  | restrict origin body ih => exact ih _
  | silent => simp [expose, Closure.prefixes, Process.prefixes]
  | output => simp [expose, Closure.prefixes, Process.prefixes]
  | input => simp [expose, Closure.prefixes, Process.prefixes]

theorem expose_origin_inventory {n : ℕ} (process : Process n) (env : Environment n) :
    (expose process env).originInventory = process.origins := by
  induction process with
  | zero => rfl
  | parallel left right ihLeft ihRight => simp [expose, Process.origins, ihLeft, ihRight]
  | restrict origin body ih =>
      simpa [expose, State.originInventory, Process.origins] using
        congrArg (Multiset.cons origin) (ih (env.extend origin))
  | silent => simp [expose, Closure.origins, Process.origins]
  | output => simp [expose, Closure.origins, Process.origins]
  | input => simp [expose, Closure.origins, Process.origins]

def Source.initial (source : Source) : State := expose source.process Fin.elim0

inductive Action
  | silent (id : SilentId)
  | communicate (output : OutputId) (input : InputId)
  deriving DecidableEq

def Action.consumed : Action → Multiset Prefix
  | .silent id => {.silent id}
  | .communicate output input => {.output output, .input input}

inductive Step : State → Action → State → Prop
  | silent {n : ℕ} (id : SilentId) (body : Process n) (env : Environment n) (frame : State) :
      Step ((State.pending (.silent id body env)).merge frame) (.silent id)
        ((expose body env).merge frame)
  | communicate {n m : ℕ} (output : OutputId) (input : InputId)
      (subject payload : Fin n) (receiver : Fin m) (left : Process n) (right : Process (m + 1))
      (sender : Environment n) (recipient : Environment m) (frame : State)
      (compatible : sender subject = recipient receiver) :
      Step (((State.pending (.output output subject payload left sender)).merge
        (State.pending (.input input receiver right recipient))).merge frame)
        (.communicate output input)
        (((expose left sender).merge (expose right (recipient.extend (sender payload)))).merge frame)

namespace Step

variable {before after : State} {action : Action} (step : Step before action after)

include step

theorem consumed_active : action.consumed ⊆ before.frontier := by
  cases step <;> simp [Action.consumed, State.frontier, State.merge, State.pending, Closure.head]

theorem prefixes : after.prefixes + action.consumed = before.prefixes := by
  cases step <;> simp [Action.consumed, expose_prefixes, Closure.prefixes,
    Multiset.cons_add, Multiset.add_cons, Multiset.cons_swap, add_comm, add_assoc]

theorem consumed_subset : action.consumed ⊆ before.prefixes := by
  rw [← step.prefixes]
  exact fun _ member => Multiset.mem_add.mpr (Or.inr member)

theorem origin_inventory : after.originInventory = before.originInventory := by
  cases step <;> simp [expose_origin_inventory, Closure.origins, add_assoc]

theorem rank_exact : after.rank + action.consumed.card = before.rank := by
  simpa [State.rank] using congrArg Multiset.card step.prefixes

theorem rank_decreases : after.rank < before.rank := by
  have exact := step.rank_exact
  cases action <;> simp [Action.consumed] at exact <;> omega

theorem prefixes_unique (unique : before.prefixes.Nodup) : after.prefixes.Nodup := by
  rw [← step.prefixes] at unique
  exact (Multiset.nodup_add.mp unique).1

theorem origin_inventory_unique (unique : before.originInventory.Nodup) : after.originInventory.Nodup := by
  rwa [step.origin_inventory]

theorem allocated_extends : ∃ fresh, after.allocated = before.allocated + fresh := by
  cases step with
  | silent id body env frame =>
      exact ⟨(expose body env).allocated, by simp [State.merge, State.pending, add_comm]⟩
  | communicate output input subject payload receiver left right sender recipient frame compatible =>
      exact ⟨(expose left sender).allocated + (expose right (recipient.extend (sender payload))).allocated,
        by simp [State.merge, State.pending, add_comm]⟩

theorem allocated_fresh (unique : before.originInventory.Nodup) :
    ∃ fresh, after.allocated = before.allocated + fresh ∧ Disjoint before.allocated fresh := by
  obtain ⟨fresh, equation⟩ := step.allocated_extends
  have allocated_unique := (Multiset.nodup_add.mp (step.origin_inventory_unique unique)).1
  exact ⟨fresh, equation, Multiset.disjoint_of_nodup_add (equation ▸ allocated_unique)⟩

theorem frame (rest : State) : Step (before.merge rest) action (after.merge rest) := by
  cases step with
  | silent id body env frame =>
      simpa [State.merge_assoc] using Step.silent id body env (frame.merge rest)
  | communicate output input subject payload receiver left right sender recipient frame compatible =>
      simpa [State.merge_assoc] using
        Step.communicate output input subject payload receiver left right sender recipient
          (frame.merge rest) compatible

end Step

def system : MinervaOrder.Spine.LTS State Action := ⟨Step⟩

def consumed : List Action → Multiset Prefix
  | [] => 0
  | action :: word => action.consumed + consumed word

theorem path_prefixes {before after : State} {word : List Action}
    (path : system.Path word before after) : after.prefixes + consumed word = before.prefixes := by
  induction path with
  | nil => simp [consumed]
  | @cons action before middle after word first rest ih =>
      calc
        after.prefixes + consumed (action :: word) =
            (after.prefixes + consumed word) + action.consumed := by
              simp [consumed, add_comm, add_left_comm, add_assoc]
        _ = middle.prefixes + action.consumed := congrArg (· + action.consumed) ih
        _ = before.prefixes := first.prefixes

theorem path_origin_inventory {before after : State} {word : List Action}
    (path : system.Path word before after) : after.originInventory = before.originInventory := by
  induction path with
  | nil => rfl
  | cons first _ ih => exact ih.trans first.origin_inventory

theorem path_allocated_extends {before after : State} {word : List Action}
    (path : system.Path word before after) :
    ∃ fresh, after.allocated = before.allocated + fresh := by
  induction path with
  | nil => exact ⟨0, by simp⟩
  | cons first _ ih =>
      obtain ⟨new, initial⟩ := first.allocated_extends
      obtain ⟨later, remaining⟩ := ih
      exact ⟨new + later, by rw [remaining, initial, add_assoc]⟩

theorem path_allocated_fresh {before after : State} {word : List Action}
    (path : system.Path word before after) (unique : before.originInventory.Nodup) :
    ∃ fresh, after.allocated = before.allocated + fresh ∧ Disjoint before.allocated fresh := by
  obtain ⟨fresh, equation⟩ := path_allocated_extends path
  have origins_unique : after.originInventory.Nodup := (path_origin_inventory path).symm ▸ unique
  have allocated_unique := (Multiset.nodup_add.mp origins_unique).1
  exact ⟨fresh, equation, Multiset.disjoint_of_nodup_add (equation ▸ allocated_unique)⟩

theorem consumed_length (word : List Action) : word.length ≤ (consumed word).card := by
  induction word with
  | nil => simp [consumed]
  | cons action word ih => cases action <;> simp [consumed, Action.consumed] <;> omega

theorem path_length {before after : State} {word : List Action}
    (path : system.Path word before after) : word.length ≤ before.rank := by
  have balance := congrArg Multiset.card (path_prefixes path)
  have count := consumed_length word
  simp only [Multiset.card_add] at balance
  dsimp [State.rank]
  omega

theorem Source.run_invariants (source : Source) {state : State} {word : List Action}
    (path : system.Path word source.initial state) :
    state.prefixes.Nodup ∧ (consumed word).Nodup ∧
      Disjoint state.prefixes (consumed word) ∧ state.originInventory = source.process.origins ∧
      state.allocated.Nodup ∧ word.length ≤ source.process.prefixes.card := by
  have prefix_balance : state.prefixes + consumed word = source.process.prefixes := by
    simpa [Source.initial, expose_prefixes] using path_prefixes path
  have origin_balance : state.originInventory = source.process.origins := by
    simpa [Source.initial, expose_origin_inventory] using path_origin_inventory path
  have unique := Multiset.nodup_add.mp (prefix_balance ▸ source.prefixes_unique)
  have origins_unique : state.originInventory.Nodup := origin_balance ▸ source.origins_unique
  exact ⟨unique.1, unique.2.1, unique.2.2, origin_balance,
    (Multiset.nodup_add.mp origins_unique).1,
    by simpa [Source.initial, State.rank, expose_prefixes] using path_length path⟩

end Minerva.Process.Scoped

/-- info: 'Minerva.Process.Scoped.State.prefixes_merge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.State.prefixes_merge

/-- info: 'Minerva.Process.Scoped.State.origin_inventory_merge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.State.origin_inventory_merge

/-- info: 'Minerva.Process.Scoped.State.prefixes_pending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.State.prefixes_pending

/-- info: 'Minerva.Process.Scoped.State.origin_inventory_pending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.State.origin_inventory_pending

/-- info: 'Minerva.Process.Scoped.State.merge_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.State.merge_assoc

/-- info: 'Minerva.Process.Scoped.State.merge_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.State.merge_comm

/-- info: 'Minerva.Process.Scoped.expose_prefixes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.expose_prefixes

/-- info: 'Minerva.Process.Scoped.expose_origin_inventory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.expose_origin_inventory

/-- info: 'Minerva.Process.Scoped.Step.consumed_active' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Step.consumed_active

/-- info: 'Minerva.Process.Scoped.Step.prefixes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Step.prefixes

/-- info: 'Minerva.Process.Scoped.Step.consumed_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Step.consumed_subset

/-- info: 'Minerva.Process.Scoped.Step.origin_inventory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Step.origin_inventory

/-- info: 'Minerva.Process.Scoped.Step.rank_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Step.rank_exact

/-- info: 'Minerva.Process.Scoped.Step.rank_decreases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Step.rank_decreases

/-- info: 'Minerva.Process.Scoped.Step.prefixes_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Step.prefixes_unique

/-- info: 'Minerva.Process.Scoped.Step.origin_inventory_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Step.origin_inventory_unique

/-- info: 'Minerva.Process.Scoped.Step.allocated_extends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Step.allocated_extends

/-- info: 'Minerva.Process.Scoped.Step.allocated_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Step.allocated_fresh

/-- info: 'Minerva.Process.Scoped.Step.frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Step.frame

/-- info: 'Minerva.Process.Scoped.path_prefixes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.path_prefixes

/-- info: 'Minerva.Process.Scoped.path_origin_inventory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.path_origin_inventory

/-- info: 'Minerva.Process.Scoped.path_allocated_extends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.path_allocated_extends

/-- info: 'Minerva.Process.Scoped.path_allocated_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.path_allocated_fresh

/-- info: 'Minerva.Process.Scoped.consumed_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.consumed_length

/-- info: 'Minerva.Process.Scoped.path_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.path_length

/-- info: 'Minerva.Process.Scoped.Source.run_invariants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Source.run_invariants
