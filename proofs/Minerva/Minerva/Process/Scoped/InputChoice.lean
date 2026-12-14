import Minerva.Process.Deadlock.Encoding

/-!
# Input choice: a sibling of the scoped calculus

This module adds one constructor to the scoped calculus of `Scoped/Basic.lean`:
`choice`, a binary sum of two input prefixes. Each alternative has its own subject
and its own continuation over `n + 1`; the two share one environment. There is no
output in a sum, no mixed sum, and no nested sum at the head (a continuation can
contain a sum). This is the minimal syntax

Closure form. A `choice` closure is one active closure with two input guards. A
communication with one guard consumes the output and the whole choice closure in one
reduction (`Step.selectLeft`, `Step.selectRight`). It exposes the selected
continuation only. The other guard and its continuation disappear in the same step,
so no dormant residue stays. A choice has no step of its own. A race of two
separate input closures cannot do this: the losing input stays active.

Identifier types, environments and the action type are those of the scoped
calculus, so labels agree across the embedding. The sibling duplicates syntax,
closures, states, exposure and the step relation; it reuses the spine LTS, the
generic transport `bisimulation_deadlockFree_iff` (K6). It defines its own `TokensOnly`,
which agrees with `Encoding.TokensOnly` on the image (`tokensOnly_embed_iff`).

What transfers.
* Equal: `rank_decreases` (N1), `frame`, `consumed_active`, `allocated_extends`,
  `allocated_fresh`, the uniqueness laws, `path_length`.
* Inequalities: `Step.prefixes_le`, `Step.rank_le`, `Step.origin_inventory_le`. The
  exact law is `Step.prefixes_discard`: equality, or equality up to one discarded input
  alternative. A discarded continuation takes its restrictions with it.
* The embedding `embed` of scoped processes is the identity on the six shared
  constructors. Steps correspond in both directions on its image (`step_embed`,
  `step_of_embed`), so `TokensOnly`, terminality, stuckness and deadlock freedom
  agree (`deadlockFree_embed_iff`), and the lock encoding transfers
  (`deadlockFree_encode_embed_iff`).

Non-claims. No encoding of a non-blocking acquire is built here (that is T3). No
mixed choice, no output sum, no sum of more than two alternatives, no priority.
These are theorems about a model; they make no claim about a Rust source program.
-/

namespace Minerva.Process.Scoped.InputChoice

open MinervaOrder.Spine

inductive Process : ℕ → Type
  | zero {n} : Process n
  | parallel {n} (left right : Process n) : Process n
  | restrict {n} (origin : Origin) (body : Process (n + 1)) : Process n
  | silent {n} (id : SilentId) (body : Process n) : Process n
  | output {n} (id : OutputId) (subject payload : Fin n) (body : Process n) : Process n
  | input {n} (id : InputId) (subject : Fin n) (body : Process (n + 1)) : Process n
  | choice {n} (left : InputId) (leftSubject : Fin n) (leftBody : Process (n + 1))
      (right : InputId) (rightSubject : Fin n) (rightBody : Process (n + 1)) : Process n

namespace Process

/-- Every prefix, both alternatives of every sum included. -/
def prefixes {n : ℕ} : Process n → Multiset Prefix
  | .zero => 0
  | .parallel left right => left.prefixes + right.prefixes
  | .restrict _ body => body.prefixes
  | .silent id body => .silent id ::ₘ body.prefixes
  | .output id _ _ body => .output id ::ₘ body.prefixes
  | .input id _ body => .input id ::ₘ body.prefixes
  | .choice left _ leftBody right _ rightBody =>
      .input left ::ₘ .input right ::ₘ (leftBody.prefixes + rightBody.prefixes)

def origins {n : ℕ} : Process n → Multiset Origin
  | .zero => 0
  | .parallel left right => left.origins + right.origins
  | .restrict origin body => origin ::ₘ body.origins
  | .silent _ body => body.origins
  | .output _ _ _ body => body.origins
  | .input _ _ body => body.origins
  | .choice _ _ leftBody _ _ rightBody => leftBody.origins + rightBody.origins

end Process

/-- One active prefix, or one active sum of two input guards, with its environment. -/
inductive Closure
  | silent {n} (id : SilentId) (body : Process n) (env : Environment n)
  | output {n} (id : OutputId) (subject payload : Fin n) (body : Process n) (env : Environment n)
  | input {n} (id : InputId) (subject : Fin n) (body : Process (n + 1)) (env : Environment n)
  | choice {n} (left : InputId) (leftSubject : Fin n) (leftBody : Process (n + 1))
      (right : InputId) (rightSubject : Fin n) (rightBody : Process (n + 1)) (env : Environment n)

namespace Closure

/-- The guards a closure offers: one, or two for a sum. -/
def heads : Closure → Multiset Prefix
  | .silent id _ _ => {.silent id}
  | .output id _ _ _ _ => {.output id}
  | .input id _ _ _ => {.input id}
  | .choice left _ _ right _ _ _ => {.input left, .input right}

def prefixes : Closure → Multiset Prefix
  | .silent id body _ => .silent id ::ₘ body.prefixes
  | .output id _ _ body _ => .output id ::ₘ body.prefixes
  | .input id _ body _ => .input id ::ₘ body.prefixes
  | .choice left _ leftBody right _ rightBody _ =>
      .input left ::ₘ .input right ::ₘ (leftBody.prefixes + rightBody.prefixes)

def origins : Closure → Multiset Origin
  | .silent _ body _ => body.origins
  | .output _ _ _ body _ => body.origins
  | .input _ _ body _ => body.origins
  | .choice _ _ leftBody _ _ rightBody _ => leftBody.origins + rightBody.origins

end Closure

structure State where
  active : Multiset Closure
  allocated : Multiset Origin

namespace State

def merge (left right : State) : State :=
  ⟨left.active + right.active, left.allocated + right.allocated⟩

def pending (closure : Closure) : State := ⟨{closure}, 0⟩

def prefixes (state : State) : Multiset Prefix := state.active.bind Closure.prefixes

def frontier (state : State) : Multiset Prefix := state.active.bind Closure.heads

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
  | .choice left leftSubject leftBody right rightSubject rightBody =>
      .pending (.choice left leftSubject leftBody right rightSubject rightBody env)

theorem expose_prefixes {n : ℕ} (process : Process n) (env : Environment n) :
    (expose process env).prefixes = process.prefixes := by
  induction process with
  | zero => rfl
  | parallel left right ihLeft ihRight => simp [expose, Process.prefixes, ihLeft, ihRight]
  | restrict origin body ih => exact ih _
  | silent | output | input | choice => simp [expose, Closure.prefixes, Process.prefixes]

theorem expose_origin_inventory {n : ℕ} (process : Process n) (env : Environment n) :
    (expose process env).originInventory = process.origins := by
  induction process with
  | zero => rfl
  | parallel left right ihLeft ihRight => simp [expose, Process.origins, ihLeft, ihRight]
  | restrict origin body ih =>
      simpa [expose, State.originInventory, Process.origins] using
        congrArg (Multiset.cons origin) (ih (env.extend origin))
  | silent | output | input | choice => simp [expose, Closure.origins, Process.origins]

/-- The scoped rules, and one rule per alternative of a sum. A select consumes the
output and the whole sum; only the selected continuation is exposed. -/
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
  | selectLeft {n m : ℕ} (output : OutputId) (left right : InputId) (subject payload : Fin n)
      (leftSubject rightSubject : Fin m) (body : Process n) (leftBody rightBody : Process (m + 1))
      (sender : Environment n) (recipient : Environment m) (frame : State)
      (compatible : sender subject = recipient leftSubject) :
      Step (((State.pending (.output output subject payload body sender)).merge
        (State.pending (.choice left leftSubject leftBody right rightSubject rightBody
          recipient))).merge frame)
        (.communicate output left)
        (((expose body sender).merge (expose leftBody (recipient.extend (sender payload)))).merge
          frame)
  | selectRight {n m : ℕ} (output : OutputId) (left right : InputId) (subject payload : Fin n)
      (leftSubject rightSubject : Fin m) (body : Process n) (leftBody rightBody : Process (m + 1))
      (sender : Environment n) (recipient : Environment m) (frame : State)
      (compatible : sender subject = recipient rightSubject) :
      Step (((State.pending (.output output subject payload body sender)).merge
        (State.pending (.choice left leftSubject leftBody right rightSubject rightBody
          recipient))).merge frame)
        (.communicate output right)
        (((expose body sender).merge (expose rightBody (recipient.extend (sender payload)))).merge
          frame)

def system : LTS State Action := ⟨Step⟩

/-- The designation of `Encoding.TokensOnly`, over the sibling closures. A sum is not an
output, so an unfinished sum falsifies it. -/
def TokensOnly (state : State) : Prop :=
  ∀ c ∈ state.active, ∃ (n : ℕ) (id : OutputId) (a b : Fin n) (env : Environment n),
    c = .output id a b .zero env

def isInput : Prefix → Bool
  | .input _ => true
  | _ => false

namespace Step

variable {before after : State} {action : Action} (step : Step before action after)

include step

theorem consumed_active : action.consumed ⊆ before.frontier := by
  cases step <;> simp [Action.consumed, State.frontier, State.merge, State.pending, Closure.heads]

/-- The exact accounting: equality, or equality up to one discarded input alternative. -/
theorem prefixes_discard : after.prefixes + action.consumed = before.prefixes ∨
    ∃ (n : ℕ) (loser : InputId) (body : Process (n + 1)),
      after.prefixes + action.consumed + (.input loser ::ₘ body.prefixes) = before.prefixes := by
  cases step with
  | silent | communicate =>
      left
      simp [Action.consumed, expose_prefixes, Closure.prefixes,
        Multiset.cons_add, Multiset.add_cons, Multiset.cons_swap, add_comm, add_assoc]
  | selectLeft output left right subject payload leftSubject rightSubject body leftBody rightBody =>
      refine Or.inr ⟨_, right, rightBody, ?_⟩
      simp [Action.consumed, expose_prefixes, Closure.prefixes,
        Multiset.cons_add, Multiset.add_cons, Multiset.cons_swap, add_comm, add_left_comm,
        add_assoc]
  | selectRight output left right subject payload leftSubject rightSubject body leftBody rightBody =>
      refine Or.inr ⟨_, left, leftBody, ?_⟩
      simp [Action.consumed, expose_prefixes, Closure.prefixes,
        Multiset.cons_add, Multiset.add_cons, Multiset.cons_swap, add_comm, add_left_comm,
        add_assoc]

/-- `Scoped.Step.prefixes` as an inequality: the discarded alternative is the gap. -/
theorem prefixes_le : after.prefixes + action.consumed ≤ before.prefixes := by
  rcases step.prefixes_discard with equal | ⟨_, _, _, equal⟩
  · exact equal.le
  · exact equal ▸ Multiset.le_add_right _ _

theorem consumed_subset : action.consumed ⊆ before.prefixes := fun _ member =>
  Multiset.mem_of_le step.prefixes_le (Multiset.mem_add.mpr (Or.inr member))

/-- `Scoped.Step.rank_exact` as an inequality. -/
theorem rank_le : after.rank + action.consumed.card ≤ before.rank := by
  simpa [State.rank] using Multiset.card_le_card step.prefixes_le

/-- N1: the measure strictly decreases, sums included. -/
theorem rank_decreases : after.rank < before.rank := by
  have bound := step.rank_le
  cases action <;> simp [Action.consumed] at bound <;> omega

theorem prefixes_unique (unique : before.prefixes.Nodup) : after.prefixes.Nodup :=
  (Multiset.nodup_add.mp (Multiset.nodup_of_le step.prefixes_le unique)).1

/-- The exact origin accounting: equality, or equality up to one discarded continuation. -/
theorem origin_inventory_discard : after.originInventory = before.originInventory ∨
    ∃ (n : ℕ) (body : Process (n + 1)),
      after.originInventory + body.origins = before.originInventory := by
  cases step with
  | silent | communicate =>
      left
      simp [expose_origin_inventory, Closure.origins, add_assoc]
  | selectLeft output left right subject payload leftSubject rightSubject body leftBody rightBody =>
      refine Or.inr ⟨_, rightBody, ?_⟩
      simp [expose_origin_inventory, Closure.origins, add_comm, add_left_comm, add_assoc]
  | selectRight output left right subject payload leftSubject rightSubject body leftBody rightBody =>
      refine Or.inr ⟨_, leftBody, ?_⟩
      simp [expose_origin_inventory, Closure.origins, add_comm, add_left_comm, add_assoc]

/-- `Scoped.Step.origin_inventory` as an inequality. -/
theorem origin_inventory_le : after.originInventory ≤ before.originInventory := by
  rcases step.origin_inventory_discard with equal | ⟨_, _, equal⟩
  · exact equal.le
  · exact equal ▸ Multiset.le_add_right _ _

theorem origin_inventory_unique (unique : before.originInventory.Nodup) :
    after.originInventory.Nodup :=
  Multiset.nodup_of_le step.origin_inventory_le unique

theorem allocated_extends : ∃ fresh, after.allocated = before.allocated + fresh := by
  cases step with
  | silent id body env frame =>
      exact ⟨(expose body env).allocated, by simp [State.merge, State.pending, add_comm]⟩
  | communicate output input subject payload receiver left right sender recipient frame =>
      exact ⟨(expose left sender).allocated +
        (expose right (recipient.extend (sender payload))).allocated,
        by simp [State.merge, State.pending, add_comm]⟩
  | selectLeft output left right subject payload leftSubject rightSubject body leftBody rightBody
      sender recipient frame =>
      exact ⟨(expose body sender).allocated +
        (expose leftBody (recipient.extend (sender payload))).allocated,
        by simp [State.merge, State.pending, add_comm]⟩
  | selectRight output left right subject payload leftSubject rightSubject body leftBody rightBody
      sender recipient frame =>
      exact ⟨(expose body sender).allocated +
        (expose rightBody (recipient.extend (sender payload))).allocated,
        by simp [State.merge, State.pending, add_comm]⟩

theorem allocated_fresh (unique : before.originInventory.Nodup) :
    ∃ fresh, after.allocated = before.allocated + fresh ∧ Disjoint before.allocated fresh := by
  obtain ⟨fresh, equation⟩ := step.allocated_extends
  have allocated_unique := (Multiset.nodup_add.mp (step.origin_inventory_unique unique)).1
  exact ⟨fresh, equation, Multiset.disjoint_of_nodup_add (equation ▸ allocated_unique)⟩

/-- Enabling is monotone under a parallel context. -/
theorem frame (rest : State) : Step (before.merge rest) action (after.merge rest) := by
  cases step with
  | silent id body env frame =>
      simpa [State.merge_assoc] using Step.silent id body env (frame.merge rest)
  | communicate output input subject payload receiver left right sender recipient frame compatible =>
      simpa [State.merge_assoc] using
        Step.communicate output input subject payload receiver left right sender recipient
          (frame.merge rest) compatible
  | selectLeft output left right subject payload leftSubject rightSubject body leftBody rightBody
      sender recipient frame compatible =>
      simpa [State.merge_assoc] using
        Step.selectLeft output left right subject payload leftSubject rightSubject body leftBody
          rightBody sender recipient (frame.merge rest) compatible
  | selectRight output left right subject payload leftSubject rightSubject body leftBody rightBody
      sender recipient frame compatible =>
      simpa [State.merge_assoc] using
        Step.selectRight output left right subject payload leftSubject rightSubject body leftBody
          rightBody sender recipient (frame.merge rest) compatible

/-- The administrative-step lemma. If one prefix of a duplicate-free state is not an
input, one reduction ends every run: the step consumes that prefix, and a select
consumes the whole sum, so no sender and no residue of the sum stays to move again. -/
theorem sole_sender_terminal (unique : before.prefixes.Nodup)
    (sole : ∀ p ∈ before.prefixes, ∀ q ∈ before.prefixes,
      isInput p = false → isInput q = false → p = q) :
    system.Terminal after := by
  have disjoint := (Multiset.nodup_add.mp (Multiset.nodup_of_le step.prefixes_le unique)).2.2
  have inside : ∀ p ∈ after.prefixes, p ∈ before.prefixes := fun p member =>
    Multiset.mem_of_le step.prefixes_le (Multiset.mem_add.mpr (Or.inl member))
  have sender : ∃ q ∈ action.consumed, isInput q = false := by
    cases action <;> simp [Action.consumed, isInput]
  obtain ⟨q, consumed, quiet⟩ := sender
  intro next later move
  obtain ⟨p, used, loud⟩ : ∃ p ∈ next.consumed, isInput p = false := by
    cases next <;> simp [Action.consumed, isInput]
  have present := inside p (move.consumed_subset used)
  have equal := sole p present q (step.consumed_subset consumed) loud quiet
  exact Multiset.disjoint_left.mp disjoint (move.consumed_subset used) (equal ▸ consumed)

end Step

/-- A state with only input prefixes has no step. -/
theorem terminal_of_inputs {state : State} (quiet : ∀ p ∈ state.prefixes, isInput p = true) :
    system.Terminal state := by
  intro action after step
  obtain ⟨p, used, loud⟩ : ∃ p ∈ action.consumed, isInput p = false := by
    cases action <;> simp [Action.consumed, isInput]
  simp [quiet p (step.consumed_subset used)] at loud

def consumed : List Action → Multiset Prefix
  | [] => 0
  | action :: word => action.consumed + consumed word

theorem path_prefixes_le {before after : State} {word : List Action}
    (path : system.Path word before after) : after.prefixes + consumed word ≤ before.prefixes := by
  induction path with
  | nil => simp [consumed]
  | @cons action before middle after word first rest ih =>
      calc
        after.prefixes + consumed (action :: word) =
            (after.prefixes + consumed word) + action.consumed := by
              rw [consumed]
              abel
        _ ≤ middle.prefixes + action.consumed := add_le_add ih le_rfl
        _ ≤ before.prefixes := first.prefixes_le

theorem path_length {before after : State} {word : List Action}
    (path : system.Path word before after) : word.length ≤ before.rank := by
  have balance := Multiset.card_le_card (path_prefixes_le path)
  have count : word.length ≤ (consumed word).card := by
    clear path balance
    induction word with
    | nil => simp [consumed]
    | cons action word ih => cases action <;> simp [consumed, Action.consumed] <;> omega
  simp only [Multiset.card_add] at balance
  dsimp [State.rank]
  omega

/-! ## The sum-free embedding -/

/-- The identity on the six shared constructors. -/
def embed : {n : ℕ} → Scoped.Process n → Process n
  | _, .zero => .zero
  | _, .parallel left right => .parallel (embed left) (embed right)
  | _, .restrict origin body => .restrict origin (embed body)
  | _, .silent id body => .silent id (embed body)
  | _, .output id subject payload body => .output id subject payload (embed body)
  | _, .input id subject body => .input id subject (embed body)

@[simp] def embedClosure : Scoped.Closure → Closure
  | .silent id body env => .silent id (embed body) env
  | .output id subject payload body env => .output id subject payload (embed body) env
  | .input id subject body env => .input id subject (embed body) env

def embedState (state : Scoped.State) : State :=
  ⟨state.active.map embedClosure, state.allocated⟩

@[simp] theorem embedState_merge (left right : Scoped.State) :
    embedState (left.merge right) = (embedState left).merge (embedState right) := by
  simp [embedState, Scoped.State.merge, State.merge]

@[simp] theorem embedState_pending (closure : Scoped.Closure) :
    embedState (Scoped.State.pending closure) = State.pending (embedClosure closure) := by
  simp [embedState, Scoped.State.pending, State.pending]

theorem expose_embed {n : ℕ} (process : Scoped.Process n) (env : Environment n) :
    expose (embed process) env = embedState (Scoped.expose process env) := by
  induction process with
  | zero => rfl
  | parallel left right ihLeft ihRight => simp [embed, expose, Scoped.expose, ihLeft, ihRight]
  | restrict origin body ih => simp [embed, expose, Scoped.expose, ih, embedState]
  | silent | output | input => simp [embed, expose, Scoped.expose]

theorem embed_eq_zero {n : ℕ} {process : Scoped.Process n} :
    embed process = .zero ↔ process = .zero := by
  cases process <;> simp [embed]

theorem tokensOnly_embed_iff (state : Scoped.State) :
    TokensOnly (embedState state) ↔ Deadlock.Encoding.TokensOnly state := by
  simp only [TokensOnly, Deadlock.Encoding.TokensOnly, embedState, Multiset.forall_mem_map_iff]
  refine forall₂_congr fun c _ => ?_
  cases c with
  | output id subject payload body env =>
      constructor
      · rintro ⟨n, id', a, b, env', equal⟩
        injection equal with equalScope equalId equalSubject equalPayload equalBody
        subst equalScope
        cases embed_eq_zero.mp (eq_of_heq equalBody)
        exact ⟨_, id, subject, payload, env, rfl⟩
      · rintro ⟨n, id', a, b, env', equal⟩
        injection equal with equalScope equalId equalSubject equalPayload equalBody
        subst equalScope
        cases eq_of_heq equalBody
        exact ⟨_, id, subject, payload, env, rfl⟩
  | silent | input => simp

private theorem embedState_inversion {state : Scoped.State} {closure : Closure} {frame : State}
    (equal : embedState state = (State.pending closure).merge frame) :
    ∃ source rest, closure = embedClosure source ∧ frame = embedState rest ∧
      state = (Scoped.State.pending source).merge rest := by
  classical
  have active : state.active.map embedClosure = closure ::ₘ frame.active := by
    simpa [embedState, State.merge, State.pending] using congrArg State.active equal
  have allocated : state.allocated = frame.allocated := by
    simpa [embedState, State.merge, State.pending] using congrArg State.allocated equal
  obtain ⟨source, member, rfl, rest⟩ := (Multiset.map_eq_cons _ _ _ _).mpr active
  refine ⟨source, ⟨state.active.erase source, state.allocated⟩, rfl, ?_, ?_⟩
  · cases frame
    simp_all [embedState]
  · cases state
    simp [Scoped.State.merge, Scoped.State.pending, Multiset.singleton_add,
      Multiset.cons_erase member]

/-- Every scoped step is a sibling step with the same label. -/
theorem step_embed {before after : Scoped.State} {action : Action}
    (step : Scoped.Step before action after) :
    Step (embedState before) action (embedState after) := by
  cases step with
  | silent id body env frame =>
      simpa [expose_embed] using Step.silent id (embed body) env (embedState frame)
  | communicate output input subject payload receiver left right sender recipient frame compatible =>
      simpa [expose_embed] using Step.communicate output input subject payload receiver
        (embed left) (embed right) sender recipient (embedState frame) compatible

/-- Every sibling step from an embedded state is the image of a scoped step. -/
theorem step_of_embed {before : Scoped.State} {action : Action} {after : State}
    (step : Step (embedState before) action after) :
    ∃ next, Scoped.Step before action next ∧ after = embedState next := by
  generalize equal : embedState before = start at step
  cases step with
  | silent id body env frame =>
      obtain ⟨source, rest, closure, rfl, rfl⟩ := embedState_inversion equal
      cases source with
      | silent id' body' env' =>
          cases closure
          exact ⟨_, Scoped.Step.silent id body' env rest, by simp [expose_embed]⟩
      | output | input => cases closure
  | communicate output input subject payload receiver left right sender recipient frame compatible =>
      rw [State.merge_assoc] at equal
      obtain ⟨first, middle, closure, inner, rfl⟩ := embedState_inversion equal
      obtain ⟨second, rest, closure', rfl, rfl⟩ := embedState_inversion inner.symm
      cases first with
      | output id' subject' payload' left' env' =>
          cases closure
          cases second with
          | input id'' receiver' right' env'' =>
              cases closure'
              refine ⟨((Scoped.expose left' sender).merge
                (Scoped.expose right' (recipient.extend (sender payload)))).merge rest, ?_,
                by simp [expose_embed]⟩
              rw [← Scoped.State.merge_assoc]
              exact Scoped.Step.communicate output input subject payload receiver left' right'
                sender recipient rest compatible
          | silent | output => cases closure'
      | silent | input => cases closure
  | selectLeft | selectRight =>
      rw [State.merge_assoc] at equal
      obtain ⟨_, _, _, inner, rfl⟩ := embedState_inversion equal
      obtain ⟨second, _, closure', _, _⟩ := embedState_inversion inner.symm
      cases second <;> cases closure'

/-- The graph of the embedding is a bisimulation with equal labels. -/
theorem bisimulation_embed :
    Bisimulation Scoped.system system fun state image => image = embedState state := by
  constructor
  · rintro state _ rfl action after step
    exact ⟨_, step_embed step, rfl⟩
  · rintro _ state rfl action after move
    obtain ⟨next, step, equal⟩ := step_of_embed move
    exact ⟨next, step, equal⟩

theorem terminal_embed_iff (state : Scoped.State) :
    system.Terminal (embedState state) ↔ Scoped.system.Terminal state :=
  (bisimulation_embed.terminal_iff rfl).symm

/-- K6 on the sibling: deadlock freedom under `TokensOnly` agrees on the image. -/
theorem deadlockFree_embed_iff (state : Scoped.State) :
    Deadlock.DeadlockFree Scoped.system Deadlock.Encoding.TokensOnly state ↔
      Deadlock.DeadlockFree system TokensOnly (embedState state) :=
  Deadlock.bisimulation_deadlockFree_iff bisimulation_embed
    (fun _ _ related _ => related ▸ (tokensOnly_embed_iff _).symm) rfl

theorem stuck_embed_iff (state : Scoped.State) :
    Deadlock.Stuck Scoped.system Deadlock.Encoding.TokensOnly state ↔
      Deadlock.Stuck system TokensOnly (embedState state) :=
  Deadlock.bisimulation_stuck_iff bisimulation_embed
    (fun _ _ related _ => related ▸ (tokensOnly_embed_iff _).symm) rfl

/-- The lock encoding transfers to the sibling: the D4b transport holds for the embedded
encoded root. -/
theorem deadlockFree_encode_embed_iff {k m : ℕ} {P : Fin m → List (Deadlock.Locks.Op (Fin k))}
    (wf : Deadlock.Locks.WF P) :
    Deadlock.DeadlockFree Deadlock.Locks.system Deadlock.Locks.Final (Deadlock.Locks.root P) ↔
      Deadlock.DeadlockFree system TokensOnly
        (expose (embed (Deadlock.Encoding.encode P)) Fin.elim0) := by
  rw [expose_embed]
  exact (Deadlock.Encoding.deadlockFree_encode_iff wf).trans (deadlockFree_embed_iff _)

end Minerva.Process.Scoped.InputChoice

/-- info: 'Minerva.Process.Scoped.InputChoice.Step.rank_decreases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.InputChoice.Step.rank_decreases

/-- info: 'Minerva.Process.Scoped.InputChoice.Step.frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.InputChoice.Step.frame

/-- info: 'Minerva.Process.Scoped.InputChoice.Step.prefixes_discard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.InputChoice.Step.prefixes_discard

/-- info: 'Minerva.Process.Scoped.InputChoice.Step.rank_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.InputChoice.Step.rank_le

/-- info: 'Minerva.Process.Scoped.InputChoice.Step.origin_inventory_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.InputChoice.Step.origin_inventory_le

/-- info: 'Minerva.Process.Scoped.InputChoice.Step.sole_sender_terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.InputChoice.Step.sole_sender_terminal

/-- info: 'Minerva.Process.Scoped.InputChoice.step_of_embed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.InputChoice.step_of_embed

/-- info: 'Minerva.Process.Scoped.InputChoice.deadlockFree_embed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.InputChoice.deadlockFree_embed_iff

/-- info: 'Minerva.Process.Scoped.InputChoice.deadlockFree_encode_embed_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.InputChoice.deadlockFree_encode_embed_iff

/-- info: 'Minerva.Process.Scoped.InputChoice.State.merge_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.InputChoice.State.merge_assoc

/-- info: 'Minerva.Process.Scoped.InputChoice.State.origin_inventory_merge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.InputChoice.State.origin_inventory_merge

/-- info: 'Minerva.Process.Scoped.InputChoice.State.origin_inventory_pending' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.InputChoice.State.origin_inventory_pending

/-- info: 'Minerva.Process.Scoped.InputChoice.State.prefixes_merge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.InputChoice.State.prefixes_merge

/-- info: 'Minerva.Process.Scoped.InputChoice.State.prefixes_pending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.InputChoice.State.prefixes_pending

/-- info: 'Minerva.Process.Scoped.InputChoice.Step.allocated_extends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.InputChoice.Step.allocated_extends

/-- info: 'Minerva.Process.Scoped.InputChoice.Step.allocated_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.InputChoice.Step.allocated_fresh

/-- info: 'Minerva.Process.Scoped.InputChoice.Step.consumed_active' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.InputChoice.Step.consumed_active

/-- info: 'Minerva.Process.Scoped.InputChoice.Step.consumed_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.InputChoice.Step.consumed_subset

/-- info: 'Minerva.Process.Scoped.InputChoice.Step.origin_inventory_discard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.InputChoice.Step.origin_inventory_discard

/-- info: 'Minerva.Process.Scoped.InputChoice.Step.origin_inventory_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.InputChoice.Step.origin_inventory_unique

/-- info: 'Minerva.Process.Scoped.InputChoice.Step.prefixes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.InputChoice.Step.prefixes_le

/-- info: 'Minerva.Process.Scoped.InputChoice.Step.prefixes_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.InputChoice.Step.prefixes_unique

/-- info: 'Minerva.Process.Scoped.InputChoice.bisimulation_embed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.InputChoice.bisimulation_embed

/-- info: 'Minerva.Process.Scoped.InputChoice.embedState_merge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.InputChoice.embedState_merge

/-- info: 'Minerva.Process.Scoped.InputChoice.embedState_pending' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.InputChoice.embedState_pending

/-- info: 'Minerva.Process.Scoped.InputChoice.embed_eq_zero' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.InputChoice.embed_eq_zero

/-- info: 'Minerva.Process.Scoped.InputChoice.expose_embed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.InputChoice.expose_embed

/-- info: 'Minerva.Process.Scoped.InputChoice.expose_origin_inventory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.InputChoice.expose_origin_inventory

/-- info: 'Minerva.Process.Scoped.InputChoice.expose_prefixes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.InputChoice.expose_prefixes

/-- info: 'Minerva.Process.Scoped.InputChoice.path_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.InputChoice.path_length

/-- info: 'Minerva.Process.Scoped.InputChoice.path_prefixes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.InputChoice.path_prefixes_le

/-- info: 'Minerva.Process.Scoped.InputChoice.step_embed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.InputChoice.step_embed

/-- info: 'Minerva.Process.Scoped.InputChoice.stuck_embed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.InputChoice.stuck_embed_iff

/-- info: 'Minerva.Process.Scoped.InputChoice.terminal_embed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.InputChoice.terminal_embed_iff

/-- info: 'Minerva.Process.Scoped.InputChoice.terminal_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.InputChoice.terminal_of_inputs

/-- info: 'Minerva.Process.Scoped.InputChoice.tokensOnly_embed_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.InputChoice.tokensOnly_embed_iff
