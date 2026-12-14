import Minerva.Transition.ObservationGame

/-! Three-write reservation policies and a dependent return with a hidden
suffix choice. These are complete abstract action interfaces. Replanning an
unentered segment and allocating the suffix separately are arena operations. -/

namespace Minerva.Experiments.FutureEvidence.GateReservationGame

open Minerva.Transition.ObservationGame

namespace ThreeWrites

inductive Size where
  | one | two | three
  deriving DecidableEq

def Size.count : Size → Nat
  | .one => 1
  | .two => 2
  | .three => 3

inductive Action where
  | reserve (size : Size) | commit | wait | abandon
  deriving DecidableEq

inductive Answer where
  | ready | granted | denied | committed | abandoned
  deriving DecidableEq

inductive Policy where
  | once | safeSplit | destructiveSplit | retryTwice | never
  deriving DecidableEq

structure View where
  cut : Nat
  backing : Nat
  answer : Answer
  deriving DecidableEq

structure State where
  policy : Policy
  credit : Nat
  view : View
  deriving DecidableEq

def initial (policy : Policy) : State :=
  let credit := match policy with
    | .once => 1
    | .safeSplit | .destructiveSplit => 3
    | .retryTwice => 2
    | .never => 0
  ⟨policy, credit, ⟨0, 0, .ready⟩⟩

def suffix (policy : Policy) (credit : Nat) : State :=
  ⟨policy, credit, ⟨2, 0, .committed⟩⟩

private def accepts (state : State) (size : Nat) : Bool :=
  match state.policy with
  | .once => state.credit == 1
  | .safeSplit | .destructiveSplit => decide (size ≤ 2 ∧ size ≤ state.credit)
  | .retryTwice => state.credit == 0
  | .never => false

private def grantedCredit (state : State) (size : Nat) : Nat :=
  match state.policy with
  | .once | .retryTwice | .never => 0
  | .safeSplit | .destructiveSplit => state.credit - size

private def deniedCredit (state : State) (size : Nat) : Nat :=
  match state.policy with
  | .destructiveSplit => if size = 3 then 0 else state.credit
  | .retryTwice => state.credit - 1
  | _ => state.credit

private def reserve (state : State) (size : Nat) : State :=
  if accepts state size then
    { state with credit := grantedCredit state size, view := ⟨state.view.cut, size, .granted⟩ }
  else
    { state with credit := deniedCredit state size, view := { state.view with answer := .denied } }

def advance (state : State) (action : Action) : Option State :=
  if state.view.cut < 3 ∧ state.view.answer ≠ .abandoned then
    match action with
    | .reserve size =>
        if state.view.backing = 0 ∧ state.view.cut + size.count ≤ 3 then
          some (reserve state size.count)
        else none
    | .commit =>
        if 0 < state.view.backing then
          some { state with view := ⟨state.view.cut + 1, state.view.backing - 1, .committed⟩ }
        else none
    | .wait => some state
    | .abandon => some { state with view := { state.view with answer := .abandoned } }
  else none

/-- Option-valued transitions give counterfactual answers for each legal request
under the same fixed policy. Wait is inert, and abandonment ends the play. -/
def arena : Arena State Action View where
  observe := State.view
  safe := fun state => decide (state.view.cut + state.view.backing ≤ 3)
  returned := fun view => decide (view.cut = 3)
  step := fun state action => (advance state action).toList

private theorem step_cut {before after : State} {action : Action} (edge : after ∈ arena.step before action) :
    after.view.cut = if action = .commit then before.view.cut + 1 else before.view.cut := by
  change after ∈ (advance before action).toList at edge
  have actual := Option.mem_toList.mp edge
  by_cases active : before.view.cut < 3 ∧ before.view.answer ≠ .abandoned
  · simp only [advance, if_pos active] at actual
    cases action with
    | reserve size =>
        by_cases fits : before.view.backing = 0 ∧ before.view.cut + size.count ≤ 3
        · simp only [if_pos fits, Option.some.injEq] at actual
          subst after
          change (reserve before size.count).view.cut = before.view.cut
          unfold reserve
          split <;> rfl
        · simp [fits] at actual
    | commit =>
        by_cases backed : 0 < before.view.backing
        · simp only [if_pos backed, Option.some.injEq] at actual
          subst after
          simp
        · simp [backed] at actual
    | wait => cases actual; simp
    | abandon => cases actual; simp
  · simp [advance, active] at actual

/-- This abstract source writes the two fields of its first receipt in reverse
order at the second and third occurrences. The cut measures committed writes. -/
def trace (capture : Bool) (state : State) : List Bool :=
  [capture, !capture, capture].take state.view.cut

theorem prefix_preserved {before after : State} {action : Action} (capture : Bool)
    (edge : after ∈ arena.step before action) : (trace capture before).IsPrefix (trace capture after) := by
  apply List.take_prefix_take_left
  rw [step_cut edge]
  split <;> omega

def adaptive : Strategy Action View := fun history =>
  match history.getLast? with
  | none => some (.reserve .three)
  | some (previous, answer) =>
      if 0 < answer.backing then some .commit
      else if answer.cut = 2 ∧ answer.answer = .committed then some (.reserve .one)
      else if previous = .reserve .three ∧ answer.answer = .denied then some (.reserve .two)
      else none

private def script (actions : List Action) : Strategy Action View := fun history => actions[history.length]?

theorem harmless_denial_uniform :
    arena.CompletesWithin 4 adaptive (initial .once) ∧
    arena.CompletesWithin 6 adaptive (initial .safeSplit) :=
  ⟨arena.checkStrategy_iff.mp rfl, arena.checkStrategy_iff.mp rfl⟩

theorem harmless_denial_belief : arena.WinningWithin 6 ⟨0, 0, .ready⟩ [initial .once, initial .safeSplit] :=
  arena.checkBelief_sound (strategy := adaptive) rfl

private theorem mixed_winning_impossible {left right : State} {fuel : Nat} {answer : View}
    (different : left.view ≠ right.view) : ¬ arena.WinningWithin fuel answer [left, right] := by
  intro winning
  have observed := winning.observes
  exact different ((observed left (List.Mem.head _)).trans
    (observed right (List.Mem.tail _ (List.Mem.head _))).symm)

/-- Individually completing worlds at different public cuts cannot be checked
as one current belief. The returned world also blocks a common action. -/
theorem mixed_returned_pending_rejected :
    let pending : State := ⟨.once, 0, ⟨2, 1, .committed⟩⟩
    let finished : State := ⟨.once, 0, ⟨3, 0, .committed⟩⟩
    let strategy : Strategy Action View := fun _ => some .commit
    arena.checkStrategy 1 strategy pending = true ∧
      arena.checkStrategy 1 strategy finished = true ∧
      arena.checkBelief 1 pending.view strategy [finished, pending] = false ∧
      arena.checkBelief 1 finished.view strategy [finished, pending] = false ∧
      ∀ fuel answer, ¬ arena.WinningWithin fuel answer [finished, pending] := by
  dsimp only
  exact ⟨rfl, rfl, rfl, rfl, fun _ _ => mixed_winning_impossible (by decide)⟩

/-- Both pending cuts have the same enabled, completing commit. Their visible
answers differ because one has just reserved and the other has just committed. -/
theorem mixed_pending_pending_rejected :
    let granted : State := ⟨.safeSplit, 0, ⟨2, 1, .granted⟩⟩
    let committed : State := ⟨.safeSplit, 0, ⟨2, 1, .committed⟩⟩
    let finished : State := ⟨.safeSplit, 0, ⟨3, 0, .committed⟩⟩
    let strategy : Strategy Action View := fun _ => some .commit
    arena.returned granted.view = false ∧ arena.returned committed.view = false ∧
      arena.step granted .commit = [finished] ∧ arena.step committed .commit = [finished] ∧
      arena.checkStrategy 1 strategy granted = true ∧ arena.checkStrategy 1 strategy committed = true ∧
      (∀ fuel answer, ¬ arena.WinningWithin fuel answer [granted, committed]) ∧
      ∀ fuel answer controller, arena.checkBelief fuel answer controller [granted, committed] = false := by
  dsimp only
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => mixed_winning_impossible (by decide), ?_⟩
  intro fuel answer controller
  exact Bool.eq_false_iff.mpr fun passes =>
    mixed_winning_impossible (by decide) (arena.checkBelief_sound passes)

private def Depleted (state : State) : Prop :=
  state.credit = 0 ∧ state.policy ≠ .retryTwice ∧ state.view.cut + state.view.backing < 3

private theorem depleted_closed {before after : State} {action : Action}
    (depleted : Depleted before) (edge : after ∈ arena.step before action) : Depleted after := by
  change after ∈ (advance before action).toList at edge
  have actual := Option.mem_toList.mp edge
  by_cases active : before.view.cut < 3 ∧ before.view.answer ≠ .abandoned
  · simp only [advance, if_pos active] at actual
    obtain ⟨noCredit, policy, tooSmall⟩ := depleted
    cases action with
    | reserve size =>
        by_cases fits : before.view.backing = 0 ∧ before.view.cut + size.count ≤ 3
        · simp only [if_pos fits, Option.some.injEq] at actual
          subst after
          cases size <;> cases tag : before.policy <;>
            simp_all [Depleted, reserve, accepts, deniedCredit, Size.count]
        · simp [fits] at actual
    | commit =>
        by_cases backed : 0 < before.view.backing
        · simp only [if_pos backed, Option.some.injEq] at actual
          subst after
          exact ⟨noCredit, policy, by dsimp; omega⟩
        · simp [backed] at actual
    | wait => cases actual; exact ⟨noCredit, policy, tooSmall⟩
    | abandon => cases actual; exact ⟨noCredit, policy, tooSmall⟩
  · simp [advance, active] at actual

private theorem depleted_hopeless {state : State} (depleted : Depleted state) : arena.Hopeless state :=
  arena.hopeless_of_closed (invariant := Depleted) (fun state inside => by
    have tooSmall := inside.2.2
    change decide (state.view.cut = 3) ≠ true
    intro returned
    have full := of_decide_eq_true returned
    omega) depleted_closed depleted

private theorem abandoned_hopeless {state : State} (abandoned : state.view.answer = .abandoned)
    (short : state.view.cut < 3) : arena.Hopeless state := by
  apply arena.hopeless_of_unavailable
  · change decide (state.view.cut = 3) ≠ true
    intro returned
    have full := of_decide_eq_true returned
    omega
  · intro action
    simp [arena, advance, abandoned]

theorem destructive_denial_pointwise :
    ∀ state ∈ [initial .once, initial .destructiveSplit],
      ∃ strategy, arena.CompletesWithin 5 strategy state := by
  intro state member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact ⟨script [.reserve .three, .commit, .commit, .commit], arena.checkStrategy_iff.mp rfl⟩
  · exact ⟨script [.reserve .two, .commit, .commit, .reserve .one, .commit], arena.checkStrategy_iff.mp rfl⟩

private theorem destructive_denial_no_common (fuel : Nat) (strategy : Strategy Action View) :
    ¬ (arena.CompletesWithin fuel strategy (initial .once) ∧
      arena.CompletesWithin fuel strategy (initial .destructiveSplit)) := by
  apply arena.no_common_after_wait (left := initial .once) (right := initial .destructiveSplit)
    (wait := .wait) rfl (by decide) (by decide) (by decide) _ fuel strategy
  intro action notWaiting
  cases action with
  | wait => exact (notWaiting rfl).elim
  | commit => exact Or.inl (Or.inl rfl)
  | abandon =>
      let stopped : State := { initial .once with view := ⟨0, 0, .abandoned⟩ }
      exact Or.inl (Or.inr ⟨stopped, by decide, abandoned_hopeless (by decide) (by decide)⟩)
  | reserve size =>
      cases size with
      | one => exact Or.inl (Or.inr
          ⟨reserve (initial .once) 1, by decide, depleted_hopeless (by unfold Depleted; decide)⟩)
      | two => exact Or.inl (Or.inr
          ⟨reserve (initial .once) 2, by decide, depleted_hopeless (by unfold Depleted; decide)⟩)
      | three => exact Or.inr (Or.inr
          ⟨reserve (initial .destructiveSplit) 3, by decide, depleted_hopeless (by unfold Depleted; decide)⟩)

/-- Each fixed deterministic policy is individually feasible. Even allowing
different completion bounds, no single observation strategy wins both. -/
theorem destructive_denial_no_uniform :
    ¬ ∃ strategy, ∀ state ∈ [initial .once, initial .destructiveSplit],
      ∃ fuel, arena.CompletesWithin fuel strategy state := by
  rintro ⟨strategy, uniform⟩
  obtain ⟨leftBound, left⟩ := uniform (initial .once) (by simp)
  obtain ⟨rightBound, right⟩ := uniform (initial .destructiveSplit) (by simp)
  exact destructive_denial_no_common (max leftBound rightBound) strategy
    ⟨Arena.CompletesWithin.weaken arena left (Nat.le_max_left ..),
      Arena.CompletesWithin.weaken arena right (Nat.le_max_right ..)⟩

theorem never_suffix_hopeless : arena.Hopeless (suffix .never 0) := depleted_hopeless (by unfold Depleted; decide)

/-- From the public initial state, the first two legal requests are denied and
the third grants the requested backing. Neither denial changes the source cut. -/
theorem initial_two_denials_then_grant (firstSize secondSize grantSize : Size) :
    ∃ first second grant,
      arena.step (initial .retryTwice) (.reserve firstSize) = [first] ∧
      arena.observe first = ⟨0, 0, .denied⟩ ∧
      arena.step first (.reserve secondSize) = [second] ∧
      arena.observe second = ⟨0, 0, .denied⟩ ∧
      arena.step second (.reserve grantSize) = [grant] ∧
      arena.observe grant = ⟨0, grantSize.count, .granted⟩ := by
  let first := reserve (initial .retryTwice) firstSize.count
  let second := reserve first secondSize.count
  let grant := reserve second grantSize.count
  refine ⟨first, second, grant, ?_⟩
  cases firstSize <;> cases secondSize <;> cases grantSize <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem two_denials_then_grant (capture : Bool) :
    let before := suffix .retryTwice 2
    ∃ first second grant done,
      arena.step before (.reserve .one) = [first] ∧ first.view.answer = .denied ∧
      arena.step first (.reserve .one) = [second] ∧ second.view.answer = .denied ∧
      trace capture before = trace capture first ∧ trace capture first = trace capture second ∧
      arena.step second (.reserve .one) = [grant] ∧ grant.view.answer = .granted ∧
      arena.step grant .commit = [done] ∧ trace capture done = [capture, !capture, capture] ∧
      arena.CompletesWithin 4 (script [.reserve .one, .reserve .one, .reserve .one, .commit]) before := by
  let first := reserve (suffix .retryTwice 2) 1
  let second := reserve first 1
  let grant := reserve second 1
  exact ⟨first, second, grant, { grant with view := ⟨3, 0, .committed⟩ }, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, arena.checkStrategy_iff.mp rfl⟩

end ThreeWrites

namespace DependentReturn

inductive Route where
  | left | right
  deriving DecidableEq

inductive Contract where
  | hidden | disclosed | protectedRight
  deriving DecidableEq

inductive Action where
  | enter | reserve (route : Route) | redeem | wait | abandon
  deriving DecidableEq

structure Handoff where
  earlierFields : Bool × Bool
  currentAuthority : Nat
  deriving DecidableEq

def producerReturn (capture : Bool) (authority : Nat := 2) : Handoff := ⟨(capture, !capture), authority⟩

inductive Phase where
  | producer | body (handoff : Handoff) | blocked (handoff : Handoff) | finished (handoff : Handoff)
  | abandoned (handoff : Option Handoff)
  deriving DecidableEq

structure State where
  route : Route
  phase : Phase
  deriving DecidableEq

inductive View where
  | producer
  | actualReturn (handoff : Handoff) (hint : Option Route) (hasRight : Bool)
  | denied (handoff : Handoff)
  | finished (operand : Bool) (authorityUsed : Nat)
  | abandoned (handoff : Option Handoff)
  deriving DecidableEq

def initial (route : Route) : State := ⟨route, .producer⟩

def body (capture : Bool) (route : Route) (producerAuthority : Nat := 2) : State :=
  ⟨route, .body (producerReturn capture producerAuthority)⟩

def observe (contract : Contract) (state : State) : View :=
  match state.phase with
  | .producer => .producer
  | .body handoff => .actualReturn handoff (if contract = .disclosed then some state.route else none)
      (decide (contract = .protectedRight))
  | .blocked handoff => .denied handoff
  | .finished handoff => .finished handoff.earlierFields.1 handoff.currentAuthority
  | .abandoned handoff => .abandoned handoff

private def safe (expected : Handoff) (phase : Phase) : Bool :=
  match phase with
  | .producer | .abandoned none => true
  | .body handoff | .blocked handoff | .finished handoff | .abandoned (some handoff) =>
      decide (handoff = expected)

/-- Enter commits the two prefix writes. A successful suffix reservation or
redemption also commits the suffix in the same macro step. -/
def advance (contract : Contract) (capture : Bool) (state : State) (action : Action)
    (producerAuthority : Nat := 2) : Option State :=
  match state.phase, action with
  | .producer, .enter => some { state with phase := .body (producerReturn capture producerAuthority) }
  | .body handoff, .reserve route =>
      some { state with phase := if state.route = route then .finished handoff else .blocked handoff }
  | .body handoff, .redeem =>
      if contract = .protectedRight then some { state with phase := .finished handoff } else none
  | .producer, .abandon => some { state with phase := .abandoned none }
  | .body handoff, .abandon | .blocked handoff, .abandon =>
      some { state with phase := .abandoned (some handoff) }
  | .producer, .wait | .body _, .wait | .blocked _, .wait => some state
  | _, _ => none

def arena (contract : Contract) (capture : Bool) (producerAuthority : Nat := 2) : Arena State Action View where
  observe := observe contract
  safe := fun state => safe (producerReturn capture producerAuthority) state.phase
  returned := fun
    | .finished .. => true
    | _ => false
  step := fun state action => (advance contract capture state action producerAuthority).toList

def roots : List State := [initial .left, initial .right]

def returnedBelief (capture : Bool) (producerAuthority : Nat := 2) : List State :=
  [body capture .left producerAuthority, body capture .right producerAuthority]

def commonReturn (capture : Bool) : View := .actualReturn (producerReturn capture) none false

theorem hidden_exact_return (capture : Bool) :
    (arena .hidden capture).post roots .enter (commonReturn capture) = returnedBelief capture := by
  cases capture <;> rfl

private theorem abandoned_hopeless (capture : Bool) (route : Route) (handoff : Option Handoff) :
    (arena .hidden capture).Hopeless ⟨route, .abandoned handoff⟩ := by
  apply (arena .hidden capture).hopeless_of_unavailable (by change false ≠ true; decide)
  intro action
  cases action <;> rfl

private theorem blocked_hopeless (capture : Bool) (route : Route) (handoff : Handoff) :
    (arena .hidden capture).Hopeless ⟨route, .blocked handoff⟩ := by
  apply (arena .hidden capture).hopeless_of_closed (invariant := fun state =>
    state.phase = .blocked handoff ∨ state.phase = .abandoned (some handoff)) _ _ (Or.inl rfl)
  · intro state terminal
    change (arena .hidden capture).returned (observe .hidden state) ≠ true
    rcases terminal with blocked | abandoned
    · simp [arena, observe, blocked]
    · simp [arena, observe, abandoned]
  · intro state action after terminal edge
    change after ∈ (advance .hidden capture state action).toList at edge
    have actual := Option.mem_toList.mp edge
    rcases terminal with blocked | abandoned
    · cases action <;> simp [advance, blocked] at actual
      · subst after
        exact Or.inl blocked
      · subst after
        exact Or.inr rfl
    · cases action <;> simp [advance, abandoned] at actual

def chooseRoute (route : Route) : Strategy Action View := fun _ => some (.reserve route)

theorem hidden_body_pointwise (capture : Bool) (route : Route) :
    (arena .hidden capture).CompletesWithin 1 (chooseRoute route) (body capture route) := by
  cases capture <;> cases route <;> exact (arena _ _).checkStrategy_iff.mp rfl

private theorem hidden_body_no_common (capture : Bool) (fuel : Nat) (strategy : Strategy Action View) :
    ¬ ((arena .hidden capture).CompletesWithin fuel strategy (body capture .left) ∧
      (arena .hidden capture).CompletesWithin fuel strategy (body capture .right)) := by
  apply (arena .hidden capture).no_common_after_wait (left := body capture .left)
    (right := body capture .right) (wait := .wait) rfl (by change false ≠ true; decide)
    (List.Mem.head _) (List.Mem.head _) _ fuel strategy
  intro action notWaiting
  cases action with
  | wait => exact (notWaiting rfl).elim
  | enter | redeem => exact Or.inl (Or.inl rfl)
  | abandon => exact Or.inl (Or.inr ⟨_, List.Mem.head _, abandoned_hopeless _ _ _⟩)
  | reserve route =>
      cases route with
      | left => exact Or.inr (Or.inr ⟨_, List.Mem.head _, blocked_hopeless _ _ _⟩)
      | right => exact Or.inl (Or.inr ⟨_, List.Mem.head _, blocked_hopeless _ _ _⟩)

/-- The producer's actual common return retains both compatible worlds, even
though each world has a completing body in isolation. -/
theorem hidden_return_loses (capture : Bool) (fuel : Nat) :
    ¬ (arena .hidden capture).WinningWithin fuel (commonReturn capture)
      ((arena .hidden capture).post roots .enter (commonReturn capture)) := by
  rw [hidden_exact_return]
  intro win
  obtain ⟨_, strategy, every⟩ := Arena.WinningWithin.sound _ win
  exact hidden_body_no_common capture fuel strategy ⟨every _ (by simp [returnedBelief]),
    every _ (by simp [returnedBelief])⟩

/-- Recomputing the posterior detects a proposed controller that succeeds only
after dropping the still-compatible right world. -/
theorem omitted_world_rejected (capture : Bool) :
    (arena .hidden capture).checkBelief 1 (commonReturn capture) (chooseRoute .left) [body capture .left] = true ∧
    (arena .hidden capture).checkBelief 1 (commonReturn capture) (chooseRoute .left)
      ((arena .hidden capture).post roots .enter (commonReturn capture)) = false := by
  cases capture <;> exact ⟨rfl, rfl⟩

def repair : Strategy Action View
  | [] => some .enter
  | [(_, .actualReturn _ _ true)] => some .redeem
  | [(_, .actualReturn _ (some route) false)] => some (.reserve route)
  | _ => none

theorem disclosed_return_wins (capture : Bool) :
    (arena .disclosed capture).checkBelief 2 .producer repair roots = true := by
  cases capture <;> rfl

theorem protected_return_wins (capture : Bool) (producerAuthority : Nat := 2) :
    (arena .protectedRight capture producerAuthority).WinningWithin 2 .producer roots := by
  apply (arena .protectedRight capture producerAuthority).checkBelief_sound (strategy := repair)
  simp [Arena.checkBelief, Arena.checkStrategy, arena, roots, initial, safe, advance, observe,
    repair, Strategy.after]

theorem protected_keeps_both_worlds (capture : Bool) (producerAuthority : Nat := 2) :
    (arena .protectedRight capture producerAuthority).post roots .enter
        (.actualReturn (producerReturn capture producerAuthority) none true) =
      returnedBelief capture producerAuthority := by
  let answer : View := .actualReturn (producerReturn capture producerAuthority) none true
  change (returnedBelief capture producerAuthority).filter
    (fun state => decide (observe .protectedRight state = answer)) = returnedBelief capture producerAuthority
  have included (route : Route) :
      decide (observe .protectedRight (body capture route producerAuthority) = answer) = true :=
    decide_eq_true rfl
  simp only [returnedBelief, List.filter_cons, included, if_true, List.filter_nil]

/-- Open body-cut transition law. Safety from `roots` separately checks that the
saved handoff is the configured producer's actual return. -/
theorem protected_uses_actual_return (capture : Bool) (route : Route) (handoff : Handoff)
    (producerAuthority : Nat := 2) :
    let game := arena .protectedRight capture producerAuthority
    let finish : State := ⟨route, .finished handoff⟩
    game.step ⟨route, .body handoff⟩ .redeem = [finish] ∧
      game.observe finish = .finished handoff.earlierFields.1 handoff.currentAuthority :=
  ⟨rfl, rfl⟩

private theorem disclosed_reserve_uses_actual_return (capture : Bool) (route : Route) (handoff : Handoff)
    (producerAuthority : Nat) :
    let game := arena .disclosed capture producerAuthority
    let finish : State := ⟨route, .finished handoff⟩
    game.step ⟨route, .body handoff⟩ (.reserve route) = [finish] ∧
      game.observe finish = .finished handoff.earlierFields.1 handoff.currentAuthority := by
  cases route <;> exact ⟨rfl, rfl⟩

/-- The same producer configuration serves two open-cut probes. They share the
selected operand, while the other saved field and the current authority differ. -/
example :
    let protectedGame := arena .protectedRight true 31
    let disclosedGame := arena .disclosed true 31
    let first : Handoff := ⟨(false, false), 7⟩
    let second : Handoff := ⟨(false, true), 11⟩
    (protectedGame.step ⟨.left, .body first⟩ .redeem = [⟨.left, .finished first⟩] ∧
      protectedGame.observe ⟨.left, .finished first⟩ = .finished false 7) ∧
    (disclosedGame.step ⟨.right, .body second⟩ (.reserve .right) = [⟨.right, .finished second⟩] ∧
      disclosedGame.observe ⟨.right, .finished second⟩ = .finished false 11) :=
  ⟨protected_uses_actual_return true .left ⟨(false, false), 7⟩ 31,
    disclosed_reserve_uses_actual_return true .right ⟨(false, true), 11⟩ 31⟩

end DependentReturn
end Minerva.Experiments.FutureEvidence.GateReservationGame

/-- info: 'Minerva.Experiments.FutureEvidence.GateReservationGame.ThreeWrites.prefix_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateReservationGame.ThreeWrites.prefix_preserved

/-- info: 'Minerva.Experiments.FutureEvidence.GateReservationGame.ThreeWrites.harmless_denial_uniform' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateReservationGame.ThreeWrites.harmless_denial_uniform

/-- info: 'Minerva.Experiments.FutureEvidence.GateReservationGame.ThreeWrites.harmless_denial_belief' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateReservationGame.ThreeWrites.harmless_denial_belief

/-- info: 'Minerva.Experiments.FutureEvidence.GateReservationGame.ThreeWrites.mixed_returned_pending_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateReservationGame.ThreeWrites.mixed_returned_pending_rejected

/-- info: 'Minerva.Experiments.FutureEvidence.GateReservationGame.ThreeWrites.mixed_pending_pending_rejected' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateReservationGame.ThreeWrites.mixed_pending_pending_rejected

/-- info: 'Minerva.Experiments.FutureEvidence.GateReservationGame.ThreeWrites.destructive_denial_pointwise' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateReservationGame.ThreeWrites.destructive_denial_pointwise

/-- info: 'Minerva.Experiments.FutureEvidence.GateReservationGame.ThreeWrites.destructive_denial_no_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateReservationGame.ThreeWrites.destructive_denial_no_uniform

/-- info: 'Minerva.Experiments.FutureEvidence.GateReservationGame.ThreeWrites.never_suffix_hopeless' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateReservationGame.ThreeWrites.never_suffix_hopeless

/-- info: 'Minerva.Experiments.FutureEvidence.GateReservationGame.ThreeWrites.initial_two_denials_then_grant' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateReservationGame.ThreeWrites.initial_two_denials_then_grant

/-- info: 'Minerva.Experiments.FutureEvidence.GateReservationGame.ThreeWrites.two_denials_then_grant' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateReservationGame.ThreeWrites.two_denials_then_grant

/-- info: 'Minerva.Experiments.FutureEvidence.GateReservationGame.DependentReturn.hidden_exact_return' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateReservationGame.DependentReturn.hidden_exact_return

/-- info: 'Minerva.Experiments.FutureEvidence.GateReservationGame.DependentReturn.hidden_body_pointwise' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateReservationGame.DependentReturn.hidden_body_pointwise

/-- info: 'Minerva.Experiments.FutureEvidence.GateReservationGame.DependentReturn.hidden_return_loses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateReservationGame.DependentReturn.hidden_return_loses

/-- info: 'Minerva.Experiments.FutureEvidence.GateReservationGame.DependentReturn.omitted_world_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateReservationGame.DependentReturn.omitted_world_rejected

/-- info: 'Minerva.Experiments.FutureEvidence.GateReservationGame.DependentReturn.disclosed_return_wins' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateReservationGame.DependentReturn.disclosed_return_wins

/-- info: 'Minerva.Experiments.FutureEvidence.GateReservationGame.DependentReturn.protected_return_wins' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateReservationGame.DependentReturn.protected_return_wins

/-- info: 'Minerva.Experiments.FutureEvidence.GateReservationGame.DependentReturn.protected_keeps_both_worlds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateReservationGame.DependentReturn.protected_keeps_both_worlds

/-- info: 'Minerva.Experiments.FutureEvidence.GateReservationGame.DependentReturn.protected_uses_actual_return' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateReservationGame.DependentReturn.protected_uses_actual_return
