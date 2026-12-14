import Std

/-! A finite-horizon completion criterion for observation-based controllers.
An arena lists every possible result of each enabled action. A controller sees
only its chronological history of issued actions and public answers. -/

namespace Minerva.Transition.ObservationGame

universe u v w

abbrev History (Action : Type v) (Observation : Type w) := List (Action × Observation)

abbrev Strategy (Action : Type v) (Observation : Type w) := History Action Observation → Option Action

namespace Strategy

variable {Action : Type v} {Observation : Type w}

def after (strategy : Strategy Action Observation) (action : Action) (answer : Observation) :
    Strategy Action Observation :=
  fun history => strategy ((action, answer) :: history)

def branch (action : Action) (next : Observation → Strategy Action Observation) :
    Strategy Action Observation
  | [] => some action
  | (_, answer) :: history => next answer history

end Strategy

structure Arena (State : Type u) (Action : Type v) (Observation : Type w) where
  observe : State → Observation
  safe : State → Bool
  returned : Observation → Bool
  /-- An empty result list means that the action is unavailable at this state. -/
  step : State → Action → List State

namespace Arena

variable {State : Type u} {Action : Type v} {Observation : Type w}
variable (game : Arena State Action Observation)

def Observes (belief : List State) (answer : Observation) : Prop :=
  ∀ state ∈ belief, game.observe state = answer

def Safe (belief : List State) : Prop := ∀ state ∈ belief, game.safe state = true

def Enabled (belief : List State) (action : Action) : Prop :=
  ∀ state ∈ belief, game.step state action ≠ []

def post [DecidableEq Observation] (belief : List State) (action : Action) (answer : Observation) :
    List State :=
  (belief.flatMap fun state => game.step state action).filter fun next => decide (game.observe next = answer)

@[simp] theorem mem_post [DecidableEq Observation] {belief : List State} {action : Action}
    {answer : Observation} {next : State} :
    next ∈ game.post belief action answer ↔
      (∃ state ∈ belief, next ∈ game.step state action) ∧ game.observe next = answer := by
  simp [post]

theorem observes_post [DecidableEq Observation] (belief : List State) (action : Action)
    (answer : Observation) : game.Observes (game.post belief action answer) answer :=
  fun _ member => (game.mem_post.mp member).2

/-- Every response to the issued action must continue to a safe public return.
History is local to this decision; `Strategy.after` retains the earlier action and answer. -/
inductive CompletesWithin : Nat → Strategy Action Observation → State → Prop where
  | done {fuel strategy state} (safe : game.safe state = true)
      (returned : game.returned (game.observe state) = true) :
      CompletesWithin fuel strategy state
  | step {fuel strategy state action} (safe : game.safe state = true)
      (choice : strategy [] = some action) (enabled : game.step state action ≠ [])
      (next : ∀ after ∈ game.step state action,
        CompletesWithin fuel (strategy.after action (game.observe after)) after) :
      CompletesWithin (fuel + 1) strategy state

theorem CompletesWithin.safe {fuel : Nat} {strategy : Strategy Action Observation} {state : State}
    (win : game.CompletesWithin fuel strategy state) : game.safe state = true := by
  cases win with
  | done safe => exact safe
  | step safe => exact safe

theorem CompletesWithin.zero {strategy : Strategy Action Observation} {state : State}
    (win : game.CompletesWithin 0 strategy state) : game.returned (game.observe state) = true := by
  cases win with
  | done _ returned => exact returned

theorem CompletesWithin.move {fuel : Nat} {strategy : Strategy Action Observation} {state : State}
    (pending : game.returned (game.observe state) ≠ true)
    (win : game.CompletesWithin (fuel + 1) strategy state) :
    ∃ action, strategy [] = some action ∧ game.step state action ≠ [] ∧
      ∀ after ∈ game.step state action,
        game.CompletesWithin fuel (strategy.after action (game.observe after)) after := by
  cases win with
  | done _ returned => exact (pending returned).elim
  | step _ choice enabled next => exact ⟨_, choice, enabled, next⟩

theorem CompletesWithin.weaken {fuel more : Nat} {strategy : Strategy Action Observation}
    {state : State} (win : game.CompletesWithin fuel strategy state) (enough : fuel ≤ more) :
    game.CompletesWithin more strategy state := by
  induction win generalizing more with
  | done safe returned => exact .done safe returned
  | step safe choice enabled next ih =>
      cases more with
      | zero => simp at enough
      | succ more =>
          exact .step safe choice enabled fun after member =>
            ih after member (Nat.le_of_succ_le_succ enough)

/-- Check the supplied controller against every response, using the same public
history after observationally indistinguishable responses. -/
def checkStrategy : Nat → Strategy Action Observation → State → Bool
  | 0, _, state => game.safe state && game.returned (game.observe state)
  | fuel + 1, strategy, state =>
      game.safe state && (game.returned (game.observe state) ||
        match strategy [] with
        | none => false
        | some action =>
            let responses := game.step state action
            !responses.isEmpty && responses.all fun next =>
              checkStrategy fuel (strategy.after action (game.observe next)) next)

theorem checkStrategy_iff {fuel : Nat} {strategy : Strategy Action Observation} {state : State} :
    game.checkStrategy fuel strategy state = true ↔ game.CompletesWithin fuel strategy state := by
  induction fuel generalizing state strategy with
  | zero =>
      constructor
      · intro passes
        obtain ⟨safe, returned⟩ := Bool.and_eq_true_iff.mp passes
        exact .done safe returned
      · intro win
        exact Bool.and_eq_true_iff.mpr ⟨win.safe, win.zero⟩
  | succ fuel ih =>
      constructor
      · intro passes
        simp only [checkStrategy, Bool.and_eq_true, Bool.or_eq_true] at passes
        obtain ⟨safe, returned | dispatched⟩ := passes
        · exact .done safe returned
        · cases chosen : strategy [] with
          | none => simp [chosen] at dispatched
          | some action =>
              simp [chosen, List.all_eq_true] at dispatched
              exact .step safe chosen dispatched.1 fun after member => ih.mp (dispatched.2 after member)
      · intro win
        cases win with
        | done safe returned => simp [checkStrategy, safe, returned]
        | step safe chosen enabled next =>
            have successors : ∀ after ∈ game.step state _,
                game.checkStrategy fuel (strategy.after _ (game.observe after)) after = true :=
              fun after member => ih.mpr (next after member)
            simpa [checkStrategy, safe, chosen, enabled, List.all_eq_true] using
              (Or.inr successors : game.returned (game.observe state) = true ∨ _)

/-- Check one rooted controller for one current public answer. Every concrete
state must be compatible with that answer before its continuation is checked. -/
def checkBelief [DecidableEq Observation] (fuel : Nat) (answer : Observation)
    (strategy : Strategy Action Observation) (belief : List State) : Bool :=
  !belief.isEmpty && belief.all fun state =>
    decide (game.observe state = answer) && game.checkStrategy fuel strategy state

theorem checkBelief_iff [DecidableEq Observation] {fuel : Nat} {answer : Observation}
    {strategy : Strategy Action Observation} {belief : List State} :
    game.checkBelief fuel answer strategy belief = true ↔
      belief ≠ [] ∧ game.Observes belief answer ∧
        ∀ state ∈ belief, game.CompletesWithin fuel strategy state := by
  simp [checkBelief, Observes, List.all_eq_true, game.checkStrategy_iff, forall_and]

/-- Backward recursion on exact public successor beliefs. Each node is a
nonempty belief at one observed answer, and each action is available throughout
that belief. Each child is indexed by the answer that defines its exact post. -/
inductive WinningWithin [DecidableEq Observation] : Nat → Observation → List State → Prop where
  | done {fuel answer belief} (nonempty : belief ≠ []) (observes : game.Observes belief answer)
      (safe : game.Safe belief) (returned : game.returned answer = true) : WinningWithin fuel answer belief
  | step {fuel answer belief action} (nonempty : belief ≠ []) (observes : game.Observes belief answer)
      (safe : game.Safe belief) (pending : game.returned answer ≠ true) (enabled : game.Enabled belief action)
      (next : ∀ nextAnswer, game.post belief action nextAnswer ≠ [] →
        WinningWithin fuel nextAnswer (game.post belief action nextAnswer)) :
      WinningWithin (fuel + 1) answer belief

theorem WinningWithin.observes [DecidableEq Observation] {fuel : Nat} {answer : Observation}
    {belief : List State} (win : game.WinningWithin fuel answer belief) : game.Observes belief answer := by
  cases win with
  | done _ observes => exact observes
  | step _ observes => exact observes

theorem WinningWithin.sound [DecidableEq Observation] {fuel : Nat} {answer : Observation} {belief : List State}
    (win : game.WinningWithin fuel answer belief) :
    belief ≠ [] ∧ ∃ strategy, ∀ state ∈ belief, game.CompletesWithin fuel strategy state := by
  classical
  induction win with
  | done nonempty observes safe returned =>
      exact ⟨nonempty, fun _ => none, fun state member =>
        .done (safe state member) (by rwa [observes state member])⟩
  | @step fuel answer belief action nonempty observes safe pending enabled next ih =>
      let continuation (answer : Observation) : Strategy Action Observation :=
        if possible : game.post belief action answer ≠ [] then
          Classical.choose (ih answer possible).2
        else fun _ => none
      refine ⟨nonempty, Strategy.branch action continuation, fun state member =>
        .step (safe state member) rfl (enabled state member) ?_⟩
      intro after edge
      have compatible : after ∈ game.post belief action (game.observe after) :=
        game.mem_post.mpr ⟨⟨state, member, edge⟩, rfl⟩
      have possible : game.post belief action (game.observe after) ≠ [] :=
        List.ne_nil_of_mem compatible
      change game.CompletesWithin fuel (continuation (game.observe after)) after
      simpa [continuation, possible] using Classical.choose_spec (ih _ possible).2 after compatible

theorem WinningWithin.complete [DecidableEq Observation] {fuel : Nat} {belief : List State}
    {answer : Observation} {strategy : Strategy Action Observation} (observes : game.Observes belief answer)
    (nonempty : belief ≠ []) (win : ∀ state ∈ belief, game.CompletesWithin fuel strategy state) :
    game.WinningWithin fuel answer belief := by
  induction fuel generalizing belief answer strategy with
  | zero =>
      obtain ⟨first, firstMem⟩ := List.exists_mem_of_ne_nil _ nonempty
      exact .done nonempty observes (fun state member => (win state member).safe) (by
        simpa only [observes first firstMem] using (win first firstMem).zero)
  | succ fuel ih =>
      have safe : game.Safe belief := fun state member => (win state member).safe
      by_cases returned : game.returned answer = true
      · exact .done nonempty observes safe returned
      · have pending (state : State) (member : state ∈ belief) :
            game.returned (game.observe state) ≠ true := by rwa [observes state member]
        obtain ⟨first, firstMem⟩ := List.exists_mem_of_ne_nil _ nonempty
        obtain ⟨action, chosen, _, _⟩ := CompletesWithin.move game (pending first firstMem) (win first firstMem)
        have move (state : State) (member : state ∈ belief) : game.step state action ≠ [] ∧
            ∀ after ∈ game.step state action,
              game.CompletesWithin fuel (strategy.after action (game.observe after)) after := by
          obtain ⟨other, otherChosen, enabled, next⟩ := CompletesWithin.move game (pending state member) (win state member)
          have same : other = action := Option.some.inj (otherChosen.symm.trans chosen)
          subst other
          exact ⟨enabled, next⟩
        refine .step nonempty observes safe returned (fun state member => (move state member).1) ?_
        intro nextAnswer possible
        apply ih (game.observes_post belief action nextAnswer) possible (strategy := strategy.after action nextAnswer)
        intro after compatible
        obtain ⟨⟨state, member, edge⟩, observed⟩ := game.mem_post.mp compatible
        simpa only [observed] using (move state member).2 after edge

/-- One strategy must work for all actual states, and responds to all possible
results. The arena need only enumerate each action's outcomes. -/
theorem winningWithin_iff [DecidableEq Observation] {fuel : Nat} {answer : Observation} {belief : List State} :
    game.WinningWithin fuel answer belief ↔
      belief ≠ [] ∧ game.Observes belief answer ∧
        ∃ strategy, ∀ state ∈ belief, game.CompletesWithin fuel strategy state := by
  constructor
  · intro win
    obtain ⟨nonempty, strategy⟩ := win.sound
    exact ⟨nonempty, win.observes, strategy⟩
  · rintro ⟨nonempty, observes, _, win⟩
    exact WinningWithin.complete game observes nonempty win

theorem checkBelief_sound [DecidableEq Observation] {fuel : Nat} {answer : Observation}
    {strategy : Strategy Action Observation} {belief : List State}
    (passes : game.checkBelief fuel answer strategy belief = true) : game.WinningWithin fuel answer belief := by
  obtain ⟨nonempty, observes, wins⟩ := game.checkBelief_iff.mp passes
  exact WinningWithin.complete game observes nonempty wins

theorem exists_checkBelief_iff [DecidableEq Observation] {fuel : Nat} {answer : Observation}
    {belief : List State} :
    (∃ strategy, game.checkBelief fuel answer strategy belief = true) ↔ game.WinningWithin fuel answer belief := by
  constructor
  · rintro ⟨_, passes⟩
    exact game.checkBelief_sound passes
  · intro winning
    obtain ⟨nonempty, strategy, wins⟩ := winning.sound
    exact ⟨strategy, game.checkBelief_iff.mpr ⟨nonempty, winning.observes, wins⟩⟩

/-- Refutes all bounds and all continuation strategies from this state. -/
def Hopeless (state : State) : Prop :=
  ∀ (fuel : Nat) (strategy : Strategy Action Observation), ¬ game.CompletesWithin fuel strategy state

theorem hopeless_of_closed {invariant : State → Prop}
    (pending : ∀ state, invariant state → game.returned (game.observe state) ≠ true)
    (closed : ∀ {state action next}, invariant state → next ∈ game.step state action → invariant next)
    {state : State} (inside : invariant state) : game.Hopeless state := by
  intro fuel strategy win
  induction fuel generalizing state strategy with
  | zero => exact pending state inside win.zero
  | succ fuel ih =>
      obtain ⟨action, _, enabled, next⟩ := CompletesWithin.move game (pending state inside) win
      obtain ⟨after, edge⟩ := List.exists_mem_of_ne_nil _ enabled
      exact ih (closed inside edge) _ (next after edge)

theorem hopeless_of_unavailable {state : State}
    (pending : game.returned (game.observe state) ≠ true)
    (unavailable : ∀ action, game.step state action = []) : game.Hopeless state := by
  apply game.hopeless_of_closed (invariant := fun candidate => candidate = state) _ _ rfl
  · rintro _ rfl
    exact pending
  · rintro _ action _ rfl edge
    simp [unavailable action] at edge

/-- The action either cannot be issued or has a permitted successor from which
no strategy can complete. -/
def LosingMove (state : State) (action : Action) : Prop :=
  game.step state action = [] ∨ ∃ next ∈ game.step state action, game.Hopeless next

/-- Waiting can leave both worlds compatible forever. Every other common choice
loses in at least one world, even with an arbitrary continuation strategy. -/
theorem no_common_after_wait {left right : State} {wait : Action}
    (same : game.observe left = game.observe right)
    (pending : game.returned (game.observe left) ≠ true)
    (leftWait : left ∈ game.step left wait) (rightWait : right ∈ game.step right wait)
    (loses : ∀ action, action ≠ wait → game.LosingMove left action ∨ game.LosingMove right action)
    (fuel : Nat) (strategy : Strategy Action Observation) :
    ¬ (game.CompletesWithin fuel strategy left ∧ game.CompletesWithin fuel strategy right) := by
  intro ⟨leftWin, rightWin⟩
  induction fuel generalizing strategy with
  | zero => exact pending leftWin.zero
  | succ fuel ih =>
      have rightPending : game.returned (game.observe right) ≠ true := by simpa only [← same] using pending
      obtain ⟨action, chosen, leftEnabled, leftNext⟩ := CompletesWithin.move game pending leftWin
      obtain ⟨other, otherChosen, rightEnabled, rightNext⟩ := CompletesWithin.move game rightPending rightWin
      have agreed : other = action := Option.some.inj (otherChosen.symm.trans chosen)
      subst other
      by_cases waiting : action = wait
      · subst action
        exact ih _ (leftNext left leftWait) (by simpa only [← same] using rightNext right rightWait)
      · have impossible (state : State) (lost : game.LosingMove state action)
            (enabled : game.step state action ≠ [])
            (next : ∀ after ∈ game.step state action,
              game.CompletesWithin fuel (strategy.after action (game.observe after)) after) : False := by
          rcases lost with absent | ⟨after, edge, hopeless⟩
          · exact enabled absent
          · exact hopeless fuel _ (next after edge)
        rcases loses action waiting with lost | lost
        · exact impossible left lost leftEnabled leftNext
        · exact impossible right lost rightEnabled rightNext

end Arena
end Minerva.Transition.ObservationGame

/-- info: 'Minerva.Transition.ObservationGame.Arena.mem_post' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationGame.Arena.mem_post

/-- info: 'Minerva.Transition.ObservationGame.Arena.observes_post' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationGame.Arena.observes_post

/-- info: 'Minerva.Transition.ObservationGame.Arena.CompletesWithin.safe' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationGame.Arena.CompletesWithin.safe

/-- info: 'Minerva.Transition.ObservationGame.Arena.CompletesWithin.zero' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationGame.Arena.CompletesWithin.zero

/-- info: 'Minerva.Transition.ObservationGame.Arena.CompletesWithin.move' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationGame.Arena.CompletesWithin.move

/-- info: 'Minerva.Transition.ObservationGame.Arena.CompletesWithin.weaken' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationGame.Arena.CompletesWithin.weaken

/-- info: 'Minerva.Transition.ObservationGame.Arena.checkStrategy_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationGame.Arena.checkStrategy_iff

/-- info: 'Minerva.Transition.ObservationGame.Arena.checkBelief_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationGame.Arena.checkBelief_iff

/-- info: 'Minerva.Transition.ObservationGame.Arena.WinningWithin.observes' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationGame.Arena.WinningWithin.observes

/-- info: 'Minerva.Transition.ObservationGame.Arena.WinningWithin.sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationGame.Arena.WinningWithin.sound

/-- info: 'Minerva.Transition.ObservationGame.Arena.WinningWithin.complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationGame.Arena.WinningWithin.complete

/-- info: 'Minerva.Transition.ObservationGame.Arena.winningWithin_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationGame.Arena.winningWithin_iff

/-- info: 'Minerva.Transition.ObservationGame.Arena.checkBelief_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationGame.Arena.checkBelief_sound

/-- info: 'Minerva.Transition.ObservationGame.Arena.exists_checkBelief_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationGame.Arena.exists_checkBelief_iff

/-- info: 'Minerva.Transition.ObservationGame.Arena.hopeless_of_closed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationGame.Arena.hopeless_of_closed

/-- info: 'Minerva.Transition.ObservationGame.Arena.hopeless_of_unavailable' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationGame.Arena.hopeless_of_unavailable

/-- info: 'Minerva.Transition.ObservationGame.Arena.no_common_after_wait' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationGame.Arena.no_common_after_wait
