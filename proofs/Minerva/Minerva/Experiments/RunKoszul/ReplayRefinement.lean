import Minerva.Experiments.RunKoszul.EndingCells

/-!
# Projecting and lifting declared exchanges

An exchange is checked at the concrete cut reached by its current prefix.
Step projection and the two exchange directions are separate obligations.
-/

namespace Minerva.Experiments.RunKoszul.EndingCells.ReplayRefinement

universe u v w

variable {Concrete : Type u} {Abstract : Type v} {Event : Type w}
variable {native : Automaton Concrete Event} {model : Automaton Abstract Event}
variable {project : Concrete → Abstract} {origin : Concrete}

def ProjectsSteps (native : Automaton Concrete Event) (model : Automaton Abstract Event)
    (project : Concrete → Abstract) : Prop :=
  ∀ ⦃cut event next⦄, native.step cut event = some next →
    model.step (project cut) event = some (project next)

def ProjectsSquares (native : Automaton Concrete Event) (model : Automaton Abstract Event)
    (project : Concrete → Abstract) (origin : Concrete) : Prop :=
  ∀ (head : Run native origin) ⦃left right⦄, native.declared head.target left right →
    model.declared (project head.target) left right

def LiftsSquares (native : Automaton Concrete Event) (model : Automaton Abstract Event)
    (project : Concrete → Abstract) (origin : Concrete) : Prop :=
  ∀ (head : Run native origin) ⦃left right⦄, model.declared (project head.target) left right →
    native.declared head.target left right

theorem ProjectsSteps.execute (steps : ProjectsSteps native model project) {start finish : Concrete}
    {word : List Event} (ran : native.execute start word = some finish) :
    model.execute (project start) word = some (project finish) := by
  induction word generalizing start with
  | nil => simpa [Automaton.execute] using congrArg (Option.map project) ran
  | cons event tail ih =>
    cases step : native.step start event with
    | none => simp [Automaton.execute, step] at ran
    | some next =>
      have rest : native.execute next tail = some finish := by
        simpa [Automaton.execute, step] using ran
      simpa [Automaton.execute, steps step] using ih rest

def projectRun (steps : ProjectsSteps native model project) (run : Run native origin) :
    Run model (project origin) := ⟨run.word, project run.target, steps.execute run.executed⟩

theorem projectFlip (steps : ProjectsSteps native model project)
    (squares : ProjectsSquares native model project origin)
    {left right : Run native origin} (flip : Flip native origin left right) :
    Flip model (project origin) (projectRun steps left) (projectRun steps right) := by
  cases flip with
  | swap head a b tail declared leftWord rightWord =>
    exact .swap (projectRun steps head) a b tail (squares head declared) leftWord rightWord

theorem projectFlips (steps : ProjectsSteps native model project)
    (squares : ProjectsSquares native model project origin)
    {left right : Run native origin} (route : Flips native origin left right) :
    Flips model (project origin) (projectRun steps left) (projectRun steps right) := by
  induction route with
  | refl => exact .refl
  | tail _ last ih => exact .tail ih (projectFlip steps squares last)

private theorem execute_pair_tail {cut top : Concrete} {a b : Event} (tail : List Event)
    (pair : (native.step cut a >>= fun next => native.step next b) = some top) :
    native.execute cut (a :: b :: tail) = native.execute top tail := by
  cases first : native.step cut a with
  | none => simp [first] at pair
  | some middle =>
    have second : native.step middle b = some top := by simpa [first] using pair
    simp [Automaton.execute, first, second]

private theorem liftFlip (steps : ProjectsSteps native model project)
    (squares : LiftsSquares native model project origin) {left : Run native origin}
    {right : Run model (project origin)}
    (flip : Flip model (project origin) (projectRun steps left) right) :
    ∃ result : Run native origin, Flip native origin left result ∧ projectRun steps result = right := by
  cases flip with
  | swap head a b tail declared leftWord rightWord =>
    change left.word = head.word ++ a :: b :: tail at leftWord
    have ran := left.executed
    rw [leftWord, execute_append] at ran
    cases reached : native.execute origin head.word with
    | none => simp [reached] at ran
    | some cut =>
      let before : Run native origin := ⟨head.word, cut, reached⟩
      have prefixEq : projectRun steps before = head := Run.eq_of_word rfl
      have available : native.declared cut a b := by
        apply squares before
        rw [← prefixEq] at declared
        exact declared
      obtain ⟨top, ab, ba⟩ := native.square available
      have suffix : native.execute top tail = some left.target := by
        simpa [reached, execute_pair_tail tail ab] using ran
      let result : Run native origin := ⟨head.word ++ b :: a :: tail, left.target, by
        simpa [execute_append, reached, execute_pair_tail tail ba] using suffix⟩
      exact ⟨result, .swap before a b tail available leftWord rfl,
        Run.eq_of_word rightWord.symm⟩

/-- Lift each swap while retaining the concrete continuation of the previous swap. -/
theorem liftFlips (steps : ProjectsSteps native model project)
    (squares : LiftsSquares native model project origin) {left : Run native origin}
    {right : Run model (project origin)}
    (route : Flips model (project origin) (projectRun steps left) right) :
    ∃ result : Run native origin, Flips native origin left result ∧ projectRun steps result = right := by
  induction route with
  | refl => exact ⟨left, .refl, rfl⟩
  | tail _ last ih =>
    obtain ⟨middle, first, rfl⟩ := ih
    obtain ⟨result, one, done⟩ := liftFlip steps squares last
    exact ⟨result, .tail first one, done⟩

theorem flips_iff (steps : ProjectsSteps native model project)
    (projection : ProjectsSquares native model project origin)
    (lifting : LiftsSquares native model project origin) (left right : Run native origin) :
    Flips native origin left right ↔
      Flips model (project origin) (projectRun steps left) (projectRun steps right) := by
  refine ⟨projectFlips steps projection, fun route => ?_⟩
  obtain ⟨result, concreteRoute, same⟩ := liftFlips steps lifting route
  have eq : result = right := Run.eq_of_word (congrArg (fun run : Run model (project origin) => run.word) same)
  exact eq ▸ concreteRoute

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.ReplayRefinement.ProjectsSteps.execute' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ProjectsSteps.execute

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.ReplayRefinement.projectFlip' depends on axioms: [propext] -/
#guard_msgs in
#print axioms projectFlip

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.ReplayRefinement.projectFlips' depends on axioms: [propext] -/
#guard_msgs in
#print axioms projectFlips

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.ReplayRefinement.liftFlips' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms liftFlips

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.ReplayRefinement.flips_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms flips_iff

end Minerva.Experiments.RunKoszul.EndingCells.ReplayRefinement
