import Minerva.Experiments.RunKoszul.TerminalSweep
import Minerva.Experiments.RunKoszul.EndingCellsExamples

/-!
# Failure boundaries for direct terminal sweeps

A declaration can be missing at a reached state even when the inverse law
holds at the source. Conversely, executable erasure and equal endpoints can
coexist with a missing declaration in a fully admitted automaton.
-/

namespace Minerva.Experiments.RunKoszul.EndingCells.TerminalSweepExamples

namespace SourceOnly

open Examples (Layer Event layered)
open Examples.Layer Examples.Event

/-- Introduce an entry state into the layered example. Only the first `a`
leaves that state. Subsequent steps use the original partial table. -/
private def advance : Option Layer → Event → Option (Option Layer)
  | none, a => some (some zero)
  | none, _ => none
  | some layer, event => ((layered false).step layer event).map some

private def declares : Option Layer → Event → Event → Prop
  | none, _, _ => False
  | some layer, x, y => (layered false).declared layer x y

private theorem lift_square_side {layer target : Layer} {x y : Event}
    (side : ((layered false).step layer x >>= fun next => (layered false).step next y) =
      some target) :
    (advance (some layer) x >>= fun next => advance next y) = some (some target) := by
  cases step : (layered false).step layer x with
  | none => simp [step] at side
  | some next => simpa [advance, step] using congrArg (Option.map some) side

def automaton : Automaton (Option Layer) Event where
  step := advance
  declared := declares
  symmetric := by
    intro state x y h
    cases state with
    | none => exact h
    | some layer => exact (layered false).symmetric (state := layer) h
  irreflexive := by
    intro state event h
    cases state with
    | none => exact h
    | some layer => exact (layered false).irreflexive layer event h
  square := by
    intro state x y h
    cases state with
    | none => exact h.elim
    | some layer =>
      obtain ⟨target, left, right⟩ := (layered false).square (state := layer) h
      exact ⟨some target, lift_square_side left, lift_square_side right⟩

instance (state : Option Layer) (x y : Event) : Decidable (automaton.declared state x y) := by
  cases state with
  | none =>
    change Decidable False
    infer_instance
  | some layer =>
    change Decidable (x ≠ y ∧ (layer = one ∨ layer = zero ∧ (false = true ∨ x = a ∨ y = a)))
    infer_instance

private def entry : Run automaton none := Run.empty automaton none
private def entered : Run automaton none := entry.snoc a (some zero) rfl
private def afterAC : Run automaton none := entered.snoc c (some one) rfl
private def afterAA : Run automaton none := entered.snoc a (some one) rfl
private def aabc : Run automaton none := ⟨[a, a, b, c], some three, rfl⟩
private def aacb : Run automaton none := ⟨[a, a, c, b], some three, rfl⟩
private def acab : Run automaton none := ⟨[a, c, a, b], some three, rfl⟩

def seed : Run automaton none := ⟨[a, c, b, a], some three, rfl⟩

private theorem seed_flips_to_c : Flips automaton none seed aabc := by
  have first : Flip automaton none seed acab :=
    .swap afterAC b a [] (by decide) rfl rfl
  have second : Flip automaton none acab aacb :=
    .swap entered c a [b] (by decide) rfl rfl
  have third : Flip automaton none aacb aabc :=
    .swap afterAA c b [] (by decide) rfl rfl
  exact .tail (.tail (.single first) second) third

/-- With admission checked only at the source, a blocked sweep can reject an
endable occurrence. The obstruction is reached by the initial `a`. -/
theorem source_inverse_insufficient :
    InverseCubeAt automaton none ∧
    ¬ InverseCube automaton none ∧
    seed.word = entered.word ++ c :: [b, a] ∧
    terminalSweep automaton c entered.target [b, a] = none ∧
    OccurrenceEndable seed c 0 := by
  refine ⟨fun _ _ _ upper => upper.1.elim, ?_, rfl, by decide, ?_⟩
  · intro inverse
    have upper : UpperHalf automaton entered.target a b c :=
      ⟨by decide, ⟨some one, rfl, by decide⟩, ⟨some one, rfl, by decide⟩⟩
    have lower := inverse entered a b c upper
    exact (by decide : ¬ automaton.declared entered.target b c) lower.2.1
  · exact ⟨⟨[a, a, b], some two, rfl⟩, aabc, rfl, seed_flips_to_c, rfl⟩

end SourceOnly

namespace Repeated

inductive State where
  | zero | one | two
  deriving DecidableEq

inductive Event where
  | a | b
  deriving DecidableEq

open State Event

private def next : State → Event → State
  | state, b => state
  | zero, a => one
  | one, a => two
  | two, a => two

def automaton : Automaton State Event where
  step state event := some (next state event)
  declared state x y := state = zero ∧ x ≠ y
  symmetric := fun h => ⟨h.1, Ne.symm h.2⟩
  irreflexive := fun _ _ h => h.2 rfl
  square := by
    rintro _ x y ⟨rfl, distinct⟩
    cases x <;> cases y <;> first | contradiction | exact ⟨one, rfl, rfl⟩

instance (state : State) (x y : Event) : Decidable (automaton.declared state x y) :=
  inferInstanceAs (Decidable (state = zero ∧ x ≠ y))

theorem inverse : InverseCube automaton zero := by
  intro base x y z upper
  cases x <;> cases y <;> cases z <;> simp [UpperHalf, automaton] at upper

private def singleA : Run automaton zero := ⟨[a], one, rfl⟩
private def aa : Run automaton zero := ⟨[a, a], two, rfl⟩
private def aab : Run automaton zero := ⟨[a, a, b], two, rfl⟩
private def ab : Run automaton zero := ⟨[a, b], one, rfl⟩
private def aba : Run automaton zero := ⟨[a, b, a], two, rfl⟩

/-- Erasure of the second `a` executes, and appending it back reaches the seed
endpoint. The absent declaration at state one still blocks extraction. -/
theorem executable_erasure_insufficient :
    InverseCube automaton zero ∧
    aab.word = singleA.word ++ a :: [b] ∧
    (∃ residual restored : Run automaton zero, residual.word = [a, b] ∧
      restored.word = residual.word ++ [a] ∧ restored.target = aab.target ∧
      automaton.step residual.target a = some aab.target) ∧
    terminalSweep automaton a singleA.target [b] = none ∧
    ¬ OccurrenceEndable aab a 1 := by
  refine ⟨inverse, rfl, ⟨ab, aba, rfl, rfl, rfl, rfl⟩, by decide, ?_⟩
  exact (terminalSweep_eq_none_iff inverse
    (base := singleA) (run := aab) (event := a) (suffix := [b]) rfl).mp (by decide)

/-- The final `a` of `aa` witnesses label endability, while ordinal zero is
blocked by the second copy. -/
theorem label_endability_insufficient :
    Snoc (RunClass.ofRun singleA) a (RunClass.ofRun aa) ∧
    terminalSweep automaton a zero [a] = none ∧
    ¬ OccurrenceEndable aa a 0 := by
  refine ⟨Snoc.of_word singleA aa rfl, by decide, ?_⟩
  exact (terminalSweep_eq_none_iff inverse
    (base := Run.empty automaton zero) (run := aa) (event := a) (suffix := [a]) rfl).mp (by decide)

end Repeated

end Minerva.Experiments.RunKoszul.EndingCells.TerminalSweepExamples

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.TerminalSweepExamples.SourceOnly.source_inverse_insufficient' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.TerminalSweepExamples.SourceOnly.source_inverse_insufficient

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.TerminalSweepExamples.Repeated.executable_erasure_insufficient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.TerminalSweepExamples.Repeated.executable_erasure_insufficient

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.TerminalSweepExamples.Repeated.label_endability_insufficient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.TerminalSweepExamples.Repeated.label_endability_insufficient
