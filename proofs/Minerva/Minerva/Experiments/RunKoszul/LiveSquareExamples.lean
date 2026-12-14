import Minerva.Experiments.RunKoszul.LiveHidingExamples
import Minerva.Experiments.RunKoszul.LiveSquare

/-!
# Three-state controls for the actual-square criterion

On the opposite-translation table, the same raw declaration is lost from
both sources. Only source zero realizes that loss in the relevant square
context. A saturating advance supplies an independent example with a reset.
-/

namespace Minerva.Experiments.RunKoszul.LiveSquareExamples

open EndingCells EndingCells.LiveHiding

namespace OppositeTranslations

open EndingCells.CommonCycleExamples.OppositeCycles
open LiveHidingExamples
open State Event

private instance declarationDecision (state : State) (x y : Event) :
    Decidable (automaton.declared state x y) := by
  change Decidable (x ≠ y ∧ ((x ≠ d ∧ y ≠ d) ∨ (state = one ∧ x ≠ c ∧ y ≠ c)))
  infer_instance

private def cOnly : Run automaton zero := ⟨[c], one, rfl⟩
private def cb : Run automaton zero := ⟨[c, b], zero, rfl⟩
private def cbda : Run automaton zero := ⟨[c, b, d, a], one, rfl⟩
private def cda : Run automaton zero := ⟨[c, d, a], two, rfl⟩
private def cad : Run automaton zero := ⟨[c, a, d], two, rfl⟩

private theorem cbda_class : RunClass.ofRun cbda = seedClass :=
  (class_word_iff cbda).mpr (by decide)

private theorem cad_class : RunClass.ofRun cad = originalResidual := by
  symm
  exact RunClass.eq_iff_flips.mpr (.single <|
    .swap cOnly d a [] ((outsider_declarations one).1.mpr rfl) rfl rfl)

theorem original_context :
    SquareContext seedClass originalResidual b ({c} : Finset Event) d a (RunClass.ofRun cb) where
  square := {
    distinct := by decide
    leftFresh := by decide
    rightFresh := by decide
    base := ⟨cda, [c], [d, a], rfl, by decide, by decide, rfl⟩
    left := ⟨cda, [c, d], [a], rfl, by decide, by decide, rfl⟩
    right := ⟨cad, [c, a], [d], cad_class, by decide, by decide, rfl⟩
    top := ⟨cda, [c, d, a], [], rfl, by decide, by decide, rfl⟩ }
  raisedPrefix := ⟨cbda, cb, [d, a], cbda_class, rfl, rfl⟩
  raisedNames := by decide

theorem original_declaration_lost :
    automaton.declared cOnly.target d a ∧ ¬ automaton.declared cb.target d a :=
  ⟨(outsider_declarations one).1.mpr rfl, fun declared =>
    (by decide : zero ≠ one) ((outsider_declarations zero).1.mp declared)⟩

/-- The square over `{c}` identifies the failed append of `a` from `{b,c}`. -/
theorem original_square_obstruction : EdgeObstruction seedClass originalResidual b {c} a := by
  have alongD : IsCut seedClass (insert b (insert d ({c} : Finset Event))) :=
    ⟨cbda, [c, b, d], [a], cbda_class, by decide, by decide, rfl⟩
  have full : IsCut seedClass (insert b (insert a (insert d ({c} : Finset Event)))) :=
    ⟨cbda, [c, b, d, a], [], cbda_class, by decide, by decide, rfl⟩
  rcases edge_obstruction_of_lost_declaration inverse original_distinct original_ending
      original_context original_declaration_lost.2 with left | right | top
  · exact (left.blocked alongD).elim
  · exact right
  · exact (top.blocked full).elim

theorem original_square_failed_append :
    ¬ ∃ target : Finset Event, target.erase b = insert a {c} ∧
      WeakAppend seedClass b a (insert b {c}) target :=
  no_weak_append_of_obstruction original_square_obstruction

/-- The guard declaration still disappears at a reachable state from source two.
The residual seed reaches that state, and appending `b` leaves it. -/
theorem shifted_raw_loss :
    automaton.declared shiftedResidual.target d a ∧
      automaton.step shiftedResidual.target b = some shiftedTotal.target ∧
      ¬ automaton.declared shiftedTotal.target d a :=
  ⟨(outsider_declarations one).1.mpr rfl, shifted_ending.target, fun declared =>
    (by decide : zero ≠ one) ((outsider_declarations zero).1.mp declared)⟩

theorem shifted_safe_preserves_actual :
    Safe shiftedTotal shiftedResidual b ∧ PreservesActualSquares shiftedTotal shiftedResidual b := by
  have distinct : Distinct shiftedTotal :=
    distinct_of_word (run := ⟨[c, d, a, b], zero, rfl⟩) (by decide)
  exact ⟨shifted_safe, (safe_iff_preserves_actual_squares
    (fun run => inverse_at run.target) distinct shifted_ending).mp shifted_safe⟩

theorem shifted_no_context_at_lost_declaration
    {K : Finset Event} {raised : RunClass automaton two} (target : raised.target = zero) :
    ¬ SquareContext shiftedTotal shiftedResidual b K d a raised := by
  intro context
  have declared := shifted_safe_preserves_actual.2 context
  rw [target] at declared
  exact (by decide : zero ≠ one) ((outsider_declarations zero).1.mp declared)

end OppositeTranslations

namespace SaturatingAdvance

inductive State where
  | zero | one | two
  deriving DecidableEq

inductive Event where
  | a | d | h
  deriving DecidableEq

open State Event

private def advance : State → State
  | zero => one
  | one | two => two

private def next (state : State) : Event → State
  | a | h => advance state
  | d => state

private def declares (state : State) (x y : Event) : Prop :=
  x ≠ y ∧ ((x ≠ d ∧ y ≠ d) ∨ state = zero)

/-- The two advancing events act by saturation and the guard is the identity.
The advancing pair is declared everywhere. Guard crossings are declared only
at state zero. -/
def automaton : Automaton State Event where
  step state event := some (next state event)
  declared := declares
  symmetric := by
    rintro state x y ⟨different, h | h⟩
    · exact ⟨different.symm, Or.inl h.symm⟩
    · exact ⟨different.symm, Or.inr h⟩
  irreflexive := fun _ _ h => h.1 rfl
  square := by
    intro state x y _
    refine ⟨next (next state x) y, rfl, ?_⟩
    cases x <;> cases y <;> rfl

private instance declarationDecision (state : State) (x y : Event) :
    Decidable (automaton.declared state x y) := by
  change Decidable (x ≠ y ∧ ((x ≠ d ∧ y ≠ d) ∨ state = zero))
  infer_instance

theorem commuting_steps (state : State) (x y : Event) :
    (automaton.step state x >>= fun s => automaton.step s y) =
      (automaton.step state y >>= fun s => automaton.step s x) := by
  cases x <;> cases y <;> rfl

theorem advance_twice_resets (state : State) :
    automaton.execute state [a, a] = some two := by
  cases state <;> rfl

theorem all_states_reachable (state : State) :
    ∃ run : Run automaton zero, run.target = state := by
  cases state with
  | zero => exact ⟨Run.empty _ _, rfl⟩
  | one => exact ⟨⟨[a], one, rfl⟩, rfl⟩
  | two => exact ⟨⟨[a, a], two, rfl⟩, rfl⟩

theorem inverse_at (state : State) : InverseCubeAt automaton state := by
  intro left middle right
  cases state <;> cases left <;> cases middle <;> cases right <;>
    simp [UpperHalf, LowerHalf, automaton, declares, next, advance]

theorem forward_failure : LowerHalf automaton zero a d h ∧ ¬ UpperHalf automaton zero a d h := by
  simp [LowerHalf, UpperHalf, automaton, declares, next, advance]

private theorem inverse : InverseCube automaton zero := fun run => inverse_at run.target

private def dah : Run automaton zero := ⟨[d, a, h], two, rfl⟩
private def dha : Run automaton zero := ⟨[d, h, a], two, rfl⟩
private def hda : Run automaton zero := ⟨[h, d, a], two, rfl⟩
private def hOnly : Run automaton zero := ⟨[h], one, rfl⟩
private def dOnly : Run automaton zero := ⟨[d], zero, rfl⟩
private def aOnly : Run automaton zero := ⟨[a], one, rfl⟩
private def da : Run automaton zero := ⟨[d, a], one, rfl⟩
private def ad : Run automaton zero := ⟨[a, d], one, rfl⟩

def seed : RunClass automaton zero := RunClass.ofRun dah
def residual : RunClass automaton zero := RunClass.ofRun da

private theorem hidden_endable : Snoc residual h seed := Snoc.of_word da dah rfl
private theorem seed_distinct : Distinct seed := distinct_of_word (run := dah) (by decide)

private theorem hda_class : RunClass.ofRun hda = seed := by
  have first : Flip automaton zero hda dha :=
    .swap (Run.empty _ _) h d [a] (by decide) rfl rfl
  have second : Flip automaton zero dha dah :=
    .swap dOnly h a [] (by decide) rfl rfl
  exact RunClass.eq_iff_flips.mpr ((Relation.ReflTransGen.single first).tail second)

private theorem ad_class : RunClass.ofRun ad = residual :=
  RunClass.eq_iff_flips.mpr (.single <| .swap (Run.empty _ _) a d [] (by decide) rfl rfl)

theorem reset_context :
    SquareContext seed residual h ∅ d a (RunClass.ofRun hOnly) where
  square := {
    distinct := by decide
    leftFresh := by simp
    rightFresh := by simp
    base := ⟨da, [], [d, a], rfl, by decide, rfl, rfl⟩
    left := ⟨da, [d], [a], rfl, by decide, by decide, rfl⟩
    right := ⟨ad, [a], [d], ad_class, by decide, by decide, rfl⟩
    top := ⟨da, [d, a], [], rfl, by decide, by decide, rfl⟩ }
  raisedPrefix := ⟨hda, hOnly, [d, a], hda_class, rfl, rfl⟩
  raisedNames := by decide

theorem reset_lost : ¬ automaton.declared hOnly.target d a := by decide

/-- The hidden-present cut `{h}` cannot match the residual append of `a`. -/
theorem reset_obstruction : EdgeObstruction seed residual h ∅ a := by
  have alongD : IsCut seed (insert h (insert d (∅ : Finset Event))) :=
    ⟨hda, [h, d], [a], hda_class, by decide, by decide, rfl⟩
  have full : IsCut seed (insert h (insert a (insert d (∅ : Finset Event)))) :=
    ⟨hda, [h, d, a], [], hda_class, by decide, by decide, rfl⟩
  rcases edge_obstruction_of_lost_declaration inverse seed_distinct hidden_endable
      reset_context reset_lost with left | right | top
  · exact (left.blocked alongD).elim
  · exact right
  · exact (top.blocked full).elim

theorem reset_unsafe : ¬ Safe seed residual h :=
  not_safe_of_lost_declaration inverse seed_distinct hidden_endable reset_context reset_lost

/-- With seed `ad`, the endable identity guard can be hidden on the same table. -/
theorem identity_guard_safe : Safe (RunClass.ofRun ad) (RunClass.ofRun aOnly) d := by
  apply safe_of_hidden_identity inverse (distinct_of_word (run := ad) (by decide))
    (Snoc.of_word aOnly ad rfl)
  intro base target step
  exact Option.some.inj step.symm

end SaturatingAdvance

/--
info: 'Minerva.Experiments.RunKoszul.LiveSquareExamples.OppositeTranslations.original_context' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms OppositeTranslations.original_context

/--
info: 'Minerva.Experiments.RunKoszul.LiveSquareExamples.OppositeTranslations.original_declaration_lost' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms OppositeTranslations.original_declaration_lost

/--
info: 'Minerva.Experiments.RunKoszul.LiveSquareExamples.OppositeTranslations.original_square_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms OppositeTranslations.original_square_obstruction

/--
info: 'Minerva.Experiments.RunKoszul.LiveSquareExamples.OppositeTranslations.original_square_failed_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms OppositeTranslations.original_square_failed_append

/--
info: 'Minerva.Experiments.RunKoszul.LiveSquareExamples.OppositeTranslations.shifted_raw_loss' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms OppositeTranslations.shifted_raw_loss

/--
info: 'Minerva.Experiments.RunKoszul.LiveSquareExamples.OppositeTranslations.shifted_safe_preserves_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms OppositeTranslations.shifted_safe_preserves_actual

/--
info: 'Minerva.Experiments.RunKoszul.LiveSquareExamples.OppositeTranslations.shifted_no_context_at_lost_declaration' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms OppositeTranslations.shifted_no_context_at_lost_declaration

/--
info: 'Minerva.Experiments.RunKoszul.LiveSquareExamples.SaturatingAdvance.commuting_steps' does not depend on any axioms
-/
#guard_msgs in
#print axioms SaturatingAdvance.commuting_steps

/--
info: 'Minerva.Experiments.RunKoszul.LiveSquareExamples.SaturatingAdvance.advance_twice_resets' does not depend on any axioms
-/
#guard_msgs in
#print axioms SaturatingAdvance.advance_twice_resets

/--
info: 'Minerva.Experiments.RunKoszul.LiveSquareExamples.SaturatingAdvance.all_states_reachable' does not depend on any axioms
-/
#guard_msgs in
#print axioms SaturatingAdvance.all_states_reachable

/--
info: 'Minerva.Experiments.RunKoszul.LiveSquareExamples.SaturatingAdvance.inverse_at' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms SaturatingAdvance.inverse_at

/--
info: 'Minerva.Experiments.RunKoszul.LiveSquareExamples.SaturatingAdvance.forward_failure' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms SaturatingAdvance.forward_failure

/--
info: 'Minerva.Experiments.RunKoszul.LiveSquareExamples.SaturatingAdvance.reset_context' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SaturatingAdvance.reset_context

/--
info: 'Minerva.Experiments.RunKoszul.LiveSquareExamples.SaturatingAdvance.reset_lost' does not depend on any axioms
-/
#guard_msgs in
#print axioms SaturatingAdvance.reset_lost

/--
info: 'Minerva.Experiments.RunKoszul.LiveSquareExamples.SaturatingAdvance.reset_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SaturatingAdvance.reset_obstruction

/--
info: 'Minerva.Experiments.RunKoszul.LiveSquareExamples.SaturatingAdvance.reset_unsafe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SaturatingAdvance.reset_unsafe

/--
info: 'Minerva.Experiments.RunKoszul.LiveSquareExamples.SaturatingAdvance.identity_guard_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SaturatingAdvance.identity_guard_safe

end Minerva.Experiments.RunKoszul.LiveSquareExamples
