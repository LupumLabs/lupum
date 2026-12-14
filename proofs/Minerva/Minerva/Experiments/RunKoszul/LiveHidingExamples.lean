import Minerva.Experiments.RunKoszul.CommonCycleExamples
import Minerva.Experiments.RunKoszul.LiveHiding

/-!
# Live hiding on the opposite-cycles table

Hiding the final `b` in `cdab` is unsafe from state zero. The same word on
the same table is safe from state two, where a forward cube still fails at
the endpoint of the residual seed.
-/

namespace Minerva.Experiments.RunKoszul.LiveHidingExamples

open EndingCells
open EndingCells.CommonCycleExamples.OppositeCycles
open EndingCells.LiveHiding
open State Event

private instance declarationDecision (state : State) (x y : Event) :
    Decidable (automaton.declared state x y) := by
  change Decidable (x ≠ y ∧ ((x ≠ d ∧ y ≠ d) ∨ (state = one ∧ x ≠ c ∧ y ≠ c)))
  infer_instance

private theorem base_declared (state : State) {x y : Event}
    (different : x ≠ y) (left : x ≠ d) (right : y ≠ d) :
    automaton.declared state x y :=
  ⟨different, Or.inl ⟨left, right⟩⟩

private theorem original_prefix (run : Run automaton zero) (initial suffix : List Event)
    (member : run.word ∈ representatives) (distinct : initial.Nodup)
    (word : run.word = initial ++ suffix) :
    seedClass.HasDistinctPrefix initial.toFinset :=
  ⟨run, initial, suffix, (class_word_iff run).mpr member, distinct, rfl, word⟩

private theorem initial_eq_take {state : State} {run : Run automaton state}
    {initial suffix : List Event} (word : run.word = initial ++ suffix) :
    initial = run.word.take initial.length := by
  simp [word]

private def cda : Run automaton zero := ⟨[c, d, a], two, rfl⟩
private def cad : Run automaton zero := ⟨[c, a, d], two, rfl⟩
private def acd : Run automaton zero := ⟨[a, c, d], two, rfl⟩

/-- The actual residual class of `cdab` from zero after ending `b`. -/
def originalResidual : RunClass automaton zero := RunClass.ofRun cda

theorem original_ending : Snoc originalResidual b seedClass := by
  exact Snoc.of_word cda ⟨[c, d, a, b], one, rfl⟩ rfl

theorem original_distinct : Distinct seedClass := by
  let seed : Run automaton zero := ⟨[c, d, a, b], one, rfl⟩
  exact distinct_of_word (show seed.word.Nodup by decide)

private theorem original_hidden_first : seedClass.HasDistinctPrefix {b} := by
  let run : Run automaton zero := ⟨[b, c, d, a], one, rfl⟩
  exact original_prefix run [b] [c, d, a] (by decide) (by decide) rfl

private theorem original_visible_first : seedClass.HasDistinctPrefix {a} := by
  let run : Run automaton zero := ⟨[a, c, d, b], one, rfl⟩
  exact original_prefix run [a] [c, d, b] (by decide) (by decide) rfl

private theorem original_empty : seedClass.HasDistinctPrefix ∅ :=
  ⟨⟨[c, d, a, b], one, rfl⟩, [], [c, d, a, b], rfl, by decide, rfl, rfl⟩

private theorem residual_empty : originalResidual.HasDistinctPrefix ∅ :=
  ⟨cda, [], [c, d, a], rfl, by decide, rfl, rfl⟩

private theorem residual_visible_first : originalResidual.HasDistinctPrefix {a} := by
  let pre : Run automaton zero := ⟨[c], one, rfl⟩
  have first : Flip automaton zero cda cad :=
    .swap pre d a [] (by exact (outsider_declarations one).1.mpr rfl) rfl rfl
  have second : Flip automaton zero cad acd :=
    .swap (Run.empty _ _) c a [d] (base_declared zero (by decide) (by decide) (by decide)) rfl rfl
  have same : RunClass.ofRun acd = originalResidual :=
    (RunClass.eq_iff_flips.mpr ((Relation.ReflTransGen.single first).tail second)).symm
  exact ⟨acd, [a], [c, d], same, by decide, rfl, rfl⟩

private theorem original_hidden_and_visible_blocked :
    ¬ seedClass.HasDistinctPrefix ({b, a} : Finset Event) := by
  rintro ⟨run, initial, suffix, same, distinct, labels, word⟩
  have length : initial.length = 2 := by
    rw [← List.toFinset_card_of_nodup distinct, labels]
    decide
  have takeInitial := initial_eq_take word
  rw [length] at takeInitial
  have member := (class_word_iff run).mp same
  simp only [representatives, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h <;>
    rw [h] at takeInitial
  all_goals
    have impossible : c ∈ ({b, a} : Finset Event) := by
      rw [← labels, takeInitial]
      decide
    exact (by decide : c ∉ ({b, a} : Finset Event)) impossible

/-- At the concrete cut `{b}`, the residual append of `a` requires the missing cut `{b,a}`. -/
theorem original_obstruction : EdgeObstruction seedClass originalResidual b ∅ a where
  visible := by decide
  residualStep := ⟨residual_empty, residual_visible_first, by simp, rfl⟩
  afterHidden := original_hidden_first
  blocked := original_hidden_and_visible_blocked

theorem original_unsafe : ¬ Safe seedClass originalResidual b :=
  not_safe_of_obstruction (by simp) original_obstruction

theorem original_failed_append :
    ¬ ∃ target : Finset Event, target.erase b = {a} ∧ WeakAppend seedClass b a {b} target :=
  no_weak_append_of_obstruction original_obstruction

/-- Permitting a silent undo before the visible append would admit this failed challenge. -/
theorem original_match_with_hidden_undo :
    SilentUndos seedClass b {b} ∅ ∧ Append seedClass a ∅ {a} ∧ ({a} : Finset Event).erase b = {a} := by
  exact ⟨.single ⟨original_empty, original_hidden_first, by simp, rfl⟩,
    ⟨original_empty, original_visible_first, by simp, rfl⟩, by decide⟩

private def shiftedCda : Run automaton two := ⟨[c, d, a], one, rfl⟩
private def shiftedCdab : Run automaton two := ⟨[c, d, a, b], zero, rfl⟩
private def shiftedCdba : Run automaton two := ⟨[c, d, b, a], zero, rfl⟩

def shiftedTotal : RunClass automaton two := RunClass.ofRun shiftedCdab
def shiftedResidual : RunClass automaton two := RunClass.ofRun shiftedCda

theorem shifted_ending : Snoc shiftedResidual b shiftedTotal :=
  Snoc.of_word shiftedCda shiftedCdab rfl

private theorem shifted_distinct : Distinct shiftedTotal :=
  distinct_of_word (show shiftedCdab.word.Nodup by decide)

private theorem shifted_cdba : RunClass.ofRun shiftedCdba = shiftedTotal := by
  let pre : Run automaton two := ⟨[c, d], zero, rfl⟩
  exact RunClass.eq_iff_flips.mpr (.single
    (.swap pre b a [] (base_declared zero (by decide) (by decide) (by decide)) rfl rfl))

private theorem shifted_flip_closed {r s : Run automaton two}
    (shape : r.word = [c, d, a, b] ∨ r.word = [c, d, b, a])
    (flip : Flip automaton two r s) :
    s.word = [c, d, a, b] ∨ s.word = [c, d, b, a] := by
  cases flip with
  | swap head x y tail declared leftWord rightWord =>
    rw [leftWord] at shape
    rw [rightWord]
    obtain ⟨before, state, ran⟩ := head
    change automaton.declared state x y at declared
    change before ++ x :: y :: tail = [c, d, a, b] ∨
      before ++ x :: y :: tail = [c, d, b, a] at shape
    change before ++ y :: x :: tail = [c, d, a, b] ∨
      before ++ y :: x :: tail = [c, d, b, a]
    have bounded : before.length ≤ 2 := by
      have length : (before ++ x :: y :: tail).length = 4 := by
        rcases shape with h | h <;> rw [h] <;> rfl
      simp only [List.length_append, List.length_cons] at length
      omega
    rcases before with _ | ⟨p, _ | ⟨q, _ | ⟨v, rest⟩⟩⟩
    case nil =>
      simp only [List.nil_append, List.cons.injEq] at shape
      rcases shape with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;>
        exact ((outsider_declarations state).2.2 (automaton.symmetric declared)).elim
    case cons.nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at shape
      rcases shape with ⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, _⟩
      · have stateEq : state = zero := Option.some.inj (ran.symm.trans rfl)
        subst state
        exact ((by decide : zero ≠ one) ((outsider_declarations zero).1.mp declared)).elim
      · have stateEq : state = zero := Option.some.inj (ran.symm.trans rfl)
        subst state
        exact ((by decide : zero ≠ one) ((outsider_declarations zero).2.1.mp declared)).elim
    case cons.cons.nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at shape ⊢
      rcases shape with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩
    case cons.cons.cons =>
      simp only [List.length_cons] at bounded
      omega

private theorem shifted_words (run : Run automaton two)
    (same : RunClass.ofRun run = shiftedTotal) :
    run.word = [c, d, a, b] ∨ run.word = [c, d, b, a] := by
  have path : Flips automaton two shiftedCdab run := RunClass.eq_iff_flips.mp same.symm
  clear same
  induction path with
  | refl => exact Or.inl rfl
  | tail _ flip ih => exact shifted_flip_closed ih flip

private theorem shifted_hidden_prerequisites {X : Finset Event}
    (cut : shiftedTotal.HasDistinctPrefix X) (hidden : b ∈ X) : c ∈ X ∧ d ∈ X := by
  obtain ⟨run, initial, suffix, same, _, labels, word⟩ := cut
  have takeInitial := initial_eq_take word
  rcases shifted_words run same with shape | shape <;> rw [shape] at takeInitial
  all_goals
    have bounded : initial.length ≤ 4 := by
      have length := congrArg List.length (word.symm.trans shape)
      simp only [List.length_append, List.length_cons, List.length_nil] at length
      omega
    have lengths : initial.length = 0 ∨ initial.length = 1 ∨ initial.length = 2 ∨
        initial.length = 3 ∨ initial.length = 4 := by omega
    rcases lengths with length | length | length | length | length <;>
      rw [← labels, takeInitial, length] at hidden ⊢ <;> (try decide) <;> simp at hidden

private theorem shifted_hidden_at_base :
    shiftedTotal.HasDistinctPrefix ({b, c, d} : Finset Event) := by
  refine ⟨shiftedCdba, [c, d, b], [a], shifted_cdba, by decide, ?_, rfl⟩
  decide

private theorem shifted_hidden_at_full :
    shiftedTotal.HasDistinctPrefix ({b, c, d, a} : Finset Event) := by
  refine ⟨shiftedCdab, [c, d, a, b], [], rfl, by decide, ?_, rfl⟩
  decide

private theorem shifted_upward : UpwardClosed shiftedTotal shiftedResidual b := by
  intro X Y _ _ includes initial
  have prerequisites := shifted_hidden_prerequisites initial (by simp)
  have cInY : c ∈ Y := includes ((Finset.mem_insert.mp prerequisites.1).resolve_left (by decide))
  have dInY : d ∈ Y := includes ((Finset.mem_insert.mp prerequisites.2).resolve_left (by decide))
  by_cases aInY : a ∈ Y
  · have full : insert b Y = ({b, c, d, a} : Finset Event) := by
      ext event
      cases event <;> simp [aInY, cInY, dInY]
    rw [full]
    exact shifted_hidden_at_full
  · have base : insert b Y = ({b, c, d} : Finset Event) := by
      ext event
      cases event <;> simp [aInY, cInY, dInY]
    rw [base]
    exact shifted_hidden_at_base

/-- Changing the source to two gives a safe hiding on the same table and seed word. -/
theorem shifted_safe : Safe shiftedTotal shiftedResidual b :=
  (safe_iff_upwardClosed (fun head => inverse_at head.target) shifted_distinct shifted_ending).mpr
    shifted_upward

/-- Both the completed cut and the cut just before its final append project to
the full residual cut. The concrete completion flag distinguishes them. -/
def shiftedComplete (cut : Finset Event) : Bool := decide (cut = occurrences shiftedTotal)

theorem shifted_completion_incompatible (read : Finset Event → Bool) :
    ¬ CompatibleObservations shiftedTotal b shiftedComplete read := by
  intro compatible
  have before : IsCut shiftedTotal ({c, d, a} : Finset Event) := by
    refine ⟨shiftedCdab, [c, d, a], [b], rfl, by decide, ?_, rfl⟩
    decide
  have equalProjection :
      ({c, d, a} : Finset Event).erase b = ({b, c, d, a} : Finset Event).erase b := by decide
  have equalRead := (compatible before).trans
    ((congrArg read equalProjection).trans (compatible shifted_hidden_at_full).symm)
  exact (by decide : shiftedComplete {c, d, a} ≠ shiftedComplete {b, c, d, a}) equalRead

theorem shifted_safe_constant_observation :
    Safe shiftedTotal shiftedResidual b ∧
      CompatibleObservations shiftedTotal b (fun _ => ()) (fun _ => ()) :=
  ⟨shifted_safe, by intro _ _; rfl⟩

/-- The shifted seed reaches a lower half with no upper half at its residual endpoint. -/
theorem shifted_forward_failure :
    LowerHalf automaton shiftedResidual.target a d b ∧
      ¬ UpperHalf automaton shiftedResidual.target a d b := by
  have ad := (outsider_declarations one).1.mpr rfl
  have bd := (outsider_declarations one).2.1.mpr rfl
  change LowerHalf automaton one a d b ∧ ¬ UpperHalf automaton one a d b
  constructor
  · exact ⟨automaton.symmetric ad, bd, one, rfl,
      base_declared one (by decide) (by decide) (by decide)⟩
  · rintro ⟨_, ⟨afterA, stepA, afterAd⟩, _⟩
    have eq : afterA = two := Option.some.inj (stepA.symm.trans rfl)
    subst afterA
    exact (by decide : two ≠ one) ((outsider_declarations two).2.1.mp afterAd)

/--
info: 'Minerva.Experiments.RunKoszul.LiveHidingExamples.original_ending' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms original_ending

/--
info: 'Minerva.Experiments.RunKoszul.LiveHidingExamples.original_distinct' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms original_distinct

/--
info: 'Minerva.Experiments.RunKoszul.LiveHidingExamples.original_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms original_obstruction

/--
info: 'Minerva.Experiments.RunKoszul.LiveHidingExamples.original_unsafe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms original_unsafe

/--
info: 'Minerva.Experiments.RunKoszul.LiveHidingExamples.original_failed_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms original_failed_append

/--
info: 'Minerva.Experiments.RunKoszul.LiveHidingExamples.original_match_with_hidden_undo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms original_match_with_hidden_undo

/--
info: 'Minerva.Experiments.RunKoszul.LiveHidingExamples.shifted_ending' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms shifted_ending

/--
info: 'Minerva.Experiments.RunKoszul.LiveHidingExamples.shifted_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shifted_safe

/--
info: 'Minerva.Experiments.RunKoszul.LiveHidingExamples.shifted_completion_incompatible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shifted_completion_incompatible

/--
info: 'Minerva.Experiments.RunKoszul.LiveHidingExamples.shifted_safe_constant_observation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shifted_safe_constant_observation

/--
info: 'Minerva.Experiments.RunKoszul.LiveHidingExamples.shifted_forward_failure' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms shifted_forward_failure

end Minerva.Experiments.RunKoszul.LiveHidingExamples
