import Minerva.Experiments.RunKoszul.LabelExtension

/-!
# Declared squares, old observations, and common continuations

From the source, `a` and `b` lead to `middle`, and `tick` leads to `side`.
The old runs `tick a` and `tick b` end at `done` with different observations.
Enabling `tick` at `middle` and declaring its two source squares produces the
new representatives `a tick` and `b tick`. An old observation that identifies
`a` with `b` now forces the completed labels together. The two completions
still have different event multisets and remain in different run classes.
-/

namespace Minerva.Experiments.RunKoszul.EndingCells.LabelExtension.Examples

inductive State where
  | start | middle | side | done
  deriving DecidableEq

inductive Event where
  | a | b | tick
  deriving DecidableEq

open State Event

private def advance (enable : Bool) : State → Event → Option State
  | start, tick => some side
  | start, _ => some middle
  | middle, tick => if enable then some done else none
  | side, a | side, b => some done
  | _, _ => none

private def exchangeable : Event → Event → Bool
  | a, tick | b, tick | tick, a | tick, b => true
  | _, _ => false

def machine (enable declare : Bool) : Automaton State Event where
  step := advance enable
  declared s e f := enable = true ∧ declare = true ∧ s = start ∧ exchangeable e f = true
  symmetric := by
    rintro s e f ⟨he, hd, hs, h⟩
    exact ⟨he, hd, hs, by cases e <;> cases f <;> exact h⟩
  irreflexive := by
    rintro s e ⟨_, _, _, h⟩
    cases e <;> cases h
  square := by
    rintro s e f ⟨rfl, _, rfl, h⟩
    cases e <;> cases f <;> first | exact ⟨done, rfl, rfl⟩ | cases h

abbrev old := machine false false
abbrev enlarged := machine true true

def growth : Enlargement old enlarged where
  step := by intro s e t h; cases s <;> cases e <;> first | exact h | cases h
  declared := fun h => by cases h.1

private def seen (A : Automaton State Event) (p : RunClass A start) : Bool :=
  Quotient.lift (fun r : Run A start => decide (a ∈ r.word))
    (fun _ _ path => decide_eq_decide.mpr (flips_perm path).mem_iff) p

private theorem seen_snoc {A : Automaton State Event} {x p : RunClass A start} {e : Event}
    (h : Snoc x e p) : seen A p = (seen A x || decide (a = e)) := by
  obtain ⟨r, t, step, rfl, rfl⟩ := h
  change decide (a ∈ r.word ++ [e]) = (decide (a ∈ r.word) || decide (a = e))
  simp

/-- Remember whether event `a` has occurred. This observation works at both legalities. -/
def observedA (A : Automaton State Event) : Observation A start Bool where
  value := seen A
  deterministic := by
    intro x y p q e _ same left right
    rw [seen_snoc left, seen_snoc right, same]

private theorem seen_mapped {A B : Automaton State Event} (g : Enlargement A B)
    (x : RunClass A start) : seen B (g.mapClass x) = seen A x := by
  induction x using Quotient.inductionOn with | _ r => rfl

/-- Taking the observation only at the final state coarsens the two old prefixes at `middle`. -/
private def finalSeen (A : Automaton State Event) (x : RunClass A start) : Bool :=
  if x.target = done then seen A x else false

private theorem old_word_to_side (r : Run old start) (target : r.target = side) :
    r.word = [tick] := by
  obtain ⟨word, _, executed⟩ := r
  subst_vars
  change word = [tick]
  cases word with
  | nil => cases executed
  | cons first rest =>
    cases rest with
    | nil => cases first <;> first | rfl | cases executed
    | cons second rest =>
      cases rest with
      | nil => cases first <;> cases second <;> cases executed
      | cons third tail => cases first <;> cases second <;> cases third <;> cases executed

private theorem old_value_after {x p : RunClass old start} {e : Event} (h : Snoc x e p) :
    finalSeen old p = decide (x.target = side ∧ e = a) := by
  obtain ⟨r, t, step, rfl, rfl⟩ := h
  change (if t = done then decide (a ∈ r.word ++ [e]) else false) =
    decide (r.target = side ∧ e = a)
  have toSide := old_word_to_side r
  cases state : r.target <;> cases e <;> simp_all [machine, advance] <;> subst t <;> simp

def oldObservation : Observation old start Bool where
  value := finalSeen old
  deterministic := by
    intro x y p q e state _ left right
    rw [old_value_after left, old_value_after right, state]

private def leftHead (A : Automaton State Event) (h : A.execute start [a] = some middle) :
    Run A start := ⟨[a], middle, h⟩
private def rightHead (A : Automaton State Event) (h : A.execute start [b] = some middle) :
    Run A start := ⟨[b], middle, h⟩
def tickA (enable declare : Bool) : Run (machine enable declare) start :=
  ⟨[tick, a], done, rfl⟩
def tickB (enable declare : Bool) : Run (machine enable declare) start :=
  ⟨[tick, b], done, rfl⟩

def aTick (declare : Bool) : Run (machine true declare) start := ⟨[a, tick], done, rfl⟩
private def bTick (declare : Bool) : Run (machine true declare) start := ⟨[b, tick], done, rfl⟩

private theorem flipA : Flip enlarged start (aTick true) (tickA true true) :=
  .swap (Run.empty enlarged start) a tick [] ⟨rfl, rfl, rfl, rfl⟩ rfl rfl

private theorem flipB : Flip enlarged start (bTick true) (tickB true true) :=
  .swap (Run.empty enlarged start) b tick [] ⟨rfl, rfl, rfl, rfl⟩ rfl rfl

/-- A static value on *all* new square classes realizes every old label
literally. Consequently equality, old-label identification and their
equivalence closure alone have no conflict. -/
theorem static_labels_preserve_every_old_value :
    ∃ value : RunClass enlarged start → Bool, ∀ x : RunClass old start,
      value (growth.mapClass x) = oldObservation.value x := by
  refine ⟨finalSeen enlarged, fun x => ?_⟩
  simp only [finalSeen, Enlargement.mapClass_target, seen_mapped, oldObservation]

private theorem forced_completions :
    Merge growth oldObservation (RunClass.ofRun (tickA true true)) (RunClass.ofRun (tickB true true)) := by
  have heads := Merge.oldLabel (g := growth) (L := oldObservation)
    (RunClass.ofRun (leftHead old rfl)) (RunClass.ofRun (rightHead old rfl)) rfl rfl
  have left : Snoc (growth.mapClass (RunClass.ofRun (leftHead old rfl))) tick
      (RunClass.ofRun (aTick true)) := Snoc.of_word (leftHead enlarged rfl) (aTick true) rfl
  have right : Snoc (growth.mapClass (RunClass.ofRun (rightHead old rfl))) tick
      (RunClass.ofRun (bTick true)) := Snoc.of_word (rightHead enlarged rfl) (bTick true) rfl
  rw [← RunClass.eq_iff_flips.mpr (.single flipA), ← RunClass.eq_iff_flips.mpr (.single flipB)]
  exact Merge.snoc heads left right

/-- The forced merge gives no exchange path between its old endpoints. -/
theorem forced_merge_without_flips :
    Merge growth oldObservation (RunClass.ofRun (tickA true true)) (RunClass.ofRun (tickB true true)) ∧
      ¬ Flips enlarged start (tickA true true) (tickB true true) := by
  refine ⟨forced_completions, fun path => ?_⟩
  have h := (flips_perm path).mem_iff (a := a)
  change a ∈ [tick, a] ↔ a ∈ [tick, b] at h
  simp at h

/-- Same-target endpoint equalities pass, but deterministic extension fails. -/
theorem continuation_obstructs_extension :
    (∃ value : RunClass enlarged start → Bool, ∀ x : RunClass old start,
      value (growth.mapClass x) = oldObservation.value x) ∧
    ¬ ∃ (Label : Type) (M : Observation enlarged start Label), Preserves growth oldObservation M := by
  refine ⟨static_labels_preserve_every_old_value, fun extension => ?_⟩
  apply (exists_extension_iff growth oldObservation).mp extension
  exact ⟨RunClass.ofRun (tickA false false), RunClass.ofRun (tickB false false), rfl,
    by decide, forced_completions⟩

/-- Distinguishing the prefixes already at `middle` permits the two final
labels to stay distinct after the very same enlargement. -/
theorem full_observation_extends :
    Preserves growth (observedA old) (observedA enlarged) ∧
      (observedA enlarged).value (RunClass.ofRun (tickA true true)) ≠
      (observedA enlarged).value (RunClass.ofRun (tickB true true)) := by
  refine ⟨fun x y _ => ?_, by decide⟩
  simp only [observedA, seen_mapped]

private def onlyASquare : Automaton State Event where
  step := advance true
  declared s e f := s = start ∧ ((e = a ∧ f = tick) ∨ (e = tick ∧ f = a))
  symmetric := by
    rintro _ _ _ ⟨atStart, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨atStart, .inr ⟨rfl, rfl⟩⟩
    · exact ⟨atStart, .inl ⟨rfl, rfl⟩⟩
  irreflexive := by
    rintro _ _ ⟨_, ⟨rfl, impossible⟩ | ⟨rfl, impossible⟩⟩ <;> cases impossible
  square := by
    rintro _ _ _ ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> exact ⟨done, rfl, rfl⟩

private def declareASquare : Enlargement (machine true false) onlyASquare where
  step := id
  declared := fun h => by cases h.2.1

private theorem flipAfterDeclaringA : Flip onlyASquare start
    (declareASquare.mapRun (aTick false)) (declareASquare.mapRun (tickA true false)) :=
  .swap (Run.empty onlyASquare start) a tick [] ⟨rfl, .inl ⟨rfl, rfl⟩⟩ rfl rfl

def exactOld : Observation (machine true false) start (RunClass (machine true false) start) where
  value := id
  deterministic := by
    rintro x y p q e _ (rfl : x = y) left right
    exact Snoc.functional left right

private theorem old_classes_differ :
    RunClass.ofRun (aTick false) ≠ RunClass.ofRun (tickA true false) := by
  intro h
  have isolated {p q : Run (machine true false) start} (path : Flips (machine true false) start p q) :
      p = q := by
    induction path with
    | refl => rfl
    | tail _ next _ =>
      cases next with
      | swap _ _ _ _ decl _ _ => cases decl.2.1
  have same := congrArg Run.word (isolated (RunClass.eq_iff_flips.mp h))
  cases same

/-- When all steps were already legal, the single new `a/tick` square
directly identifies two previously distinct exact observations. -/
theorem one_new_square_obstructs_exact_labels :
    ¬ onlyASquare.declared start b tick ∧ ¬ onlyASquare.declared start tick b ∧
      Flip onlyASquare start (declareASquare.mapRun (aTick false)) (declareASquare.mapRun (tickA true false)) ∧
      ¬ ∃ (Label : Type) (M : Observation onlyASquare start Label), Preserves declareASquare exactOld M := by
  refine ⟨by simp [onlyASquare], by simp [onlyASquare], flipAfterDeclaringA, fun extension => ?_⟩
  apply (exists_extension_iff declareASquare exactOld).mp extension
  refine ⟨RunClass.ofRun (aTick false), RunClass.ofRun (tickA true false), rfl, old_classes_differ, ?_⟩
  change Merge declareASquare exactOld (RunClass.ofRun (declareASquare.mapRun (aTick false)))
    (RunClass.ofRun (declareASquare.mapRun (tickA true false)))
  rw [RunClass.eq_iff_flips.mpr (.single flipAfterDeclaringA)]
  exact Merge.refl _

end Minerva.Experiments.RunKoszul.EndingCells.LabelExtension.Examples

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LabelExtension.Examples.static_labels_preserve_every_old_value' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LabelExtension.Examples.static_labels_preserve_every_old_value

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LabelExtension.Examples.forced_merge_without_flips' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LabelExtension.Examples.forced_merge_without_flips

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LabelExtension.Examples.continuation_obstructs_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LabelExtension.Examples.continuation_obstructs_extension

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LabelExtension.Examples.full_observation_extends' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LabelExtension.Examples.full_observation_extends

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LabelExtension.Examples.one_new_square_obstructs_exact_labels' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LabelExtension.Examples.one_new_square_obstructs_exact_labels
