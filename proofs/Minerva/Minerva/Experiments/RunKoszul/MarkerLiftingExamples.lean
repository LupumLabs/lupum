import Minerva.Experiments.RunKoszul.MarkerLifting

/-!
# An isolated complete run with the same marker components as another class

The three chains have lengths two, two, and four. Names 0–1 belong to A,
2–3 to B, and 4–7 to C. Remove two vertices from the progress grid and
declare every surviving commuting square. In axis notation the isolated run
is AACCCCBB. Two histories in another class jointly realize all eight of
its exact marker contexts. The two deleted vertices cannot be cut out by
any single additive cap, even with unrestricted integer chain profiles.
-/

namespace Minerva.Experiments.RunKoszul.EndingCells.MarkerLiftingExamples

open MarkerLifting PrefixReachability

abbrev Event := Fin 8
abbrev State := Nat × Nat × Nat

/-- Admission on the three-chain product of lengths 2, 2, and 4. -/
def allowed (s : State) : Prop :=
  s.1 ≤ 2 ∧ s.2.1 ≤ 2 ∧ s.2.2 ≤ 4 ∧ s ≠ (1, 0, 1) ∧ s ≠ (2, 1, 3)

instance (s : State) : Decidable (allowed s) := by unfold allowed; infer_instance

private def step (s : State) (e : Event) : Option State := do
  if ¬ allowed s then none else
    let (a, b, c) := s
    let next ← if e.val < 2 ∧ e.val = a then some (a + 1, b, c)
      else if 2 ≤ e.val ∧ e.val < 4 ∧ e.val = 2 + b then some (a, b + 1, c)
      else if 4 ≤ e.val ∧ e.val = 4 + c then some (a, b, c + 1)
      else none
    if allowed next then some next else none

private def pairStep (s : State) (a b : Event) :=
  step s a >>= fun next => step next b

def automaton : Automaton State Event where
  step := step
  declared s a b := a ≠ b ∧ (pairStep s a b).isSome = true ∧ pairStep s a b = pairStep s b a
  symmetric := by
    rintro _ _ _ ⟨different, existsTop, same⟩
    exact ⟨different.symm, same ▸ existsTop, same.symm⟩
  irreflexive _ _ h := h.1 rfl
  square := by
    rintro s a b ⟨_, existsTop, same⟩
    cases ran : pairStep s a b with
    | none => simp [ran] at existsTop
    | some top => exact ⟨top, ran, same.symm.trans ran⟩

instance (s : State) (a b : Event) : Decidable (automaton.declared s a b) := by
  change Decidable (a ≠ b ∧ (pairStep s a b).isSome = true ∧ pairStep s a b = pairStep s b a)
  infer_instance

/-- All executable commuting squares of distinct events are declared. -/
theorem saturated (s : State) (a b : Event) (top : State) (different : a ≠ b)
    (left : (automaton.step s a >>= fun u => automaton.step u b) = some top)
    (right : (automaton.step s b >>= fun u => automaton.step u a) = some top) :
    automaton.declared s a b := by
  change pairStep s a b = some top at left
  change pairStep s b a = some top at right
  exact ⟨different, by simp [left], left.trans right.symm⟩

def origin : State := (0, 0, 0)
def finish : State := (2, 2, 4)
def names : List Event := [0, 1, 2, 3, 4, 5, 6, 7]

def isolated : Run automaton origin := ⟨[0, 1, 4, 5, 6, 7, 2, 3], finish, rfl⟩
def first : Run automaton origin := ⟨[0, 1, 4, 5, 2, 3, 6, 7], finish, rfl⟩
def last : Run automaton origin := ⟨[4, 5, 0, 1, 6, 7, 2, 3], finish, rfl⟩

theorem complete_runs : Complete finish names isolated ∧ Complete finish names first ∧
    Complete finish names last := by
  unfold Complete
  decide

/-- The two witnesses for the isolated run's contexts belong to one other class. -/
theorem witnesses_connected : Flips automaton origin first last := by
  apply flips_iff_exists_replay.mpr
  exact ⟨[3, 2, 1, 0, 2, 1, 0, 3, 2, 1, 2, 4, 5, 4, 3, 6, 5, 4, 6, 5, 4, 3], by decide⟩

/-- The first four positions of the isolated run use the first witness,
and the last four positions use the other witness. -/
theorem exact_contexts : ∀ e : Event,
    before e first.word = before e isolated.word ∨ before e last.word = before e isolated.word := by
  decide

/-- Each literal context occurs in the class of a single reference run. -/
theorem markerwise_witness (e : Event) :
    ∃ witness : Run automaton origin, Flips automaton origin first witness ∧
      before e witness.word = before e isolated.word := by
  rcases exact_contexts e with h | h
  · exact ⟨first, .refl, h⟩
  · exact ⟨last, witnesses_connected, h⟩

theorem singleton_closed :
    checkClosedRegion isolated (fun word => word != isolated.word) {isolated.word} = true := by
  decide

theorem isolated_class (r : Run automaton origin) (path : Flips automaton origin isolated r) :
    r = isolated := by
  apply Run.eq_of_word
  by_contra different
  exact checkClosedRegion_sound singleton_closed
    ⟨r, (RunClass.eq_iff_flips.mpr path).symm, by simpa using different⟩

/-- C₃ has an outgoing viable edge at the isolated run's exact context.
Its complete witness uses the other class, and it cannot lift from the isolated run. -/
theorem projected_edge_has_no_lift :
    checkWalk automaton origin finish names 6 isolated.word [(last.word, 3)] =
      some {0, 4, 5} ∧
    ¬ ∃ r : Run automaton origin, Flips automaton origin isolated r ∧ before 6 r.word = {0, 4, 5} := by
  constructor
  · decide
  · rintro ⟨r, path, context⟩
    rw [isolated_class r path] at context
    exact (by decide : before 6 isolated.word ≠ {0, 4, 5}) context

/-- Even an empty walk requires an executable starting word with the specified inventory. -/
theorem empty_walk_requires_complete_word :
    checkWalk automaton origin finish names 6 isolated.word [] = some (before 6 isolated.word) ∧
      checkWalk automaton origin finish names 6 [] [] = none ∧
      checkWalk automaton origin finish names 6 isolated.word.reverse [] = none := by
  decide

/-- Every named marker has the same viable context component, although the
two complete words are in distinct declared-flip classes. -/
theorem all_markers_collide :
    Complete finish names first ∧ Complete finish names isolated ∧
    (∀ e : Event, Connected automaton origin finish names e
      (before e first.word) (before e isolated.word)) ∧
    RunClass.ofRun first ≠ RunClass.ofRun isolated := by
  refine ⟨complete_runs.2.1, complete_runs.1, ?_, ?_⟩
  · intro e
    obtain ⟨witness, path, exactContext⟩ := markerwise_witness e
    rw [← exactContext]
    exact flips_project complete_runs.2.1 path e ((by decide : ∀ marker : Event, marker ∈ names) e)
  · intro same
    have equal := isolated_class first (RunClass.eq_iff_flips.mp same.symm)
    exact (by decide : first.word ≠ isolated.word) (congrArg Run.word equal)

/-- One representative cannot realize all the isolated run's exact contexts simultaneously. -/
theorem no_joint_witness :
    ¬ ∃ witness : Run automaton origin, Flips automaton origin first witness ∧
      ∀ e : Event, before e witness.word = before e isolated.word := by
  rintro ⟨witness, path, agree⟩
  have full := complete_runs.2.1.of_flips path
  have words := word_eq_of_before_eq (full.2.1.nodup_iff.mpr full.2.2)
    (full.2.1.trans complete_runs.1.2.1.symm) (fun e _ => agree e)
  exact all_markers_collide.2.2.2 ((RunClass.eq_iff_flips.mpr path).trans
    (congrArg RunClass.ofRun (Run.eq_of_word words)))

/-- Swapping the two C coordinates in the deleted vertices gives two
admitted vertices. Their sums rule out every additive threshold representation. -/
theorem no_additive_cap :
    ¬ ∃ (a b c : Nat → Int) (cap : Int), ∀ i ≤ 2, ∀ j ≤ 2, ∀ k ≤ 4,
      (allowed (i, j, k) ↔ a i + b j + c k ≤ cap) := by
  rintro ⟨a, b, c, cap, admission⟩
  have high₁ := mt (admission 1 (by decide) 0 (by decide) 1 (by decide)).mpr
    (by decide : ¬ allowed (1, 0, 1))
  have high₂ := mt (admission 2 (by decide) 1 (by decide) 3 (by decide)).mpr
    (by decide : ¬ allowed (2, 1, 3))
  have low₁ := (admission 1 (by decide) 0 (by decide) 3 (by decide)).mp (by decide)
  have low₂ := (admission 2 (by decide) 1 (by decide) 1 (by decide)).mp (by decide)
  omega

end Minerva.Experiments.RunKoszul.EndingCells.MarkerLiftingExamples

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.MarkerLiftingExamples.saturated' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.MarkerLiftingExamples.saturated

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.MarkerLiftingExamples.witnesses_connected' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.MarkerLiftingExamples.witnesses_connected

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.MarkerLiftingExamples.exact_contexts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.MarkerLiftingExamples.exact_contexts

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.MarkerLiftingExamples.isolated_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.MarkerLiftingExamples.isolated_class

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.MarkerLiftingExamples.all_markers_collide' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.MarkerLiftingExamples.all_markers_collide

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.MarkerLiftingExamples.markerwise_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.MarkerLiftingExamples.markerwise_witness

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.MarkerLiftingExamples.no_joint_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.MarkerLiftingExamples.no_joint_witness

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.MarkerLiftingExamples.no_additive_cap' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.MarkerLiftingExamples.no_additive_cap

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.MarkerLiftingExamples.projected_edge_has_no_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.MarkerLiftingExamples.projected_edge_has_no_lift

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.MarkerLiftingExamples.empty_walk_requires_complete_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.MarkerLiftingExamples.empty_walk_requires_complete_word
