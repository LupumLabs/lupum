import Minerva.Experiments.RunKoszul.TerminalSweep

/-!
# The arity-two sharpness example

The three cycle events have a coherent triple at zero and all three
starting pair witnesses in the class of `dabc`. The identity event
cannot sweep past the third cycle step, so no ordering of the triple
can be a prefix of that class.
-/

namespace Minerva.Experiments.RunKoszul.EndingCells.TerminalSweepSharpness

inductive State where
  | zero | one | two
  deriving DecidableEq

inductive Event where
  | a | b | c | d
  deriving DecidableEq

open State Event

private def advance : State → State
  | zero => one
  | one => two
  | two => zero

private def next (state : State) : Event → State
  | a | b | c => advance state
  | d => state

/-- All distinct pairs are declared at zero and one. -/
def automaton : Automaton State Event where
  step state event := some (next state event)
  declared state x y := state ≠ two ∧ x ≠ y
  symmetric := fun h => ⟨h.1, Ne.symm h.2⟩
  irreflexive := fun _ _ h => h.2 rfl
  square := by
    intro state x y _
    refine ⟨next (next state x) y, rfl, ?_⟩
    cases x <;> cases y <;> rfl

instance (state : State) (x y : Event) : Decidable (automaton.declared state x y) :=
  inferInstanceAs (Decidable (state ≠ two ∧ x ≠ y))

theorem inverse_at (state : State) : InverseCubeAt automaton state := by
  intro x middle y
  cases state <;> cases x <;> cases middle <;> cases y <;>
    simp [UpperHalf, LowerHalf, automaton, next, advance]

theorem inverse : InverseCube automaton zero := fun run => inverse_at run.target

private def run (word : List Event) : Run automaton zero :=
  word.foldl (fun r event => r.snoc event (next r.target event) rfl) (Run.empty automaton zero)

theorem reachable (state : State) : ∃ r : Run automaton zero, r.target = state := by
  cases state with
  | zero => exact ⟨run [], rfl⟩
  | one => exact ⟨run [a], rfl⟩
  | two => exact ⟨run [a, a], rfl⟩

/-- The positive-length seed returns to zero. -/
def seed : Run automaton zero := run [d, a, b, c]

/-- Every ordering of the triple has the base and residual declarations
needed for coherence. The last singleton executes from state two. -/
theorem base_triple_coherent {x y z : Event} (ordered : [x, y, z].Perm [a, b, c]) :
    automaton.declared zero x y ∧ automaton.declared zero x z ∧
    automaton.declared zero y z ∧ automaton.step zero x = some one ∧
    automaton.declared one y z ∧ automaton.execute zero [x, y, z] = some zero := by
  have excludesLoop : d ∉ [x, y, z] :=
    fun h => (by decide : d ∉ [a, b, c]) (ordered.mem_iff.mp h)
  have distinct := ordered.nodup_iff.mpr (by decide : ([a, b, c] : List Event).Nodup)
  cases x <;> cases y <;> cases z <;>
    simp_all [automaton, next, advance, Automaton.execute]

/-- Actual paths witness each base pair as a starting prefix. The seed
itself starts with the declared pair `da`. -/
theorem base_pair_witnesses :
    (∃ r : Run automaton zero, r.word = [a, b, d, c] ∧ Flips automaton zero seed r) ∧
    (∃ r : Run automaton zero, r.word = [a, c, d, b] ∧ Flips automaton zero seed r) ∧
    (∃ r : Run automaton zero, r.word = [b, c, d, a] ∧ Flips automaton zero seed r) := by
  have toAdbc : Flips automaton zero seed (run [a, d, b, c]) :=
    .single <| .swap (run []) d a [b, c] (by decide) rfl rfl
  have toAbdc : Flips automaton zero seed (run [a, b, d, c]) :=
    toAdbc.tail <| .swap (run [a]) d b [c] (by decide) rfl rfl
  have toAdcb : Flips automaton zero seed (run [a, d, c, b]) :=
    toAdbc.tail <| .swap (run [a, d]) b c [] (by decide) rfl rfl
  have toAcdb : Flips automaton zero seed (run [a, c, d, b]) :=
    toAdcb.tail <| .swap (run [a]) d c [b] (by decide) rfl rfl
  have toDbac : Flips automaton zero seed (run [d, b, a, c]) :=
    .single <| .swap (run [d]) a b [c] (by decide) rfl rfl
  have toDbca : Flips automaton zero seed (run [d, b, c, a]) :=
    toDbac.tail <| .swap (run [d, b]) a c [] (by decide) rfl rfl
  have toBdca : Flips automaton zero seed (run [b, d, c, a]) :=
    toDbca.tail <| .swap (run []) d b [c, a] (by decide) rfl rfl
  have toBcda : Flips automaton zero seed (run [b, c, d, a]) :=
    toBdca.tail <| .swap (run [b]) d c [a] (by decide) rfl rfl
  exact ⟨⟨_, rfl, toAbdc⟩, ⟨_, rfl, toAcdb⟩, ⟨_, rfl, toBcda⟩⟩

/-- The sweep crosses the first two cycle events and meets a missing
declaration for the third event at state two. -/
theorem sweep_stops_at_two :
    terminalSweep automaton d zero [a, b] = some two ∧
    ¬ automaton.declared two d c ∧ terminalSweep automaton d zero [a, b, c] = none := by
  decide

theorem d_not_terminal : ¬ OccurrenceEndable seed d 0 :=
  (terminalSweep_eq_none_iff inverse (base := Run.empty automaton zero)
    (run := seed) (event := d) (suffix := [a, b, c]) rfl).mp sweep_stops_at_two.2.2

/-- A prefix with one copy of each cycle event would leave the single
identity occurrence as the last event, which the sweep excludes. -/
theorem no_base_triple_prefix {r : Run automaton zero}
    (path : Flips automaton zero seed r) {initial tail : List Event}
    (ordered : initial.Perm [a, b, c]) : r.word ≠ initial ++ tail := by
  intro word
  have same := flips_perm path
  have length := same.length_eq
  rw [word, List.length_append] at length
  change 4 = initial.length + tail.length at length
  have prefixLength : initial.length = 3 := ordered.length_eq
  have tailLength : tail.length = 1 := by omega
  obtain ⟨last, rfl⟩ := List.length_eq_one_iff.mp tailLength
  have lastOccurs : d ∈ initial ++ [last] := by
    rw [← word]
    exact same.mem_iff.mp (by decide)
  have outside : d ∉ initial := fun h => (by decide : d ∉ [a, b, c]) (ordered.mem_iff.mp h)
  have lastIsD : d = last :=
    List.mem_singleton.mp ((List.mem_append.mp lastOccurs).resolve_left outside)
  subst last
  obtain ⟨head, headWord, _⟩ := r.exists_snoc word
  refine d_not_terminal ⟨head, r, by simpa only [headWord] using word, path, ?_⟩
  rw [headWord, ordered.count_eq d]
  rfl

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.TerminalSweepSharpness.inverse_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms inverse_at
/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.TerminalSweepSharpness.inverse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms inverse
/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.TerminalSweepSharpness.reachable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms reachable
/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.TerminalSweepSharpness.base_triple_coherent' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms base_triple_coherent
/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.TerminalSweepSharpness.base_pair_witnesses' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms base_pair_witnesses
/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.TerminalSweepSharpness.sweep_stops_at_two' does not depend on any axioms -/
#guard_msgs in
#print axioms sweep_stops_at_two
/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.TerminalSweepSharpness.d_not_terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms d_not_terminal
/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.TerminalSweepSharpness.no_base_triple_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms no_base_triple_prefix

end Minerva.Experiments.RunKoszul.EndingCells.TerminalSweepSharpness
