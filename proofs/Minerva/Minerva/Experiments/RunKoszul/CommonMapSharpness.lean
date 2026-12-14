import Minerva.Experiments.RunKoszul.TerminalPrefixes

/-!
# A coherent missing triple for the map (1, 2, 1)

Three events advance under the same noninjective map. At both states 0 and 1
every distinct pair is declared. The identity event in `dabc` cannot cross
the last event at state 2. Each selected pair starts a representative, and
`a` also extends the singleton `d`. Thus a singleton test cannot certify apex
status for this map, and coherence on three labels does not supply global
declarations.
-/

namespace Minerva.Experiments.RunKoszul.EndingCells.CommonMapSharpness

inductive Event where
  | a | b | c | d
  deriving DecidableEq

open Event

/-- The map sends 0 to 1, 1 to 2, and 2 to 1. -/
def advance (state : Fin 3) : Fin 3 :=
  if state = 1 then 2 else 1

private def next (state : Fin 3) : Event → Fin 3
  | a | b | c => advance state
  | d => state

/-- Distinct events exchange at 0 and 1 only. -/
def automaton : Automaton (Fin 3) Event where
  step state event := some (next state event)
  declared state x y := state ≠ 2 ∧ x ≠ y
  symmetric := fun h => ⟨h.1, Ne.symm h.2⟩
  irreflexive := fun _ _ h => h.2 rfl
  square := by
    intro state x y _
    refine ⟨next (next state x) y, rfl, ?_⟩
    cases x <;> cases y <;> rfl

instance (state : Fin 3) (x y : Event) : Decidable (automaton.declared state x y) :=
  inferInstanceAs (Decidable (state ≠ 2 ∧ x ≠ y))

theorem base_steps (state : Fin 3) :
    automaton.step state a = some (advance state) ∧
    automaton.step state b = some (advance state) ∧
    automaton.step state c = some (advance state) :=
  ⟨rfl, rfl, rfl⟩

/-- The selected pair has no declaration at the third reachable state. -/
theorem base_pair_not_global : ¬ automaton.declared 2 a b := by decide

private theorem state_cases : ∀ state : Fin 3, state = 0 ∨ state = 1 ∨ state = 2 := by
  decide

private theorem inverse_at (state : Fin 3) : InverseCubeAt automaton state := by
  intro x middle y
  rcases state_cases state with rfl | rfl | rfl <;>
    cases x <;> cases middle <;> cases y <;>
    simp [UpperHalf, LowerHalf, automaton, next, advance]

theorem inverse : InverseCube automaton 0 := fun run => inverse_at run.target

private def run (word : List Event) : Run automaton 0 :=
  word.foldl (fun r event => r.snoc event (next r.target event) rfl) (Run.empty automaton 0)

theorem reachable (state : Fin 3) : ∃ r : Run automaton 0, r.target = state := by
  rcases state_cases state with rfl | rfl | rfl
  · exact ⟨run [], rfl⟩
  · exact ⟨run [a], rfl⟩
  · exact ⟨run [a, a], rfl⟩

def seed : Run automaton 0 := run [d, a, b, c]

/-- The positive run class used in the sharpness example. -/
abbrev seedClass : RunClass automaton 0 := RunClass.ofRun seed

/-- Every ordering has all declarations at the source and all residual
declarations after the first event. The final singleton executes from state 2. -/
theorem base_triple_coherent {x y z : Event} (ordered : [x, y, z].Perm [a, b, c]) :
    automaton.declared 0 x y ∧ automaton.declared 0 x z ∧
    automaton.declared 0 y z ∧ automaton.step 0 x = some 1 ∧
    automaton.declared 1 y z ∧ automaton.execute 0 [x, y, z] = some 1 := by
  have excludesIdentity : d ∉ [x, y, z] :=
    fun h => (by decide : d ∉ [a, b, c]) (ordered.mem_iff.mp h)
  have distinct := ordered.nodup_iff.mpr (by decide : ([a, b, c] : List Event).Nodup)
  cases x <;> cases y <;> cases z <;>
    simp_all [automaton, next, advance, Automaton.execute]

/-- The missing triple satisfies the same coherence predicate used by the
four-label prefix theorem. -/
theorem coherent_base : automaton.CoherentAt 0 {a, b, c} := by
  have executes (q : Fin 3) (word : List Event) :
      automaton.execute q word = some (word.foldl next q) := by
    induction word generalizing q with
    | nil => rfl
    | cons event rest ih => exact ih (next q event)
  intro initial nodup selected
  refine ⟨initial.foldl next 0, executes 0 initial, ?_⟩
  intro left leftIn right rightIn different leftRemains rightRemains
  cases initial with
  | nil => exact ⟨by decide, different⟩
  | cons event rest =>
    have eventIn := selected event List.mem_cons_self
    have leftNe : left ≠ event := fun eq => leftRemains (eq ▸ List.mem_cons_self)
    have rightNe : right ≠ event := fun eq => rightRemains (eq ▸ List.mem_cons_self)
    have order : [event, left, right].Perm [a, b, c] := by
      cases event <;> cases left <;> cases right <;> simp_all <;> decide
    have empty : rest = [] := by
      cases rest with
      | nil => rfl
      | cons extra rest =>
        exfalso
        have member : extra ∈ extra :: rest := List.mem_cons_self
        have extraSelected : extra ∈ [a, b, c] := by
          simpa using selected extra (List.mem_cons_of_mem _ member)
        have inOrder := order.mem_iff.mpr extraSelected
        simp at inOrder
        rcases inOrder with rfl | rfl | rfl
        · exact (List.nodup_cons.mp nodup).1 member
        · exact leftRemains (List.mem_cons_of_mem _ member)
        · exact rightRemains (List.mem_cons_of_mem _ member)
    subst rest
    obtain ⟨_, _, _, first, declaration, _⟩ := base_triple_coherent order
    change automaton.declared (next 0 event) left right
    rw [Option.some.inj first]
    exact declaration

private theorem prefix_witness {r : Run automaton 0} {initial tail : List Event}
    (path : Flips automaton 0 seed r) (distinct : initial.Nodup)
    (word : r.word = initial ++ tail) : seedClass.HasDistinctPrefix initial.toFinset :=
  ⟨r, initial, tail, (RunClass.eq_iff_flips.mpr path).symm, distinct, rfl, word⟩

private theorem singleton_and_pair_witnesses :
    seedClass.HasDistinctPrefix {a} ∧
    seedClass.HasDistinctPrefix {a, b} ∧ seedClass.HasDistinctPrefix {a, c} ∧
    seedClass.HasDistinctPrefix {b, c} ∧ seedClass.HasDistinctPrefix {a, d} := by
  have toAdbc : Flips automaton 0 seed (run [a, d, b, c]) :=
    .single <| .swap (run []) d a [b, c] (by decide) rfl rfl
  have toAbdc : Flips automaton 0 seed (run [a, b, d, c]) :=
    toAdbc.tail <| .swap (run [a]) d b [c] (by decide) rfl rfl
  have toAdcb : Flips automaton 0 seed (run [a, d, c, b]) :=
    toAdbc.tail <| .swap (run [a, d]) b c [] (by decide) rfl rfl
  have toAcdb : Flips automaton 0 seed (run [a, c, d, b]) :=
    toAdcb.tail <| .swap (run [a]) d c [b] (by decide) rfl rfl
  have toDbac : Flips automaton 0 seed (run [d, b, a, c]) :=
    .single <| .swap (run [d]) a b [c] (by decide) rfl rfl
  have toDbca : Flips automaton 0 seed (run [d, b, c, a]) :=
    toDbac.tail <| .swap (run [d, b]) a c [] (by decide) rfl rfl
  have toBdca : Flips automaton 0 seed (run [b, d, c, a]) :=
    toDbca.tail <| .swap (run []) d b [c, a] (by decide) rfl rfl
  have toBcda : Flips automaton 0 seed (run [b, c, d, a]) :=
    toBdca.tail <| .swap (run [b]) d c [a] (by decide) rfl rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact prefix_witness (initial := [a]) (tail := [d, b, c]) toAdbc (by decide) rfl
  · exact prefix_witness (initial := [a, b]) (tail := [d, c]) toAbdc (by decide) rfl
  · exact prefix_witness (initial := [a, c]) (tail := [d, b]) toAcdb (by decide) rfl
  · exact prefix_witness (initial := [b, c]) (tail := [d, a]) toBcda (by decide) rfl
  · exact prefix_witness (initial := [a, d]) (tail := [b, c]) toAdbc (by decide) rfl

private theorem d_not_terminal : ¬ OccurrenceEndable seed d 0 :=
  (terminalSweep_eq_none_iff inverse (base := Run.empty automaton 0)
    (run := seed) (event := d) (suffix := [a, b, c]) rfl).mp (by decide)

/-- Any order of the three selected events at the start would put the unique
identity occurrence last, which the blocked sweep rules out. -/
theorem no_base_triple_prefix : ¬ seedClass.HasDistinctPrefix {a, b, c} := by
  rintro ⟨r, initial, tail, sameClass, distinct, labels, word⟩
  have ordered : initial.Perm [a, b, c] :=
    List.perm_of_nodup_nodup_toFinset_eq distinct (by decide) labels
  have path := RunClass.eq_iff_flips.mp sameClass.symm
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

/-- The actual first event `a` extends each other singleton, including `d`.
The declared starting pair `bc` witnesses the first failed arity. -/
theorem singleton_test_sharpness :
    seedClass.HasDistinctPrefix {a} ∧
    (∀ other, other ≠ a → automaton.declared 0 a other ∧
      seedClass.HasDistinctPrefix {a, other}) ∧
    (automaton.declared 0 b c ∧ seedClass.HasDistinctPrefix {b, c}) ∧
    ¬ seedClass.HasDistinctPrefix {a, b, c} := by
  obtain ⟨first, ab, ac, bc, ad⟩ := singleton_and_pair_witnesses
  refine ⟨first, ?_, ⟨by decide, bc⟩, no_base_triple_prefix⟩
  intro other different
  cases other with
  | a => exact (different rfl).elim
  | b => exact ⟨by decide, ab⟩
  | c => exact ⟨by decide, ac⟩
  | d => exact ⟨by decide, ad⟩

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.CommonMapSharpness.base_steps' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms base_steps
/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.CommonMapSharpness.base_pair_not_global' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms base_pair_not_global
/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.CommonMapSharpness.inverse' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms inverse
/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.CommonMapSharpness.reachable' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms reachable
/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.CommonMapSharpness.base_triple_coherent' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms base_triple_coherent
/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.CommonMapSharpness.coherent_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coherent_base
/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.CommonMapSharpness.no_base_triple_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms no_base_triple_prefix
/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.CommonMapSharpness.singleton_test_sharpness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms singleton_test_sharpness

end Minerva.Experiments.RunKoszul.EndingCells.CommonMapSharpness
