import Minerva.Experiments.RunKoszul.TerminalSweep
import Mathlib.Data.Finset.Card

/-!
# Terminal erasure for distinct prefixes

An actual terminal occurrence can be erased while retaining a distinct prefix
that excludes its label or uses an earlier copy. Induction on the class length
then reduces a family of facet-prefix witnesses to classes where every possible
final event is a selected label occurring only once.
-/

namespace Minerva.Experiments.RunKoszul.EndingCells

universe u v

variable {State : Type u} {Event : Type v}
variable {A : Automaton State Event} {source : State}

theorem Run.exists_append_prefix (r : Run A source) {initial suffix : List Event}
    (word : r.word = initial ++ suffix) : ∃ base : Run A source, base.word = initial := by
  have executed := r.executed
  rw [word, execute_append] at executed
  cases ran : A.execute source initial with
  | none => simp [ran] at executed
  | some target => exact ⟨⟨initial, target, ran⟩, rfl⟩

/-- Each ordering of a subset executes, and each pair among the remaining
labels is declared at the resulting state. Single-label extensions of the
ordering also witness enabledness of every remaining label. -/
def Automaton.CoherentAt (A : Automaton State Event) (state : State) (events : Finset Event) : Prop :=
  ∀ (initial : List Event), initial.Nodup → (∀ event ∈ initial, event ∈ events) →
    ∃ target, A.execute state initial = some target ∧
      ∀ a ∈ events, ∀ b ∈ events, a ≠ b → a ∉ initial → b ∉ initial → A.declared target a b

variable [DecidableEq Event]

/-- The class has a representative whose initial segment lists precisely these
events, with each label used once. -/
def RunClass.HasDistinctPrefix (total : RunClass A source) (events : Finset Event) : Prop :=
  ∃ (run : Run A source) (initial suffix : List Event), RunClass.ofRun run = total ∧
    initial.Nodup ∧ initial.toFinset = events ∧ run.word = initial ++ suffix

/-- Any prefix witnessed in a head class survives its actual terminal extension. -/
theorem RunClass.HasDistinctPrefix.of_snoc {head total : RunClass A source} {event : Event}
    {events : Finset Event} (witness : head.HasDistinctPrefix events)
    (ending : Snoc head event total) : total.HasDistinctPrefix events := by
  obtain ⟨run, word, tail, same, distinct, labels, split⟩ := witness
  obtain ⟨step, sameTotal⟩ := ending.of_representative same
  exact ⟨run.snoc event total.target step, word, tail ++ [event], sameTotal,
    distinct, labels, by simp [Run.snoc, split, List.append_assoc]⟩

variable [∀ state a b, Decidable (A.declared state a b)]

/-- Erasing a terminal event preserves a distinct prefix if the event is
excluded from the prefix or if another copy survives in the head. In either
case the rightmost copy is outside every witness of the given prefix. -/
theorem RunClass.HasDistinctPrefix.erase_terminal (inverse : InverseCube A source)
    {head total : RunClass A source} {event : Event} {events : Finset Event}
    (witness : total.HasDistinctPrefix events) (ending : Snoc head event total)
    (outside : event ∉ events ∨ ∃ run : Run A source, RunClass.ofRun run = head ∧ event ∈ run.word) :
    head.HasDistinctPrefix events := by
  obtain ⟨run, word, tail, same, distinct, labels, split⟩ := witness
  obtain ⟨before, step, lastStep, sameHead, sameTotal⟩ := ending
  have path := RunClass.eq_iff_flips.mp (same.trans sameTotal.symm)
  have count := (flips_perm path).count_eq event
  simp only [Run.snoc, split, List.count_append, List.count_cons_self, List.count_nil] at count
  have inTail : event ∈ tail := by
    by_contra absent
    have emptyCount := List.count_eq_zero_of_not_mem absent
    rcases outside with excluded | ⟨otherHead, represents, repeated⟩
    · have notInWord : event ∉ word := by simpa [← labels] using excluded
      have emptyPrefix := List.count_eq_zero_of_not_mem notInWord
      omega
    · have headPerm := flips_perm (RunClass.eq_iff_flips.mp (sameHead.trans represents.symm))
      have positive := List.count_pos_iff.mpr repeated
      have sameCount := headPerm.count_eq event
      have atMostOne := List.nodup_iff_count_le_one.mp distinct event
      omega
  have inReverse : event ∈ tail.reverse := by simpa using inTail
  obtain ⟨right, left, reversed, rightmost⟩ := List.eq_append_cons_of_mem inReverse
  have tailSplit : tail = left.reverse ++ event :: right.reverse := by
    simpa [List.reverse_append, List.reverse_cons, List.append_assoc]
      using congrArg List.reverse reversed
  have runSplit : run.word = (word ++ left.reverse) ++ event :: right.reverse := by
    simp [split, tailSplit, List.append_assoc]
  obtain ⟨base, baseWord⟩ := run.exists_append_prefix runSplit
  rw [← baseWord] at runSplit
  have actualEnding : Snoc head event (RunClass.ofRun run) :=
    same.symm ▸ ⟨before, step, lastStep, sameHead, sameTotal⟩
  have scanned := terminalSweep_complete inverse runSplit (by simpa using rightmost) actualEnding
  obtain ⟨residual, residualWord, _, residualEnding⟩ := terminalSweep_sound runSplit scanned
  have residualClass := snoc_right_cancel inverse residualEnding actualEnding
  exact ⟨residual, word, left.reverse ++ right.reverse, residualClass, distinct, labels,
    by simpa [baseWord, List.append_assoc] using residualWord⟩

/-- It suffices to realize the full prefix in classes where every possible
terminal event is selected and has no earlier copy. Every other ending can
be erased without losing a facet prefix and restored after realizing the full
prefix in the shorter class. -/
theorem hasDistinctPrefix_of_terminal_reduced (inverse : InverseCube A source)
    {selected : Finset Event}
    (reduced : ∀ total : RunClass A source,
      (∀ event ∈ selected, total.HasDistinctPrefix (selected.erase event)) →
      (∀ (run head : Run A source) (event : Event), RunClass.ofRun run = total →
        run.word = head.word ++ [event] → event ∈ selected ∧ event ∉ head.word) →
      total.HasDistinctPrefix selected)
    {total : RunClass A source}
    (facets : ∀ event ∈ selected, total.HasDistinctPrefix (selected.erase event)) :
    total.HasDistinctPrefix selected := by
  classical
  generalize length : total.length = n
  induction n using Nat.strongRecOn generalizing total with
  | ind n ih =>
    by_cases removable : ∃ (run head : Run A source) (event : Event),
        RunClass.ofRun run = total ∧ run.word = head.word ++ [event] ∧
        (event ∉ selected ∨ event ∈ head.word)
    · obtain ⟨run, head, event, same, word, removable⟩ := removable
      have ending : Snoc (RunClass.ofRun head) event total := same ▸ Snoc.of_word head run word
      have shorter : (RunClass.ofRun head).length < n := by
        rw [← length, ending.length]
        exact Nat.lt_succ_self _
      have remaining (omitted : Event) (member : omitted ∈ selected) :
          (RunClass.ofRun head).HasDistinctPrefix (selected.erase omitted) := by
        apply (facets omitted member).erase_terminal inverse ending
        rcases removable with excluded | repeated
        · exact .inl fun inside => excluded (Finset.mem_of_mem_erase inside)
        · exact .inr ⟨head, rfl, repeated⟩
      exact (ih (RunClass.ofRun head).length shorter remaining rfl).of_snoc ending
    · refine reduced total facets fun run head event same word => ⟨?_, ?_⟩
      · by_contra outside
        exact removable ⟨run, head, event, same, word, .inl outside⟩
      · intro repeated
        exact removable ⟨run, head, event, same, word, .inr repeated⟩

end Minerva.Experiments.RunKoszul.EndingCells

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.Run.exists_append_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.Run.exists_append_prefix

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.RunClass.HasDistinctPrefix.of_snoc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.RunClass.HasDistinctPrefix.of_snoc
/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.RunClass.HasDistinctPrefix.erase_terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.RunClass.HasDistinctPrefix.erase_terminal
/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.hasDistinctPrefix_of_terminal_reduced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.hasDistinctPrefix_of_terminal_reduced
