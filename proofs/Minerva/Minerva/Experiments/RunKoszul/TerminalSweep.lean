import Minerva.Experiments.RunKoszul.InverseEndings
import Mathlib.Data.List.Induction

/-!
# Direct terminal sweeps

A sweep scans the suffix following one selected occurrence. At each stage it
checks the declaration at the current state and advances along the crossed
event. Its states are computed with the selected occurrence omitted. The
reachable inverse cube law, via completeness of the ending graph, makes this
direct scan complete for the actual final occurrence of a label.
-/

namespace Minerva.Experiments.RunKoszul.EndingCells

universe u v

variable {State : Type u} {Event : Type v}
variable {A : Automaton State Event} {source : State}

/-- An occurrence is named by its label and the number of equal labels preceding
it. A terminal representative witnesses this same ordinal at its final position. -/
def OccurrenceEndable [DecidableEq Event] (run : Run A source) (event : Event) (ordinal : Nat) :
    Prop :=
  ∃ head last : Run A source, last.word = head.word ++ [event] ∧
    Flips A source run last ∧ head.word.count event = ordinal

/-- Only the rightmost copy of a label can be the final occurrence. This uses
multiplicity preservation alone and holds before inverse cube admission. -/
theorem occurrenceEndable_iff_ending [DecidableEq Event]
    {base run : Run A source} {event : Event} {suffix : List Event}
    (word : run.word = base.word ++ event :: suffix) :
    OccurrenceEndable run event (base.word.count event) ↔
      event ∉ suffix ∧ ∃ head, Snoc head event (RunClass.ofRun run) := by
  have counts {head last : Run A source} (lastWord : last.word = head.word ++ [event])
      (path : Flips A source run last) :
      head.word.count event = base.word.count event + suffix.count event := by
    have same := (flips_perm path).count_eq event
    simp only [word, lastWord, List.count_append, List.count_cons_self, List.count_nil] at same
    omega
  constructor
  · rintro ⟨head, last, lastWord, path, ordinal⟩
    have zero : suffix.count event = 0 := by
      have count := counts lastWord path
      omega
    exact ⟨List.count_eq_zero.mp zero, RunClass.ofRun head,
      (RunClass.eq_iff_flips.mpr path).symm ▸ Snoc.of_word head last lastWord⟩
  · rintro ⟨rightmost, _, head, target, step, _, same⟩
    have path := RunClass.eq_iff_flips.mp same.symm
    exact ⟨head, head.snoc event target step, rfl, path, by
      simpa [List.count_eq_zero_of_not_mem rightmost] using counts rfl path⟩

section DecidableDeclarations

variable (A) [∀ state a b, Decidable (A.declared state a b)]

/-- Sweep the selected event across a suffix. On success return the state reached
after crossing the suffix, just before executing the selected event. -/
def terminalSweep (event : Event) : State → List Event → Option State
  | state, [] => some state
  | state, crossed :: tail =>
    if A.declared state event crossed then
      A.step state crossed >>= fun next => terminalSweep event next tail
    else none

variable {A}

private theorem terminalSweep_append (event : Event) (state : State) (first last : List Event) :
    terminalSweep A event state (first ++ last) =
      (terminalSweep A event state first >>= fun next => terminalSweep A event next last) := by
  induction first generalizing state with
  | nil => rfl
  | cons crossed first ih =>
    simp only [List.cons_append, terminalSweep]
    split
    · cases A.step state crossed <;> simp [ih]
    · rfl

/-- No distinctness check must be trusted at the call site. Any later copy of the
selected label blocks the scan, by irreflexivity of the declarations. -/
theorem terminalSweep_rightmost {state target : State} {event : Event} {suffix : List Event}
    (success : terminalSweep A event state suffix = some target) : event ∉ suffix := by
  induction suffix generalizing state with
  | nil => simp
  | cons crossed tail ih =>
    rw [terminalSweep] at success
    split at success
    next declared =>
      cases step : A.step state crossed with
      | none => simp [step] at success
      | some next =>
        have rest : terminalSweep A event next tail = some target := by simpa [step] using success
        have distinct : event ≠ crossed := fun same => A.irreflexive state event (same ▸ declared)
        simp [distinct, ih rest]
    next => simp at success

/-- A successful scan gives a real residual run and its actual extension to the
original class. The soundness proof uses only the squares crossed by the scan. -/
theorem terminalSweep_sound {base run : Run A source} {event : Event}
    {suffix : List Event} {target : State}
    (word : run.word = base.word ++ event :: suffix)
    (success : terminalSweep A event base.target suffix = some target) :
    ∃ residual : Run A source, residual.word = base.word ++ suffix ∧ residual.target = target ∧
      Snoc (RunClass.ofRun residual) event (RunClass.ofRun run) := by
  induction suffix generalizing base run with
  | nil =>
    exact ⟨base, by simp, Option.some.inj success, Snoc.of_word base run word⟩
  | cons crossed tail ih =>
    rw [terminalSweep] at success
    split at success
    next declared =>
      obtain ⟨top, first, second⟩ := A.square declared
      cases step : A.step base.target crossed with
      | none => simp [step] at success
      | some next =>
        let extended := base.snoc crossed next step
        have rest : terminalSweep A event extended.target tail = some target := by
          simpa [step, extended, Run.snoc] using success
        have order (a b : Event)
            (squareSide : (A.step base.target a >>= fun after => A.step after b) = some top) :
            A.execute base.target (a :: b :: tail) = A.execute top tail := by
          change (A.step base.target a).bind (fun next =>
            (A.step next b).bind (fun after => A.execute after tail)) = _
          rw [← Option.bind_assoc]
          change ((A.step base.target a >>= fun next => A.step next b) >>=
            fun after => A.execute after tail) = _
          rw [squareSide]
          rfl
        have original : A.execute top tail = some run.target := by
          have executes := run.executed
          rw [word, execute_append, base.executed] at executes
          change A.execute base.target (event :: crossed :: tail) = _ at executes
          exact (order event crossed first).symm.trans executes
        have flippedWord : extended.word ++ event :: tail = base.word ++ crossed :: event :: tail := by
          simp [extended, Run.snoc, List.append_assoc]
        let flipped : Run A source := ⟨extended.word ++ event :: tail, run.target, by
          rw [flippedWord, execute_append, base.executed]
          change A.execute base.target (crossed :: event :: tail) = _
          exact (order crossed event second).trans original⟩
        have flip : Flip A source run flipped := .swap base event crossed tail declared word flippedWord
        obtain ⟨residual, residualWord, residualTarget, extension⟩ :=
          ih (base := extended) (run := flipped) rfl rest
        have sameClass := RunClass.eq_iff_flips.mpr (Relation.ReflTransGen.single flip)
        exact ⟨residual, by simpa [extended, Run.snoc, List.append_assoc] using residualWord,
          residualTarget, sameClass.symm ▸ extension⟩
    next => simp at success

/-- An ending cell for the selected label forces the direct sweep of its
rightmost copy to succeed. Each step of the reverse induction uses a real
terminal edge between the given ending and the last event of the current word. -/
theorem terminalSweep_complete (inverse : InverseCube A source)
    {base run : Run A source} {event : Event} {suffix : List Event}
    {head : RunClass A source}
    (word : run.word = base.word ++ event :: suffix) (rightmost : event ∉ suffix)
    (ending : Snoc head event (RunClass.ofRun run)) :
    terminalSweep A event base.target suffix = some head.target := by
  induction suffix using List.reverseRecOn generalizing run head with
  | nil =>
    have actual := Snoc.of_word base run word
    have same := snoc_right_cancel inverse actual ending
    exact congrArg (fun C : RunClass A source => some C.target) same
  | append_singleton earlier crossed ih =>
    have splitWord : run.word = (base.word ++ event :: earlier) ++ [crossed] := by
      simpa only [List.append_assoc, List.cons_append] using word
    obtain ⟨before, beforeWord, _⟩ := run.exists_snoc splitWord
    have actual : Snoc (RunClass.ofRun before) crossed (RunClass.ofRun run) :=
      Snoc.of_word before run (by rwa [beforeWord])
    let last : EndingCell (RunClass.ofRun run) := ⟨_, crossed, actual⟩
    let selected : EndingCell (RunClass.ofRun run) := ⟨head, event, ending⟩
    have distinct : last ≠ selected := by
      intro same
      have label : crossed = event := congrArg EndingCell.event same
      exact rightmost (by simp [label])
    obtain ⟨edge⟩ := (inverse_endings inverse _).2 distinct
    have ran : terminalSweep A event base.target earlier = some edge.base.target :=
      ih beforeWord (fun member => rightmost (by simp [member])) edge.leftPrefix
    have declared : A.declared edge.base.target event crossed := edge.declared
    have step : A.step edge.base.target crossed = some head.target := edge.rightPrefix.target
    rw [terminalSweep_append, ran]
    change terminalSweep A event edge.base.target [crossed] = _
    simp [terminalSweep, declared, step]

/-- The result of a successful scan agrees with the actual terminal head of
the selected occurrence. -/
theorem terminalSweep_eq_some_iff (inverse : InverseCube A source)
    {base run : Run A source} {event : Event} {suffix : List Event} {target : State}
    (word : run.word = base.word ++ event :: suffix) :
    terminalSweep A event base.target suffix = some target ↔
      event ∉ suffix ∧ ∃ head, Snoc head event (RunClass.ofRun run) ∧ head.target = target := by
  constructor
  · intro success
    obtain ⟨residual, _, targetEq, ending⟩ := terminalSweep_sound word success
    exact ⟨terminalSweep_rightmost success, RunClass.ofRun residual, ending, targetEq⟩
  · rintro ⟨rightmost, head, ending, targetEq⟩
    rw [terminalSweep_complete inverse word rightmost ending, targetEq]

/-- Both success and the resulting state are invariant between representatives
when the split names the same ordinal copy of the selected label. -/
theorem terminalSweep_eq_of_flips [DecidableEq Event] (inverse : InverseCube A source)
    {firstBase lastBase first last : Run A source} {event : Event}
    {firstSuffix lastSuffix : List Event}
    (firstWord : first.word = firstBase.word ++ event :: firstSuffix)
    (lastWord : last.word = lastBase.word ++ event :: lastSuffix)
    (ordinal : firstBase.word.count event = lastBase.word.count event)
    (path : Flips A source first last) :
    terminalSweep A event firstBase.target firstSuffix =
      terminalSweep A event lastBase.target lastSuffix := by
  have multiplicity := (flips_perm path).count_eq event
  simp only [firstWord, lastWord, List.count_append, List.count_cons_self] at multiplicity
  have remaining : firstSuffix.count event = lastSuffix.count event := by omega
  have rightmost : (event ∉ firstSuffix) ↔ (event ∉ lastSuffix) := by
    rw [← List.count_eq_zero, ← List.count_eq_zero, remaining]
  apply Option.ext
  intro target
  rw [terminalSweep_eq_some_iff inverse firstWord, terminalSweep_eq_some_iff inverse lastWord,
    rightmost, RunClass.eq_iff_flips.mpr path]

/-- Successful sweeps recognize exactly the endable named occurrences from an
executable split. The ordinal is local to the current word. -/
theorem terminalSweep_iff_occurrenceEndable [DecidableEq Event]
    (inverse : InverseCube A source)
    {base run : Run A source} {event : Event} {suffix : List Event}
    (word : run.word = base.word ++ event :: suffix) :
    (terminalSweep A event base.target suffix).isSome ↔
      OccurrenceEndable run event (base.word.count event) := by
  rw [occurrenceEndable_iff_ending word]
  constructor
  · intro success
    obtain ⟨target, ran⟩ := Option.isSome_iff_exists.mp success
    obtain ⟨residual, _, _, extension⟩ := terminalSweep_sound word ran
    exact ⟨terminalSweep_rightmost ran, RunClass.ofRun residual, extension⟩
  · rintro ⟨rightmost, head, ending⟩
    rw [terminalSweep_complete inverse word rightmost ending]
    rfl

/-- Erasing a successfully swept occurrence gives equivalent residual runs in
any two representatives with the same selected ordinal. -/
theorem terminalSweep_erasure_flips [DecidableEq Event] (inverse : InverseCube A source)
    {firstBase lastBase first last : Run A source} {event : Event}
    {firstSuffix lastSuffix : List Event} {target : State}
    (firstWord : first.word = firstBase.word ++ event :: firstSuffix)
    (lastWord : last.word = lastBase.word ++ event :: lastSuffix)
    (ordinal : firstBase.word.count event = lastBase.word.count event)
    (path : Flips A source first last)
    (success : terminalSweep A event firstBase.target firstSuffix = some target) :
    ∃ firstResidual lastResidual : Run A source,
      firstResidual.word = firstBase.word ++ firstSuffix ∧
      lastResidual.word = lastBase.word ++ lastSuffix ∧
      Flips A source firstResidual lastResidual := by
  have scans := terminalSweep_eq_of_flips inverse firstWord lastWord ordinal path
  obtain ⟨left, leftWord, _, leftEnd⟩ := terminalSweep_sound firstWord success
  obtain ⟨right, rightWord, _, rightEnd⟩ := terminalSweep_sound lastWord (scans.symm.trans success)
  have totals := RunClass.eq_iff_flips.mpr path
  exact ⟨left, right, leftWord, rightWord,
    RunClass.eq_iff_flips.mp (snoc_right_cancel inverse (totals ▸ leftEnd) rightEnd)⟩

/-- A blocked scan rules out a terminal representative for the selected ordinal. -/
theorem terminalSweep_eq_none_iff [DecidableEq Event]
    (inverse : InverseCube A source)
    {base run : Run A source} {event : Event} {suffix : List Event}
    (word : run.word = base.word ++ event :: suffix) :
    terminalSweep A event base.target suffix = none ↔
      ¬ OccurrenceEndable run event (base.word.count event) := by
  rw [← terminalSweep_iff_occurrenceEndable inverse word]
  simp

end DecidableDeclarations

end Minerva.Experiments.RunKoszul.EndingCells

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.occurrenceEndable_iff_ending' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.occurrenceEndable_iff_ending

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.terminalSweep_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.terminalSweep_sound

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.terminalSweep_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.terminalSweep_complete

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.terminalSweep_eq_some_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.terminalSweep_eq_some_iff

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.terminalSweep_eq_of_flips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.terminalSweep_eq_of_flips

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.terminalSweep_iff_occurrenceEndable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.terminalSweep_iff_occurrenceEndable

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.terminalSweep_eq_none_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.terminalSweep_eq_none_iff

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.terminalSweep_erasure_flips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.terminalSweep_erasure_flips
