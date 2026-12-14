import Minerva.Experiments.RunKoszul.CommonNoninjectiveDeclarations
import Minerva.Experiments.RunKoszul.TerminalPrefixes
import Mathlib.Logic.Function.Iterate

/-!
# Exact prefixes for the common map (1, 2, 1)

Terminal erasure leaves a class in which every selected label occurs exactly
once and ends a representative. Sweeping two different selected occurrences
from one facet witness starts their outsider scans at the same recurrent state.
That forces declarations which make a final outsider removable.
-/

namespace Minerva.Experiments.RunKoszul.EndingCells

universe u v

private theorem erase_card_gt_one {Event : Type v} [DecidableEq Event]
    {selected : Finset Event} (size : 2 < selected.card) {omitted : Event}
    (member : omitted ∈ selected) : 1 < (selected.erase omitted).card := by
  rw [Finset.card_erase_of_mem member]
  omega

section Runs

variable {State : Type u} {Event : Type v} [DecidableEq Event]
variable {A : Automaton State Event} {source : State}

/-- A facet witness must end in its omitted label when every possible
terminal event is selected and occurs only once. -/
private theorem facet_ends_in_omitted {selected : Finset Event} {total : RunClass A source}
    (size : 2 < selected.card)
    (facets : ∀ event ∈ selected, total.HasDistinctPrefix (selected.erase event))
    (reduced : ∀ (run head : Run A source) (event : Event), RunClass.ofRun run = total →
      run.word = head.word ++ [event] → event ∈ selected ∧ event ∉ head.word)
    {omitted : Event} (member : omitted ∈ selected) :
    ∃ (run head : Run A source) (initial middle : List Event), RunClass.ofRun run = total ∧
      initial.Nodup ∧ initial.toFinset = selected.erase omitted ∧
      head.word = initial ++ middle ∧ run.word = head.word ++ [omitted] ∧ omitted ∉ head.word := by
  obtain ⟨run, initial, tail, same, distinct, labels, word⟩ := facets omitted member
  obtain ⟨other, otherMember⟩ :=
    Finset.card_pos.mp (by have := erase_card_gt_one size member; omega :
      0 < (selected.erase omitted).card)
  have otherNe : other ≠ omitted := (Finset.mem_erase.mp otherMember).1
  obtain ⟨witness, otherInitial, _, witnessClass, _, otherLabels, witnessWord⟩ :=
    facets other (Finset.mem_of_mem_erase otherMember)
  have inOther : omitted ∈ otherInitial := by
    rw [← List.mem_toFinset, otherLabels, Finset.mem_erase]
    exact ⟨otherNe.symm, member⟩
  have inWitness : omitted ∈ witness.word := by simp [witnessWord, inOther]
  have present := (flips_perm (RunClass.eq_iff_flips.mp (witnessClass.trans same.symm))).mem_iff.mp
    inWitness
  have notInitial : omitted ∉ initial := by simp [← List.mem_toFinset, labels]
  have nonempty : tail ≠ [] := by
    intro empty
    exact notInitial (by simpa [word, empty] using present)
  obtain ⟨middle, event, tailWord⟩ : ∃ middle event, tail = middle ++ [event] := by
    induction tail using List.reverseRecOn with
    | nil => exact (nonempty rfl).elim
    | append_singleton middle event => exact ⟨middle, event, rfl⟩
  have terminalWord : run.word = (initial ++ middle) ++ [event] := by
    simp [word, tailWord, List.append_assoc]
  obtain ⟨head, headWord, _⟩ := run.exists_snoc terminalWord
  rw [← headWord] at terminalWord
  obtain ⟨inSelected, noEarlier⟩ := reduced run head event same terminalWord
  have isOmitted : event = omitted := by
    by_contra different
    have inInitial : event ∈ initial := by
      rw [← List.mem_toFinset, labels, Finset.mem_erase]
      exact ⟨different, inSelected⟩
    exact noEarlier (by simp [headWord, inInitial])
  subst event
  exact ⟨run, head, initial, middle, same, distinct, labels, headWord, terminalWord, noEarlier⟩

omit [DecidableEq Event] in
private theorem execute_common_steps {advance : State → State} {selected : Finset Event}
    (steps : ∀ event ∈ selected, ∀ q, A.step q event = some (advance q))
    {word : List Event} (inside : ∀ event ∈ word, event ∈ selected) (q : State) :
    A.execute q word = some ((advance^[word.length]) q) := by
  induction word generalizing q with
  | nil => rfl
  | cons event rest ih =>
    have eventStep := steps event (inside event List.mem_cons_self) q
    have restInside : ∀ next ∈ rest, next ∈ selected :=
      fun next member => inside next (List.mem_cons_of_mem _ member)
    simpa [Automaton.execute, eventStep, Function.iterate_succ_apply] using ih restInside (advance q)

variable [∀ state a b, Decidable (A.declared state a b)]

omit [DecidableEq Event] in
private theorem terminalSweep_across_selected {advance : State → State} {selected : Finset Event}
    (steps : ∀ event ∈ selected, ∀ q, A.step q event = some (advance q))
    (clique : ∀ a ∈ selected, ∀ b ∈ selected, a ≠ b → ∀ q, A.declared q a b)
    {event : Event} (member : event ∈ selected)
    {first tail : List Event} (inside : ∀ event ∈ first, event ∈ selected)
    (distinct : event ∉ first) (q : State) :
    terminalSweep A event q (first ++ tail) =
      terminalSweep A event ((advance^[first.length]) q) tail := by
  induction first generalizing q with
  | nil => rfl
  | cons crossed rest ih =>
    have crossedIn := inside crossed List.mem_cons_self
    have different : event ≠ crossed := fun eq => distinct (eq ▸ List.mem_cons_self)
    have restInside : ∀ next ∈ rest, next ∈ selected :=
      fun next mem => inside next (List.mem_cons_of_mem _ mem)
    have notInRest : event ∉ rest := fun mem => distinct (List.mem_cons_of_mem _ mem)
    simpa [terminalSweep, steps crossed crossedIn q, clique event member crossed crossedIn different q,
      Function.iterate_succ_apply] using ih restInside notInRest (advance q)

/-- The common sweep-entry state depends only on the length of the given
selected prefix, regardless of which occurrence is swept from it. -/
private theorem terminalSweep_from_facet {advance : State → State} {selected : Finset Event}
    (inverse : InverseCube A source)
    (steps : ∀ event ∈ selected, ∀ q, A.step q event = some (advance q))
    (clique : ∀ a ∈ selected, ∀ b ∈ selected, a ≠ b → ∀ q, A.declared q a b)
    {run : Run A source} {initial tail : List Event} (word : run.word = initial ++ tail)
    (inside : ∀ event ∈ initial, event ∈ selected)
    {event : Event} (member : event ∈ initial) (unique : run.word.count event = 1)
    {head : RunClass A source} (ending : Snoc head event (RunClass.ofRun run)) :
    ∃ target, terminalSweep A event ((advance^[initial.length - 1]) source) tail = some target := by
  obtain ⟨before, after, initialWord, _⟩ := List.eq_append_cons_of_mem member
  have split : run.word = before ++ event :: (after ++ tail) := by
    simp [word, initialWord, List.append_assoc]
  have single := unique
  simp only [split, List.count_append, List.count_cons_self] at single
  have rightmost : event ∉ after ++ tail := List.count_eq_zero.mp (by rw [List.count_append]; omega)
  have beforeInside : ∀ crossed ∈ before, crossed ∈ selected := by
    intro crossed inBefore
    exact inside crossed (by simp [initialWord, inBefore])
  have afterInside : ∀ crossed ∈ after, crossed ∈ selected := by
    intro crossed inAfter
    exact inside crossed (by simp [initialWord, inAfter])
  obtain ⟨base, baseWord⟩ := run.exists_append_prefix split
  rw [← baseWord] at split
  have success := terminalSweep_complete inverse split rightmost ending
  have targetIs : base.target = (advance^[before.length]) source := by
    apply Option.some.inj
    exact (baseWord ▸ base.executed).symm.trans (execute_common_steps steps beforeInside source)
  have entryIndex : after.length + before.length = initial.length - 1 := by
    rw [initialWord, List.length_append, List.length_cons]
    omega
  rw [terminalSweep_across_selected steps clique (inside event member) afterInside
    (fun mem => rightmost (List.mem_append_left _ mem)) base.target, targetIs,
    ← Function.iterate_add_apply, entryIndex] at success
  exact ⟨head.target, success⟩

omit [DecidableEq Event] in
private theorem terminalSweep_declared_somewhere {event : Event} {suffix : List Event}
    {start target : State} (success : terminalSweep A event start suffix = some target) :
    ∀ crossed ∈ suffix, ∃ state, A.declared state event crossed := by
  induction suffix generalizing start with
  | nil => simp
  | cons first tail ih =>
    rw [terminalSweep] at success
    split at success
    next declared =>
      cases step : A.step start first with
      | none => simp [step] at success
      | some next =>
        have rest : terminalSweep A event next tail = some target := by
          simpa [step] using success
        intro crossed member
        rcases List.mem_cons.mp member with rfl | inTail
        · exact ⟨start, declared⟩
        · exact ih rest crossed inTail
    next => simp at success

end Runs

variable {Event : Type v} [DecidableEq Event]
variable {A : Automaton (Fin 3) Event}

/-- A globally declared clique of at least three labels sharing the total map
`(1, 2, 1)` occurs as a distinct prefix whenever each one-label deletion
occurs as a distinct prefix of the same class. Outsider transitions may be
partial. The conclusion is about actual representatives under declared flips. -/
theorem hasDistinctPrefix_of_common_noninjective (inverse : InverseCube A 0)
    {selected : Finset Event} (size : 2 < selected.card)
    (steps : ∀ event ∈ selected, ∀ q, A.step q event = some (commonNoninjectiveAdvance q))
    (clique : ∀ a ∈ selected, ∀ b ∈ selected, a ≠ b → ∀ q, A.declared q a b)
    {total : RunClass A 0}
    (facets : ∀ event ∈ selected, total.HasDistinctPrefix (selected.erase event)) :
    total.HasDistinctPrefix selected := by
  classical
  refine hasDistinctPrefix_of_terminal_reduced inverse ?_ facets
  intro total facets reduced
  obtain ⟨omitted, omittedIn⟩ := Finset.card_pos.mp (by omega : 0 < selected.card)
  have inverseAll : ∀ q, InverseCubeAt A q := by
    let empty := Run.empty A 0
    let one := empty.snoc omitted (1 : Fin 3) (steps omitted omittedIn 0)
    let two := one.snoc omitted (2 : Fin 3) (steps omitted omittedIn 1)
    have states : ∀ q : Fin 3, q = 0 ∨ q = 1 ∨ q = 2 := by decide
    intro q
    rcases states q with rfl | rfl | rfl
    · exact inverse empty
    · exact inverse one
    · exact inverse two
  -- The omitted label in each facet ends its witness and occurs just once
  -- there. Preservation of multiplicities makes this true in every witness.
  have terminals (event : Event) (member : event ∈ selected) :
      (∃ head, Snoc head event total) ∧
        ∀ run : Run A 0, RunClass.ofRun run = total → run.word.count event = 1 := by
    obtain ⟨run, head, _, _, same, _, _, _, terminalWord, noEarlier⟩ :=
      facet_ends_in_omitted size facets reduced member
    refine ⟨⟨_, same ▸ Snoc.of_word head run terminalWord⟩, ?_⟩
    intro other otherClass
    have perm := flips_perm (RunClass.eq_iff_flips.mp (otherClass.trans same.symm))
    rw [perm.count_eq event, terminalWord, List.count_append,
      List.count_eq_zero_of_not_mem noEarlier]
    simp
  obtain ⟨run, head, initial, middle, same, distinct, labels, headWord, terminalWord, noEarlier⟩ :=
    facet_ends_in_omitted size facets reduced omittedIn
  have runWord : run.word = initial ++ (middle ++ [omitted]) := by
    simpa [headWord, List.append_assoc] using terminalWord
  have initialMember (event : Event) (member : event ∈ selected.erase omitted) :
      event ∈ initial := by
    simpa only [← List.mem_toFinset, labels] using member
  have initialSelected (event : Event) (member : event ∈ initial) : event ∈ selected := by
    have inFacet : event ∈ selected.erase omitted := by
      simpa only [← List.mem_toFinset, labels] using member
    exact Finset.mem_of_mem_erase inFacet
  have outside (event : Event) (member : event ∈ middle) : event ∉ selected := by
    intro selectedEvent
    by_cases equal : event = omitted
    · subst event
      exact noEarlier (by simp [headWord, member])
    · have inInitial := initialMember event (Finset.mem_erase.mpr ⟨equal, selectedEvent⟩)
      have single := (terminals event selectedEvent).2 run same
      have prefixCount := List.count_pos_iff.mpr inInitial
      have middleCount := List.count_pos_iff.mpr member
      simp only [runWord, List.count_append] at single
      omega
  by_cases empty : middle = []
  · have omittedNotInitial : omitted ∉ initial :=
      fun earlier => noEarlier (by simp [headWord, earlier])
    refine ⟨run, initial ++ [omitted], [], same, ?_, ?_, by simp [runWord, empty]⟩
    · exact distinct.append (by simp) (by simpa using omittedNotInitial)
    · ext event
      simp only [List.mem_toFinset, List.mem_append, List.mem_singleton]
      have inInitial : event ∈ initial ↔ event ≠ omitted ∧ event ∈ selected := by
        rw [← List.mem_toFinset, labels, Finset.mem_erase]
      by_cases equal : event = omitted
      · subst event
        simp [omittedIn]
      · simp [inInitial, equal]
  -- Compare two successful sweeps started independently in the displayed run.
  obtain ⟨left, leftIn, right, rightIn, different⟩ :=
    Finset.one_lt_card.mp (erase_card_gt_one size omittedIn)
  have leftSelected := Finset.mem_of_mem_erase leftIn
  have rightSelected := Finset.mem_of_mem_erase rightIn
  let entry := (commonNoninjectiveAdvance^[initial.length - 1]) 0
  have recurrent : entry ≠ 0 := by
    have many : 1 < initial.length := by
      rw [← List.toFinset_card_of_nodup distinct, labels]
      exact erase_card_gt_one size omittedIn
    have avoidsZero : ∀ q : Fin 3, commonNoninjectiveAdvance q ≠ 0 := by decide
    dsimp [entry]
    cases index : initial.length - 1 with
    | zero => omega
    | succ n =>
      rw [Function.iterate_succ_apply']
      exact avoidsZero _
  have sweep (event : Event) (member : event ∈ selected.erase omitted) :
      ∃ target, terminalSweep A event entry (middle ++ [omitted]) = some target := by
    obtain ⟨⟨endHead, ending⟩, unique⟩ :=
      terminals event (Finset.mem_of_mem_erase member)
    exact terminalSweep_from_facet inverse steps clique runWord initialSelected
      (initialMember event member) (unique run same) (same.symm ▸ ending)
  obtain ⟨_, leftSweep⟩ := sweep left leftIn
  obtain ⟨_, rightSweep⟩ := sweep right rightIn
  -- In a facet omitting a different label, the omitted event of our displayed
  -- run is inside the selected prefix. Its successful sweep crosses every
  -- outsider, since they all appear after that prefix.
  obtain ⟨other, otherInitial, otherTail, otherClass, _, otherLabels, otherWord⟩ :=
    facets left leftSelected
  have otherSelected (event : Event) (member : event ∈ otherInitial) : event ∈ selected := by
    have inFacet : event ∈ selected.erase left := by
      simpa only [← List.mem_toFinset, otherLabels] using member
    exact Finset.mem_of_mem_erase inFacet
  have omittedInOther : omitted ∈ otherInitial := by
    rw [← List.mem_toFinset, otherLabels, Finset.mem_erase]
    exact ⟨(Finset.mem_erase.mp leftIn).1.symm, omittedIn⟩
  obtain ⟨⟨_, ending⟩, unique⟩ := terminals omitted omittedIn
  obtain ⟨_, omittedSweep⟩ := terminalSweep_from_facet inverse steps clique otherWord
    otherSelected omittedInOther (unique other otherClass) (otherClass.symm ▸ ending)
  have crossesOmitted (event : Event) (member : event ∈ middle) :
      ∃ q, A.declared q omitted event := by
    have here : event ∈ run.word := by simp [runWord, member]
    have perm := flips_perm (RunClass.eq_iff_flips.mp (same.trans otherClass.symm))
    have there := perm.mem_iff.mp here
    rw [otherWord, List.mem_append] at there
    have inOtherTail := there.resolve_left (fun h => outside event member (otherSelected event h))
    exact terminalSweep_declared_somewhere omittedSweep event inOtherTail
  have globals := noninjective_declarations_of_sweeps inverseAll
    (steps left leftSelected) (steps right rightSelected)
    (clique left leftSelected right rightSelected different)
    (clique left leftSelected omitted omittedIn (Finset.mem_erase.mp leftIn).1)
    recurrent leftSweep rightSweep crossesOmitted
  -- If the middle is nonempty, exchange its last outsider with the omitted
  -- event. The resulting representative has an outsider at the end.
  obtain ⟨earlier, crossed, middleWord⟩ : ∃ earlier crossed, middle = earlier ++ [crossed] := by
    induction middle using List.reverseRecOn with
    | nil => exact (empty rfl).elim
    | append_singleton earlier crossed => exact ⟨earlier, crossed, rfl⟩
  have crossedIn : crossed ∈ middle := by simp [middleWord]
  have split : run.word = (initial ++ earlier) ++ crossed :: [omitted] := by
    simp [runWord, middleWord, List.append_assoc]
  obtain ⟨base, baseWord⟩ := run.exists_append_prefix split
  rw [← baseWord] at split
  have swapped : terminalSweep A crossed base.target [omitted] =
      some (commonNoninjectiveAdvance base.target) := by
    simp [terminalSweep, A.symmetric (globals crossed crossedIn base.target),
      steps omitted omittedIn base.target]
  obtain ⟨residual, _, _, swappedEnding⟩ := terminalSweep_sound split swapped
  obtain ⟨lastStep, lastClass⟩ := swappedEnding.of_representative (run := residual) rfl
  have endClass : RunClass.ofRun (residual.snoc crossed (RunClass.ofRun run).target lastStep) =
      total := lastClass.trans same
  exact (outside crossed crossedIn (reduced _ residual crossed endClass rfl).1).elim

/-- Four coherent labels with the common map expose each pair at all three
states. The empty prefix and prefixes of one and two other selected labels
reach states 0, 1 and 2 respectively. -/
theorem common_noninjective_clique_of_coherent {selected : Finset Event}
    (size : 3 < selected.card)
    (steps : ∀ event ∈ selected, ∀ q, A.step q event = some (commonNoninjectiveAdvance q))
    (coherent : A.CoherentAt 0 selected) :
    ∀ a ∈ selected, ∀ b ∈ selected, a ≠ b → ∀ q, A.declared q a b := by
  intro a aIn b bIn distinct state
  let others := (selected.erase a).erase b
  have bRemains : b ∈ selected.erase a := Finset.mem_erase.mpr ⟨distinct.symm, bIn⟩
  have many : 1 < others.card := by
    dsimp [others]
    rw [Finset.card_erase_of_mem bRemains, Finset.card_erase_of_mem aIn]
    omega
  obtain ⟨c, cIn, d, dIn, different⟩ := Finset.one_lt_card.mp many
  have inside {event : Event} (member : event ∈ others) : event ∈ selected :=
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase member)
  have exposed (initial : List Event) (nodup : initial.Nodup)
      (otherLabels : ∀ event ∈ initial, event ∈ others) {target : Fin 3}
      (execute : A.execute 0 initial = some target) : A.declared target a b := by
    obtain ⟨actual, ran, pairs⟩ :=
      coherent initial nodup (fun event member => inside (otherLabels event member))
    have same := Option.some.inj (ran.symm.trans execute)
    subst actual
    exact pairs a aIn b bIn distinct
      (fun member => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (otherLabels a member))).1 rfl)
      (fun member => (Finset.mem_erase.mp (otherLabels b member)).1 rfl)
  have states : ∀ q : Fin 3, q = 0 ∨ q = 1 ∨ q = 2 := by decide
  rcases states state with rfl | rfl | rfl
  · exact exposed [] (by simp) (by simp) rfl
  · refine exposed [c] (by simp) (by simpa using cIn) ?_
    rw [Automaton.execute, steps c (inside cIn) 0]
    rfl
  · refine exposed [c, d] (by simp [different]) ?_ ?_
    · intro event member
      rcases List.mem_cons.mp member with rfl | inTail
      · exact cIn
      · exact List.mem_singleton.mp inTail ▸ dIn
    · rw [Automaton.execute, steps c (inside cIn) 0]
      change A.execute 1 [d] = some 2
      rw [Automaton.execute, steps d (inside dIn) 1]
      rfl

/-- A coherent common-map set of four or more labels has an actual distinct
prefix whenever all its facets do. -/
theorem hasDistinctPrefix_of_coherent_common_noninjective (inverse : InverseCube A 0)
    {selected : Finset Event} (size : 3 < selected.card)
    (steps : ∀ event ∈ selected, ∀ q, A.step q event = some (commonNoninjectiveAdvance q))
    (coherent : A.CoherentAt 0 selected)
    {total : RunClass A 0}
    (facets : ∀ event ∈ selected, total.HasDistinctPrefix (selected.erase event)) :
    total.HasDistinctPrefix selected :=
  hasDistinctPrefix_of_common_noninjective inverse (by omega) steps
    (common_noninjective_clique_of_coherent size steps coherent) facets

end Minerva.Experiments.RunKoszul.EndingCells

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.hasDistinctPrefix_of_common_noninjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.hasDistinctPrefix_of_common_noninjective

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.common_noninjective_clique_of_coherent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.common_noninjective_clique_of_coherent

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.hasDistinctPrefix_of_coherent_common_noninjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.hasDistinctPrefix_of_coherent_common_noninjective
