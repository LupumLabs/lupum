import Minerva.Experiments.RunKoszul.LiveHiding

/-!
# Forward cube failures and named hiding obstructions

The inverse cube law allows a literal prefix to be held fixed when comparing
suffixes of distinct named representatives. The forward cube law on triples
with one selected occurrence allows that occurrence to be swept to the front
of every such suffix whenever it starts one suffix. This supplies an actual
joint cut for two competing appends if either occurrence satisfies that law.
The middle-role forward law prevents a visible append from restoring a
missing hidden-present cut above the hidden minimum.
-/

namespace Minerva.Experiments.RunKoszul.EndingCells.LiveHiding

universe u v w

variable {State : Type u} {Event : Type v} {Name : Type w}
variable {A : Automaton State Event} {source : State}

private def joinRun (base : Run A source) (suffix : Run A base.target) : Run A source where
  word := base.word ++ suffix.word
  target := suffix.target
  executed := by rw [execute_append, base.executed]; exact suffix.executed

private theorem joinRun_snoc (base : Run A source) (suffix : Run A base.target)
    (event : Event) (target : State) (step : A.step suffix.target event = some target) :
    joinRun base (suffix.snoc event target step) = (joinRun base suffix).snoc event target step :=
  Run.eq_of_word (by simp [joinRun, Run.snoc, List.append_assoc])

private theorem joinRun_flips (base : Run A source) {first last : Run A base.target}
    (path : Flips A base.target first last) :
    Flips A source (joinRun base first) (joinRun base last) := by
  induction path with
  | refl => exact .refl
  | tail _ step ih =>
    cases step with
    | swap head a b tail declared leftWord rightWord =>
      exact .tail ih (.swap (joinRun base head) a b tail declared
        (by simp [joinRun, leftWord, List.append_assoc])
        (by simp [joinRun, rightWord, List.append_assoc]))

private theorem prefix_extension {head total : RunClass A source}
    (division : Prefix total head) (base : Run A source) (represents : RunClass.ofRun base = head) :
    ∃ suffix : Run A base.target, RunClass.ofRun (joinRun base suffix) = total := by
  have path := division.snoc_path
  clear division
  induction path with
  | refl =>
    have empty : joinRun base (Run.empty A base.target) = base :=
      Run.eq_of_word (by simp [joinRun, Run.empty])
    exact ⟨Run.empty A base.target, empty.symm ▸ represents⟩
  | tail _ edge ih =>
    obtain ⟨event, ending⟩ := edge
    obtain ⟨suffix, suffixClass⟩ := ih
    obtain ⟨step, extended⟩ := ending.of_representative suffixClass
    exact ⟨suffix.snoc event _ step, by rwa [joinRun_snoc]⟩

section DecidableDeclarations

variable [∀ state a b, Decidable (A.declared state a b)]

/-- For distinct occurrence names, keeping a literal prefix fixed does not
split the equivalence of its suffixes. Sweep the last name of the reference
suffix out of the other suffix, cancel it, and recurse. -/
private theorem suffix_class_eq (inverse : InverseCube A source) (base : Run A source)
    {left right : Run A base.target} (named : left.word.Nodup)
    (same : RunClass.ofRun (joinRun base left) = RunClass.ofRun (joinRun base right)) :
    RunClass.ofRun left = RunClass.ofRun right := by
  generalize rightWord : right.word = suffix
  induction suffix using List.reverseRecOn generalizing left right with
  | nil =>
    have permuted := flips_perm (RunClass.eq_iff_flips.mp same)
    have tails : left.word.Perm right.word := (List.perm_append_left_iff base.word).1 permuted
    exact congrArg RunClass.ofRun (Run.eq_of_word
      (by rw [rightWord] at tails ⊢; exact List.perm_nil.mp tails))
  | append_singleton suffix event ih =>
    obtain ⟨rightHead, rightHeadWord, rightStep⟩ := right.exists_snoc rightWord
    have rightSplit : right.word = rightHead.word ++ [event] := by rwa [rightHeadWord]
    have rightEnding : Snoc (RunClass.ofRun rightHead) event (RunClass.ofRun right) :=
      Snoc.of_word rightHead right rightSplit
    have rightFullEnding : Snoc (RunClass.ofRun (joinRun base rightHead)) event
        (RunClass.ofRun (joinRun base right)) :=
      Snoc.of_word _ _ (by simp [joinRun, rightSplit, List.append_assoc])
    have permuted := flips_perm (RunClass.eq_iff_flips.mp same)
    have tails : left.word.Perm right.word := (List.perm_append_left_iff base.word).1 permuted
    have member : event ∈ left.word := tails.mem_iff.mpr (by simp [rightWord])
    obtain ⟨before, after, leftSplit, _⟩ := List.eq_append_cons_of_mem member
    obtain ⟨localBase, localWord⟩ := left.exists_append_prefix leftSplit
    have localSplit : left.word = localBase.word ++ event :: after := by rwa [localWord]
    have rightmost : event ∉ after := by
      rw [leftSplit] at named
      exact (List.nodup_append.mp named).2.1.notMem
    have fullSplit : (joinRun base left).word = (joinRun base localBase).word ++ event :: after := by
      simp [joinRun, localSplit, List.append_assoc]
    have success := terminalSweep_complete inverse fullSplit rightmost (same.symm ▸ rightFullEnding)
    obtain ⟨leftFullHead, fullHeadWord, _, fullEnding⟩ := terminalSweep_sound fullSplit success
    obtain ⟨leftHead, headWord, _, leftEnding⟩ := terminalSweep_sound localSplit success
    have fullHead : joinRun base leftHead = leftFullHead :=
      Run.eq_of_word (by simp [joinRun, headWord, fullHeadWord, List.append_assoc])
    have equalHeads := snoc_right_cancel inverse (fullHead.symm ▸ fullEnding)
      (same.symm ▸ rightFullEnding)
    have headNamed : leftHead.word.Nodup := by
      rw [headWord, localWord]
      rw [leftSplit] at named
      exact named.sublist ((List.sublist_cons_self event after).append_left before)
    have equalSuffixes := ih headNamed equalHeads rightHeadWord
    exact Snoc.functional (equalSuffixes ▸ leftEnding) rightEnding

end DecidableDeclarations

/-- Forward cubes in the orientation needed to move the selected occurrence
left through an exchange. The alphabet restricts the other two occurrences. -/
def OuterForward (A : Automaton State Event) (source : State) (alphabet : Finset Event)
    (selected : Event) : Prop :=
  ∀ (base : Run A source) ⦃outer middle : Event⦄, outer ∈ alphabet → middle ∈ alphabet →
    LowerHalf A base.target outer middle selected → UpperHalf A base.target outer middle selected

private inductive LeftSweep (A : Automaton State Event) (selected : Event) :
    State → List Event → Prop
  | found {state} (tail : List Event) : LeftSweep A selected state (selected :: tail)
  | cross {state next first tail} (step : A.step state first = some next)
      (declared : A.declared state first selected) (rest : LeftSweep A selected next tail) :
      LeftSweep A selected state (first :: tail)

private theorem LeftSweep.tail {selected first : Event} {state : State} {rest : List Event}
    (different : first ≠ selected) (sweep : LeftSweep A selected state (first :: rest)) :
    ∃ next, A.step state first = some next ∧ A.declared state first selected ∧
      LeftSweep A selected next rest := by
  cases sweep with
  | found => exact (different rfl).elim
  | cross step declared tailSweep => exact ⟨_, step, declared, tailSweep⟩

private theorem LeftSweep.swap_front {alphabet : Finset Event} {selected a b : Event}
    (forward : OuterForward A source alphabet selected) (base : Run A source)
    (aIn : a ∈ alphabet) (bIn : b ∈ alphabet) (exchange : A.declared base.target a b)
    {rest : List Event} (sweep : LeftSweep A selected base.target (a :: b :: rest)) :
    LeftSweep A selected base.target (b :: a :: rest) := by
  by_cases secondSelected : b = selected
  · subst b
    exact .found _
  by_cases firstSelected : a = selected
  · subst a
    obtain ⟨top, _, reverse⟩ := A.square exchange
    cases step : A.step base.target b with
    | none => simp [step] at reverse
    | some next => exact .cross step (A.symmetric exchange) (.found _)
  obtain ⟨afterA, aStep, aSelected, nextSweep⟩ := sweep.tail firstSelected
  obtain ⟨afterAB, bStep, bSelected, restSweep⟩ := nextSweep.tail secondSelected
  have upper := forward base bIn aIn
    ⟨A.symmetric exchange, aSelected, afterA, aStep, bSelected⟩
  obtain ⟨afterB, firstStep, secondDeclaration⟩ := upper.2.1
  obtain ⟨top, ordered, reverse⟩ := A.square exchange
  have afterABTop : afterAB = top := by simpa [aStep, bStep] using ordered
  have secondStep : A.step afterB a = some afterAB := by
    simpa [firstStep, afterABTop] using reverse
  exact .cross firstStep upper.1 (.cross secondStep secondDeclaration restSweep)

private theorem LeftSweep.swap {alphabet : Finset Event} {selected a b : Event}
    (forward : OuterForward A source alphabet selected) (front : List Event)
    {base : Run A source} {swapState : State} (reaches : A.execute base.target front = some swapState)
    (aIn : a ∈ alphabet) (bIn : b ∈ alphabet) (exchange : A.declared swapState a b)
    {rest : List Event} (sweep : LeftSweep A selected base.target (front ++ a :: b :: rest)) :
    LeftSweep A selected base.target (front ++ b :: a :: rest) := by
  induction front generalizing base with
  | nil =>
    have stateEq : base.target = swapState := Option.some.inj reaches
    exact sweep.swap_front forward base aIn bIn (stateEq.symm ▸ exchange)
  | cons first front ih =>
    by_cases selectedFirst : first = selected
    · subst first
      exact .found _
    obtain ⟨next, step, declaration, nextSweep⟩ := sweep.tail selectedFirst
    let advanced := base.snoc first next step
    have subpath : A.execute advanced.target front = some swapState := by
      simpa [advanced, Run.snoc, Automaton.execute, step] using reaches
    exact .cross step declaration (ih subpath nextSweep)

private theorem LeftSweep.flips {alphabet : Finset Event} {selected : Event}
    (forward : OuterForward A source alphabet selected) (base : Run A source)
    {first last : Run A base.target} (path : Flips A base.target first last)
    (usesAlphabet : ∀ event ∈ first.word, event ∈ alphabet)
    (sweep : LeftSweep A selected base.target first.word) :
    LeftSweep A selected base.target last.word := by
  induction path with
  | refl => exact sweep
  | @tail current next before step ih =>
    cases step with
    | swap head a b tail declared leftWord rightWord =>
      have currentUses : ∀ event ∈ current.word, event ∈ alphabet :=
        fun event member => usesAlphabet event ((flips_perm before).mem_iff.mpr member)
      have aIn := currentUses a (by simp [leftWord])
      have bIn := currentUses b (by simp [leftWord])
      rw [leftWord] at ih
      rw [rightWord]
      exact ih.swap forward head.word head.executed aIn bIn declared

/-- Executing a declared pair in either order gives the same result. -/
private theorem execute_pair_eq {state : State} {a b : Event}
    (declared : A.declared state a b) :
    A.execute state [a, b] = A.execute state [b, a] := by
  obtain ⟨target, first, second⟩ := A.square declared
  have pair {a b : Event}
      (side : (A.step state a >>= fun next => A.step next b) = some target) :
      A.execute state [a, b] = some target := by
    cases step : A.step state a with
    | none => simp [step] at side
    | some next =>
      cases last : A.step next b <;> simp_all [Automaton.execute]
  exact (pair first).trans (pair second).symm

private theorem LeftSweep.sound {selected : Event} {state : State} {run : Run A state}
    (sweep : LeftSweep A selected state run.word) :
    ∃ next : Run A state, Flips A state run next ∧ ∃ rest, next.word = selected :: rest := by
  generalize wordEq : run.word = word at sweep
  induction sweep with
  | found rest => exact ⟨run, .refl, rest, wordEq⟩
  | @cross state next first tail step declared _ ih =>
    have restExecuted : A.execute next tail = some run.target := by
      simpa [wordEq, Automaton.execute, step] using run.executed
    let restRun : Run A next := ⟨tail, run.target, restExecuted⟩
    obtain ⟨moved, path, rest, movedWord⟩ := ih (run := restRun) rfl
    let initial := (Run.empty A state).snoc first next step
    have joined : joinRun initial restRun = run :=
      Run.eq_of_word (by simp [joinRun, initial, Run.snoc, Run.empty, restRun, wordEq])
    have joinedWord : (joinRun initial moved).word = first :: selected :: rest := by
      simp [joinRun, initial, Run.snoc, Run.empty, movedWord]
    let flipped : Run A state := ⟨selected :: first :: rest, moved.target, by
      have original := (joinRun initial moved).executed
      change A.execute state ([selected, first] ++ rest) = _
      rw [execute_append, ← execute_pair_eq declared, ← execute_append]
      rw [joinedWord] at original
      exact original⟩
    have finalFlip : Flip A state (joinRun initial moved) flipped :=
      .swap (Run.empty A state) first selected rest declared (by simpa [Run.empty] using joinedWord) rfl
    exact ⟨flipped, .tail (joined ▸ joinRun_flips initial path) finalFlip, first :: rest, rfl⟩

private def consRun {next : State} (event : Event)
    (step : A.step source event = some next) (rest : Run A next) : Run A source :=
  ⟨event :: rest.word, rest.target, by simp [Automaton.execute, step, rest.executed]⟩

private theorem joinRun_consRun (base : Run A source) {after : State} (event : Event)
    (step : A.step base.target event = some after) (rest : Run A after) :
    joinRun base (consRun event step rest) = joinRun (base.snoc event after step) rest :=
  Run.eq_of_word (by simp [joinRun, consRun, Run.snoc, List.append_assoc])

private theorem prefix_extension_through {head next total : RunClass A source} {event : Event}
    (ending : Snoc head event next) (division : Prefix total next)
    (base : Run A source) (represents : RunClass.ofRun base = head) :
    ∃ (step : A.step base.target event = some next.target) (rest : Run A next.target),
      RunClass.ofRun (joinRun base (consRun event step rest)) = total := by
  obtain ⟨step, nextClass⟩ := ending.of_representative represents
  obtain ⟨rest, totalClass⟩ := prefix_extension division _ nextClass
  exact ⟨step, rest, by rwa [joinRun_consRun]⟩

variable [DecidableEq Event] [∀ state a b, Decidable (A.declared state a b)]

/-- Two actual one-name extensions of a cut have an actual joint extension
if the selected name has no failed forward cube in the outer role. -/
theorem joint_cut_of_outer_forward (inverse : InverseCube A source)
    {total : RunClass A source} {X : Finset Event} {first selected : Event}
    (distinct : Distinct total) (different : first ≠ selected)
    (firstAppend : Append total first X (insert first X))
    (selectedAppend : Append total selected X (insert selected X))
    (forward : OuterForward A source (occurrences total) selected) :
    IsCut total (insert selected (insert first X)) := by
  obtain ⟨head, afterFirst, firstHead, firstPrefix, headNames, _, firstSnoc⟩ :=
    firstAppend.snoc inverse distinct
  obtain ⟨otherHead, afterSelected, selectedHead, selectedPrefix, otherNames, _, selectedSnoc⟩ :=
    selectedAppend.snoc inverse distinct
  have heads := Prefix.eq_of_occurrences inverse distinct firstHead selectedHead
    (headNames.trans otherNames.symm)
  rw [← heads] at selectedSnoc
  obtain ⟨base, represents⟩ := Quotient.exists_rep head
  change RunClass.ofRun base = head at represents
  obtain ⟨firstStep, firstRest, firstRep⟩ :=
    prefix_extension_through firstSnoc firstPrefix base represents
  obtain ⟨selectedStep, selectedRest, selectedRep⟩ :=
    prefix_extension_through selectedSnoc selectedPrefix base represents
  have suffixNamed : (consRun selected selectedStep selectedRest).word.Nodup :=
    (List.nodup_append.mp (distinct _ selectedRep)).2.1
  have suffixClasses := suffix_class_eq inverse base suffixNamed (selectedRep.trans firstRep.symm)
  have usesAlphabet (event : Event)
      (inSuffix : event ∈ (consRun selected selectedStep selectedRest).word) :
      event ∈ occurrences total := by
    rw [← selectedRep, occurrences_ofRun, List.mem_toFinset]
    exact List.mem_append_right _ inSuffix
  have initialSweep : LeftSweep A selected base.target (consRun selected selectedStep selectedRest).word :=
    .found _
  have fullSweep := initialSweep.flips forward base (RunClass.eq_iff_flips.mp suffixClasses) usesAlphabet
  change LeftSweep A selected base.target (first :: firstRest.word) at fullSweep
  obtain ⟨next, firstStepAgain, _, remainingSweep⟩ := fullSweep.tail different
  have sameTarget : next = afterFirst.target := Option.some.inj (firstStepAgain.symm.trans firstStep)
  have tailSweep : LeftSweep A selected afterFirst.target firstRest.word := sameTarget ▸ remainingSweep
  obtain ⟨moved, path, tail, movedWord⟩ := tailSweep.sound
  let initial := base.snoc first afterFirst.target firstStep
  have priorRep : RunClass.ofRun (joinRun initial firstRest) = total := by
    simpa only [joinRun_consRun, initial] using firstRep
  have movedRep : RunClass.ofRun (joinRun initial moved) = total :=
    (RunClass.eq_iff_flips.mpr (joinRun_flips initial path)).symm.trans priorRep
  have finalWord : (joinRun initial moved).word = (base.word ++ [first, selected]) ++ tail := by
    simp [initial, joinRun, Run.snoc, movedWord, List.append_assoc]
  have prefixNamed : (base.word ++ [first, selected]).Nodup := by
    have named := distinct _ movedRep
    rw [finalWord] at named
    exact (List.nodup_append.mp named).1
  have baseNames : base.word.toFinset = X := by rw [← occurrences_ofRun, represents, headNames]
  refine ⟨joinRun initial moved, base.word ++ [first, selected], tail, movedRep,
    prefixNamed, ?_, finalWord⟩
  ext name
  simp [← baseNames, or_left_comm]

/-- An actual residual append lifts from the hidden-present cut whenever
either the appended name or the hidden name satisfies the outer-role law. -/
theorem lift_append_of_outer_forward (inverse : InverseCube A source)
    {total residual : RunClass A source} {hidden event : Event} {X Y : Finset Event}
    (distinct : Distinct total) (ending : Snoc residual hidden total)
    (step : Append residual event X Y) (present : IsCut total (insert hidden X))
    (forward : OuterForward A source (occurrences total) event ∨
      OuterForward A source (occurrences total) hidden) :
    IsCut total (insert hidden Y) := by
  obtain ⟨sourceCut, absent⟩ := (residual_cut_iff inverse distinct ending).mp step.source
  obtain ⟨targetCut, targetAbsent⟩ := (residual_cut_iff inverse distinct ending).mp step.target
  have hiddenAppend : Append total hidden X (insert hidden X) :=
    ⟨sourceCut, present, absent, rfl⟩
  have visible : event ≠ hidden := fun equal =>
    targetAbsent (by rw [step.added, equal]; exact Finset.mem_insert_self _ _)
  rw [step.added] at targetCut ⊢
  have concreteStep : Append total event X (insert event X) :=
    ⟨sourceCut, targetCut, step.fresh, rfl⟩
  rcases forward with law | law
  · rw [Finset.insert_comm hidden event]
    exact joint_cut_of_outer_forward inverse distinct visible.symm hiddenAppend concreteStep law
  · exact joint_cut_of_outer_forward inverse distinct visible concreteStep hiddenAppend law

/-- A terminally removable name satisfying the outer-role forward law is
safe to hide, without imposing a forward law for other names. -/
theorem safe_of_hidden_outer_forward (inverse : InverseCube A source)
    {total residual : RunClass A source} {hidden : Event}
    (distinct : Distinct total) (ending : Snoc residual hidden total)
    (forward : OuterForward A source (occurrences total) hidden) : Safe total residual hidden := by
  apply safe_of_edge_guard inverse distinct ending
  intro _ _ _ step present
  exact lift_append_of_outer_forward inverse distinct ending step present (.inr forward)

/-- Forward cubes with the selected occurrence in the middle. -/
def MiddleForward (A : Automaton State Event) (source : State) (alphabet : Finset Event)
    (selected : Event) : Prop :=
  ∀ (base : Run A source) ⦃left right : Event⦄, left ∈ alphabet → right ∈ alphabet →
    LowerHalf A base.target left selected right → UpperHalf A base.target left selected right

omit [DecidableEq Event] in
private theorem terminalSweep_cons_some {event crossed : Event} {state target : State}
    {tail : List Event} (scan : terminalSweep A event state (crossed :: tail) = some target) :
    A.declared state event crossed ∧
      ∃ next, A.step state crossed = some next ∧ terminalSweep A event next tail = some target := by
  rw [terminalSweep] at scan
  split at scan
  next exchange =>
    cases step : A.step state crossed with
    | none => simp [step] at scan
    | some next => exact ⟨exchange, next, rfl, by simpa [step] using scan⟩
  next => contradiction

omit [DecidableEq Event] [∀ state a b, Decidable (A.declared state a b)] in
private theorem swap_run {base run : Run A source} {a b : Event} {tail : List Event}
    (word : run.word = base.word ++ a :: b :: tail) (declared : A.declared base.target a b) :
    ∃ moved : Run A source, moved.word = base.word ++ b :: a :: tail ∧
      RunClass.ofRun moved = RunClass.ofRun run := by
  have executed : A.execute base.target ([a, b] ++ tail) = some run.target := by
    have checked := run.executed
    rw [word, execute_append, base.executed] at checked
    exact checked
  let moved : Run A source := ⟨base.word ++ b :: a :: tail, run.target, by
    rw [execute_append, base.executed]
    change A.execute base.target ([b, a] ++ tail) = _
    rw [execute_append, ← execute_pair_eq declared, ← execute_append]
    exact executed⟩
  exact ⟨moved, rfl, (RunClass.eq_iff_flips.mpr (.single (.swap base a b tail declared word rfl))).symm⟩

omit [DecidableEq Event] in
/-- A direct terminal sweep can stop immediately before a designated later name. -/
private theorem endable_to_before (inverse : InverseCube A source)
    {total residual : RunClass A source} {hidden event : Event}
    (distinct : Distinct total) (ending : Snoc residual hidden total)
    {base run : Run A source} {before after : List Event}
    (represents : RunClass.ofRun run = total)
    (word : run.word = base.word ++ hidden :: (before ++ event :: after)) :
    ∃ initial moved : Run A source, moved.word = initial.word ++ hidden :: event :: after ∧
      RunClass.ofRun moved = total := by
  induction before generalizing base run with
  | nil => exact ⟨base, run, word, represents⟩
  | cons first before ih =>
    have rightmost : hidden ∉ first :: (before ++ event :: after) := by
      have named := distinct run represents
      rw [word] at named
      exact (List.nodup_append.mp named).2.1.notMem
    have scanned := terminalSweep_complete inverse word rightmost (represents.symm ▸ ending)
    obtain ⟨declared, next, step, _⟩ := terminalSweep_cons_some scanned
    obtain ⟨moved, movedWord, movedClass⟩ := swap_run word declared
    let initial := base.snoc first next step
    have initialSplit : moved.word = initial.word ++ hidden :: (before ++ event :: after) := by
      simp [initial, Run.snoc, movedWord, List.append_assoc]
    exact ih (movedClass.trans represents) initialSplit

/-- If the hidden name is endable and the selected name is endable after its
erasure, a witness placing the hidden immediately before the selected name
makes the selected name endable in the concrete class under middle cubes. -/
private theorem terminal_pair_of_middle_forward (inverse : InverseCube A source)
    {total residual earlier : RunClass A source} {hidden event : Event} {alphabet : Finset Event}
    (distinct : Distinct total) (ending : Snoc residual hidden total)
    (visibleEnding : Snoc earlier event residual) (included : occurrences total ⊆ alphabet)
    (forward : MiddleForward A source alphabet event)
    {base run : Run A source} {tail : List Event}
    (represents : RunClass.ofRun run = total)
    (word : run.word = base.word ++ hidden :: event :: tail) :
    ∃ head, Snoc head event total := by
  induction tail generalizing base run with
  | nil =>
    have split : run.word = (base.word ++ [hidden]) ++ [event] := by
      simp [word, List.append_assoc]
    obtain ⟨head, headWord, _⟩ := run.exists_snoc split
    exact ⟨RunClass.ofRun head, represents ▸ Snoc.of_word head run (by rwa [headWord])⟩
  | cons first tail ih =>
    have hiddenLastOrdinal : hidden ∉ event :: first :: tail := by
      have named := distinct run represents
      rw [word] at named
      exact (List.nodup_append.mp named).2.1.notMem
    have scan := terminalSweep_complete inverse word hiddenLastOrdinal (represents.symm ▸ ending)
    obtain ⟨hiddenEvent, afterEvent, eventStep, remaining⟩ := terminalSweep_cons_some scan
    have hiddenFirst := (terminalSweep_cons_some remaining).1
    obtain ⟨erased, erasedWord, _, erasedEnding⟩ := terminalSweep_sound word scan
    have erasedClass := snoc_right_cancel inverse erasedEnding (represents.symm ▸ ending)
    have eventLastOrdinal : event ∉ first :: tail := by
      have named := distinct_of_snoc distinct ending erased erasedClass
      rw [erasedWord] at named
      exact (List.nodup_append.mp named).2.1.notMem
    have visibleScan := terminalSweep_complete inverse erasedWord eventLastOrdinal
      (erasedClass.symm ▸ visibleEnding)
    have eventFirst := (terminalSweep_cons_some visibleScan).1
    have usesAlphabet (name : Event) (member : name ∈ run.word) : name ∈ alphabet :=
      included (by rw [← represents, occurrences_ofRun, List.mem_toFinset]; exact member)
    have cube := forward base (usesAlphabet hidden (by simp [word]))
      (usesAlphabet first (by simp [word]))
      ⟨hiddenEvent, eventFirst, afterEvent, eventStep, hiddenFirst⟩
    obtain ⟨afterHidden, hiddenStep, eventFirstAfterHidden⟩ := cube.2.1
    obtain ⟨afterFirst, firstStep, _⟩ := cube.2.2
    let hiddenBase := base.snoc hidden afterHidden hiddenStep
    have hiddenSplit : run.word = hiddenBase.word ++ event :: first :: tail := by
      simp [hiddenBase, Run.snoc, word, List.append_assoc]
    obtain ⟨moved, movedWord, movedClass⟩ := swap_run hiddenSplit eventFirstAfterHidden
    have firstSwap : moved.word = base.word ++ hidden :: first :: event :: tail := by
      simp [hiddenBase, Run.snoc, movedWord, List.append_assoc]
    obtain ⟨restored, restoredWord, restoredClass⟩ := swap_run firstSwap cube.1
    let extended := base.snoc first afterFirst firstStep
    have pairWord : restored.word = extended.word ++ hidden :: event :: tail := by
      simp [extended, Run.snoc, restoredWord, List.append_assoc]
    exact ih (restoredClass.trans (movedClass.trans represents)) pairWord

private theorem cut_in_prefix (inverse : InverseCube A source)
    {total upper : RunClass A source} {X : Finset Event} (distinct : Distinct total)
    (upperPrefix : Prefix total upper) (cut : IsCut total X)
    (included : X ⊆ occurrences upper) : IsCut upper X := by
  obtain ⟨lower, lowerPrefix, lowerNames⟩ := exists_prefix_of_cut cut
  have division := Prefix.of_subset inverse distinct lowerPrefix upperPrefix (lowerNames.symm ▸ included)
  exact lowerNames ▸ division.isCut (upperPrefix.distinct distinct)

private theorem ending_of_lower_cut (inverse : InverseCube A source)
    {total : RunClass A source} {X : Finset Event} {event : Event}
    (distinct : Distinct total) (cut : IsCut total X) (fresh : event ∉ X)
    (names : occurrences total = insert event X) :
    ∃ head, Snoc head event total ∧ occurrences head = X := by
  have fullCut := names ▸ (Prefix.refl total).isCut distinct
  have step : Append total event X (insert event X) := ⟨cut, fullCut, fresh, rfl⟩
  obtain ⟨head, next, _, nextPrefix, headNames, nextNames, append⟩ := step.snoc inverse distinct
  have nextEq := Prefix.eq_of_occurrences inverse distinct nextPrefix (Prefix.refl total)
    (nextNames.trans names.symm)
  exact ⟨head, nextEq ▸ append, headNames⟩

omit [∀ state a b, Decidable (A.declared state a b)] in
private theorem ordered_pair_in_prefix {total upper : RunClass A source} {hidden event : Event}
    (division : Prefix total upper) (hiddenIn : hidden ∈ occurrences upper)
    (eventOut : event ∉ occurrences upper) (eventIn : event ∈ occurrences total) :
    ∃ base run : Run A source, ∃ before after : List Event,
      RunClass.ofRun run = total ∧ run.word = base.word ++ hidden :: (before ++ event :: after) := by
  obtain ⟨run, initial, tail, represents, initialClass, word⟩ := division
  have hiddenInInitial : hidden ∈ initial.word := by simpa [← initialClass] using hiddenIn
  have eventOutInitial : event ∉ initial.word := by simpa [← initialClass] using eventOut
  have eventInRun : event ∈ run.word := by simpa [← represents] using eventIn
  have eventInTail : event ∈ tail := by simpa [word, eventOutInitial] using eventInRun
  obtain ⟨beforeHidden, afterHidden, initialSplit, _⟩ := List.eq_append_cons_of_mem hiddenInInitial
  obtain ⟨beforeEvent, afterEvent, tailSplit, _⟩ := List.eq_append_cons_of_mem eventInTail
  have split : run.word = beforeHidden ++ hidden :: ((afterHidden ++ beforeEvent) ++ event :: afterEvent) := by
    simp [word, initialSplit, tailSplit, List.append_assoc]
  obtain ⟨base, baseWord⟩ := run.exists_append_prefix split
  exact ⟨base, run, afterHidden ++ beforeEvent, afterEvent, represents, by rwa [baseWord]⟩

/-- Above the least enabling cut, a middle-clean append cannot turn a
missing hidden-present cut into an actual one. -/
theorem no_repair_of_middle_forward (inverse : InverseCube A source)
    {total residual : RunClass A source} {hidden event : Event} {M X Y : Finset Event}
    (distinct : Distinct total) (ending : Snoc residual hidden total)
    (minimum : HiddenMinimum total residual hidden M) (aboveMinimum : M ⊆ X)
    (step : Append residual event X Y) (present : IsCut total (insert hidden Y))
    (forward : MiddleForward A source (occurrences total) event) :
    IsCut total (insert hidden X) := by
  obtain ⟨beforeCut, _⟩ := (residual_cut_iff inverse distinct ending).mp step.source
  obtain ⟨afterCut, hiddenAbsent⟩ := (residual_cut_iff inverse distinct ending).mp step.target
  have visible : event ≠ hidden := fun same =>
    hiddenAbsent (by rw [step.added, same]; exact Finset.mem_insert_self _ _)
  have eventAbsent : event ∉ insert hidden X := by simp [visible, step.fresh]
  obtain ⟨top, topPrefix, topNames⟩ := exists_prefix_of_cut present
  have namedTop := topPrefix.distinct distinct
  have afterCutInTop := cut_in_prefix inverse distinct topPrefix afterCut
    (topNames.symm ▸ Finset.subset_insert hidden Y)
  obtain ⟨erased, hiddenEnd, erasedNames⟩ :=
    ending_of_lower_cut inverse namedTop afterCutInTop hiddenAbsent topNames
  have erasedPrefix := topPrefix.trans ((Prefix.refl erased).of_snoc hiddenEnd)
  have beforeCutInErased := cut_in_prefix inverse distinct erasedPrefix beforeCut (by
    rw [erasedNames, step.added]
    exact Finset.subset_insert event X)
  obtain ⟨earlier, eventEnd, _⟩ := ending_of_lower_cut inverse (erasedPrefix.distinct distinct)
    beforeCutInErased step.fresh (erasedNames.trans step.added)
  obtain ⟨minTop, minPrefix, minNames⟩ := exists_prefix_of_cut minimum.presentCut
  have minSubset : occurrences minTop ⊆ occurrences top := by
    rw [minNames, topNames, step.added]
    exact Finset.insert_subset_insert hidden (aboveMinimum.trans (Finset.subset_insert event X))
  have minInTop := Prefix.of_subset inverse distinct minPrefix topPrefix minSubset
  have xNotMin : event ∉ occurrences minTop := by
    rw [minNames]
    exact fun member => eventAbsent (Finset.insert_subset_insert hidden aboveMinimum member)
  have xInTop : event ∈ occurrences top := by simp [topNames, step.added]
  obtain ⟨base, run, _, _, runClass, word⟩ := ordered_pair_in_prefix (hidden := hidden) minInTop
    (by simp [minNames]) xNotMin xInTop
  obtain ⟨initial, moved, movedWord, movedClass⟩ :=
    endable_to_before inverse namedTop hiddenEnd runClass word
  obtain ⟨head, eventEnding⟩ := terminal_pair_of_middle_forward inverse namedTop hiddenEnd eventEnd
    (cut_subset (topPrefix.isCut distinct)) forward movedClass movedWord
  have headNames : occurrences head = insert hidden X := by
    have erased := congrArg (fun names : Finset Event => names.erase event) (snoc_occurrences eventEnding)
    rw [topNames, step.added, Finset.insert_comm hidden event, Finset.erase_insert eventAbsent,
      Finset.erase_insert (snoc_fresh namedTop eventEnding)] at erased
    exact erased.symm
  exact headNames ▸ (topPrefix.trans ((Prefix.refl head).of_snoc eventEnding)).isCut distinct

omit [DecidableEq Event] [∀ state a b, Decidable (A.declared state a b)] in
/-- The lower half itself forces distinct raw labels, including when the
cube was obtained from an automaton on occurrence names. -/
theorem lowerHalf_distinct_labels {state : State} {left middle right : Event}
    (lower : LowerHalf A state left middle right) :
    left ≠ middle ∧ middle ≠ right ∧ left ≠ right := by
  obtain ⟨leftMiddle, middleRight, next, _, leftRight⟩ := lower
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    exact A.irreflexive _ _ leftMiddle
  · rintro rfl
    exact A.irreflexive _ _ middleRight
  · rintro rfl
    exact A.irreflexive next _ leftRight

/-- A reachable failure with the selected label on the right. Symmetry of the
two outer positions allows a failure on the left to be recorded in this form.
The selected label belongs to the seed alphabet in the applications below. -/
def OuterFailure (A : Automaton State Event) (source : State) (alphabet : Finset Event)
    (selected : Event) : Prop :=
  ∃ (base : Run A source) (outer middle : Event), outer ∈ alphabet ∧ middle ∈ alphabet ∧
    LowerHalf A base.target outer middle selected ∧ ¬ UpperHalf A base.target outer middle selected

/-- A reachable failure with the selected label in the middle. -/
def MiddleFailure (A : Automaton State Event) (source : State) (alphabet : Finset Event)
    (selected : Event) : Prop :=
  ∃ (base : Run A source) (left right : Event), left ∈ alphabet ∧ right ∈ alphabet ∧
    LowerHalf A base.target left selected right ∧ ¬ UpperHalf A base.target left selected right

omit [DecidableEq Event] [∀ state a b, Decidable (A.declared state a b)] in
theorem outerFailure_of_left {alphabet : Finset Event} {base : Run A source} {left middle right : Event}
    (middleIn : middle ∈ alphabet) (rightIn : right ∈ alphabet)
    (lower : LowerHalf A base.target left middle right)
    (failure : ¬ UpperHalf A base.target left middle right) :
    OuterFailure A source alphabet left := by
  obtain ⟨leftMiddle, middleRight, next, step, leftRight⟩ := lower
  refine ⟨base, right, middle, rightIn, middleIn, ⟨A.symmetric middleRight,
    A.symmetric leftMiddle, next, step, A.symmetric leftRight⟩, ?_⟩
  rintro ⟨rightLeft, ⟨afterRight, stepRight, middleLeft⟩, ⟨afterLeft, stepLeft, rightMiddle⟩⟩
  exact failure ⟨A.symmetric rightLeft, ⟨afterLeft, stepLeft, A.symmetric rightMiddle⟩,
    ⟨afterRight, stepRight, A.symmetric middleLeft⟩⟩

omit [DecidableEq Event] [∀ state a b, Decidable (A.declared state a b)] in
theorem outerForward_iff_no_failure {alphabet : Finset Event} {selected : Event} :
    OuterForward A source alphabet selected ↔ ¬ OuterFailure A source alphabet selected := by
  constructor
  · rintro forward ⟨base, outer, middle, outerIn, middleIn, lower, failure⟩
    exact failure (forward base outerIn middleIn lower)
  · intro noFailure base outer middle outerIn middleIn lower
    classical
    by_contra failure
    exact noFailure ⟨base, outer, middle, outerIn, middleIn, lower, failure⟩

omit [DecidableEq Event] [∀ state a b, Decidable (A.declared state a b)] in
theorem middleForward_iff_no_failure {alphabet : Finset Event} {selected : Event} :
    MiddleForward A source alphabet selected ↔ ¬ MiddleFailure A source alphabet selected := by
  constructor
  · rintro forward ⟨base, left, right, leftIn, rightIn, lower, failure⟩
    exact failure (forward base leftIn rightIn lower)
  · intro noFailure base left right leftIn rightIn lower
    classical
    by_contra failure
    exact noFailure ⟨base, left, right, leftIn, rightIn, lower, failure⟩

omit [∀ state a b, Decidable (A.declared state a b)] in
theorem outerForward_onOccurrences (label : Name → Event) {alphabet : Finset Name} {selected : Name}
    (forward : OuterForward A source (alphabet.image label) (label selected)) :
    OuterForward (A.onOccurrences label) source alphabet selected := by
  intro base outer middle outerIn middleIn lower
  exact forward base.forgetOccurrences (Finset.mem_image_of_mem label outerIn)
    (Finset.mem_image_of_mem label middleIn) lower

omit [∀ state a b, Decidable (A.declared state a b)] in
theorem middleForward_onOccurrences (label : Name → Event) {alphabet : Finset Name} {selected : Name}
    (forward : MiddleForward A source (alphabet.image label) (label selected)) :
    MiddleForward (A.onOccurrences label) source alphabet selected := by
  intro base left right leftIn rightIn lower
  exact forward base.forgetOccurrences (Finset.mem_image_of_mem label leftIn)
    (Finset.mem_image_of_mem label rightIn) lower

section Tagged

variable [DecidableEq Name] {label : Name → Event}
variable {total residual : RunClass (A.onOccurrences label) source} {hidden event : Name}

local instance (state : State) (left right : Name) :
    Decidable ((A.onOccurrences label).declared state left right) :=
  inferInstanceAs (Decidable (A.declared state (label left) (label right)))

/-- A named append obstruction forces a reachable outer-role forward failure
for each of the hidden and the blocked raw labels. -/
theorem outer_failures_of_named_obstruction (inverse : InverseCube A source)
    (distinct : Distinct total) (ending : Snoc residual hidden total)
    {X : Finset Name} (obstruction : EdgeObstruction total residual hidden X event) :
    OuterFailure A source ((occurrences total).image label) (label hidden) ∧
      OuterFailure A source ((occurrences total).image label) (label event) := by
  have rawInverse := inverseCube_onOccurrences label inverse
  constructor
  · classical
    by_contra none
    have forward := outerForward_onOccurrences label (outerForward_iff_no_failure.mpr none)
    exact obstruction.blocked
      (lift_append_of_outer_forward rawInverse distinct ending obstruction.residualStep
        obstruction.afterHidden (.inr forward))
  · classical
    by_contra none
    have forward := outerForward_onOccurrences label (outerForward_iff_no_failure.mpr none)
    exact obstruction.blocked
      (lift_append_of_outer_forward rawInverse distinct ending obstruction.residualStep
        obstruction.afterHidden (.inl forward))

/-- A named append that restores a missing lift above the least enabling cut
forces a reachable middle-role forward failure for its raw label. -/
theorem middle_failure_of_named_repair (inverse : InverseCube A source)
    (distinct : Distinct total) (ending : Snoc residual hidden total)
    {M X Y : Finset Name} (minimum : HiddenMinimum total residual hidden M)
    (aboveMinimum : M ⊆ X) (step : Append residual event X Y)
    (blocked : ¬ IsCut total (insert hidden X)) (present : IsCut total (insert hidden Y)) :
    MiddleFailure A source ((occurrences total).image label) (label event) := by
  classical
  by_contra none
  have forward := middleForward_onOccurrences label (middleForward_iff_no_failure.mpr none)
  exact blocked (no_repair_of_middle_forward (inverseCube_onOccurrences label inverse) distinct
    ending minimum aboveMinimum step present forward)

/-- The raw outer-role law suffices to hide one named occurrence, even when
other occurrences have the same raw label. -/
theorem safe_onOccurrences_of_hidden_outer_forward (inverse : InverseCube A source)
    (distinct : Distinct total) (ending : Snoc residual hidden total)
    (forward : OuterForward A source ((occurrences total).image label) (label hidden)) :
    Safe total residual hidden :=
  safe_of_hidden_outer_forward (inverseCube_onOccurrences label inverse) distinct ending
    (outerForward_onOccurrences label forward)

end Tagged

end Minerva.Experiments.RunKoszul.EndingCells.LiveHiding

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.joint_cut_of_outer_forward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.joint_cut_of_outer_forward

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.lift_append_of_outer_forward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.lift_append_of_outer_forward

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.safe_of_hidden_outer_forward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.safe_of_hidden_outer_forward

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.no_repair_of_middle_forward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.no_repair_of_middle_forward

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.lowerHalf_distinct_labels' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.lowerHalf_distinct_labels

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.outerFailure_of_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.outerFailure_of_left

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.outerForward_iff_no_failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.outerForward_iff_no_failure

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.middleForward_iff_no_failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.middleForward_iff_no_failure

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.outerForward_onOccurrences' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.outerForward_onOccurrences

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.middleForward_onOccurrences' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.middleForward_onOccurrences

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.outer_failures_of_named_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.outer_failures_of_named_obstruction

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.middle_failure_of_named_repair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.middle_failure_of_named_repair

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.safe_onOccurrences_of_hidden_outer_forward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.safe_onOccurrences_of_hidden_outer_forward
