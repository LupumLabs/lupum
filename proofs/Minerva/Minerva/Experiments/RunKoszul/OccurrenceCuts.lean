import Minerva.Experiments.RunKoszul.TerminalPrefixes
import Mathlib.Data.Finset.Lattice.Lemmas

/-!
# Occurrence cuts of a declared-exchange class

Occurrence names can carry the same raw label. A seed uses each name once.
Its cuts are the occurrence sets of initial segments of representatives. Under
the reachable inverse cube law, each cut identifies its actual prefix class,
and inclusion is witnessed by actual class extensions.
-/

namespace Minerva.Experiments.RunKoszul.EndingCells

universe u v w

variable {State : Type u} {Event : Type v} {Name : Type w}

/-- Read the raw label of an occurrence at the transition and declaration
boundaries. Equal raw labels do not acquire a declaration. -/
def Automaton.onOccurrences (A : Automaton State Event) (label : Name → Event) :
    Automaton State Name where
  step state name := A.step state (label name)
  declared state first second := A.declared state (label first) (label second)
  symmetric := A.symmetric
  irreflexive state name := A.irreflexive state (label name)
  square := A.square

theorem Automaton.execute_onOccurrences (A : Automaton State Event) (label : Name → Event)
    (state : State) (word : List Name) :
    (A.onOccurrences label).execute state word = A.execute state (word.map label) := by
  induction word generalizing state with
  | nil => rfl
  | cons name tail ih =>
    change (A.step state (label name) >>= fun next => (A.onOccurrences label).execute next tail) =
      (A.step state (label name) >>= fun next => A.execute next (tail.map label))
    simp only [ih]

variable {A : Automaton State Event} {source : State}

/-- Forget the occurrence names while preserving the source and target. -/
def Run.forgetOccurrences {label : Name → Event} (run : Run (A.onOccurrences label) source) :
    Run A source :=
  ⟨run.word.map label, run.target, by
    rw [← A.execute_onOccurrences]
    exact run.executed⟩

theorem inverseCube_onOccurrences (label : Name → Event) (inverse : InverseCube A source) :
    InverseCube (A.onOccurrences label) source := by
  intro run left middle right upper
  exact inverse run.forgetOccurrences (label left) (label middle) (label right) upper

theorem Flip.forgetOccurrences {label : Name → Event}
    {r s : Run (A.onOccurrences label) source}
    (flip : Flip (A.onOccurrences label) source r s) :
    Flip A source r.forgetOccurrences s.forgetOccurrences := by
  cases flip with
  | swap base first second tail declared rWord sWord =>
    exact .swap base.forgetOccurrences (label first) (label second) (tail.map label) declared
      (by simp [Run.forgetOccurrences, rWord]) (by simp [Run.forgetOccurrences, sWord])

theorem Flips.forgetOccurrences {label : Name → Event}
    {r s : Run (A.onOccurrences label) source}
    (path : Flips (A.onOccurrences label) source r s) :
    Flips A source r.forgetOccurrences s.forgetOccurrences := by
  induction path with
  | refl => exact .refl
  | tail _ step ih => exact .tail ih step.forgetOccurrences

private theorem lift_occurrence_flip {label : Name → Event} {r s : Run A source}
    (flip : Flip A source r s) {tagged : Run (A.onOccurrences label) source}
    (raw : tagged.forgetOccurrences = r) :
    ∃ next, Flip (A.onOccurrences label) source tagged next ∧ next.forgetOccurrences = s := by
  cases flip with
  | swap base first second tail declared rWord sWord =>
    have mapped : tagged.word.map label = base.word ++ first :: second :: tail :=
      (congrArg Run.word raw).trans rWord
    obtain ⟨initial, suffix, split, initialLabel, suffixLabel⟩ := List.map_eq_append_iff.mp mapped
    obtain ⟨firstName, afterFirst, suffixSplit, firstLabel, afterLabel⟩ :=
      List.map_eq_cons_iff.mp suffixLabel
    obtain ⟨secondName, names, afterSplit, secondLabel, namesLabel⟩ :=
      List.map_eq_cons_iff.mp afterLabel
    have taggedWord : tagged.word = initial ++ firstName :: secondName :: names := by
      rw [split, suffixSplit, afterSplit]
    obtain ⟨taggedBase, baseWord⟩ := tagged.exists_append_prefix taggedWord
    have baseEq : taggedBase.forgetOccurrences = base :=
      Run.eq_of_word (by simpa [Run.forgetOccurrences, baseWord] using initialLabel)
    have sameTarget : taggedBase.target = base.target := congrArg Run.target baseEq
    have square : (A.onOccurrences label).declared taggedBase.target firstName secondName := by
      change A.declared taggedBase.target (label firstName) (label secondName)
      rwa [sameTarget, firstLabel, secondLabel]
    have nextWord : (taggedBase.word ++ secondName :: firstName :: names).map label = s.word := by
      rw [baseWord, List.map_append, initialLabel, sWord]
      simp [firstLabel, secondLabel, namesLabel]
    let next : Run (A.onOccurrences label) source :=
      ⟨taggedBase.word ++ secondName :: firstName :: names, s.target, by
        rw [A.execute_onOccurrences, nextWord]
        exact s.executed⟩
    exact ⟨next, .swap taggedBase firstName secondName names square
      (by simpa [baseWord] using taggedWord) rfl, Run.eq_of_word nextWord⟩

/-- Every raw representative lifts by transporting the seed's occurrence
names along its declared flips. -/
theorem flips_lift_occurrences {label : Name → Event} (seed : Run (A.onOccurrences label) source)
    {run : Run A source} (path : Flips A source seed.forgetOccurrences run) :
    ∃ tagged, Flips (A.onOccurrences label) source seed tagged ∧ tagged.forgetOccurrences = run := by
  induction path with
  | refl => exact ⟨seed, .refl, rfl⟩
  | tail _ step ih =>
    obtain ⟨prior, priorPath, projects⟩ := ih
    obtain ⟨next, exchange, raw⟩ := lift_occurrence_flip step projects
    exact ⟨next, .tail priorPath exchange, raw⟩

/-- Fibers of equal raw labels retain their order, even if different raw
labels have identical transition maps. -/
theorem Flips.preserves_label_order [DecidableEq Event] {label : Name → Event}
    {r s : Run (A.onOccurrences label) source}
    (path : Flips (A.onOccurrences label) source r s) (raw : Event) :
    r.word.filter (fun name => decide (label name = raw)) =
      s.word.filter (fun name => decide (label name = raw)) := by
  induction path with
  | refl => rfl
  | tail _ step ih =>
    refine ih.trans ?_
    cases step with
    | swap base first second tail declared rWord sWord =>
      change A.declared base.target (label first) (label second) at declared
      by_cases firstLabel : label first = raw <;> by_cases secondLabel : label second = raw
      · exact (A.irreflexive base.target raw
          (by simpa [firstLabel, secondLabel] using declared)).elim
      all_goals simp [rWord, sWord, firstLabel, secondLabel]

private theorem eq_of_label_orders [DecidableEq Event] (label : Name → Event)
    (r s : List Name) (sameLabels : r.map label = s.map label)
    (sameOrder : ∀ raw, r.filter (fun name => decide (label name = raw)) =
      s.filter (fun name => decide (label name = raw))) : r = s := by
  induction r generalizing s with
  | nil => simpa using sameLabels
  | cons first rest ih =>
    cases s with
    | nil => simp at sameLabels
    | cons second tail =>
      obtain ⟨head, remaining⟩ := List.cons.inj sameLabels
      have ordered := sameOrder (label second)
      have equal : first = second := by
        simp only [List.filter_cons, head, decide_true, if_true] at ordered
        exact (List.cons.inj ordered).1
      subst second
      have sameTails (raw : Event) :=
        sameOrder raw
      have tails : rest = tail := ih tail remaining (fun raw => by
        by_cases keeps : label first = raw <;> simpa [keeps] using sameTails raw)
      rw [tails]

/-- Within one rooted tagged class, forgetting names identifies no distinct
representatives. Equal raw labels use their original ordinal order. -/
theorem forgetOccurrences_injective_in_class [DecidableEq Event] {label : Name → Event}
    {seed r s : Run (A.onOccurrences label) source}
    (left : Flips (A.onOccurrences label) source seed r)
    (right : Flips (A.onOccurrences label) source seed s)
    (same : r.forgetOccurrences = s.forgetOccurrences) : r = s :=
  Run.eq_of_word (eq_of_label_orders label r.word s.word (congrArg Run.word same)
    (fun raw => (left.preserves_label_order raw).symm.trans (right.preserves_label_order raw)))

namespace LiveHiding

variable [DecidableEq Event]

/-- Every representative contains the same occurrence names. -/
def occurrences (run : RunClass A source) : Finset Event :=
  Quotient.lift (fun representative => representative.word.toFinset)
    (fun _ _ path => Finset.ext fun event => by
      simp only [List.mem_toFinset]
      exact (flips_perm path).mem_iff) run

@[simp] theorem occurrences_ofRun (run : Run A source) :
    occurrences (RunClass.ofRun run) = run.word.toFinset := rfl

/-- Each identifier is used at most once in the class. The raw labels read by
the automaton can repeat. -/
def Distinct (total : RunClass A source) : Prop :=
  ∀ run : Run A source, RunClass.ofRun run = total → run.word.Nodup

omit [DecidableEq Event] in
theorem distinct_of_word {run : Run A source} (named : run.word.Nodup) :
    Distinct (RunClass.ofRun run) := by
  intro other represents
  exact (flips_perm (RunClass.eq_iff_flips.mp represents)).nodup_iff.mpr named

theorem snoc_occurrences {head total : RunClass A source} {event : Event}
    (ending : Snoc head event total) : occurrences total = insert event (occurrences head) := by
  obtain ⟨run, target, step, rfl, rfl⟩ := ending
  simp [Run.snoc, List.toFinset_append]

omit [DecidableEq Event] in
theorem distinct_of_snoc {head total : RunClass A source} {event : Event}
    (distinct : Distinct total) (ending : Snoc head event total) : Distinct head := by
  intro run represents
  obtain ⟨step, extended⟩ := ending.of_representative represents
  have nodup : (run.word ++ [event]).Nodup :=
    distinct (run.snoc event total.target step) extended
  exact (List.nodup_append.mp nodup).1

theorem snoc_fresh {head total : RunClass A source} {event : Event}
    (distinct : Distinct total) (ending : Snoc head event total) : event ∉ occurrences head := by
  obtain ⟨run, target, step, rfl, rfl⟩ := ending
  have nodup : (run.word ++ [event]).Nodup :=
    distinct (run.snoc event target step) rfl
  simpa using fun inside => (List.nodup_append.mp nodup).2.2 event inside event (by simp) rfl

/-- An actual named cut is witnessed by a representative, on the original
occurrence set. -/
abbrev IsCut (total : RunClass A source) (X : Finset Event) : Prop :=
  total.HasDistinctPrefix X

theorem cut_subset {total : RunClass A source} {X : Finset Event}
    (cut : IsCut total X) : X ⊆ occurrences total := by
  obtain ⟨run, initial, tail, rfl, _, rfl, word⟩ := cut
  intro event member
  simp only [occurrences_ofRun, List.mem_toFinset] at member ⊢
  rw [word]
  exact List.mem_append_left _ member

/-- A representative of the total class begins with a representative of the
specified prefix class. -/
def Prefix (total head : RunClass A source) : Prop :=
  ∃ (run base : Run A source) (suffix : List Event), RunClass.ofRun run = total ∧
    RunClass.ofRun base = head ∧ run.word = base.word ++ suffix

omit [DecidableEq Event] in
theorem Prefix.refl (total : RunClass A source) : Prefix total total := by
  obtain ⟨run, represents⟩ := Quotient.exists_rep total
  exact ⟨run, run, [], represents, represents, by simp⟩

omit [DecidableEq Event] in
theorem Prefix.of_snoc {head middle total : RunClass A source} {event : Event}
    (witness : Prefix middle head) (ending : Snoc middle event total) : Prefix total head := by
  obtain ⟨run, base, tail, represents, initial, word⟩ := witness
  obtain ⟨step, extended⟩ := ending.of_representative represents
  exact ⟨run.snoc event total.target step, base, tail ++ [event], extended, initial,
    by simp [Run.snoc, word, List.append_assoc]⟩

omit [DecidableEq Event] in
theorem Prefix.distinct {head total : RunClass A source}
    (witness : Prefix total head) (distinct : Distinct total) : Distinct head := by
  obtain ⟨run, base, tail, represents, initial, word⟩ := witness
  have named := distinct run represents
  rw [word] at named
  exact initial ▸ distinct_of_word (List.nodup_append.mp named).1

theorem Prefix.isCut {head total : RunClass A source}
    (witness : Prefix total head) (distinct : Distinct total) : IsCut total (occurrences head) := by
  obtain ⟨run, base, tail, represents, initial, word⟩ := witness
  have named := distinct run represents
  rw [word] at named
  exact ⟨run, base.word, tail, represents, (List.nodup_append.mp named).1,
    by rw [← initial, occurrences_ofRun], word⟩

theorem exists_prefix_of_cut {total : RunClass A source} {X : Finset Event}
    (cut : IsCut total X) : ∃ head, Prefix total head ∧ occurrences head = X := by
  obtain ⟨run, initial, tail, represents, _, names, word⟩ := cut
  obtain ⟨base, baseWord⟩ := run.exists_append_prefix word
  exact ⟨RunClass.ofRun base, ⟨run, base, tail, represents, rfl, by simpa [baseWord] using word⟩,
    by simpa [baseWord] using names⟩

omit [DecidableEq Event] in
theorem Prefix.snoc_path {head total : RunClass A source} (witness : Prefix total head) :
    Relation.ReflTransGen (fun x y : RunClass A source => ∃ event, Snoc x event y) head total := by
  obtain ⟨run, base, tail, rfl, rfl, word⟩ := witness
  induction tail using List.reverseRecOn generalizing run with
  | nil =>
    have equal : run = base := Run.eq_of_word (by simpa using word)
    rw [equal]
  | append_singleton tail event ih =>
    rw [← List.append_assoc] at word
    obtain ⟨middle, middleWord, _⟩ := run.exists_snoc word
    exact .tail (ih middle middleWord) ⟨event, Snoc.of_word middle run (by rwa [middleWord])⟩

omit [DecidableEq Event] in
theorem Prefix.trans {small middle total : RunClass A source}
    (upper : Prefix total middle) (lower : Prefix middle small) : Prefix total small := by
  have path := upper.snoc_path
  clear upper
  induction path with
  | refl => exact lower
  | tail _ step ih =>
    obtain ⟨_, ending⟩ := step
    exact ih.of_snoc ending

variable [∀ state a b, Decidable (A.declared state a b)]

/-- Erasing an endable outsider preserves the actual prefix class. -/
theorem Prefix.erase_terminal (inverse : InverseCube A source)
    {head small total : RunClass A source} {event : Event}
    (witness : Prefix total small) (ending : Snoc head event total)
    (distinct : Distinct total) (outside : event ∉ occurrences small) : Prefix head small := by
  obtain ⟨run, base, tail, represents, initial, word⟩ := witness
  have eventInTotal : event ∈ occurrences total := by simp [snoc_occurrences ending]
  have eventInRun : event ∈ run.word := by simpa [← represents] using eventInTotal
  have eventOutside : event ∉ base.word := by simpa [← initial] using outside
  have eventInTail : event ∈ tail := by simpa [word, eventOutside] using eventInRun
  obtain ⟨before, after, tailSplit, _⟩ := List.eq_append_cons_of_mem eventInTail
  have suffixDistinct : (event :: after).Nodup := by
    have named := distinct run represents
    rw [word, tailSplit, ← List.append_assoc] at named
    exact (List.nodup_append.mp named).2.1
  have runSplit : run.word = (base.word ++ before) ++ event :: after := by
    simp [word, tailSplit, List.append_assoc]
  obtain ⟨crossingBase, crossingWord⟩ := run.exists_append_prefix runSplit
  rw [← crossingWord] at runSplit
  have actual : Snoc head event (RunClass.ofRun run) := represents.symm ▸ ending
  have scanned := terminalSweep_complete inverse runSplit suffixDistinct.notMem actual
  obtain ⟨residual, residualWord, _, residualEnding⟩ := terminalSweep_sound runSplit scanned
  have residualClass := snoc_right_cancel inverse residualEnding actual
  exact ⟨residual, base, before ++ after, residualClass, initial,
    by simpa [crossingWord, List.append_assoc] using residualWord⟩

/-- Inclusion of two actual cuts lifts to a witnessed left division. -/
theorem Prefix.of_subset (inverse : InverseCube A source) {small big total : RunClass A source}
    (distinct : Distinct total) (lower : Prefix total small) (upper : Prefix total big)
    (subset : occurrences small ⊆ occurrences big) : Prefix big small := by
  obtain ⟨run, base, tail, rfl, rfl, word⟩ := upper
  induction tail using List.reverseRecOn generalizing run with
  | nil =>
    have equal : run = base := Run.eq_of_word (by simpa using word)
    exact equal ▸ lower
  | append_singleton tail event ih =>
    rw [← List.append_assoc] at word
    obtain ⟨middle, middleWord, _⟩ := run.exists_snoc word
    have ending := Snoc.of_word middle run (by rwa [middleWord])
    have outside : event ∉ occurrences small := by
      intro inside
      have baseMember : event ∈ base.word := by simpa using subset inside
      have middleMember : event ∈ occurrences (RunClass.ofRun middle) := by
        simp [middleWord, baseMember]
      exact snoc_fresh distinct ending middleMember
    exact ih middle (distinct_of_snoc distinct ending)
      (lower.erase_terminal inverse ending distinct outside) middleWord

/-- The cut names recover the actual prefix class. This does not use
injectivity of the raw transition maps. -/
theorem Prefix.eq_of_occurrences (inverse : InverseCube A source)
    {small big total : RunClass A source} (distinct : Distinct total)
    (lower : Prefix total small) (upper : Prefix total big)
    (names : occurrences small = occurrences big) : small = big := by
  have division := Prefix.of_subset inverse distinct lower upper (by rw [names])
  have named := upper.distinct distinct
  obtain ⟨run, base, tail, rfl, rfl, word⟩ := division
  cases tail with
  | nil => exact congrArg RunClass.ofRun (Run.eq_of_word (by simpa using word.symm))
  | cons event tail =>
    have rest := named run rfl
    rw [word] at rest
    have present : event ∈ run.word := by simp [word]
    have kept : event ∈ base.word := by
      apply List.mem_toFinset.mp
      change event ∈ occurrences (RunClass.ofRun base)
      rw [names]
      exact List.mem_toFinset.mpr present
    exact ((List.nodup_append.mp rest).2.2 event kept event (by simp) rfl).elim

/-- Every residual cut has its original occurrence names and excludes the
erased occurrence. -/
theorem residual_cut_iff (inverse : InverseCube A source)
    {total residual : RunClass A source} {hidden : Event} {Y : Finset Event}
    (distinct : Distinct total) (ending : Snoc residual hidden total) :
    IsCut residual Y ↔ IsCut total Y ∧ hidden ∉ Y := by
  constructor
  · intro cut
    exact ⟨cut.of_snoc ending, fun member => snoc_fresh distinct ending (cut_subset cut member)⟩
  · rintro ⟨cut, absent⟩
    exact cut.erase_terminal inverse ending (.inl absent)

/-- Delete the designated final name from the prefix of its witnessing
representative and from the full representative. -/
theorem erase_cut (inverse : InverseCube A source)
    {total residual : RunClass A source} {hidden : Event} {X : Finset Event}
    (distinct : Distinct total) (ending : Snoc residual hidden total) (cut : IsCut total X) :
    IsCut residual (X.erase hidden) := by
  by_cases member : hidden ∈ X
  · obtain ⟨run, initial, tail, represents, initialDistinct, rfl, word⟩ := cut
    have inInitial : hidden ∈ initial := by simpa using member
    obtain ⟨before, after, split, _⟩ := List.eq_append_cons_of_mem inInitial
    have runWord : run.word = before ++ hidden :: (after ++ tail) := by
      simp [word, split, List.append_assoc]
    have named := distinct run represents
    rw [runWord] at named
    obtain ⟨base, baseWord⟩ := run.exists_append_prefix runWord
    rw [← baseWord] at runWord
    have actual : Snoc residual hidden (RunClass.ofRun run) := represents.symm ▸ ending
    have scan := terminalSweep_complete inverse runWord
      (List.nodup_append.mp named).2.1.notMem actual
    obtain ⟨erased, erasedWord, _, erasedEnding⟩ := terminalSweep_sound runWord scan
    have remaining := List.nodup_append.mp named
    have absentBefore : hidden ∉ before := fun inside =>
      remaining.2.2 hidden inside hidden (by simp) rfl
    have absentAfter : hidden ∉ after := fun inside => remaining.2.1.notMem (by simp [inside])
    refine ⟨erased, before ++ after, tail, snoc_right_cancel inverse erasedEnding actual,
      ?_, ?_, ?_⟩
    · have subword : List.Sublist (before ++ after) initial := by
        rw [split]
        exact (List.sublist_cons_self hidden after).append_left before
      exact List.Nodup.sublist subword initialDistinct
    · ext name
      simp only [Finset.mem_erase, List.mem_toFinset, List.mem_append, split, List.mem_cons]
      by_cases equal : name = hidden
      · subst name
        simp [absentBefore, absentAfter]
      · simp [equal]
    · simpa [baseWord, List.append_assoc] using erasedWord
  · rw [Finset.erase_eq_of_notMem member]
    exact (residual_cut_iff inverse distinct ending).mpr ⟨cut, member⟩

/-- A named append has two actual cuts. The one-occurrence difference is
realized by a class append under the reachable inverse law. -/
structure Append (total : RunClass A source) (event : Event) (X Y : Finset Event) : Prop where
  source : IsCut total X
  target : IsCut total Y
  fresh : event ∉ X
  added : Y = insert event X

/-- Named undo uses the reverse of a witnessed append. -/
abbrev Undo (total : RunClass A source) (event : Event) (X Y : Finset Event) : Prop :=
  Append total event Y X

theorem Append.snoc (inverse : InverseCube A source)
    {total : RunClass A source} {X Y : Finset Event} {event : Event}
    (distinct : Distinct total) (step : Append total event X Y) :
    ∃ head next, Prefix total head ∧ Prefix total next ∧
      occurrences head = X ∧ occurrences next = Y ∧ Snoc head event next := by
  obtain ⟨head, before, beforeNames⟩ := exists_prefix_of_cut step.source
  obtain ⟨next, after, afterNames⟩ := exists_prefix_of_cut step.target
  have included : occurrences head ⊆ occurrences next := by
    rw [beforeNames, afterNames, step.added]
    exact Finset.subset_insert _ _
  have division := Prefix.of_subset inverse distinct before after included
  have named := after.distinct distinct
  obtain ⟨added, base, tail, rfl, rfl, word⟩ := division
  have baseNodup := before.distinct distinct base rfl
  have addedNodup := named added rfl
  have card : added.word.toFinset.card = base.word.toFinset.card + 1 := by
    change (occurrences (RunClass.ofRun added)).card =
      (occurrences (RunClass.ofRun base)).card + 1
    rw [beforeNames, afterNames, step.added, Finset.card_insert_of_notMem step.fresh]
  rw [List.toFinset_card_of_nodup addedNodup, List.toFinset_card_of_nodup baseNodup, word,
    List.length_append] at card
  obtain ⟨last, rfl⟩ := List.length_eq_one_iff.mp (show tail.length = 1 by omega)
  have wordNames : added.word.toFinset = insert event base.word.toFinset := by
    change occurrences (RunClass.ofRun added) = insert event (occurrences (RunClass.ofRun base))
    rw [beforeNames, afterNames, step.added]
  have present : event ∈ added.word := by
    rw [← List.mem_toFinset, wordNames]
    exact Finset.mem_insert_self _ _
  have notBefore : event ∉ base.word := by
    intro member
    exact step.fresh (beforeNames ▸ List.mem_toFinset.mpr member)
  have lastIsNamed : event = last := by simpa [word, notBefore] using present
  subst last
  exact ⟨_, _, before, after, beforeNames, afterNames, Snoc.of_word base added word⟩

/-- A witnessed division supplies a chain of single-name appends in the fixed
ambient class. -/
theorem append_path_of_subset (inverse : InverseCube A source)
    {total : RunClass A source} {X Y : Finset Event}
    (distinct : Distinct total) (lower : IsCut total X) (upper : IsCut total Y) (included : X ⊆ Y) :
    Relation.ReflTransGen (fun S T => ∃ event, Append total event S T) X Y := by
  obtain ⟨head, before, rfl⟩ := exists_prefix_of_cut lower
  obtain ⟨next, after, rfl⟩ := exists_prefix_of_cut upper
  have division := Prefix.of_subset inverse distinct before after included
  have liftPath {first last : RunClass A source}
      (path : Relation.ReflTransGen (fun x y : RunClass A source => ∃ event, Snoc x event y)
        first last) (bounded : Prefix total last) :
      Relation.ReflTransGen (fun S T => ∃ event, Append total event S T)
        (occurrences first) (occurrences last) := by
    induction path with
    | refl => exact .refl
    | tail _ step ih =>
      obtain ⟨event, ending⟩ := step
      have intermediate := bounded.trans ((Prefix.refl _).of_snoc ending)
      exact .tail (ih intermediate) ⟨event, intermediate.isCut distinct,
        bounded.isCut distinct, snoc_fresh (bounded.distinct distinct) ending,
        snoc_occurrences ending⟩
  exact liftPath division.snoc_path after

/-- The unique smallest actual cut containing a chosen subset of names. -/
structure LeastCut (total : RunClass A source) (selected result : Finset Event) : Prop where
  cut : IsCut total result
  contains : selected ⊆ result
  least : ∀ ⦃other⦄, IsCut total other → selected ⊆ other → result ⊆ other

/-- A terminal outsider can be deleted without altering the least cut. If no
terminal outsider remains, a proper cut covering the chosen subset would
witness one as the final occurrence of its nonempty suffix. -/
theorem exists_least_cut (inverse : InverseCube A source)
    {total : RunClass A source} {selected : Finset Event}
    (distinct : Distinct total) (included : selected ⊆ occurrences total) :
    ∃ result, LeastCut total selected result := by
  classical
  generalize size : total.length = n
  induction n using Nat.strongRecOn generalizing total with
  | ind n ih =>
    by_cases removable : ∃ head event, Snoc head event total ∧ event ∉ selected
    · obtain ⟨head, event, ending, outside⟩ := removable
      have shorter : head.length < n := by rw [← size, ending.length]; omega
      have kept : selected ⊆ occurrences head := by
        intro x chosen
        have present := included chosen
        rw [snoc_occurrences ending, Finset.mem_insert] at present
        rcases present with rfl | present
        · exact (outside chosen).elim
        · exact present
      obtain ⟨result, least⟩ :=
        ih head.length shorter (distinct_of_snoc distinct ending) kept rfl
      refine ⟨result, least.cut.of_snoc ending, least.contains, ?_⟩
      intro other cut covers
      exact (least.least (erase_cut inverse distinct ending cut)
        (Finset.subset_erase.mpr ⟨covers, outside⟩)).trans (Finset.erase_subset _ _)
    · refine ⟨occurrences total, (Prefix.refl _).isCut distinct, included, ?_⟩
      intro other cut covers
      obtain ⟨run, initial, tail, rfl, _, rfl, word⟩ := cut
      cases tail using List.reverseRecOn with
      | nil =>
        have same : run.word = initial := by simpa using word
        rw [occurrences_ofRun, same]
      | append_singleton rest event =>
        rw [← List.append_assoc] at word
        obtain ⟨head, headWord, _⟩ := run.exists_snoc word
        have ending := Snoc.of_word head run (by rwa [headWord])
        have outside : event ∉ selected := by
          intro chosen
          have present : event ∈ initial := List.mem_toFinset.mp (covers chosen)
          exact snoc_fresh distinct ending (by simp [headWord, present])
        exact (removable ⟨_, _, ending, outside⟩).elim

theorem cut_inter (inverse : InverseCube A source)
    {total : RunClass A source} {X Y : Finset Event} (distinct : Distinct total)
    (leftCut : IsCut total X) (rightCut : IsCut total Y) : IsCut total (X ∩ Y) := by
  obtain ⟨result, least⟩ := exists_least_cut inverse distinct
    (Finset.inter_subset_left.trans (cut_subset leftCut) : X ∩ Y ⊆ occurrences total)
  have subLeft := least.least leftCut Finset.inter_subset_left
  have subRight := least.least rightCut Finset.inter_subset_right
  have same := Finset.Subset.antisymm (Finset.subset_inter subLeft subRight) least.contains
  exact same ▸ least.cut

end LiveHiding
end Minerva.Experiments.RunKoszul.EndingCells

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.Automaton.execute_onOccurrences' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.Automaton.execute_onOccurrences

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.inverseCube_onOccurrences' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.inverseCube_onOccurrences

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.Flip.forgetOccurrences' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.Flip.forgetOccurrences

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.Flips.forgetOccurrences' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.Flips.forgetOccurrences

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.flips_lift_occurrences' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.flips_lift_occurrences

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.Flips.preserves_label_order' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.Flips.preserves_label_order

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.forgetOccurrences_injective_in_class' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.forgetOccurrences_injective_in_class

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.occurrences_ofRun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.occurrences_ofRun

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.distinct_of_word' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.distinct_of_word

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.snoc_occurrences' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.snoc_occurrences

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.distinct_of_snoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.distinct_of_snoc

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.snoc_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.snoc_fresh

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.cut_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.cut_subset

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Prefix.refl' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Prefix.refl

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Prefix.of_snoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Prefix.of_snoc

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Prefix.distinct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Prefix.distinct

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Prefix.isCut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Prefix.isCut

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.exists_prefix_of_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.exists_prefix_of_cut

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Prefix.snoc_path' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Prefix.snoc_path

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Prefix.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Prefix.trans

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Prefix.erase_terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Prefix.erase_terminal

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Prefix.of_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Prefix.of_subset

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Prefix.eq_of_occurrences' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Prefix.eq_of_occurrences

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.residual_cut_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.residual_cut_iff

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.erase_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.erase_cut

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Append.snoc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Append.snoc

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.append_path_of_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.append_path_of_subset

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.exists_least_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.exists_least_cut

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.cut_inter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.cut_inter
