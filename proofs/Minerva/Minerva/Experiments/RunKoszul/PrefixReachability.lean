import Minerva.Experiments.RunKoszul.EndingCells
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Permutation
import Std.Data.TreeSet.Lemmas

/-!
# Exact finite search by declared exchanges

Adjacent swaps use the state reached by the current prefix. Position traces
and finite closed regions give positive and negative certificates for a target
predicate on representatives of a run class. Length and multiplicity bound the
search even for automata with infinite state or event types.
-/

namespace Minerva.Experiments.RunKoszul.EndingCells.PrefixReachability

universe u v w

variable {State : Type u} {Event : Type v}
variable (A : Automaton State Event)

private theorem execute_pair_append (state : State) (a b : Event) (tail : List Event) :
    A.execute state (a :: b :: tail) =
      ((A.step state a >>= fun next => A.step next b) >>= fun next => A.execute next tail) := by
  simp only [Automaton.execute]
  cases A.step state a <;> rfl

variable [∀ state a b, Decidable (A.declared state a b)]

/-- Exchange the pair beginning at a zero-based position, if declared at its actual base. -/
def swapAt : State → Nat → List Event → Option (List Event)
  | state, 0, a :: b :: tail => if A.declared state a b then some (b :: a :: tail) else none
  | state, position + 1, a :: tail =>
      match A.step state a with
      | none => none
      | some next => (swapAt next position tail).map (a :: ·)
  | _, _, _ => none

theorem swapAt_eq_some_iff {source : State} {position : Nat} {word next : List Event} :
    swapAt A source position word = some next ↔
      ∃ (head : List Event) (base : State) (a b : Event) (tail : List Event),
        head.length = position ∧ A.execute source head = some base ∧ A.declared base a b ∧
        word = head ++ a :: b :: tail ∧ next = head ++ b :: a :: tail := by
  constructor
  · intro swapped
    induction position generalizing source word next with
    | zero =>
      cases word with
      | nil => simp [swapAt] at swapped
      | cons a rest =>
        cases rest with
        | nil => simp [swapAt] at swapped
        | cons b tail =>
          by_cases declared : A.declared source a b
          · exact ⟨[], source, a, b, tail, rfl, rfl, declared, rfl,
              by simpa [swapAt, declared, eq_comm] using swapped⟩
          · simp [swapAt, declared] at swapped
    | succ position ih =>
      cases word with
      | nil => simp [swapAt] at swapped
      | cons x rest =>
        cases step : A.step source x with
        | none => simp [swapAt, step] at swapped
        | some middle =>
          obtain ⟨after, exchange, rfl⟩ :
              ∃ after, swapAt A middle position rest = some after ∧ x :: after = next := by
            simpa only [swapAt, step, Option.map_eq_some_iff] using swapped
          obtain ⟨head, base, a, b, tail, length, ran, declared, oldWord, newWord⟩ := ih exchange
          exact ⟨x :: head, base, a, b, tail, by simp [length],
            by simp [Automaton.execute, step, ran], declared,
            by simp [oldWord], by simp [newWord]⟩
  · rintro ⟨head, base, a, b, tail, rfl, ran, declared, rfl, rfl⟩
    induction head generalizing source with
    | nil =>
      obtain rfl : source = base := Option.some.inj ran
      simp [swapAt, declared]
    | cons x head ih =>
      cases step : A.step source x with
      | none => simp [Automaton.execute, step] at ran
      | some middle =>
        have executed : A.execute middle head = some base := by
          simpa [Automaton.execute, step] using ran
        simp [swapAt, step, ih executed]

theorem execute_swapAt {source : State} {position : Nat} {word next : List Event}
    (swapped : swapAt A source position word = some next) :
    A.execute source next = A.execute source word := by
  obtain ⟨head, base, a, b, tail, _, reached, declared, rfl, rfl⟩ :=
    (swapAt_eq_some_iff A).mp swapped
  obtain ⟨_, first, second⟩ := A.square declared
  simp only [execute_append, reached]
  change A.execute base (b :: a :: tail) = A.execute base (a :: b :: tail)
  rw [execute_pair_append, execute_pair_append, first, second]

variable {A} {source : State}

theorem swapAt_sound {run : Run A source} {position : Nat} {word : List Event}
    (swapped : swapAt A source position run.word = some word) :
    ∃ next : Run A source, next.word = word ∧ Flip A source run next := by
  let next : Run A source := ⟨word, run.target, (execute_swapAt A swapped).trans run.executed⟩
  obtain ⟨head, base, a, b, tail, _, reached, declared, oldWord, newWord⟩ :=
    (swapAt_eq_some_iff A).mp swapped
  exact ⟨next, rfl, .swap ⟨head, base, reached⟩ a b tail declared oldWord newWord⟩

theorem flip_has_swapAt {run next : Run A source} (flip : Flip A source run next) :
    ∃ position < run.word.length, swapAt A source position run.word = some next.word := by
  cases flip with
  | swap head a b tail declared oldWord newWord =>
    refine ⟨head.word.length, ?_, (swapAt_eq_some_iff A).mpr
      ⟨head.word, head.target, a, b, tail, rfl, head.executed, declared, oldWord, newWord⟩⟩
    simp [oldWord]

private def scanNeighbors (A : Automaton State Event) [∀ state a b, Decidable (A.declared state a b)]
    {Acc : Type w} (visit : List Event → Acc → ForInStep Acc)
    (state : State) (reversed : List Event) (acc : Acc) (first : Event) (tail : List Event) : Acc :=
  match tail with
  | [] => acc
  | second :: rest =>
    match (if A.declared state first second then
      visit (reversed.reverseAux (second :: first :: rest)) acc else .yield acc) with
    | .done result => result
    | .yield acc =>
      match A.step state first with
      | none => acc
      | some next => scanNeighbors A visit next (first :: reversed) acc second rest
termination_by structural tail

private def foldNeighbors (A : Automaton State Event) [∀ state a b, Decidable (A.declared state a b)]
    {Acc : Type w} (visit : List Event → Acc → ForInStep Acc)
    (state : State) (acc : Acc) : List Event → Acc
  | [] => acc
  | first :: tail => scanNeighbors A visit state [] acc first tail

/-- Enumerate declared one-swap neighbors in position order with one prefix-state scan. -/
def neighbors (A : Automaton State Event) [∀ state a b, Decidable (A.declared state a b)]
    (source : State) (word : List Event) : List (List Event) :=
  (foldNeighbors A (fun next found => .yield (next :: found)) source [] word).reverse

private theorem filterMap_swapAt_cons (state : State) (a : Event) (tail : List Event) :
    ((List.range (a :: tail).length).filterMap fun position => swapAt A state position (a :: tail)) =
      (swapAt A state 0 (a :: tail)).toList ++
        match A.step state a with
        | none => []
        | some next => ((List.range tail.length).filterMap fun position =>
            swapAt A next position tail).map (a :: ·) := by
  simp only [List.length_cons, List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map,
    Function.comp_def]
  cases swapAt A state 0 (a :: tail) <;> cases step : A.step state a <;>
    simp [swapAt, step, List.map_filterMap]

private theorem scanNeighbors_eq {Acc : Type w} (visit : List Event → Acc → ForInStep Acc)
    (state : State) (reversed : List Event) (acc : Acc) (first : Event) (tail : List Event) :
    scanNeighbors A visit state reversed acc first tail =
      (forIn (m := Id) (((List.range (first :: tail).length).filterMap fun position =>
        swapAt A state position (first :: tail)).map (reversed.reverseAux ·)) acc
        (fun word value => pure (visit word value))).run := by
  induction tail generalizing state reversed acc first with
  | nil => simp [scanNeighbors, List.range_succ_eq_map, swapAt]
  | cons second rest ih =>
    rw [filterMap_swapAt_cons, scanNeighbors]
    by_cases declared : A.declared state first second
    · cases visited : visit (reversed.reverseAux (second :: first :: rest)) acc <;>
        cases A.step state first <;>
        simp [ih, swapAt, declared, visited, List.map_map, Function.comp_def, Id.run, bind,
          pure, -List.reverseAux_eq]
    · cases A.step state first <;>
        simp [ih, swapAt, declared, List.map_map, Function.comp_def, Id.run, pure, -List.reverseAux_eq]

private theorem foldNeighbors_eq {Acc : Type w} (visit : List Event → Acc → ForInStep Acc)
    (state : State) (acc : Acc) (word : List Event) :
    foldNeighbors A visit state acc word = (forIn (m := Id) ((List.range word.length).filterMap
      (fun position => swapAt A state position word)) acc (fun word value => pure (visit word value))).run := by
  cases word <;> simp [foldNeighbors, scanNeighbors_eq]

/-- The scan returns exactly the indexed swaps in order, even for an unexecutable word. -/
theorem neighbors_eq_filterMap_swapAt (word : List Event) :
    neighbors A source word = (List.range word.length).filterMap
      (fun position => swapAt A source position word) := by
  rw [neighbors, foldNeighbors_eq, List.forIn_pure_yield_eq_foldl]
  simp [Id.run, pure]

private def anyNeighbor (state : State) (test : List Event → Bool) (word : List Event) : Bool :=
  foldNeighbors A (fun next _ => if test next then .done true else .yield false) state false word

private theorem forIn_any {Element : Type u} (test : Element → Bool) (items : List Element) :
    (forIn (m := Id) items false fun item _ => pure (if test item then .done true else .yield false)).run =
      items.any test := by
  induction items with
  | nil => rfl
  | cons item items ih =>
    cases tested : test item <;> simp [tested, Id.run, bind, pure]
    exact ih

private theorem anyNeighbor_eq_true_iff {state : State} {test : List Event → Bool} {word : List Event} :
    anyNeighbor (A := A) state test word = true ↔ ∃ next ∈ neighbors A state word, test next = true := by
  rw [anyNeighbor, foldNeighbors_eq, forIn_any, List.any_eq_true, neighbors_eq_filterMap_swapAt]

private theorem mem_neighbors_iff_swapAt {word next : List Event} :
    next ∈ neighbors A source word ↔
      ∃ position < word.length, swapAt A source position word = some next := by
  simp [neighbors_eq_filterMap_swapAt]

private theorem mem_neighbors_of_swapAt {word next : List Event} {position : Nat}
    (swapped : swapAt A source position word = some next) : next ∈ neighbors A source word := by
  obtain ⟨head, _, a, b, tail, length, _, _, split, _⟩ := (swapAt_eq_some_iff A).mp swapped
  have within : position < word.length := by simp [split, ← length]
  exact mem_neighbors_iff_swapAt.mpr ⟨position, within, swapped⟩

theorem mem_neighbors_iff {run : Run A source} {word : List Event} :
    word ∈ neighbors A source run.word ↔
      ∃ next : Run A source, next.word = word ∧ Flip A source run next := by
  rw [mem_neighbors_iff_swapAt]
  constructor
  · rintro ⟨_, _, swapped⟩
    exact swapAt_sound swapped
  · rintro ⟨next, rfl, flip⟩
    exact flip_has_swapAt flip

theorem mem_neighbors_iff_flip {run next : Run A source} :
    next.word ∈ neighbors A source run.word ↔ Flip A source run next := by
  rw [mem_neighbors_iff]
  exact ⟨fun ⟨_, same, flip⟩ => Run.eq_of_word same ▸ flip, fun flip => ⟨next, rfl, flip⟩⟩

/-- Replay actual adjacent swaps, rejecting the first unavailable position. -/
def replay (A : Automaton State Event) [∀ state a b, Decidable (A.declared state a b)]
    (source : State) : List Event → List Nat → Option (List Event)
  | word, [] => some word
  | word, position :: trace =>
      swapAt A source position word >>= fun next => replay A source next trace

theorem replay_sound {run : Run A source} {trace : List Nat} {word : List Event}
    (checked : replay A source run.word trace = some word) :
    ∃ next : Run A source, next.word = word ∧ Flips A source run next := by
  induction trace generalizing run with
  | nil => exact ⟨run, Option.some.inj checked, .refl⟩
  | cons position trace ih =>
    cases swapped : swapAt A source position run.word with
    | none => simp [replay, swapped] at checked
    | some middle =>
      obtain ⟨part, rfl, flip⟩ := swapAt_sound swapped
      obtain ⟨next, same, path⟩ := ih (run := part) (by simpa [replay, swapped] using checked)
      exact ⟨next, same, path.head flip⟩

private theorem replay_append (word : List Event) (trace rest : List Nat) :
    replay A source word (trace ++ rest) =
      (replay A source word trace >>= fun next => replay A source next rest) := by
  induction trace generalizing word with
  | nil => rfl
  | cons position trace ih => simp [replay, ih, Option.bind_assoc]

theorem flips_iff_exists_replay {run next : Run A source} :
    Flips A source run next ↔ ∃ trace, replay A source run.word trace = some next.word := by
  constructor
  · intro path
    induction path with
    | refl => exact ⟨[], rfl⟩
    | tail _ flip ih =>
      obtain ⟨trace, checked⟩ := ih
      obtain ⟨position, _, swapped⟩ := flip_has_swapAt flip
      exact ⟨trace ++ [position], by simp [replay_append, checked, replay, swapped]⟩
  · rintro ⟨trace, checked⟩
    obtain ⟨_, same, path⟩ := replay_sound (trace := trace) checked
    exact Run.eq_of_word same ▸ path

/-- The target predicate holds of a representative of the seed's class. -/
def HasTarget (seed : Run A source) (test : List Event → Bool) : Prop :=
  ∃ run : Run A source, RunClass.ofRun run = RunClass.ofRun seed ∧ test run.word = true

/-- A positive certificate must replay completely and end at a target word. -/
def checkTrace (seed : Run A source) (test : List Event → Bool) (trace : List Nat) : Bool :=
  (replay A source seed.word trace).any test

theorem checkTrace_sound {seed : Run A source} {test : List Event → Bool} {trace : List Nat}
    (checked : checkTrace seed test trace = true) : HasTarget seed test := by
  cases h : replay A source seed.word trace with
  | none => simp [checkTrace, h] at checked
  | some word =>
    obtain ⟨next, rfl, path⟩ := replay_sound h
    exact ⟨next, (RunClass.eq_iff_flips.mpr path).symm, by simpa [checkTrace, h] using checked⟩

theorem exists_checked_trace_iff (seed : Run A source) (test : List Event → Bool) :
    (∃ trace, checkTrace seed test trace = true) ↔ HasTarget seed test := by
  refine ⟨fun ⟨_, checked⟩ => checkTrace_sound checked, ?_⟩
  rintro ⟨run, same, accepted⟩
  obtain ⟨trace, checked⟩ := flips_iff_exists_replay.mp (RunClass.eq_iff_flips.mp same.symm)
  exact ⟨trace, by simp [checkTrace, checked, accepted]⟩

variable [DecidableEq Event]

/-- Include each word and all its declared one-swap neighbors. -/
def expand (A : Automaton State Event) [∀ state a b, Decidable (A.declared state a b)]
    (source : State) (region : Finset (List Event)) : Finset (List Event) :=
  region ∪ region.biUnion fun word => (neighbors A source word).toFinset

theorem mem_expand_iff {region : Finset (List Event)} {word : List Event} :
    word ∈ expand A source region ↔ word ∈ region ∨
      ∃ parent ∈ region, word ∈ neighbors A source parent := by
  simp [expand]

private theorem subset_expand (region : Finset (List Event)) : region ⊆ expand A source region :=
  fun _ member => mem_expand_iff.mpr (.inl member)

private theorem expand_eq_iff_neighbors (region : Finset (List Event)) :
    expand A source region = region ↔
      ∀ parent ∈ region, ∀ word ∈ neighbors A source parent, word ∈ region := by
  constructor
  · intro same parent belongs word edge
    rw [← same]
    exact mem_expand_iff.mpr (.inr ⟨parent, belongs, edge⟩)
  · intro inside
    refine Finset.Subset.antisymm (fun word member => ?_) (subset_expand _)
    rcases mem_expand_iff.mp member with earlier | ⟨parent, belongs, edge⟩
    · exact earlier
    · exact inside parent belongs word edge

private theorem mem_of_closed {seed run : Run A source} {region : Finset (List Event)}
    (start : seed.word ∈ region) (closed : expand A source region = region)
    (path : Flips A source seed run) : run.word ∈ region := by
  induction path with
  | refl => exact start
  | tail _ flip ih =>
    rw [← closed]
    exact mem_expand_iff.mpr (.inr ⟨_, ih, mem_neighbors_iff_flip.mpr flip⟩)

private theorem not_hasTarget_of_closed {seed : Run A source} {test : List Event → Bool}
    {region : Finset (List Event)} (start : seed.word ∈ region)
    (excluded : ∀ word ∈ region, test word = false)
    (closed : expand A source region = region) : ¬ HasTarget seed test := by
  rintro ⟨run, same, accepted⟩
  have member := mem_of_closed start closed (RunClass.eq_iff_flips.mp same.symm)
  exact Bool.noConfusion ((excluded run.word member).symm.trans accepted)

private abbrev WordIndex (Event : Type v) [Ord Event] := Std.TreeSet (List Event)

section OrderedCertificate

variable [Ord Event]

private def hasOutsideNeighbor (state : State) (words : List (List Event)) : Bool :=
  -- A region with no legal exchanges never needs a word index.
  let index := Thunk.mk fun _ => Std.TreeSet.ofList words
  words.any fun parent =>
    anyNeighbor (A := A) state (fun word => !decide (word ∈ index.get)) parent

/-- Replay an absence certificate submitted as a word list. Repeated words are allowed. -/
def checkRegionWords [Std.TransOrd Event] [Std.LawfulEqOrd Event]
    (seed : Run A source) (test : List Event → Bool)
    (words : List (List Event)) : Bool :=
  decide (seed.word ∈ words) &&
    (words.all fun word => !test word && (A.execute source word).isSome) &&
    !hasOutsideNeighbor (A := A) source words

variable [Std.TransOrd Event] [Std.LawfulEqOrd Event]

private theorem hasOutsideNeighbor_eq_true_iff (state : State) (words : List (List Event)) :
    hasOutsideNeighbor (A := A) state words = true ↔
      ∃ parent ∈ words, ∃ word ∈ neighbors A state parent, word ∉ words := by
  have indexed (word : List Event) :
      word ∈ (Thunk.mk fun _ => Std.TreeSet.ofList words).get ↔ word ∈ words := by
    change word ∈ Std.TreeSet.ofList words ↔ word ∈ words
    simp
  simp [hasOutsideNeighbor, anyNeighbor_eq_true_iff, indexed]

theorem checkRegionWords_eq_true_iff (seed : Run A source) (test : List Event → Bool)
    (words : List (List Event)) :
    checkRegionWords seed test words = true ↔
      seed.word ∈ words ∧ (∀ word ∈ words, test word = false ∧ (A.execute source word).isSome = true) ∧
      ∀ parent ∈ words, ∀ word ∈ neighbors A source parent, word ∈ words := by
  have closed : hasOutsideNeighbor (A := A) source words = false ↔
      ∀ parent ∈ words, ∀ word ∈ neighbors A source parent, word ∈ words := by
    refine Bool.eq_false_iff.trans ((not_congr (hasOutsideNeighbor_eq_true_iff (A := A) source words)).trans ?_)
    simp
  simp [checkRegionWords, closed, and_assoc]

/-- A negative certificate is an executable, target-free, closed region containing the seed. -/
def checkClosedRegion (seed : Run A source) (test : List Event → Bool)
    (region : Finset (List Event)) : Bool :=
  Quotient.liftOn region.val (checkRegionWords seed test) (by
    intro first second same
    change first.Perm second at same
    apply Bool.eq_iff_iff.mpr
    simp only [checkRegionWords_eq_true_iff, same.mem_iff])

theorem checkClosedRegion_eq_true_iff (seed : Run A source) (test : List Event → Bool)
    (region : Finset (List Event)) : checkClosedRegion seed test region = true ↔
      seed.word ∈ region ∧ (∀ word ∈ region, test word = false ∧ (A.execute source word).isSome = true) ∧
      expand A source region = region := by
  rw [expand_eq_iff_neighbors]
  rcases region with ⟨val, distinct⟩
  induction val using Quotient.inductionOn with
  | h words => exact checkRegionWords_eq_true_iff seed test words

theorem checkClosedRegion_sound {seed : Run A source} {test : List Event → Bool}
    {region : Finset (List Event)} (checked : checkClosedRegion seed test region = true) :
    ¬ HasTarget seed test := by
  obtain ⟨start, excluded, closed⟩ := (checkClosedRegion_eq_true_iff seed test region).mp checked
  exact not_hasTarget_of_closed start (fun word member => (excluded word member).1) closed

theorem checkRegionWords_sound {seed : Run A source} {test : List Event → Bool}
    {words : List (List Event)} (checked : checkRegionWords seed test words = true) :
    ¬ HasTarget seed test := by
  refine checkClosedRegion_sound (region := words.toFinset) ?_
  apply (checkClosedRegion_eq_true_iff seed test _).mpr
  simpa only [checkRegionWords_eq_true_iff, expand_eq_iff_neighbors, List.mem_toFinset] using checked

end OrderedCertificate

/-- Apply at most the indicated number of expansion rounds, returning early at closure. -/
private def advance (region : Finset (List Event)) (state : State) : Nat → Finset (List Event)
  | 0 => region
  | fuel + 1 =>
      let larger := expand A state region
      if larger = region then region else advance larger state fuel

private theorem advance_closed {region : Finset (List Event)} {state : State}
    (closed : expand A state region = region) (fuel : Nat) :
    advance (A := A) region state (fuel + 1) = region := by
  simp [advance, closed]

private theorem advance_open {region : Finset (List Event)} {state : State}
    (more : expand A state region ≠ region) (fuel : Nat) :
    advance (A := A) region state (fuel + 1) = advance (A := A) (expand A state region) state fuel := by
  simp [advance, more]

private theorem advance_succ (state : State) (region : Finset (List Event)) (fuel : Nat) :
    advance (A := A) region state (fuel + 1) = expand A state (advance (A := A) region state fuel) := by
  induction fuel generalizing region with
  | zero =>
    by_cases closed : expand A state region = region
    · rw [advance_closed closed, advance, closed]
    · exact advance_open closed 0
  | succ fuel ih =>
    by_cases closed : expand A state region = region
    · rw [advance_closed closed, advance_closed closed, closed]
    · rw [advance_open closed, advance_open closed, ih]

/-- Words discovered within the allotted number of expansion rounds. -/
def reached (seed : Run A source) (fuel : Nat) : Finset (List Event) :=
  advance (A := A) {seed.word} source fuel

theorem reached_succ (seed : Run A source) (fuel : Nat) :
    reached seed (fuel + 1) = expand A source (reached seed fuel) :=
  advance_succ source {seed.word} fuel

theorem seed_mem_reached (seed : Run A source) (fuel : Nat) : seed.word ∈ reached seed fuel := by
  induction fuel with
  | zero => simp [reached, advance]
  | succ fuel ih => rw [reached_succ]; exact subset_expand _ ih

/-- Each search round permits exactly one more exchange in the position trace. -/
theorem mem_reached_iff_bounded_replay {seed : Run A source} {word : List Event} {fuel : Nat} :
    word ∈ reached seed fuel ↔
      ∃ trace, trace.length ≤ fuel ∧ replay A source seed.word trace = some word := by
  constructor
  · intro member
    induction fuel generalizing word with
    | zero =>
      have same : word = seed.word := by simpa [reached, advance] using member
      exact ⟨[], Nat.le_refl 0, by simp [same, replay]⟩
    | succ fuel ih =>
      rw [reached_succ, mem_expand_iff] at member
      rcases member with earlier | ⟨_, parent, edge⟩
      · obtain ⟨trace, shorter, checked⟩ := ih earlier
        exact ⟨trace, Nat.le.step shorter, checked⟩
      · obtain ⟨trace, shorter, checked⟩ := ih parent
        obtain ⟨position, _, swapped⟩ := mem_neighbors_iff_swapAt.mp edge
        exact ⟨trace ++ [position], by simpa using Nat.succ_le_succ shorter,
          by simp [replay_append, checked, replay, swapped]⟩
  · rintro ⟨trace, shorter, checked⟩
    induction trace using List.reverseRecOn generalizing fuel word with
    | nil =>
      obtain rfl : seed.word = word := Option.some.inj checked
      exact seed_mem_reached seed fuel
    | append_singleton trace position ih =>
      cases fuel with
      | zero => simp at shorter
      | succ fuel =>
        have length : trace.length ≤ fuel := by simpa using shorter
        rw [replay_append] at checked
        cases prior : replay A source seed.word trace with
        | none => simp [prior] at checked
        | some middle =>
          have swapped : swapAt A source position middle = some word := by
            simpa [prior, replay] using checked
          rw [reached_succ]
          exact mem_expand_iff.mpr (.inr ⟨middle, ih length prior, mem_neighbors_of_swapAt swapped⟩)

theorem mem_reached_sound {seed : Run A source} {word : List Event} {fuel : Nat}
    (member : word ∈ reached seed fuel) :
    ∃ run : Run A source, run.word = word ∧ Flips A source seed run := by
  obtain ⟨_, _, checked⟩ := mem_reached_iff_bounded_replay.mp member
  exact replay_sound checked

private theorem card_reached_le (seed : Run A source) (fuel : Nat) :
    (reached seed fuel).card ≤ seed.word.length.factorial := by
  have contained : reached seed fuel ⊆ seed.word.permutations.toFinset := by
    intro word member
    obtain ⟨run, rfl, path⟩ := mem_reached_sound member
    exact List.mem_toFinset.mpr (List.mem_permutations.mpr (flips_perm path).symm)
  exact (Finset.card_le_card contained).trans (by
    simpa only [List.length_permutations] using List.toFinset_card_le seed.word.permutations)

private theorem reached_card_lt_of_open {seed : Run A source} {fuel : Nat}
    (more : expand A source (reached seed fuel) ≠ reached seed fuel) :
    (reached seed fuel).card < (reached seed (fuel + 1)).card := by
  rw [reached_succ]
  exact Finset.card_lt_card (ssubset_of_subset_of_ne (subset_expand _) (Ne.symm more))

private theorem fuel_lt_card_of_open {seed : Run A source} {fuel : Nat}
    (more : expand A source (reached seed fuel) ≠ reached seed fuel) :
    fuel < (reached seed fuel).card := by
  induction fuel with
  | zero => simp [reached, advance]
  | succ fuel ih =>
    have previouslyOpen : expand A source (reached seed fuel) ≠ reached seed fuel := by
      intro closed
      have same := (reached_succ seed fuel).trans closed
      exact more (by simpa only [same] using closed)
    have lower := ih previouslyOpen
    have grows := reached_card_lt_of_open previouslyOpen
    omega

/-- The seed's permutation bound, less one for the initially visited word. -/
def exhaustiveFuel (seed : Run A source) : Nat := seed.word.length.factorial - 1

theorem reached_closed_of_le {seed : Run A source} {fuel : Nat}
    (enough : exhaustiveFuel seed ≤ fuel) :
    expand A source (reached seed fuel) = reached seed fuel := by
  by_contra more
  have grows := reached_card_lt_of_open more
  have lower := fuel_lt_card_of_open more
  have upper := card_reached_le seed (fuel + 1)
  simp only [exhaustiveFuel] at enough
  omega

theorem mem_reached_iff_class_eq {seed run : Run A source} {fuel : Nat}
    (enough : exhaustiveFuel seed ≤ fuel) :
    run.word ∈ reached seed fuel ↔ RunClass.ofRun run = RunClass.ofRun seed := by
  constructor
  · intro member
    obtain ⟨_, same, path⟩ := mem_reached_sound member
    exact Run.eq_of_word same ▸ (RunClass.eq_iff_flips.mpr path).symm
  · intro same
    exact mem_of_closed (seed_mem_reached seed fuel) (reached_closed_of_le enough)
      (RunClass.eq_iff_flips.mp same.symm)

theorem exists_closedRegion_iff (seed : Run A source) (test : List Event → Bool) :
    (∃ region, seed.word ∈ region ∧
      (∀ word ∈ region, test word = false ∧ (A.execute source word).isSome = true) ∧
      expand A source region = region) ↔ ¬ HasTarget seed test := by
  refine ⟨fun ⟨_, start, excluded, closed⟩ =>
    not_hasTarget_of_closed start (fun word member => (excluded word member).1) closed, ?_⟩
  intro absent
  let fuel := exhaustiveFuel seed
  refine ⟨reached seed fuel, seed_mem_reached seed fuel, ?_, reached_closed_of_le (Nat.le_refl fuel)⟩
  intro word member
  obtain ⟨run, rfl, path⟩ := mem_reached_sound member
  refine ⟨?_, by simp [run.executed]⟩
  cases accepted : test run.word
  · rfl
  · exact (absent ⟨run, (RunClass.eq_iff_flips.mpr path).symm, accepted⟩).elim

theorem exists_checked_closedRegion_iff [Ord Event] [Std.TransOrd Event] [Std.LawfulEqOrd Event]
    (seed : Run A source) (test : List Event → Bool) :
    (∃ region, checkClosedRegion seed test region = true) ↔ ¬ HasTarget seed test := by
  simpa only [checkClosedRegion_eq_true_iff] using exists_closedRegion_iff seed test

private theorem expand_union (state : State) (first second : Finset (List Event)) :
    expand A state (first ∪ second) = expand A state first ∪ expand A state second := by
  simp only [expand, Finset.union_biUnion]
  ac_rfl

private theorem expand_from_frontier {state : State} {processed frontier : Finset (List Event)}
    (expanded : expand A state processed ⊆ processed ∪ frontier) :
    (processed ∪ frontier) ∪ (expand A state frontier \ (processed ∪ frontier)) =
      expand A state (processed ∪ frontier) := by
  rw [Finset.union_sdiff_self_eq_union, expand_union]
  have included : processed ∪ frontier ⊆ expand A state processed ∪ expand A state frontier := by
    simpa only [expand_union] using (subset_expand (A := A) (source := state) (processed ∪ frontier))
  exact Finset.Subset.antisymm (Finset.union_subset included Finset.subset_union_right)
    (Finset.union_subset (expanded.trans Finset.subset_union_left) Finset.subset_union_right)

private theorem subset_advance (state : State) (region : Finset (List Event)) (fuel : Nat) :
    region ⊆ advance (A := A) region state fuel := by
  induction fuel with
  | zero => exact Finset.Subset.rfl
  | succ fuel ih =>
    rw [advance_succ]
    exact ih.trans (subset_expand _)

inductive Verdict where
  | present
  | absent
  | inconclusive
  deriving DecidableEq, Repr

section OrderedSearch

variable [Ord Event]

private def Indexes (visited : WordIndex Event) (region : Finset (List Event)) : Prop :=
  ∀ word, word ∈ visited ↔ word ∈ region

private theorem indexes_insert [Std.TransOrd Event] [Std.LawfulEqOrd Event]
    {word : List Event} {visited : WordIndex Event}
    {region : Finset (List Event)} (indexed : Indexes visited region) :
    Indexes (visited.insert word) (insert word region) := by
  intro other
  rw [Std.TreeSet.mem_insert, Std.LawfulEqCmp.compare_eq_iff_eq, indexed other,
    Finset.mem_insert, eq_comm (a := word) (b := other)]

private structure Layer (Event : Type v) [Ord Event] where
  visited : WordIndex Event
  fresh : List (List Event)

private def addFresh (test : List Event → Bool)
    (layer : Layer Event) (word : List Event) : Option (Layer Event) :=
  if word ∈ layer.visited then some layer
  else if test word then none
  else some ⟨layer.visited.insert word, word :: layer.fresh⟩

private def stopOnNone {Item : Type v} {Acc : Type w} (visit : Acc → Item → Option Acc)
    (item : Item) : Option Acc → ForInStep (Option Acc)
  | none => .done none
  | some acc =>
    match visit acc item with
    | none => .done none
    | some acc => .yield (some acc)

private theorem forIn_stopOnNone_eq_foldlM {Item : Type v} {Acc : Type w}
    (visit : Acc → Item → Option Acc) (items : List Item) (acc : Acc) :
    (forIn (m := Id) items (some acc) fun item result => pure (stopOnNone visit item result)).run =
      items.foldlM visit acc := by
  induction items generalizing acc with
  | nil => rfl
  | cons item items ih =>
    cases step : visit acc item with
    | none => simp [stopOnNone, step, Id.run, bind, pure]
    | some next => simpa [stopOnNone, step, Id.run, bind, pure] using ih next

-- A hit stops both the scan of this word and the scan of the frontier.
private def collectLayer (state : State) (test : List Event → Bool)
    (visited : WordIndex Event) (frontier : List (List Event)) : Option (Layer Event) :=
  frontier.foldlM (fun layer word =>
    foldNeighbors A (stopOnNone (addFresh test)) state (some layer) word) ⟨visited, []⟩

omit [DecidableEq Event] in
private theorem collectLayer_eq_foldlM (state : State)
    (test : List Event → Bool) (visited : WordIndex Event) (frontier : List (List Event)) :
    collectLayer (A := A) state test visited frontier =
      (frontier.flatMap (neighbors A state)).foldlM (addFresh test) ⟨visited, []⟩ := by
  unfold collectLayer
  generalize (⟨visited, []⟩ : Layer Event) = layer
  induction frontier generalizing layer with
  | nil => rfl
  | cons word frontier ih =>
    rw [List.foldlM_cons, List.flatMap_cons, List.foldlM_append, foldNeighbors_eq,
      forIn_stopOnNone_eq_foldlM, ← neighbors_eq_filterMap_swapAt]
    simp only [ih]

section LayerSpecifications

variable [Std.TransOrd Event] [Std.LawfulEqOrd Event]

private theorem addFresh_spec (test : List Event → Bool)
    (region : Finset (List Event)) (layer : Layer Event) (word : List Event)
    (indexed : Indexes layer.visited (region ∪ layer.fresh.toFinset))
    (missed : ∀ other ∈ layer.fresh, test other = false) :
    match addFresh test layer word with
    | none => word ∉ region ∧ test word = true
    | some next =>
      Indexes next.visited (region ∪ next.fresh.toFinset) ∧
      (∀ other ∈ next.fresh, test other = false) ∧
      ∀ other, other ∈ next.fresh ↔ other ∈ layer.fresh ∨ other = word ∧ other ∉ region := by
  by_cases seen : word ∈ layer.visited
  · simp only [addFresh, if_pos seen]
    have prior := Finset.mem_union.mp ((indexed word).mp seen)
    refine ⟨indexed, missed, fun other => ⟨Or.inl, ?_⟩⟩
    rintro (collected | ⟨rfl, unseen⟩)
    · exact collected
    · exact List.mem_toFinset.mp (prior.resolve_left unseen)
  · have unseen : word ∉ region := fun member =>
      seen ((indexed word).mpr (Finset.mem_union_left _ member))
    by_cases hit : test word = true
    · simpa only [addFresh, if_neg seen, if_pos hit] using And.intro unseen hit
    · simp only [addFresh, if_neg seen, if_neg hit]
      have inserted : insert word (region ∪ layer.fresh.toFinset) =
          region ∪ (word :: layer.fresh).toFinset := by
        ext other
        simp only [List.toFinset_cons, Finset.mem_insert, Finset.mem_union]
        tauto
      refine ⟨inserted ▸ indexes_insert indexed, ?_, ?_⟩
      · intro other member
        rcases List.mem_cons.mp member with rfl | earlier
        · exact Bool.eq_false_iff.mpr hit
        · exact missed other earlier
      · intro other
        by_cases same : other = word <;> simp [same, unseen]

private theorem collectCandidates_spec (test : List Event → Bool)
    (region : Finset (List Event)) (candidates : List (List Event)) (layer : Layer Event)
    (indexed : Indexes layer.visited (region ∪ layer.fresh.toFinset))
    (missed : ∀ word ∈ layer.fresh, test word = false) :
    match candidates.foldlM (addFresh test) layer with
    | none => ∃ word ∈ candidates, word ∉ region ∧ test word = true
    | some next =>
      Indexes next.visited (region ∪ next.fresh.toFinset) ∧
      (∀ word ∈ next.fresh, test word = false) ∧
      ∀ word, word ∈ next.fresh ↔ word ∈ layer.fresh ∨ word ∈ candidates ∧ word ∉ region := by
  induction candidates generalizing layer with
  | nil => simpa using And.intro indexed missed
  | cons word rest ih =>
    have step := addFresh_spec test region layer word indexed missed
    cases updated : addFresh test layer word with
    | none =>
      simp only [updated] at step
      simpa only [List.foldlM_cons, updated, Option.bind_none] using
        ⟨word, List.mem_cons_self, step⟩
    | some next =>
      simp only [updated] at step
      obtain ⟨nextIndex, nextMissed, collected⟩ := step
      have remaining := ih next nextIndex nextMissed
      simp only [List.foldlM_cons, updated, bind, Option.bind_some]
      cases finished : rest.foldlM (addFresh test) next with
      | none =>
        simp only [finished] at remaining
        obtain ⟨found, member, witness⟩ := remaining
        exact ⟨found, List.mem_cons_of_mem _ member, witness⟩
      | some result =>
        simp only [finished] at remaining
        obtain ⟨resultIndex, resultMissed, resultFresh⟩ := remaining
        refine ⟨resultIndex, resultMissed, fun other => ?_⟩
        rw [resultFresh, collected, List.mem_cons]
        tauto

private theorem collectLayer_spec (state : State) (test : List Event → Bool)
    (visited : WordIndex Event) (frontier : List (List Event)) (region : Finset (List Event))
    (inside : frontier.toFinset ⊆ region)
    (indexed : Indexes visited region) :
    let fresh := expand A state frontier.toFinset \ region
    match collectLayer (A := A) state test visited frontier with
    | none => ∃ word ∈ fresh, test word = true
    | some next =>
      Indexes next.visited (region ∪ fresh) ∧
      (∀ word ∈ next.fresh, test word = false) ∧
      next.fresh.toFinset = fresh := by
  let candidates := frontier.flatMap (neighbors A state)
  let fresh := expand A state frontier.toFinset \ region
  have mem_fresh (word : List Event) : word ∈ fresh ↔ word ∈ candidates ∧ word ∉ region := by
    simp only [fresh, candidates, Finset.mem_sdiff, mem_expand_iff, List.mem_flatMap, List.mem_toFinset]
    constructor
    · rintro ⟨earlier | neighbor, unseen⟩
      · exact (unseen (inside (List.mem_toFinset.mpr earlier))).elim
      · exact ⟨neighbor, unseen⟩
    · exact fun ⟨neighbor, unseen⟩ => ⟨.inr neighbor, unseen⟩
  have flattened : collectLayer (A := A) state test visited frontier =
      candidates.foldlM (addFresh test) ⟨visited, []⟩ :=
    collectLayer_eq_foldlM state test visited frontier
  have collected := collectCandidates_spec test region candidates ⟨visited, []⟩
    (by simpa using indexed) (by simp)
  cases result : collectLayer (A := A) state test visited frontier with
  | none =>
    simp only [flattened.symm.trans result] at collected
    obtain ⟨word, member, unseen, hit⟩ := collected
    exact ⟨word, (mem_fresh word).mpr ⟨member, unseen⟩, hit⟩
  | some next =>
    simp only [flattened.symm.trans result, List.not_mem_nil, false_or] at collected
    obtain ⟨nextIndex, nextMissed, nextFresh⟩ := collected
    have exactFresh : next.fresh.toFinset = fresh := by
      ext word
      exact List.mem_toFinset.trans ((nextFresh word).trans (mem_fresh word).symm)
    rw [exactFresh] at nextIndex
    exact ⟨nextIndex, nextMissed, exactFresh⟩

end LayerSpecifications

/-- The current region has already missed the target. At radius zero a fresh
neighbor witnesses that the region is still open. -/
private def searchFrontiers (state : State) (test : List Event → Bool)
    (fuel : Nat) (visited : WordIndex Event) (frontier : List (List Event)) : Verdict :=
  match fuel with
  | 0 =>
    match collectLayer (A := A) state (fun _ => true) visited frontier with
    | none => .inconclusive
    | some _ => .absent
  | remaining + 1 =>
    match collectLayer (A := A) state test visited frontier with
    | none => .present
    | some layer =>
      if layer.fresh.isEmpty then .absent
      else searchFrontiers state test remaining layer.visited layer.fresh
termination_by structural fuel

/-- Search up to the given swap radius. At that radius a failed target test still
requires a check for unseen neighbors before returning absence. -/
def search [Std.TransOrd Event] [Std.LawfulEqOrd Event]
    (seed : Run A source) (test : List Event → Bool) (fuel : Nat) : Verdict :=
  if test seed.word then .present
  else searchFrontiers (A := A) source test fuel {seed.word} [seed.word]

variable [Std.TransOrd Event] [Std.LawfulEqOrd Event]

/-- Processed words failed the target test and have no neighbors outside the region. -/
private theorem searchFrontiers_eq (state : State)
    (test : List Event → Bool) (fuel : Nat) (visited : WordIndex Event) (frontier : List (List Event))
    (processed : Finset (List Event))
    (indexed : Indexes visited (processed ∪ frontier.toFinset))
    (excluded : ∀ word ∈ processed ∪ frontier.toFinset, test word = false)
    (expanded : expand A state processed ⊆ processed ∪ frontier.toFinset) :
    searchFrontiers (A := A) state test fuel visited frontier =
      (let region := advance (A := A) (processed ∪ frontier.toFinset) state fuel
       if ∃ word ∈ region, test word = true then .present
       else if expand A state region = region then .absent
       else .inconclusive) := by
  induction fuel using Nat.strongRecOn generalizing visited frontier processed with
  | ind fuel ih =>
    let region := processed ∪ frontier.toFinset
    let fresh := expand A state frontier.toFinset \ region
    have next : region ∪ fresh = expand A state region := expand_from_frontier expanded
    have inside : frontier.toFinset ⊆ region := Finset.subset_union_right
    have closed_iff : fresh = ∅ ↔ expand A state region = region := by
      constructor
      · intro empty
        simpa only [empty, Finset.union_empty] using next.symm
      · intro closed
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro word member
        have inRegion : word ∈ region := by
          rw [← closed, ← next]
          exact Finset.mem_union_right _ member
        exact (Finset.mem_sdiff.mp member).2 inRegion
    have open_of_fresh {word : List Event} (member : word ∈ fresh) :
        expand A state region ≠ region := by
      intro closed
      rw [closed_iff.mpr closed] at member
      exact Finset.notMem_empty word member
    have targetFree : ¬ ∃ word ∈ region, test word = true := by
      rintro ⟨word, member, accepted⟩
      exact Bool.noConfusion ((excluded word member).symm.trans accepted)
    change searchFrontiers (A := A) state test fuel visited frontier =
      (if ∃ word ∈ advance (A := A) region state fuel, test word = true then .present
       else if expand A state (advance (A := A) region state fuel) = advance (A := A) region state fuel
         then .absent else .inconclusive)
    cases fuel with
    | zero =>
      have scanned := collectLayer_spec (A := A) state (fun _ => true) visited frontier region
        inside indexed
      rw [searchFrontiers, advance, if_neg targetFree]
      cases result : collectLayer (A := A) state (fun _ => true) visited frontier with
      | none =>
        simp only [result] at scanned
        obtain ⟨word, member, _⟩ := scanned
        simp [open_of_fresh member]
      | some layer =>
        simp only [result] at scanned
        obtain ⟨_, missed, exactFresh⟩ := scanned
        change layer.fresh.toFinset = fresh at exactFresh
        have empty : fresh = ∅ := by
          rw [← exactFresh]
          exact Finset.eq_empty_iff_forall_notMem.mpr fun word member =>
            Bool.noConfusion (missed word (List.mem_toFinset.mp member))
        simp [closed_iff.mp empty]
    | succ fuel =>
      have scanned := collectLayer_spec (A := A) state test visited frontier region
        inside indexed
      rw [searchFrontiers]
      cases result : collectLayer (A := A) state test visited frontier with
      | none =>
        simp only [result] at scanned
        obtain ⟨word, member, accepted⟩ := scanned
        have later : ∃ word ∈ advance (A := A) region state (fuel + 1), test word = true := by
          rw [advance_open (open_of_fresh member), ← next]
          exact ⟨word, subset_advance state _ fuel (Finset.mem_union_right _ member), accepted⟩
        rw [if_pos later]
      | some layer =>
        simp only [result] at scanned
        obtain ⟨nextIndex, missed, exactFresh⟩ := scanned
        change layer.fresh.toFinset = fresh at exactFresh
        have empty_iff : layer.fresh.isEmpty = true ↔ fresh = ∅ := by
          rw [← exactFresh, List.isEmpty_iff, List.toFinset_eq_empty_iff]
        by_cases empty : fresh = ∅
        · have closed := closed_iff.mp empty
          simp only [if_pos (empty_iff.mpr empty), advance_closed closed, if_neg targetFree, if_pos closed]
        · have more := (not_congr closed_iff).mp empty
          have nextExcluded : ∀ word ∈ region ∪ layer.fresh.toFinset, test word = false := by
            intro word belongs
            rcases Finset.mem_union.mp belongs with earlier | newly
            · exact excluded word earlier
            · exact missed word (List.mem_toFinset.mp newly)
          have indexedNext : Indexes layer.visited (region ∪ layer.fresh.toFinset) := by
            simpa only [exactFresh] using nextIndex
          simp only [if_neg (fun isEmpty => empty (empty_iff.mp isEmpty))]
          rw [advance_open more, ← next, ← exactFresh]
          exact ih fuel (Nat.lt_succ_self fuel) layer.visited layer.fresh region
            indexedNext nextExcluded (by rw [exactFresh, next])

private theorem search_eq_classify (seed : Run A source) (test : List Event → Bool) (fuel : Nat) :
    search seed test fuel =
      if ∃ word ∈ reached seed fuel, test word = true then .present
      else if expand A source (reached seed fuel) = reached seed fuel then .absent
      else .inconclusive := by
  by_cases found : test seed.word = true
  · have hit : ∃ word ∈ reached seed fuel, test word = true := ⟨seed.word, seed_mem_reached _ _, found⟩
    simp [search, found, hit]
  · rw [search, if_neg found]
    have indexed : Indexes ({seed.word} : WordIndex Event) (∅ ∪ [seed.word].toFinset) := by
      simpa using indexes_insert (word := seed.word) (visited := ∅) (region := ∅) (by intro word; simp)
    have level := searchFrontiers_eq (A := A) source test fuel _ [seed.word] ∅
      indexed (by simp [Bool.eq_false_iff.mpr found]) (by simp [expand])
    have same : advance (A := A) (∅ ∪ [seed.word].toFinset) source fuel = reached seed fuel := by
      simp [reached]
    exact level.trans (congrArg (fun region =>
      if ∃ word ∈ region, test word = true then Verdict.present
      else if expand A source region = region then .absent
      else .inconclusive) same)

theorem search_present_iff (seed : Run A source) (test : List Event → Bool) (fuel : Nat) :
    search seed test fuel = .present ↔ ∃ word ∈ reached seed fuel, test word = true := by
  by_cases found : ∃ word ∈ reached seed fuel, test word = true <;>
    by_cases closed : expand A source (reached seed fuel) = reached seed fuel <;>
    simp [search_eq_classify, found, closed]

theorem search_present_iff_bounded_trace (seed : Run A source) (test : List Event → Bool)
    (fuel : Nat) : search seed test fuel = .present ↔
      ∃ trace, trace.length ≤ fuel ∧ checkTrace seed test trace = true := by
  rw [search_present_iff]
  constructor
  · rintro ⟨word, member, accepted⟩
    obtain ⟨trace, length, checked⟩ := mem_reached_iff_bounded_replay.mp member
    exact ⟨trace, length, by simp [checkTrace, checked, accepted]⟩
  · rintro ⟨trace, length, checked⟩
    cases replayed : replay A source seed.word trace with
    | none => simp [checkTrace, replayed] at checked
    | some word =>
      exact ⟨word, mem_reached_iff_bounded_replay.mpr ⟨trace, length, replayed⟩,
        by simpa [checkTrace, replayed] using checked⟩

theorem search_absent_iff (seed : Run A source) (test : List Event → Bool) (fuel : Nat) :
    search seed test fuel = .absent ↔
      expand A source (reached seed fuel) = reached seed fuel ∧
      ∀ word ∈ reached seed fuel, test word = false := by
  by_cases found : ∃ word ∈ reached seed fuel, test word = true
  · simp [search_eq_classify, found]
  · have excluded : ∀ word ∈ reached seed fuel, test word = false := by simpa using found
    by_cases closed : expand A source (reached seed fuel) = reached seed fuel
    · simpa [search_eq_classify, found, closed] using excluded
    · simp [search_eq_classify, found, closed]

theorem search_inconclusive_iff (seed : Run A source) (test : List Event → Bool) (fuel : Nat) :
    search seed test fuel = .inconclusive ↔
      expand A source (reached seed fuel) ≠ reached seed fuel ∧
      ∀ word ∈ reached seed fuel, test word = false := by
  by_cases found : ∃ word ∈ reached seed fuel, test word = true
  · simp [search_eq_classify, found]
  · have excluded : ∀ word ∈ reached seed fuel, test word = false := by simpa using found
    by_cases closed : expand A source (reached seed fuel) = reached seed fuel
    · simp [search_eq_classify, found, closed]
    · simpa [search_eq_classify, found, closed] using excluded

theorem search_present_sound {seed : Run A source} {test : List Event → Bool} {fuel : Nat}
    (found : search seed test fuel = .present) : HasTarget seed test := by
  obtain ⟨word, member, accepted⟩ := (search_present_iff seed test fuel).mp found
  obtain ⟨run, rfl, path⟩ := mem_reached_sound member
  exact ⟨run, (RunClass.eq_iff_flips.mpr path).symm, accepted⟩

theorem search_absent_sound {seed : Run A source} {test : List Event → Bool} {fuel : Nat}
    (missing : search seed test fuel = .absent) : ¬ HasTarget seed test := by
  obtain ⟨closed, excluded⟩ := (search_absent_iff seed test fuel).mp missing
  rintro ⟨run, same, accepted⟩
  have member := mem_of_closed (seed_mem_reached seed fuel) closed
    (RunClass.eq_iff_flips.mp same.symm)
  exact Bool.noConfusion ((excluded run.word member).symm.trans accepted)

theorem search_exhaustive_present_iff {seed : Run A source} {test : List Event → Bool} {fuel : Nat}
    (enough : exhaustiveFuel seed ≤ fuel) : search seed test fuel = .present ↔ HasTarget seed test := by
  refine ⟨search_present_sound, ?_⟩
  rintro ⟨run, same, accepted⟩
  exact (search_present_iff seed test fuel).mpr
    ⟨run.word, (mem_reached_iff_class_eq enough).mpr same, accepted⟩

theorem search_exhaustive_absent_iff {seed : Run A source} {test : List Event → Bool} {fuel : Nat}
    (enough : exhaustiveFuel seed ≤ fuel) : search seed test fuel = .absent ↔ ¬ HasTarget seed test := by
  refine ⟨search_absent_sound, ?_⟩
  intro absent
  exact (search_absent_iff seed test fuel).mpr ⟨reached_closed_of_le enough, fun word member => by
    obtain ⟨run, rfl, path⟩ := mem_reached_sound member
    cases accepted : test run.word
    · rfl
    · exact (absent ⟨run, (RunClass.eq_iff_flips.mpr path).symm, accepted⟩).elim⟩

end OrderedSearch

/-- A literal prefix test fixes the order of its events. -/
def literalPrefixTest (initial word : List Event) : Bool := decide (word.take initial.length = initial)

theorem literalPrefixTest_eq_true_iff {initial word : List Event} :
    literalPrefixTest initial word = true ↔ ∃ suffix, word = initial ++ suffix := by
  simp only [literalPrefixTest, decide_eq_true_eq]
  constructor
  · intro taken
    exact ⟨word.drop initial.length, by
      simpa only [taken] using (List.take_append_drop initial.length word).symm⟩
  · rintro ⟨suffix, rfl⟩
    simp

end Minerva.Experiments.RunKoszul.EndingCells.PrefixReachability

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.PrefixReachability.swapAt_eq_some_iff' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.PrefixReachability.swapAt_eq_some_iff

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.PrefixReachability.mem_neighbors_iff_flip' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.PrefixReachability.mem_neighbors_iff_flip

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.PrefixReachability.exists_checked_trace_iff' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.PrefixReachability.exists_checked_trace_iff

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.PrefixReachability.search_present_iff_bounded_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.PrefixReachability.search_present_iff_bounded_trace

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.PrefixReachability.checkRegionWords_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.PrefixReachability.checkRegionWords_sound

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.PrefixReachability.exists_checked_closedRegion_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.PrefixReachability.exists_checked_closedRegion_iff

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.PrefixReachability.mem_reached_iff_class_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.PrefixReachability.mem_reached_iff_class_eq

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.PrefixReachability.search_inconclusive_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.PrefixReachability.search_inconclusive_iff

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.PrefixReachability.search_exhaustive_present_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.PrefixReachability.search_exhaustive_present_iff

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.PrefixReachability.search_exhaustive_absent_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.PrefixReachability.search_exhaustive_absent_iff
