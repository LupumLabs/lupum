import Minerva.Experiments.RunKoszul.AdditiveSchedule
import Minerva.Experiments.RunKoszul.PrefixReachability

/-!
# Viable marker components of additive schedules

A context is the progress immediately before the named event. It is viable
only if a complete schedule realizes it. Two viable contexts a unit apart
have a common whole-square witness, so full routes preserve the component
of each marker.
-/

namespace Minerva.Experiments.RunKoszul.AdditiveSchedule

open EndingCells

namespace Marker

/-- Find the progress before the specified occurrence, tracking all three counters. -/
def contextFrom (m : Marker) : Progress → List Axis → Option Progress
  | _, [] => none
  | p, axis :: tail =>
    if axis = m.axis ∧ p.count m.axis + 1 = m.ordinal then some p
    else m.contextFrom (p.advance axis) tail

def context (m : Marker) (word : List Axis) : Option Progress :=
  m.contextFrom .zero word

private theorem contextFrom_append (m : Marker) (p : Progress) (head tail : List Axis) :
    m.contextFrom p (head ++ tail) =
      (m.contextFrom p head).orElse fun _ => m.contextFrom (p.follow head) tail := by
  induction head generalizing p with
  | nil => rfl
  | cons first rest ih =>
    by_cases hit : first = m.axis ∧ p.count m.axis + 1 = m.ordinal
    · simp only [List.cons_append, contextFrom, if_pos hit, Option.orElse_some]
    · simp only [List.cons_append, contextFrom, if_neg hit, Progress.follow_cons, ih]

private theorem contextFrom_split (m : Marker) {source p : Progress} {word : List Axis}
    (found : m.contextFrom source word = some p) :
    ∃ head tail : List Axis, word = head ++ m.axis :: tail ∧
      source.follow head = p ∧ p.count m.axis + 1 = m.ordinal := by
  induction word generalizing source with
  | nil => simp [contextFrom] at found
  | cons axis rest ih =>
    by_cases hit : axis = m.axis ∧ source.count m.axis + 1 = m.ordinal
    · obtain rfl : source = p := Option.some.inj (by simpa [contextFrom, hit] using found)
      exact ⟨[], rest, by simp only [List.nil_append, hit.1], rfl, hit.2⟩
    · obtain ⟨head, tail, split, reached, ordinal⟩ :=
        ih (by simpa only [contextFrom, if_neg hit] using found)
      exact ⟨axis :: head, tail, by rw [split, List.cons_append], reached, ordinal⟩

private theorem contextFrom_of_split (m : Marker) (source : Progress)
    (head tail : List Axis) (ordinal : (source.follow head).count m.axis + 1 = m.ordinal) :
    m.contextFrom source (head ++ m.axis :: tail) = some (source.follow head) := by
  induction head generalizing source with
  | nil =>
    change source.count m.axis + 1 = m.ordinal at ordinal
    simp [contextFrom, ordinal]
  | cons axis rest ih =>
    have notEarlier : ¬ (axis = m.axis ∧ source.count m.axis + 1 = m.ordinal) := by
      rintro ⟨rfl, earlier⟩
      rw [Progress.follow_cons, Progress.follow_count, Progress.count_advance_same] at ordinal
      omega
    simpa only [List.cons_append, contextFrom, if_neg notEarlier, Progress.follow_cons] using
      (ih (source.advance axis) ordinal)

/-- A context is the prefix ending immediately before this exact named occurrence. -/
theorem context_some_iff (m : Marker) {word : List Axis} {p : Progress} :
    m.context word = some p ↔
      ∃ head tail : List Axis, word = head ++ m.axis :: tail ∧
        Progress.zero.follow head = p ∧ p.count m.axis + 1 = m.ordinal := by
  constructor
  · exact m.contextFrom_split
  · rintro ⟨head, tail, rfl, rfl, ordinal⟩
    exact m.contextFrom_of_split .zero head tail ordinal

private theorem contextFrom_exists (m : Marker) (p : Progress) (word : List Axis)
    (before : p.count m.axis < m.ordinal) (after : m.ordinal ≤ (p.follow word).count m.axis) :
    ∃ q, m.contextFrom p word = some q := by
  induction word generalizing p with
  | nil =>
    rw [Progress.follow_nil] at after
    exact False.elim (Nat.not_lt_of_ge after before)
  | cons axis rest ih =>
    by_cases hit : axis = m.axis ∧ p.count m.axis + 1 = m.ordinal
    · exact ⟨p, by simp only [contextFrom, if_pos hit]⟩
    · have nextBefore : (p.advance axis).count m.axis < m.ordinal := by
        by_cases same : axis = m.axis
        · subst axis
          have notHere : p.count m.axis + 1 ≠ m.ordinal := fun equal => hit ⟨rfl, equal⟩
          rw [Progress.count_advance_same]
          exact Nat.lt_of_le_of_ne before notHere
        · simpa only [p.count_advance_of_ne same] using before
      obtain ⟨q, found⟩ := ih (p.advance axis) nextBefore after
      exact ⟨q, by simpa only [contextFrom, if_neg hit] using found⟩

theorem context_exists (M : Model) (m : Marker) (run : M.Complete) (valid : m.Valid M) :
    ∃ p, m.context run.1.word = some p := by
  have progress := M.execute_eq_some_follow (M.complete_execute run)
  refine m.contextFrom_exists .zero run.1.word (by simpa using valid.1) ?_
  simpa only [← progress, Model.target_count] using valid.2

def Viable (M : Model) (m : Marker) (p : Progress) : Prop :=
  ∃ run : M.Complete, m.context run.1.word = some p

/-- Viability requires a legal prefix and suffix as well as a safe event edge. -/
theorem viable_iff_prefix_suffix (M : Model) (m : Marker) (p : Progress) :
    Viable M m p ↔ p.count m.axis + 1 = m.ordinal ∧
      (∃ head, M.execute head = some p) ∧ M.safe p ∧ M.safe (p.advance m.axis) ∧
      (∃ tail, M.automaton.execute (p.advance m.axis) tail = some M.target) := by
  constructor
  · rintro ⟨run, found⟩
    obtain ⟨head, tail, word, atMarker, ordinal⟩ := m.context_some_iff.mp found
    have ran := M.complete_execute run
    unfold Model.execute at ran
    rw [word, execute_append] at ran
    obtain ⟨base, before, after⟩ := Option.bind_eq_some_iff.mp ran
    have same := (M.execute_eq_some_follow before).trans atMarker
    subst base
    change (M.step p m.axis >>= fun q => M.automaton.execute q tail) = some M.target at after
    obtain ⟨next, moved, finish⟩ := Option.bind_eq_some_iff.mp after
    obtain ⟨safeBase, safeNext, rfl⟩ := M.step_eq_some_iff.mp moved
    exact ⟨ordinal, ⟨head, before⟩, safeBase, safeNext, ⟨tail, finish⟩⟩
  · rintro ⟨ordinal, ⟨head, before⟩, safeBase, safeNext, tail, finish⟩
    have step := M.step_eq_some_iff.mpr ⟨safeBase, safeNext, rfl⟩
    have ran : M.execute (head ++ m.axis :: tail) = some M.target := by
      unfold Model.execute at before ⊢
      rw [execute_append, before]
      change (M.step p m.axis >>= fun q => M.automaton.execute q tail) = some M.target
      rw [step]
      exact finish
    exact ⟨M.completeOf _ ran, m.context_some_iff.mpr
      ⟨head, tail, rfl, (M.execute_eq_some_follow before).symm, ordinal⟩⟩

/-- Nearest-neighbor geometry on the two coordinates other than the marker's. -/
def Nearest (m : Marker) (p q : Progress) : Prop :=
  ∃ axis : Axis, axis ≠ m.axis ∧ (q = p.advance axis ∨ p = q.advance axis)

instance (m : Marker) (p q : Progress) : Decidable (m.Nearest p q) := by
  let axes : List Axis := [.a, .b, .c]
  refine decidable_of_iff (∃ axis ∈ axes, axis ≠ m.axis ∧
    (q = p.advance axis ∨ p = q.advance axis)) ?_
  constructor
  · rintro ⟨axis, _, different, unit⟩
    exact ⟨axis, different, unit⟩
  · rintro ⟨axis, different, unit⟩
    exact ⟨axis, by cases axis <;> decide, different, unit⟩

theorem Nearest.symm {m : Marker} {p q : Progress} (near : m.Nearest p q) : m.Nearest q p := by
  obtain ⟨axis, other, step⟩ := near
  exact ⟨axis, other, step.symm⟩

def Adjacent (M : Model) (m : Marker) (p q : Progress) : Prop :=
  Viable M m p ∧ Viable M m q ∧ m.Nearest p q

theorem Adjacent.symm {M : Model} {m : Marker} {p q : Progress}
    (edge : Adjacent M m p q) : Adjacent M m q p :=
  ⟨edge.2.1, edge.1, edge.2.2.symm⟩

/-- Connectivity in the graph whose vertices are the viable contexts. -/
def Connected (M : Model) (m : Marker) (p q : Progress) : Prop :=
  Viable M m p ∧ Relation.ReflTransGen (Adjacent M m) p q

private theorem contextFrom_marker_swap (m : Marker) (base : Progress) {other : Axis}
    (different : other ≠ m.axis) (tail : List Axis) {p q : Progress}
    (left : m.contextFrom base (m.axis :: other :: tail) = some p)
    (right : m.contextFrom base (other :: m.axis :: tail) = some q) :
    p = q ∨ m.Nearest p q := by
  by_cases ordinal : base.count m.axis + 1 = m.ordinal
  · have leftCtx : base = p := by simpa [contextFrom, ordinal] using left
    have rightCtx : base.advance other = q := by
      simpa [contextFrom, different, base.count_advance_of_ne different, ordinal] using right
    exact .inr ⟨other, different, .inl (rightCtx.symm.trans (congrArg (·.advance other) leftCtx))⟩
  · have leftCtx : m.contextFrom ((base.advance m.axis).advance other) tail = some p := by
      simpa [contextFrom, different, ordinal] using left
    have rightCtx : m.contextFrom ((base.advance other).advance m.axis) tail = some q := by
      simpa [contextFrom, different, base.count_advance_of_ne different, ordinal] using right
    rw [base.advance_comm m.axis other] at leftCtx
    exact .inl (Option.some.inj (leftCtx.symm.trans rightCtx))

private theorem contextFrom_swap (m : Marker) (base : Progress) {first second : Axis}
    (different : first ≠ second) (tail : List Axis) {p q : Progress}
    (left : m.contextFrom base (first :: second :: tail) = some p)
    (right : m.contextFrom base (second :: first :: tail) = some q) :
    p = q ∨ m.Nearest p q := by
  by_cases firstMarker : first = m.axis
  · subst first
    exact m.contextFrom_marker_swap base different.symm tail left right
  by_cases secondMarker : second = m.axis
  · subst second
    rcases m.contextFrom_marker_swap base firstMarker tail right left with same | near
    · exact .inl same.symm
    · exact .inr near.symm
  · have leftCtx : m.contextFrom ((base.advance first).advance second) tail = some p := by
      simpa [contextFrom, firstMarker, secondMarker] using left
    have rightCtx : m.contextFrom ((base.advance second).advance first) tail = some q := by
      simpa [contextFrom, firstMarker, secondMarker] using right
    rw [base.advance_comm first second] at leftCtx
    exact .inl (Option.some.inj (leftCtx.symm.trans rightCtx))

/-- A full flip either leaves the marker fixed or moves it to an adjacent viable context. -/
theorem flip_context_eq_or_adjacent (M : Model) (m : Marker) {left right : M.Complete}
    (flip : Flip M.automaton .zero left.1 right.1) {p q : Progress}
    (foundLeft : m.context left.1.word = some p) (foundRight : m.context right.1.word = some q) :
    p = q ∨ Adjacent M m p q := by
  have near : p = q ∨ m.Nearest p q := by
    obtain ⟨head, first, second, tail, declared, leftWord, rightWord⟩ := flip
    have different := (M.declared_iff.mp declared).1
    unfold context at foundLeft foundRight
    rw [leftWord, m.contextFrom_append] at foundLeft
    rw [rightWord, m.contextFrom_append] at foundRight
    cases h : m.contextFrom .zero head.word with
    | none =>
      rw [h, Option.orElse_none] at foundLeft foundRight
      exact m.contextFrom_swap (Progress.zero.follow head.word) different tail foundLeft foundRight
    | some earlier =>
      rw [h, Option.orElse_some] at foundLeft foundRight
      exact .inl (Option.some.inj (foundLeft.symm.trans foundRight))
  exact near.imp_right fun edge => ⟨⟨left, foundLeft⟩, ⟨right, foundRight⟩, edge⟩

/-- Two complete schedules differing by one square that moves this marker. -/
def WitnessedFlip (M : Model) (m : Marker) (p q : Progress) : Prop :=
  ∃ left right : M.Complete, m.context left.1.word = some p ∧ m.context right.1.word = some q ∧
    p ≠ q ∧ Flip M.automaton .zero left.1 right.1

private theorem WitnessedFlip.symm {M : Model} {m : Marker} {p q : Progress}
    (witness : WitnessedFlip M m p q) : WitnessedFlip M m q p := by
  obtain ⟨left, right, foundLeft, foundRight, different, flip⟩ := witness
  obtain ⟨head, first, second, tail, declared, leftWord, rightWord⟩ := flip
  exact ⟨right, left, foundRight, foundLeft, different.symm,
    .swap head second first tail (M.automaton.symmetric declared) rightWord leftWord⟩

private theorem witnessedFlip_of_advance (M : Model) (m : Marker) {p : Progress} {other : Axis}
    (different : other ≠ m.axis) (low : Viable M m p) (high : Viable M m (p.advance other)) :
    WitnessedFlip M m p (p.advance other) := by
  obtain ⟨ordinal, ⟨head, before⟩, bottom, alongMarker, _⟩ :=
    (viable_iff_prefix_suffix M m p).mp low
  obtain ⟨highOrdinal, _, alongOther, top, tail, finish⟩ :=
    (viable_iff_prefix_suffix M m (p.advance other)).mp high
  have alternateTop : M.safe ((p.advance m.axis).advance other) :=
    p.advance_comm other m.axis ▸ top
  have declared : M.automaton.declared p m.axis other :=
    M.declared_iff.mpr ⟨different.symm, bottom, alongMarker, alongOther, alternateTop⟩
  have first := M.step_eq_some_iff.mpr ⟨bottom, alongMarker, rfl⟩
  have second := M.step_eq_some_iff.mpr ⟨bottom, alongOther, rfl⟩
  have firstToTop := M.step_eq_some_iff.mpr
    ⟨alongMarker, alternateTop, p.advance_comm other m.axis⟩
  have secondToTop := M.step_eq_some_iff.mpr ⟨alongOther, top, rfl⟩
  have ranLeft : M.execute (head ++ m.axis :: other :: tail) = some M.target := by
    unfold Model.execute at before ⊢
    rw [execute_append, before]
    change (M.step p m.axis >>= fun next => M.automaton.execute next (other :: tail)) = _
    rw [first]
    change (M.step (p.advance m.axis) other >>= fun next => M.automaton.execute next tail) = _
    rw [firstToTop]
    exact finish
  have ranRight : M.execute (head ++ other :: m.axis :: tail) = some M.target := by
    unfold Model.execute at before ⊢
    rw [execute_append, before]
    change (M.step p other >>= fun next => M.automaton.execute next (m.axis :: tail)) = _
    rw [second]
    change (M.step (p.advance other) m.axis >>= fun next => M.automaton.execute next tail) = _
    rw [secondToTop]
    exact finish
  have leftContext := m.context_some_iff.mpr
    ⟨head, other :: tail, rfl, (M.execute_eq_some_follow before).symm, ordinal⟩
  have rightContext : m.context (head ++ other :: m.axis :: tail) = some (p.advance other) :=
    m.context_some_iff.mpr
    ⟨head ++ [other], tail, by simp [List.append_assoc], by
      rw [Progress.follow_append, ← M.execute_eq_some_follow before]
      rfl, highOrdinal⟩
  exact ⟨M.completeOf _ ranLeft, M.completeOf _ ranRight, leftContext, rightContext,
    (p.advance_ne_self other).symm, .swap ⟨head, p, before⟩ m.axis other tail declared rfl rfl⟩

/-- The two viable event edges supply the four corners, and their outer pieces splice. -/
theorem adjacent_iff_witnessedFlip (M : Model) (m : Marker) {p q : Progress} :
    Adjacent M m p q ↔ WitnessedFlip M m p q := by
  constructor
  · rintro ⟨low, high, other, different, forwards | backwards⟩
    · subst q
      exact witnessedFlip_of_advance M m different low high
    · subst p
      exact (witnessedFlip_of_advance M m different high low).symm
  · rintro ⟨left, right, foundLeft, foundRight, different, flip⟩
    exact (flip_context_eq_or_adjacent M m flip foundLeft foundRight).resolve_left different

/-- An adjacency witness can also be supplied as one checked swap of complete words. -/
theorem adjacent_iff_checkedSwap (M : Model) (m : Marker) {p q : Progress} :
    Adjacent M m p q ↔
      ∃ left right : M.Complete, m.context left.1.word = some p ∧ m.context right.1.word = some q ∧
        p ≠ q ∧ ∃ position, PrefixReachability.swapAt M.automaton .zero position left.1.word =
          some right.1.word := by
  rw [adjacent_iff_witnessedFlip]
  constructor
  · rintro ⟨left, right, foundLeft, foundRight, different, flip⟩
    obtain ⟨position, _, swapped⟩ := PrefixReachability.flip_has_swapAt flip
    exact ⟨left, right, foundLeft, foundRight, different, position, swapped⟩
  · rintro ⟨left, right, foundLeft, foundRight, different, position, swapped⟩
    obtain ⟨next, same, flip⟩ := PrefixReachability.swapAt_sound swapped
    exact ⟨left, right, foundLeft, foundRight, different, Run.eq_of_word same ▸ flip⟩

private def witnessContext (M : Model) (m : Marker) (word : List Axis) : Option Progress :=
  if M.checkComplete word then m.context word else none

private theorem witnessContext_some (M : Model) (m : Marker) {word : List Axis} {p : Progress}
    (found : witnessContext M m word = some p) : m.context word = some p ∧ Viable M m p := by
  cases check : M.checkComplete word with
  | false => simp [witnessContext, check] at found
  | true =>
    have contextEq : m.context word = some p := by simpa [witnessContext, check] using found
    exact ⟨contextEq, ⟨M.completeOf word (M.checkComplete_iff.mp check), contextEq⟩⟩

private def checkWalkTail (M : Model) (m : Marker) (goal : Progress) :
    Progress → List (List Axis) → Bool
  | p, [] => decide (p = goal)
  | p, word :: rest => (witnessContext M m word).any fun q =>
    decide (m.Nearest p q) && checkWalkTail M m goal q rest

/-- Check complete witness words for the vertices of a marker walk, including its endpoints. -/
def checkWalk (M : Model) (m : Marker) (left right : List Axis) :
    List (List Axis) → Bool
  | [] => false
  | word :: rest => (witnessContext M m left).any fun p =>
    (witnessContext M m right).any fun q =>
      decide (witnessContext M m word = some p) && checkWalkTail M m q p rest

private theorem checkWalkTail_sound (M : Model) (m : Marker) (goal : Progress)
    (words : List (List Axis)) {p : Progress} (viable : Viable M m p)
    (checked : checkWalkTail M m goal p words = true) :
    Relation.ReflTransGen (Adjacent M m) p goal := by
  induction words generalizing p with
  | nil =>
    obtain rfl : p = goal := of_decide_eq_true checked
    exact .refl
  | cons word rest ih =>
    simp only [checkWalkTail, Option.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨q, found, near, accepted⟩ := checked
    have next := (witnessContext_some M m found).2
    exact (ih next accepted).head ⟨viable, next, near⟩

theorem checkWalk_sound (M : Model) (m : Marker) {left right : List Axis}
    {witnesses : List (List Axis)} (checked : checkWalk M m left right witnesses = true) :
    ∃ p q, m.context left = some p ∧ m.context right = some q ∧ Connected M m p q := by
  cases witnesses with
  | nil => simp [checkWalk] at checked
  | cons word rest =>
    simp only [checkWalk, Option.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨p, start, q, finish, _, accepted⟩ := checked
    have startContext := witnessContext_some M m start
    exact ⟨p, q, startContext.1, (witnessContext_some M m finish).1, startContext.2,
      checkWalkTail_sound M m q rest startContext.2 accepted⟩

end Marker

namespace Model

def SameMarkerComponents (M : Model) (left right : M.Complete) : Prop :=
  ∀ m : Marker, m.Valid M → ∃ p q,
    m.context left.1.word = some p ∧ m.context right.1.word = some q ∧ Marker.Connected M m p q

private theorem context_reachable_of_flips (M : Model) (m : Marker) (valid : m.Valid M)
    {left right : Run M.automaton Progress.zero} (path : Flips M.automaton .zero left right)
    {p : Progress} (foundLeft : m.context left.word = some p) {q : Progress}
    (completeRight : right.target = M.target) (foundRight : m.context right.word = some q) :
    Relation.ReflTransGen (Marker.Adjacent M m) p q := by
  induction path generalizing q with
  | refl =>
    obtain rfl := Option.some.inj (foundLeft.symm.trans foundRight)
    exact .refl
  | @tail middle last _ flip ih =>
    let middleRun : M.Complete := ⟨middle, flip.target_eq.trans completeRight⟩
    let lastRun : M.Complete := ⟨last, completeRight⟩
    obtain ⟨center, foundCenter⟩ := Marker.context_exists M m middleRun valid
    have route := ih middleRun.2 foundCenter
    rcases Marker.flip_context_eq_or_adjacent M m (left := middleRun) (right := lastRun)
        flip foundCenter foundRight with same | nearby
    · exact same ▸ route
    · exact route.tail nearby

/-- Every route of complete schedules preserves the component of every named event. -/
theorem sameMarkerComponents_of_flips (M : Model) {left right : M.Complete}
    (path : Flips M.automaton .zero left.1 right.1) : M.SameMarkerComponents left right := by
  intro m valid
  obtain ⟨p, foundLeft⟩ := Marker.context_exists M m left valid
  obtain ⟨q, foundRight⟩ := Marker.context_exists M m right valid
  exact ⟨p, q, foundLeft, foundRight, ⟨left, foundLeft⟩,
    context_reachable_of_flips M m valid path foundLeft right.2 foundRight⟩

end Model

/--
info: 'Minerva.Experiments.RunKoszul.AdditiveSchedule.Marker.viable_iff_prefix_suffix' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Marker.viable_iff_prefix_suffix

/--
info: 'Minerva.Experiments.RunKoszul.AdditiveSchedule.Marker.adjacent_iff_witnessedFlip' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Marker.adjacent_iff_witnessedFlip

/--
info: 'Minerva.Experiments.RunKoszul.AdditiveSchedule.Marker.adjacent_iff_checkedSwap' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Marker.adjacent_iff_checkedSwap

/--
info: 'Minerva.Experiments.RunKoszul.AdditiveSchedule.Marker.checkWalk_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Marker.checkWalk_sound

/--
info: 'Minerva.Experiments.RunKoszul.AdditiveSchedule.Model.sameMarkerComponents_of_flips' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Model.sameMarkerComponents_of_flips

end Minerva.Experiments.RunKoszul.AdditiveSchedule
