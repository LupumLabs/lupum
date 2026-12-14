import MinervaOrder.CommunicationComponentKeys

/-!
# Exact whole-fiber boundaries

A poset family contained in one ledger fiber cannot cross components. Distinct
components therefore require distinct alternatives in any exact poset cover.
If every Pair appears, the missing key is empty and the fiber is one component.
-/

namespace MinervaOrder.CommunicationHistory.CompleteRun
variable {O I B Name : Type*}
variable [DecidableEq O] [DecidableEq I] [DecidableEq B] [DecidableEq Name]
variable [Fintype O] [Fintype I] [Fintype B]
variable {C : Configuration O I B Name}

def fiberWords (anchor : CompleteRun C) : Set (List B) :=
  {word | ∃ run : CompleteRun C, run.word = word ∧ run.ledger = anchor.ledger}

omit [Fintype B] in
theorem word_mem_fiber (anchor other : CompleteRun C) :
    other.word ∈ anchor.fiberWords ↔ other.ledger = anchor.ledger := by
  constructor
  · rintro ⟨run, word, same⟩
    have equal : run = other := by cases run; cases other; cases word; rfl
    exact equal ▸ same
  · exact fun same => ⟨other, rfl, same⟩

private theorem fiber_order_path (anchor : CompleteRun C) (relation : B → B → Prop) [DecidableRel relation]
    (closed : ∀ word, word.Nodup → (∀ event, event ∈ word) →
      HistoryFibers.Respects relation word → word ∈ anchor.fiberWords)
    {count : ℕ} {start word : List B}
    (path : FiberConnectivity.Path (CanonicalWords.linext relation Finset.univ) count start word)
    (initial : ∃ first : CompleteRun C, first.word = start ∧ first.ledger = anchor.ledger ∧
      LedgerPath 0 anchor first) :
    ∃ reached : CompleteRun C, reached.word = word ∧ reached.ledger = anchor.ledger ∧
      LedgerPath count anchor reached := by
  induction path with
  | refl => exact initial
  | tail _ step ih =>
    obtain ⟨current, current_word, same, component⟩ := ih initial
    have support event := step.1.perm.mem_iff.mp (current_word ▸ current.support event)
    have ordered := (HistoryFibers.basic_iff_respects relation _ support).mp step.2
    obtain ⟨next, next_word, next_ledger⟩ := closed _ ordered.1 support ordered.2
    have swapped : FiberConnectivity.AdjSwap current.word next.word := by rw [current_word, next_word]; exact step.1
    exact ⟨next, next_word, next_ledger, component.tail ⟨swapped, same.trans next_ledger.symm⟩⟩

theorem order_within_fiber_bounded_path (anchor other : CompleteRun C) (relation : B → B → Prop)
    (closed : ∀ word, word.Nodup → (∀ event, event ∈ word) →
      HistoryFibers.Respects relation word → word ∈ anchor.fiberWords)
    (anchor_order : HistoryFibers.Respects relation anchor.word)
    (other_order : HistoryFibers.Respects relation other.word) :
    ∃ count, LedgerPath count anchor other ∧ count ≤ anchor.word.length.choose 2 := by
  classical
  obtain ⟨count, path, bound⟩ := FiberConnectivity.connected
    (CanonicalWords.linext relation Finset.univ) other.word anchor.word
    ((HistoryFibers.basic_iff_respects _ _ anchor.support).mpr ⟨anchor.unique, anchor_order⟩)
    ((HistoryFibers.basic_iff_respects _ _ other.support).mpr ⟨other.unique, other_order⟩)
    (by ext event; simp [anchor.support, other.support])
  obtain ⟨reached, word, _, component⟩ :=
    anchor.fiber_order_path relation closed path ⟨anchor, rfl, rfl, .refl anchor⟩
  have equal : reached = other := by cases reached; cases other; cases word; rfl
  exact ⟨count, equal ▸ component, bound⟩

theorem order_within_fiber_connected (anchor other : CompleteRun C) (relation : B → B → Prop)
    (closed : ∀ word, word.Nodup → (∀ event, event ∈ word) →
      HistoryFibers.Respects relation word → word ∈ anchor.fiberWords)
    (anchor_order : HistoryFibers.Respects relation anchor.word)
    (other_order : HistoryFibers.Respects relation other.word) : SameComponent anchor other := by
  obtain ⟨_, path, _⟩ := anchor.order_within_fiber_bounded_path other relation closed anchor_order other_order
  exact path.component

theorem fiber_cover_lower_bound (anchor : CompleteRun C)
    {Component Label : Type*} [Fintype Component] [Fintype Label]
    (representative : Component → CompleteRun C)
    (separate : ∀ i j, i ≠ j → ¬SameComponent (representative i) (representative j))
    (relation : Label → B → B → Prop)
    (closed : ∀ label word, word.Nodup → (∀ event, event ∈ word) →
      HistoryFibers.Respects (relation label) word → word ∈ anchor.fiberWords)
    (covered : ∀ i, ∃ label, HistoryFibers.Respects (relation label) (representative i).word) :
    Fintype.card Component ≤ Fintype.card Label := by
  classical
  let label i := Classical.choose (covered i)
  have assigned i : HistoryFibers.Respects (relation (label i)) (representative i).word :=
    Classical.choose_spec (covered i)
  apply Fintype.card_le_of_injective label
  intro i j same_label
  by_contra distinct
  apply separate i j distinct
  have same : (representative i).ledger = anchor.ledger := (anchor.word_mem_fiber _).mp
    (closed _ _ (representative i).unique (representative i).support (assigned i))
  apply (representative i).order_within_fiber_connected (representative j) (relation (label i))
  · intro word unique support ordered
    obtain ⟨run, run_word, ledger⟩ := closed _ word unique support ordered
    exact ⟨run, run_word, ledger.trans same.symm⟩
  · exact assigned i
  · exact same_label ▸ assigned j

theorem component_order_cover (anchor : CompleteRun C)
    (channel : ∀ o i, C.outputSubject o = C.inputSubject i)
    {Index : Type*} (representative : Index → CompleteRun C)
    (faithful : ∀ i, (representative i).ledger = anchor.ledger)
    (complete : ∀ other : CompleteRun C, other.ledger = anchor.ledger →
      ∃ i, SameComponent (representative i) other) (word : List B) :
    word ∈ anchor.fiberWords ↔ ∃ i, word.Nodup ∧ (∀ event, event ∈ word) ∧
      HistoryFibers.Respects (representative i).componentEdge word := by
  constructor
  · rintro ⟨run, run_word, same⟩
    obtain ⟨i, component⟩ := complete run same
    exact ⟨i, ((representative i).componentWords_iff channel word).mp ⟨run, component, run_word⟩⟩
  · rintro ⟨i, unique, support, ordered⟩
    obtain ⟨run, component, run_word⟩ :=
      ((representative i).componentWords_iff channel word).mpr ⟨unique, support, ordered⟩
    exact ⟨run, run_word,
      ((representative i).component_invariants run channel component).2.symm.trans (faithful i)⟩

theorem fiber_poset_iff_connected (anchor : CompleteRun C)
    (channel : ∀ o i, C.outputSubject o = C.inputSubject i) :
    (∃ order : PartialOrder B, ∀ word, word ∈ anchor.fiberWords ↔
      word.Nodup ∧ (∀ event, event ∈ word) ∧ HistoryFibers.Respects order.le word) ↔
    ∀ other : CompleteRun C, other.ledger = anchor.ledger → SameComponent anchor other := by
  constructor
  · rintro ⟨order, exact_words⟩ other same
    apply anchor.order_within_fiber_connected other order.le
    · exact fun word unique support order => (exact_words word).mpr ⟨unique, support, order⟩
    · exact ((exact_words anchor.word).mp ⟨anchor, rfl, rfl⟩).2.2
    · exact ((exact_words other.word).mp ⟨other, rfl, same⟩).2.2
  · intro connected
    refine ⟨anchor.componentOrder, ?_⟩
    intro word
    change word ∈ anchor.fiberWords ↔ word.Nodup ∧ (∀ event, event ∈ word) ∧
      HistoryFibers.Respects (Relation.ReflTransGen anchor.componentEdge) word
    rw [HistoryFibers.respects_closure_iff, ← anchor.componentWords_iff channel word]
    constructor
    · rintro ⟨other, other_word, same⟩
      exact ⟨other, connected other same, other_word⟩
    · rintro ⟨other, component, other_word⟩
      exact ⟨other, other_word, (anchor.component_invariants other channel component).2.symm⟩

theorem all_pairs_fiber_component (anchor other : CompleteRun C)
    (channel : ∀ o i, C.outputSubject o = C.inputSubject i)
    (observed : ∀ o i, ∃ stamp, Fact.offer (.pair o i) stamp ∈ anchor.ledger) :
    SameComponent anchor other ↔ anchor.ledger = other.ledger := by
  rw [anchor.component_iff_ledger_and_orientations other channel]
  have keys : SameMissingOrientations anchor other := by
    intro o i missing
    obtain ⟨stamp, offered⟩ := observed o i
    exact False.elim (missing stamp offered)
  simp only [keys, and_true]

theorem all_pairs_fiber_order (anchor : CompleteRun C)
    (channel : ∀ o i, C.outputSubject o = C.inputSubject i)
    (observed : ∀ o i, ∃ stamp, Fact.offer (.pair o i) stamp ∈ anchor.ledger)
    (word : List B) :
    word ∈ anchor.fiberWords ↔ word.Nodup ∧ (∀ event, event ∈ word) ∧
      HistoryFibers.Respects anchor.componentEdge word := by
  rw [← anchor.componentWords_iff channel word]
  constructor
  · rintro ⟨other, other_word, same⟩
    exact ⟨other, (anchor.all_pairs_fiber_component other channel observed).mpr same.symm, other_word⟩
  · rintro ⟨other, component, other_word⟩
    exact ⟨other, other_word, (anchor.all_pairs_fiber_component other channel observed).mp component |>.symm⟩

end MinervaOrder.CommunicationHistory.CompleteRun

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.word_mem_fiber' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.word_mem_fiber

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.order_within_fiber_connected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.order_within_fiber_connected

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.fiber_cover_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.fiber_cover_lower_bound

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.fiber_poset_iff_connected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.fiber_poset_iff_connected

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.all_pairs_fiber_component' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.all_pairs_fiber_component

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.all_pairs_fiber_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.all_pairs_fiber_order

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.component_order_cover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.component_order_cover

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.order_within_fiber_bounded_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.order_within_fiber_bounded_path
