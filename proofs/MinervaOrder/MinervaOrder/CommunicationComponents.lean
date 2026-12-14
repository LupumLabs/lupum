import MinervaOrder.CommunicationExchangeKinds

/-!
# Exact single-channel component orders

A complete legal representative orients rigid comparisons and Site-head edges.
Their closure is the component's common order on the original events. Equal
ledgers may still belong to different components.
-/

namespace MinervaOrder.FiberConnectivity
variable {E : Type*} [DecidableEq E]

private theorem swap_reverses_only_exchanged {pre post : List E} {a b x y : E}
    (before : (pre ++ a :: b :: post).idxOf x ≤ (pre ++ a :: b :: post).idxOf y)
    (reversed : (pre ++ b :: a :: post).idxOf y < (pre ++ b :: a :: post).idxOf x) :
    x = a ∧ y = b := by
  have xbound := List.idxOf_lt_length_of_mem (l := pre) (a := x)
  have ybound := List.idxOf_lt_length_of_mem (l := pre) (a := y)
  simp only [List.idxOf_append, List.idxOf_cons] at before reversed
  split_ifs at before reversed <;> grind

private theorem respects_swap_of_not_rel (relation : E → E → Prop)
    {pre post : List E} {a b : E}
    (order : HistoryFibers.Respects relation (pre ++ a :: b :: post))
    (absent : ¬relation a b) : HistoryFibers.Respects relation (pre ++ b :: a :: post) := by
  intro x y edge
  by_contra reversed
  have reversed := Nat.lt_of_not_ge reversed
  obtain ⟨rfl, rfl⟩ := swap_reverses_only_exchanged (order x y edge) reversed
  exact absent edge

private theorem not_rel_of_reverse_order (relation : E → E → Prop)
    {pre post : List E} {a b : E} (fresh_a : a ∉ pre) (fresh_b : b ∉ pre) (distinct : a ≠ b)
    (order : HistoryFibers.Respects relation (pre ++ b :: a :: post)) : ¬relation a b := by
  intro edge
  have before := order a b edge
  simp [List.idxOf_append, fresh_a, fresh_b, Ne.symm distinct] at before

private theorem not_comparable_at_swap (relation : E → E → Prop)
    {pre post : List E} {a b : E} (fresh_a : a ∉ pre) (fresh_b : b ∉ pre) (distinct : a ≠ b)
    (left : HistoryFibers.Respects relation (pre ++ a :: b :: post))
    (right : HistoryFibers.Respects relation (pre ++ b :: a :: post)) :
    ¬(Relation.ReflTransGen relation a b ∨ Relation.ReflTransGen relation b a) := by
  have left_closed := (HistoryFibers.respects_closure_iff relation _).mpr left
  have right_closed := (HistoryFibers.respects_closure_iff relation _).mpr right
  rintro (before | before)
  · exact not_rel_of_reverse_order _ fresh_a fresh_b distinct right_closed before
  · exact not_rel_of_reverse_order _ fresh_b fresh_a (Ne.symm distinct) left_closed before

end MinervaOrder.FiberConnectivity

namespace MinervaOrder.CommunicationHistory

variable {O I B Name : Type*}
variable [DecidableEq O] [DecidableEq I] [DecidableEq B] [DecidableEq Name]
variable [Fintype O] [Fintype I]

namespace Configuration

variable (C : Configuration O I B Name)

def RigidPair (first second : B) : Prop :=
  ¬C.Neutral first ∧ ¬C.Neutral second ∧
    ¬(C.OutputActivation first ∧ C.OutputActivation second) ∧
    ¬(C.InputActivation first ∧ C.InputActivation second)

instance (first second : B) : Decidable (C.RigidPair first second) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

def SupportHead (ledger : Ledger C) (first second : B) : Prop :=
  (C.OutputActivation first ∧ C.OutputActivation second ∧
    ∃ i, Fact.offer (.site (.inr i)) (some first) ∈ ledger) ∨
  (C.InputActivation first ∧ C.InputActivation second ∧
    ∃ o, Fact.offer (.site (.inl o)) (some first) ∈ ledger)

instance (ledger : Ledger C) (first second : B) : Decidable (C.SupportHead ledger first second) :=
  inferInstanceAs (Decidable (_ ∨ _))

end Configuration

variable {C : Configuration O I B Name}

omit [DecidableEq O] [DecidableEq I] [DecidableEq B] [DecidableEq Name] [Fintype O] [Fintype I] in
private theorem output_not_neutral {event : B} (kind : C.OutputActivation event) : ¬C.Neutral event := by
  obtain ⟨o, birth⟩ := kind.2.1
  exact fun neutral => neutral.2 (.inl o) birth

omit [DecidableEq O] [DecidableEq I] [DecidableEq B] [DecidableEq Name] [Fintype O] [Fintype I] in
private theorem input_not_neutral {event : B} (kind : C.InputActivation event) : ¬C.Neutral event := by
  obtain ⟨i, birth⟩ := kind.2.1
  exact fun neutral => neutral.2 (.inr i) birth

omit [DecidableEq O] [DecidableEq I] [DecidableEq B] [DecidableEq Name] [Fintype O] [Fintype I] in
private theorem rigid_communication {first second : B} (non_neutral : ¬C.Neutral first)
    (communication : C.selected second ≠ none) : C.RigidPair first second := by
  exact ⟨non_neutral, fun neutral => communication neutral.1,
    fun kinds => communication kinds.2.1, fun kinds => communication kinds.2.1⟩

omit [DecidableEq O] [DecidableEq I] [DecidableEq Name] in
private theorem rigid_symm {first second : B} (rigid : C.RigidPair first second) : C.RigidPair second first := by
  simp only [Configuration.RigidPair] at rigid ⊢
  tauto

namespace CompleteRun

def LedgerSwap (left right : CompleteRun C) : Prop :=
  FiberConnectivity.AdjSwap left.word right.word ∧ left.ledger = right.ledger

def SameComponent (left right : CompleteRun C) : Prop :=
  Relation.ReflTransGen LedgerSwap left right

inductive LedgerPath : ℕ → CompleteRun C → CompleteRun C → Prop
  | refl (run : CompleteRun C) : LedgerPath 0 run run
  | tail {count : ℕ} {first current next : CompleteRun C} :
      LedgerPath count first current → LedgerSwap current next → LedgerPath (count + 1) first next

theorem LedgerPath.component {count : ℕ} {first last : CompleteRun C}
    (path : LedgerPath count first last) : SameComponent first last := by
  induction path with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail step

def componentEdge (run : CompleteRun C) (first second : B) : Prop :=
  first ∈ C.predecessors second ∨
    (run.word.idxOf first < run.word.idxOf second ∧
      (C.RigidPair first second ∨ C.SupportHead run.ledger first second))

instance (run : CompleteRun C) : DecidableRel run.componentEdge := fun _ _ =>
  inferInstanceAs (Decidable (_ ∨ _))

theorem respects_componentEdge (run : CompleteRun C) :
    HistoryFibers.Respects run.componentEdge run.word := by
  intro first second edge
  rcases edge with physical | diagnostic
  · exact Nat.le_of_lt (run.before (Relation.TransGen.single physical))
  · exact Nat.le_of_lt diagnostic.1

theorem componentEdge_irrefl (run : CompleteRun C) (event : B) :
    ¬run.componentEdge event event := by
  rintro (physical | diagnostic)
  · exact Nat.lt_irrefl _ (run.before (Relation.TransGen.single physical))
  · exact Nat.lt_irrefl _ diagnostic.1

theorem componentOrder_antisymmetric (run : CompleteRun C) :
    ∀ first second, Relation.ReflTransGen run.componentEdge first second →
      Relation.ReflTransGen run.componentEdge second first → first = second :=
  HistoryFibers.closure_antisymmetric run.componentEdge run.word run.support run.respects_componentEdge

@[reducible] def componentOrder (run : CompleteRun C) : PartialOrder B where
  le := Relation.ReflTransGen run.componentEdge
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ := Relation.ReflTransGen.trans
  le_antisymm := run.componentOrder_antisymmetric

private theorem event_offer_delta (run : CompleteRun C) (opportunity : Opportunity C) (event : B) :
    Fact.offer opportunity (some event) ∈ run.ledger ↔
      Fact.offer opportunity (some event) ∈ C.delta (run.done (run.word.idxOf event)) event := by
  rw [run.ledger_event_offer, C.mem_delta_offer]
  simp [run.done_at_event]

private theorem output_head_barrier (run : CompleteRun C) {first earlier : B} {i : I}
    (first_kind : C.OutputActivation first) (earlier_kind : C.OutputActivation earlier)
    (before : run.word.idxOf earlier < run.word.idxOf first)
    (offered : Fact.offer (.site (.inr i)) (some first) ∈ run.ledger)
    (channel : ∀ o i, C.outputSubject o = C.inputSubject i) :
    ∃ consumer, C.RigidPair earlier consumer ∧ C.RigidPair consumer first ∧
      run.word.idxOf earlier < run.word.idxOf consumer ∧
      run.word.idxOf consumer < run.word.idxOf first := by
  have fresh : first ∉ run.done (run.word.idxOf first) := by rw [run.mem_done]; exact Nat.lt_irrefl _
  have local_offer := (run.event_offer_delta _ _).mp offered
  have no_outputs := (C.output_activation_offer (run.replay_accumulated _) fresh first_kind channel _ _).mp local_offer |>.2.2
  obtain ⟨o, birth⟩ := earlier_kind.2.1
  have born : Configuration.born (run.done (run.word.idxOf first)) (C.outputBirth o) := by
    simpa [Configuration.born, birth, run.mem_done] using before
  have consumed : ∃ consumer ∈ run.done (run.word.idxOf first), C.ConsumesEndpoint consumer (.inl o) := by
    by_contra absent
    apply no_outputs
    refine ⟨o, born, ?_⟩
    intro consumer member used
    exact absent ⟨consumer, member, used⟩
  obtain ⟨consumer, member, used⟩ := consumed
  have communication : C.selected consumer ≠ none := by
    intro silent
    simp [Configuration.ConsumesEndpoint, silent] at used
  have birth_before := run.before (C.consumed_birth_precedes (e := .inl o) birth used)
  have consumed_before := (run.mem_done _ _).mp member
  exact ⟨consumer, rigid_communication (output_not_neutral earlier_kind) communication,
    rigid_symm (rigid_communication (output_not_neutral first_kind) communication),
    birth_before, consumed_before⟩

private theorem input_head_barrier (run : CompleteRun C) {first earlier : B} {o : O}
    (first_kind : C.InputActivation first) (earlier_kind : C.InputActivation earlier)
    (before : run.word.idxOf earlier < run.word.idxOf first)
    (offered : Fact.offer (.site (.inl o)) (some first) ∈ run.ledger)
    (channel : ∀ o i, C.outputSubject o = C.inputSubject i) :
    ∃ consumer, C.RigidPair earlier consumer ∧ C.RigidPair consumer first ∧
      run.word.idxOf earlier < run.word.idxOf consumer ∧
      run.word.idxOf consumer < run.word.idxOf first := by
  have fresh : first ∉ run.done (run.word.idxOf first) := by rw [run.mem_done]; exact Nat.lt_irrefl _
  have local_offer := (run.event_offer_delta _ _).mp offered
  have no_inputs := (C.input_activation_offer (run.replay_accumulated _) fresh first_kind channel _ _).mp local_offer |>.2.2
  obtain ⟨i, birth⟩ := earlier_kind.2.1
  have born : Configuration.born (run.done (run.word.idxOf first)) (C.inputBirth i) := by
    simpa [Configuration.born, birth, run.mem_done] using before
  have consumed : ∃ consumer ∈ run.done (run.word.idxOf first), C.ConsumesEndpoint consumer (.inr i) := by
    by_contra absent
    apply no_inputs
    refine ⟨i, born, ?_⟩
    intro consumer member used
    exact absent ⟨consumer, member, used⟩
  obtain ⟨consumer, member, used⟩ := consumed
  have communication : C.selected consumer ≠ none := by
    intro silent
    simp [Configuration.ConsumesEndpoint, silent] at used
  have birth_before := run.before (C.consumed_birth_precedes (e := .inr i) birth used)
  have consumed_before := (run.mem_done _ _).mp member
  exact ⟨consumer, rigid_communication (input_not_neutral earlier_kind) communication,
    rigid_symm (rigid_communication (input_not_neutral first_kind) communication),
    birth_before, consumed_before⟩

theorem support_head_barrier (run : CompleteRun C) {first earlier : B}
    (head : C.SupportHead run.ledger first earlier)
    (before : run.word.idxOf earlier < run.word.idxOf first)
    (channel : ∀ o i, C.outputSubject o = C.inputSubject i) :
    ∃ consumer, C.RigidPair earlier consumer ∧ C.RigidPair consumer first ∧
      run.word.idxOf earlier < run.word.idxOf consumer ∧
      run.word.idxOf consumer < run.word.idxOf first := by
  rcases head with ⟨first_kind, earlier_kind, i, offered⟩ | ⟨first_kind, earlier_kind, o, offered⟩
  · exact run.output_head_barrier first_kind earlier_kind before offered channel
  · exact run.input_head_barrier first_kind earlier_kind before offered channel

private theorem support_head_comparable (run : CompleteRun C) {first second : B}
    (distinct : first ≠ second) (head : C.SupportHead run.ledger first second)
    (channel : ∀ o i, C.outputSubject o = C.inputSubject i) :
    Relation.ReflTransGen run.componentEdge first second ∨
      Relation.ReflTransGen run.componentEdge second first := by
  by_cases forward : run.word.idxOf first < run.word.idxOf second
  · exact Or.inl (.single (Or.inr ⟨forward, Or.inr head⟩))
  · have different := CanonicalWords.idxOf_ne_of_ne (run.support first) (run.support second) distinct
    have backward : run.word.idxOf second < run.word.idxOf first := by omega
    obtain ⟨consumer, rigid_before, rigid_after, before, after⟩ := run.support_head_barrier head backward channel
    have before_edge : run.componentEdge second consumer := Or.inr ⟨before, Or.inl rigid_before⟩
    have after_edge : run.componentEdge consumer first := Or.inr ⟨after, Or.inl rigid_after⟩
    exact Or.inr ((Relation.ReflTransGen.single before_edge).trans (.single after_edge))

private theorem rigid_pair_comparable (run : CompleteRun C) {first second : B}
    (distinct : first ≠ second) (rigid : C.RigidPair first second) :
    run.componentEdge first second ∨ run.componentEdge second first := by
  have different := CanonicalWords.idxOf_ne_of_ne (run.support first) (run.support second) distinct
  by_cases before : run.word.idxOf first < run.word.idxOf second
  · exact Or.inl (Or.inr ⟨before, Or.inl rigid⟩)
  · exact Or.inr (Or.inr ⟨by omega, Or.inl (rigid_symm rigid)⟩)

private theorem offer_at_prefix (run : CompleteRun C) {pre post : List B} {event : B}
    (word : run.word = pre ++ event :: post) (fresh : event ∉ pre) (opportunity : Opportunity C) :
    Fact.offer opportunity (some event) ∈ run.ledger ↔
      Fact.offer opportunity (some event) ∈ C.delta pre.toFinset event := by
  rw [run.event_offer_delta]
  have cut : run.done (run.word.idxOf event) = pre.toFinset := by
    simp [done, word, List.idxOf_append, fresh]
  rw [cut]

omit [DecidableEq O] [DecidableEq I] [DecidableEq Name] in
private theorem no_rigid_commutation {done : Finset B} {first second : B}
    (rule : C.SingleChannelExchangeRule done first second) : ¬C.RigidPair first second := by
  unfold Configuration.SingleChannelExchangeRule at rule
  unfold Configuration.RigidPair
  tauto

private theorem support_head_prevents_exchange (run : CompleteRun C)
    {pre post : List B} {first second : B} {ledger : Ledger C}
    (word : run.word = pre ++ first :: second :: post)
    (before : C.replay pre C.initial = some (pre.toFinset, ledger))
    (fresh : first ∉ pre.toFinset) (head : C.SupportHead run.ledger first second)
    (channel : ∀ o i, C.outputSubject o = C.inputSubject i) :
    ¬C.SingleChannelExchangeRule pre.toFinset first second := by
  have absent : first ∉ pre := fun member => fresh (List.mem_toFinset.mpr member)
  intro rule
  rcases head with ⟨first_kind, second_kind, i, offered⟩ | ⟨first_kind, second_kind, o, offered⟩
  · have local_offer := (run.offer_at_prefix word absent _).mp offered
    have no_support := (C.output_activation_offer before fresh first_kind channel _ _).mp local_offer |>.2
    rcases rule with neutral | neutral | output | input
    · exact output_not_neutral first_kind neutral
    · exact output_not_neutral second_kind neutral
    · rcases output.2.2 with present | no_inputs
      · exact no_support.2 present
      · exact no_inputs ⟨i, no_support.1⟩
    · obtain ⟨p, birth⟩ := first_kind.2.1
      exact input.1.2.2 p birth
  · have local_offer := (run.offer_at_prefix word absent _).mp offered
    have no_support := (C.input_activation_offer before fresh first_kind channel _ _).mp local_offer |>.2
    rcases rule with neutral | neutral | output | input
    · exact input_not_neutral first_kind neutral
    · exact input_not_neutral second_kind neutral
    · obtain ⟨i, birth⟩ := first_kind.2.1
      exact output.1.2.2 i birth
    · rcases input.2.2 with present | no_outputs
      · exact no_support.2 present
      · exact no_outputs ⟨o, no_support.1⟩

private theorem respects_after_ledgerSwap (anchor current next : CompleteRun C)
    (channel : ∀ o i, C.outputSubject o = C.inputSubject i)
    (same : current.ledger = anchor.ledger)
    (order : HistoryFibers.Respects anchor.componentEdge current.word)
    (swap : LedgerSwap current next) : HistoryFibers.Respects anchor.componentEdge next.word := by
  obtain ⟨pre, a, b, post, ledger, current_word, next_word, before, distinct,
      enabled_a, enabled_b, _, _, _⟩ := C.replay_swap_diamond swap.1 current.legal next.legal
  have fresh_a : a ∉ pre := fun member => enabled_a.1 (List.mem_toFinset.mpr member)
  have fresh_b : b ∉ pre := fun member => enabled_b.1 (List.mem_toFinset.mpr member)
  have left_replay := current.replay_ledger
  have right_replay := next.replay_ledger
  rw [current_word] at left_replay
  rw [next_word] at right_replay
  have criterion := (C.replay_single_channel_exchange_iff left_replay right_replay channel).mp swap.2
  rw [next_word]
  apply FiberConnectivity.respects_swap_of_not_rel anchor.componentEdge (current_word ▸ order)
  intro edge
  rcases edge with physical | ⟨_, rigid | head⟩
  · have physical_order : HistoryFibers.Respects (fun a b => a ∈ C.predecessors b) next.word :=
      fun _ _ edge => Nat.le_of_lt (next.before (Relation.TransGen.single edge))
    exact FiberConnectivity.not_rel_of_reverse_order _ fresh_a fresh_b distinct
      (next_word ▸ physical_order) physical
  · exact no_rigid_commutation criterion rigid
  · have current_head : C.SupportHead current.ledger a b := same.symm ▸ head
    exact current.support_head_prevents_exchange current_word before enabled_a.1 current_head channel criterion

theorem component_invariants (anchor other : CompleteRun C)
    (channel : ∀ o i, C.outputSubject o = C.inputSubject i)
    (path : SameComponent anchor other) :
    HistoryFibers.Respects anchor.componentEdge other.word ∧ anchor.ledger = other.ledger := by
  induction path with
  | refl => exact ⟨anchor.respects_componentEdge, rfl⟩
  | @tail current next path step ih =>
    exact ⟨respects_after_ledgerSwap anchor current next channel ih.2.symm ih.1 step,
      ih.2.trans step.2⟩

private theorem ledger_of_order_swap (anchor left right : CompleteRun C)
    (channel : ∀ o i, C.outputSubject o = C.inputSubject i)
    (same : left.ledger = anchor.ledger)
    (left_order : HistoryFibers.Respects anchor.componentEdge left.word)
    (right_order : HistoryFibers.Respects anchor.componentEdge right.word)
    (swap : FiberConnectivity.AdjSwap left.word right.word) : left.ledger = right.ledger := by
  obtain ⟨pre, a, b, post, ledger, left_word, right_word, before, distinct,
      enabled_a, enabled_b, _, _, _⟩ := C.replay_swap_diamond swap left.legal right.legal
  have fresh_a : a ∉ pre := fun member => enabled_a.1 (List.mem_toFinset.mpr member)
  have fresh_b : b ∉ pre := fun member => enabled_b.1 (List.mem_toFinset.mpr member)
  have incomparable := FiberConnectivity.not_comparable_at_swap anchor.componentEdge fresh_a fresh_b distinct
    (left_word ▸ left_order) (right_word ▸ right_order)
  have not_rigid : ¬C.RigidPair a b := by
    intro rigid
    rcases anchor.rigid_pair_comparable distinct rigid with forward | backward
    · exact incomparable (Or.inl (.single forward))
    · exact incomparable (Or.inr (.single backward))
  have not_head : ¬C.SupportHead anchor.ledger a b := fun head =>
    incomparable (anchor.support_head_comparable distinct head channel)
  have left_replay := left.replay_ledger
  have right_replay := right.replay_ledger
  rw [left_word] at left_replay
  rw [right_word] at right_replay
  apply (C.replay_single_channel_exchange_iff left_replay right_replay channel).mpr
  by_cases neutral_a : C.Neutral a
  · exact Or.inl neutral_a
  by_cases neutral_b : C.Neutral b
  · exact Or.inr (Or.inl neutral_b)
  have kinds : (C.OutputActivation a ∧ C.OutputActivation b) ∨
      (C.InputActivation a ∧ C.InputActivation b) := by
    unfold Configuration.RigidPair at not_rigid
    tauto
  rcases kinds with ⟨kind_a, kind_b⟩ | ⟨kind_a, kind_b⟩
  · right; right; left
    refine ⟨kind_a, kind_b, ?_⟩
    by_contra guard
    have no_outputs : ¬∃ o, C.activeOutput pre.toFinset o := fun yes => guard (Or.inl yes)
    obtain ⟨i, active⟩ : ∃ i, C.activeInput pre.toFinset i := by
      by_contra absent
      exact guard (Or.inr absent)
    have offered := (C.output_activation_offer before enabled_a.1 kind_a channel (.site (.inr i)) (some a)).mpr
      ⟨rfl, active, no_outputs⟩
    have recorded := (left.offer_at_prefix left_word fresh_a _).mpr offered
    rw [same] at recorded
    exact not_head (Or.inl ⟨kind_a, kind_b, i, recorded⟩)
  · right; right; right
    refine ⟨kind_a, kind_b, ?_⟩
    by_contra guard
    have no_inputs : ¬∃ i, C.activeInput pre.toFinset i := fun yes => guard (Or.inl yes)
    obtain ⟨o, active⟩ : ∃ o, C.activeOutput pre.toFinset o := by
      by_contra absent
      exact guard (Or.inr absent)
    have offered := (C.input_activation_offer before enabled_a.1 kind_a channel (.site (.inl o)) (some a)).mpr
      ⟨rfl, active, no_inputs⟩
    have recorded := (left.offer_at_prefix left_word fresh_a _).mpr offered
    rw [same] at recorded
    exact not_head (Or.inr ⟨kind_a, kind_b, o, recorded⟩)

private def of_order (anchor : CompleteRun C) (word : List B) (unique : word.Nodup)
    (support : ∀ b, b ∈ word) (order : HistoryFibers.Respects anchor.componentEdge word) : CompleteRun C where
  word := word
  support := support
  legal := (C.complete_replay_iff_respects (C.physicalBefore_irrefl anchor.word anchor.support anchor.legal)
    word support).mpr ⟨unique, fun a b physical => order a b (Or.inl physical)⟩

private theorem word_ext {left right : CompleteRun C} (word : left.word = right.word) : left = right := by
  cases left
  cases right
  cases word
  rfl

variable [Fintype B]

private theorem component_of_order_path (anchor : CompleteRun C)
    (channel : ∀ o i, C.outputSubject o = C.inputSubject i) {count : ℕ} {start word : List B}
    (path : FiberConnectivity.Path (CanonicalWords.linext anchor.componentEdge Finset.univ)
      count start word)
    (initial : ∃ first : CompleteRun C, first.word = start ∧ LedgerPath 0 anchor first) :
    ∃ reached : CompleteRun C, reached.word = word ∧ LedgerPath count anchor reached := by
  induction path with
  | refl => exact initial
  | tail _ step ih =>
    obtain ⟨current, current_word, component⟩ := ih initial
    have support b := step.1.perm.mem_iff.mp (current_word ▸ current.support b)
    have ordered := (HistoryFibers.basic_iff_respects anchor.componentEdge _ support).mp step.2
    let next := of_order anchor _ ordered.1 support ordered.2
    have invariants := anchor.component_invariants current channel component.component
    have swapped : FiberConnectivity.AdjSwap current.word next.word := by
      rw [current_word]
      exact step.1
    have same := ledger_of_order_swap anchor current next channel invariants.2.symm invariants.1 ordered.2 swapped
    exact ⟨next, rfl, component.tail ⟨swapped, same⟩⟩

private theorem order_path (anchor other : CompleteRun C)
    (order : HistoryFibers.Respects anchor.componentEdge other.word) :
    ∃ count, FiberConnectivity.Path (CanonicalWords.linext anchor.componentEdge Finset.univ)
      count anchor.word other.word ∧ count ≤ anchor.word.length.choose 2 := by
  apply FiberConnectivity.connected _ other.word anchor.word
  · exact (HistoryFibers.basic_iff_respects _ _ anchor.support).mpr ⟨anchor.unique, anchor.respects_componentEdge⟩
  · exact (HistoryFibers.basic_iff_respects _ _ other.support).mpr ⟨other.unique, order⟩
  · ext event
    simp [anchor.support, other.support]

theorem component_iff_respects (anchor other : CompleteRun C)
    (channel : ∀ o i, C.outputSubject o = C.inputSubject i) :
    SameComponent anchor other ↔ HistoryFibers.Respects anchor.componentEdge other.word := by
  constructor
  · exact fun path => (anchor.component_invariants other channel path).1
  · intro order
    obtain ⟨count, path, _⟩ := anchor.order_path other order
    obtain ⟨reached, word, component⟩ := anchor.component_of_order_path channel path ⟨anchor, rfl, .refl anchor⟩
    exact word_ext word ▸ component.component

theorem component_bounded_path (anchor other : CompleteRun C)
    (channel : ∀ o i, C.outputSubject o = C.inputSubject i) (component : SameComponent anchor other) :
    ∃ count, LedgerPath count anchor other ∧ count ≤ anchor.word.length.choose 2 := by
  obtain ⟨count, path, bound⟩ :=
    anchor.order_path other ((anchor.component_iff_respects other channel).mp component)
  obtain ⟨reached, word, ledger_path⟩ :=
    anchor.component_of_order_path channel path ⟨anchor, rfl, .refl anchor⟩
  exact ⟨count, word_ext word ▸ ledger_path, bound⟩

theorem component_ledger (anchor other : CompleteRun C)
    (channel : ∀ o i, C.outputSubject o = C.inputSubject i)
    (order : HistoryFibers.Respects anchor.componentEdge other.word) : anchor.ledger = other.ledger :=
  (anchor.component_invariants other channel ((anchor.component_iff_respects other channel).mpr order)).2

def componentWords (anchor : CompleteRun C) : Set (List B) :=
  {word | ∃ other : CompleteRun C, SameComponent anchor other ∧ other.word = word}

theorem componentWords_iff (anchor : CompleteRun C)
    (channel : ∀ o i, C.outputSubject o = C.inputSubject i) (word : List B) :
    word ∈ anchor.componentWords ↔ word.Nodup ∧ (∀ event, event ∈ word) ∧
      HistoryFibers.Respects anchor.componentEdge word := by
  constructor
  · rintro ⟨other, component, rfl⟩
    exact ⟨other.unique, other.support, (anchor.component_iff_respects other channel).mp component⟩
  · rintro ⟨unique, support, order⟩
    let other := of_order anchor word unique support order
    exact ⟨other, (anchor.component_iff_respects other channel).mpr order, rfl⟩

theorem component_path_member (anchor : CompleteRun C)
    (channel : ∀ o i, C.outputSubject o = C.inputSubject i) {count : ℕ} {word : List B}
    (path : FiberConnectivity.Path (CanonicalWords.linext anchor.componentEdge Finset.univ)
      count anchor.word word) : word ∈ anchor.componentWords := by
  obtain ⟨reached, same, component⟩ := anchor.component_of_order_path channel path ⟨anchor, rfl, .refl anchor⟩
  exact ⟨reached, component.component, same⟩

theorem component_common_order (anchor : CompleteRun C)
    (channel : ∀ o i, C.outputSubject o = C.inputSubject i) (first second : B) :
    HistoryFibers.CommonOrder anchor.componentWords first second ↔ anchor.componentOrder.le first second := by
  have words : anchor.componentWords =
      {word | word.Nodup ∧ (∀ event, event ∈ word) ∧ HistoryFibers.Respects anchor.componentEdge word} := by
    ext word
    exact anchor.componentWords_iff channel word
  rw [words]
  exact HistoryFibers.commonOrder_iff_closure anchor.componentEdge anchor.componentOrder_antisymmetric first second

end CompleteRun
end MinervaOrder.CommunicationHistory

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.respects_componentEdge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.respects_componentEdge

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.componentEdge_irrefl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.componentEdge_irrefl

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.componentOrder_antisymmetric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.componentOrder_antisymmetric

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.component_invariants' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.component_invariants

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.component_iff_respects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.component_iff_respects

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.component_bounded_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.component_bounded_path

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.component_ledger' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.component_ledger

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.componentWords_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.componentWords_iff

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.component_common_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.component_common_order

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.componentOrder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.componentOrder

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.component_path_member' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.component_path_member

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.LedgerPath.component' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.LedgerPath.component

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.support_head_barrier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.support_head_barrier
