import MinervaOrder.OccurrenceHistory

/-!
# Equal ledgers need not be connected by adjacent swaps

Two inhibit/repair episodes can be exchanged as blocks. Their full
ledger is unchanged, but no adjacent swap of the first word preserves it.
Even endpoint-preserving adjacent swaps therefore fail to generate this kernel.
-/

namespace MinervaOrder.OccurrenceHistory.CoherenceExamples

open SignedEnvelope Spine

def doubleRepair : Context ![1, 2, 2] :=
  ⟨0, fun s => ⟨![if s.1 1 ≠ 1 ∧ s.1 2 ≠ 1 then 1 else s.1 0, 2, 2], by
    intro i
    fin_cases i <;> simp
    split
    · exact le_rfl
    · exact s.2 0⟩, ⟨![0, 0, 0], by decide⟩⟩

def X : Increment doubleRepair := ⟨0, 1, by decide⟩
def Y₁ : Increment doubleRepair := ⟨1, 1, by decide⟩
def Y₂ : Increment doubleRepair := ⟨1, 2, by decide⟩
def Z₁ : Increment doubleRepair := ⟨2, 1, by decide⟩
def Z₂ : Increment doubleRepair := ⟨2, 2, by decide⟩

def leftWord : List (Increment doubleRepair) := [Y₁, Y₂, Z₁, Z₂, X]
def rightWord : List (Increment doubleRepair) := [Z₁, Z₂, Y₁, Y₂, X]

def endpoint : State doubleRepair × Ledger doubleRepair :=
  (⟨⟨![1, 2, 2], by decide⟩, by decide⟩,
    initialLedger doubleRepair ∪
      {.offer Y₂ (some Y₁), .offer Z₂ (some Z₁),
       .lost X Y₁, .offer X (some Y₂), .lost X Z₁, .offer X (some Z₂)})

theorem two_repair_orders :
    replay doubleRepair leftWord (initial doubleRepair) = some endpoint ∧
    replay doubleRepair rightWord (initial doubleRepair) = some endpoint := by
  constructor <;> decide

def adjacentSwaps {α : Type*} : List α → List (List α)
  | [] => []
  | [_] => []
  | a :: b :: rest => (b :: a :: rest) :: (adjacentSwaps (b :: rest)).map (List.cons a)

theorem no_equal_adjacent_replay :
    ∀ w ∈ adjacentSwaps leftWord,
      replay doubleRepair w (initial doubleRepair) ≠ some endpoint := by
  simp only [leftWord, adjacentSwaps, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- This permits more swaps than the prior-ledger-independent square predicate. -/
def SelectedSwap (w v : List (Increment doubleRepair)) : Prop :=
  v ∈ adjacentSwaps w ∧ ∃ q,
    replay doubleRepair w (initial doubleRepair) = some q ∧
    replay doubleRepair v (initial doubleRepair) = some q

theorem no_first_selected_swap (w : List (Increment doubleRepair)) :
    ¬SelectedSwap leftWord w := by
  rintro ⟨hw, q, hleft, hright⟩
  have hq : endpoint = q := Option.some.inj (two_repair_orders.1.symm.trans hleft)
  exact no_equal_adjacent_replay w hw (hq ▸ hright)

theorem equal_histories_not_swap_connected :
    replay doubleRepair leftWord (initial doubleRepair) =
      replay doubleRepair rightWord (initial doubleRepair) ∧
    ¬Relation.ReflTransGen SelectedSwap leftWord rightWord := by
  refine ⟨two_repair_orders.1.trans two_repair_orders.2.symm, ?_⟩
  intro h
  have stop : ∀ w, Relation.ReflTransGen SelectedSwap leftWord w → w = leftWord := by
    intro w hw
    induction hw with
    | refl => rfl
    | tail _ hs ih => exact False.elim (no_first_selected_swap _ (ih ▸ hs))
  exact (by decide : rightWord ≠ leftWord) (stop rightWord h)

private theorem swapped_mem {α : Type*} (pre post : List α) (a b : α) :
    pre ++ b :: a :: post ∈ adjacentSwaps (pre ++ a :: b :: post) := by
  induction pre with
  | nil => simp [adjacentSwaps]
  | cons c pre ih =>
    cases pre with
    | nil => simp [adjacentSwaps]
    | cons d pre =>
      apply List.mem_cons_of_mem
      exact List.mem_map.mpr ⟨_, ih, rfl⟩

private theorem replay_append (v w : List (Increment doubleRepair))
    (p : State doubleRepair × Ledger doubleRepair) :
    replay doubleRepair (v ++ w) p = (replay doubleRepair v p).bind (replay doubleRepair w) := by
  induction v generalizing p with
  | nil => rfl
  | cons e v ih =>
    by_cases he : Available doubleRepair p.1 e
    · simp only [List.cons_append, replay, if_pos he, ih]
    · simp only [List.cons_append, replay, if_neg he, Option.bind_none]

def SafeExchange (w v : List (Increment doubleRepair)) : Prop :=
  ∃ pre post s L sa sb t a b,
    replay doubleRepair pre (initial doubleRepair) = some (s, L) ∧
    SafeSquare doubleRepair s sa sb t a b ∧
    w = pre ++ a :: b :: post ∧ v = pre ++ b :: a :: post ∧
    ∃ q, replay doubleRepair w (initial doubleRepair) = some q

theorem safe_exchange_selected {w v : List (Increment doubleRepair)}
    (h : SafeExchange w v) : SelectedSwap w v := by
  obtain ⟨pre, post, s, L, sa, sb, t, a, b, hpre, hs, rfl, rfl, q, hq⟩ := h
  refine ⟨swapped_mem pre post a b, q, hq, ?_⟩
  obtain ⟨hab, hba⟩ := safe_square_paths hs L
  have hab' := (replay_iff _ _ _).mpr hab
  have hba' := (replay_iff _ _ _).mpr hba
  have heq : replay doubleRepair (pre ++ a :: b :: post) (initial doubleRepair) =
      replay doubleRepair (pre ++ b :: a :: post) (initial doubleRepair) := by
    rw [replay_append, replay_append, hpre]
    change replay doubleRepair ([a, b] ++ post) (s, L) =
      replay doubleRepair ([b, a] ++ post) (s, L)
    rw [replay_append, replay_append, hab', hba']
  exact heq.symm.trans hq

private instance : Std.Symm SafeExchange where
  symm w v h := by
    obtain ⟨pre, post, s, L, sa, sb, t, a, b, hpre, hs, hw, hv, q, hq⟩ := h
    have hex : SafeExchange w v := ⟨pre, post, s, L, sa, sb, t, a, b,
      hpre, hs, hw, hv, q, hq⟩
    obtain ⟨_, r, _, hr⟩ := safe_exchange_selected hex
    refine ⟨pre, post, s, L, sb, sa, t, b, a, hpre, ?_, hv, hw, r, hr⟩
    exact ⟨Ne.symm hs.1, hs.2.2.1, hs.2.1, hs.2.2.2.2.1,
      hs.2.2.2.1, hs.2.2.2.2.2.symm⟩

theorem safe_squares_incomplete : ¬Relation.EqvGen SafeExchange leftWord rightWord := by
  intro h
  have direct : ∀ {w v}, Relation.EqvGen SafeExchange w v →
      Relation.ReflTransGen SafeExchange w v := by
    intro w v hw
    induction hw with
    | rel _ _ hs => exact .single hs
    | refl => exact .refl
    | symm _ _ _ ih => exact symm ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have lift : ∀ {w v}, Relation.ReflTransGen SafeExchange w v →
      Relation.ReflTransGen SelectedSwap w v := by
    intro w v hw
    induction hw with
    | refl => exact .refl
    | tail _ hs ih => exact ih.tail (safe_exchange_selected hs)
  exact equal_histories_not_swap_connected.2 (lift (direct h))

end MinervaOrder.OccurrenceHistory.CoherenceExamples

/-- info: 'MinervaOrder.OccurrenceHistory.CoherenceExamples.two_repair_orders' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.CoherenceExamples.two_repair_orders

/-- info: 'MinervaOrder.OccurrenceHistory.CoherenceExamples.no_equal_adjacent_replay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.CoherenceExamples.no_equal_adjacent_replay

/-- info: 'MinervaOrder.OccurrenceHistory.CoherenceExamples.no_first_selected_swap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.CoherenceExamples.no_first_selected_swap

/-- info: 'MinervaOrder.OccurrenceHistory.CoherenceExamples.equal_histories_not_swap_connected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.CoherenceExamples.equal_histories_not_swap_connected

/-- info: 'MinervaOrder.OccurrenceHistory.CoherenceExamples.safe_exchange_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.CoherenceExamples.safe_exchange_selected

/-- info: 'MinervaOrder.OccurrenceHistory.CoherenceExamples.safe_squares_incomplete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.CoherenceExamples.safe_squares_incomplete
