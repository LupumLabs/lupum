import Lupum.Order.CheckpointCertificate
import Lupum.Order.CheckpointFourStructure
import Lupum.Order.CheckpointFourCount
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Counting four-block roots by their endpoints

Mixed roots use one exceptional endpoint. Their two sets of endpoints
overlap precisely at the double charges. Exceptional pairs occupy a
rectangle with the distance-two by distance-two subrectangle removed.
-/

namespace Lupum.Order.Checkpoint

open Finset
open scoped Classical

variable {α : Type} {O : α → Prop} {R : α → α → Prop} {p q : α → ℕ}

private theorem pack {S T U : Finset α} (hs : S ⊆ U) (ht : T ⊆ U)
    (disj : ∀ v ∈ S, v ∉ T) : S.card + T.card ≤ U.card := by
  rw [← card_union_of_disjoint (disjoint_left.mpr fun v => disj v)]
  exact card_le_card (union_subset hs ht)

private theorem twoSides (h : FourRoles O R p q) (S : Finset α) :
    (S.filter fun v => p v ≤ 2).card + (S.filter fun v => q v ≤ 2).card +
      (S.filter fun v => 2 < p v ∧ 2 < q v).card = S.card := by
  have split := card_filter_add_card_filter_not (s := S) (fun v => p v ≤ 2)
  have rest := card_filter_add_card_filter_not
    (s := S.filter fun v => ¬ p v ≤ 2) (fun v => q v ≤ 2)
  have eq : ((S.filter fun v => ¬ p v ≤ 2).filter fun v => q v ≤ 2) =
      S.filter fun v => q v ≤ 2 := by
    ext v
    simp only [mem_filter]
    have := h.gap v
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by omega⟩, h.2⟩⟩
  rw [eq, filter_filter] at rest
  simp only [not_le] at split rest
  rw [add_assoc, rest, split]

private theorem fourLabels (S : Finset α) (f : α → ℕ)
    (small : ∀ e ∈ S, f e < 4) (inj : Set.InjOn f S) :
    S.card ≤ 4 ∧ ((∀ e ∈ S, f e ≠ 2) → S.card ≤ 3) := by
  have maps : Set.MapsTo f S (range 4) := fun e he => mem_range.mpr (small e he)
  refine ⟨by simpa using card_le_card_of_injOn f maps inj, ?_⟩
  intro miss
  have maps' : Set.MapsTo f S ((range 4).erase 2) :=
    fun e he => mem_erase.mpr ⟨miss e he, maps he⟩
  have upper := card_le_card_of_injOn f maps' inj
  rw [card_erase_of_mem (by decide : 2 ∈ range 4), card_range] at upper
  exact upper

private theorem ordinaryCount (h : FourRoles O R p q) (S : Finset (α × α))
    (hs : ∀ e ∈ S, R e.1 e.2 ∧ O e.1 ∧ O e.2) :
    S.card ≤ 4 ∧ (∀ v, Double O R v → S.card ≤ 3) := by
  have start := fourLabels S (fun e => p e.1)
    (fun e he => by have := h.cost _ _ (hs e he).1; omega) (by
      intro e he f hf eq
      obtain ⟨r, a, b⟩ := hs e he
      obtain ⟨s, c, d⟩ := hs f hf
      have same := h.start _ _ _ _ r s a c eq
      rw [← same] at s
      exact Prod.ext same (h.outgoing _ _ _ r s b d))
  have finish := fourLabels S (fun e => q e.2)
    (fun e he => by have := h.cost _ _ (hs e he).1; omega) (by
      intro e he f hf eq
      obtain ⟨r, a, b⟩ := hs e he
      obtain ⟨s, c, d⟩ := hs f hf
      have same := h.finish _ _ _ _ r s b d eq
      rw [← same] at s
      exact Prod.ext (h.incoming _ _ _ r s a c) same)
  refine ⟨start.1, fun v dv => ?_⟩
  rcases h.lost v dv with miss | miss
  · exact start.2 fun e he => miss _ (hs e he).2.1
  · exact finish.2 fun e he => miss _ (hs e he).2.2

private theorem pairCount (h : FourRoles O R p q) (E : Finset α)
    (sites : ∀ v, v ∈ E ↔ ¬ O v) (S : Finset (α × α))
    (hs : ∀ e ∈ S, R e.1 e.2 ∧ ¬ O e.1 ∧ ¬ O e.2) :
    S.card + (E.filter fun v => p v = 2).card * (E.filter fun v => q v = 2).card ≤
      (E.filter fun v => p v ≤ 2).card * (E.filter fun v => q v ≤ 2).card := by
  rw [← card_product, ← card_product]
  apply pack
  · intro e he
    obtain ⟨r, a, b⟩ := hs e he
    have := h.cost _ _ r
    have := h.positive _ a
    have := h.positive _ b
    simp only [mem_product, mem_filter, sites]
    exact ⟨⟨a, by omega⟩, b, by omega⟩
  · intro e he
    simp only [mem_product, mem_filter] at he ⊢
    exact ⟨⟨he.1.1, he.1.2.le⟩, he.2.1, he.2.2.le⟩
  · intro e he bad
    simp only [mem_product, mem_filter] at bad
    have := h.cost _ _ (hs e he).1
    omega

private def Used (O : α → Prop) (R : α → α → Prop) (v : α) : Prop :=
  (∃ i, O i ∧ R i v) ∨ (∃ j, O j ∧ R v j)

private theorem mixedCount (h : FourRoles O R p q) (E : Finset α)
    (sites : ∀ v, v ∈ E ↔ ¬ O v) (S T : Finset (α × α))
    (hs : ∀ e ∈ S, R e.1 e.2 ∧ O e.1 ∧ ¬ O e.2)
    (ht : ∀ e ∈ T, R e.1 e.2 ∧ ¬ O e.1 ∧ O e.2) :
    S.card + T.card ≤ (E.filter (Used O R)).card + (E.filter (Double O R)).card := by
  let I := E.filter fun v => ∃ i, O i ∧ R i v
  let J := E.filter fun v => ∃ j, O j ∧ R v j
  have intoI : S.card ≤ I.card := by
    apply card_le_card_of_injOn Prod.snd
    · intro e he
      obtain ⟨r, a, b⟩ := hs e he
      exact mem_filter.mpr ⟨(sites _).mpr b, e.1, a, r⟩
    · rintro ⟨i, v⟩ hi ⟨u, w⟩ hu (eq : v = w)
      subst w
      exact Prod.ext (h.incoming _ _ _ (hs _ hi).1 (hs _ hu).1
        (hs _ hi).2.1 (hs _ hu).2.1) rfl
  have intoJ : T.card ≤ J.card := by
    apply card_le_card_of_injOn Prod.fst
    · intro e he
      obtain ⟨r, a, b⟩ := ht e he
      exact mem_filter.mpr ⟨(sites _).mpr a, e.2, b, r⟩
    · rintro ⟨v, i⟩ hi ⟨w, j⟩ hj (eq : v = w)
      subst w
      exact Prod.ext rfl (h.outgoing _ _ _ (ht _ hi).1 (ht _ hj).1
        (ht _ hi).2.2 (ht _ hj).2.2)
  refine (Nat.add_le_add intoI intoJ).trans ?_
  rw [← card_union_add_card_inter]
  apply Nat.add_le_add <;> apply card_le_card <;> intro v hv
  · simpa only [I, J, mem_union, mem_filter, Used, ← and_or_left] using hv
  · simp only [I, J, mem_inter, mem_filter, sites, Double] at hv ⊢
    exact ⟨hv.1.1, hv.1.1, hv.1.2, hv.2.2⟩

private theorem doubleLower (h : FourRoles O R p q) {v : α} (dv : Double O R v) :
    2 ≤ p v ∧ 2 ≤ q v := by
  obtain ⟨_, ⟨i, _, ri⟩, j, _, rj⟩ := dv
  have := h.gap v
  have := h.cost _ _ ri
  have := h.cost _ _ rj
  omega

private theorem skipLeft (h : FourRoles O R p q) {v : α} (dv : Double O R v)
    (pv : p v = 2) (none : ∀ u, ¬ O u → q u ≠ 2) {w : α}
    (ew : ¬ O w) (qw : q w ≤ 2) : ¬ Used O R w := by
  rintro (⟨i, oi, ri⟩ | ⟨j, _, rj⟩)
  · exact h.left v dv pv none w ew qw i oi ri
  · have := h.gap w
    have := h.cost _ _ rj
    have := none w ew
    omega

private theorem skipRight (h : FourRoles O R p q) {v : α} (dv : Double O R v)
    (qv : q v = 2) (none : ∀ u, ¬ O u → p u ≠ 2) {w : α}
    (ew : ¬ O w) (pw : p w ≤ 2) : ¬ Used O R w := by
  rintro (⟨i, _, ri⟩ | ⟨j, oj, rj⟩)
  · have := h.gap w
    have := h.cost _ _ ri
    have := none w ew
    omega
  · exact h.right v dv qv none w ew pw j oj rj

private theorem splitRoots (S : Finset (α × α)) (O : α → Prop) :
    S.card = (S.filter fun e => O e.1 ∧ O e.2).card +
      ((S.filter fun e => O e.1 ∧ ¬ O e.2).card +
       (S.filter fun e => ¬ O e.1 ∧ O e.2).card) +
      (S.filter fun e => ¬ O e.1 ∧ ¬ O e.2).card := by
  have first := card_filter_add_card_filter_not (s := S) (fun e => O e.1)
  have ord := card_filter_add_card_filter_not
    (s := S.filter fun e => O e.1) (fun e => O e.2)
  have exc := card_filter_add_card_filter_not
    (s := S.filter fun e => ¬ O e.1) (fun e => O e.2)
  simp only [filter_filter] at ord exc
  omega

/-- The number of roots is bounded in terms of the exceptional sites alone. -/
theorem FourRoles.bound [Fintype α] (h : FourRoles O R p q) :
    Nat.card {e : α × α // R e.1 e.2} ≤
      4 + Nat.card {v // ¬ O v} + (Nat.card {v // ¬ O v}) ^ 2 / 4 := by
  let E := univ.filter fun v => ¬ O v
  let D := E.filter (Double O R)
  let U := E.filter (Used O R)
  let S := univ.filter fun e : α × α => R e.1 e.2
  let L := E.filter fun v => p v ≤ 2
  let F := E.filter fun v => q v ≤ 2
  let A := E.filter fun v => p v = 2
  let C := E.filter fun v => q v = 2
  let X := D.filter fun v => p v ≤ 2
  let Y := D.filter fun v => q v ≤ 2
  have sites : ∀ v, v ∈ E ↔ ¬ O v := by simp [E]
  have roots : ∀ e, e ∈ S ↔ R e.1 e.2 := by simp [S]
  have subX : X ⊆ A := by
    intro v hv
    obtain ⟨hd, hp⟩ := mem_filter.mp hv
    obtain ⟨he, dv⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨he, le_antisymm hp (doubleLower h dv).1⟩
  have subY : Y ⊆ C := by
    intro v hv
    obtain ⟨hd, hq⟩ := mem_filter.mp hv
    obtain ⟨he, dv⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨he, le_antisymm hq (doubleLower h dv).2⟩
  have subA : A ⊆ L := fun _ hv =>
    mem_filter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.le⟩
  have subC : C ⊆ F := fun _ hv =>
    mem_filter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.le⟩
  have subD : D ⊆ E := filter_subset _ _
  have subU : U ⊆ E := filter_subset _ _
  have ord := ordinaryCount h (S.filter fun e => O e.1 ∧ O e.2)
    (by simp only [mem_filter, roots, imp_self, implies_true])
  have mixed := mixedCount h E sites
    (S.filter fun e => O e.1 ∧ ¬ O e.2) (S.filter fun e => ¬ O e.1 ∧ O e.2)
    (by simp only [mem_filter, roots, imp_self, implies_true])
    (by simp only [mem_filter, roots, imp_self, implies_true])
  have cross := pairCount h E sites (S.filter fun e => ¬ O e.1 ∧ ¬ O e.2)
    (by simp only [mem_filter, roots, imp_self, implies_true])
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  change S.card ≤ 4 + E.card + E.card ^ 2 / 4
  rw [splitRoots S O, ← twoSides h E]
  refine four_count (card_le_card subA) (card_le_card subC) (card_le_card subX)
    (card_le_card subY) (w := (D.filter fun v => 2 < p v ∧ 2 < q v).card)
    (card_le_card (filter_subset_filter _ subD)) ord.1 ?_ cross ?_ ?_ ?_
  · rw [twoSides h D]
    intro hd
    obtain ⟨v, hv⟩ := card_pos.mp hd
    exact ord.2 v (mem_filter.mp hv).2
  · rw [twoSides h E, twoSides h D]
    exact mixed.trans (Nat.add_le_add_right (card_le_card subU) _)
  · rw [twoSides h E, twoSides h D]
    intro hx hc
    obtain ⟨v, hv⟩ := card_pos.mp hx
    have none : ∀ u, ¬ O u → q u ≠ 2 := by
      intro u eu qu
      have hu : u ∈ C := mem_filter.mpr ⟨(sites u).mpr eu, qu⟩
      exact (card_pos.mpr ⟨u, hu⟩).ne' hc
    have save : U.card + F.card ≤ E.card := by
      refine pack subU (filter_subset _ _) ?_
      intro w hu hw
      obtain ⟨ew, qw⟩ := mem_filter.mp hw
      exact skipLeft h (mem_filter.mp (mem_filter.mp hv).1).2
        (mem_filter.mp (subX hv)).2 none ((sites w).mp ew) qw (mem_filter.mp hu).2
    exact (Nat.add_le_add_right mixed _).trans (by rw [add_right_comm]; exact Nat.add_le_add_right save _)
  · rw [twoSides h E, twoSides h D]
    intro hy ha
    obtain ⟨v, hv⟩ := card_pos.mp hy
    have none : ∀ u, ¬ O u → p u ≠ 2 := by
      intro u eu pu
      have hu : u ∈ A := mem_filter.mpr ⟨(sites u).mpr eu, pu⟩
      exact (card_pos.mpr ⟨u, hu⟩).ne' ha
    have save : U.card + L.card ≤ E.card := by
      refine pack subU (filter_subset _ _) ?_
      intro w hu hw
      obtain ⟨ew, pw⟩ := mem_filter.mp hw
      exact skipRight h (mem_filter.mp (mem_filter.mp hv).1).2
        (mem_filter.mp (subY hv)).2 none ((sites w).mp ew) pw (mem_filter.mp hu).2
    exact (Nat.add_le_add_right mixed _).trans (by rw [add_right_comm]; exact Nat.add_le_add_right save _)

/-- Any refusal on a finite chain with ordinary terminals admits a
certificate of this size, allowing all cuts to change after projection. -/
theorem four_certificate [Fintype α] [LinearOrder α] [BoundedOrder α]
    {ι : Type} {F : ι → α → α → Prop} {S : Finset ι} {h : ℕ}
    (bot : O ⊥) (top : O ⊤) (exceptions : Nat.card {v // ¬ O v} ≤ h)
    (legal : ∀ a ∈ S, Legal O (F a)) (noPlan : Refuses (joint F S) ⊥ ⊤ 4) :
    ∃ T ⊆ S, Refuses (joint F T) ⊥ ⊤ 4 ∧ T.card ≤ 4 + h + h ^ 2 / 4 := by
  obtain ⟨G, maximal, sub⟩ := noPlan.completion (legal_joint legal)
  obtain ⟨T, selected, refuses, count⟩ := maximal.project legal sub
  have roots := (maximal.fourRoles bot top).bound
  exact ⟨T, selected, refuses, (count.trans roots).trans
    (Nat.add_le_add (Nat.add_le_add_left exceptions 4)
      (Nat.div_le_div_right (Nat.pow_le_pow_left exceptions 2)))⟩

end Lupum.Order.Checkpoint

/-- info: 'Lupum.Order.Checkpoint.FourRoles.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.FourRoles.bound

/-- info: 'Lupum.Order.Checkpoint.four_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.four_certificate
