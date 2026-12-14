/-
Median geometry for finite floor families (S820 intake).

The question. The cut-antimatroid note pinned two closure tripwires
as separate exhibits: binary conflict loses union closure and keeps
the majority term; disjunctive enablement keeps union closure and
loses the majority term. asked whether median geometry is the
substrate that makes them one theorem, what it buys for schedules and
for the two-plane floors, and whether it is the tractable island of
reconfiguration. The report's answer: for finite rooted accessible
union-closed families, closure under coordinate majority is exactly
intersection closure, by the one-line exchange `A ∩ B = M(A, B, ∅)`;
binary-conflict configurations are majority-closed by a three-voter
argument; the least closed floor is a Horn forward closure, not a
median closure; schedule two-cells are squares and hexagons; and the
median island is a sufficient, not exact, tractability criterion.
This module mechanizes the finite shapes the kernel can own.

What the module owns:

* the geometry induced by the coordinate majority and closure grade
  owned by `FloorFamily`; the exchange
  `majority x y ∅ = x ∩ y`; for a rooted union-closed family,
  majority closure, intersection closure, and equality with the
  ideals of the canonical relation are one condition
  (`majorityClosed_iff_interClosed`, `majorityClosed_iff_eq_ideals`);
* binary-conflict configurations over any relation and any conflict:
  rooted, intersection-closed, closed under bounded union, closed
  under the triple union of pairwise-compatible members, and
  majority-closed (`Conf_majority`), with no hereditary premise;
* the Hamming geometry of a family: one-event steps, counted paths,
  the triangle lower bound (`Reach.hamming_le`), and, for a rooted
  accessible family closed under union and intersection, a path of
  exactly the Hamming length (`reach_hamming`); Hamming-additivity is
  exactly the interval `x ∩ y ⊆ z ⊆ x ∪ y` (`between_iff`); the
  majority of three members is a member on all three geodesic
  intervals and the only such vertex (`graph_median`);
* the exhibits, decided: the conflict pair keeps majority and loses
  union; the disjunctive family fails majority at its failed
  intersection; the stable-label family fails coordinate majority;
  the ternary family fails the triple join; the two-literal clause is
  majority-closed with no least member;
* the least closed floor as a computation: one closure round holds
  the observer row, seeds each row with its report thresholds, and
  adds the testimony of every covered index (`floorStep`); every
  closed floor is a pre-fixed point; the iteration from the seed
  stays below the least floor, is a floor when it is fixed, and is
  fixed within as many rounds as the witness receipt endpoint has
  units (`leastFloor_eq_floorIter`). The closed floors of a witness
  are closed under pointwise majority (`ClosedFloor.median`).

Non-claims. No median graph, event structure, or cube complex is
formalized; the graph is the family with its one-event steps, and the
report's correspondence chain stays with the report. The schedule
square-hexagon theorem and its Coxeter word property are not
mechanized here; that is the obligation. The bijunctive boundary
and the safely-tight reconfiguration dichotomy are citations. The
floor iteration is stated for one witness and its evidence; no
extension carrier is classified.
-/
import MinervaOrder.FloorFamily

namespace MinervaOrder

namespace MedianFamily

open FloorFamily

variable {α : Type*} [DecidableEq α]

/-! ## Coordinate majority -/

theorem mem_majority {x y z : Finset α} {e : α} :
    e ∈ majority x y z ↔ (e ∈ x ∧ e ∈ y) ∨ (e ∈ y ∧ e ∈ z) ∨ (e ∈ z ∧ e ∈ x) := by
  simp [majority]

/-- The exchange: majority against the root is intersection. -/
theorem majority_empty (x y : Finset α) : majority x y ∅ = x ∩ y := by
  ext e
  simp [mem_majority]

theorem inter_subset_majority (x y z : Finset α) : x ∩ y ⊆ majority x y z :=
  Finset.subset_union_left.trans Finset.subset_union_left

theorem majority_subset_union (x y z : Finset α) : majority x y z ⊆ x ∪ y := by
  intro e he
  rw [mem_majority] at he
  rw [Finset.mem_union]
  tauto

/-- A rooted majority-closed family is intersection-closed. -/
theorem MajorityClosed.interClosed {C : Family α} (hr : Rooted C) (h : MajorityClosed C) :
    InterClosed C :=
  fun x hx y hy => majority_empty x y ▸ h x hx y hy ∅ hr

/-- Union and intersection closure give majority closure. -/
theorem majorityClosed_of_closed {C : Family α} (hu : UnionClosed C) (hi : InterClosed C) :
    MajorityClosed C :=
  fun x hx y hy z hz => hu _ (hu _ (hi x hx y hy) _ (hi y hy z hz)) _ (hi z hz x hx)

/-- **One theorem for the two tripwires.** In a rooted union-closed
family, majority closure is intersection closure. -/
theorem majorityClosed_iff_interClosed {C : Family α} (hr : Rooted C) (hu : UnionClosed C) :
    MajorityClosed C ↔ InterClosed C :=
  ⟨MajorityClosed.interClosed hr, majorityClosed_of_closed hu⟩

/-- In a rooted union-closed family, majority closure is equality with
the ideals of the canonical relation on the carrier. -/
theorem majorityClosed_iff_eq_ideals {C : Family α} (hr : Rooted C) (hu : UnionClosed C) :
    MajorityClosed C ↔ C = ideals (canon C) (carrier C) := by
  rw [majorityClosed_iff_interClosed hr hu, ← closed_iff_eq_ideals]
  exact ⟨fun hi => ⟨hr, hu, hi⟩, fun h => h.2.2⟩

/-! ## Binary conflict

Configurations over a causal relation and a conflict relation inside
a carrier: ideals with no conflicting pair. No hereditary premise is
used; the three-voter argument needs only that conflict is a relation
on pairs. -/

section Conflict

variable (r : α → α → Prop) [DecidableRel r] (conflict : α → α → Prop) [DecidableRel conflict]
  (E : Finset α)

/-- The conflict-free ideals inside the carrier. -/
def Conf : Family α :=
  (ideals r E).filter fun x => ∀ e ∈ x, ∀ f ∈ x, ¬conflict e f

theorem mem_Conf {x : Finset α} :
    x ∈ Conf r conflict E ↔ IsIdeal r E x ∧ ∀ e ∈ x, ∀ f ∈ x, ¬conflict e f := by
  rw [Conf, Finset.mem_filter, mem_ideals]

theorem Conf_rooted : Rooted (Conf r conflict E) :=
  (mem_Conf r conflict E).mpr
    ⟨mem_ideals.mp (ideals_rooted r E), fun e he => absurd he (Finset.notMem_empty e)⟩

theorem Conf_interClosed : InterClosed (Conf r conflict E) := by
  intro x hx y hy
  rw [mem_Conf] at hx hy ⊢
  refine ⟨mem_ideals.mp (ideals_interClosed r E x (mem_ideals.mpr hx.1) y (mem_ideals.mpr hy.1)),
    fun e he f hf => hx.2 e (Finset.mem_inter.mp he).1 f (Finset.mem_inter.mp hf).1⟩

/-- A compatible pair joins as its union. -/
theorem Conf_boundedUnion : BoundedUnion (Conf r conflict E) := by
  intro x hx y hy ⟨z, hz, hxyz⟩
  rw [mem_Conf] at hx hy hz ⊢
  exact ⟨mem_ideals.mp (ideals_unionClosed r E x (mem_ideals.mpr hx.1) y (mem_ideals.mpr hy.1)),
    fun e he f hf => hz.2 e (hxyz he) f (hxyz hf)⟩

/-- **Coronation.** Three pairwise-compatible members are jointly
compatible: a conflicting pair in the triple union lies in one of the
three pairwise unions. -/
theorem Conf_coronation {x y z : Finset α} (hxy : x ∪ y ∈ Conf r conflict E)
    (hyz : y ∪ z ∈ Conf r conflict E) (hzx : z ∪ x ∈ Conf r conflict E) :
    x ∪ y ∪ z ∈ Conf r conflict E := by
  rw [mem_Conf] at hxy hyz hzx ⊢
  have hideal : IsIdeal r E (x ∪ y ∪ z) := by
    have h := ideals_unionClosed r E (x ∪ y) (mem_ideals.mpr hxy.1) (y ∪ z)
      (mem_ideals.mpr hyz.1)
    rw [mem_ideals] at h
    have heq : x ∪ y ∪ (y ∪ z) = x ∪ y ∪ z := by
      ext e
      simp only [Finset.mem_union]
      tauto
    rwa [heq] at h
  refine ⟨hideal, fun e he f hf hc => ?_⟩
  simp only [Finset.mem_union] at he hf
  rcases he with (he | he) | he <;> rcases hf with (hf | hf) | hf
  · exact hxy.2 e (Finset.mem_union_left _ he) f (Finset.mem_union_left _ hf) hc
  · exact hxy.2 e (Finset.mem_union_left _ he) f (Finset.mem_union_right _ hf) hc
  · exact hzx.2 e (Finset.mem_union_right _ he) f (Finset.mem_union_left _ hf) hc
  · exact hxy.2 e (Finset.mem_union_right _ he) f (Finset.mem_union_left _ hf) hc
  · exact hxy.2 e (Finset.mem_union_right _ he) f (Finset.mem_union_right _ hf) hc
  · exact hyz.2 e (Finset.mem_union_left _ he) f (Finset.mem_union_right _ hf) hc
  · exact hzx.2 e (Finset.mem_union_left _ he) f (Finset.mem_union_right _ hf) hc
  · exact hyz.2 e (Finset.mem_union_right _ he) f (Finset.mem_union_left _ hf) hc
  · exact hyz.2 e (Finset.mem_union_right _ he) f (Finset.mem_union_right _ hf) hc

/-- **Majority survives binary conflict.** Two conflicting events in
the majority would each be carried by two of three voters, and two
two-element subsets of three voters meet. -/
theorem Conf_majority : MajorityClosed (Conf r conflict E) := by
  intro x hx y hy z hz
  rw [mem_Conf] at hx hy hz ⊢
  refine ⟨⟨(majority_subset_union x y z).trans (Finset.union_subset hx.1.1 hy.1.1),
    fun e he d hd hde => ?_⟩, fun e he f hf hc => ?_⟩
  · rw [mem_majority] at he ⊢
    rcases he with ⟨hex, hey⟩ | ⟨hey, hez⟩ | ⟨hez, hex⟩
    · exact Or.inl ⟨hx.1.2 e hex d hd hde, hy.1.2 e hey d hd hde⟩
    · exact Or.inr (Or.inl ⟨hy.1.2 e hey d hd hde, hz.1.2 e hez d hd hde⟩)
    · exact Or.inr (Or.inr ⟨hz.1.2 e hez d hd hde, hx.1.2 e hex d hd hde⟩)
  · rw [mem_majority] at he hf
    rcases he with ⟨hex, hey⟩ | ⟨hey, hez⟩ | ⟨hez, hex⟩ <;>
      rcases hf with ⟨hfx, hfy⟩ | ⟨hfy, hfz⟩ | ⟨hfz, hfx⟩
    · exact hx.2 e hex f hfx hc
    · exact hy.2 e hey f hfy hc
    · exact hx.2 e hex f hfx hc
    · exact hy.2 e hey f hfy hc
    · exact hy.2 e hey f hfy hc
    · exact hz.2 e hez f hfz hc
    · exact hx.2 e hex f hfx hc
    · exact hz.2 e hez f hfz hc
    · exact hz.2 e hez f hfz hc

end Conflict

/-! ## Exhibits -/

/-- Two initially enabled conflicting events. -/
def conflictPair : Family (Fin 2) := {∅, {0}, {1}}

/-- Conflict keeps majority and intersection and loses union. -/
theorem conflictPair_row :
    MajorityClosed conflictPair ∧ InterClosed conflictPair ∧ ¬UnionClosed conflictPair := by
  decide

/-- The disjunctive family fails majority at the intersection it
lacks. -/
theorem disjunctive_majority :
    majority ({0, 2} : Finset (Fin 3)) {1, 2} ∅ = {2} ∧ ({2} : Finset (Fin 3)) ∉ disjunctive ∧
      ¬MajorityClosed disjunctive := by
  decide

/-- One event label enabled by either of two conflicting causes. -/
def stableLabel : Family (Fin 3) := {∅, {0}, {1}, {0, 2}, {1, 2}}

/-- The stable-label family is rooted and accessible, and fails both
coordinate majority and intersection closure on the shared label. -/
theorem stableLabel_row :
    Rooted stableLabel ∧ Accessible stableLabel ∧ ¬MajorityClosed stableLabel ∧
      ¬InterClosed stableLabel := by
  decide

/-- Ternary conflict: every pairwise union is a member, the triple
union is not, and majority fails there. -/
theorem ternary_coronation :
    ({0} ∪ {1} : Finset (Fin 3)) ∈ ternary ∧ ({1} ∪ {2} : Finset (Fin 3)) ∈ ternary ∧
      ({2} ∪ {0} : Finset (Fin 3)) ∈ ternary ∧ ({0} ∪ {1} ∪ {2} : Finset (Fin 3)) ∉ ternary ∧
      InterClosed ternary ∧ ¬MajorityClosed ternary := by
  decide

/-- The two-literal clause `a ∨ b`. -/
def orClause : Family (Fin 2) := {{0}, {1}, {0, 1}}

/-- Majority closure does not give a least member. -/
theorem orClause_row : MajorityClosed orClause ∧ ¬HasLeast orClause := by
  decide

/-! ## Hamming geometry

The graph of a family has its members as vertices and an edge between
members that differ in one event. Paths are counted. Hamming distance
is a lower bound on every path; in a rooted accessible family closed
under union and intersection it is attained. -/

/-- The Hamming distance of two sets. -/
def hamming (x y : Finset α) : ℕ := (symmDiff x y).card

theorem hamming_comm (x y : Finset α) : hamming x y = hamming y x := by
  rw [hamming, hamming, symmDiff_comm]

theorem hamming_self (x : Finset α) : hamming x x = 0 := by
  rw [hamming, symmDiff_self]
  rfl

theorem hamming_triangle (x y z : Finset α) : hamming x z ≤ hamming x y + hamming y z :=
  (Finset.card_le_card (symmDiff_triangle x y z)).trans (Finset.card_union_le _ _)

/-- One-event steps inside a family. -/
def Step (C : Family α) (x y : Finset α) : Prop := x ∈ C ∧ y ∈ C ∧ hamming x y = 1

theorem Step.symm {C : Family α} {x y : Finset α} (h : Step C x y) : Step C y x :=
  ⟨h.2.1, h.1, hamming_comm y x ▸ h.2.2⟩

/-- A counted path of steps. -/
inductive Reach (C : Family α) : ℕ → Finset α → Finset α → Prop
  | refl {x : Finset α} (hx : x ∈ C) : Reach C 0 x x
  | tail {n : ℕ} {x y z : Finset α} : Reach C n x y → Step C y z → Reach C (n + 1) x z

theorem Reach.left_mem {C : Family α} {n : ℕ} {x y : Finset α} (p : Reach C n x y) : x ∈ C := by
  induction p with
  | refl hx => exact hx
  | tail _ _ ih => exact ih

theorem Reach.right_mem {C : Family α} {n : ℕ} {x y : Finset α} (p : Reach C n x y) : y ∈ C := by
  induction p with
  | refl hx => exact hx
  | tail _ s _ => exact s.2.1

/-- **The triangle lower bound.** Every path is at least the Hamming
distance long. -/
theorem Reach.hamming_le {C : Family α} {n : ℕ} {x y : Finset α} (p : Reach C n x y) :
    hamming x y ≤ n := by
  induction p with
  | refl _ => rw [hamming_self]
  | @tail n x y z _ s ih =>
    calc hamming x z ≤ hamming x y + hamming y z := hamming_triangle x y z
      _ ≤ n + 1 := by rw [s.2.2]; omega

theorem Reach.cons {C : Family α} {n : ℕ} {x y z : Finset α} (s : Step C x y)
    (p : Reach C n y z) : Reach C (n + 1) x z := by
  induction p with
  | refl _ => exact Reach.tail (Reach.refl s.1) s
  | tail _ s' ih => exact Reach.tail (ih s) s'

theorem Reach.symm {C : Family α} {n : ℕ} {x y : Finset α} (p : Reach C n x y) :
    Reach C n y x := by
  induction p with
  | refl hx => exact Reach.refl hx
  | tail _ s ih => exact Reach.cons s.symm ih

theorem Reach.trans {C : Family α} {m n : ℕ} {x y z : Finset α} (p : Reach C m x y)
    (q : Reach C n y z) : Reach C (m + n) x z := by
  induction q with
  | refl _ => exact p
  | tail _ s ih => exact Reach.tail (ih p) s

/-- Every member of an accessible family has a deletion word: an
ordering of its elements whose every prefix set is a member. -/
theorem exists_word {C : Family α} (ha : Accessible C) :
    ∀ (x : Finset α), x ∈ C → ∃ w : List α, w.toFinset = x ∧ ∀ k, (w.take k).toFinset ∈ C := by
  suffices ∀ n, ∀ x ∈ C, x.card = n →
      ∃ w : List α, w.toFinset = x ∧ ∀ k, (w.take k).toFinset ∈ C from
    fun x hx => this x.card x hx rfl
  intro n
  induction n with
  | zero =>
    intro x hx hc
    rw [Finset.card_eq_zero] at hc
    subst hc
    exact ⟨[], rfl, fun k => by simp [hx]⟩
  | succ n ih =>
    intro x hx hc
    have hne : x ≠ ∅ := by
      rintro rfl
      simp at hc
    obtain ⟨e, he, hxe⟩ := ha x hx hne
    have hcard : (x.erase e).card = n := by
      rw [Finset.card_erase_of_mem he, hc]; omega
    obtain ⟨w, hw, hpre⟩ := ih _ hxe hcard
    refine ⟨w ++ [e], ?_, fun k => ?_⟩
    · rw [List.toFinset_append, hw]
      ext a
      simp only [Finset.mem_union, Finset.mem_erase, List.toFinset_cons, List.toFinset_nil,
        Finset.insert_empty, Finset.mem_singleton]
      constructor
      · rintro (⟨_, ha⟩ | rfl)
        · exact ha
        · exact he
      · intro ha
        by_cases hae : a = e
        · exact Or.inr hae
        · exact Or.inl ⟨hae, ha⟩
    · by_cases hk : k ≤ w.length
      · rw [List.take_append_of_le_length hk]
        exact hpre k
      · rw [List.take_of_length_le (by simp; omega)]
        rw [List.toFinset_append, hw]
        have heq : x.erase e ∪ [e].toFinset = x := by
          simp only [List.toFinset_cons, List.toFinset_nil, Finset.insert_empty]
          rw [Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase he]
        rw [heq]
        exact hx

theorem hamming_insert {s : Finset α} {a : α} (ha : a ∉ s) : hamming s (insert a s) = 1 := by
  rw [hamming]
  have : symmDiff s (insert a s) = {a} := by
    ext e
    simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨hes, hne⟩ | ⟨hea | hes, hns⟩)
      · exact absurd (Or.inr hes) hne
      · exact hea
      · exact absurd hes hns
    · rintro rfl
      exact Or.inr ⟨Or.inl rfl, ha⟩
  rw [this, Finset.card_singleton]

/-- Walking a word above a base: each letter adds at most one event. -/
theorem reach_union_word {C : Family α} :
    ∀ (w : List α) (s : Finset α), s ∈ C → (∀ k, s ∪ (w.take k).toFinset ∈ C) →
      ∃ n ≤ ((s ∪ w.toFinset) \ s).card, Reach C n s (s ∪ w.toFinset)
  | [], s, hs, _ => ⟨0, Nat.zero_le _, by simpa using Reach.refl hs⟩
  | a :: v, s, hs, hpre => by
    have hs' : insert a s ∈ C := by
      have h := hpre 1
      rw [List.take_succ_cons, List.take_zero, List.toFinset_cons, List.toFinset_nil,
        Finset.insert_empty] at h
      rwa [Finset.insert_eq, Finset.union_comm]
    have hpre' : ∀ k, insert a s ∪ (v.take k).toFinset ∈ C := by
      intro k
      have h := hpre (k + 1)
      rw [List.take_succ_cons, List.toFinset_cons] at h
      have heq : insert a s ∪ (v.take k).toFinset = s ∪ insert a (v.take k).toFinset := by
        ext e
        simp only [Finset.mem_union, Finset.mem_insert]
        tauto
      rwa [heq]
    obtain ⟨n, hn, p⟩ := reach_union_word v (insert a s) hs' hpre'
    have htarget : s ∪ (a :: v).toFinset = insert a s ∪ v.toFinset := by
      ext e
      simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert]
      tauto
    rw [htarget]
    by_cases has : a ∈ s
    · rw [Finset.insert_eq_of_mem has] at p hn ⊢
      exact ⟨n, hn, p⟩
    · refine ⟨n + 1, ?_, Reach.cons ⟨hs, hs', hamming_insert has⟩ p⟩
      have hsplit : (insert a s ∪ v.toFinset) \ s =
          insert a ((insert a s ∪ v.toFinset) \ insert a s) := by
        ext e
        simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases hea : e = a
          · exact Or.inl hea
          · exact Or.inr ⟨h1, fun h => h.elim hea h2⟩
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨Or.inl (Or.inl rfl), has⟩
          · exact ⟨h1, fun h => h2 (Or.inr h)⟩
      rw [hsplit, Finset.card_insert_of_notMem (by simp)]
      omega

/-- **Relative accessibility.** Between a member and a member above it
there is a path of at most the difference count. -/
theorem reach_of_subset {C : Family α} (ha : Accessible C) (hu : UnionClosed C) {x y : Finset α}
    (hx : x ∈ C) (hy : y ∈ C) (hxy : x ⊆ y) : ∃ n ≤ (y \ x).card, Reach C n x y := by
  obtain ⟨w, hw, hpre⟩ := exists_word ha y hy
  have hxw : x ∪ w.toFinset = y := by
    rw [hw]
    exact Finset.union_eq_right.mpr hxy
  obtain ⟨n, hn, p⟩ := reach_union_word w x hx fun k => hu x hx _ (hpre k)
  rw [hxw] at hn p
  exact ⟨n, hn, p⟩

/-- **Distance is Hamming distance.** In a rooted accessible family
closed under union and intersection, two members are joined by a path
of exactly their Hamming length, through their intersection. -/
theorem reach_hamming {C : Family α} (ha : Accessible C) (hu : UnionClosed C) (hi : InterClosed C)
    {x y : Finset α} (hx : x ∈ C) (hy : y ∈ C) : Reach C (hamming x y) x y := by
  have hm : x ∩ y ∈ C := hi x hx y hy
  obtain ⟨n₁, hn₁, p₁⟩ := reach_of_subset ha hu hm hx Finset.inter_subset_left
  obtain ⟨n₂, hn₂, p₂⟩ := reach_of_subset ha hu hm hy Finset.inter_subset_right
  have p := p₁.symm.trans p₂
  have hlow := p.hamming_le
  have hsd₁ : x \ (x ∩ y) = x \ y := by
    rw [Finset.inter_comm]
    exact Finset.sdiff_inter_self_right x y
  have hsd₂ : y \ (x ∩ y) = y \ x := Finset.sdiff_inter_self_right y x
  rw [hsd₁] at hn₁
  rw [hsd₂] at hn₂
  have hsum : (x \ y).card + (y \ x).card = hamming x y := by
    rw [hamming, Finset.symmDiff_def, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_left]
    intro e he
    rw [Finset.mem_sdiff] at he ⊢
    exact fun h => h.2 he.1
  have heq : n₁ + n₂ = hamming x y := by omega
  rw [heq] at p
  exact p

/-! ## Betweenness and the graph median -/

/-- Hamming-additivity: `z` lies on a geodesic from `x` to `y`. -/
def Between (x z y : Finset α) : Prop := hamming x z + hamming z y = hamming x y

/-- The detour set of a triple: where `z` disagrees with the agreeing
pair. -/
private theorem symmDiff_union_eq (x z y : Finset α) :
    symmDiff x z ∪ symmDiff z y = symmDiff x y ∪ (symmDiff x z ∩ symmDiff z y) := by
  ext e
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_symmDiff]
  tauto

private theorem disjoint_symmDiff_detour (x z y : Finset α) :
    Disjoint (symmDiff x y) (symmDiff x z ∩ symmDiff z y) := by
  rw [Finset.disjoint_left]
  intro e he hd
  simp only [Finset.mem_inter, Finset.mem_symmDiff] at he hd
  tauto

/-- **Betweenness is the interval.** `z` is Hamming-between `x` and `y`
exactly when it contains their intersection and lies in their union. -/
theorem between_iff (x z y : Finset α) : Between x z y ↔ x ∩ y ⊆ z ∧ z ⊆ x ∪ y := by
  have hcard : hamming x z + hamming z y = hamming x y + 2 * (symmDiff x z ∩ symmDiff z y).card := by
    have h1 := Finset.card_union_add_card_inter (symmDiff x z) (symmDiff z y)
    rw [symmDiff_union_eq, Finset.card_union_of_disjoint (disjoint_symmDiff_detour x z y)] at h1
    simp only [hamming]
    omega
  have hempty : symmDiff x z ∩ symmDiff z y = ∅ ↔ x ∩ y ⊆ z ∧ z ⊆ x ∪ y := by
    rw [Finset.eq_empty_iff_forall_notMem]
    constructor
    · intro h
      refine ⟨fun e he => ?_, fun e he => ?_⟩
      · by_contra hez
        apply h e
        simp only [Finset.mem_inter, Finset.mem_symmDiff]
        rw [Finset.mem_inter] at he
        tauto
      · by_contra hexy
        apply h e
        simp only [Finset.mem_inter, Finset.mem_symmDiff]
        rw [Finset.mem_union] at hexy
        tauto
    · rintro ⟨h1, h2⟩ e he
      simp only [Finset.mem_inter, Finset.mem_symmDiff] at he
      rcases he with ⟨⟨hex, hez⟩ | ⟨hez, hex⟩, ⟨hez', hey⟩ | ⟨hey, hez'⟩⟩
      · exact hez hez'
      · exact hez (h1 (Finset.mem_inter.mpr ⟨hex, hey⟩))
      · rcases Finset.mem_union.mp (h2 hez) with h | h
        · exact hex h
        · exact hey h
      · exact hez' hez
  rw [Between, hcard, ← hempty, ← Finset.card_eq_zero]
  omega

theorem between_majority (x y z : Finset α) : Between x (majority x y z) y :=
  (between_iff x _ y).mpr ⟨inter_subset_majority x y z, majority_subset_union x y z⟩

/-- A vertex between every pair of three sets is their majority. -/
theorem eq_majority_of_between {x y z m : Finset α} (h₁ : Between x m y) (h₂ : Between y m z)
    (h₃ : Between z m x) : m = majority x y z := by
  rw [between_iff] at h₁ h₂ h₃
  apply le_antisymm
  · intro e he
    rw [mem_majority]
    have h1 := h₁.2 he
    have h2 := h₂.2 he
    have h3 := h₃.2 he
    rw [Finset.mem_union] at h1 h2 h3
    tauto
  · intro e he
    rw [mem_majority] at he
    rcases he with h | h | h
    · exact h₁.1 (Finset.mem_inter.mpr h)
    · exact h₂.1 (Finset.mem_inter.mpr h)
    · exact h₃.1 (Finset.mem_inter.mpr h)

/-- **The graph median.** In a rooted accessible family closed under
union and intersection, the majority of three members is a member on
a geodesic between each pair, and it is the only vertex between all
three pairs. -/
theorem graph_median {C : Family α} (hu : UnionClosed C) (hi : InterClosed C)
    {x y z : Finset α} (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C) :
    majority x y z ∈ C ∧ Between x (majority x y z) y ∧ Between y (majority x y z) z ∧
      Between z (majority x y z) x ∧
      ∀ m, Between x m y → Between y m z → Between z m x → m = majority x y z := by
  refine ⟨majorityClosed_of_closed hu hi x hx y hy z hz, between_majority x y z, ?_, ?_,
    fun m h₁ h₂ h₃ => eq_majority_of_between h₁ h₂ h₃⟩
  · have h := between_majority y z x
    have heq : majority y z x = majority x y z := by
      ext e
      rw [mem_majority, mem_majority]
      tauto
    rwa [heq] at h
  · have h := between_majority z x y
    have heq : majority z x y = majority x y z := by
      ext e
      rw [mem_majority, mem_majority]
      tauto
    rwa [heq] at h

end MedianFamily

namespace MedianFamily

open FloorFamily

variable {α : Type*} [DecidableEq α]

/-- Compatibility alias for the canonical floor-family operation. -/
@[deprecated FloorFamily.majority (since := "2026-09-03")]
abbrev majority (x y z : Finset α) : Finset α := FloorFamily.majority x y z

/-- Compatibility alias for the canonical floor-family predicate. -/
@[deprecated FloorFamily.MajorityClosed (since := "2026-09-03")]
abbrev MajorityClosed (C : Family α) : Prop := FloorFamily.MajorityClosed C

end MedianFamily

/-! ## The least closed floor as a computation

One closure round holds the observer row, seeds each row with its
report thresholds, and adds the testimony every covered index
carries. Every closed floor is a pre-fixed point. The iteration from
the seed stays below the least floor, is a closed floor once it is
fixed, and is fixed within as many rounds as the witness receipt
endpoint has units. -/

namespace TwoPlaneRealizability

open FrontierRealizability (Cut)

section Iteration

variable {P : Type*} [DecidableEq P] [Fintype P]

/-- The testimony a row covers, at one coordinate: the join over every
covered index of every author. -/
def covered (c : Config P) (row : Cut P) (a : P) : ℕ :=
  Finset.univ.sup fun b => (Finset.range (row b + 1)).sup fun k => if 1 ≤ k then c.dep b k a else 0

omit [DecidableEq P] in
theorem le_covered (c : Config P) {row : Cut P} {b : P} {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ row b)
    (a : P) : c.dep b k a ≤ covered c row a := by
  have hmem : k ∈ Finset.range (row b + 1) := Finset.mem_range.mpr (by omega)
  calc c.dep b k a = if 1 ≤ k then c.dep b k a else 0 := by rw [if_pos h1]
    _ ≤ (Finset.range (row b + 1)).sup fun k => if 1 ≤ k then c.dep b k a else 0 :=
      Finset.le_sup (f := fun k => if 1 ≤ k then c.dep b k a else 0) hmem
    _ ≤ covered c row a := Finset.le_sup (f := fun b =>
      (Finset.range (row b + 1)).sup fun k => if 1 ≤ k then c.dep b k a else 0) (Finset.mem_univ b)

omit [DecidableEq P] in
theorem covered_le_of_closed (c : Config P) {row : Cut P}
    (h : ∀ b k, 1 ≤ k → k ≤ row b → c.dep b k ≤ row) (a : P) : covered c row a ≤ row a := by
  refine Finset.sup_le fun b _ => Finset.sup_le fun k hk => ?_
  split_ifs with h1
  · exact h b k h1 (by have := Finset.mem_range.mp hk; omega) a
  · exact Nat.zero_le _

omit [DecidableEq P] in
theorem covered_mono (c : Config P) {row row' : Cut P} (h : row ≤ row') (a : P) :
    covered c row a ≤ covered c row' a := by
  refine Finset.sup_mono_fun fun b _ => Finset.sup_mono fun k hk => ?_
  rw [Finset.mem_range] at hk ⊢
  have hb : row b ≤ row' b := h b
  omega

/-- One closure round. -/
def floorStep (o : P) (E : List (Atom P)) (c : Config P) (Q : P → Cut P) : P → Cut P :=
  fun s a => if s = o then c.delivered o a
    else max (max (Q s a) (reportRow .delivery E s a)) (covered c (Q s) a)

/-- The seed: the observer row and the report thresholds. -/
def floorSeed (o : P) (E : List (Atom P)) (c : Config P) : P → Cut P :=
  fun s a => if s = o then c.delivered o a else reportRow .delivery E s a

/-- The iteration. -/
def floorIter (o : P) (E : List (Atom P)) (c : Config P) : ℕ → (P → Cut P)
  | 0 => floorSeed o E c
  | n + 1 => floorStep o E c (floorIter o E c n)

theorem floorStep_obs (o : P) (E : List (Atom P)) (c : Config P) (Q : P → Cut P) :
    floorStep o E c Q o = c.delivered o := by
  funext a
  simp [floorStep]

theorem floorIter_obs (o : P) (E : List (Atom P)) (c : Config P) (n : ℕ) :
    floorIter o E c n o = c.delivered o := by
  cases n with
  | zero =>
    funext a
    simp [floorIter, floorSeed]
  | succ n => exact floorStep_obs o E c _

/-- Every closed floor is a pre-fixed point of the round. -/
theorem floorStep_le_of_closedFloor {o : P} {E : List (Atom P)} {c : Config P} {Q : P → Cut P}
    (hQ : ClosedFloor o E c Q) (s : P) : floorStep o E c Q s ≤ Q s := by
  intro a
  by_cases hs : s = o
  · subst hs
    simp only [floorStep, if_true]
    exact le_of_eq (congrFun hQ.observer_exact a).symm
  · simp only [floorStep, if_neg hs]
    exact max_le (max_le le_rfl (hQ.seeded s a))
      (covered_le_of_closed c (fun b k h1 hk => hQ.floor_closed s b k h1 hk) a)

theorem floorStep_mono {o : P} {E : List (Atom P)} {c : Config P} {Q Q' : P → Cut P}
    (h : ∀ s, Q s ≤ Q' s) (s : P) : floorStep o E c Q s ≤ floorStep o E c Q' s := by
  intro a
  by_cases hs : s = o
  · subst hs
    simp [floorStep]
  · simp only [floorStep, if_neg hs]
    exact max_le_max (max_le_max (h s a) le_rfl) (covered_mono c (h s) a)

omit [Fintype P] in
theorem floorSeed_le_of_closedFloor {o : P} {E : List (Atom P)} {c : Config P} {Q : P → Cut P}
    (hQ : ClosedFloor o E c Q) (s : P) : floorSeed o E c s ≤ Q s := by
  intro a
  by_cases hs : s = o
  · subst hs
    simp only [floorSeed, if_true]
    exact le_of_eq (congrFun hQ.observer_exact a).symm
  · simp only [floorSeed, if_neg hs]
    exact hQ.seeded s a

/-- The iteration stays below every closed floor. -/
theorem floorIter_le_of_closedFloor {o : P} {E : List (Atom P)} {c : Config P} {Q : P → Cut P}
    (hQ : ClosedFloor o E c Q) : ∀ n s, floorIter o E c n s ≤ Q s
  | 0, s => floorSeed_le_of_closedFloor hQ s
  | n + 1, s =>
    (floorStep_mono (floorIter_le_of_closedFloor hQ n) s).trans (floorStep_le_of_closedFloor hQ s)

/-- The iteration ascends. -/
theorem floorIter_le_succ (o : P) (E : List (Atom P)) (c : Config P) (n : ℕ) (s : P) :
    floorIter o E c n s ≤ floorIter o E c (n + 1) s := by
  intro a
  by_cases hs : s = o
  · subst hs
    rw [floorIter_obs, floorIter_obs]
  · show floorIter o E c n s a ≤ floorStep o E c (floorIter o E c n) s a
    simp only [floorStep, if_neg hs]
    exact le_max_of_le_left (le_max_left _ _)

/-- A fixed point of the round below the receipt endpoint is a closed
floor. -/
theorem closedFloor_of_fixed {o : P} {E : List (Atom P)} {c : Config P} (hwf : WF c)
    (hseed : reportRow .delivery E o ≤ c.delivered o) {Q : P → Cut P}
    (hobs : ∀ s, Q s ≤ c.observed s) (hfix : floorStep o E c Q = Q) : ClosedFloor o E c Q where
  observer_exact := by
    rw [← hfix, floorStep_obs]
  below_receipt := hobs
  floor_closed := by
    intro s a k h1 h2 b
    by_cases hs : s = o
    · subst hs
      have hQ : Q s = c.delivered s := by rw [← hfix, floorStep_obs]
      rw [hQ] at h2 ⊢
      exact hwf.delivered_closed s a k h1 h2 b
    · have hQ : Q s b = floorStep o E c Q s b := by rw [hfix]
      rw [hQ]
      simp only [floorStep, if_neg hs]
      exact le_max_of_le_right (le_covered c h1 h2 b)
  seeded := by
    intro s a
    by_cases hs : s = o
    · subst hs
      have hQ : Q s = c.delivered s := by rw [← hfix, floorStep_obs]
      rw [hQ]
      exact hseed a
    · have hQ : Q s a = floorStep o E c Q s a := by rw [hfix]
      rw [hQ]
      simp only [floorStep, if_neg hs]
      exact le_max_of_le_left (le_max_right _ _)

/-- The unit count of a delivery family. -/
def units (Q : P → Cut P) : ℕ := ∑ s, ∑ a, Q s a

omit [DecidableEq P] in
theorem units_mono {Q Q' : P → Cut P} (h : ∀ s, Q s ≤ Q' s) : units Q ≤ units Q' :=
  Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun a _ => h s a

omit [DecidableEq P] in
theorem units_lt {Q Q' : P → Cut P} (h : ∀ s, Q s ≤ Q' s) (hne : Q ≠ Q') : units Q < units Q' := by
  have hex : ∃ s a, Q s a < Q' s a := by
    by_contra hcon
    apply hne
    funext s a
    exact le_antisymm (h s a) (not_lt.mp fun hlt => hcon ⟨s, a, hlt⟩)
  obtain ⟨s, a, hsa⟩ := hex
  refine Finset.sum_lt_sum (fun s _ => Finset.sum_le_sum fun a _ => h s a) ⟨s, Finset.mem_univ s, ?_⟩
  exact Finset.sum_lt_sum (fun a _ => h s a) ⟨a, Finset.mem_univ a, hsa⟩

/-- Strict rounds each add a unit. -/
theorem units_floorIter_ge (o : P) (E : List (Atom P)) (c : Config P) :
    ∀ n, (∀ k < n, floorIter o E c (k + 1) ≠ floorIter o E c k) → n ≤ units (floorIter o E c n)
  | 0, _ => Nat.zero_le _
  | n + 1, h => by
    have ih := units_floorIter_ge o E c n fun k hk => h k (by omega)
    have hlt := units_lt (floorIter_le_succ o E c n) (Ne.symm (h n (by omega)))
    omega

/-- The iteration is fixed within the unit count of any closed floor. -/
theorem exists_fixed_floorIter {o : P} {E : List (Atom P)} {c : Config P} {Q : P → Cut P}
    (hQ : ClosedFloor o E c Q) :
    ∃ n ≤ units Q, floorIter o E c (n + 1) = floorIter o E c n := by
  by_contra hcon
  have h := units_floorIter_ge o E c (units Q + 1) fun k hk heq => hcon ⟨k, by omega, heq⟩
  have hle := units_mono (floorIter_le_of_closedFloor hQ (units Q + 1))
  omega

/-- **The least closed floor is a Horn fixed point.** Over a fiber
witness, the iteration from the seed reaches the least closed floor
within as many rounds as the witness receipt endpoint has units. -/
theorem leastFloor_eq_floorIter {o : P} {E : List (Atom P)} {tr : List (Act P)}
    (htr : tr ∈ Fib o E) :
    ∃ n ≤ units (runOn (init P) tr).observed,
      leastFloor o E (runOn (init P) tr) = floorIter o E (runOn (init P) tr) n := by
  have hwf : WF (runOn (init P) tr) := wf_runOn (wf_init (P := P)) htr.1
  have hwit := endpoint_closedFloor htr
  have hL := leastFloor_closedFloor ⟨_, hwit⟩
  obtain ⟨n, hn, hfix⟩ := exists_fixed_floorIter hL
  have hle : ∀ s, floorIter o E (runOn (init P) tr) n s ≤ leastFloor o E (runOn (init P) tr) s :=
    floorIter_le_of_closedFloor hL n
  have hfloor : ClosedFloor o E (runOn (init P) tr) (floorIter o E (runOn (init P) tr) n) :=
    closedFloor_of_fixed hwf (hwit.seeded o) (fun s => (hle s).trans (hL.below_receipt s)) hfix
  refine ⟨n, hn.trans (units_mono hL.below_receipt), ?_⟩
  funext s
  exact le_antisymm (leastFloor_le hfloor s) (hle s)

end Iteration

/-- The closed floors of a witness are closed under pointwise
majority. -/
theorem ClosedFloor.median {P : Type*} [DecidableEq P] {o : P} {E : List (Atom P)}
    {c : Config P} {Q Q' Q'' : P → Cut P} (hQ : ClosedFloor o E c Q) (hQ' : ClosedFloor o E c Q')
    (hQ'' : ClosedFloor o E c Q'') :
    ClosedFloor o E c fun s a =>
      max (max (min (Q s a) (Q' s a)) (min (Q' s a) (Q'' s a))) (min (Q'' s a) (Q s a)) :=
  (hQ.meet hQ').join (hQ'.meet hQ'') |>.join (hQ''.meet hQ)

end TwoPlaneRealizability

/-! ## Axiom footprints -/

/-- info: 'MinervaOrder.MedianFamily.majority' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.MedianFamily.majority

/-- info: 'MinervaOrder.MedianFamily.MajorityClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.MedianFamily.MajorityClosed

/-- info: 'MinervaOrder.MedianFamily.mem_majority' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.MedianFamily.mem_majority

/-- info: 'MinervaOrder.MedianFamily.majority_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.MedianFamily.majority_empty

/-- info: 'MinervaOrder.MedianFamily.inter_subset_majority' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.MedianFamily.inter_subset_majority

/-- info: 'MinervaOrder.MedianFamily.majority_subset_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.MedianFamily.majority_subset_union

/-- info: 'MinervaOrder.MedianFamily.MajorityClosed.interClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.MedianFamily.MajorityClosed.interClosed

/-- info: 'MinervaOrder.MedianFamily.majorityClosed_of_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.MedianFamily.majorityClosed_of_closed

/-- info: 'MinervaOrder.MedianFamily.majorityClosed_iff_interClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.MedianFamily.majorityClosed_iff_interClosed

/-- info: 'MinervaOrder.MedianFamily.majorityClosed_iff_eq_ideals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.MedianFamily.majorityClosed_iff_eq_ideals

/-- info: 'MinervaOrder.MedianFamily.mem_Conf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.MedianFamily.mem_Conf

/-- info: 'MinervaOrder.MedianFamily.Conf_rooted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.MedianFamily.Conf_rooted

/-- info: 'MinervaOrder.MedianFamily.Conf_interClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.MedianFamily.Conf_interClosed

/-- info: 'MinervaOrder.MedianFamily.Conf_boundedUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.MedianFamily.Conf_boundedUnion

/-- info: 'MinervaOrder.MedianFamily.Conf_coronation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.MedianFamily.Conf_coronation

/-- info: 'MinervaOrder.MedianFamily.Conf_majority' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.MedianFamily.Conf_majority

/-- info: 'MinervaOrder.MedianFamily.conflictPair_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.MedianFamily.conflictPair_row

/-- info: 'MinervaOrder.MedianFamily.disjunctive_majority' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.MedianFamily.disjunctive_majority

/-- info: 'MinervaOrder.MedianFamily.stableLabel_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.MedianFamily.stableLabel_row

/-- info: 'MinervaOrder.MedianFamily.ternary_coronation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.MedianFamily.ternary_coronation

/-- info: 'MinervaOrder.MedianFamily.orClause_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.MedianFamily.orClause_row

/-- info: 'MinervaOrder.MedianFamily.hamming_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.MedianFamily.hamming_comm

/-- info: 'MinervaOrder.MedianFamily.hamming_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.MedianFamily.hamming_self

/-- info: 'MinervaOrder.MedianFamily.hamming_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.MedianFamily.hamming_triangle

/-- info: 'MinervaOrder.MedianFamily.Step.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.MedianFamily.Step.symm

/-- info: 'MinervaOrder.MedianFamily.Reach.left_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.MedianFamily.Reach.left_mem

/-- info: 'MinervaOrder.MedianFamily.Reach.right_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.MedianFamily.Reach.right_mem

/-- info: 'MinervaOrder.MedianFamily.Reach.hamming_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.MedianFamily.Reach.hamming_le

/-- info: 'MinervaOrder.MedianFamily.Reach.cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.MedianFamily.Reach.cons

/-- info: 'MinervaOrder.MedianFamily.Reach.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.MedianFamily.Reach.symm

/-- info: 'MinervaOrder.MedianFamily.Reach.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.MedianFamily.Reach.trans

/-- info: 'MinervaOrder.MedianFamily.exists_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.MedianFamily.exists_word

/-- info: 'MinervaOrder.MedianFamily.hamming_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.MedianFamily.hamming_insert

/-- info: 'MinervaOrder.MedianFamily.reach_union_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.MedianFamily.reach_union_word

/-- info: 'MinervaOrder.MedianFamily.reach_of_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.MedianFamily.reach_of_subset

/-- info: 'MinervaOrder.MedianFamily.reach_hamming' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.MedianFamily.reach_hamming

/-- info: 'MinervaOrder.MedianFamily.between_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.MedianFamily.between_iff

/-- info: 'MinervaOrder.MedianFamily.between_majority' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.MedianFamily.between_majority

/-- info: 'MinervaOrder.MedianFamily.eq_majority_of_between' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.MedianFamily.eq_majority_of_between

/-- info: 'MinervaOrder.MedianFamily.graph_median' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.MedianFamily.graph_median

/-- info: 'MinervaOrder.TwoPlaneRealizability.le_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.le_covered

/-- info: 'MinervaOrder.TwoPlaneRealizability.covered_le_of_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.covered_le_of_closed

/-- info: 'MinervaOrder.TwoPlaneRealizability.covered_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.covered_mono

/-- info: 'MinervaOrder.TwoPlaneRealizability.floorStep_obs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.floorStep_obs

/-- info: 'MinervaOrder.TwoPlaneRealizability.floorIter_obs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.floorIter_obs

/-- info: 'MinervaOrder.TwoPlaneRealizability.floorStep_le_of_closedFloor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.floorStep_le_of_closedFloor

/-- info: 'MinervaOrder.TwoPlaneRealizability.floorStep_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.floorStep_mono

/-- info: 'MinervaOrder.TwoPlaneRealizability.floorSeed_le_of_closedFloor' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.floorSeed_le_of_closedFloor

/-- info: 'MinervaOrder.TwoPlaneRealizability.floorIter_le_of_closedFloor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.floorIter_le_of_closedFloor

/-- info: 'MinervaOrder.TwoPlaneRealizability.floorIter_le_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.floorIter_le_succ

/-- info: 'MinervaOrder.TwoPlaneRealizability.closedFloor_of_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.closedFloor_of_fixed

/-- info: 'MinervaOrder.TwoPlaneRealizability.units_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.units_mono

/-- info: 'MinervaOrder.TwoPlaneRealizability.units_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.units_lt

/-- info: 'MinervaOrder.TwoPlaneRealizability.units_floorIter_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.units_floorIter_ge

/-- info: 'MinervaOrder.TwoPlaneRealizability.exists_fixed_floorIter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.exists_fixed_floorIter

/-- info: 'MinervaOrder.TwoPlaneRealizability.leastFloor_eq_floorIter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.leastFloor_eq_floorIter

/-- info: 'MinervaOrder.TwoPlaneRealizability.ClosedFloor.median' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.TwoPlaneRealizability.ClosedFloor.median

end MinervaOrder
