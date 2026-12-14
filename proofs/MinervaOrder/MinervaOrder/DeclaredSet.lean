import Mathlib.Data.ENat.Lattice
import MinervaOrder.TemporalExchange

/-!
# Declared sets: adversarial and favourable horizons over topologies (S827)

The question. The temporal-exchange layer gives the exact agreement time of a *declared
sequence* of influence graphs: the first complete prefix of the one-hop product. A
deployment cannot promise a sequence. It can promise a *set* of admissible graphs, the
links a fabric may present, and a discipline on how the adversary draws from it. This
module states the quantity a caller receives for the set.

The model. A finite labelled alphabet `A` of round graphs, `rel : A → Graph ι`, every graph
reflexive. A finite word is a `List A`; an infinite word is `ℕ → A`; the adversary picks the
word and, inside each round, the covering firing order (the temporal-exchange layer already
quantified the order away: the round's robust relation is its one-hop edge relation).

What the module owns:

* the favourable horizon: some word over the set has a complete product exactly when the
  static union of the set is strongly connected (`primitive_iff_unionSC`), and then a word of
  length at most `2 (card ι) - 2` completes (`exists_complete_word`), by gathering every seed
  at a root along crossing arcs and broadcasting it back; the one-arc cycle family attains the
  bound at every station count (`exponent_cycleArc`), by counting omniscient stations: a
  letter with one arc changes one reader;
* the adversarial horizon under arbitrary switching: a uniform bound over every infinite
  word exists exactly when every member of the set is strongly connected
  (`uniform_iff_all_sc`), and the exact value is a one-player reachability game on reach
  sets, one set per source station, not on relations (`game_fills`, `game_attained`,
  `switching_horizon_exact`); the game value is at most `card ι - 1`;
* bounded recurrence: when every letter appears in every window of `B` rounds and the
  static union is strongly connected, every window's union is strongly connected and the
  `(card ι - 1) B` and `card ι * B - 1` bounds of the temporal-exchange layer apply
  (`sliding_complete`, `aligned_complete`); if the sliding bound is attained, one source has
  the forced singleton-by-singleton reach-rank profile, one fixed label advances every proper
  prefix, and all other labels fix it (`sliding_ceiling_rank`, `sliding_ceiling_chain`); a
  recurrent word exists exactly when the alphabet fits the window (`slidingRecurrent_exists_iff`);
* fair recurrence: every fair word eventually completes from every start exactly when the
  static union is strongly connected (`fair_eventually_complete_iff`); a uniform deadline
  over fair words exists exactly when every member is strongly connected
  (`fair_uniform_iff_all_sc`), and then the deadline is the switching game value
  (`fair_horizon_exact`);
* the set-versus-discipline separation and the hardness carrier, decided at station count
  four (`cycle4_lowers_window_bound`, `chain4_attains_window_bound`, `setCover_exponent`).

Non-claims. No exact value for the favourable exponent beyond the bound (the report records
the threshold problem as NP-complete); no discipline monitor beyond the reach-set game for
arbitrary switching; no probability, no clock beyond coverage rounds, no protocol. Which set
a deployment realizes is the caller's declaration.
-/

namespace MinervaOrder.DeclaredSet

open MinervaOrder.TemporalExchange Relation

universe u v

variable {ι : Type u} {A : Type v}

/-- Composition, first `R` then `T`. -/
local infixr:80 " ∘r " => Relation.Comp

/-- A head followed by an infinite tail. -/
def consWord (a : A) (α : ℕ → A) : ℕ → A
  | 0 => a
  | t + 1 => α t

@[simp]
theorem consWord_zero (a : A) (α : ℕ → A) : consWord a α 0 = a := rfl

@[simp]
theorem consWord_succ (a : A) (α : ℕ → A) (t : ℕ) : consWord a α (t + 1) = α t := rfl

/-- The tail of an infinite word. -/
def shiftWord (α : ℕ → A) : ℕ → A := fun t => α (t + 1)

@[simp]
theorem shiftWord_apply (α : ℕ → A) (t : ℕ) : shiftWord α t = α (t + 1) := rfl

/-! ## The static union -/

/-- Some declared graph carries the edge. -/
def Union (rel : A → Graph ι) : Rel ι := fun u v => ∃ a, Edge (rel a) u v

/-- Every station reaches every station in the static union. -/
def UnionSC (rel : A → Graph ι) : Prop := ∀ u v, ReflTransGen (Union rel) u v

/-- Every member of the set is strongly connected. -/
def AllSC (rel : A → Graph ι) : Prop := ∀ a, FairClosure.StronglyConnected (rel a).nbr

/-- The product of a word over the set. -/
abbrev wordProduct (rel : A → Graph ι) (w : List A) : Rel ι := product (w.map rel)

/-- A temporal path over a word is a path in the static union. -/
theorem wordProduct_le_union (rel : A → Graph ι) {w : List A} {u v : ι}
    (h : wordProduct rel w u v) : ReflTransGen (Union rel) u v :=
  (product_le_union h).mono fun _ _ ⟨_, hG, he⟩ => by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hG
    exact ⟨a, he⟩

/-- Without a strongly connected union, no word completes. -/
theorem not_complete_of_not_unionSC (rel : A → Graph ι) (h : ¬UnionSC rel) (w : List A) :
    ¬Complete (wordProduct rel w) := fun hc =>
  h fun u v => wordProduct_le_union rel (hc u v)

/-- A strongly connected member makes the union strongly connected. -/
theorem unionSC_of_sc (rel : A → Graph ι) {a : A} (h : FairClosure.StronglyConnected (rel a).nbr) :
    UnionSC rel := fun u v => (h u v).mono fun _ _ he => ⟨a, he⟩

/-- Every member strongly connected makes the union strongly connected when a letter exists. -/
theorem unionSC_of_allSC [Nonempty A] (rel : A → Graph ι) (h : AllSC rel) : UnionSC rel :=
  unionSC_of_sc rel (h (Classical.arbitrary A))

/-! ## The favourable horizon: primitivity of a reflexive set

Gather, then broadcast. A crossing arc of the union enters the set of stations that already
reach the root; prepending its letter adds one station, the rest wait on self-loops. The dual
step appends a letter whose arc leaves the set the root already reaches.
-/

section Favourable

variable [DecidableEq ι] [Fintype ι]

/-- Some word over the set completes. -/
def Primitive (rel : A → Graph ι) : Prop := ∃ w : List A, Complete (wordProduct rel w)

/-- The stations that reach `r` under a word. -/
def gathered (rel : A → Graph ι) (w : List A) (r : ι) : Finset ι :=
  Finset.univ.filter fun u => wordProduct rel w u r

/-- The stations `r` reaches under a word. -/
def spread (rel : A → Graph ι) (w : List A) (r : ι) : Finset ι :=
  Finset.univ.filter fun v => wordProduct rel w r v

theorem mem_gathered {rel : A → Graph ι} {w : List A} {r u : ι} :
    u ∈ gathered rel w r ↔ wordProduct rel w u r := by simp [gathered]

theorem mem_spread {rel : A → Graph ι} {w : List A} {r v : ι} :
    v ∈ spread rel w r ↔ wordProduct rel w r v := by simp [spread]

/-- Prepending the letter of a crossing arc gathers one more station. -/
theorem gathered_cons {rel : A → Graph ι} {w : List A} {r x y : ι} {a : A}
    (hy : y ∈ gathered rel w r) (he : Edge (rel a) x y) :
    insert x (gathered rel w r) ⊆ gathered rel (a :: w) r := by
  intro u hu
  rw [Finset.mem_insert] at hu
  rw [mem_gathered, wordProduct, List.map_cons, product_cons]
  rcases hu with rfl | hu
  · exact ⟨y, he, mem_gathered.mp hy⟩
  · exact ⟨u, (rel a).self u, mem_gathered.mp hu⟩

/-- Appending the letter of a crossing arc spreads to one more station. -/
theorem spread_append {rel : A → Graph ι} {w : List A} {r x y : ι} {a : A}
    (hx : x ∈ spread rel w r) (he : Edge (rel a) x y) :
    insert y (spread rel w r) ⊆ spread rel (w ++ [a]) r := by
  intro v hv
  rw [Finset.mem_insert] at hv
  rw [mem_spread, wordProduct, List.map_append, product_append, List.map_singleton,
    product_cons, product_nil]
  rcases hv with rfl | hv
  · exact ⟨x, mem_spread.mp hx, v, he, rfl⟩
  · exact ⟨v, mem_spread.mp hv, v, (rel a).self v, rfl⟩

/-- The union's strong connectivity supplies an arc into a proper set containing `r`. -/
theorem exists_crossing_into {rel : A → Graph ι} (hsc : UnionSC rel) {T : Finset ι} {r : ι}
    (hr : r ∈ T) (hT : T ≠ Finset.univ) : ∃ x, x ∉ T ∧ ∃ y ∈ T, ∃ a, Edge (rel a) x y := by
  obtain ⟨b, hb⟩ := exists_notMem_of_ne_univ hT
  obtain ⟨x, hx, y, hy, a, he⟩ :=
    crossing_of_path (A := Finset.univ \ T) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩)
      (fun h => (Finset.mem_sdiff.mp h).2 hr) (hsc b r)
  exact ⟨x, (Finset.mem_sdiff.mp hx).2, y, by simpa using hy, a, he⟩

/-- The union's strong connectivity supplies an arc out of a proper set containing `r`. -/
theorem exists_crossing_out {rel : A → Graph ι} (hsc : UnionSC rel) {T : Finset ι} {r : ι}
    (hr : r ∈ T) (hT : T ≠ Finset.univ) : ∃ x ∈ T, ∃ y, y ∉ T ∧ ∃ a, Edge (rel a) x y := by
  obtain ⟨b, hb⟩ := exists_notMem_of_ne_univ hT
  obtain ⟨x, hx, y, hy, a, he⟩ := crossing_of_path hr hb (hsc r b)
  exact ⟨x, hx, y, hy, a, he⟩

/-- Gathering: `k` letters suffice to gather `k + 1` stations at the root, or all of them. -/
theorem exists_gather {rel : A → Graph ι} (hsc : UnionSC rel) (r : ι) (k : ℕ) :
    ∃ w : List A, w.length ≤ k ∧ min (Fintype.card ι) (k + 1) ≤ (gathered rel w r).card := by
  induction k with
  | zero =>
    refine ⟨[], le_rfl, ?_⟩
    calc min (Fintype.card ι) (0 + 1) ≤ 1 := min_le_right _ _
      _ = ({r} : Finset ι).card := Finset.card_singleton r |>.symm
      _ ≤ _ := Finset.card_le_card (Finset.singleton_subset_iff.mpr
        (mem_gathered.mpr (product_refl _ r)))
  | succ k ih =>
    obtain ⟨w, hlen, hcard⟩ := ih
    by_cases hT : gathered rel w r = Finset.univ
    · exact ⟨w, hlen.trans (Nat.le_succ k), by rw [hT, Finset.card_univ]; exact min_le_left _ _⟩
    · obtain ⟨x, hx, y, hy, a, he⟩ :=
        exists_crossing_into hsc (mem_gathered.mpr (product_refl _ r)) hT
      refine ⟨a :: w, by simpa using hlen, ?_⟩
      calc min (Fintype.card ι) (k + 1 + 1) ≤ min (Fintype.card ι) (k + 1) + 1 := by omega
        _ ≤ (gathered rel w r).card + 1 := by omega
        _ = (insert x (gathered rel w r)).card := (Finset.card_insert_of_notMem hx).symm
        _ ≤ _ := Finset.card_le_card (gathered_cons hy he)

/-- Broadcasting: `k` letters suffice to spread the root to `k + 1` stations, or all of them. -/
theorem exists_spread {rel : A → Graph ι} (hsc : UnionSC rel) (r : ι) (k : ℕ) :
    ∃ w : List A, w.length ≤ k ∧ min (Fintype.card ι) (k + 1) ≤ (spread rel w r).card := by
  induction k with
  | zero =>
    refine ⟨[], le_rfl, ?_⟩
    calc min (Fintype.card ι) (0 + 1) ≤ 1 := min_le_right _ _
      _ = ({r} : Finset ι).card := Finset.card_singleton r |>.symm
      _ ≤ _ := Finset.card_le_card (Finset.singleton_subset_iff.mpr
        (mem_spread.mpr (product_refl _ r)))
  | succ k ih =>
    obtain ⟨w, hlen, hcard⟩ := ih
    by_cases hT : spread rel w r = Finset.univ
    · exact ⟨w, hlen.trans (Nat.le_succ k), by rw [hT, Finset.card_univ]; exact min_le_left _ _⟩
    · obtain ⟨x, hx, y, hy, a, he⟩ :=
        exists_crossing_out hsc (mem_spread.mpr (product_refl _ r)) hT
      refine ⟨w ++ [a], by simpa using hlen, ?_⟩
      calc min (Fintype.card ι) (k + 1 + 1) ≤ min (Fintype.card ι) (k + 1) + 1 := by omega
        _ ≤ (spread rel w r).card + 1 := by omega
        _ = (insert y (spread rel w r)).card := (Finset.card_insert_of_notMem hy).symm
        _ ≤ _ := Finset.card_le_card (spread_append hx he)

omit [DecidableEq ι] in
theorem eq_univ_of_card_le {T : Finset ι} (h : Fintype.card ι ≤ T.card) : T = Finset.univ :=
  Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) h)

/-- A strongly connected union admits a complete word of length at most `2 (card ι) - 2`:
gather every seed at one root, then broadcast the root. -/
theorem exists_complete_word {rel : A → Graph ι} (hsc : UnionSC rel) :
    ∃ w : List A, w.length ≤ 2 * Fintype.card ι - 2 ∧ Complete (wordProduct rel w) := by
  cases isEmpty_or_nonempty ι with
  | inl hempty => exact ⟨[], Nat.zero_le _, fun u => (hempty.false u).elim⟩
  | inr hne =>
    obtain ⟨r⟩ := hne
    have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨r⟩
    obtain ⟨g, hg, hgc⟩ := exists_gather hsc r (Fintype.card ι - 1)
    obtain ⟨b, hb, hbc⟩ := exists_spread hsc r (Fintype.card ι - 1)
    have hmin : min (Fintype.card ι) (Fintype.card ι - 1 + 1) = Fintype.card ι :=
      min_eq_left (by omega)
    rw [hmin] at hgc hbc
    have hgu := eq_univ_of_card_le hgc
    have hbu := eq_univ_of_card_le hbc
    refine ⟨g ++ b, by simp; omega, fun u v => ?_⟩
    rw [wordProduct, List.map_append, product_append]
    exact ⟨r, mem_gathered.mp (hgu ▸ Finset.mem_univ u), mem_spread.mp (hbu ▸ Finset.mem_univ v)⟩

/-- Reflexive primitivity is strong connectivity of the static union. -/
theorem primitive_iff_unionSC (rel : A → Graph ι) : Primitive rel ↔ UnionSC rel := by
  constructor
  · rintro ⟨w, hw⟩ u v
    exact wordProduct_le_union rel (hw u v)
  · intro hsc
    obtain ⟨w, _, hw⟩ := exists_complete_word hsc
    exact ⟨w, hw⟩

/-- The favourable exponent: the least length of a complete word, zero when none exists. -/
noncomputable def exponent (rel : A → Graph ι) : ℕ :=
  sInf {r | ∃ w : List A, w.length = r ∧ Complete (wordProduct rel w)}

omit [DecidableEq ι] [Fintype ι] in
theorem exponent_le {rel : A → Graph ι} {w : List A} (hw : Complete (wordProduct rel w)) :
    exponent rel ≤ w.length :=
  Nat.sInf_le ⟨w, rfl, hw⟩

/-- The favourable exponent of a primitive reflexive set is at most `2 (card ι) - 2`. -/
theorem exponent_le_two_mul_sub_two {rel : A → Graph ι} (hsc : UnionSC rel) :
    exponent rel ≤ 2 * Fintype.card ι - 2 := by
  obtain ⟨w, hlen, hw⟩ := exists_complete_word hsc
  exact (exponent_le hw).trans hlen

/-- The exponent is attained by a complete word when the union is strongly connected. -/
theorem exponent_attained {rel : A → Graph ι} (hsc : UnionSC rel) :
    ∃ w : List A, w.length = exponent rel ∧ Complete (wordProduct rel w) := by
  have hne : {r | ∃ w : List A, w.length = r ∧ Complete (wordProduct rel w)}.Nonempty := by
    obtain ⟨w, _, hw⟩ := exists_complete_word hsc
    exact ⟨w.length, w, rfl, hw⟩
  exact Nat.sInf_mem hne

end Favourable

/-! ## The attaining family: one arc per letter around a cycle

Letter `i` carries the single arc `i → i + 1`. A letter changes one reader, so the set of
omniscient stations grows by at most one per letter, and a station is omniscient only after
every other station's letter has occurred: `2 n - 2` letters are necessary. The gather-and-
broadcast word shows they suffice.
-/

section CycleArc

/-- A word ending in one letter relates `u` to `v` through some `z` reached before the letter. -/
theorem product_append_singleton (Gs : List (Graph ι)) (H : Graph ι) (u v : ι) :
    product (Gs ++ [H]) u v ↔ ∃ z, product Gs u z ∧ Edge H z v := by
  rw [product_append, product_cons, product_nil]
  constructor
  · rintro ⟨z, hz, y, hy, rfl⟩; exact ⟨z, hz, hy⟩
  · rintro ⟨z, hz, hy⟩; exact ⟨z, hz, v, hy, rfl⟩

variable (n : ℕ) [NeZero n]

/-- The reflexive graph with the one arc `i → i + 1`. -/
def cycleArc (i : Fin n) : Graph (Fin n) :=
  withSelf fun v => if v = i + 1 then {i} else ∅

theorem edge_cycleArc {i u v : Fin n} :
    Edge (cycleArc n i) u v ↔ u = v ∨ (v = i + 1 ∧ u = i) := by
  simp only [cycleArc, withSelf, TemporalExchange.Edge]
  by_cases h : v = i + 1 <;> simp [h]

/-- The successor of a station: the target of its letter. -/
theorem val_add_one (u : Fin n) : (u + 1).val = (u.val + 1) % n := by
  rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]

/-- The union of the cycle-arc family is the directed cycle, strongly connected. -/
theorem cycleArc_unionSC : UnionSC (cycleArc n) := by
  have step : ∀ (u : Fin n) (k : ℕ),
      ReflTransGen (Union (cycleArc n)) u ⟨(u.val + k) % n, Nat.mod_lt _ (NeZero.pos n)⟩ := by
    intro u k
    induction k with
    | zero => rw [ReflTransGen.cases_head_iff]; left; exact Fin.ext (Nat.mod_eq_of_lt u.2).symm
    | succ k ih =>
      refine ih.tail ⟨⟨(u.val + k) % n, Nat.mod_lt _ (NeZero.pos n)⟩, ?_⟩
      rw [edge_cycleArc]
      refine Or.inr ⟨Fin.ext ?_, rfl⟩
      rw [val_add_one]
      simp [Nat.add_mod, ← Nat.add_assoc]
  intro u v
  have := step u (v.val + n - u.val)
  have hval : (u.val + (v.val + n - u.val)) % n = v.val := by
    have : u.val + (v.val + n - u.val) = v.val + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt v.2]
  have heq : (⟨(u.val + (v.val + n - u.val)) % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) = v :=
    Fin.ext hval
  rwa [heq] at this

/-- The stations that know every seed after a word. -/
def omni (w : List (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun v => ∀ u, wordProduct (cycleArc n) w u v

theorem mem_omni {w : List (Fin n)} {v : Fin n} :
    v ∈ omni n w ↔ ∀ u, wordProduct (cycleArc n) w u v := by simp [omni]

/-- One letter changes one reader: the omniscient set grows by at most its target. -/
theorem omni_append (w : List (Fin n)) (i : Fin n) :
    omni n (w ++ [i]) ⊆ insert (i + 1) (omni n w) := by
  intro v hv
  rw [mem_omni] at hv
  rw [Finset.mem_insert]
  by_cases hvi : v = i + 1
  · exact Or.inl hvi
  · refine Or.inr ((mem_omni n).mpr fun u => ?_)
    obtain ⟨z, hz, he⟩ := (product_append_singleton _ _ _ _).mp (by
      simpa [wordProduct, List.map_append] using hv u)
    rcases edge_cycleArc n |>.mp he with rfl | ⟨h, _⟩
    · exact hz
    · exact absurd h hvi

/-- A seed leaves its station only through that station's letter. -/
theorem mem_of_wordProduct {w : List (Fin n)} {u v : Fin n}
    (h : wordProduct (cycleArc n) w u v) (huv : u ≠ v) : u ∈ w := by
  induction w generalizing u with
  | nil => exact absurd h huv
  | cons i w ih =>
    obtain ⟨z, he, hz⟩ := h
    rcases edge_cycleArc n |>.mp he with rfl | ⟨_, rfl⟩
    · exact List.mem_cons_of_mem i (ih hz huv)
    · exact List.mem_cons_self

/-- An omniscient station needs every other station's letter: `n - 1` letters at least. -/
theorem length_ge_of_omni {w : List (Fin n)} {v : Fin n} (hv : v ∈ omni n w) :
    n - 1 ≤ w.length := by
  have hsub : Finset.univ.erase v ⊆ w.toFinset := by
    intro u hu
    rw [Finset.mem_erase] at hu
    exact List.mem_toFinset.mpr (mem_of_wordProduct n ((mem_omni n).mp hv u) hu.1)
  calc n - 1 = (Finset.univ.erase v).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    _ ≤ w.toFinset.card := Finset.card_le_card hsub
    _ ≤ w.length := List.toFinset_card_le w

/-- The counting invariant: after the first omniscient station, one more per letter. -/
theorem card_omni_add (hn : 2 ≤ n) (w : List (Fin n)) (hne : (omni n w).Nonempty) :
    (omni n w).card + n ≤ w.length + 2 := by
  induction w using List.reverseRecOn with
  | nil =>
    obtain ⟨v, hv⟩ := hne
    have := length_ge_of_omni n hv
    simp only [List.length_nil] at this
    omega
  | append_singleton w i ih =>
    have hcard : (omni n (w ++ [i])).card ≤ (omni n w).card + 1 :=
      (Finset.card_le_card (omni_append n w i)).trans (Finset.card_insert_le _ _)
    rcases (omni n w).eq_empty_or_nonempty with hempty | hne'
    · have hone : (omni n (w ++ [i])).card ≤ 1 := by
        rw [hempty] at hcard; simpa using hcard
      obtain ⟨v, hv⟩ := hne
      have := length_ge_of_omni n hv
      simp only [List.length_append, List.length_singleton] at this ⊢
      omega
    · have := ih hne'
      simp only [List.length_append, List.length_singleton]
      omega

/-- Every complete word over the cycle-arc family has length at least `2 n - 2`. -/
theorem cycleArc_lower (hn : 2 ≤ n) {w : List (Fin n)}
    (hw : Complete (wordProduct (cycleArc n) w)) : 2 * n - 2 ≤ w.length := by
  have huniv : omni n w = Finset.univ := Finset.eq_univ_of_forall fun v => (mem_omni n).mpr fun u => hw u v
  have hne : (omni n w).Nonempty := by
    rw [huniv]; exact ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩, Finset.mem_univ _⟩
  have := card_omni_add n hn w hne
  rw [huniv, Finset.card_univ, Fintype.card_fin] at this
  omega

/-- The exponent of the cycle-arc family is exactly `2 n - 2`: the reflexive bound is sharp
at every station count. -/
theorem exponent_cycleArc (hn : 2 ≤ n) : exponent (cycleArc n) = 2 * n - 2 := by
  apply le_antisymm
  · have := exponent_le_two_mul_sub_two (cycleArc_unionSC n)
    rwa [Fintype.card_fin] at this
  · obtain ⟨w, hlen, hw⟩ := exponent_attained (cycleArc_unionSC n)
    rw [← hlen]
    exact cycleArc_lower n hn hw

end CycleArc

/-! ## Arbitrary switching: the reach-set game

The adversary draws any word. A uniform bound exists exactly when every member is strongly
connected, and the exact value is a game on reach sets: from a proper set, one round under
the adversary's letter, then recurse; the fuel `card ι - 1` is never exhausted because a
strongly connected round grows every proper set.
-/

section Switching

variable [DecidableEq ι] [Fintype ι]

omit [DecidableEq ι] [Fintype ι] in
/-- Repeating a graph that is not strongly connected never completes. -/
theorem not_complete_constWord {rel : A → Graph ι} (a : A)
    (h : ¬FairClosure.StronglyConnected (rel a).nbr) (H : ℕ) :
    ¬Complete (prefixProduct (rel ∘ fun _ => a) H) := by
  intro hc
  apply h
  simp only [FairClosure.StronglyConnected]
  intro i j
  have hall : ∀ G ∈ prefixList (rel ∘ fun _ => a) H, G = rel a := by
    intro G hG
    obtain ⟨_, _, rfl⟩ := mem_segment.mp hG
    rfl
  exact (product_le_union (hc i j)).mono fun x y ⟨G, hG, he⟩ => by
    rw [hall G hG] at he
    exact he

/-- A uniform horizon over every infinite word exists exactly when every member is strongly
connected. -/
theorem uniform_iff_all_sc (rel : A → Graph ι) :
    (∃ H, ∀ α : ℕ → A, Complete (prefixProduct (rel ∘ α) H)) ↔ AllSC rel := by
  constructor
  · rintro ⟨H, hH⟩ a
    by_contra hsc
    exact not_complete_constWord a hsc H (hH fun _ => a)
  · intro hsc
    refine ⟨Fintype.card ι - 1, fun α => ?_⟩
    refine complete_of_stronglyConnected (fun G hG => ?_) (by simp; omega)
    obtain ⟨j, _, rfl⟩ := mem_segment.mp hG
    exact hsc _

omit [DecidableEq ι] [Fintype ι] in
/-- The first round of a prefix, then the prefix of the shifted sequence. -/
theorem prefixList_succ_head (G : ℕ → Graph ι) (t : ℕ) :
    prefixList G (t + 1) = G 0 :: prefixList (fun j => G (j + 1)) t := by
  change prefixList G (t + 1) = G 0 :: prefixList (shiftWord G) t
  simp [TemporalExchange.segment, List.range_succ_eq_map, List.map_map, Function.comp_def]

variable [Fintype A]

/-- The reach-set game with fuel: from a proper set, one round under the worst letter. -/
def game (rel : A → Graph ι) : ℕ → Finset ι → ℕ
  | 0, _ => 0
  | k + 1, X =>
    if X = Finset.univ then 0 else 1 + Finset.univ.sup fun a => game rel k (image (rel a) X)

theorem game_univ (rel : A → Graph ι) (k : ℕ) : game rel k Finset.univ = 0 := by
  cases k <;> simp [game]

theorem game_le (rel : A → Graph ι) (k : ℕ) (X : Finset ι) : game rel k X ≤ k := by
  induction k generalizing X with
  | zero => simp [game]
  | succ k ih =>
    simp only [game]
    split_ifs
    · omega
    · have : (Finset.univ.sup fun a => game rel k (image (rel a) X)) ≤ k :=
        Finset.sup_le fun a _ => ih _
      omega

/-- Reach sets only grow along a prefix. -/
theorem iterImage_prefix_mono (G : ℕ → Graph ι) {h h' : ℕ} (hh : h ≤ h') (X : Finset ι) :
    iterImage (prefixList G h) X ⊆ iterImage (prefixList G h') X :=
  iterImage_segment_mono G 0 hh X

/-- Under every word, the game value's prefix fills the reach set. -/
theorem game_fills {rel : A → Graph ι} (hsc : AllSC rel) :
    ∀ (k : ℕ) (X : Finset ι) (α : ℕ → A), X.Nonempty → Fintype.card ι ≤ X.card + k →
      iterImage (prefixList (rel ∘ α) (game rel k X)) X = Finset.univ := by
  intro k
  induction k with
  | zero =>
    intro X α _ hcard
    simpa [game] using eq_univ_of_card_le hcard
  | succ k ih =>
    intro X α hne hcard
    by_cases hX : X = Finset.univ
    · simp [game, hX]
    · simp only [game, hX, ↓reduceIte]
      have hX'ne : (image (rel (α 0)) X).Nonempty := hne.mono (subset_image _ _)
      have hlt : X.card < Fintype.card ι := by
        rw [← Finset.card_univ]
        exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hX)
      have hgrow := card_iterImage_ge (scUnion_singleton.mpr (hsc (α 0))) hne
      rw [iterImage_cons, iterImage_nil, min_eq_right (by omega)] at hgrow
      have hih := ih (image (rel (α 0)) X) (shiftWord α) hX'ne (by omega)
      rw [Nat.add_comm, prefixList_succ_head, iterImage_cons]
      have hle : game rel k (image (rel (α 0)) X) ≤
          Finset.univ.sup fun a => game rel k (image (rel a) X) :=
        Finset.le_sup (f := fun a => game rel k (image (rel a) X)) (Finset.mem_univ (α 0))
      have hmono := iterImage_prefix_mono (rel ∘ shiftWord α) hle (image (rel (α 0)) X)
      rw [hih] at hmono
      exact Finset.univ_subset_iff.mp (by simpa [shiftWord, Function.comp_def] using hmono)

/-- Some word attains the game value: one round short, the reach set is proper. -/
theorem game_attained [Nonempty A] (rel : A → Graph ι) :
    ∀ (k : ℕ) (X : Finset ι), ∃ α : ℕ → A,
      game rel k X ≠ 0 → iterImage (prefixList (rel ∘ α) (game rel k X - 1)) X ≠ Finset.univ := by
  intro k
  induction k with
  | zero => intro X; exact ⟨fun _ => Classical.arbitrary A, by simp [game]⟩
  | succ k ih =>
    intro X
    by_cases hX : X = Finset.univ
    · exact ⟨fun _ => Classical.arbitrary A, by simp [game, hX]⟩
    · obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        fun a => game rel k (image (rel a) X)
      obtain ⟨α', hα'⟩ := ih (image (rel a) X)
      refine ⟨consWord a α', fun _ => ?_⟩
      simp only [game, hX, ↓reduceIte, ha, Nat.add_sub_cancel_left]
      cases hg : game rel k (image (rel a) X) with
      | zero => simpa using hX
      | succ m =>
        rw [prefixList_succ_head, iterImage_cons]
        simp only [Function.comp_apply, consWord_zero, consWord_succ]
        have := hα' (by omega)
        rwa [hg, Nat.add_sub_cancel] at this

/-- The adversarial horizon under arbitrary switching: the largest game value over source
stations, with fuel `card ι - 1`. -/
def switchingHorizon (rel : A → Graph ι) : ℕ :=
  Finset.univ.sup fun p => game rel (Fintype.card ι - 1) {p}

theorem switchingHorizon_le (rel : A → Graph ι) : switchingHorizon rel ≤ Fintype.card ι - 1 :=
  Finset.sup_le fun _ _ => game_le rel _ _

/-- Every word completes within the switching horizon. -/
theorem complete_of_switchingHorizon {rel : A → Graph ι} (hsc : AllSC rel) (α : ℕ → A) :
    Complete (prefixProduct (rel ∘ α) (switchingHorizon rel)) := by
  intro u v
  have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨u⟩
  have hfill := game_fills hsc (Fintype.card ι - 1) {u} α (Finset.singleton_nonempty u)
    (by simp; omega)
  have hle : game rel (Fintype.card ι - 1) {u} ≤ switchingHorizon rel :=
    Finset.le_sup (f := fun p => game rel (Fintype.card ι - 1) {p}) (Finset.mem_univ u)
  have hmono := iterImage_prefix_mono (rel ∘ α) hle {u}
  rw [hfill] at hmono
  obtain ⟨a, ha, hav⟩ := mem_iterImage.mp (hmono (Finset.mem_univ v))
  exact (Finset.mem_singleton.mp ha) ▸ hav

/-- Some word is not complete one round before the switching horizon. -/
theorem not_complete_before_switchingHorizon [Nonempty A] [Nonempty ι] (rel : A → Graph ι)
    (hpos : switchingHorizon rel ≠ 0) :
    ∃ α : ℕ → A, ¬Complete (prefixProduct (rel ∘ α) (switchingHorizon rel - 1)) := by
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun p => game rel (Fintype.card ι - 1) {p}
  obtain ⟨α, hα⟩ := game_attained rel (Fintype.card ι - 1) {p}
  refine ⟨α, fun hc => ?_⟩
  unfold switchingHorizon at hpos hc
  rw [hp] at hpos hc
  refine hα hpos (Finset.eq_univ_of_forall fun v => mem_iterImage.mpr ⟨p, Finset.mem_singleton_self p, ?_⟩)
  exact hc p v

/-- The exact adversarial horizon under arbitrary switching is the switching game value:
every word completes by it, and some word does not complete one round earlier. -/
theorem switching_horizon_exact [Nonempty A] [Nonempty ι] {rel : A → Graph ι} (hsc : AllSC rel) :
    (∀ α : ℕ → A, Complete (prefixProduct (rel ∘ α) (switchingHorizon rel))) ∧
      (switchingHorizon rel ≠ 0 →
        ∃ α : ℕ → A, ¬Complete (prefixProduct (rel ∘ α) (switchingHorizon rel - 1))) :=
  ⟨complete_of_switchingHorizon hsc, not_complete_before_switchingHorizon rel⟩

end Switching

/-! ## Sources: why one reach set suffices

The adversarial supremum over words commutes with the maximum over source stations, because
the station set is finite. The favourable minimum does not: one word must serve every source,
so favourable search keeps a relation.
-/

/-- The supremum over words of the maximum over sources is the maximum over sources of the
per-source supremum. -/
theorem iSup_finset_sup_comm {W : Type*} {β : Type*} [Fintype β] (f : W → β → ℕ∞) :
    ⨆ α : W, Finset.univ.sup (f α) = Finset.univ.sup fun p => ⨆ α : W, f α p :=
  le_antisymm
    (iSup_le fun α => Finset.sup_mono_fun fun p _ => le_iSup (fun α => f α p) α)
    (Finset.sup_le fun p _ => iSup_mono fun α => Finset.le_sup (f := f α) (Finset.mem_univ p))

/-! ## Words with a period

The enumeration of the alphabet, repeated, hits every letter within `card A` rounds of any
round. It is the fair word behind every existence claim, and a finite prefix followed by it
is a fair word with that prefix.
-/

section Periodic

variable [Fintype A] [Nonempty A]

/-- The alphabet, enumerated and repeated. -/
noncomputable def enumWord : ℕ → A := fun t =>
  (Finset.univ : Finset A).toList.getD (t % Fintype.card A) (Classical.arbitrary A)

/-- Every letter occurs within `card A` rounds of every round. -/
theorem enumWord_hits (a : A) (t : ℕ) : ∃ j < Fintype.card A, enumWord (t + j) = a := by
  set l := (Finset.univ : Finset A).toList with hl
  have hlen : l.length = Fintype.card A := by rw [hl, Finset.length_toList, Finset.card_univ]
  have hpos : 0 < Fintype.card A := Fintype.card_pos
  obtain ⟨i, hi, hia⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr (Finset.mem_univ a) : a ∈ l)
  rw [hlen] at hi
  set L := Fintype.card A with hL
  refine ⟨(i + L - t % L) % L, Nat.mod_lt _ hpos, ?_⟩
  have hmod : (t + (i + L - t % L) % L) % L = i := by
    rw [Nat.add_mod_mod, ← Nat.mod_add_mod]
    have : t % L + (i + L - t % L) = i + L := by
      have := Nat.mod_lt t hpos
      omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  show l.getD ((t + (i + L - t % L) % L) % L) _ = a
  rw [hmod, List.getD_eq_getElem _ _ (by omega)]
  exact hia

/-- A finite prefix, then the enumeration. -/
noncomputable def withPrefix (β : ℕ → A) : ℕ → (ℕ → A)
  | 0 => enumWord
  | H + 1 => consWord (β 0) (withPrefix (shiftWord β) H)

theorem withPrefix_lt (β : ℕ → A) {H t : ℕ} (ht : t < H) : withPrefix β H t = β t := by
  induction H generalizing β t with
  | zero => omega
  | succ H ih =>
    cases t with
    | zero => simp [withPrefix]
    | succ t =>
      simp only [withPrefix, consWord_succ]
      simpa using ih (β := shiftWord β) (t := t) (by omega)

private theorem withPrefix_ge (β : ℕ → A) {H t : ℕ} (ht : H ≤ t) :
    withPrefix β H t = enumWord (t - H) := by
  induction H generalizing β t with
  | zero => simp [withPrefix]
  | succ H ih =>
    cases t with
    | zero => omega
    | succ t =>
      simp only [withPrefix, consWord_succ]
      rw [ih (β := shiftWord β) (t := t) (by omega)]
      congr 1
      omega

omit [Fintype A] [Nonempty A] in
/-- Prefixes of sequences that agree on the prefix are equal. -/
theorem prefixList_congr {G G' : ℕ → Graph ι} {H : ℕ} (h : ∀ t < H, G t = G' t) :
    prefixList G H = prefixList G' H := by
  simp only [prefixList, TemporalExchange.segment, Nat.zero_add]
  exact List.map_congr_left fun t ht => h t (List.mem_range.mp ht)

end Periodic

/-! ## Bounded recurrence

Every letter in every window of `B` rounds, with a strongly connected union: every window's
union is the static union, so the sliding and aligned bounds of the temporal-exchange layer
apply. The discipline is satisfiable exactly when the alphabet fits the window.
-/

section Recurrence

variable [DecidableEq ι] [Fintype ι]

/-- Every letter occurs in every window of `B` consecutive rounds. -/
def SlidingRecurrent (B : ℕ) (α : ℕ → A) : Prop := ∀ t (a : A), ∃ j < B, α (t + j) = a

/-- Every letter occurs in every aligned block of `B` rounds. -/
def AlignedRecurrent (B : ℕ) (α : ℕ → A) : Prop := ∀ i (a : A), ∃ j < B, α (i * B + j) = a

/-- The reach set from `p` after the first `t` declared rounds. -/
def reachAt (rel : A → Graph ι) (α : ℕ → A) (p : ι) (t : ℕ) : Finset ι :=
  iterImage (prefixList (rel ∘ α) t) {p}

@[simp]
theorem reachAt_zero (rel : A → Graph ι) (α : ℕ → A) (p : ι) : reachAt rel α p 0 = {p} := rfl

/-- Splitting a prefix splits its reach computation at the same round. -/
theorem reachAt_add (rel : A → Graph ι) (α : ℕ → A) (p : ι) (t h : ℕ) :
    reachAt rel α p (t + h) =
      iterImage (TemporalExchange.segment (rel ∘ α) t h) (reachAt rel α p t) := by
  simp only [reachAt, prefixList, TemporalExchange.segment_add, Nat.zero_add, iterImage_append]

/-- Reach sets grow with the observed prefix. -/
theorem reachAt_mono (rel : A → Graph ι) (α : ℕ → A) (p : ι) :
    Monotone (fun t => reachAt rel α p t) := fun _ _ h =>
  iterImage_prefix_mono (rel ∘ α) h {p}

/-- One more round applies that round's declared relation. -/
theorem reachAt_succ (rel : A → Graph ι) (α : ℕ → A) (p : ι) (t : ℕ) :
    reachAt rel α p (t + 1) = image (rel (α t)) (reachAt rel α p t) := by
  rw [reachAt_add]
  simp [TemporalExchange.segment]

/-- A prefix is incomplete exactly when some source still has a proper reach set. -/
theorem not_complete_iff_exists_reachAt_ne_univ (rel : A → Graph ι) (α : ℕ → A) (t : ℕ) :
    ¬Complete (prefixProduct (rel ∘ α) t) ↔ ∃ p, reachAt rel α p t ≠ Finset.univ := by
  constructor
  · intro hnot
    by_contra hnone
    push Not at hnone
    apply hnot
    intro u v
    have hv : v ∈ reachAt rel α u t := by rw [hnone u]; exact Finset.mem_univ v
    obtain ⟨p, hp, huv⟩ := mem_iterImage.mp hv
    exact (Finset.mem_singleton.mp hp) ▸ huv
  · rintro ⟨p, hp⟩ hcomplete
    apply hp
    exact Finset.eq_univ_of_forall fun v =>
      mem_iterImage.mpr ⟨p, Finset.mem_singleton_self p, hcomplete p v⟩

/-- A source whose reach rank grows once per recurrence block and nowhere earlier. -/
def SlidingCeilingRank (rel : A → Graph ι) (α : ℕ → A) (B : ℕ) : Prop :=
  ∃ p,
    (∀ i : Fin (Fintype.card ι), (reachAt rel α p (i * B)).card = i + 1) ∧
      ∀ i : Fin (Fintype.card ι - 1), ∀ j : Fin B,
        (reachAt rel α p (i * B + j)).card = i + 1

/-- Reach from `p` under repeated use of one declared letter. -/
def letterReach (rel : A → Graph ι) (a : A) (p : ι) (t : ℕ) : Finset ι :=
  iterImage (List.replicate t (rel a)) {p}

@[simp]
theorem letterReach_zero (rel : A → Graph ι) (a : A) (p : ι) : letterReach rel a p 0 = {p} := rfl

/-- One more repetition applies the fixed letter once. -/
theorem letterReach_succ (rel : A → Graph ι) (a : A) (p : ι) (t : ℕ) :
    letterReach rel a p (t + 1) = image (rel a) (letterReach rel a p t) := by
  simp [letterReach, List.replicate_succ', iterImage_append]

/-- One label grows a singleton chain; every other label fixes its proper prefixes. -/
def SlidingCeilingChain (rel : A → Graph ι) : Prop :=
  ∃ p a,
    (∀ i : Fin (Fintype.card ι), (letterReach rel a p i).card = i + 1) ∧
      ∀ i : Fin (Fintype.card ι - 1), ∀ b, b ≠ a →
        image (rel b) (letterReach rel a p i) = letterReach rel a p i

/-- An extensive sequence that grows within every `B` steps has a unique cardinality
profile when it remains proper until the last round of the universal bound. -/
theorem slow_card_profile {n B : ℕ} (hn : 2 ≤ n) (hB : 0 < B) (c : ℕ → ℕ)
    (hle : ∀ t, c t ≤ n) (hmono : Monotone c)
    (hstep : ∀ t, min n (c t + 1) ≤ c (t + B)) (hzero : c 0 = 1)
    (hslow : c ((n - 1) * B - 1) < n) :
    (∀ i < n, c (i * B) = i + 1) ∧
      ∀ i < n - 1, ∀ j < B, c (i * B + j) = i + 1 := by
  have iterate : ∀ t k, min n (c t + k) ≤ c (t + k * B) := by
    intro t k
    induction k with
    | zero => simp
    | succ k ih =>
      have hs := hstep (t + k * B)
      rw [show t + (k + 1) * B = (t + k * B) + B by
        simp [Nat.add_mul, Nat.add_assoc]]
      by_cases hk : n ≤ c t + k
      · rw [min_eq_left hk] at ih
        have hfull : c (t + k * B) = n := le_antisymm (hle _) ih
        rw [hfull] at hs
        rw [min_eq_left (by omega)]
        simpa using hs
      · rw [min_eq_right (by omega)] at ih
        exact (min_le_min le_rfl (by omega)).trans hs
  have lower (i : ℕ) (hi : i < n) : i + 1 ≤ c (i * B) := by
    have hlo := iterate 0 i
    rw [hzero, Nat.zero_add, min_eq_right (by omega)] at hlo
    simpa [Nat.add_comm] using hlo
  have upper (i : ℕ) (hi : i < n - 1) (j : ℕ) (hj : j < B) :
      c (i * B + j) ≤ i + 1 := by
    by_contra hnot
    have hhigh : i + 2 ≤ c (i * B + j) := by omega
    have hsub : i + 2 + (n - i - 2) = n := by omega
    have hgrow := iterate (i * B + j) (n - i - 2)
    rw [min_eq_left (by omega)] at hgrow
    have htime : i * B + j + (n - i - 2) * B ≤ (n - 1) * B - 1 := by
      have hfactor : i + (n - i - 2) = n - 2 := by omega
      have hnsub : n - 1 = (n - 2) + 1 := by omega
      rw [hnsub, Nat.add_mul]
      simp only [one_mul]
      rw [← hfactor, Nat.add_mul]
      omega
    have hfinal := hmono htime
    omega
  constructor
  · intro i hi
    apply le_antisymm
    · by_cases hilast : i < n - 1
      · simpa using upper i hilast 0 hB
      · have := hle (i * B)
        omega
    · exact lower i hi
  · intro i hi j hj
    apply le_antisymm
    · exact upper i hi j hj
    · exact (lower i (by omega)).trans (hmono (Nat.le_add_right (i * B) j))

omit [DecidableEq ι] [Fintype ι] in
/-- A window that carries every letter has the static union's connectivity. -/
theorem scUnion_segment_of_hits {rel : A → Graph ι} (hsc : UnionSC rel) {α : ℕ → A} {k B : ℕ}
    (hits : ∀ a : A, ∃ j < B, α (k + j) = a) : SCUnion (TemporalExchange.segment (rel ∘ α) k B) :=
  fun u v => (hsc u v).mono fun _ _ ⟨a, he⟩ => by
    obtain ⟨j, hj, hja⟩ := hits a
    exact ⟨rel (α (k + j)), mem_segment.mpr ⟨j, hj, rfl⟩, hja ▸ he⟩

/-- Attaining the sliding upper bound forces the unique slow reach-rank profile. -/
theorem sliding_ceiling_rank [Nontrivial ι] {rel : A → Graph ι} (hsc : UnionSC rel) {B : ℕ}
    (hB : 0 < B) {α : ℕ → A} (hrec : SlidingRecurrent B α)
    (hslow : ¬Complete (prefixProduct (rel ∘ α) ((Fintype.card ι - 1) * B - 1))) :
    SlidingCeilingRank rel α B := by
  obtain ⟨p, hp⟩ := (not_complete_iff_exists_reachAt_ne_univ rel α _).mp hslow
  let c : ℕ → ℕ := fun t => (reachAt rel α p t).card
  have hle (t : ℕ) : c t ≤ Fintype.card ι := by
    simpa [c] using Finset.card_le_univ (reachAt rel α p t)
  have hmono : Monotone c := fun _ _ h =>
    Finset.card_le_card (reachAt_mono rel α p h)
  have hstep (t : ℕ) : min (Fintype.card ι) (c t + 1) ≤ c (t + B) := by
    have hne : (reachAt rel α p t).Nonempty := by
      exact (Finset.singleton_nonempty p).mono (reachAt_mono rel α p (Nat.zero_le t))
    have hgrow := card_iterImage_ge (scUnion_segment_of_hits hsc (hrec t)) hne
    rw [← reachAt_add] at hgrow
    exact hgrow
  have hzero : c 0 = 1 := by simp [c]
  have hproper : c ((Fintype.card ι - 1) * B - 1) < Fintype.card ι := by
    rw [← Finset.card_univ]
    exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hp)
  obtain ⟨hboundary, hinterior⟩ :=
    slow_card_profile (by exact Fintype.one_lt_card) hB c hle hmono hstep hzero hproper
  exact ⟨p, fun i => hboundary i i.isLt, fun i j => hinterior i i.isLt j j.isLt⟩

/-- Every sliding-ceiling word uses one fixed growth label; all other labels fix each
proper chain prefix. A nontrivial delay needs a second declared label. -/
theorem sliding_ceiling_chain [Fintype A] [Nontrivial ι] {rel : A → Graph ι} (hsc : UnionSC rel)
    {B : ℕ} (hB : 0 < B) {α : ℕ → A} (hrec : SlidingRecurrent B α)
    (hslow : ¬Complete (prefixProduct (rel ∘ α) ((Fintype.card ι - 1) * B - 1))) :
    (B = 1 ∨ 2 ≤ Fintype.card A) ∧ SlidingCeilingChain rel := by
  obtain ⟨p, hboundary, hinterior⟩ := sliding_ceiling_rank hsc hB hrec hslow
  have block_eq (i : ℕ) (hi : i < Fintype.card ι - 1) (j : ℕ) (hj : j < B) :
      reachAt rel α p (i * B + j) = reachAt rel α p (i * B) := by
    apply (Finset.eq_of_subset_of_card_le (reachAt_mono rel α p (Nat.le_add_right _ j)) ?_).symm
    rw [hinterior ⟨i, hi⟩ ⟨j, hj⟩, hboundary ⟨i, by omega⟩]
  let active : ℕ → A := fun i => α ((i + 1) * B - 1)
  have active_step (i : ℕ) (hi : i < Fintype.card ι - 1) :
      image (rel (active i)) (reachAt rel α p (i * B)) =
        reachAt rel α p ((i + 1) * B) := by
    have hlast : (i + 1) * B - 1 = i * B + (B - 1) := by
      rw [Nat.add_mul]
      simp only [one_mul]
      omega
    simp only [active]
    rw [hlast, ← block_eq i hi (B - 1) (by omega), ← reachAt_succ]
    congr 1
    rw [Nat.add_mul]
    simp only [one_mul]
    omega
  have inactive_step (i : ℕ) (hi : i < Fintype.card ι - 1) (b : A)
      (hb : b ≠ active i) :
      image (rel b) (reachAt rel α p (i * B)) = reachAt rel α p (i * B) := by
    obtain ⟨j, hj, hα⟩ := hrec (i * B) b
    have hjlast : j ≠ B - 1 := by
      intro h
      apply hb
      simp only [active]
      rw [← hα, h]
      congr 1
      rw [Nat.add_mul]
      simp only [one_mul]
      omega
    have hjnext : j + 1 < B := by omega
    calc
      image (rel b) (reachAt rel α p (i * B)) =
          image (rel (α (i * B + j))) (reachAt rel α p (i * B)) := by rw [hα]
      _ = image (rel (α (i * B + j))) (reachAt rel α p (i * B + j)) := by
        rw [block_eq i hi j hj]
      _ = reachAt rel α p (i * B + j + 1) := (reachAt_succ rel α p _).symm
      _ = reachAt rel α p (i * B) := by
        rw [show i * B + j + 1 = i * B + (j + 1) by omega, block_eq i hi _ hjnext]
  have consecutive (i : ℕ) (hi : i + 1 < Fintype.card ι - 1) :
      active i = active (i + 1) := by
    obtain ⟨j, hj, hα⟩ := hrec ((i + 1) * B - 1) (active (i + 1))
    by_cases hjzero : j = 0
    · rw [hjzero, Nat.add_zero] at hα
      exact hα
    · have hroundpos : 0 < (i + 1) * B := Nat.mul_pos (by omega) hB
      have hoffset : (i + 1) * B - 1 + j = (i + 1) * B + (j - 1) := by omega
      have hfix :
          image (rel (active (i + 1))) (reachAt rel α p ((i + 1) * B)) =
            reachAt rel α p ((i + 1) * B) := by
        calc
          image (rel (active (i + 1))) (reachAt rel α p ((i + 1) * B)) =
              image (rel (α ((i + 1) * B - 1 + j)))
                (reachAt rel α p ((i + 1) * B)) := by rw [hα]
          _ = image (rel (α ((i + 1) * B - 1 + j)))
                (reachAt rel α p ((i + 1) * B + (j - 1))) := by
              rw [block_eq (i + 1) hi (j - 1) (by omega)]
          _ = reachAt rel α p ((i + 1) * B - 1 + j + 1) := by
              rw [hoffset]
              exact (reachAt_succ rel α p _).symm
          _ = reachAt rel α p ((i + 1) * B) := by
              rw [show (i + 1) * B - 1 + j + 1 = (i + 1) * B + j by omega,
                block_eq (i + 1) hi j hj]
      have heq : reachAt rel α p ((i + 2) * B) = reachAt rel α p ((i + 1) * B) :=
        (active_step (i + 1) hi).symm.trans hfix
      have hcardNext : (reachAt rel α p ((i + 2) * B)).card = i + 3 := by
        simpa using hboundary ⟨i + 2, by omega⟩
      have hcardCurrent : (reachAt rel α p ((i + 1) * B)).card = i + 2 := by
        simpa using hboundary ⟨i + 1, by omega⟩
      rw [heq, hcardCurrent] at hcardNext
      omega
  have active_const (i : ℕ) (hi : i < Fintype.card ι - 1) : active i = active 0 := by
    induction i with
    | zero => rfl
    | succ i ih => exact (consecutive i (by omega)).symm.trans (ih (by omega))
  have hdelay : B = 1 ∨ 2 ≤ Fintype.card A := by
    by_cases hBone : B = 1
    · exact Or.inl hBone
    · right
      have hzero : 0 < Fintype.card ι - 1 := by have := Fintype.one_lt_card (α := ι); omega
      have hαne : α 0 ≠ active 0 := by
        intro heq
        have hfix : image (rel (active 0)) (reachAt rel α p 0) = reachAt rel α p 0 := by
          rw [← heq, ← reachAt_succ]
          simpa using block_eq 0 hzero 1 (by omega)
        have hgrow : image (rel (active 0)) (reachAt rel α p 0) = reachAt rel α p B := by
          simpa using active_step 0 hzero
        have heq' := hgrow.symm.trans hfix
        have hcardOne : (reachAt rel α p B).card = 2 := by
          simpa using hboundary ⟨1, Fintype.one_lt_card⟩
        have hcardZero : (reachAt rel α p 0).card = 1 := by
          simpa only [Fin.val_zero, zero_mul, zero_add] using
            hboundary ⟨0, Fintype.card_pos⟩
        rw [heq', hcardZero] at hcardOne
        omega
      haveI : Nontrivial A := ⟨⟨α 0, active 0, hαne⟩⟩
      exact Fintype.one_lt_card
  have active_iter (i : ℕ) (hi : i < Fintype.card ι) :
      letterReach rel (active 0) p i = reachAt rel α p (i * B) := by
    induction i with
    | zero => simp [letterReach]
    | succ i ih =>
      rw [letterReach_succ, ih (by omega), ← active_const i (by omega)]
      exact active_step i (by omega)
  refine ⟨hdelay, p, active 0, ?_, ?_⟩
  · intro i
    rw [active_iter i i.isLt]
    exact hboundary i
  · intro i b hb
    rw [active_iter i (by omega)]
    apply inactive_step i i.isLt b
    exact fun h => hb (h.trans (active_const i i.isLt))

/-- Sliding recurrence with a strongly connected union completes within `(card ι - 1) B`. -/
theorem sliding_complete {rel : A → Graph ι} (hsc : UnionSC rel) {B : ℕ} {α : ℕ → A}
    (hrec : SlidingRecurrent B α) :
    Complete (prefixProduct (rel ∘ α) ((Fintype.card ι - 1) * B)) :=
  complete_of_window (rel ∘ α) (fun k => scUnion_segment_of_hits hsc (hrec k)) (by omega)

/-- Aligned recurrence with a strongly connected union completes within `card ι * B - 1`
rounds from any round. -/
theorem aligned_complete [Nonempty ι] {rel : A → Graph ι} (hsc : UnionSC rel) {B : ℕ} (hB : 0 < B)
    {α : ℕ → A} (hrec : AlignedRecurrent B α) (k : ℕ) :
    Complete (product (TemporalExchange.segment (rel ∘ α) k (Fintype.card ι * B - 1))) := by
  have hpos : 0 < Fintype.card ι := Fintype.card_pos
  have := complete_of_aligned (rel ∘ α) hB (fun i => scUnion_segment_of_hits hsc (hrec i))
    (n := Fintype.card ι - 1) (by omega) k
  rwa [Nat.sub_add_cancel hpos] at this

omit [DecidableEq ι] [Fintype ι] in
/-- A sliding-recurrent word exists exactly when the alphabet fits the window. -/
theorem slidingRecurrent_exists_iff [Fintype A] [Nonempty A] (B : ℕ) :
    (∃ α : ℕ → A, SlidingRecurrent B α) ↔ Fintype.card A ≤ B := by
  classical
  constructor
  · rintro ⟨α, hα⟩
    have hsub : (Finset.univ : Finset A) ⊆ ((List.range B).map α).toFinset := by
      intro a _
      obtain ⟨j, hj, hja⟩ := hα 0 a
      rw [Nat.zero_add] at hja
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, hja⟩)
    calc Fintype.card A = (Finset.univ : Finset A).card := Finset.card_univ.symm
      _ ≤ ((List.range B).map α).toFinset.card := Finset.card_le_card hsub
      _ ≤ ((List.range B).map α).length := List.toFinset_card_le _
      _ = B := by simp
  · intro hB
    refine ⟨enumWord, fun t a => ?_⟩
    obtain ⟨j, hj, hja⟩ := enumWord_hits a t
    exact ⟨j, lt_of_lt_of_le hj hB, hja⟩

end Recurrence

/-! ## Fair recurrence

Every letter infinitely often, no gap bound. Eventual completeness from every start is
exactly the union's strong connectivity; a uniform deadline over fair words is exactly every
member's strong connectivity, and then the deadline is the switching game value.
-/

section Fair

variable [DecidableEq ι] [Fintype ι]

/-- Every letter occurs at or after every round. -/
def Fair (α : ℕ → A) : Prop := ∀ (a : A) (t : ℕ), ∃ t', t ≤ t' ∧ α t' = a

omit [DecidableEq ι] [Fintype ι] in
theorem enumWord_fair [Fintype A] [Nonempty A] : Fair (enumWord (A := A)) := fun a t => by
  obtain ⟨j, _, hja⟩ := enumWord_hits a t
  exact ⟨t + j, Nat.le_add_right t j, hja⟩

omit [DecidableEq ι] [Fintype ι] in
/-- A finite prefix followed by the enumeration is fair. -/
theorem withPrefix_fair [Fintype A] [Nonempty A] (β : ℕ → A) (H : ℕ) : Fair (withPrefix β H) :=
  fun a t => by
    obtain ⟨j, _, hja⟩ := enumWord_hits a (max t H - H)
    refine ⟨max t H + j, le_trans (le_max_left t H) (Nat.le_add_right _ j), ?_⟩
    have hge : H ≤ max t H + j := le_trans (le_max_right t H) (Nat.le_add_right _ j)
    rw [withPrefix_ge _ hge]
    rw [show max t H + j - H = max t H - H + j by have := le_max_right t H; omega]
    exact hja

omit [DecidableEq ι] [Fintype ι] in
/-- A prefix product over the set lies in the static union's closure. -/
theorem prefixProduct_le_union (rel : A → Graph ι) (α : ℕ → A) {H : ℕ} {u v : ι}
    (h : prefixProduct (rel ∘ α) H u v) : ReflTransGen (Union rel) u v :=
  (product_le_union h).mono fun _ _ ⟨_, hG, he⟩ => by
    obtain ⟨j, _, rfl⟩ := mem_segment.mp hG
    exact ⟨α (0 + j), he⟩

omit [DecidableEq ι] [Fintype ι] in
/-- Under fairness and a strongly connected union, every tail union is strongly connected. -/
theorem tailSC_of_fair {rel : A → Graph ι} (hsc : UnionSC rel) {α : ℕ → A} (hfair : Fair α) :
    TailSC (rel ∘ α) := fun k u v =>
  (hsc u v).mono fun _ _ ⟨a, he⟩ => by
    obtain ⟨t, hkt, hta⟩ := hfair a k
    exact ⟨t, hkt, by rw [Function.comp_apply, hta]; exact he⟩

/-- Every fair word eventually completes from every start exactly when the union is strongly
connected. -/
theorem fair_eventually_complete_iff [Fintype A] [Nonempty A] (rel : A → Graph ι) :
    (∀ α : ℕ → A, Fair α → ∀ k, ∃ h, Complete (product (TemporalExchange.segment (rel ∘ α) k h))) ↔
      UnionSC rel := by
  constructor
  · intro h u v
    obtain ⟨t, ht⟩ := h enumWord enumWord_fair 0
    exact prefixProduct_le_union rel enumWord (ht u v)
  · intro hsc α hfair
    exact (tailSC_iff_eventually_complete _).mp (tailSC_of_fair hsc hfair)

/-- A uniform deadline over fair words exists exactly when every member is strongly connected. -/
theorem fair_uniform_iff_all_sc [Fintype A] [Nonempty A] (rel : A → Graph ι) :
    (∃ H, ∀ α : ℕ → A, Fair α → Complete (prefixProduct (rel ∘ α) H)) ↔ AllSC rel := by
  constructor
  · rintro ⟨H, hH⟩ a
    by_contra hsc
    apply not_complete_constWord a hsc H
    have hc := hH (withPrefix (fun _ => a) H) (withPrefix_fair (fun _ => a) H)
    rwa [prefixProduct, prefixList_congr (G' := rel ∘ fun _ => a)
      (fun t ht => by simp [withPrefix_lt _ ht])] at hc
  · intro hsc
    obtain ⟨H, hH⟩ := (uniform_iff_all_sc rel).mpr hsc
    exact ⟨H, fun α _ => hH α⟩

/-- Under fair recurrence with every member strongly connected, the exact deadline is the
switching game value: every fair word completes by it, some fair word not one round earlier. -/
theorem fair_horizon_exact [Fintype A] [Nonempty A] [Nonempty ι] {rel : A → Graph ι}
    (hsc : AllSC rel) :
    (∀ α : ℕ → A, Fair α → Complete (prefixProduct (rel ∘ α) (switchingHorizon rel))) ∧
      (switchingHorizon rel ≠ 0 → ∃ α : ℕ → A, Fair α ∧
        ¬Complete (prefixProduct (rel ∘ α) (switchingHorizon rel - 1))) := by
  refine ⟨fun α _ => complete_of_switchingHorizon hsc α, fun hpos => ?_⟩
  obtain ⟨α, hα⟩ := not_complete_before_switchingHorizon rel hpos
  refine ⟨withPrefix α (switchingHorizon rel - 1), withPrefix_fair _ _, ?_⟩
  rwa [prefixProduct, prefixList_congr (G' := rel ∘ α)
    (fun t ht => by simp [withPrefix_lt α ht])]

end Fair

/-! ## Exhibits

Carriers decided at station count four.

* The singleton directed cycle: every round is strongly connected, so every word satisfies
  the window-union discipline for every `B`, yet the exact horizon is `3 = n - 1`, below
  `(n - 1) B` for `B > 1`: a declared set can lower the discipline's bound.
* The chain and the return arc: neither is strongly connected, every window of two rounds
  under the alternating word carries both, and the horizon is `6 = (n - 1) B`: a declared
  set can attain the discipline's bound with no strongly connected member.
* Set cover on three elements: the least cover has two sets, and the least complete word has
  three letters; the favourable exponent counts covers.
-/

section Exhibits

/-- The directed four-cycle `0 → 1 → 2 → 3 → 0`, the only letter of a singleton set. -/
def cyc4 : Fin 1 → Graph (Fin 4) := fun _ => withSelf ![{3}, {0}, {1}, {2}]

/-- Two rounds of the cycle leave a pair apart, three complete; the switching horizon is
three. -/
theorem cycle4_lowers_window_bound :
    ¬Complete (wordProduct cyc4 [0, 0]) ∧ Complete (wordProduct cyc4 [0, 0, 0]) ∧
      switchingHorizon cyc4 = 3 := by
  decide

/-- The cycle is strongly connected, so every word over the singleton is window-admissible. -/
theorem cycle4_allSC : AllSC cyc4 := fun _ =>
  scUnion_singleton.mp (scUnion_of_subset (fun _ hG => by
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hG
      rcases hG with rfl | rfl | rfl <;> exact List.mem_singleton.mpr rfl)
    (scUnion_of_complete cycle4_lowers_window_bound.2.1))

/-- The chain `0 → 1 → 2 → 3` and the return arc `3 → 0`. -/
def chainArc : Fin 2 → Graph (Fin 4) :=
  ![withSelf ![{3}, ∅, ∅, ∅], withSelf ![∅, {0}, {1}, {2}]]

/-- The return arc at even rounds, the chain at odd rounds. -/
def chainWord : ℕ → Fin 2 := fun t => if t % 2 = 0 then 0 else 1

/-- Every window of two rounds carries both letters. -/
theorem chainWord_sliding : SlidingRecurrent 2 chainWord := by
  intro t a
  fin_cases a
  · rcases Nat.mod_two_eq_zero_or_one t with h | h
    · exact ⟨0, by omega, by simp [chainWord, h]⟩
    · exact ⟨1, by omega, by simp [chainWord]; omega⟩
  · rcases Nat.mod_two_eq_zero_or_one t with h | h
    · exact ⟨1, by omega, by simp [chainWord]; omega⟩
    · exact ⟨0, by omega, by simp [chainWord, h]⟩

/-- Neither letter is strongly connected on its own, the alternating word is not complete at
five rounds, and it is complete at six. -/
theorem chain4_attains_window_bound :
    ¬Complete (product [chainArc 0, chainArc 0, chainArc 0]) ∧
      ¬Complete (product [chainArc 1, chainArc 1, chainArc 1]) ∧
      ¬Complete (prefixProduct (chainArc ∘ chainWord) 5) ∧
      Complete (prefixProduct (chainArc ∘ chainWord) 6) := by
  decide

/-- No member of the chain set is strongly connected. -/
theorem chain4_not_allSC : ¬AllSC chainArc := fun h =>
  chain4_attains_window_bound.1 (complete_of_stronglyConnected
    (fun G hG => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hG
      rcases hG with rfl | rfl | rfl <;> exact h 0)
    (by simp))

/-- Set cover: elements `0, 1, 2`, root `3`; three gathering letters `{0, 1}`, `{1, 2}`,
`{2}` and one broadcasting letter. -/
def cover : Fin 4 → Graph (Fin 4) :=
  ![withSelf ![∅, ∅, ∅, {0, 1}], withSelf ![∅, ∅, ∅, {1, 2}], withSelf ![∅, ∅, ∅, {2}],
    withSelf ![{3}, {3}, {3}, ∅]]

/-- No word of two letters completes; the cover `{0, 1}, {1, 2}` then the broadcast does. -/
theorem cover_words :
    (∀ a b : Fin 4, ¬Complete (wordProduct cover [a, b])) ∧
      (∀ a : Fin 4, ¬Complete (wordProduct cover [a])) ∧
      Complete (wordProduct cover [0, 1, 3]) := by
  decide

/-- The favourable exponent of the set-cover carrier is the least cover size plus one. -/
theorem setCover_exponent : exponent cover = 3 := by
  apply le_antisymm (exponent_le cover_words.2.2)
  refine le_csInf ⟨3, [0, 1, 3], rfl, cover_words.2.2⟩ ?_
  rintro r ⟨w, rfl, hw⟩
  match w, hw with
  | [], hw => exact absurd (hw 0 1) (by decide)
  | [a], hw => exact absurd hw (cover_words.2.1 a)
  | [a, b], hw => exact absurd hw (cover_words.1 a b)
  | _ :: _ :: _ :: _, _ => simp

end Exhibits



/-! ## Axiom footprints -/

/-- info: 'MinervaOrder.DeclaredSet.consWord_zero' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.consWord_zero

/-- info: 'MinervaOrder.DeclaredSet.consWord_succ' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.consWord_succ

/-- info: 'MinervaOrder.DeclaredSet.shiftWord_apply' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.shiftWord_apply

/-- info: 'MinervaOrder.DeclaredSet.wordProduct_le_union' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.wordProduct_le_union

/-- info: 'MinervaOrder.DeclaredSet.not_complete_of_not_unionSC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.not_complete_of_not_unionSC

/-- info: 'MinervaOrder.DeclaredSet.unionSC_of_sc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.unionSC_of_sc

/-- info: 'MinervaOrder.DeclaredSet.unionSC_of_allSC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.unionSC_of_allSC

/-- info: 'MinervaOrder.DeclaredSet.mem_gathered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.mem_gathered

/-- info: 'MinervaOrder.DeclaredSet.mem_spread' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.mem_spread

/-- info: 'MinervaOrder.DeclaredSet.gathered_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.gathered_cons

/-- info: 'MinervaOrder.DeclaredSet.spread_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.spread_append

/-- info: 'MinervaOrder.DeclaredSet.exists_crossing_into' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.exists_crossing_into

/-- info: 'MinervaOrder.DeclaredSet.exists_crossing_out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.exists_crossing_out

/-- info: 'MinervaOrder.DeclaredSet.exists_gather' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.exists_gather

/-- info: 'MinervaOrder.DeclaredSet.exists_spread' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.exists_spread

/-- info: 'MinervaOrder.DeclaredSet.eq_univ_of_card_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.eq_univ_of_card_le

/-- info: 'MinervaOrder.DeclaredSet.exists_complete_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.exists_complete_word

/-- info: 'MinervaOrder.DeclaredSet.primitive_iff_unionSC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.primitive_iff_unionSC

/-- info: 'MinervaOrder.DeclaredSet.exponent_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.exponent_le

/-- info: 'MinervaOrder.DeclaredSet.exponent_le_two_mul_sub_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.exponent_le_two_mul_sub_two

/-- info: 'MinervaOrder.DeclaredSet.exponent_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.exponent_attained

/-- info: 'MinervaOrder.DeclaredSet.product_append_singleton' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.product_append_singleton

/-- info: 'MinervaOrder.DeclaredSet.edge_cycleArc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.edge_cycleArc

/-- info: 'MinervaOrder.DeclaredSet.val_add_one' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.val_add_one

/-- info: 'MinervaOrder.DeclaredSet.cycleArc_unionSC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.cycleArc_unionSC

/-- info: 'MinervaOrder.DeclaredSet.mem_omni' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.mem_omni

/-- info: 'MinervaOrder.DeclaredSet.omni_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.omni_append

/-- info: 'MinervaOrder.DeclaredSet.mem_of_wordProduct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.mem_of_wordProduct

/-- info: 'MinervaOrder.DeclaredSet.length_ge_of_omni' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.length_ge_of_omni

/-- info: 'MinervaOrder.DeclaredSet.card_omni_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.card_omni_add

/-- info: 'MinervaOrder.DeclaredSet.cycleArc_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.cycleArc_lower

/-- info: 'MinervaOrder.DeclaredSet.exponent_cycleArc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.exponent_cycleArc

/-- info: 'MinervaOrder.DeclaredSet.not_complete_constWord' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.not_complete_constWord

/-- info: 'MinervaOrder.DeclaredSet.uniform_iff_all_sc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.uniform_iff_all_sc

/-- info: 'MinervaOrder.DeclaredSet.prefixList_succ_head' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.prefixList_succ_head

/-- info: 'MinervaOrder.DeclaredSet.game_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.game_univ

/-- info: 'MinervaOrder.DeclaredSet.game_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.game_le

/-- info: 'MinervaOrder.DeclaredSet.iterImage_prefix_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.iterImage_prefix_mono

/-- info: 'MinervaOrder.DeclaredSet.game_fills' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.game_fills

/-- info: 'MinervaOrder.DeclaredSet.game_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.game_attained

/-- info: 'MinervaOrder.DeclaredSet.switchingHorizon_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.switchingHorizon_le

/-- info: 'MinervaOrder.DeclaredSet.complete_of_switchingHorizon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.complete_of_switchingHorizon

/-- info: 'MinervaOrder.DeclaredSet.not_complete_before_switchingHorizon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.not_complete_before_switchingHorizon

/-- info: 'MinervaOrder.DeclaredSet.switching_horizon_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.switching_horizon_exact

/-- info: 'MinervaOrder.DeclaredSet.iSup_finset_sup_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.iSup_finset_sup_comm

/-- info: 'MinervaOrder.DeclaredSet.enumWord_hits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.enumWord_hits

/-- info: 'MinervaOrder.DeclaredSet.withPrefix_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.withPrefix_lt

/-- info: 'MinervaOrder.DeclaredSet.prefixList_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.prefixList_congr

/-- info: 'MinervaOrder.DeclaredSet.reachAt_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.reachAt_zero

/-- info: 'MinervaOrder.DeclaredSet.reachAt_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.reachAt_add

/-- info: 'MinervaOrder.DeclaredSet.reachAt_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.reachAt_mono

/-- info: 'MinervaOrder.DeclaredSet.reachAt_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.reachAt_succ

/-- info: 'MinervaOrder.DeclaredSet.not_complete_iff_exists_reachAt_ne_univ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.not_complete_iff_exists_reachAt_ne_univ

/-- info: 'MinervaOrder.DeclaredSet.letterReach_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.letterReach_zero

/-- info: 'MinervaOrder.DeclaredSet.letterReach_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.letterReach_succ

/-- info: 'MinervaOrder.DeclaredSet.slow_card_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.slow_card_profile

/-- info: 'MinervaOrder.DeclaredSet.scUnion_segment_of_hits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.scUnion_segment_of_hits

/-- info: 'MinervaOrder.DeclaredSet.sliding_ceiling_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.sliding_ceiling_rank

/-- info: 'MinervaOrder.DeclaredSet.sliding_ceiling_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.sliding_ceiling_chain

/-- info: 'MinervaOrder.DeclaredSet.sliding_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.sliding_complete

/-- info: 'MinervaOrder.DeclaredSet.aligned_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.aligned_complete

/-- info: 'MinervaOrder.DeclaredSet.slidingRecurrent_exists_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.slidingRecurrent_exists_iff

/-- info: 'MinervaOrder.DeclaredSet.enumWord_fair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.enumWord_fair

/-- info: 'MinervaOrder.DeclaredSet.withPrefix_fair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.withPrefix_fair

/-- info: 'MinervaOrder.DeclaredSet.prefixProduct_le_union' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.prefixProduct_le_union

/-- info: 'MinervaOrder.DeclaredSet.tailSC_of_fair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.tailSC_of_fair

/-- info: 'MinervaOrder.DeclaredSet.fair_eventually_complete_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.fair_eventually_complete_iff

/-- info: 'MinervaOrder.DeclaredSet.fair_uniform_iff_all_sc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.fair_uniform_iff_all_sc

/-- info: 'MinervaOrder.DeclaredSet.fair_horizon_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.fair_horizon_exact

/-- info: 'MinervaOrder.DeclaredSet.cycle4_lowers_window_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.cycle4_lowers_window_bound

/-- info: 'MinervaOrder.DeclaredSet.cycle4_allSC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.cycle4_allSC

/-- info: 'MinervaOrder.DeclaredSet.chainWord_sliding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.chainWord_sliding

/-- info: 'MinervaOrder.DeclaredSet.chain4_attains_window_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.chain4_attains_window_bound

/-- info: 'MinervaOrder.DeclaredSet.chain4_not_allSC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.chain4_not_allSC

/-- info: 'MinervaOrder.DeclaredSet.cover_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.cover_words

/-- info: 'MinervaOrder.DeclaredSet.setCover_exponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DeclaredSet.setCover_exponent
end MinervaOrder.DeclaredSet
