/-
Canonical words, the swap metric, and coherence (S823 intake).

The question. Fixed-skeleton connectivity (S818) joins two basic words
over one executed set by adjacent transpositions. Per-witness reasoning
that composes needs more: a canonical representative per class, an
exact price for reaching it, and coherence, so that a proof carried
along one path does not depend on the path. asked for the cell
structure of the swap graph, a standardization theorem, the set
quotient, the limits beyond antimatroids, and the consequence for
committing to classes. The report's answer: the swap distance is
exactly the number of oppositely ordered pairs; commuting squares and
braid hexagons make the complex simply connected for every finite
antimatroid; a greedy word is the lexicographically least basic word
and target-first bubbling reaches it in exactly the pair count; the set
quotient is the feasible-support type; a simply connected two-complex
need not be a set. This module mechanizes the finite shapes the kernel
can own.

What the module owns:

* the inversion count of rank lists and its exact response to one
  adjacent transposition (`inv_swap`), hence every step between words
  over one support changes the count against a fixed target by exactly
  one (`inversions_adjSwap`);
* the exact swap metric over any union-closed family: a counted path
  from a basic word to a basic target of length exactly the inversion
  count (`exact_path`), and no path is shorter (`Path.inversions_le`);
* the greedy word under a linear order: basic, spanning, and the
  unique lexicographically least basic word over its support
  (`greedy_spec`, `greedy_lex`, `canon_lex_least`);
* target-decreasing normalization: every non-target word has a
  decreasing step (`exists_dec_step`), decreasing chains price
  themselves exactly (`DecPath.inversions_eq`), and the target is the only
  decreasing-normal word (`dec_normal_iff`);
* the support quotient: two basic words are joined by a path exactly
  when they share their support (`connected_iff`), exactly when their
  canonical words agree (`connected_iff_canon_eq`);
* zigzag coherence over any symmetric step relation with a
  height, a unique normal vertex, and coherent decreasing peaks: any
  two zigzags with the same endpoints are homotopic under the declared
  cells, backtracking, and congruence (`coherent`);
* the linear-extension instance: for the ideals of any relation on a
  carrier, a target-decreasing swap is always legal
  (`step_of_decreasing`), decreasing peaks close by a commuting square
  or a braid hexagon (`linext_peak`), so the square-hexagon complex of
  linear extensions is simply connected (`linext_coherent`);
* pivot coherence: one lowering step per vertex that closes with each
  other lowering step is sufficient for zigzag coherence
  (`coherent_pivot`); a cell for each pair is not necessary;
* general coherence over any union-closed family: every basic word
  other than the target has a universal pivot, the swap of the
  target's next letter with its predecessor in the word; it is legal by
  union closure, and it closes with each other lowering swap by one
  square or one hexagon (`word_pivot`). The square-hexagon complex of
  the basic words of every spanned support is simply connected
  (`basic_word_coherent`). Linear extensions are the case of the ideal
  family (`linext_coherent_of_basic_word`);
* prefixes of committed words: when every feasible set is spanned, a
  choice of one basic word per feasible set in which the word of each
  feasible subset is a literal prefix of the word of the larger set
  exists exactly when the feasible sets form a chain
  (`exists_prefixStable_iff`); in a chain each choice has this
  property, and outside a chain no choice has it. For one inclusion
  `A ⊆ X`, the canonical word of `A` is a prefix of the canonical word
  of `X` exactly when `A` is the support of the first `|A|` letters of
  `canon X` (`canon_prefix_iff`); for spanned `A` and `X`,
  `canon A ++ greedy X A` is the least basic word over `X` whose first
  `|A|` letters have support `A` (`relative_lex_least`);
* projection: over an intersection-closed family, under every letter
  order, the canonical word of `X` filtered to a feasible `A ⊆ X` is
  the canonical word of `A` (`canon_filter`; the poset case is
  `linext_canon_filter`). When the empty set is feasible and every
  feasible set is spanned, this property for every letter order is
  exactly intersection closure (`projectionStable_iff`). With a
  feasible carrier that holds every feasible set, it is exactly the
  statement that the feasible sets are the ideals of the family's
  precedence, a partial order on the carrier
  (`projectionStable_iff_ideals`);
* the exhibits, decided: the three-element antimatroid whose word set
  is isometric and not convex in the permutohedron, the endpoint filter
  whose only legal move raises the inversion count so a detour of four
  is forced against a pair count of two, the ten-word endpoint
  filter whose accepted graph is two-regular, the four-letter family in
  which two lowering swaps out of one word lie in no admissible hexagon
  and each closes with the pivot, the two-letter antichain, where no
  choice of words is prefix-stable, and a projection of a canonical
  word of the three-element antimatroid that is not basic.

Non-claims. The square-hexagon coherence theorem for general
antimatroids is proved, not cited: `basic_word_coherent` holds over
every union-closed family at every support with a basic word. It has
no spanning premise, because a basic word of support `X` spans `X`.
 is the source of the pivot argument. Outside linear extensions,
no pairwise peak lemma is claimed: in `peak4`, two lowering swaps out
of one word lie in no admissible cell. The four-element antichain's
two-sphere is topology and is not stated. No Huet-Lévy standardization
is claimed: two decreasing reductions around a hexagon are distinct
paths, homotopic, not equal. Minimality of the countermodels over
smaller carriers is the report's claim. This module does not
instantiate the base machine's fences; here the commitment consequence
is stated for union-closed families with basic words. `FenceBridge`
instantiates them: for a realized skeleton, the run prefixes are the
basic words of an antimatroid, and commitment to canonical words is
sound on them
(`FenceBridge.Skeleton.runPrefix_connected_iff_canon_eq`). No
antimatroid language is claimed for the machine prefixes that check
each observation when it shows, or for runs with a repeated object
receipt. The decagon's
accepted graph is two-regular here; that it is connected, and so one
chordless ten-cycle, is checked by the Rust twin and is not stated.
the actual-extension criterion for prefix-closed languages, its
three verifier contracts, and its remark that one letter order can
make a non-poset family projection-stable are not stated.
-/
import MinervaOrder.FiberConnectivity
import MinervaOrder.FloorFamily

namespace MinervaOrder

namespace CanonicalWords

open FiberConnectivity

variable {α : Type*} [DecidableEq α]

/-! ## Inversions of rank lists

Read a word through the positions of its letters in a target. The
inversion count of the resulting list of naturals is the number of
pairs the word and the target order oppositely. -/

/-- Inversions of a list of naturals: pairs where an earlier entry
exceeds a later one. -/
def inv : List ℕ → ℕ
  | [] => 0
  | a :: l => (l.filter fun b => b < a).length + inv l

theorem inv_cons (a : ℕ) (l : List ℕ) : inv (a :: l) = (l.filter fun b => b < a).length + inv l :=
  rfl

/-- Swapping a descent lowers the count by exactly one. -/
theorem inv_swap {a b : ℕ} (hab : b < a) :
    ∀ p q : List ℕ, inv (p ++ a :: b :: q) = inv (p ++ b :: a :: q) + 1
  | [], q => by
    simp only [List.nil_append, inv_cons]
    have h₁ : (b :: q).filter (fun x => decide (x < a)) = b :: q.filter (fun x => decide (x < a)) :=
      List.filter_cons_of_pos (decide_eq_true hab)
    have h₂ : (a :: q).filter (fun x => decide (x < b)) = q.filter (fun x => decide (x < b)) :=
      List.filter_cons_of_neg (by simpa using not_lt.mpr hab.le)
    rw [h₁, h₂]
    simp only [List.length_cons]
    omega
  | c :: p, q => by
    simp only [List.cons_append, inv_cons]
    rw [inv_swap hab p q]
    have : ((p ++ a :: b :: q).filter fun x => x < c).length =
        ((p ++ b :: a :: q).filter fun x => x < c).length :=
      ((List.Perm.append_left p (List.Perm.swap b a q)).filter _).length_eq
    omega

/-- A strictly increasing list has no inversions. -/
theorem inv_eq_zero_of_pairwise : ∀ {l : List ℕ}, l.Pairwise (· < ·) → inv l = 0
  | [], _ => rfl
  | a :: l, h => by
    rw [List.pairwise_cons] at h
    rw [inv_cons, inv_eq_zero_of_pairwise h.2, Nat.add_zero, List.length_eq_zero_iff,
      List.filter_eq_nil_iff]
    intro b hb
    simpa using not_lt.mpr (h.1 b hb).le

/-- Shifting every entry preserves the count. -/
theorem inv_map_succ : ∀ l : List ℕ, inv (l.map (· + 1)) = inv l
  | [] => rfl
  | a :: l => by
    simp only [List.map_cons, inv_cons, inv_map_succ l, List.filter_map, List.length_map]
    congr 2
    exact List.filter_congr fun x _ => by simp

/-- Inserting a zero among positive entries costs its position. -/
theorem inv_zero_middle : ∀ (l₁ l₂ : List ℕ), (∀ c ∈ l₁, 0 < c) →
    inv (l₁ ++ 0 :: l₂) = l₁.length + inv (l₁ ++ l₂)
  | [], l₂, _ => by simp [inv_cons]
  | c :: l₁, l₂, h => by
    simp only [List.cons_append, inv_cons, List.length_cons]
    rw [inv_zero_middle l₁ l₂ fun d hd => h d (List.mem_cons_of_mem c hd)]
    have hc : 0 < c := h c List.mem_cons_self
    rw [List.filter_append, List.filter_append, List.filter_cons_of_pos (by simpa using hc)]
    simp only [List.length_append, List.length_cons]
    omega

/-- The rank list of a word in a target. -/
def rank (t u : List α) : List ℕ := u.map fun x => t.idxOf x

/-- The inversion count of a word against a target: the number of pairs
the two order oppositely. -/
def inversions (u t : List α) : ℕ := inv (rank t u)

theorem rank_self {t : List α} (ht : t.Nodup) : rank t t = List.range t.length := by
  refine List.ext_getElem (by simp [rank]) fun i h₁ h₂ => ?_
  simp only [rank, List.getElem_map, List.getElem_range]
  exact ht.idxOf_getElem i (by simpa [rank] using h₁)

theorem inversions_self {t : List α} (ht : t.Nodup) : inversions t t = 0 := by
  rw [inversions, rank_self ht]
  exact inv_eq_zero_of_pairwise List.pairwise_lt_range

theorem idxOf_ne_of_ne {t : List α} {x y : α} (hx : x ∈ t) (hy : y ∈ t) (hxy : x ≠ y) :
    t.idxOf x ≠ t.idxOf y := by
  intro h
  apply hxy
  have hx' := List.idxOf_lt_length_iff.mpr hx
  have hy' := List.idxOf_lt_length_iff.mpr hy
  rw [← List.getElem_idxOf hx', ← List.getElem_idxOf hy']
  simp [h]

/-- One adjacent transposition against a target: swapping a pair the
target orders the other way lowers the count by one. -/
theorem inversions_swap_of_lt (t p q : List α) {x y : α} (h : t.idxOf y < t.idxOf x) :
    inversions (p ++ x :: y :: q) t = inversions (p ++ y :: x :: q) t + 1 := by
  simp only [inversions, rank, List.map_append, List.map_cons]
  exact inv_swap h _ _

/-- **Every step changes the count by exactly one.** -/
theorem inversions_adjSwap {u u' t : List α} (h : AdjSwap u u') (hu : u.Nodup)
    (hsub : ∀ x ∈ u, x ∈ t) :
    inversions u' t + 1 = inversions u t ∨ inversions u t + 1 = inversions u' t := by
  obtain ⟨p, x, y, q, rfl, rfl⟩ := h
  have hx : x ∈ p ++ x :: y :: q := by simp
  have hy : y ∈ p ++ x :: y :: q := by simp
  have hxy : x ≠ y := by
    intro hxy
    subst hxy
    have := List.nodup_append.mp hu
    exact (List.nodup_cons.mp this.2.1).1 List.mem_cons_self
  rcases lt_or_gt_of_ne (idxOf_ne_of_ne (hsub x hx) (hsub y hy) hxy) with hlt | hgt
  · right
    exact (inversions_swap_of_lt t p q hlt).symm
  · left
    exact (inversions_swap_of_lt t p q hgt).symm

/-! ## The exact swap metric -/

/-- No path is shorter than the inversion count it must undo. -/
theorem Path.inversions_le {F : UnionClosed α} {t : List α} :
    ∀ {n : ℕ} {u v : List α}, Path F n u v → u.Nodup → (∀ x ∈ u, x ∈ t) →
      inversions u t ≤ inversions v t + n ∧ inversions v t ≤ inversions u t + n := by
  intro n u v p
  induction p with
  | refl w => intro _ _; omega
  | @tail n w w' w'' p s ih =>
    intro hu hsub
    obtain ⟨h₁, h₂⟩ := ih hu hsub
    have hw' : w'.Nodup := p.perm.nodup_iff.mp hu
    have hsub' : ∀ x ∈ w', x ∈ t := fun x hx => hsub x (p.perm.mem_iff.mpr hx)
    rcases inversions_adjSwap s.1 hw' hsub' with h | h <;> omega

/-- The count against a target whose first letter is `x`: the position
of `x` plus the count of the rest against the rest. -/
theorem inversions_cons_target {w : List α} {x : α} (t' : List α) (hw : w.Nodup) (hx : x ∈ w) :
    inversions w (x :: t') = w.idxOf x + inversions (w.erase x) t' := by
  obtain ⟨w₁, w₂, rfl⟩ := List.append_of_mem hx
  have hnd := List.nodup_append.mp hw
  have hx₁ : x ∉ w₁ := fun h => hnd.2.2 x h x List.mem_cons_self rfl
  have hx₂ : x ∉ w₂ := (List.nodup_cons.mp hnd.2.1).1
  rw [List.erase_append_right _ hx₁, List.erase_cons_head, List.idxOf_append_of_notMem hx₁,
    List.idxOf_cons_self]
  simp only [inversions, rank, List.map_append, List.map_cons, List.idxOf_cons_self]
  have hmap : ∀ l : List α, x ∉ l →
      l.map (fun y => (x :: t').idxOf y) = (l.map fun y => t'.idxOf y).map (· + 1) := by
    intro l hl
    rw [List.map_map]
    refine List.map_congr_left fun y hy => ?_
    have : y ≠ x := fun h => hl (h ▸ hy)
    exact List.idxOf_cons_ne t' (Ne.symm this)
  rw [hmap w₁ hx₁, hmap w₂ hx₂,
    inv_zero_middle ((w₁.map fun y => t'.idxOf y).map (· + 1))
      ((w₂.map fun y => t'.idxOf y).map (· + 1)) (by simp)]
  simp only [← List.map_append, inv_map_succ, List.length_map, Nat.add_zero]

/-- **The exact bubble.** A basic word reaches a basic target over the
same executed set by a counted path of exactly the inversion count. -/
theorem exact_path (F : UnionClosed α) :
    ∀ (t w : List α), Basic F w → Basic F t → w.toFinset = t.toFinset →
      Path F (inversions w t) w t
  | [], w, _, _, h => by
    have : w = [] := (List.toFinset_eq_empty_iff w).mp (by simpa using h)
    subst this
    exact FiberConnectivity.Path.refl _
  | x :: t', w, hw, ht, h => by
    obtain ⟨hxt', hfx, ht'⟩ := (basic_cons_iff F x t').mp ht
    have hx : x ∈ w := by
      rw [← List.mem_toFinset, h]
      exact List.mem_toFinset.mpr List.mem_cons_self
    have p₁ := bubble F w x hw hx hfx
    have hbasic := p₁.basic_right hw
    obtain ⟨hxe, -, herase⟩ := (basic_cons_iff F x _).mp hbasic
    have hset : (w.erase x).toFinset = t'.toFinset := by
      rw [toFinset_erase_of_nodup hw.nodup, h, List.toFinset_cons,
        Finset.erase_insert (List.mem_toFinset.not.mpr hxt')]
    have p₂ := exact_path (F.contract x) t' (w.erase x) herase ht' hset
    rw [inversions_cons_target t' hw.nodup hx]
    exact p₁.trans (FiberConnectivity.Path.cons hxe hfx p₂)

/-- **The swap metric.** Between two basic words over one executed set,
the least path length is the inversion count. -/
theorem dist_eq_inversions (F : UnionClosed α) {w t : List α} (hw : Basic F w) (ht : Basic F t)
    (h : w.toFinset = t.toFinset) :
    Path F (inversions w t) w t ∧ ∀ n, Path F n w t → inversions w t ≤ n := by
  refine ⟨exact_path F t w hw ht h, fun n p => ?_⟩
  have hsub : ∀ x ∈ w, x ∈ t := fun x hx => by
    rw [← List.mem_toFinset, ← h]
    exact List.mem_toFinset.mpr hx
  have := (Path.inversions_le p hw.nodup hsub).1
  rw [inversions_self ht.nodup] at this
  omega

/-! ## The canonical word

Under a linear order on the occurrences, append the least feasible
continuation while one exists. The result is the lexicographically
least basic word over its support. -/

/-- A support spanned by some basic word. -/
def Spanned (F : UnionClosed α) (X : Finset α) : Prop := ∃ w, Basic F w ∧ w.toFinset = X

section Canon

variable [LinearOrder α] (F : UnionClosed α) [DecidablePred F.Feasible]

/-- The feasible continuations of a prefix set inside a support. -/
def continuations (X A : Finset α) : Finset α :=
  (X \ A).filter fun x => F.Feasible (insert x A)

omit [LinearOrder α] in
theorem mem_continuations {X A : Finset α} {x : α} :
    x ∈ continuations F X A ↔ x ∈ X ∧ x ∉ A ∧ F.Feasible (insert x A) := by
  simp [continuations, and_assoc]

/-- The greedy word from a prefix set. -/
def greedy (X : Finset α) (A : Finset α) : List α :=
  if h : (continuations F X A).Nonempty then
    (continuations F X A).min' h :: greedy X (insert ((continuations F X A).min' h) A)
  else []
termination_by (X \ A).card
decreasing_by
  have hx := Finset.min'_mem _ h
  rw [mem_continuations] at hx
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset
    (Finset.sdiff_subset_sdiff subset_rfl (Finset.subset_insert _ _))]
  exact ⟨_, Finset.mem_sdiff.mpr ⟨hx.1, hx.2.1⟩, by simp⟩

/-- The canonical word of a support. -/
def canon (X : Finset α) : List α := greedy F X ∅

omit [LinearOrder α] [DecidablePred F.Feasible] in
/-- **Feasible augmentation.** Below a spanned support, a prefix set
that is empty or feasible has a feasible continuation among the
occurrences it lacks. -/
theorem exists_continuation_aux :
    ∀ (s : Finset α) (w : List α), BasicFrom F s w → ∀ A : Finset α, s ⊆ A →
      (A = ∅ ∨ F.Feasible A) → ¬w.toFinset ⊆ A → ∃ x ∈ w, x ∉ A ∧ F.Feasible (insert x A)
  | _, [], _, _, _, _, hw => absurd (by simp) hw
  | s, y :: v, ⟨_, hfy, hv⟩, A, hsA, hA, hw => by
    by_cases hyA : y ∈ A
    · obtain ⟨x, hx, hxA, hf⟩ := exists_continuation_aux (insert y s) v hv A
        (Finset.insert_subset hyA hsA) hA
        (fun h => hw (by rw [List.toFinset_cons]; exact Finset.insert_subset hyA h))
      exact ⟨x, List.mem_cons_of_mem y hx, hxA, hf⟩
    · refine ⟨y, List.mem_cons_self, hyA, ?_⟩
      rcases hA with rfl | hA
      · have : s = ∅ := Finset.subset_empty.mp hsA
        subst this
        exact hfy
      · have := F.union _ _ hfy hA
        rwa [Finset.insert_union, Finset.union_eq_right.mpr hsA] at this

omit [LinearOrder α] in
theorem continuations_nonempty {X A : Finset α} (hX : Spanned F X) (hA : A = ∅ ∨ F.Feasible A)
    (hAX : A ⊆ X) (hne : A ≠ X) : (continuations F X A).Nonempty := by
  obtain ⟨w, hw, rfl⟩ := hX
  have hnot : ¬w.toFinset ⊆ A := fun h => hne (Finset.Subset.antisymm hAX h)
  obtain ⟨x, hx, hxA, hf⟩ := exists_continuation_aux F ∅ w hw A (Finset.empty_subset A) hA hnot
  exact ⟨x, (mem_continuations F).mpr ⟨List.mem_toFinset.mpr hx, hxA, hf⟩⟩

/-- The greedy word is basic from its prefix set and completes the support. -/
theorem greedy_spec {X : Finset α} (hX : Spanned F X) :
    ∀ (n : ℕ) (A : Finset α), (X \ A).card = n → (A = ∅ ∨ F.Feasible A) → A ⊆ X →
      BasicFrom F A (greedy F X A) ∧ A ∪ (greedy F X A).toFinset = X := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A hn hA hAX
    rw [greedy]
    split_ifs with h
    · have hx := Finset.min'_mem _ h
      rw [mem_continuations] at hx
      obtain ⟨hxX, hxA, hfx⟩ := hx
      have hcard : (X \ insert ((continuations F X A).min' h) A).card < n := by
        rw [← hn]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset
          (Finset.sdiff_subset_sdiff subset_rfl (Finset.subset_insert _ _))]
        exact ⟨_, Finset.mem_sdiff.mpr ⟨hxX, hxA⟩, by simp⟩
      obtain ⟨hb, hu⟩ := ih _ hcard _ rfl (Or.inr hfx) (Finset.insert_subset hxX hAX)
      refine ⟨⟨hxA, hfx, hb⟩, ?_⟩
      rw [List.toFinset_cons]
      conv_rhs => rw [← hu]
      ext e
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    · have : A = X := by
        by_contra hne
        exact h (continuations_nonempty F hX hA hAX hne)
      subst this
      simp [BasicFrom]

/-- **Lexicographic leastness.** Every basic word from a prefix set is
the greedy word or lexicographically above it. -/
theorem greedy_lex {X : Finset α} (hX : Spanned F X) :
    ∀ (w : List α) (A : Finset α), BasicFrom F A w → A ∪ w.toFinset = X →
      (A = ∅ ∨ F.Feasible A) → w = greedy F X A ∨ List.Lex (· < ·) (greedy F X A) w
  | [], A, _, hX', _ => by
    left
    rw [greedy, dif_neg]
    rintro ⟨x, hx⟩
    rw [mem_continuations] at hx
    simp only [List.toFinset_nil, Finset.union_empty] at hX'
    exact hx.2.1 (hX' ▸ hx.1)
  | y :: v, A, ⟨hyA, hfy, hv⟩, hX', hA => by
    have hy : y ∈ continuations F X A :=
      (mem_continuations F).mpr ⟨by rw [← hX']; simp, hyA, hfy⟩
    have hne : (continuations F X A).Nonempty := ⟨y, hy⟩
    rw [greedy, dif_pos hne]
    rcases eq_or_lt_of_le (Finset.min'_le _ y hy) with hxy | hxy
    · have hxy' : (continuations F X A).min' hne = y := hxy
      rw [hxy']
      have hX'' : insert y A ∪ v.toFinset = X := by
        rw [← hX', List.toFinset_cons]
        ext e
        simp only [Finset.mem_union, Finset.mem_insert]
        tauto
      rcases greedy_lex hX v (insert y A) hv hX'' (Or.inr hfy) with h | h
      · left
        rw [h]
      · right
        exact List.Lex.cons h
    · right
      exact List.Lex.rel hxy

theorem canon_basic {X : Finset α} (hX : Spanned F X) : Basic F (canon F X) :=
  (greedy_spec F hX _ ∅ rfl (Or.inl rfl) (Finset.empty_subset X)).1

theorem canon_toFinset {X : Finset α} (hX : Spanned F X) : (canon F X).toFinset = X := by
  have := (greedy_spec F hX _ ∅ rfl (Or.inl rfl) (Finset.empty_subset X)).2
  unfold canon
  simpa using this

/-- **The canonical word is lexicographically least** among the basic
words over its support. -/
theorem canon_lex_least {X : Finset α} (hX : Spanned F X) {w : List α} (hw : Basic F w)
    (hwX : w.toFinset = X) : w = canon F X ∨ List.Lex (· < ·) (canon F X) w :=
  greedy_lex F hX w ∅ hw (by simpa using hwX) (Or.inl rfl)

/-- A lexicographically least basic word over a support is the canonical word. -/
theorem canon_unique {X : Finset α} (hX : Spanned F X) {w : List α} (hw : Basic F w)
    (hwX : w.toFinset = X)
    (hleast : ∀ v, Basic F v → v.toFinset = X → v = w ∨ List.Lex (· < ·) w v) :
    w = canon F X := by
  rcases canon_lex_least F hX hw hwX with h | h
  · exact h
  · rcases hleast _ (canon_basic F hX) (canon_toFinset F hX) with h' | h'
    · exact h'.symm
    · exact absurd h' (asymm h)

/-- Distinct spanned supports have distinct canonical words. -/
theorem canon_injective {X Y : Finset α} (hX : Spanned F X) (hY : Spanned F Y)
    (h : canon F X = canon F Y) : X = Y := by
  rw [← canon_toFinset F hX, ← canon_toFinset F hY, h]

end Canon

/-! ## Target-decreasing normalization

Orient a step toward a target when it lowers the inversion count. Every
non-target word has such a step, every chain of them prices itself
exactly, and the target is the only word none leaves. -/

section Normalization

variable (F : UnionClosed α)

theorem Path.zero {w w' : List α} (p : Path F 0 w w') : w = w' := by
  cases p
  rfl

/-- The first step of a nonempty path. -/
theorem Path.head_step {n : ℕ} {w t : List α} (p : Path F (n + 1) w t) :
    ∃ w', Step F w w' ∧ Path F n w' t := by
  generalize hm : n + 1 = m at p
  induction p generalizing n with
  | refl w => omega
  | @tail m w w' w'' p s ih =>
    have hmn : m = n := by omega
    subst hmn
    cases m with
    | zero =>
      obtain rfl := Path.zero F p
      exact ⟨w'', s, FiberConnectivity.Path.refl _⟩
    | succ k =>
      obtain ⟨w₁, s₁, p₁⟩ := ih rfl
      exact ⟨w₁, s₁, FiberConnectivity.Path.tail p₁ s⟩

/-- A target-decreasing step. -/
def Dec (t w w' : List α) : Prop := Step F w w' ∧ inversions w' t + 1 = inversions w t

/-- **Every non-target word has a decreasing step.** -/
theorem exists_dec_step {w t : List α} (hw : Basic F w) (ht : Basic F t)
    (h : w.toFinset = t.toFinset) (hne : w ≠ t) : ∃ w', Dec F t w w' := by
  have p := exact_path F t w hw ht h
  have hsub : ∀ x ∈ w, x ∈ t := fun x hx => by
    rw [← List.mem_toFinset, ← h]
    exact List.mem_toFinset.mpr hx
  cases hz : inversions w t with
  | zero =>
    rw [hz] at p
    exact absurd (Path.zero F p) hne
  | succ n =>
    rw [hz] at p
    obtain ⟨w', s, p'⟩ := Path.head_step F p
    refine ⟨w', s, ?_⟩
    have hsub' : ∀ x ∈ w', x ∈ t := fun x hx => hsub x (s.1.perm.mem_iff.mpr hx)
    have hle := (Path.inversions_le p' (s.1.perm.nodup_iff.mp hw.nodup) hsub').1
    rw [inversions_self ht.nodup] at hle
    rcases inversions_adjSwap s.1 hw.nodup hsub with h' | h' <;> omega

/-- A counted chain of decreasing steps. -/
inductive DecPath (t : List α) : ℕ → List α → List α → Prop
  | refl (w : List α) : DecPath t 0 w w
  | tail {n : ℕ} {w w' w'' : List α} : DecPath t n w w' → Dec F t w' w'' → DecPath t (n + 1) w w''

theorem DecPath.toPath {t : List α} {n : ℕ} {w w' : List α} (p : DecPath F t n w w') :
    Path F n w w' := by
  induction p with
  | refl w => exact FiberConnectivity.Path.refl w
  | tail _ s ih => exact FiberConnectivity.Path.tail ih s.1

/-- **Decreasing chains price themselves exactly.** -/
theorem DecPath.inversions_eq {t : List α} {n : ℕ} {w w' : List α} (p : DecPath F t n w w') :
    CanonicalWords.inversions w' t + n = CanonicalWords.inversions w t := by
  induction p with
  | refl w => rfl
  | tail _ s ih =>
    have := s.2
    omega

/-- **The target is the only decreasing-normal word.** -/
theorem dec_normal_iff {w t : List α} (hw : Basic F w) (ht : Basic F t)
    (h : w.toFinset = t.toFinset) : (∀ w', ¬Dec F t w w') ↔ w = t := by
  constructor
  · intro hnorm
    by_contra hne
    obtain ⟨w', hd⟩ := exists_dec_step F hw ht h hne
    exact hnorm w' hd
  · rintro heq w' ⟨-, hd⟩
    subst heq
    have h0 := inversions_self hw.nodup
    omega

/-- **Confluence.** Every maximal decreasing chain from a basic word ends
at the target, after exactly the inversion count of steps. -/
theorem DecPath.complete {w t w'' : List α} {n : ℕ} (hw : Basic F w) (ht : Basic F t)
    (h : w.toFinset = t.toFinset) (p : DecPath F t n w w'') (hnorm : ∀ v, ¬Dec F t w'' v) :
    w'' = t ∧ n = CanonicalWords.inversions w t := by
  have hw'' : Basic F w'' := p.toPath.basic_right hw
  have h'' : w''.toFinset = t.toFinset := by
    rw [← h]
    exact Finset.ext fun x => by simp [p.toPath.perm.mem_iff]
  have heq := (dec_normal_iff F hw'' ht h'').mp hnorm
  refine ⟨heq, ?_⟩
  have := p.inversions_eq
  rw [heq, inversions_self ht.nodup] at this
  omega

end Normalization

/-! ## The support quotient and the commitment

Two basic words are joined by a path exactly when they share their
executed set, so the quotient of basic words by paths is the set of
spanned supports, and the canonical word is a computable section. -/

section Quotient

variable (F : UnionClosed α)

/-- Joined by some counted path. -/
def Connected (u v : List α) : Prop := ∃ n, Path F n u v

/-- **Classes are supports.** -/
theorem connected_iff {u v : List α} (hu : Basic F u) (hv : Basic F v) :
    Connected F u v ↔ u.toFinset = v.toFinset :=
  ⟨fun ⟨_, p⟩ => Finset.ext fun x => by simp [p.perm.mem_iff],
    fun h => ⟨_, exact_path F v u hu hv h⟩⟩

theorem Connected.symm {u v : List α} (hu : Basic F u) (hv : Basic F v) (h : Connected F u v) :
    Connected F v u :=
  (connected_iff F hv hu).mpr ((connected_iff F hu hv).mp h).symm

theorem Connected.trans {u v w : List α} (hu : Basic F u) (hv : Basic F v) (hw : Basic F w)
    (h₁ : Connected F u v) (h₂ : Connected F v w) : Connected F u w :=
  (connected_iff F hu hw).mpr (((connected_iff F hu hv).mp h₁).trans ((connected_iff F hv hw).mp h₂))

variable [LinearOrder α] [DecidablePred F.Feasible]

/-- The canonical word of a basic word's support lies in its class. -/
theorem connected_canon {u : List α} (hu : Basic F u) : Connected F u (canon F u.toFinset) :=
  (connected_iff F hu (canon_basic F ⟨u, hu, rfl⟩)).mpr (canon_toFinset F ⟨u, hu, rfl⟩).symm

/-- **Sound commitment.** Two basic words are joined by a path exactly
when the canonical words of their supports coincide. -/
theorem connected_iff_canon_eq {u v : List α} (hu : Basic F u) (hv : Basic F v) :
    Connected F u v ↔ canon F u.toFinset = canon F v.toFinset := by
  rw [connected_iff F hu hv]
  exact ⟨fun h => by rw [h], fun h => canon_injective F ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ h⟩

end Quotient

/-! ## Zigzag coherence

A zigzag is a path of steps of a symmetric relation. Homotopy is the
least congruence containing the declared cells and the cancellation
of a step against its reverse. When every vertex other than a fixed
target has a height-lowering step and every two lowering steps out of
one vertex close by a declared cell, any two zigzags with the same
endpoints are homotopic. -/

section Coherence

variable {V : Type*}

/-- A zigzag of steps. -/
inductive Zig (E : V → V → Prop) : V → V → Type _
  | nil (a : V) : Zig E a a
  | cons {a b c : V} (h : E a b) (p : Zig E b c) : Zig E a c

namespace Zig

variable {E : V → V → Prop}

/-- Concatenation. -/
def append : ∀ {a b c : V}, Zig E a b → Zig E b c → Zig E a c
  | _, _, _, nil _, q => q
  | _, _, _, cons h p, q => cons h (p.append q)

/-- The number of steps. -/
def length : ∀ {a b : V}, Zig E a b → ℕ
  | _, _, nil _ => 0
  | _, _, cons _ p => p.length + 1

theorem nil_append {a b : V} (q : Zig E a b) : (nil a).append q = q := rfl

theorem cons_append {a b c d : V} (h : E a b) (p : Zig E b c) (q : Zig E c d) :
    (cons h p).append q = cons h (p.append q) := rfl

theorem append_nil : ∀ {a b : V} (p : Zig E a b), p.append (nil b) = p
  | _, _, nil _ => rfl
  | _, _, cons h p => by rw [cons_append, append_nil p]

theorem append_assoc : ∀ {a b c d : V} (p : Zig E a b) (q : Zig E b c) (r : Zig E c d),
    (p.append q).append r = p.append (q.append r)
  | _, _, _, _, nil _, _, _ => rfl
  | _, _, _, _, cons h p, q, r => by rw [cons_append, cons_append, cons_append, append_assoc p q r]

/-- Reversal along a symmetric relation. -/
def inv (hs : ∀ {a b : V}, E a b → E b a) : ∀ {a b : V}, Zig E a b → Zig E b a
  | _, _, nil a => nil a
  | _, _, cons h p => (p.inv hs).append (cons (hs h) (nil _))

end Zig

/-- Homotopy of zigzags: the least congruence containing the declared
cells and backtracking cancellation. -/
inductive Htpy (E : V → V → Prop) (Cell : ∀ {a b : V}, Zig E a b → Zig E a b → Prop) :
    ∀ {a b : V}, Zig E a b → Zig E a b → Prop
  | cell {a b : V} {p q : Zig E a b} : Cell p q → Htpy E Cell p q
  | cancel {a b c : V} (h : E a b) (h' : E b a) (p : Zig E a c) :
      Htpy E Cell (Zig.cons h (Zig.cons h' p)) p
  | refl {a b : V} (p : Zig E a b) : Htpy E Cell p p
  | symm {a b : V} {p q : Zig E a b} : Htpy E Cell p q → Htpy E Cell q p
  | trans {a b : V} {p q r : Zig E a b} : Htpy E Cell p q → Htpy E Cell q r → Htpy E Cell p r
  | cons {a b c : V} (h : E a b) {p q : Zig E b c} :
      Htpy E Cell p q → Htpy E Cell (Zig.cons h p) (Zig.cons h q)
  | app {a b c : V} {p q : Zig E a b} (r : Zig E b c) :
      Htpy E Cell p q → Htpy E Cell (p.append r) (q.append r)

variable {E : V → V → Prop} {Cell : ∀ {a b : V}, Zig E a b → Zig E a b → Prop}

/-- Homotopy is a congruence for prefixes. -/
theorem Htpy.app_left : ∀ {a b c : V} (p : Zig E a b) {q q' : Zig E b c},
    Htpy E Cell q q' → Htpy E Cell (p.append q) (p.append q')
  | _, _, _, Zig.nil _, _, _, h => h
  | _, _, _, Zig.cons e p, _, _, h => Htpy.cons e (Htpy.app_left p h)

/-- A zigzag followed by its reverse cancels. -/
theorem Htpy.cancel_inv (hs : ∀ {a b : V}, E a b → E b a) :
    ∀ {a b : V} (p : Zig E a b), Htpy E Cell (p.append (p.inv hs)) (Zig.nil a)
  | _, _, Zig.nil _ => Htpy.refl _
  | a, b, @Zig.cons _ _ _ a' _ h p => by
    show Htpy E Cell (Zig.cons h (p.append ((p.inv hs).append (Zig.cons (hs h) (Zig.nil a))))) _
    rw [← Zig.append_assoc]
    refine Htpy.trans (Htpy.cons h (Htpy.app _ (Htpy.cancel_inv hs p))) ?_
    exact Htpy.cancel h (hs h) (Zig.nil a)

/-- Homotopy is monotone in the declared cells. -/
theorem Htpy.mono {C₁ C₂ : ∀ {a b : V}, Zig E a b → Zig E a b → Prop}
    (f : ∀ {a b : V} {p q : Zig E a b}, C₁ p q → C₂ p q) {a b : V} {p q : Zig E a b}
    (h : Htpy E C₁ p q) : Htpy E C₂ p q := by
  induction h with
  | cell h => exact Htpy.cell (f h)
  | cancel h h' p => exact Htpy.cancel h h' p
  | refl p => exact Htpy.refl p
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | cons h _ ih => exact Htpy.cons h ih
  | app r _ ih => exact Htpy.app r ih

/-- Every step lowers the height by one. -/
def IsDec (μ : V → ℕ) : ∀ {a b : V}, Zig E a b → Prop
  | _, _, Zig.nil _ => True
  | _, _, @Zig.cons _ _ a b _ _ p => μ b + 1 = μ a ∧ IsDec μ p

theorem isDec_cons {μ : V → ℕ} {a b c : V} (h : E a b) (p : Zig E b c) :
    IsDec μ (Zig.cons h p) ↔ μ b + 1 = μ a ∧ IsDec μ p :=
  Iff.rfl

theorem IsDec.length {μ : V → ℕ} : ∀ {a b : V} (p : Zig E a b), IsDec μ p → μ a = μ b + p.length
  | _, _, Zig.nil _, _ => rfl
  | _, _, Zig.cons e p, hp => by
    obtain ⟨h, hp⟩ := (isDec_cons e p).mp hp
    have := IsDec.length p hp
    simp only [Zig.length]
    omega

theorem IsDec.append {μ : V → ℕ} : ∀ {a b c : V} (p : Zig E a b) (q : Zig E b c),
    IsDec μ p → IsDec μ q → IsDec μ (p.append q)
  | _, _, _, Zig.nil _, _, _, hq => hq
  | _, _, _, Zig.cons e p, q, hp, hq => by
    obtain ⟨h, hp⟩ := (isDec_cons e p).mp hp
    exact ⟨h, IsDec.append p q hp hq⟩

variable {μ : V → ℕ} {t : V}

/-- Every vertex reaches the target by a lowering zigzag. -/
theorem exists_dec_to (hex : ∀ a, a ≠ t → ∃ b, E a b ∧ μ b + 1 = μ a) :
    ∀ (n : ℕ) (a : V), μ a = n → ∃ p : Zig E a t, IsDec μ p := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a ha
    by_cases hat : a = t
    · subst hat
      exact ⟨Zig.nil a, trivial⟩
    · obtain ⟨b, hab, hb⟩ := hex a hat
      obtain ⟨p, hp⟩ := ih (μ b) (by omega) b rfl
      exact ⟨Zig.cons hab p, hb, hp⟩

/-- **Lowering zigzags to the target are homotopic** when lowering
peaks close by declared cells. -/
theorem dec_unique
    (hpeak : ∀ (a b c : V) (hab : E a b) (hac : E a c), μ b + 1 = μ a → μ c + 1 = μ a → b ≠ c →
      ∃ (d : V) (p : Zig E b d) (q : Zig E c d), IsDec μ p ∧ IsDec μ q ∧
        Htpy E Cell (Zig.cons hab p) (Zig.cons hac q))
    (hex : ∀ a, a ≠ t → ∃ b, E a b ∧ μ b + 1 = μ a) :
    ∀ (n : ℕ) (a : V), μ a = n → ∀ (p q : Zig E a t), IsDec μ p → IsDec μ q → Htpy E Cell p q := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a ha p q hp hq
    cases p with
    | nil =>
      cases q with
      | nil => exact Htpy.refl _
      | cons hac q' =>
        have := IsDec.length q' hq.2
        have := hq.1
        omega
    | @cons _ b _ hab p' =>
      cases q with
      | nil =>
        have := IsDec.length p' hp.2
        have := hp.1
        omega
      | @cons _ c _ hac q' =>
        have hb1 := hp.1
        have hc1 := hq.1
        by_cases hbc : b = c
        · subst hbc
          exact Htpy.cons hab (ih (μ b) (by omega) b rfl p' q' hp.2 hq.2)
        · obtain ⟨d, r₁, r₂, hr₁, hr₂, hcell⟩ := hpeak a b c hab hac hp.1 hq.1 hbc
          obtain ⟨r₃, hr₃⟩ := exists_dec_to hex (μ d) d rfl
          have e₁ : Htpy E Cell p' (r₁.append r₃) :=
            ih (μ b) (by omega) b rfl p' _ hp.2 (IsDec.append r₁ r₃ hr₁ hr₃)
          have e₂ : Htpy E Cell q' (r₂.append r₃) :=
            ih (μ c) (by omega) c rfl q' _ hq.2 (IsDec.append r₂ r₃ hr₂ hr₃)
          refine (Htpy.cons hab e₁).trans (Htpy.trans ?_ (Htpy.cons hac e₂).symm)
          show Htpy E Cell ((Zig.cons hab r₁).append r₃) ((Zig.cons hac r₂).append r₃)
          exact Htpy.app r₃ hcell

/-- **Coherence.** Over a symmetric relation with a height in which
every step moves by one, every non-target vertex has a lowering step,
and lowering peaks close by declared cells, any two zigzags with the
same endpoints are homotopic. -/
theorem coherent (hs : ∀ {a b : V}, E a b → E b a)
    (hpm : ∀ a b, E a b → μ b + 1 = μ a ∨ μ a + 1 = μ b)
    (hex : ∀ a, a ≠ t → ∃ b, E a b ∧ μ b + 1 = μ a)
    (hpeak : ∀ (a b c : V) (hab : E a b) (hac : E a c), μ b + 1 = μ a → μ c + 1 = μ a → b ≠ c →
      ∃ (d : V) (p : Zig E b d) (q : Zig E c d), IsDec μ p ∧ IsDec μ q ∧
        Htpy E Cell (Zig.cons hab p) (Zig.cons hac q))
    {a b : V} (p q : Zig E a b) : Htpy E Cell p q := by
  have hPex : ∀ a, ∃ p : Zig E a t, IsDec μ p := fun a => exists_dec_to hex (μ a) a rfl
  choose P hP using hPex
  have key : ∀ {a b : V} (z : Zig E a b), Htpy E Cell z ((P a).append ((P b).inv hs)) := by
    intro a b z
    induction z with
    | nil a => exact (Htpy.cancel_inv hs (P a)).symm
    | @cons a a' b h z ih =>
      rcases hpm a a' h with hd | hu
      · have h1 : Htpy E Cell (Zig.cons h (P a')) (P a) :=
          dec_unique hpeak hex (μ a) a rfl _ _ ⟨hd, hP a'⟩ (hP a)
        refine (Htpy.cons h ih).trans ?_
        show Htpy E Cell ((Zig.cons h (P a')).append ((P b).inv hs)) _
        exact Htpy.app _ h1
      · have h1 : Htpy E Cell (Zig.cons (hs h) (P a)) (P a') :=
          dec_unique hpeak hex (μ a') a' rfl _ _ ⟨hu, hP a⟩ (hP a')
        refine (Htpy.cons h ih).trans ?_
        refine (Htpy.cons h (Htpy.app ((P b).inv hs) h1.symm)).trans ?_
        show Htpy E Cell (Zig.cons h (Zig.cons (hs h) ((P a).append ((P b).inv hs)))) _
        exact Htpy.cancel h (hs h) _
  exact (key p).trans (key q).symm

/-- **Lowering zigzags to the target are homotopic** when every vertex
off the target has a pivot: one lowering step that closes with each
other lowering step by lowering zigzags and a homotopy. -/
theorem dec_unique_pivot
    (hpiv : ∀ a, a ≠ t → ∃ (b : V) (hab : E a b), μ b + 1 = μ a ∧
      ∀ (c : V) (hac : E a c), μ c + 1 = μ a → b ≠ c →
        ∃ (d : V) (p : Zig E b d) (q : Zig E c d), IsDec μ p ∧ IsDec μ q ∧
          Htpy E Cell (Zig.cons hab p) (Zig.cons hac q)) :
    ∀ (n : ℕ) (a : V), μ a = n → ∀ (p q : Zig E a t), IsDec μ p → IsDec μ q →
      Htpy E Cell p q := by
  have hex : ∀ a, a ≠ t → ∃ b, E a b ∧ μ b + 1 = μ a := fun a ha => by
    obtain ⟨b, hab, hb, -⟩ := hpiv a ha
    exact ⟨b, hab, hb⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a ha p q hp hq
    cases p with
    | nil =>
      cases q with
      | nil => exact Htpy.refl _
      | cons hac q' =>
        have := IsDec.length q' hq.2
        have := hq.1
        omega
    | @cons _ b _ hab p' =>
      cases q with
      | nil =>
        have := IsDec.length p' hp.2
        have := hp.1
        omega
      | @cons _ c _ hac q' =>
        have hb1 := hp.1
        have hc1 := hq.1
        by_cases hbc : b = c
        · subst hbc
          exact Htpy.cons hab (ih (μ b) (by omega) b rfl p' q' hp.2 hq.2)
        · have hat : a ≠ t := by
            rintro rfl
            have := IsDec.length p' hp.2
            omega
          obtain ⟨π, hπ, hμπ, hlink⟩ := hpiv a hat
          obtain ⟨R, hR⟩ := exists_dec_to hex (μ π) π rfl
          -- Every lowering first step links to the pivot followed by `R`.
          have link : ∀ (e : V) (hae : E a e) (s : Zig E e t), μ e + 1 = μ a → IsDec μ s →
              Htpy E Cell (Zig.cons hae s) (Zig.cons hπ R) := by
            intro e hae s he hs
            by_cases hπe : π = e
            · subst hπe
              exact Htpy.cons hae (ih (μ π) (by omega) π rfl s R hs hR)
            · obtain ⟨d, r₁, r₂, hr₁, hr₂, hcell⟩ := hlink e hae he hπe
              obtain ⟨r₃, hr₃⟩ := exists_dec_to hex (μ d) d rfl
              have e₁ : Htpy E Cell s (r₂.append r₃) :=
                ih (μ e) (by omega) e rfl s _ hs (IsDec.append r₂ r₃ hr₂ hr₃)
              have e₂ : Htpy E Cell R (r₁.append r₃) :=
                ih (μ π) (by omega) π rfl R _ hR (IsDec.append r₁ r₃ hr₁ hr₃)
              refine (Htpy.cons hae e₁).trans (Htpy.trans ?_ (Htpy.cons hπ e₂).symm)
              show Htpy E Cell ((Zig.cons hae r₂).append r₃) ((Zig.cons hπ r₁).append r₃)
              exact Htpy.app r₃ hcell.symm
          exact (link b hab p' hb1 hp.2).trans (link c hac q' hc1 hq.2).symm

/-- Coherence from uniqueness of lowering zigzags to the target: any
two zigzags with the same endpoints are homotopic. -/
theorem coherent_of_dec_unique (hs : ∀ {a b : V}, E a b → E b a)
    (hpm : ∀ a b, E a b → μ b + 1 = μ a ∨ μ a + 1 = μ b)
    (hex : ∀ a, a ≠ t → ∃ b, E a b ∧ μ b + 1 = μ a)
    (huniq : ∀ (a : V) (p q : Zig E a t), IsDec μ p → IsDec μ q → Htpy E Cell p q)
    {a b : V} (p q : Zig E a b) : Htpy E Cell p q := by
  have hPex : ∀ a, ∃ p : Zig E a t, IsDec μ p := fun a => exists_dec_to hex (μ a) a rfl
  choose P hP using hPex
  have key : ∀ {a b : V} (z : Zig E a b), Htpy E Cell z ((P a).append ((P b).inv hs)) := by
    intro a b z
    induction z with
    | nil a => exact (Htpy.cancel_inv hs (P a)).symm
    | @cons a a' b h z ih =>
      rcases hpm a a' h with hd | hu
      · have h1 : Htpy E Cell (Zig.cons h (P a')) (P a) :=
          huniq a _ _ ⟨hd, hP a'⟩ (hP a)
        refine (Htpy.cons h ih).trans ?_
        show Htpy E Cell ((Zig.cons h (P a')).append ((P b).inv hs)) _
        exact Htpy.app _ h1
      · have h1 : Htpy E Cell (Zig.cons (hs h) (P a)) (P a') :=
          huniq a' _ _ ⟨hu, hP a⟩ (hP a')
        refine (Htpy.cons h ih).trans ?_
        refine (Htpy.cons h (Htpy.app ((P b).inv hs) h1.symm)).trans ?_
        show Htpy E Cell (Zig.cons h (Zig.cons (hs h) ((P a).append ((P b).inv hs)))) _
        exact Htpy.cancel h (hs h) _
  exact (key p).trans (key q).symm

/-- **Pivot coherence.** Over a symmetric relation with a height in
which every step moves by one, when every vertex off the target has a
pivot, any two zigzags with the same endpoints are homotopic. -/
theorem coherent_pivot (hs : ∀ {a b : V}, E a b → E b a)
    (hpm : ∀ a b, E a b → μ b + 1 = μ a ∨ μ a + 1 = μ b)
    (hpiv : ∀ a, a ≠ t → ∃ (b : V) (hab : E a b), μ b + 1 = μ a ∧
      ∀ (c : V) (hac : E a c), μ c + 1 = μ a → b ≠ c →
        ∃ (d : V) (p : Zig E b d) (q : Zig E c d), IsDec μ p ∧ IsDec μ q ∧
          Htpy E Cell (Zig.cons hab p) (Zig.cons hac q))
    {a b : V} (p q : Zig E a b) : Htpy E Cell p q := by
  refine coherent_of_dec_unique hs hpm (fun a ha => ?_)
    (fun a => dec_unique_pivot hpiv (μ a) a rfl) p q
  obtain ⟨b, hab, hb, -⟩ := hpiv a ha
  exact ⟨b, hab, hb⟩

end Coherence

/-! ## Linear extensions: squares and hexagons suffice

The ideals of a relation inside a carrier form a union-closed family
whose basic words spanning the carrier are its linear extensions. A
swap that lowers the count against a linear-extension target is always
legal, so two lowering swaps out of one word close by a commuting
square when their positions are apart and by a braid hexagon when they
overlap. -/

section LinearExtensions

variable (r : α → α → Prop) [DecidableRel r] (E : Finset α)

/-- The ideals of a relation inside a carrier, as a union-closed family. -/
def linext : UnionClosed α where
  Feasible s := FloorFamily.IsIdeal r E s
  union s t hs ht :=
    FloorFamily.mem_ideals.mp (FloorFamily.ideals_unionClosed r E s
      (FloorFamily.mem_ideals.mpr hs) t (FloorFamily.mem_ideals.mpr ht))

theorem linext_feasible (s : Finset α) : (linext r E).Feasible s ↔ FloorFamily.IsIdeal r E s :=
  Iff.rfl

variable {r E}

/-- Basic words split at any position. -/
theorem basicFrom_append (F : UnionClosed α) :
    ∀ (s : Finset α) (p w : List α),
      BasicFrom F s (p ++ w) ↔ BasicFrom F s p ∧ BasicFrom F (s ∪ p.toFinset) w
  | s, [], w => by simp [BasicFrom]
  | s, x :: p, w => by
    rw [List.cons_append, basicFrom_cons, basicFrom_cons, basicFrom_append F (insert x s) p w]
    have : insert x s ∪ p.toFinset = s ∪ (x :: p).toFinset := by
      ext e
      simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons, List.mem_toFinset]
      tauto
    rw [this]
    tauto

/-- The full executed set of a nonempty basic word is feasible. -/
theorem basicFrom_feasible_toFinset (F : UnionClosed α) :
    ∀ (s : Finset α) (p : List α), BasicFrom F s p → p ≠ [] → F.Feasible (s ∪ p.toFinset)
  | _, [], _, h => absurd rfl h
  | s, [x], ⟨_, hf, _⟩, _ => by simpa using hf
  | s, x :: y :: p, ⟨_, _, hrest⟩, _ => by
    have := basicFrom_feasible_toFinset F (insert x s) (y :: p) hrest (List.cons_ne_nil y p)
    rw [Finset.insert_union] at this
    rw [List.toFinset_cons, Finset.union_insert]
    exact this

/-- A lowering swap orders its pair the target's way. -/
theorem idxOf_lt_of_dec {t p q : List α} {x y : α} (hnd : (p ++ x :: y :: q).Nodup) (hx : x ∈ t)
    (hy : y ∈ t) (h : inversions (p ++ y :: x :: q) t + 1 = inversions (p ++ x :: y :: q) t) :
    t.idxOf y < t.idxOf x := by
  have hxy : x ≠ y := by
    intro hxy
    subst hxy
    exact (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1 List.mem_cons_self
  rcases lt_or_gt_of_ne (idxOf_ne_of_ne hx hy hxy) with hlt | hgt
  · have := inversions_swap_of_lt t p q hlt
    omega
  · exact hgt

/-- A pair the target orders one way is not related the other way. -/
theorem not_rel_of_idxOf_lt {t : List α} (ht : Basic (linext r E) t) {x y : α} (hx : x ∈ t)
    (hy : y ∈ t) (hxE : x ∈ E) (hlt : t.idxOf y < t.idxOf x) : ¬r x y := by
  intro hr
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hy
  have hnd := ht.nodup
  have hya : y ∉ a := fun h => (List.nodup_append.mp hnd).2.2 y h y List.mem_cons_self rfl
  have hxa : x ∉ a := by
    intro hxa
    have h1 : (a ++ y :: b).idxOf x = a.idxOf x := List.idxOf_append_of_mem hxa
    have h2 : (a ++ y :: b).idxOf y = a.length + 0 := by
      rw [List.idxOf_append_of_notMem hya, List.idxOf_cons_self]
    have := List.idxOf_lt_length_iff.mpr hxa
    omega
  have hxy : x ≠ y := fun h => by
    rw [h] at hlt
    exact lt_irrefl _ hlt
  have hpre := ((basicFrom_append (linext r E) ∅ a (y :: b)).mp ht).2
  obtain ⟨-, hfy, -⟩ := hpre
  have hideal : FloorFamily.IsIdeal r E (insert y (∅ ∪ a.toFinset)) := hfy
  have := hideal.2 y (Finset.mem_insert_self _ _) x hxE hr
  simp only [Finset.mem_insert, Finset.empty_union, List.mem_toFinset] at this
  rcases this with h | h
  · exact hxy h
  · exact hxa h

/-- **Lowering swaps are legal on linear extensions.** -/
theorem step_of_decreasing {t p q : List α} {x y : α} (ht : Basic (linext r E) t)
    (htE : t.toFinset = E) (hu : Basic (linext r E) (p ++ x :: y :: q))
    (huE : (p ++ x :: y :: q).toFinset = E) (hlt : t.idxOf y < t.idxOf x) :
    Basic (linext r E) (p ++ y :: x :: q) := by
  have hxt : x ∈ t := by
    rw [← List.mem_toFinset, htE, ← huE]
    simp
  have hyt : y ∈ t := by
    rw [← List.mem_toFinset, htE, ← huE]
    simp
  have hxE : x ∈ E := by
    rw [← huE]
    simp
  have hnr : ¬r x y := not_rel_of_idxOf_lt ht hxt hyt hxE hlt
  unfold Basic at hu ⊢
  rw [basicFrom_append, basicFrom_cons, basicFrom_cons] at hu
  rw [basicFrom_append, basicFrom_cons, basicFrom_cons]
  obtain ⟨hp, hxS, hfx, hyS, hfxy, hq⟩ := hu
  have hxy : x ≠ y := fun h => hyS (h ▸ Finset.mem_insert_self x _)
  have hSideal : p = [] ∨ FloorFamily.IsIdeal r E (∅ ∪ p.toFinset) := by
    by_cases hp0 : p = []
    · exact Or.inl hp0
    · exact Or.inr (basicFrom_feasible_toFinset (linext r E) ∅ p hp hp0)
  refine ⟨hp, fun h => hyS (Finset.mem_insert_of_mem h), ?_, fun h => ?_, ?_, ?_⟩
  · refine ⟨fun e he => ?_, fun e he d hd hde => ?_⟩
    · rcases Finset.mem_insert.mp he with rfl | he
      · exact hfxy.1 (Finset.mem_insert_self _ _)
      · exact hfx.1 (Finset.mem_insert_of_mem he)
    · rcases Finset.mem_insert.mp he with rfl | heS
      · have := hfxy.2 e (Finset.mem_insert_self _ _) d hd hde
        rcases Finset.mem_insert.mp this with rfl | h
        · exact Finset.mem_insert_self _ _
        · rcases Finset.mem_insert.mp h with rfl | h
          · exact absurd hde hnr
          · exact Finset.mem_insert_of_mem h
      · rcases hSideal with rfl | hS
        · simp at heS
        · exact Finset.mem_insert_of_mem (hS.2 e heS d hd hde)
  · rcases Finset.mem_insert.mp h with h | h
    · exact hxy h
    · exact hxS h
  · rw [Finset.insert_comm]
    exact hfxy
  · rw [Finset.insert_comm]
    exact hq

variable (r E) in
/-- The linear extensions: basic words of the ideal family spanning the carrier. -/
def LinExt : Type _ := {w : List α // Basic (linext r E) w ∧ w.toFinset = E}

/-- Adjacency of linear extensions: one adjacent transposition. -/
def Adj (u v : LinExt r E) : Prop := AdjSwap u.1 v.1

theorem Adj.symm {u v : LinExt r E} (h : Adj u v) : Adj v u := by
  obtain ⟨p, x, y, q, h₁, h₂⟩ := h
  exact ⟨p, y, x, q, h₂, h₁⟩

/-- The declared two-cells: commuting squares of swaps at positions
apart, and braid hexagons of swaps at overlapping positions. -/
inductive Cell : ∀ {u v : LinExt r E}, Zig Adj u v → Zig Adj u v → Prop
  | square {u u₁ u₂ d : LinExt r E} (p : List α) (x y : α) (m : List α) (z w : α) (q : List α)
      (hu : u.1 = p ++ x :: y :: (m ++ z :: w :: q))
      (hu₁ : u₁.1 = p ++ y :: x :: (m ++ z :: w :: q))
      (hu₂ : u₂.1 = p ++ x :: y :: (m ++ w :: z :: q))
      (hd : d.1 = p ++ y :: x :: (m ++ w :: z :: q))
      (h₁ : Adj u u₁) (h₂ : Adj u₁ d) (h₃ : Adj u u₂) (h₄ : Adj u₂ d) :
      Cell (Zig.cons h₁ (Zig.cons h₂ (Zig.nil d))) (Zig.cons h₃ (Zig.cons h₄ (Zig.nil d)))
  | hexagon {u a₁ a₂ b₁ b₂ d : LinExt r E} (p : List α) (x y z : α) (q : List α)
      (hu : u.1 = p ++ x :: y :: z :: q) (ha₁ : a₁.1 = p ++ y :: x :: z :: q)
      (ha₂ : a₂.1 = p ++ y :: z :: x :: q) (hb₁ : b₁.1 = p ++ x :: z :: y :: q)
      (hb₂ : b₂.1 = p ++ z :: x :: y :: q) (hd : d.1 = p ++ z :: y :: x :: q)
      (h₁ : Adj u a₁) (h₂ : Adj a₁ a₂) (h₃ : Adj a₂ d) (h₄ : Adj u b₁) (h₅ : Adj b₁ b₂)
      (h₆ : Adj b₂ d) :
      Cell (Zig.cons h₁ (Zig.cons h₂ (Zig.cons h₃ (Zig.nil d))))
        (Zig.cons h₄ (Zig.cons h₅ (Zig.cons h₆ (Zig.nil d))))

/-- The height of a linear extension: its inversion count against a target. -/
def height (t u : LinExt r E) : ℕ := inversions u.1 t.1

theorem mem_of_mem {u v : LinExt r E} {x : α} (hx : x ∈ u.1) : x ∈ v.1 := by
  rw [← List.mem_toFinset, v.2.2, ← u.2.2]
  exact List.mem_toFinset.mpr hx

/-- One lowering swap, as an adjacency with its height equation. -/
theorem swap_dec (t : LinExt r E) {v v' : LinExt r E} {p q : List α} {x y : α}
    (hv : v.1 = p ++ x :: y :: q) (hv' : v'.1 = p ++ y :: x :: q)
    (hlt : t.1.idxOf y < t.1.idxOf x) : Adj v v' ∧ height t v' + 1 = height t v := by
  refine ⟨⟨p, x, y, q, hv, hv'⟩, ?_⟩
  simp only [height]
  rw [hv, hv']
  exact (inversions_swap_of_lt t.1 p q hlt).symm

/-- A lowering swap lands on a linear extension. -/
theorem swap_step (t : LinExt r E) (v : LinExt r E) (p q : List α) (x y : α)
    (hv : v.1 = p ++ x :: y :: q) (hlt : t.1.idxOf y < t.1.idxOf x) :
    ∃ v' : LinExt r E, v'.1 = p ++ y :: x :: q ∧ Adj v v' ∧ height t v' + 1 = height t v := by
  have hb : Basic (linext r E) (p ++ y :: x :: q) :=
    step_of_decreasing t.2.1 t.2.2 (hv ▸ v.2.1) (hv ▸ v.2.2) hlt
  have hE : (p ++ y :: x :: q).toFinset = E := by
    rw [← v.2.2, hv]
    ext e
    simp only [List.mem_toFinset, List.mem_append, List.mem_cons]
    tauto
  obtain ⟨h₁, h₂⟩ := swap_dec t (v' := ⟨_, hb, hE⟩) hv rfl hlt
  exact ⟨⟨_, hb, hE⟩, rfl, h₁, h₂⟩

/-- The target's order on a lowering swap out of a linear extension. -/
theorem lt_of_step (t : LinExt r E) {u v : LinExt r E} {p q : List α} {x y : α}
    (hu : u.1 = p ++ x :: y :: q) (hv : v.1 = p ++ y :: x :: q)
    (hd : height t v + 1 = height t u) : t.1.idxOf y < t.1.idxOf x := by
  have hnd : (p ++ x :: y :: q).Nodup := hu ▸ u.2.1.nodup
  have hx : x ∈ t.1 := mem_of_mem (u := u) (by simp [hu])
  have hy : y ∈ t.1 := mem_of_mem (u := u) (by simp [hu])
  simp only [height] at hd
  rw [hu, hv] at hd
  exact idxOf_lt_of_dec hnd hx hy hd

/-- Two lowering swaps out of one word, the first no later than the
second, close by a declared cell. -/
theorem linext_peak_le (t : LinExt r E) {u b c : LinExt r E} (p₁ p₂ q₁ q₂ : List α)
    (x₁ y₁ x₂ y₂ : α) (hu₁ : u.1 = p₁ ++ x₁ :: y₁ :: q₁) (hb₁ : b.1 = p₁ ++ y₁ :: x₁ :: q₁)
    (hu₂ : u.1 = p₂ ++ x₂ :: y₂ :: q₂) (hc₂ : c.1 = p₂ ++ y₂ :: x₂ :: q₂)
    (hab : Adj u b) (hac : Adj u c) (hb : height t b + 1 = height t u)
    (hc : height t c + 1 = height t u) (hbc : b ≠ c) (hlen : p₁.length ≤ p₂.length) :
    ∃ (d : LinExt r E) (p : Zig Adj b d) (q : Zig Adj c d), IsDec (height t) p ∧
      IsDec (height t) q ∧ Htpy Adj Cell (Zig.cons hab p) (Zig.cons hac q) := by
  have hlt₁ := lt_of_step t hu₁ hb₁ hb
  have hlt₂ := lt_of_step t hu₂ hc₂ hc
  have hpre : p₁ <+: p₂ := by
    refine List.prefix_of_prefix_length_le (l₃ := u.1) ?_ ?_ hlen
    · rw [hu₁]
      exact List.prefix_append p₁ _
    · rw [hu₂]
      exact List.prefix_append p₂ _
  obtain ⟨m', rfl⟩ := hpre
  have heq : x₁ :: y₁ :: q₁ = m' ++ x₂ :: y₂ :: q₂ := by
    have := hu₁.symm.trans hu₂
    rw [List.append_assoc] at this
    exact List.append_cancel_left this
  rcases m' with _ | ⟨a, _ | ⟨a', m⟩⟩
  · simp only [List.nil_append, List.cons.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    simp only [List.append_nil] at hc₂
    exact absurd (Subtype.ext (hb₁.trans hc₂.symm)) hbc
  · simp only [List.singleton_append, List.cons.injEq] at heq
    obtain ⟨rfl, hyx, rfl⟩ := heq
    subst hyx
    have hlt₃ : t.1.idxOf y₂ < t.1.idxOf x₁ := hlt₂.trans hlt₁
    obtain ⟨a₂, ha₂, h₂, d₂⟩ := swap_step t b (p₁ ++ [y₁]) q₂ x₁ y₂ (by simp [hb₁]) hlt₃
    obtain ⟨d, hd, h₃, d₃⟩ := swap_step t a₂ p₁ (x₁ :: q₂) y₁ y₂ (by simp [ha₂]) hlt₂
    obtain ⟨b₂, hb₂, h₅, d₅⟩ := swap_step t c p₁ (y₁ :: q₂) x₁ y₂ (by simp [hc₂]) hlt₃
    have hd' : d.1 = (p₁ ++ [y₂]) ++ y₁ :: x₁ :: q₂ := by rw [hd]; simp
    obtain ⟨h₆, d₆⟩ := swap_dec t (v := b₂) (v' := d) (by simp [hb₂]) hd' hlt₁
    refine ⟨d, Zig.cons h₂ (Zig.cons h₃ (Zig.nil d)), Zig.cons h₅ (Zig.cons h₆ (Zig.nil d)),
      ⟨d₂, d₃, trivial⟩, ⟨d₅, d₆, trivial⟩, Htpy.cell ?_⟩
    exact Cell.hexagon p₁ x₁ y₁ y₂ q₂ (by simp [hu₁]) (by simp [hb₁]) (by simp [ha₂])
      (by simp [hc₂]) (by simp [hb₂]) (by simp [hd]) hab h₂ h₃ hac h₅ h₆
  · simp only [List.cons_append, List.cons.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    obtain ⟨d, hd, h₂, d₂⟩ := swap_step t b (p₁ ++ y₁ :: x₁ :: m) q₂ x₂ y₂ (by simp [hb₁]) hlt₂
    have hd' : d.1 = p₁ ++ y₁ :: x₁ :: (m ++ y₂ :: x₂ :: q₂) := by rw [hd]; simp
    obtain ⟨h₄, d₄⟩ := swap_dec t (v := c) (v' := d) (by simp [hc₂]) hd' hlt₁
    refine ⟨d, Zig.cons h₂ (Zig.nil d), Zig.cons h₄ (Zig.nil d), ⟨d₂, trivial⟩, ⟨d₄, trivial⟩,
      Htpy.cell ?_⟩
    exact Cell.square p₁ x₁ y₁ m x₂ y₂ q₂ (by simp [hu₁]) (by simp [hb₁])
      (by simp [hc₂]) hd' hab h₂ hac h₄

/-- **Lowering peaks of linear extensions close by a square or a hexagon.** -/
theorem linext_peak (t : LinExt r E) (u b c : LinExt r E) (hab : Adj u b) (hac : Adj u c)
    (hb : height t b + 1 = height t u) (hc : height t c + 1 = height t u) (hbc : b ≠ c) :
    ∃ (d : LinExt r E) (p : Zig Adj b d) (q : Zig Adj c d), IsDec (height t) p ∧
      IsDec (height t) q ∧ Htpy Adj Cell (Zig.cons hab p) (Zig.cons hac q) := by
  obtain ⟨p₁, x₁, y₁, q₁, hu₁, hb₁⟩ := id hab
  obtain ⟨p₂, x₂, y₂, q₂, hu₂, hc₂⟩ := id hac
  rcases le_total p₁.length p₂.length with hlen | hlen
  · exact linext_peak_le t p₁ p₂ q₁ q₂ x₁ y₁ x₂ y₂ hu₁ hb₁ hu₂ hc₂ hab hac hb hc hbc hlen
  · obtain ⟨d, p, q, hp, hq, hcell⟩ :=
      linext_peak_le t p₂ p₁ q₂ q₁ x₂ y₂ x₁ y₁ hu₂ hc₂ hu₁ hb₁ hac hab hc hb (Ne.symm hbc) hlen
    exact ⟨d, q, p, hq, hp, hcell.symm⟩

/-- **The square-hexagon complex of linear extensions is simply
connected.** Any two zigzags of adjacent transpositions between the
same linear extensions are homotopic under commuting squares, braid
hexagons, and backtracking. -/
theorem linext_coherent (t : LinExt r E) {u v : LinExt r E} (p q : Zig Adj u v) :
    Htpy Adj Cell p q := by
  refine coherent (μ := height t) (t := t) (fun h => h.symm) ?_ ?_ (linext_peak t) p q
  · intro a b h
    exact inversions_adjSwap h a.2.1.nodup fun x hx => mem_of_mem hx
  · intro a ha
    obtain ⟨w', hs, hd⟩ := exists_dec_step (linext r E) a.2.1 t.2.1 (a.2.2.trans t.2.2.symm)
      fun h => ha (Subtype.ext h)
    refine ⟨⟨w', hs.2, ?_⟩, hs.1, hd⟩
    rw [← a.2.2]
    exact Finset.ext fun x => by simp [hs.1.perm.mem_iff]

end LinearExtensions

/-! ## General coherence by the universal pivot

Over any union-closed family, the basic words of a spanned support,
joined by legal adjacent transpositions, form a square-hexagon complex
that is simply connected. The proof is the universal pivot: past the
longest common prefix of a word and its target, the target's
next letter trades places with its predecessor in the word. That swap is
legal by union closure and lowers the count, and every other lowering
swap links to it by one square or one hexagon. No accessibility is
used. -/

section WordLemmas

variable (F : UnionClosed α)

/-- A basic word splits into a basic prefix and a basic word from the
prefix set. -/
theorem basic_append_iff (p s : List α) :
    Basic F (p ++ s) ↔ Basic F p ∧ BasicFrom F p.toFinset s := by
  unfold Basic
  rw [basicFrom_append, Finset.empty_union]

variable {F}

/-- The prefix set of a basic word is empty or feasible. -/
theorem prefix_feasible {p s : List α} (h : Basic F (p ++ s)) :
    p.toFinset = ∅ ∨ F.Feasible p.toFinset := by
  by_cases hp : p = []
  · subst hp
    exact Or.inl rfl
  · have := basicFrom_feasible_toFinset F ∅ p ((basic_append_iff F p s).mp h).1 hp
    rw [Finset.empty_union] at this
    exact Or.inr this

/-- **Feasible extensions persist** above a set that is empty or
feasible. -/
theorem feasible_insert_of_subset {A B : Finset α} {a : α} (hAB : A ⊆ B)
    (hB : B = ∅ ∨ F.Feasible B) (hA : F.Feasible (insert a A)) : F.Feasible (insert a B) := by
  rcases hB with rfl | hB
  · rwa [Finset.subset_empty.mp hAB] at hA
  · have := F.union _ _ hB hA
    rwa [Finset.union_insert, Finset.union_eq_left.mpr hAB] at this

/-- **Distant swaps commute.** -/
theorem basic_square {p m q : List α} {x y z w : α}
    (h₁ : Basic F (p ++ y :: x :: (m ++ z :: w :: q)))
    (h₂ : Basic F (p ++ x :: y :: (m ++ w :: z :: q))) :
    Basic F (p ++ y :: x :: (m ++ w :: z :: q)) := by
  have e₁ : p ++ y :: x :: (m ++ z :: w :: q) = (p ++ y :: x :: m) ++ z :: w :: q := by simp
  have e₂ : p ++ x :: y :: (m ++ w :: z :: q) = (p ++ x :: y :: m) ++ w :: z :: q := by simp
  have e₃ : p ++ y :: x :: (m ++ w :: z :: q) = (p ++ y :: x :: m) ++ w :: z :: q := by simp
  rw [e₁, basic_append_iff] at h₁
  rw [e₂, basic_append_iff] at h₂
  rw [e₃, basic_append_iff]
  refine ⟨h₁.1, ?_⟩
  have hs : (p ++ x :: y :: m).toFinset = (p ++ y :: x :: m).toFinset := by
    ext e
    simp only [List.mem_toFinset, List.mem_append, List.mem_cons]
    tauto
  exact hs ▸ h₂.2

/-- A basic prefix extends by three fresh letters and a tail when the
extensions by the first letter, by the second letter, and by all three
are feasible, and the tail is basic from the full set. -/
theorem basic_of_triple {p q : List α} {x y z : α} (hp : Basic F p)
    (hx : x ∉ p.toFinset) (hy : y ∉ p.toFinset) (hz : z ∉ p.toFinset)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hfx : F.Feasible (insert x p.toFinset)) (hfy : F.Feasible (insert y p.toFinset))
    (hfT : F.Feasible (insert z (insert y (insert x p.toFinset))))
    (hq : BasicFrom F (insert z (insert y (insert x p.toFinset))) q) :
    Basic F (p ++ x :: y :: z :: q) := by
  rw [basic_append_iff]
  refine ⟨hp, hx, hfx, ?_, ?_, ?_, hfT, hq⟩
  · simp only [Finset.mem_insert, not_or]
    exact ⟨Ne.symm hxy, hy⟩
  · have := F.union _ _ hfx hfy
    have he : insert x p.toFinset ∪ insert y p.toFinset = insert y (insert x p.toFinset) := by
      ext e
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    rwa [he] at this
  · simp only [Finset.mem_insert, not_or]
    exact ⟨Ne.symm hyz, Ne.symm hxz, hz⟩

/-- **The hexagon fills.** When one order of a triple after a prefix
is basic and the prefix set extends by each of the other two letters,
the other five orders are basic. -/
theorem basic_hexagon {p q : List α} {x y z : α} (hw : Basic F (p ++ x :: y :: z :: q))
    (hfy : F.Feasible (insert y p.toFinset)) (hfz : F.Feasible (insert z p.toFinset)) :
    Basic F (p ++ y :: x :: z :: q) ∧ Basic F (p ++ y :: z :: x :: q) ∧
      Basic F (p ++ x :: z :: y :: q) ∧ Basic F (p ++ z :: x :: y :: q) ∧
        Basic F (p ++ z :: y :: x :: q) := by
  rw [basic_append_iff] at hw
  obtain ⟨hp, hx, hfx, hy', -, hz', hfT, hq⟩ := hw
  simp only [Finset.mem_insert, not_or] at hy' hz'
  obtain ⟨hyx, hy⟩ := hy'
  obtain ⟨hzy, hzx, hz⟩ := hz'
  have tr : ∀ a b c : α, (∀ e, e = a ∨ e = b ∨ e = c ↔ e = x ∨ e = y ∨ e = z) →
      F.Feasible (insert c (insert b (insert a p.toFinset))) ∧
        BasicFrom F (insert c (insert b (insert a p.toFinset))) q := by
    intro a b c h
    have hT : insert c (insert b (insert a p.toFinset)) =
        insert z (insert y (insert x p.toFinset)) := by
      ext e
      have := h e
      simp only [Finset.mem_insert]
      tauto
    rw [hT]
    exact ⟨hfT, hq⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨h₁, h₂⟩ := tr y x z (fun e => by tauto)
    exact basic_of_triple hp hy hx hz hyx (Ne.symm hzy) (Ne.symm hzx) hfy hfx h₁ h₂
  · obtain ⟨h₁, h₂⟩ := tr y z x (fun e => by tauto)
    exact basic_of_triple hp hy hz hx (Ne.symm hzy) hyx hzx hfy hfz h₁ h₂
  · obtain ⟨h₁, h₂⟩ := tr x z y (fun e => by tauto)
    exact basic_of_triple hp hx hz hy (Ne.symm hzx) (Ne.symm hyx) hzy hfx hfz h₁ h₂
  · obtain ⟨h₁, h₂⟩ := tr z x y (fun e => by tauto)
    exact basic_of_triple hp hz hx hy hzx hzy (Ne.symm hyx) hfz hfx h₁ h₂
  · obtain ⟨h₁, h₂⟩ := tr z y x (fun e => by tauto)
    exact basic_of_triple hp hz hy hx hzy hzx hyx hfz hfy h₁ h₂

end WordLemmas


section Pivot

/-- Trade a letter with its immediate predecessor. -/
def swapPred (a : α) : List α → List α
  | b :: c :: v => if c = a then a :: b :: v else b :: swapPred a (c :: v)
  | l => l

/-- The universal pivot of a word toward a target: past their longest
common prefix, the target's next letter trades places with its
predecessor in the word. -/
def pivot : List α → List α → List α
  | x :: w, y :: t => if x = y then x :: pivot w t else swapPred y (x :: w)
  | w, _ => w

/-- A letter that is in a word and not its first letter has a
predecessor, and `swapPred` trades the two. -/
theorem swapPred_spec (a : α) : ∀ (l : List α), a ∈ l → l.head? ≠ some a →
    ∃ u b v, l = u ++ b :: a :: v ∧ swapPred a l = u ++ a :: b :: v
  | [], h, _ => absurd h List.not_mem_nil
  | [b], h, hh => by
    rw [List.mem_singleton] at h
    subst h
    exact absurd rfl hh
  | b :: c :: v, h, hh => by
    by_cases hc : c = a
    · subst hc
      exact ⟨[], b, v, rfl, by simp [swapPred]⟩
    · have hb : b ≠ a := fun hb => hh (by simp [hb])
      have h' : a ∈ c :: v := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hb
        · exact h
      obtain ⟨u, b', v', h₁, h₂⟩ := swapPred_spec a (c :: v) h' (by simpa using hc)
      refine ⟨b :: u, b', v', by rw [h₁]; rfl, ?_⟩
      simp only [swapPred, hc, if_false]
      rw [h₂]
      rfl

/-- **The pivot's shape.** Two distinct duplicate-free words over one
set have a common prefix `q` after which the target continues with `a`
and the word holds `a` later, after a predecessor `b`; the pivot trades
`b` and `a`. -/
theorem pivot_spec : ∀ (w t : List α), w.Nodup → t.Nodup → w.toFinset = t.toFinset → w ≠ t →
    ∃ q u v t' : List α, ∃ a b : α, w = q ++ u ++ b :: a :: v ∧ t = q ++ a :: t' ∧
      pivot w t = q ++ u ++ a :: b :: v
  | [], t, _, _, h, hne => by
    have : t = [] := (List.toFinset_eq_empty_iff t).mp (by simpa using h.symm)
    exact absurd this.symm hne
  | x :: w, [], _, _, h, _ => by
    simp at h
  | x :: w, y :: t, hw, ht, h, hne => by
    by_cases hxy : x = y
    · subst hxy
      have hw' := (List.nodup_cons.mp hw)
      have ht' := (List.nodup_cons.mp ht)
      have hne' : w ≠ t := fun h' => hne (by rw [h'])
      have h' : w.toFinset = t.toFinset := by
        have := congrArg (fun s => Finset.erase s x) h
        simp only [List.toFinset_cons] at this
        rwa [Finset.erase_insert (List.mem_toFinset.not.mpr hw'.1),
          Finset.erase_insert (List.mem_toFinset.not.mpr ht'.1)] at this
      obtain ⟨q, u, v, t', a, b, h₁, h₂, h₃⟩ := pivot_spec w t hw'.2 ht'.2 h' hne'
      refine ⟨x :: q, u, v, t', a, b, by rw [h₁]; rfl, by rw [h₂]; rfl, ?_⟩
      simp only [pivot, if_true]
      rw [h₃]
      rfl
    · have hy : y ∈ x :: w := by
        rw [← List.mem_toFinset, h]
        simp
      obtain ⟨u, b, v, h₁, h₂⟩ := swapPred_spec y (x :: w) hy (by simpa using hxy)
      refine ⟨[], u, v, t, y, b, by simpa using h₁, rfl, ?_⟩
      simp only [pivot, hxy, if_false]
      simpa using h₂

/-- The target's next letter sits at the length of the common prefix. -/
theorem idxOf_next {q t' : List α} {a : α} (ha : a ∉ q) :
    (q ++ a :: t').idxOf a = q.length := by
  rw [List.idxOf_append_of_notMem ha, List.idxOf_cons_self, Nat.add_zero]

/-- Every other letter outside the common prefix sits later. -/
theorem lt_idxOf_of_notMem {q t' : List α} {a x : α} (hxq : x ∉ q) (hxa : x ≠ a) :
    q.length < (q ++ a :: t').idxOf x := by
  rw [List.idxOf_append_of_notMem hxq, List.idxOf_cons_ne t' (Ne.symm hxa)]
  omega

/-- Letters of the common prefix sit earlier. -/
theorem idxOf_lt_of_mem_prefix {q l : List α} {x : α} (hx : x ∈ q) :
    (q ++ l).idxOf x < q.length := by
  rw [List.idxOf_append_of_mem hx]
  exact List.idxOf_lt_length_iff.mpr hx

omit [DecidableEq α] in
/-- A letter of the second part of a duplicate-free concatenation is
not in the first part. -/
theorem notMem_of_nodup_append {l₁ l₂ : List α} (h : (l₁ ++ l₂).Nodup) {x : α} (hx : x ∈ l₂) :
    x ∉ l₁ :=
  fun h₁ => (List.nodup_append.mp h).2.2 x h₁ x hx rfl


variable {F : UnionClosed α}

/-- **The pivot is legal.** Its one new prefix set `supp(Q) ∪ {a}` is
the union of the word's prefix set `supp(Q)` and the target's prefix
set `supp(q) ∪ {a}`. -/
theorem pivot_step {q Q v t' : List α} {a b : α} (hw : Basic F (Q ++ b :: a :: v))
    (ht : Basic F (q ++ a :: t')) (hqQ : ∀ e ∈ q, e ∈ Q) : Basic F (Q ++ a :: b :: v) := by
  have hfa : F.Feasible (insert a q.toFinset) := ((basic_append_iff F q _).mp ht).2.2.1
  have hQf := prefix_feasible hw
  have hsub : q.toFinset ⊆ Q.toFinset := fun e he =>
    List.mem_toFinset.mpr (hqQ e (List.mem_toFinset.mp he))
  rw [basic_append_iff] at hw ⊢
  obtain ⟨hQb, hbS, -, haS, hfab, hv⟩ := hw
  have hba : b ≠ a := by
    rintro rfl
    exact haS (Finset.mem_insert_self _ _)
  refine ⟨hQb, fun h => haS (Finset.mem_insert_of_mem h),
    feasible_insert_of_subset hsub hQf hfa, ?_, ?_, ?_⟩
  · simp only [Finset.mem_insert, not_or]
    exact ⟨hba, hbS⟩
  · rw [Finset.insert_comm]
    exact hfab
  · rw [Finset.insert_comm]
    exact hv

/-- **No lowering swap right of the pivot.** The letter after the
pivot's pair lies outside the common prefix, so the target places it
after `a`. -/
theorem pivot_right {q Q v t' : List α} {a b y : α} (hw : (Q ++ b :: a :: y :: v).Nodup)
    (ht : (q ++ a :: t').Nodup) (hqQ : ∀ e ∈ q, e ∈ Q) :
    (q ++ a :: t').idxOf a < (q ++ a :: t').idxOf y := by
  have haq : a ∉ q := notMem_of_nodup_append ht List.mem_cons_self
  have hyQ : y ∉ Q := notMem_of_nodup_append hw (by simp)
  have hya : y ≠ a := by
    rintro rfl
    have := (List.nodup_append.mp hw).2.1
    simp only [List.nodup_cons, List.mem_cons] at this
    tauto
  rw [idxOf_next haq]
  exact lt_idxOf_of_notMem (fun h => hyQ (hqQ y h)) hya

/-- **A lowering swap left of the pivot closes by a hexagon.** Let the
word be `p·x·b·a·v` with pivot `b·a`, and let the swap of `x` and `b`
be legal and lowering. Then `x` lies outside the common prefix `q`, so
the prefix set `P` of `p` contains the set of `q`. `P ∪ {a}` is feasible by union with
the target's prefix set, `P ∪ {b}` by the legal swap, and `P ∪ {x}` as
a prefix set of the word; union closure gives the other four orders. -/
theorem pivot_left {q u p v t' : List α} {a b x : α} (hQ : q ++ u = p ++ [x])
    (hw : Basic F (p ++ x :: b :: a :: v)) (ht : Basic F (q ++ a :: t'))
    (hc : Basic F (p ++ b :: x :: a :: v))
    (hlt : (q ++ a :: t').idxOf b < (q ++ a :: t').idxOf x) :
    Basic F (p ++ b :: a :: x :: v) ∧ Basic F (p ++ x :: a :: b :: v) ∧
      Basic F (p ++ a :: x :: b :: v) ∧ Basic F (p ++ a :: b :: x :: v) := by
  have hw₂ : (p ++ [x] ++ b :: a :: v).Nodup := by simpa using hw.nodup
  have haq : a ∉ q := notMem_of_nodup_append ht.nodup List.mem_cons_self
  have hbq : b ∉ q := fun h => notMem_of_nodup_append hw₂ List.mem_cons_self
    (hQ ▸ List.mem_append_left u h)
  have hba : b ≠ a := by
    rintro rfl
    exact (List.nodup_cons.mp (List.nodup_append.mp hw₂).2.1).1 List.mem_cons_self
  have hxq : x ∉ q := fun h => by
    have h₁ := idxOf_lt_of_mem_prefix (l := a :: t') h
    have h₂ := lt_idxOf_of_notMem (t' := t') hbq hba
    omega
  have hsub : q.toFinset ⊆ p.toFinset := fun e he => by
    have he' := List.mem_toFinset.mp he
    have := hQ ▸ List.mem_append_left u he'
    simp only [List.mem_append, List.mem_singleton] at this
    rcases this with h | rfl
    · exact List.mem_toFinset.mpr h
    · exact absurd he' hxq
  have hfa : F.Feasible (insert a q.toFinset) := ((basic_append_iff F q _).mp ht).2.2.1
  have hfaP := feasible_insert_of_subset hsub (prefix_feasible hw) hfa
  have hfbP : F.Feasible (insert b p.toFinset) := ((basic_append_iff F p _).mp hc).2.2.1
  obtain ⟨-, hA₂, hB₁, hB₂, hD⟩ := basic_hexagon hw hfbP hfaP
  exact ⟨hA₂, hB₁, hB₂, hD⟩

end Pivot

section Words

variable (F : UnionClosed α) (X : Finset α)

/-- The basic words of a support. -/
def BasicWord : Type _ := {w : List α // Basic F w ∧ w.toFinset = X}

variable {F X}

/-- A support is spanned exactly when it has a basic word. -/
theorem spanned_iff_nonempty : Spanned F X ↔ Nonempty (BasicWord F X) :=
  ⟨fun ⟨w, h⟩ => ⟨⟨w, h⟩⟩, fun ⟨w⟩ => ⟨w.1, w.2⟩⟩

namespace BasicWord

/-- Adjacency of basic words: one adjacent transposition. Both ends are
basic, so the swap is legal. -/
def Adj (u v : BasicWord F X) : Prop := AdjSwap u.1 v.1

theorem Adj.symm {u v : BasicWord F X} (h : Adj u v) : Adj v u := by
  obtain ⟨p, x, y, q, h₁, h₂⟩ := h
  exact ⟨p, y, x, q, h₂, h₁⟩

/-- The declared two-cells: commuting squares of swaps at positions
apart, and braid hexagons of swaps at overlapping positions. -/
inductive Cell : ∀ {u v : BasicWord F X}, Zig Adj u v → Zig Adj u v → Prop
  | square {u u₁ u₂ d : BasicWord F X} (p : List α) (x y : α) (m : List α) (z w : α) (q : List α)
      (hu : u.1 = p ++ x :: y :: (m ++ z :: w :: q))
      (hu₁ : u₁.1 = p ++ y :: x :: (m ++ z :: w :: q))
      (hu₂ : u₂.1 = p ++ x :: y :: (m ++ w :: z :: q))
      (hd : d.1 = p ++ y :: x :: (m ++ w :: z :: q))
      (h₁ : Adj u u₁) (h₂ : Adj u₁ d) (h₃ : Adj u u₂) (h₄ : Adj u₂ d) :
      Cell (Zig.cons h₁ (Zig.cons h₂ (Zig.nil d))) (Zig.cons h₃ (Zig.cons h₄ (Zig.nil d)))
  | hexagon {u a₁ a₂ b₁ b₂ d : BasicWord F X} (p : List α) (x y z : α) (q : List α)
      (hu : u.1 = p ++ x :: y :: z :: q) (ha₁ : a₁.1 = p ++ y :: x :: z :: q)
      (ha₂ : a₂.1 = p ++ y :: z :: x :: q) (hb₁ : b₁.1 = p ++ x :: z :: y :: q)
      (hb₂ : b₂.1 = p ++ z :: x :: y :: q) (hd : d.1 = p ++ z :: y :: x :: q)
      (h₁ : Adj u a₁) (h₂ : Adj a₁ a₂) (h₃ : Adj a₂ d) (h₄ : Adj u b₁) (h₅ : Adj b₁ b₂)
      (h₆ : Adj b₂ d) :
      Cell (Zig.cons h₁ (Zig.cons h₂ (Zig.cons h₃ (Zig.nil d))))
        (Zig.cons h₄ (Zig.cons h₅ (Zig.cons h₆ (Zig.nil d))))

/-- The height of a basic word: its inversion count against a target. -/
def height (t u : BasicWord F X) : ℕ := inversions u.1 t.1

theorem mem_of_mem {u v : BasicWord F X} {x : α} (hx : x ∈ u.1) : x ∈ v.1 := by
  rw [← List.mem_toFinset, v.2.2, ← u.2.2]
  exact List.mem_toFinset.mpr hx

/-- One lowering swap, as an adjacency with its height equation. -/
theorem swap_dec (t : BasicWord F X) {v v' : BasicWord F X} {p q : List α} {x y : α}
    (hv : v.1 = p ++ x :: y :: q) (hv' : v'.1 = p ++ y :: x :: q)
    (hlt : t.1.idxOf y < t.1.idxOf x) : Adj v v' ∧ height t v' + 1 = height t v := by
  refine ⟨⟨p, x, y, q, hv, hv'⟩, ?_⟩
  simp only [height]
  rw [hv, hv']
  exact (inversions_swap_of_lt t.1 p q hlt).symm

/-- A legal lowering swap lands on a basic word of the support. -/
theorem swap_step (t v : BasicWord F X) (p q : List α) (x y : α)
    (hv : v.1 = p ++ x :: y :: q) (hlt : t.1.idxOf y < t.1.idxOf x)
    (hb : Basic F (p ++ y :: x :: q)) :
    ∃ v' : BasicWord F X, v'.1 = p ++ y :: x :: q ∧ Adj v v' ∧ height t v' + 1 = height t v := by
  have hE : (p ++ y :: x :: q).toFinset = X := by
    rw [← v.2.2, hv]
    ext e
    simp only [List.mem_toFinset, List.mem_append, List.mem_cons]
    tauto
  obtain ⟨h₁, h₂⟩ := swap_dec t (v' := ⟨_, hb, hE⟩) hv rfl hlt
  exact ⟨⟨_, hb, hE⟩, rfl, h₁, h₂⟩

/-- The target's order on a lowering swap. -/
theorem lt_of_step (t : BasicWord F X) {u v : BasicWord F X} {p q : List α} {x y : α}
    (hu : u.1 = p ++ x :: y :: q) (hv : v.1 = p ++ y :: x :: q)
    (hd : height t v + 1 = height t u) : t.1.idxOf y < t.1.idxOf x := by
  have hnd : (p ++ x :: y :: q).Nodup := hu ▸ u.2.1.nodup
  have hx : x ∈ t.1 := mem_of_mem (u := u) (by simp [hu])
  have hy : y ∈ t.1 := mem_of_mem (u := u) (by simp [hu])
  simp only [height] at hd
  rw [hu, hv] at hd
  exact idxOf_lt_of_dec hnd hx hy hd

end BasicWord

end Words


section PivotPeak

variable {F : UnionClosed α} {X : Finset α}

/-- **The universal pivot.** Every basic word off the target has one
lowering swap, the pivot `pivot w t`, that closes with each other
lowering swap by lowering paths and one declared cell: a swap
immediately right of it never lowers (`pivot_right`), one immediately
left closes by a hexagon (`pivot_left`), and one two or more positions
away closes by a square (`basic_square`). -/
theorem word_pivot (t w : BasicWord F X) (hne : w ≠ t) :
    ∃ (b : BasicWord F X) (hab : BasicWord.Adj w b), b.1 = pivot w.1 t.1 ∧
      BasicWord.height t b + 1 = BasicWord.height t w ∧
      ∀ (c : BasicWord F X) (hac : BasicWord.Adj w c),
        BasicWord.height t c + 1 = BasicWord.height t w → b ≠ c →
        ∃ (d : BasicWord F X) (p : Zig BasicWord.Adj b d) (q : Zig BasicWord.Adj c d),
          IsDec (BasicWord.height t) p ∧ IsDec (BasicWord.height t) q ∧
            Htpy BasicWord.Adj BasicWord.Cell (Zig.cons hab p) (Zig.cons hac q) := by
  have hX : w.1.toFinset = t.1.toFinset := w.2.2.trans t.2.2.symm
  have hne' : w.1 ≠ t.1 := fun h => hne (Subtype.ext h)
  obtain ⟨q, u, v, t', a, b, hw, ht, hpv⟩ :=
    pivot_spec w.1 t.1 w.2.1.nodup t.2.1.nodup hX hne'
  generalize hQ : q ++ u = Q at hw hpv
  have hwnd : (Q ++ b :: a :: v).Nodup := hw ▸ w.2.1.nodup
  have htb : Basic F (q ++ a :: t') := ht ▸ t.2.1
  have haq : a ∉ q := notMem_of_nodup_append htb.nodup List.mem_cons_self
  have hqQ : ∀ e ∈ q, e ∈ Q := fun e he => hQ ▸ List.mem_append_left u he
  have hbq : b ∉ q := fun h => notMem_of_nodup_append hwnd List.mem_cons_self (hqQ b h)
  have hba : b ≠ a := by
    rintro rfl
    exact (List.nodup_cons.mp (List.nodup_append.mp hwnd).2.1).1 List.mem_cons_self
  have hab_lt : t.1.idxOf a < t.1.idxOf b := by
    rw [ht, idxOf_next haq]
    exact lt_idxOf_of_notMem hbq hba
  obtain ⟨πw, hπw, hab, hπd⟩ :=
    BasicWord.swap_step t w Q v b a hw hab_lt (pivot_step (hw ▸ w.2.1) htb hqQ)
  refine ⟨πw, hab, hπw.trans hpv.symm, hπd, ?_⟩
  intro c hac hc hπc
  obtain ⟨p₂, x₂, y₂, q₂, hw₂, hc₂⟩ := id hac
  have hlt₂ := BasicWord.lt_of_step t hw₂ hc₂ hc
  rcases lt_or_ge p₂.length Q.length with hlen | hlen
  · -- The other swap lies left of the pivot.
    have hpre : p₂ <+: Q := List.prefix_of_prefix_length_le (l₃ := w.1)
      (by rw [hw₂]; exact List.prefix_append _ _) (by rw [hw]; exact List.prefix_append _ _)
      hlen.le
    obtain ⟨m', rfl⟩ := hpre
    have heq : x₂ :: y₂ :: q₂ = m' ++ b :: a :: v := by
      have := hw₂.symm.trans hw
      rw [List.append_assoc] at this
      exact List.append_cancel_left this
    rcases m' with _ | ⟨e, _ | ⟨e', m⟩⟩
    · simp at hlen
    · -- Immediately left: the hexagon.
      simp only [List.singleton_append, List.cons.injEq] at heq
      obtain ⟨hx2, hy2, hq2⟩ := heq
      rw [eq_comm] at hy2
      subst hx2 hy2 hq2
      have hw' : w.1 = p₂ ++ x₂ :: b :: a :: v := by rw [hw]; simp
      have hπw' : πw.1 = p₂ ++ x₂ :: a :: b :: v := by rw [hπw]; simp
      obtain ⟨hA₂, -, hB₂, hD⟩ :=
        pivot_left hQ (hw' ▸ w.2.1) htb (hc₂ ▸ c.2.1) (by rwa [ht] at hlt₂)
      have hax : t.1.idxOf a < t.1.idxOf x₂ := hab_lt.trans hlt₂
      obtain ⟨a₂, ha₂, h₂, d₂⟩ := BasicWord.swap_step t c (p₂ ++ [b]) v x₂ a
        (by rw [hc₂]; simp) hax (by simpa using hA₂)
      obtain ⟨d, hd, h₃, d₃⟩ := BasicWord.swap_step t a₂ p₂ (x₂ :: v) b a
        (by rw [ha₂]; simp) hab_lt hD
      obtain ⟨b₂, hb₂, h₅, d₅⟩ := BasicWord.swap_step t πw p₂ (b :: v) x₂ a hπw' hax hB₂
      obtain ⟨h₆, d₆⟩ := BasicWord.swap_dec t (v := b₂) (v' := d) (p := p₂ ++ [a]) (q := v)
        (x := x₂) (y := b) (by rw [hb₂]; simp) (by rw [hd]; simp) hlt₂
      refine ⟨d, Zig.cons h₅ (Zig.cons h₆ (Zig.nil d)), Zig.cons h₂ (Zig.cons h₃ (Zig.nil d)),
        ⟨d₅, d₆, trivial⟩, ⟨d₂, d₃, trivial⟩, (Htpy.cell ?_).symm⟩
      exact BasicWord.Cell.hexagon p₂ x₂ b a v hw' hc₂ (by rw [ha₂]; simp) hπw' hb₂ hd
        hac h₂ h₃ hab h₅ h₆
    · -- Two or more positions left: the square.
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨hx2, hy2, hq2⟩ := heq
      subst hx2 hy2 hq2
      have hw' : w.1 = p₂ ++ x₂ :: y₂ :: (m ++ b :: a :: v) := by rw [hw]; simp
      have hπw' : πw.1 = p₂ ++ x₂ :: y₂ :: (m ++ a :: b :: v) := by rw [hπw]; simp
      have hb : Basic F (p₂ ++ y₂ :: x₂ :: (m ++ a :: b :: v)) :=
        basic_square (hc₂ ▸ c.2.1) (hπw' ▸ πw.2.1)
      obtain ⟨d, hd, h₂, d₂⟩ := BasicWord.swap_step t c (p₂ ++ y₂ :: x₂ :: m) v b a
        (by rw [hc₂]; simp) hab_lt (by simpa using hb)
      have hd' : d.1 = p₂ ++ y₂ :: x₂ :: (m ++ a :: b :: v) := by rw [hd]; simp
      obtain ⟨h₄, d₄⟩ := BasicWord.swap_dec t (v := πw) (v' := d) hπw' hd' hlt₂
      refine ⟨d, Zig.cons h₄ (Zig.nil d), Zig.cons h₂ (Zig.nil d), ⟨d₄, trivial⟩, ⟨d₂, trivial⟩,
        (Htpy.cell ?_).symm⟩
      exact BasicWord.Cell.square p₂ x₂ y₂ m b a v hw' hc₂ hπw' hd' hac h₂ hab h₄
  · -- The other swap lies at or right of the pivot.
    have hpre : Q <+: p₂ := List.prefix_of_prefix_length_le (l₃ := w.1)
      (by rw [hw]; exact List.prefix_append _ _) (by rw [hw₂]; exact List.prefix_append _ _) hlen
    obtain ⟨m', rfl⟩ := hpre
    have heq : b :: a :: v = m' ++ x₂ :: y₂ :: q₂ := by
      have := hw.symm.trans hw₂
      rw [List.append_assoc] at this
      exact List.append_cancel_left this
    rcases m' with _ | ⟨e, _ | ⟨e', m⟩⟩
    · -- The same swap.
      simp only [List.nil_append, List.cons.injEq] at heq
      obtain ⟨hb2, ha2, hv2⟩ := heq
      subst hb2 ha2 hv2
      exact absurd (Subtype.ext (by rw [hπw, hc₂]; simp)) hπc
    · -- Immediately right: never lowering.
      simp only [List.singleton_append, List.cons.injEq] at heq
      obtain ⟨-, ha2, hv2⟩ := heq
      subst ha2 hv2
      have := pivot_right (t' := t') hwnd htb.nodup hqQ
      rw [ht] at hlt₂
      omega
    · -- Two or more positions right: the square.
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨he, he', hv2⟩ := heq
      subst he he' hv2
      have hc' : c.1 = Q ++ b :: a :: (m ++ y₂ :: x₂ :: q₂) := by rw [hc₂]; simp
      have hb : Basic F (Q ++ a :: b :: (m ++ y₂ :: x₂ :: q₂)) :=
        basic_square (hπw ▸ πw.2.1) (hc' ▸ c.2.1)
      obtain ⟨d, hd, h₂, d₂⟩ := BasicWord.swap_step t πw (Q ++ a :: b :: m) q₂ x₂ y₂
        (by rw [hπw]; simp) hlt₂ (by simpa using hb)
      have hd' : d.1 = Q ++ a :: b :: (m ++ y₂ :: x₂ :: q₂) := by rw [hd]; simp
      obtain ⟨h₄, d₄⟩ := BasicWord.swap_dec t (v := c) (v' := d) hc' hd' hab_lt
      refine ⟨d, Zig.cons h₂ (Zig.nil d), Zig.cons h₄ (Zig.nil d), ⟨d₂, trivial⟩, ⟨d₄, trivial⟩,
        Htpy.cell ?_⟩
      exact BasicWord.Cell.square Q b a m x₂ y₂ q₂ hw hπw hc' hd' hab h₂ hac h₄

end PivotPeak

section GeneralCoherence

variable {F : UnionClosed α} {X : Finset α}

/-- **Square-hexagon coherence of basic words.** Over every
union-closed family and every spanned support, any two zigzags of legal
adjacent transpositions between the same basic words are homotopic
under commuting squares, braid hexagons, and backtracking. The first
endpoint serves as the target; any basic word of the support would. -/
theorem basic_word_coherent {u v : BasicWord F X} (p q : Zig BasicWord.Adj u v) :
    Htpy BasicWord.Adj BasicWord.Cell p q := by
  refine coherent_pivot (μ := BasicWord.height u) (t := u) (fun h => h.symm) ?_ ?_ p q
  · intro a b h
    exact inversions_adjSwap h a.2.1.nodup fun x hx => BasicWord.mem_of_mem hx
  · intro a ha
    obtain ⟨b, hab, -, hb, hlink⟩ := word_pivot u a ha
    exact ⟨b, hab, hb, hlink⟩

end GeneralCoherence

section LinextInstance

variable {r : α → α → Prop} [DecidableRel r] {C : Finset α}

/-- A cell of basic words of the ideal family is a cell of linear
extensions. -/
theorem cell_of_word_cell {u v : LinExt r C} {p q : Zig Adj u v}
    (h : BasicWord.Cell (F := linext r C) (X := C) p q) : Cell p q := by
  cases h with
  | square p x y m z w q hu hu₁ hu₂ hd h₁ h₂ h₃ h₄ =>
    exact Cell.square p x y m z w q hu hu₁ hu₂ hd h₁ h₂ h₃ h₄
  | hexagon p x y z q hu ha₁ ha₂ hb₁ hb₂ hd h₁ h₂ h₃ h₄ h₅ h₆ =>
    exact Cell.hexagon p x y z q hu ha₁ ha₂ hb₁ hb₂ hd h₁ h₂ h₃ h₄ h₅ h₆

/-- `linext_coherent` as an instance of `basic_word_coherent`: linear
extensions are the basic words of the ideal family over the carrier. -/
theorem linext_coherent_of_basic_word {u v : LinExt r C} (p q : Zig Adj u v) :
    Htpy Adj Cell p q :=
  Htpy.mono cell_of_word_cell (basic_word_coherent (F := linext r C) (X := C) p q)

end LinextInstance

/-! ## Prefixes of committed words

A commitment that names one basic word per feasible set can promise
literal prefix stability only when the feasible sets form a chain, for
every choice of words. For one inclusion `A ⊆ X`, the canonical word of
`A` is a prefix of the canonical word of `X` exactly when `A` is the
support of the first `|A|` letters of `canon X`. Projection, not
prefix, is the stable relation: over an intersection-closed family, the
canonical word of `X` filtered to a feasible `A ⊆ X` is the canonical
word of `A` under every letter order. Among families with the empty set
feasible and every feasible set spanned, this property for every letter
order is exactly intersection closure. With a feasible carrier that
holds every feasible set, it is exactly the ideal families of a partial
order. -/

section Chains

variable (F : UnionClosed α)

/-- A choice of representatives: one basic word for each feasible set,
spanning that set. -/
structure Representatives where
  /-- The chosen word of a set. -/
  rep : Finset α → List α
  /-- Each chosen word is basic. -/
  basic : ∀ X, F.Feasible X → Basic F (rep X)
  /-- Each chosen word spans its set. -/
  support : ∀ X, F.Feasible X → (rep X).toFinset = X

/-- The feasible sets form a chain under inclusion. -/
def Nested : Prop := ∀ A B, F.Feasible A → F.Feasible B → A ⊆ B ∨ B ⊆ A

variable {F}

/-- Literal prefix stability: the word of each feasible subset is a
prefix of the word of the larger feasible set. -/
def Representatives.PrefixStable (ρ : Representatives F) : Prop :=
  ∀ A X, F.Feasible A → F.Feasible X → A ⊆ X → ρ.rep A <+: ρ.rep X

/-- **Prefix stability forces a chain**, for every choice of
representatives: the words of two feasible sets are prefixes of the word
of their union, so one is a prefix of the other. -/
theorem nested_of_prefixStable (ρ : Representatives F) (h : ρ.PrefixStable) : Nested F := by
  intro A B hA hB
  have hU := F.union A B hA hB
  have hAU := h A (A ∪ B) hA hU Finset.subset_union_left
  have hBU := h B (A ∪ B) hB hU Finset.subset_union_right
  rw [← ρ.support A hA, ← ρ.support B hB]
  rcases List.prefix_or_prefix_of_prefix hAU hBU with hp | hp
  · exact Or.inl fun x hx => List.mem_toFinset.mpr (hp.subset (List.mem_toFinset.mp hx))
  · exact Or.inr fun x hx => List.mem_toFinset.mpr (hp.subset (List.mem_toFinset.mp hx))

/-- In a chain, two basic words from one prefix set agree letter by
letter: the shorter is a prefix of the longer. -/
theorem prefix_of_nested (hF : Nested F) :
    ∀ (s : Finset α) (u w : List α), BasicFrom F s u → BasicFrom F s w →
      u.length ≤ w.length → u <+: w
  | _, [], _, _, _, _ => List.nil_prefix
  | _, _ :: _, [], _, _, h => absurd h (by simp)
  | s, x :: u, y :: w, ⟨hx, hfx, hu⟩, ⟨hy, hfy, hw⟩, h => by
    have hxy : x = y := by
      rcases hF _ _ hfx hfy with hs | hs
      · rcases Finset.mem_insert.mp (hs (Finset.mem_insert_self x s)) with h | h
        · exact h
        · exact absurd h hx
      · rcases Finset.mem_insert.mp (hs (Finset.mem_insert_self y s)) with h | h
        · exact h.symm
        · exact absurd h hy
    subst hxy
    exact (List.prefix_cons_inj x).mpr
      (prefix_of_nested hF _ u w hu hw (by simpa using h))

/-- **In a chain every choice is prefix-stable.** -/
theorem prefixStable_of_nested (hF : Nested F) (ρ : Representatives F) : ρ.PrefixStable := by
  intro A X hA hX hAX
  refine prefix_of_nested hF ∅ _ _ (ρ.basic A hA) (ρ.basic X hX) ?_
  rw [← List.toFinset_card_of_nodup (ρ.basic A hA).nodup,
    ← List.toFinset_card_of_nodup (ρ.basic X hX).nodup, ρ.support A hA, ρ.support X hX]
  exact Finset.card_le_card hAX

/-- **The chain theorem.** When every feasible set is spanned, a
prefix-stable choice of representatives exists exactly when the
feasible sets form a chain. The result holds for every choice: in a
chain each choice is prefix-stable (`prefixStable_of_nested`), and
outside a chain no choice is, the greedy one included
(`nested_of_prefixStable`). -/
theorem exists_prefixStable_iff (hsp : ∀ X, F.Feasible X → Spanned F X) :
    (∃ ρ : Representatives F, ρ.PrefixStable) ↔ Nested F := by
  constructor
  · rintro ⟨ρ, h⟩
    exact nested_of_prefixStable ρ h
  · intro hF
    classical
    let ρ : Representatives F :=
      { rep := fun X => if hX : F.Feasible X then (hsp X hX).choose else []
        basic := fun X hX => by
          simp only [dif_pos hX]
          exact (hsp X hX).choose_spec.1
        support := fun X hX => by
          simp only [dif_pos hX]
          exact (hsp X hX).choose_spec.2 }
    exact ⟨ρ, prefixStable_of_nested hF ρ⟩

end Chains

/-- A spanned support is empty or feasible. -/
theorem Spanned.empty_or_feasible {F : UnionClosed α} {A : Finset α} (h : Spanned F A) :
    A = ∅ ∨ F.Feasible A := by
  obtain ⟨w, hw, rfl⟩ := h
  rcases w with _ | ⟨x, w⟩
  · exact Or.inl rfl
  · have := basicFrom_feasible_toFinset F ∅ (x :: w) hw (List.cons_ne_nil x w)
    rw [Finset.empty_union] at this
    exact Or.inr this

/-- **Accessible families span every feasible set**: remove one element
whose removal stays feasible, span the rest, and append the element. -/
theorem spanned_of_accessible {F : UnionClosed α}
    (hacc : ∀ X, F.Feasible X → X.Nonempty → ∃ x ∈ X, F.Feasible (X.erase x)) :
    ∀ X, F.Feasible X → Spanned F X := by
  intro X
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    intro hX
    rcases X.eq_empty_or_nonempty with rfl | hne
    · exact ⟨[], trivial, rfl⟩
    · obtain ⟨x, hx, hfx⟩ := hacc X hX hne
      obtain ⟨w, hw, hwX⟩ := ih _ (Finset.erase_ssubset hx) hfx
      refine ⟨w ++ [x], ?_, ?_⟩
      · unfold Basic
        rw [basicFrom_append, Finset.empty_union, hwX]
        refine ⟨hw, Finset.notMem_erase x X, ?_, trivial⟩
        rwa [Finset.insert_erase hx]
      · rw [List.toFinset_append, hwX, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
          Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase hx]

omit [DecidableEq α] in
/-- A lexicographic comparison of equal-length words survives any two
continuations. -/
theorem lex_append_of_length_eq {r : α → α → Prop} :
    ∀ {l₁ l₂ : List α}, List.Lex r l₁ l₂ → l₁.length = l₂.length →
      ∀ s₁ s₂ : List α, List.Lex r (l₁ ++ s₁) (l₂ ++ s₂)
  | _, _, .nil, h, _, _ => by simp at h
  | _, _, .cons h, hl, s₁, s₂ =>
    List.Lex.cons (lex_append_of_length_eq h (by simpa using hl) s₁ s₂)
  | _, _, .rel h, _, _, _ => List.Lex.rel h

/-- Closure of the feasible sets under binary intersection. -/
def InterClosed (F : UnionClosed α) : Prop :=
  ∀ S T, F.Feasible S → F.Feasible T → F.Feasible (S ∩ T)

section GreedyPrefix

variable [LinearOrder α] (F : UnionClosed α) [DecidablePred F.Feasible]

/-- While the greedy word of `X` stays inside a support `A ⊆ X`, the
greedy word of `A` makes the same choices. -/
theorem greedy_of_prefix {A X : Finset α} (hAX : A ⊆ X) :
    ∀ (p s : List α) (S : Finset α), S ⊆ A → greedy F X S = p ++ s →
      S ∪ p.toFinset = A → greedy F A S = p
  | [], _, S, _, _, hp => by
    simp only [List.toFinset_nil, Finset.union_empty] at hp
    subst hp
    rw [greedy, dif_neg]
    rintro ⟨x, hx⟩
    rw [mem_continuations] at hx
    exact hx.2.1 hx.1
  | x :: p, s, S, hSA, hg, hp => by
    rw [greedy] at hg
    split_ifs at hg with h
    · simp only [List.cons_append, List.cons.injEq] at hg
      obtain ⟨hx, hrest⟩ := hg
      have hmem := Finset.min'_mem _ h
      rw [hx, mem_continuations] at hmem
      obtain ⟨-, hxS, hfx⟩ := hmem
      have hxA : x ∈ A := by
        rw [← hp]
        simp
      have hxc : x ∈ continuations F A S := (mem_continuations F).mpr ⟨hxA, hxS, hfx⟩
      have hne : (continuations F A S).Nonempty := ⟨x, hxc⟩
      have hmin : (continuations F A S).min' hne = x := by
        refine le_antisymm (Finset.min'_le _ _ hxc) ?_
        rw [← hx]
        apply Finset.min'_le
        have hm := Finset.min'_mem _ hne
        rw [mem_continuations] at hm ⊢
        exact ⟨hAX hm.1, hm.2.1, hm.2.2⟩
      rw [hx] at hrest
      rw [greedy, dif_pos hne, hmin]
      congr 1
      refine greedy_of_prefix hAX p s (insert x S) (Finset.insert_subset hxA hSA) hrest ?_
      rw [← hp, List.toFinset_cons]
      ext e
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    · exact absurd hg (by simp)

/-- **One inclusion.** The canonical word of a spanned `A ⊆ X` is a
literal prefix of the canonical word of `X` exactly when `A` is the
support of the first `|A|` letters of `canon X`. -/
theorem canon_prefix_iff {A X : Finset α} (hA : Spanned F A) (hAX : A ⊆ X) :
    canon F A <+: canon F X ↔ ((canon F X).take A.card).toFinset = A := by
  have hlen : (canon F A).length = A.card := by
    rw [← List.toFinset_card_of_nodup (canon_basic F hA).nodup, canon_toFinset F hA]
  constructor
  · intro h
    rw [← hlen, ← List.prefix_iff_eq_take.mp h, canon_toFinset F hA]
  · intro h
    have hg := greedy_of_prefix F hAX ((canon F X).take A.card) ((canon F X).drop A.card) ∅
      (Finset.empty_subset A) (List.take_append_drop _ _).symm (by rw [Finset.empty_union, h])
    unfold canon at hg ⊢
    rw [hg]
    exact List.take_prefix _ _

/-- **The relative word** `canon A ++ greedy X A` is a basic word over
`X` for spanned `A ⊆ X`. -/
theorem relative_basic {A X : Finset α} (hA : Spanned F A) (hX : Spanned F X) (hAX : A ⊆ X) :
    Basic F (canon F A ++ greedy F X A) ∧ (canon F A ++ greedy F X A).toFinset = X := by
  obtain ⟨hg, hgX⟩ := greedy_spec F hX _ A rfl hA.empty_or_feasible hAX
  refine ⟨?_, ?_⟩
  · unfold Basic
    rw [basicFrom_append, Finset.empty_union, canon_toFinset F hA]
    exact ⟨canon_basic F hA, hg⟩
  · rw [List.toFinset_append, canon_toFinset F hA, hgX]

/-- **The relative word is least.** For spanned `A` and `X`, among the
basic words over `X` whose first `|A|` letters have support `A`, the
relative word is lexicographically least (from `canon_lex_least` and
`greedy_lex`). -/
theorem relative_lex_least {A X : Finset α} (hA : Spanned F A) (hX : Spanned F X)
    {w : List α} (hw : Basic F w) (hwX : w.toFinset = X) (hpre : (w.take A.card).toFinset = A) :
    w = canon F A ++ greedy F X A ∨ List.Lex (· < ·) (canon F A ++ greedy F X A) w := by
  have hsplit := List.take_append_drop A.card w
  have hw' := hw
  unfold Basic at hw'
  rw [← hsplit, basicFrom_append, Finset.empty_union, hpre] at hw'
  obtain ⟨h₁, h₂⟩ := hw'
  have hX' : A ∪ (w.drop A.card).toFinset = X := by
    rw [← hwX]
    conv_rhs => rw [← hsplit]
    rw [List.toFinset_append, hpre]
  have hlen : (canon F A).length = (w.take A.card).length := by
    rw [← List.toFinset_card_of_nodup (canon_basic F hA).nodup, canon_toFinset F hA,
      ← List.toFinset_card_of_nodup (hw.nodup.sublist (List.take_sublist _ _)), hpre]
  rcases canon_lex_least F hA h₁ hpre with e₁ | l₁
  · rcases greedy_lex F hX (w.drop A.card) A h₂ hX' hA.empty_or_feasible with e₂ | l₂
    · left
      rw [← hsplit, e₁, e₂]
    · right
      rw [← hsplit, e₁]
      exact List.Lex.append_left _ l₂ _
  · right
    rw [← hsplit]
    exact lex_append_of_length_eq l₁ hlen _ _

/-- **Projection.** Over an intersection-closed family, the greedy word
of `X` from an empty or feasible prefix set `S`, restricted to the
letters of a feasible `A ⊆ X`, is the greedy word of `A` from `S ∩ A`. -/
theorem greedy_filter (hi : InterClosed F) {A X : Finset α} (hA : F.Feasible A) (hAX : A ⊆ X) :
    ∀ (n : ℕ) (S : Finset α), (X \ S).card = n → (S = ∅ ∨ F.Feasible S) →
      (greedy F X S).filter (· ∈ A) = greedy F A (S ∩ A) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hn hS
    have up : ∀ m ∈ continuations F A (S ∩ A), m ∈ continuations F X S := by
      intro m hm
      rw [mem_continuations] at hm ⊢
      obtain ⟨hmA, hmS, hf⟩ := hm
      refine ⟨hAX hmA, fun h => hmS (Finset.mem_inter.mpr ⟨h, hmA⟩), ?_⟩
      rcases hS with rfl | hS
      · simpa using hf
      · have := F.union _ _ hS hf
        have he : S ∪ insert m (S ∩ A) = insert m S := by
          ext e
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_inter]
          tauto
        rwa [he] at this
    rw [greedy]
    split_ifs with h
    · have hmem := Finset.min'_mem _ h
      have hle : ∀ m ∈ continuations F X S, (continuations F X S).min' h ≤ m :=
        fun m hm => Finset.min'_le _ m hm
      generalize (continuations F X S).min' h = x at hmem hle ⊢
      rw [mem_continuations] at hmem
      obtain ⟨hxX, hxS, hfx⟩ := hmem
      have hcard : (X \ insert x S).card < n := by
        rw [← hn]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset
          (Finset.sdiff_subset_sdiff subset_rfl (Finset.subset_insert _ _))]
        exact ⟨x, Finset.mem_sdiff.mpr ⟨hxX, hxS⟩, by simp⟩
      have hrec := ih _ hcard (insert x S) rfl (Or.inr hfx)
      by_cases hxA : x ∈ A
      · rw [List.filter_cons_of_pos (by simpa using hxA), hrec, Finset.insert_inter_of_mem hxA]
        have hxc : x ∈ continuations F A (S ∩ A) := by
          rw [mem_continuations]
          refine ⟨hxA, fun h => hxS (Finset.mem_inter.mp h).1, ?_⟩
          have := hi _ _ hfx hA
          rwa [Finset.insert_inter_of_mem hxA] at this
        have hne : (continuations F A (S ∩ A)).Nonempty := ⟨x, hxc⟩
        have hmin : (continuations F A (S ∩ A)).min' hne = x :=
          le_antisymm (Finset.min'_le _ _ hxc) (hle _ (up _ (Finset.min'_mem _ hne)))
        conv_rhs => rw [greedy, dif_pos hne, hmin]
      · rw [List.filter_cons_of_neg (by simpa using hxA), hrec, Finset.insert_inter_of_notMem hxA]
    · rw [List.filter_nil, greedy, dif_neg]
      rintro ⟨m, hm⟩
      exact h ⟨m, up m hm⟩

/-- **Projection of canonical words.** Over an intersection-closed
family, under every letter order, the canonical word of `X` filtered to
the letters of a feasible `A ⊆ X` is the canonical word of `A`. No set
needs to be spanned. -/
theorem canon_filter (hi : InterClosed F) {A X : Finset α} (hA : F.Feasible A) (hAX : A ⊆ X) :
    (canon F X).filter (· ∈ A) = canon F A := by
  have := greedy_filter F hi hA hAX _ ∅ rfl (Or.inl rfl)
  rw [Finset.empty_inter] at this
  exact this

omit [LinearOrder α] in
/-- The ideals of a relation inside a carrier are closed under
intersection. -/
theorem linext_interClosed (r : α → α → Prop) [DecidableRel r] (E : Finset α) :
    InterClosed (linext r E) := fun S T hS hT =>
  FloorFamily.mem_ideals.mp (FloorFamily.ideals_interClosed r E S
    (FloorFamily.mem_ideals.mpr hS) T (FloorFamily.mem_ideals.mpr hT))

/-- **Poset projection.** For the ideals of any relation inside a
carrier, under every letter order, the canonical word of `X` filtered to
the letters of an ideal `A ⊆ X` is the canonical word of `A`. -/
theorem linext_canon_filter {r : α → α → Prop} [DecidableRel r] {E : Finset α}
    [DecidablePred (linext r E).Feasible] {A X : Finset α} (hA : FloorFamily.IsIdeal r E A)
    (hAX : A ⊆ X) : (canon (linext r E) X).filter (· ∈ A) = canon (linext r E) A :=
  canon_filter (linext r E) (linext_interClosed r E) hA hAX

/-- When `p ++ s` is basic with support `U` and `s` ascends, `s` is the
greedy word of `U` from the support of `p`. -/
theorem greedy_eq_of_pairwise {U : Finset α} :
    ∀ (p s : List α), Basic F (p ++ s) → (p ++ s).toFinset = U → s.Pairwise (· < ·) →
      greedy F U p.toFinset = s
  | p, [], _, hU, _ => by
    rw [List.append_nil] at hU
    subst hU
    rw [greedy, dif_neg]
    rintro ⟨x, hx⟩
    rw [mem_continuations] at hx
    exact hx.2.1 hx.1
  | p, x :: s, hb, hU, hs => by
    rw [List.pairwise_cons] at hs
    have hnd := hb.nodup
    have hxp : x ∉ p.toFinset := fun h =>
      List.disjoint_of_nodup_append hnd (List.mem_toFinset.mp h) List.mem_cons_self
    have hb' := hb
    unfold Basic at hb'
    rw [basicFrom_append, Finset.empty_union] at hb'
    obtain ⟨-, -, hfx, -⟩ := hb'
    have hxc : x ∈ continuations F U p.toFinset :=
      (mem_continuations F).mpr ⟨by rw [← hU]; simp, hxp, hfx⟩
    have hne : (continuations F U p.toFinset).Nonempty := ⟨x, hxc⟩
    have hmin : (continuations F U p.toFinset).min' hne = x := by
      refine le_antisymm (Finset.min'_le _ _ hxc) (Finset.le_min' _ _ _ fun m hm => ?_)
      rw [mem_continuations] at hm
      obtain ⟨hmU, hmp, -⟩ := hm
      rw [← hU, List.mem_toFinset, List.mem_append] at hmU
      rcases hmU with hmp' | hms
      · exact absurd (List.mem_toFinset.mpr hmp') hmp
      · rcases List.mem_cons.mp hms with rfl | hms
        · exact le_rfl
        · exact (hs.1 m hms).le
    rw [greedy, dif_pos hne, hmin]
    congr 1
    have e : insert x p.toFinset = (p ++ [x]).toFinset := by
      rw [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
        Finset.union_comm, Finset.singleton_union]
    rw [e]
    exact greedy_eq_of_pairwise (p ++ [x]) s (by simpa using hb) (by simpa using hU) hs.2

end GreedyPrefix

/-! ## Projection characterizes intersection closure -/

section Characterization

variable {F : UnionClosed α} [DecidablePred F.Feasible]

variable (F) in
/-- Projection stability under every letter order: the canonical word
of a feasible `X` filtered to the letters of a feasible `A ⊆ X` is the
canonical word of `A`. -/
def ProjectionStable : Prop :=
  ∀ (o : LinearOrder α) (A X : Finset α), F.Feasible A → F.Feasible X → A ⊆ X →
    (@canon α _ o F _ X).filter (· ∈ A) = @canon α _ o F _ A

/-- In a duplicate-free word, the first-occurrence index increases along
the word. -/
theorem pairwise_idxOf : ∀ {l : List α}, l.Nodup → l.Pairwise fun x y => l.idxOf x < l.idxOf y
  | [], _ => List.Pairwise.nil
  | a :: l, h => by
    rw [List.nodup_cons] at h
    rw [List.pairwise_cons]
    have hne : ∀ y ∈ l, a ≠ y := fun y hy e => h.1 (e ▸ hy)
    refine ⟨fun y hy => ?_, (pairwise_idxOf h.2).imp_of_mem fun hx hy hlt => ?_⟩
    · rw [List.idxOf_cons_self, List.idxOf_cons_ne _ (hne y hy)]
      exact Nat.succ_pos _
    · rw [List.idxOf_cons_ne _ (hne _ hx), List.idxOf_cons_ne _ (hne _ hy)]
      exact Nat.succ_lt_succ hlt

/-- The letter order of a word's positions; the ambient order breaks
ties among the letters outside the word. -/
abbrev wordOrder [LinearOrder α] (W : List α) : LinearOrder α :=
  LinearOrder.lift' (fun x => toLex (W.idxOf x, x)) fun x y h => by
    simpa using congrArg (fun p => (ofLex p).2) h

/-- A duplicate-free word ascends in the order of its own positions. -/
theorem pairwise_wordOrder [LinearOrder α] {W : List α} (hW : W.Nodup) :
    @List.Pairwise α (@LT.lt α (wordOrder W).toLT) W :=
  (pairwise_idxOf hW).imp fun {_ _} hlt => Prod.Lex.toLex_lt_toLex.mpr (Or.inl hlt)

/-- **Projection stability forces intersection closure.** Take feasible
`A` and `B`, a basic word of `B` continued greedily to `A ∪ B`, and the
letter order of that word's positions. That word is then the canonical
word of `A ∪ B`, and its projection to `A` starts with exactly the
letters of `A ∩ B`, which must therefore be feasible. The ambient order
only breaks ties outside the word. -/
theorem interClosed_of_projectionStable [LinearOrder α] (h0 : F.Feasible ∅)
    (hsp : ∀ X, F.Feasible X → Spanned F X) (hproj : ProjectionStable F) : InterClosed F := by
  intro A B hA hB
  have hU := F.union A B hA hB
  obtain ⟨wB, hwB, hwBX⟩ := hsp B hB
  obtain ⟨hR, hRX⟩ := greedy_spec F (hsp _ hU) _ B rfl (Or.inr hB) Finset.subset_union_right
  set W := wB ++ greedy F (A ∪ B) B with hWdef
  have hW : Basic F W := by
    unfold Basic
    rw [hWdef, basicFrom_append, Finset.empty_union, hwBX]
    exact ⟨hwB, hR⟩
  have hWX : W.toFinset = A ∪ B := by
    rw [hWdef, List.toFinset_append, hwBX, hRX]
  have hcanon : @canon α _ (wordOrder W) F _ (A ∪ B) = W :=
    @greedy_eq_of_pairwise α _ (wordOrder W) F _ (A ∪ B) [] W (by simpa using hW)
      (by simpa using hWX) (pairwise_wordOrder hW.nodup)
  have hpA := hproj (wordOrder W) A (A ∪ B) hA hU Finset.subset_union_left
  rw [hcanon] at hpA
  have hbasic : Basic F (W.filter (· ∈ A)) :=
    hpA ▸ @canon_basic α _ (wordOrder W) F _ A (hsp A hA)
  rw [hWdef, List.filter_append] at hbasic
  unfold Basic at hbasic
  rw [basicFrom_append] at hbasic
  have hset : (wB.filter (· ∈ A)).toFinset = A ∩ B := by
    ext e
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_inter]
    rw [← hwBX, List.mem_toFinset]
    tauto
  by_cases hnil : wB.filter (· ∈ A) = []
  · have : A ∩ B = ∅ := by rw [← hset, hnil, List.toFinset_nil]
    rw [this]
    exact h0
  · have := basicFrom_feasible_toFinset F ∅ _ hbasic.1 hnil
    rwa [Finset.empty_union, hset] at this

/-- **Projection characterizes intersection closure.** When the empty
set is feasible and every feasible set is spanned, projection stability
under every letter order holds exactly when the family is closed under
intersection (`projectionStable_iff_ideals` gives the ideal form). The
ambient order only breaks ties in the proof. -/
theorem projectionStable_iff [LinearOrder α] (h0 : F.Feasible ∅)
    (hsp : ∀ X, F.Feasible X → Spanned F X) : ProjectionStable F ↔ InterClosed F :=
  ⟨interClosed_of_projectionStable h0 hsp, fun hi o _ _ hA _ hAX =>
    @canon_filter α _ o F _ hi _ _ hA hAX⟩

/-- The precedence of a family: `d` precedes `e` when every feasible set
holding `e` holds `d`. -/
def Precedes (F : UnionClosed α) (d e : α) : Prop := ∀ S, F.Feasible S → e ∈ S → d ∈ S

/-- **Intersection closure gives ideals.** An intersection-closed family
with the empty set and a carrier `E` feasible, and every feasible set
inside `E`, is the ideal family of its precedence on `E`: each ideal is
the union of the least feasible sets of its elements. -/
theorem feasible_iff_isIdeal (hi : InterClosed F) (h0 : F.Feasible ∅) {E : Finset α}
    (hE : F.Feasible E) (hsub : ∀ S, F.Feasible S → S ⊆ E) (S : Finset α) :
    F.Feasible S ↔ FloorFamily.IsIdeal (Precedes F) E S := by
  constructor
  · intro hS
    exact ⟨hsub S hS, fun e he _ _ hde => hde S hS he⟩
  · rintro ⟨hSE, hS⟩
    have hM : ∀ e ∈ S, ∃ M : Finset α, F.Feasible M ∧ e ∈ M ∧ M ⊆ S := by
      intro e he
      have hne : (E.powerset.filter fun T => F.Feasible T ∧ e ∈ T).Nonempty :=
        ⟨E, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self E, hE, hSE he⟩⟩
      refine ⟨_ , Finset.inf'_induction hne id (fun a ha b hb => hi a b ha hb)
        fun T hT => (Finset.mem_filter.mp hT).2.1, ?_, ?_⟩
      · exact (FloorFamily.mem_inf'_iff hne id).mpr fun T hT => (Finset.mem_filter.mp hT).2.2
      · intro d hd
        have hd' := (FloorFamily.mem_inf'_iff hne id).mp hd
        have hmem : ∀ T, F.Feasible T → e ∈ T →
            T ∈ E.powerset.filter fun T => F.Feasible T ∧ e ∈ T := fun T hT heT =>
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hsub T hT), hT, heT⟩
        exact hS e he d (hd' E (hmem E hE (hSE he))) fun T hT heT => hd' T (hmem T hT heT)
    classical
    choose M hMf hMe hMS using hM
    have hsup : S.attach.sup (fun e => M e.1 e.2) = S := by
      ext d
      simp only [Finset.mem_sup, Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨fun ⟨e, he, hd⟩ => hMS e he hd, fun hd => ⟨d, hd, hMe d hd⟩⟩
    rw [← hsup]
    exact Finset.sup_induction (by rw [Finset.bot_eq_empty]; exact h0)
      (fun a ha b hb => F.union a b ha hb) fun e _ => hMf e.1 e.2

omit [DecidablePred F.Feasible] in
/-- **Spanning makes the precedence antisymmetric** on a spanned support:
in a basic word, the prefix up to the earlier of two distinct letters
holds it without the other. -/
theorem precedes_antisymm {E : Finset α} (hE : Spanned F E) {d e : α} (hd : d ∈ E)
    (he : e ∈ E) (h₁ : Precedes F d e) (h₂ : Precedes F e d) : d = e := by
  obtain ⟨w, hw, rfl⟩ := hE
  by_contra hde
  have pre : ∀ (p q : List α) (x : α), w = p ++ x :: q → F.Feasible (p ++ [x]).toFinset := by
    intro p q x hpq
    have hb := hw
    unfold Basic at hb
    rw [hpq, show p ++ x :: q = (p ++ [x]) ++ q by simp, basicFrom_append] at hb
    have := basicFrom_feasible_toFinset F ∅ _ hb.1 (by simp)
    rwa [Finset.empty_union] at this
  obtain ⟨p, q, hpq⟩ := List.append_of_mem (List.mem_toFinset.mp hd)
  have hdp : d ∉ p := fun h =>
    List.disjoint_of_nodup_append (hpq ▸ hw.nodup) h List.mem_cons_self
  by_cases hep : e ∈ p
  · obtain ⟨p₁, p₂, hp⟩ := List.append_of_mem hep
    have hf := pre p₁ (p₂ ++ d :: q) e (by rw [hpq, hp]; simp)
    have := h₁ _ hf (by simp)
    simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union,
      List.mem_toFinset, Finset.mem_insert, Finset.notMem_empty, or_false] at this
    rcases this with h | h
    · exact hdp (hp ▸ List.mem_append_left _ h)
    · exact hde h
  · have := h₂ _ (pre p q d hpq) (by simp)
    simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union,
      List.mem_toFinset, Finset.mem_insert, Finset.notMem_empty, or_false] at this
    rcases this with h | h
    · exact hep h
    · exact hde h.symm

/-- **Projection characterizes the ideal families.** Let the empty set
and a carrier `E` be feasible, and let every feasible set be spanned and
inside `E`. Then projection stability under every letter order holds
exactly when the feasible sets are the ideals of the family's precedence
on `E`. That precedence is reflexive and transitive, and antisymmetric
on `E` (`precedes_antisymm`), so the family is the ideal family of a
partial order. The ambient order only breaks ties in the proof. -/
theorem projectionStable_iff_ideals [LinearOrder α] (h0 : F.Feasible ∅)
    (hsp : ∀ X, F.Feasible X → Spanned F X) {E : Finset α} (hE : F.Feasible E)
    (hsub : ∀ S, F.Feasible S → S ⊆ E) :
    ProjectionStable F ↔ ∀ S, F.Feasible S ↔ FloorFamily.IsIdeal (Precedes F) E S := by
  rw [projectionStable_iff h0 hsp]
  refine ⟨fun hi => feasible_iff_isIdeal hi h0 hE hsub, fun hid S T hS hT => ?_⟩
  rw [hid] at hS hT ⊢
  refine ⟨Finset.inter_subset_left.trans hS.1, fun e he d hd hde => ?_⟩
  rw [Finset.mem_inter] at he ⊢
  exact ⟨hS.2 e he.1 d hd hde, hT.2 e he.2 d hd hde⟩

end Characterization

/-! ## Exhibits

Each carrier is decided at its own size. Basic words of a family with
a decidable feasibility predicate are decidable. -/

section Exhibits

/-- Basic words are decidable when feasibility is. -/
instance decidableBasicFrom (F : UnionClosed α) [DecidablePred F.Feasible] :
    ∀ (s : Finset α) (w : List α), Decidable (BasicFrom F s w)
  | _, [] => isTrue trivial
  | s, x :: v =>
    haveI := decidableBasicFrom F (insert x s) v
    inferInstanceAs (Decidable (x ∉ s ∧ F.Feasible (insert x s) ∧ BasicFrom F (insert x s) v))

instance decidableBasic (F : UnionClosed α) [DecidablePred F.Feasible] (w : List α) :
    Decidable (Basic F w) :=
  decidableBasicFrom F ∅ w

/-- A chain of adjacent transpositions with no legality condition. -/
inductive AdjChain : ℕ → List α → List α → Prop
  | refl (w : List α) : AdjChain 0 w w
  | tail {n : ℕ} {w w' w'' : List α} : AdjChain n w w' → AdjSwap w' w'' → AdjChain (n + 1) w w''

omit [DecidableEq α] in
theorem AdjChain.perm {n : ℕ} {u v : List α} (p : AdjChain n u v) : u.Perm v := by
  induction p with
  | refl w => exact List.Perm.refl w
  | tail _ s ih => exact ih.trans s.perm

/-- The lower bound holds for any chain of adjacent transpositions. -/
theorem AdjChain.inversions_le (t : List α) {n : ℕ} {u v : List α} (p : AdjChain n u v) :
    u.Nodup → (∀ x ∈ u, x ∈ t) → inversions u t ≤ inversions v t + n := by
  induction p with
  | refl w => intro _ _; omega
  | @tail n w w' w'' p s ih =>
    intro hu hsub
    have h₁ := ih hu hsub
    have hw' : w'.Nodup := p.perm.nodup_iff.mp hu
    have hsub' : ∀ x ∈ w', x ∈ t := fun x hx => hsub x (p.perm.mem_iff.mpr hx)
    rcases inversions_adjSwap s hw' hsub' with h | h <;> omega

/-- The adjacent transpositions of a word, enumerated. -/
def adjSwaps : List α → List (List α)
  | [] => []
  | [_] => []
  | x :: y :: v => (y :: x :: v) :: (adjSwaps (y :: v)).map (x :: ·)

omit [DecidableEq α] in
theorem adjSwap_iff_mem : ∀ {w w' : List α}, AdjSwap w w' ↔ w' ∈ adjSwaps w
  | [], w' => by
    simp only [adjSwaps, List.not_mem_nil, iff_false]
    rintro ⟨u, x, y, v, h, -⟩
    exact List.append_ne_nil_of_right_ne_nil u (List.cons_ne_nil x _) h.symm
  | [z], w' => by
    simp only [adjSwaps, List.not_mem_nil, iff_false]
    rintro ⟨u, x, y, v, h, -⟩
    have := congrArg List.length h
    simp at this
    omega
  | x :: y :: v, w' => by
    simp only [adjSwaps, List.mem_cons, List.mem_map]
    constructor
    · rintro ⟨u, a, b, c, h, rfl⟩
      rcases u with _ | ⟨u₀, u⟩
      · simp only [List.nil_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact Or.inl rfl
      · simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, h⟩ := h
        exact Or.inr ⟨u ++ b :: a :: c, adjSwap_iff_mem.mp ⟨u, a, b, c, h, rfl⟩, rfl⟩
    · rintro (rfl | ⟨w₁, h, rfl⟩)
      · exact ⟨[], x, y, v, rfl, rfl⟩
      · exact (adjSwap_iff_mem.mpr h).cons x

/-- The three-element antimatroid missing only the singleton `1`. -/
def three : UnionClosed (Fin 3) where
  Feasible s := s ≠ {1}
  union := by decide

instance : DecidablePred three.Feasible := fun s => inferInstanceAs (Decidable (s ≠ {1}))

/-- **Isometric, not convex.** Four basic words over the roster on a
path of length three, the inversion count of its ends; the other
ambient geodesic leaves the language at its first step. -/
theorem three_row :
    Basic three [0, 1, 2] ∧ Basic three [0, 2, 1] ∧ Basic three [2, 0, 1] ∧
      Basic three [2, 1, 0] ∧ ¬Basic three [1, 0, 2] ∧ ¬Basic three [1, 2, 0] ∧
      inversions ([0, 1, 2] : List (Fin 3)) [2, 1, 0] = 3 ∧
      ([1, 0, 2] : List (Fin 3)) ∈ adjSwaps [0, 1, 2] := by
  decide

/-- The isometry, derived: a path of exactly the inversion count, three. -/
theorem three_path :
    Path three (inversions ([0, 1, 2] : List (Fin 3)) [2, 1, 0]) [0, 1, 2] [2, 1, 0] :=
  exact_path three [2, 1, 0] [0, 1, 2] three_row.1 three_row.2.2.2.1 (by decide)

/-- The endpoint filter over three inert actions accepting every word
but `bac`, as the list `abc, acb, cab, cba, bca` on `0, 1, 2`. -/
def detour : List (List (Fin 3)) := [[0, 1, 2], [0, 2, 1], [2, 0, 1], [2, 1, 0], [1, 2, 0]]

/-- **The detour.** From `bca` the only accepted move is to `cba`,
whose count against `abc` is three while `bca`'s is two. -/
theorem detour_row :
    (∀ w ∈ adjSwaps [1, 2, 0], w ∈ detour → w = [2, 1, 0]) ∧
      inversions ([1, 2, 0] : List (Fin 3)) [0, 1, 2] = 2 ∧
      inversions ([2, 1, 0] : List (Fin 3)) [0, 1, 2] = 3 := by
  decide

/-- Any chain inside the accepted words from `bca` to `abc` has at
least four steps: one forced move to `cba`, then three. -/
theorem detour_length {n : ℕ} {w : List (Fin 3)} (hw : w ∈ detour) (s : AdjSwap [1, 2, 0] w)
    (p : AdjChain n w [0, 1, 2]) : 4 ≤ n + 1 := by
  have hw' : w = [2, 1, 0] := detour_row.1 w (adjSwap_iff_mem.mp s) hw
  subst hw'
  have := AdjChain.inversions_le (t := ([0, 1, 2] : List (Fin 3))) p (by decide) (by decide)
  have h3 : inversions ([2, 1, 0] : List (Fin 3)) [0, 1, 2] = 3 := by decide
  have h0 : inversions ([0, 1, 2] : List (Fin 3)) [0, 1, 2] = 0 := by decide
  omega

/-- The ten-word endpoint filter over four inert actions. -/
def decagon : List (List (Fin 4)) :=
  [[2, 3, 1, 0], [3, 2, 1, 0], [3, 1, 2, 0], [1, 3, 2, 0], [1, 2, 3, 0], [1, 2, 0, 3],
    [2, 1, 0, 3], [2, 0, 1, 3], [2, 0, 3, 1], [2, 3, 0, 1]]

/-- **The decagon is two-regular.** Every accepted word has exactly two
accepted neighbours. Two-regularity alone does not exclude a square or
a hexagon: a square and a disjoint hexagon on ten words are also
two-regular. The Rust twin checks two-regularity and connectivity
together; then the accepted graph is one chordless ten-cycle, and its
loop needs a ten-cell. -/
theorem decagon_row : ∀ w ∈ decagon, ((adjSwaps w).filter (· ∈ decagon)).length = 2 := by
  decide

/-- The four-letter peak family on `a, b, c, d` as `0, 1, 2, 3`:
every subset but `b` and `bc`. -/
def peak4 : UnionClosed (Fin 4) where
  Feasible s := s ≠ {1} ∧ s ≠ {1, 2}
  union := by decide

instance : DecidablePred peak4.Feasible := fun s =>
  inferInstanceAs (Decidable (s ≠ {1} ∧ s ≠ {1, 2}))

/-- **The four-letter peak.** Against the target `abcd`, the swaps of
`dc` and `cb` out of `dcba` both lower the count and are legal, but the
hexagon they span is not admissible: three of its six words are not
basic. The pivot trades `b` and `a` to give `dcab`; the square
`dcba, cdba, cdab, dcab` and the hexagon `dcba, dbca, dbac, dabc, dacb,
dcab` are basic throughout. -/
theorem peak4_row :
    Basic peak4 [3, 2, 1, 0] ∧ Basic peak4 [2, 3, 1, 0] ∧ Basic peak4 [3, 1, 2, 0] ∧
      inversions ([3, 2, 1, 0] : List (Fin 4)) [0, 1, 2, 3] = 6 ∧
      inversions ([2, 3, 1, 0] : List (Fin 4)) [0, 1, 2, 3] = 5 ∧
      inversions ([3, 1, 2, 0] : List (Fin 4)) [0, 1, 2, 3] = 5 ∧
      ¬Basic peak4 [2, 1, 3, 0] ∧ ¬Basic peak4 [1, 3, 2, 0] ∧ ¬Basic peak4 [1, 2, 3, 0] ∧
      pivot ([3, 2, 1, 0] : List (Fin 4)) [0, 1, 2, 3] = [3, 2, 0, 1] ∧
      Basic peak4 [3, 2, 0, 1] ∧ Basic peak4 [2, 3, 0, 1] ∧
      Basic peak4 [3, 1, 0, 2] ∧ Basic peak4 [3, 0, 1, 2] ∧ Basic peak4 [3, 0, 2, 1] := by
  decide

/-- The two-letter antichain: every subset of `{a, b}` is feasible. -/
def antichain2 : UnionClosed (Fin 2) where
  Feasible _ := True
  union _ _ _ _ := trivial

instance : DecidablePred antichain2.Feasible := fun _ => instDecidableTrue

/-- When every set is feasible, every duplicate-free word that avoids
the executed set is basic from it. -/
theorem antichain2_basicFrom : ∀ (s : Finset (Fin 2)) (w : List (Fin 2)), w.Nodup →
    (∀ x ∈ w, x ∉ s) → BasicFrom antichain2 s w
  | _, [], _, _ => trivial
  | s, x :: w, h, hs => by
    rw [List.nodup_cons] at h
    refine ⟨hs x List.mem_cons_self, trivial, antichain2_basicFrom _ w h.2 fun y hy hy' => ?_⟩
    rcases Finset.mem_insert.mp hy' with rfl | hy'
    · exact h.1 hy
    · exact hs y (List.mem_cons_of_mem x hy) hy'

/-- **The two-letter antichain separates.** Every set is spanned. Under
the order `a < b`, as `0 < 1`, the canonical word `b` of `{b}` is not a
prefix of the canonical word `ab` of `{a, b}`, but it is a prefix of the
basic word `ba`. The feasible sets form no chain, so no choice of
representatives is prefix-stable. -/
theorem antichain2_row :
    (∀ X, antichain2.Feasible X → Spanned antichain2 X) ∧
      canon antichain2 {0, 1} = [0, 1] ∧ canon antichain2 {1} = [1] ∧
      ¬([1] : List (Fin 2)) <+: [0, 1] ∧ Basic antichain2 [1, 0] ∧ ¬Nested antichain2 ∧
      ¬∃ ρ : Representatives antichain2, ρ.PrefixStable := by
  have hsp : ∀ X, antichain2.Feasible X → Spanned antichain2 X := fun X _ =>
    ⟨X.toList, antichain2_basicFrom ∅ _ (Finset.nodup_toList X) (fun _ _ h => absurd h
      (Finset.notMem_empty _)), Finset.toList_toFinset X⟩
  have h₁ := greedy_eq_of_pairwise antichain2 (U := {0, 1}) [] [0, 1] (by decide) (by decide)
    (by decide)
  have h₂ := greedy_eq_of_pairwise antichain2 (U := {1}) [] [1] (by decide) (by decide)
    (by decide)
  rw [List.toFinset_nil] at h₁ h₂
  have hn : ¬Nested antichain2 := fun h =>
    absurd (h {0} {1} trivial trivial) (by decide)
  exact ⟨hsp, h₁, h₂, by decide, by decide, hn,
    fun h => hn ((exists_prefixStable_iff hsp).mp h)⟩

/-- **Outside posets the projection fails.** In `three`, `1` needs `0`
or `2`.
The canonical word of `{0, 1, 2}` is `[0, 1, 2]`. Its projection to the
feasible `{1, 2}` is `[1, 2]`, which is not basic. The family is not
closed under intersection, so it is not projection-stable under every
letter order. -/
theorem three_projection_row :
    canon three {0, 1, 2} = [0, 1, 2] ∧ three.Feasible {1, 2} ∧
      (canon three {0, 1, 2}).filter (· ∈ ({1, 2} : Finset (Fin 3))) = [1, 2] ∧
      ¬Basic three [1, 2] ∧ ¬InterClosed three ∧ ¬ProjectionStable three := by
  have hc : canon three {0, 1, 2} = [0, 1, 2] := by
    have := greedy_eq_of_pairwise three (U := {0, 1, 2}) [] [0, 1, 2] (by decide) (by decide)
      (by decide)
    rw [List.toFinset_nil] at this
    exact this
  have hni : ¬InterClosed three := fun h =>
    absurd (h {0, 1} {1, 2} (by decide) (by decide)) (by decide)
  have hsp : ∀ X, three.Feasible X → Spanned three X := spanned_of_accessible (by decide)
  exact ⟨hc, by decide, by rw [hc]; decide, by decide, hni,
    fun hp => hni ((projectionStable_iff (by decide) hsp).mp hp)⟩

end Exhibits

end CanonicalWords

/-! ## Axiom footprints -/

/-- info: 'MinervaOrder.CanonicalWords.inv_cons' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.inv_cons

/-- info: 'MinervaOrder.CanonicalWords.inv_swap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.inv_swap

/-- info: 'MinervaOrder.CanonicalWords.inv_eq_zero_of_pairwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.inv_eq_zero_of_pairwise

/-- info: 'MinervaOrder.CanonicalWords.inv_map_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.inv_map_succ

/-- info: 'MinervaOrder.CanonicalWords.inv_zero_middle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.inv_zero_middle

/-- info: 'MinervaOrder.CanonicalWords.rank_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.rank_self

/-- info: 'MinervaOrder.CanonicalWords.inversions_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.inversions_self

/-- info: 'MinervaOrder.CanonicalWords.idxOf_ne_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.idxOf_ne_of_ne

/-- info: 'MinervaOrder.CanonicalWords.inversions_swap_of_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.inversions_swap_of_lt

/-- info: 'MinervaOrder.CanonicalWords.inversions_adjSwap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.inversions_adjSwap

/-- info: 'MinervaOrder.CanonicalWords.Path.inversions_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.Path.inversions_le

/-- info: 'MinervaOrder.CanonicalWords.inversions_cons_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.inversions_cons_target

/-- info: 'MinervaOrder.CanonicalWords.exact_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.exact_path

/-- info: 'MinervaOrder.CanonicalWords.dist_eq_inversions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.dist_eq_inversions

/-- info: 'MinervaOrder.CanonicalWords.mem_continuations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.mem_continuations

/-- info: 'MinervaOrder.CanonicalWords.exists_continuation_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.exists_continuation_aux

/-- info: 'MinervaOrder.CanonicalWords.continuations_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.continuations_nonempty

/-- info: 'MinervaOrder.CanonicalWords.greedy_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.greedy_spec

/-- info: 'MinervaOrder.CanonicalWords.greedy_lex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.greedy_lex

/-- info: 'MinervaOrder.CanonicalWords.canon_basic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.canon_basic

/-- info: 'MinervaOrder.CanonicalWords.canon_toFinset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.canon_toFinset

/-- info: 'MinervaOrder.CanonicalWords.canon_lex_least' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.canon_lex_least

/-- info: 'MinervaOrder.CanonicalWords.canon_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.canon_unique

/-- info: 'MinervaOrder.CanonicalWords.canon_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.canon_injective

/-- info: 'MinervaOrder.CanonicalWords.Path.zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.Path.zero

/-- info: 'MinervaOrder.CanonicalWords.Path.head_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.Path.head_step

/-- info: 'MinervaOrder.CanonicalWords.exists_dec_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.exists_dec_step

/-- info: 'MinervaOrder.CanonicalWords.DecPath.toPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.DecPath.toPath

/-- info: 'MinervaOrder.CanonicalWords.DecPath.inversions_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.DecPath.inversions_eq

/-- info: 'MinervaOrder.CanonicalWords.dec_normal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.dec_normal_iff

/-- info: 'MinervaOrder.CanonicalWords.DecPath.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.DecPath.complete

/-- info: 'MinervaOrder.CanonicalWords.connected_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.connected_iff

/-- info: 'MinervaOrder.CanonicalWords.Connected.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.Connected.symm

/-- info: 'MinervaOrder.CanonicalWords.Connected.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.Connected.trans

/-- info: 'MinervaOrder.CanonicalWords.connected_canon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.connected_canon

/-- info: 'MinervaOrder.CanonicalWords.connected_iff_canon_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.connected_iff_canon_eq

/-- info: 'MinervaOrder.CanonicalWords.Zig.nil_append' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.Zig.nil_append

/-- info: 'MinervaOrder.CanonicalWords.Zig.cons_append' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.Zig.cons_append

/-- info: 'MinervaOrder.CanonicalWords.Zig.append_nil' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.Zig.append_nil

/-- info: 'MinervaOrder.CanonicalWords.Zig.append_assoc' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.Zig.append_assoc

/-- info: 'MinervaOrder.CanonicalWords.Htpy.app_left' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.Htpy.app_left

/-- info: 'MinervaOrder.CanonicalWords.Htpy.cancel_inv' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.Htpy.cancel_inv

/-- info: 'MinervaOrder.CanonicalWords.Htpy.mono' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.Htpy.mono

/-- info: 'MinervaOrder.CanonicalWords.isDec_cons' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.isDec_cons

/-- info: 'MinervaOrder.CanonicalWords.IsDec.length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.IsDec.length

/-- info: 'MinervaOrder.CanonicalWords.IsDec.append' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.IsDec.append

/-- info: 'MinervaOrder.CanonicalWords.exists_dec_to' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.exists_dec_to

/-- info: 'MinervaOrder.CanonicalWords.dec_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.dec_unique

/-- info: 'MinervaOrder.CanonicalWords.coherent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.coherent

/-- info: 'MinervaOrder.CanonicalWords.dec_unique_pivot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.dec_unique_pivot

/-- info: 'MinervaOrder.CanonicalWords.coherent_of_dec_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.coherent_of_dec_unique

/-- info: 'MinervaOrder.CanonicalWords.coherent_pivot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.coherent_pivot

/-- info: 'MinervaOrder.CanonicalWords.linext_feasible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.linext_feasible

/-- info: 'MinervaOrder.CanonicalWords.basicFrom_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.basicFrom_append

/-- info: 'MinervaOrder.CanonicalWords.basicFrom_feasible_toFinset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.basicFrom_feasible_toFinset

/-- info: 'MinervaOrder.CanonicalWords.idxOf_lt_of_dec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.idxOf_lt_of_dec

/-- info: 'MinervaOrder.CanonicalWords.not_rel_of_idxOf_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.not_rel_of_idxOf_lt

/-- info: 'MinervaOrder.CanonicalWords.step_of_decreasing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.step_of_decreasing

/-- info: 'MinervaOrder.CanonicalWords.Adj.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.Adj.symm

/-- info: 'MinervaOrder.CanonicalWords.mem_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.mem_of_mem

/-- info: 'MinervaOrder.CanonicalWords.swap_dec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.swap_dec

/-- info: 'MinervaOrder.CanonicalWords.swap_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.swap_step

/-- info: 'MinervaOrder.CanonicalWords.lt_of_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.lt_of_step

/-- info: 'MinervaOrder.CanonicalWords.linext_peak_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.linext_peak_le

/-- info: 'MinervaOrder.CanonicalWords.linext_peak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.linext_peak

/-- info: 'MinervaOrder.CanonicalWords.linext_coherent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.linext_coherent

/-- info: 'MinervaOrder.CanonicalWords.basic_append_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.basic_append_iff

/-- info: 'MinervaOrder.CanonicalWords.prefix_feasible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.prefix_feasible

/-- info: 'MinervaOrder.CanonicalWords.feasible_insert_of_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.feasible_insert_of_subset

/-- info: 'MinervaOrder.CanonicalWords.basic_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.basic_square

/-- info: 'MinervaOrder.CanonicalWords.basic_of_triple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.basic_of_triple

/-- info: 'MinervaOrder.CanonicalWords.basic_hexagon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.basic_hexagon

/-- info: 'MinervaOrder.CanonicalWords.swapPred_spec' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.swapPred_spec

/-- info: 'MinervaOrder.CanonicalWords.pivot_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.pivot_spec

/-- info: 'MinervaOrder.CanonicalWords.idxOf_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.idxOf_next

/-- info: 'MinervaOrder.CanonicalWords.lt_idxOf_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.lt_idxOf_of_notMem

/-- info: 'MinervaOrder.CanonicalWords.idxOf_lt_of_mem_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.idxOf_lt_of_mem_prefix

/-- info: 'MinervaOrder.CanonicalWords.notMem_of_nodup_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.notMem_of_nodup_append

/-- info: 'MinervaOrder.CanonicalWords.pivot_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.pivot_step

/-- info: 'MinervaOrder.CanonicalWords.pivot_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.pivot_right

/-- info: 'MinervaOrder.CanonicalWords.pivot_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.pivot_left

/-- info: 'MinervaOrder.CanonicalWords.spanned_iff_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.spanned_iff_nonempty

/-- info: 'MinervaOrder.CanonicalWords.BasicWord.Adj.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.BasicWord.Adj.symm

/-- info: 'MinervaOrder.CanonicalWords.BasicWord.mem_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.BasicWord.mem_of_mem

/-- info: 'MinervaOrder.CanonicalWords.BasicWord.swap_dec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.BasicWord.swap_dec

/-- info: 'MinervaOrder.CanonicalWords.BasicWord.swap_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.BasicWord.swap_step

/-- info: 'MinervaOrder.CanonicalWords.BasicWord.lt_of_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.BasicWord.lt_of_step

/-- info: 'MinervaOrder.CanonicalWords.word_pivot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.word_pivot

/-- info: 'MinervaOrder.CanonicalWords.basic_word_coherent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.basic_word_coherent

/-- info: 'MinervaOrder.CanonicalWords.cell_of_word_cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.cell_of_word_cell

/-- info: 'MinervaOrder.CanonicalWords.linext_coherent_of_basic_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.linext_coherent_of_basic_word

/-- info: 'MinervaOrder.CanonicalWords.nested_of_prefixStable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.nested_of_prefixStable

/-- info: 'MinervaOrder.CanonicalWords.prefix_of_nested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.prefix_of_nested

/-- info: 'MinervaOrder.CanonicalWords.prefixStable_of_nested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.prefixStable_of_nested

/-- info: 'MinervaOrder.CanonicalWords.exists_prefixStable_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.exists_prefixStable_iff

/-- info: 'MinervaOrder.CanonicalWords.Spanned.empty_or_feasible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.Spanned.empty_or_feasible

/-- info: 'MinervaOrder.CanonicalWords.spanned_of_accessible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.spanned_of_accessible

/-- info: 'MinervaOrder.CanonicalWords.lex_append_of_length_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.lex_append_of_length_eq

/-- info: 'MinervaOrder.CanonicalWords.greedy_of_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.greedy_of_prefix

/-- info: 'MinervaOrder.CanonicalWords.canon_prefix_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.canon_prefix_iff

/-- info: 'MinervaOrder.CanonicalWords.relative_basic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.relative_basic

/-- info: 'MinervaOrder.CanonicalWords.relative_lex_least' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.relative_lex_least

/-- info: 'MinervaOrder.CanonicalWords.greedy_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.greedy_filter

/-- info: 'MinervaOrder.CanonicalWords.canon_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.canon_filter

/-- info: 'MinervaOrder.CanonicalWords.linext_interClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.linext_interClosed

/-- info: 'MinervaOrder.CanonicalWords.linext_canon_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.linext_canon_filter

/-- info: 'MinervaOrder.CanonicalWords.greedy_eq_of_pairwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.greedy_eq_of_pairwise

/-- info: 'MinervaOrder.CanonicalWords.pairwise_idxOf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.pairwise_idxOf

/-- info: 'MinervaOrder.CanonicalWords.pairwise_wordOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.pairwise_wordOrder

/-- info: 'MinervaOrder.CanonicalWords.interClosed_of_projectionStable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.interClosed_of_projectionStable

/-- info: 'MinervaOrder.CanonicalWords.projectionStable_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.projectionStable_iff

/-- info: 'MinervaOrder.CanonicalWords.feasible_iff_isIdeal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.feasible_iff_isIdeal

/-- info: 'MinervaOrder.CanonicalWords.precedes_antisymm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.precedes_antisymm

/-- info: 'MinervaOrder.CanonicalWords.projectionStable_iff_ideals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.projectionStable_iff_ideals

/-- info: 'MinervaOrder.CanonicalWords.AdjChain.perm' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.AdjChain.perm

/-- info: 'MinervaOrder.CanonicalWords.AdjChain.inversions_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.AdjChain.inversions_le

/-- info: 'MinervaOrder.CanonicalWords.adjSwap_iff_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.adjSwap_iff_mem

/-- info: 'MinervaOrder.CanonicalWords.three_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.three_row

/-- info: 'MinervaOrder.CanonicalWords.three_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.three_path

/-- info: 'MinervaOrder.CanonicalWords.detour_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.detour_row

/-- info: 'MinervaOrder.CanonicalWords.detour_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.detour_length

/-- info: 'MinervaOrder.CanonicalWords.decagon_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.decagon_row

/-- info: 'MinervaOrder.CanonicalWords.peak4_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.peak4_row

/-- info: 'MinervaOrder.CanonicalWords.antichain2_basicFrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.antichain2_basicFrom

/-- info: 'MinervaOrder.CanonicalWords.antichain2_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.antichain2_row

/-- info: 'MinervaOrder.CanonicalWords.three_projection_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWords.three_projection_row

end MinervaOrder
