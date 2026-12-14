/-
The interval geometry of a strict consistency-proof splice.
All interval names are absolute half-open ranges. The seed flag and
the order of the inherited SUBPROOF generator are retained.
-/
import MinervaOrder.HistoryTreeEquivalence

namespace Minerva.Experiments.HistoryTreeSplice

open MinervaOrder.HistoryTree

private abbrev mid (lo hi : ℕ) := lo + splitCount (hi - lo)

private theorem mid_bounds {lo hi : ℕ} (h : 1 < hi - lo) :
    lo < mid lo hi ∧ mid lo hi < hi := by
  have := splitCount_pos (hi - lo)
  have := splitCount_lt (size := hi - lo) (by omega)
  dsimp [mid]
  omega

/-- Restricting a prefix into the right child preserves the absolute split. -/
theorem split_of_right_prefix {lo b c : ℕ} (h : lo + splitCount (c - lo) < b)
    (hbc : b ≤ c) :
    lo + splitCount (b - lo) = lo + splitCount (c - lo) := by
  have hpos := splitCount_pos (c - lo)
  have htwice := le_two_mul_splitCount (size := c - lo) (by omega)
  have hpower : splitCount (c - lo) = 2 ^ Nat.log 2 (c - lo - 1) := rfl
  have hupper : 2 ^ (Nat.log 2 (c - lo - 1) + 1) = 2 * splitCount (c - lo) := by
    rw [hpower, pow_succ, Nat.mul_comm]
  congr 1
  rw [hpower]
  exact splitCount_eq (by omega) (by omega)

private abbrev padded {α : Type*} (xs : List α) (gap : ℕ) : List (Option α) :=
  xs.map some ++ List.replicate gap none

private theorem prune_head {α : Type*} (ε : α) (node : α → α → α)
    (xs : List α) (gap : ℕ) :
    head none (Option.merge node) (padded xs gap) =
      if xs.length = 0 then none else some (head ε node xs) := by
  have hn : (padded xs gap).length = xs.length + gap := by simp [padded]
  by_cases hsmall : xs.length + gap ≤ 1
  · rw [head_le_one none _ (by omega)]
    cases xs with
    | nil => cases gap <;> rfl
    | cons x rest =>
      rw [if_neg (by simp), head_le_one ε node (by omega)]
      rfl
  · let k := splitCount (xs.length + gap)
    have hk : 0 < k := splitCount_pos _
    have hklt : k < xs.length + gap := splitCount_lt (by omega)
    rw [head_split none _ (by omega), hn]
    change Option.merge node (head none (Option.merge node) ((padded xs gap).take k))
      (head none (Option.merge node) ((padded xs gap).drop k)) = _
    by_cases hxs : xs.length ≤ k
    · have hm : (xs.map some).length ≤ k := by simpa using hxs
      have htake : (padded xs gap).take k = padded xs (k - xs.length) := by
        rw [padded, List.take_append, List.take_of_length_le hm, List.length_map,
          List.take_replicate, min_eq_left (show k - xs.length ≤ gap by omega)]
      have hdrop : (padded xs gap).drop k = padded ([] : List α) (gap - (k - xs.length)) := by
        simp only [padded, List.drop_append, List.drop_eq_nil_of_le hm, List.length_map,
          List.drop_replicate, List.map_nil, List.nil_append]
      rw [htake, hdrop, prune_head ε node xs (k - xs.length),
        prune_head ε node [] (gap - (k - xs.length))]
      simp
    · have hm : k ≤ (xs.map some).length := by simp; omega
      have htake : (padded xs gap).take k = padded (xs.take k) 0 := by
        simp only [padded, List.take_append_of_le_length hm, List.replicate_zero,
          List.append_nil, List.map_take]
      have hdrop : (padded xs gap).drop k = padded (xs.drop k) gap := by
        simp only [padded, List.drop_append_of_le_length hm, List.map_drop]
      have hp : splitCount xs.length = k := by
        have hs := split_of_right_prefix (lo := 0) (b := xs.length) (c := xs.length + gap)
          (by simpa [k] using (show k < xs.length by omega)) (by omega)
        simpa only [Nat.sub_zero, Nat.zero_add] using hs
      rw [htake, hdrop, prune_head ε node (xs.take k) 0, prune_head ε node (xs.drop k) gap,
        if_neg (show (xs.take k).length ≠ 0 by simp only [List.length_take]; omega),
        if_neg (show (xs.drop k).length ≠ 0 by simp only [List.length_drop]; omega),
        if_neg (show xs.length ≠ 0 by omega), head_split ε node (l := xs) (by omega), hp,
        Option.merge_some_some]
termination_by xs.length + gap
decreasing_by all_goals first | omega | (simp; omega)

/-- Canonical prefix restriction, including unary suppression. Supply
`some` for the retained leaves and `none` for the discarded suffix of the
original interval. `Option.merge` suppresses a node with just one surviving
child. In every ordered node algebra the result is exactly the canonical
tree on the retained leaves. Leaves may carry their absolute positions. -/
theorem canonical_prefix_restriction {α : Type*} (ε : α) (node : α → α → α)
    (xs : List α) (gap : ℕ) (hne : xs ≠ []) :
    head none (Option.merge node) (xs.map some ++ List.replicate gap none) =
      some (head ε node xs) := by
  rw [prune_head ε node xs gap, if_neg (by simpa using hne)]

private theorem shape_left {lo hi t : ℕ} {whole : Bool}
    (hlt : lo < t) (hth : t < hi) (h : t ≤ mid lo hi) :
    subproofShape lo hi t whole = subproofShape lo (mid lo hi) t whole ++ [(mid lo hi, hi)] :=
  subproofShape_left (by omega) h

private theorem shape_right {lo hi t : ℕ} {whole : Bool}
    (hlt : lo < t) (hth : t < hi) (h : mid lo hi < t) :
    subproofShape lo hi t whole = subproofShape (mid lo hi) hi t false ++ [(lo, mid lo hi)] :=
  subproofShape_right (by omega) (Nat.not_le.mpr h)

/-- Each explicit word is nonempty, lies in the current tree, and lies wholly
on one side of its own cut. The false flag includes the full frontier seed. -/
theorem shape_word_bounds {lo hi t : ℕ} {whole : Bool} {I : ℕ × ℕ}
    (hlt : lo < t) (hth : t ≤ hi) (hI : I ∈ subproofShape lo hi t whole) :
    lo ≤ I.1 ∧ I.1 < I.2 ∧ I.2 ≤ hi ∧ (I.2 ≤ t ∨ t ≤ I.1) := by
  by_cases heq : t = hi
  · subst t
    rw [subproofShape_base (Or.inl (le_refl _))] at hI
    cases whole <;> simp_all
  · have ⟨hl, hr⟩ := mid_bounds (lo := lo) (hi := hi) (by omega)
    by_cases h : t ≤ mid lo hi
    · rw [shape_left hlt (by omega) h] at hI
      rcases List.mem_append.mp hI with hI | hI
      · have := shape_word_bounds hlt h hI
        omega
      · obtain rfl := List.mem_singleton.mp hI
        exact ⟨by omega, hr, le_rfl, Or.inr h⟩
    · rw [shape_right hlt (by omega) (by omega : mid lo hi < t)] at hI
      rcases List.mem_append.mp hI with hI | hI
      · have := shape_word_bounds (by omega : mid lo hi < t) hth hI
        omega
      · obtain rfl := List.mem_singleton.mp hI
        exact ⟨le_rfl, hl, by omega, Or.inl (by omega)⟩
termination_by hi - lo
decreasing_by all_goals omega

/-- Clip a named interval at a later prefix, dropping empty intersections. -/
def restrictWord (b : ℕ) (I : ℕ × ℕ) : Option (ℕ × ℕ) :=
  if I.1 < min I.2 b then some (I.1, min I.2 b) else none

private theorem restrict_all {lo hi a b : ℕ} {whole : Bool}
    (hla : lo < a) (hah : a ≤ hi) (hhb : hi ≤ b) :
    (subproofShape lo hi a whole).filterMap (restrictWord b) = subproofShape lo hi a whole := by
  conv_rhs => rw [← List.map_id (l := subproofShape lo hi a whole)]
  apply List.filterMap_eq_map_iff_forall_eq_some.mpr
  intro I hI
  have h := shape_word_bounds hla hah hI
  simp [restrictWord, h.2.1, min_eq_left (show I.2 ≤ b by omega)]

/-- Prefix restriction commutes with the direct frontier in proof order.
This covers both the full frontier and the exact explicit vector, at arbitrary
offset. A block cut by the prefix becomes a single truncated interval. -/
theorem restrict_subproofShape {lo a b c : ℕ} (whole : Bool)
    (hla : lo < a) (hab : a < b) (hbc : b ≤ c) :
    (subproofShape lo c a whole).filterMap (restrictWord b) = subproofShape lo b a whole := by
  by_cases heq : b = c
  · subst c
    exact restrict_all hla (by omega) (le_refl _)
  · have ⟨hl, hr⟩ := mid_bounds (lo := lo) (hi := c) (by omega)
    by_cases hb : b ≤ mid lo c
    · rw [shape_left hla (by omega : a < c) (by omega : a ≤ mid lo c), List.filterMap_append,
        restrict_subproofShape whole hla hab hb]
      simp [restrictWord, show ¬mid lo c < b by omega]
    · have hs : mid lo b = mid lo c :=
        split_of_right_prefix (show mid lo c < b by omega) hbc
      by_cases ha : a ≤ mid lo c
      · rw [shape_left hla (by omega : a < c) ha,
          shape_left hla hab (by simpa only [hs] using ha), hs, List.filterMap_append,
          restrict_all hla ha (by omega : mid lo c ≤ b)]
        have clip : restrictWord b (mid lo c, c) = some (mid lo c, b) := by
          unfold restrictWord
          rw [min_eq_right hbc, if_pos (show mid lo c < b by omega)]
        simp only [List.filterMap_cons, clip, List.filterMap_nil]
      · rw [shape_right hla (by omega : a < c) (by omega : mid lo c < a),
          shape_right hla hab (by rw [hs]; omega), hs, List.filterMap_append,
          restrict_subproofShape false (by omega : mid lo c < a) hab hbc]
        have clip : restrictWord b (lo, mid lo c) = some (lo, mid lo c) := by
          unfold restrictWord
          rw [min_eq_left (show mid lo c ≤ b by omega), if_pos hl]
        simp only [List.filterMap_cons, clip, List.filterMap_nil]
termination_by c - lo
decreasing_by all_goals omega

/-- A direct word ending in the shared prefix is an unchanged explicit word
of the first vector, with the same omitted-seed convention. -/
theorem word_in_first {lo a b c : ℕ} {whole : Bool} {I : ℕ × ℕ}
    (hla : lo < a) (hab : a < b) (hbc : b ≤ c)
    (hI : I ∈ subproofShape lo c a whole) (he : I.2 ≤ b) :
    I ∈ subproofShape lo b a whole := by
  rw [← restrict_subproofShape whole hla hab hbc, List.mem_filterMap]
  have h := shape_word_bounds hla (by omega : a ≤ c) hI
  exact ⟨I, hI, by simp [restrictWord, h.2.1, min_eq_left he]⟩

/-- The forward rule for a predicate on interval names. Both children must
be available at the canonical ordered split of the actual parent. -/
def CanonicalJoinClosed (P : ℕ → ℕ → Prop) : Prop :=
  ∀ ⦃lo hi⦄, 1 < hi - lo →
    P lo (lo + splitCount (hi - lo)) → P (lo + splitCount (hi - lo)) hi → P lo hi

/-- The full cut frontier of a translated interval constructs that interval
by forward joins alone, using no parent opening or head input. -/
theorem root_of_full_frontier {P : ℕ → ℕ → Prop} (join : CanonicalJoinClosed P)
    {lo hi t : ℕ} (hlt : lo < t) (hth : t ≤ hi)
    (words : ∀ I ∈ subproofShape lo hi t false, P I.1 I.2) : P lo hi := by
  by_cases heq : t = hi
  · subst t
    exact words (lo, hi) (by rw [subproofShape_base (Or.inl (le_refl _))]; simp)
  · have hs : 1 < hi - lo := by omega
    have ⟨hl, hr⟩ := mid_bounds hs
    by_cases h : t ≤ mid lo hi
    · rw [shape_left hlt (by omega) h] at words
      exact join hs
        (root_of_full_frontier join hlt h fun I hI => words I (List.mem_append_left _ hI))
        (words (mid lo hi, hi) (by simp))
    · rw [shape_right hlt (by omega) (by omega : mid lo hi < t)] at words
      exact join hs (words (lo, mid lo hi) (by simp))
        (root_of_full_frontier join (by omega : mid lo hi < t) hth
          fun I hI => words I (List.mem_append_left _ hI))
termination_by hi - lo
decreasing_by all_goals unfold mid at *; omega

/-- Position of the accumulated new-side digest after reading a sibling.
For adjacent children the bounding interval is their parent in either
consumption order. -/
def enclose (I J : ℕ × ℕ) : ℕ × ℕ := (min I.1 J.1, max I.2 J.2)

/-- New-root interval after each consumed full-frontier word, in verifier
order. The empty starting interval at the cut is dropped from the trace. -/
def newRootTrace (lo hi t : ℕ) : List (ℕ × ℕ) :=
  ((subproofShape lo hi t false).scanl enclose (t, t)).tail

/-- At a top-level strict prefix the trace uses the verifier's own seeded
fn/sn word order. The full shape restores the seed when the old head supplies it. -/
theorem newRootTrace_eq_verifier {t n : ℕ} (ht : 0 < t) (htn : t < n) :
    newRootTrace 0 n t = ((verifierShape t n false).scanl enclose (t, t)).tail := by
  rw [newRootTrace, walkShape_eq_subproofShape n t false ht htn]

private theorem enclose_comm (I J : ℕ × ℕ) : enclose I J = enclose J I := by
  simp only [enclose, min_comm I.1 J.1, max_comm I.2 J.2]

private theorem interval_walk (path : List (ℕ × ℕ)) (old new : ℕ × ℕ) (f s : ℕ)
    (hlen : path.length ≤ walkLen f s) :
    ∃ old' f' s', runWalk enclose (old, new) f s path =
      some (old', path.foldl enclose new, f', s') := by
  induction path generalizing old new f s with
  | nil => exact ⟨old, f, s, rfl⟩
  | cons sib rest ih =>
    simp only [List.length_cons] at hlen
    have hs : s ≠ 0 := by
      rintro rfl
      rw [walkLen_zero] at hlen
      omega
    simp only [runWalk, if_neg hs, List.foldl_cons]
    by_cases ho : f % 2 = 1
    · rw [if_pos (Or.inl ho), if_neg (by omega), enclose_comm new sib]
      rw [walkLen_odd hs ho] at hlen
      exact ih _ _ _ _ (by omega)
    · have he : f % 2 = 0 := by omega
      by_cases hfs : f = s
      · rw [if_pos (Or.inr hfs), if_pos he, enclose_comm new sib, div_pow_div_two,
          div_pow_div_two]
        rw [walkLen_even_eq hs he hfs] at hlen
        exact ih _ _ _ _ (by omega)
      · rw [if_neg (by simp [ho, hfs])]
        rw [walkLen_right hs he hfs] at hlen
        exact ih _ _ _ _ (by omega)

/-- Each position on the trace is reached as the new accumulator of the
existing iterative verifier, on a prefix of its actual sibling stream.
Interval names use the same index transitions as arbitrary digest values. -/
theorem trace_reached_by_runWalk {t n : ℕ} {I : ℕ × ℕ} (ht : 0 < t) (htn : t < n)
    (hI : I ∈ newRootTrace 0 n t) :
    let h := trailingOnes (t - 1)
    let f := (t - 1) / 2 ^ h
    let s := (n - 1) / 2 ^ h
    let seed := (f * 2 ^ h, t)
    let path := walkShape n h f s
    ∃ j ≤ path.length, ∃ old' f' s', runWalk enclose (seed, seed) f s (path.take j) =
      some (old', I, f', s') := by
  let h := trailingOnes (t - 1)
  let f := (t - 1) / 2 ^ h
  let s := (n - 1) / 2 ^ h
  let seed := (f * 2 ^ h, t)
  let path := walkShape n h f s
  change ∃ j ≤ path.length, ∃ old' f' s', runWalk enclose (seed, seed) f s (path.take j) =
    some (old', I, f', s')
  have hseed : f * 2 ^ h ≤ t := (Nat.div_mul_le_self (t - 1) (2 ^ h)).trans (Nat.sub_le ..)
  have he : enclose (t,t) seed = seed := by simp [enclose, seed, min_eq_right hseed]
  have hv : verifierShape t n false = seed :: path := by simp [verifierShape, seed, path, f, s, h]
  rw [newRootTrace_eq_verifier ht htn, hv, List.scanl_cons, List.tail_cons, he] at hI
  obtain ⟨j, hj, hval⟩ := List.mem_iff_getElem.mp hI
  simp only [List.getElem_scanl] at hval
  rw [List.length_scanl] at hj
  refine ⟨j, by omega, ?_⟩
  rw [← hval]
  apply interval_walk
  rw [← walkShape_length n h f s]
  change (path.take j).length ≤ path.length
  simp

private theorem fold_frontier {lo hi t : ℕ} (hlt : lo < t) (hth : t ≤ hi) :
    (subproofShape lo hi t false).foldl enclose (t,t) = (lo,hi) := by
  by_cases heq : t = hi
  · subst t
    rw [subproofShape_base (Or.inl (le_refl _))]
    simp [enclose, min_eq_right (le_of_lt hlt)]
  · have ⟨hl, hr⟩ := mid_bounds (lo := lo) (hi := hi) (by omega)
    by_cases h : t ≤ mid lo hi
    · rw [shape_left hlt (by omega) h, List.foldl_append, fold_frontier hlt h]
      simp [enclose, max_eq_right (le_of_lt hr)]
    · rw [shape_right hlt (by omega) (by omega : mid lo hi < t), List.foldl_append,
        fold_frontier (by omega : mid lo hi < t) hth]
      simp [enclose, max_eq_left (le_of_lt hr)]
termination_by hi - lo
decreasing_by all_goals omega

private theorem trace_snoc (xs : List (ℕ × ℕ)) (s x : ℕ × ℕ) :
    ((xs ++ [x]).scanl enclose s).tail =
      (xs.scanl enclose s).tail ++ [enclose (xs.foldl enclose s) x] := by
  rw [List.scanl_append, List.tail_append_of_ne_nil List.scanl_ne_nil]
  simp

private theorem trace_left {lo hi t : ℕ} (hlt : lo < t) (hth : t < hi) (h : t ≤ mid lo hi) :
    newRootTrace lo hi t = newRootTrace lo (mid lo hi) t ++ [(lo,hi)] := by
  have ⟨hl, hr⟩ := mid_bounds (lo := lo) (hi := hi) (by omega)
  simp only [newRootTrace, shape_left hlt hth h, trace_snoc, fold_frontier hlt h]
  simp [enclose, max_eq_right (le_of_lt hr)]

private theorem trace_right {lo hi t : ℕ} (hlt : lo < t) (hth : t < hi) (h : mid lo hi < t) :
    newRootTrace lo hi t = newRootTrace (mid lo hi) hi t ++ [(lo,hi)] := by
  have ⟨hl, hr⟩ := mid_bounds (lo := lo) (hi := hi) (by omega)
  simp only [newRootTrace, shape_right hlt hth h, trace_snoc, fold_frontier h hth.le]
  simp [enclose, max_eq_left (le_of_lt hr)]

private theorem root_mem_trace {lo hi t : ℕ} (hlt : lo < t) (hth : t < hi) :
    (lo,hi) ∈ newRootTrace lo hi t := by
  by_cases h : t ≤ mid lo hi
  · rw [trace_left hlt hth h]; simp
  · rw [trace_right hlt hth (by omega)]; simp

private theorem after_prefix {lo a b c : ℕ} {whole : Bool} (laterWhole : Bool)
    {I : ℕ × ℕ} (hla : lo < a) (hab : a < b) (hbc : b ≤ c)
    (hI : I ∈ subproofShape lo c a whole) (he : b < I.2) :
    (b ≤ I.1 ∧ I ∈ subproofShape lo c b laterWhole) ∨
      (I.1 < b ∧ I ∈ newRootTrace lo c b ∧
        (subproofShape I.1 I.2 b false).IsPrefix (subproofShape lo c b laterWhole)) := by
  have hb := shape_word_bounds hla (by omega : a ≤ c) hI
  have hstrict : b < c := by omega
  have hlb : lo < b := by omega
  have ⟨hl, hr⟩ := mid_bounds (lo := lo) (hi := c) (by omega)
  by_cases hs : b ≤ mid lo c
  · rw [shape_left hla (by omega) (by omega : a ≤ mid lo c)] at hI
    rw [shape_left hlb hstrict hs, trace_left hlb hstrict hs]
    rcases List.mem_append.mp hI with hI | hI
    · rcases after_prefix laterWhole hla hab hs hI he with ⟨h, hw⟩ | ⟨h, ht, hp⟩
      · exact Or.inl ⟨h, List.mem_append_left _ hw⟩
      · exact Or.inr ⟨h, List.mem_append_left _ ht, List.prefix_append_of_prefix hp⟩
    · obtain rfl := List.mem_singleton.mp hI
      exact Or.inl ⟨hs, by simp⟩
  · have hmb : mid lo c < b := by omega
    rw [shape_right hlb hstrict hmb, trace_right hlb hstrict hmb]
    by_cases ha : a ≤ mid lo c
    · rw [shape_left hla (by omega) ha] at hI
      rcases List.mem_append.mp hI with hI | hI
      · have := shape_word_bounds hla ha hI
        omega
      · obtain rfl := List.mem_singleton.mp hI
        exact Or.inr ⟨hmb, List.mem_append_left _ (root_mem_trace hmb hstrict),
          List.prefix_append _ _⟩
    · have hma : mid lo c < a := by omega
      rw [shape_right hla (by omega) hma] at hI
      rcases List.mem_append.mp hI with hI | hI
      · rcases after_prefix false hma hab hbc hI he with ⟨h, hw⟩ | ⟨h, ht, hp⟩
        · exact Or.inl ⟨h, List.mem_append_left _ hw⟩
        · exact Or.inr ⟨h, List.mem_append_left _ ht, List.prefix_append_of_prefix hp⟩
      · obtain rfl := List.mem_singleton.mp hI
        exact (Nat.not_lt_of_le (le_of_lt hmb) he).elim
termination_by c - lo
decreasing_by all_goals omega

/-- Exact positional origins of the direct words. A word before the middle
cut comes from the first layout and a word after it from the second. For a
crossing word, the entire ordered frontier needed to reconstruct it is a
prefix of the second vector, and the word occurs on the new-root trace.
Both flags may be chosen independently for the two input layouts. -/
theorem direct_word_origin {lo a b c : ℕ} {whole : Bool} (laterWhole : Bool)
    {I : ℕ × ℕ} (hla : lo < a) (hab : a < b) (hbc : b ≤ c)
    (hI : I ∈ subproofShape lo c a whole) :
    (I.2 ≤ b ∧ I ∈ subproofShape lo b a whole) ∨
      (b ≤ I.1 ∧ I ∈ subproofShape lo c b laterWhole) ∨
      (I.1 < b ∧ b < I.2 ∧ I ∈ newRootTrace lo c b ∧
        (subproofShape I.1 I.2 b false).IsPrefix (subproofShape lo c b laterWhole)) := by
  by_cases he : I.2 ≤ b
  · exact Or.inl ⟨he, word_in_first hla hab hbc hI he⟩
  · obtain h | ⟨h, ht, hp⟩ := after_prefix laterWhole hla hab hbc hI (by omega)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h, by omega, ht, hp⟩)

/-- The two explicit standard vectors suffice for forward canonical name
coverage of every strict direct proof. Authenticated heads are unnecessary. -/
theorem direct_shape_coverage {a b c : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    {P : ℕ → ℕ → Prop} (join : CanonicalJoinClosed P)
    (first : ∀ I ∈ subproofShape 0 b a true, P I.1 I.2)
    (second : ∀ I ∈ subproofShape 0 c b true, P I.1 I.2)
    {I : ℕ × ℕ} (hI : I ∈ subproofShape 0 c a true) : P I.1 I.2 := by
  rcases direct_word_origin true ha hab hbc.le hI with ⟨_, h⟩ | ⟨_, h⟩ | ⟨hl, hr, _, hp⟩
  · exact first I h
  · exact second I h
  · exact root_of_full_frontier join hl hr.le fun J hJ => second J (hp.subset hJ)

/-- On the direct shape, absence from both explicit inputs is exactly
strict interior crossing of the middle size. -/
theorem missing_iff_crosses {lo a b c : ℕ} {whole : Bool} (laterWhole : Bool)
    {I : ℕ × ℕ} (hla : lo < a) (hab : a < b) (hbc : b ≤ c)
    (hI : I ∈ subproofShape lo c a whole) :
    (I ∉ subproofShape lo b a whole ∧ I ∉ subproofShape lo c b laterWhole) ↔
      I.1 < b ∧ b < I.2 := by
  constructor
  · intro ⟨h₁, h₂⟩
    rcases direct_word_origin laterWhole hla hab hbc hI with ⟨_, h⟩ | ⟨_, h⟩ | ⟨hl, hr, _⟩
    · exact (h₁ h).elim
    · exact (h₂ h).elim
    · exact ⟨hl, hr⟩
  · intro ⟨hl, hr⟩
    constructor
    · intro h
      have := shape_word_bounds hla hab.le h
      omega
    · intro h
      have := shape_word_bounds (by omega : lo < b) hbc h
      omega

/-- Distinct word occurrences in one frontier have disjoint interiors.
The disjunction retains proof order, which need not be spatial order. -/
theorem shape_words_disjoint {lo hi t : ℕ} (whole : Bool) (hlt : lo < t) (hth : t ≤ hi) :
    (subproofShape lo hi t whole).Pairwise (fun I J => I.2 ≤ J.1 ∨ J.2 ≤ I.1) := by
  by_cases heq : t = hi
  · subst t
    rw [subproofShape_base (Or.inl (le_refl _))]
    cases whole <;> simp
  · have ⟨hl, hr⟩ := mid_bounds (lo := lo) (hi := hi) (by omega)
    by_cases h : t ≤ mid lo hi
    · rw [shape_left hlt (by omega) h, List.pairwise_append]
      refine ⟨shape_words_disjoint whole hlt h, by simp, ?_⟩
      intro I hI J hJ
      obtain rfl := List.mem_singleton.mp hJ
      exact Or.inl (shape_word_bounds hlt h hI).2.2.1
    · have hm : mid lo hi < t := by omega
      rw [shape_right hlt (by omega) hm, List.pairwise_append]
      refine ⟨shape_words_disjoint false hm hth, by simp, ?_⟩
      intro I hI J hJ
      obtain rfl := List.mem_singleton.mp hJ
      exact Or.inr (shape_word_bounds hm hth hI).1
termination_by hi - lo
decreasing_by all_goals omega

private theorem length_le_one_of_pairwise_false {α : Type*} {xs : List α}
    (h : xs.Pairwise (fun _ _ => False)) : xs.length ≤ 1 := by
  cases xs with
  | nil => simp
  | cons x xs =>
    cases xs with
    | nil => simp
    | cons y ys => exact ((List.pairwise_cons.mp h).1 y (by simp)).elim

/-- At most one occurrence of a direct proof word is missing from both
input vectors, even counting repeated occurrences separately. -/
theorem at_most_one_missing {lo a b c : ℕ} (whole laterWhole : Bool)
    (hla : lo < a) (hab : a < b) (hbc : b ≤ c) :
    ((subproofShape lo c a whole).filter (fun I =>
      decide (I ∉ subproofShape lo b a whole ∧ I ∉ subproofShape lo c b laterWhole))).length ≤ 1 := by
  apply length_le_one_of_pairwise_false
  apply List.pairwise_filter.mpr
  apply (shape_words_disjoint whole hla (by omega : a ≤ c)).imp_of_mem
  intro I J hi hj hdis hi' hj'
  have h₁ := (missing_iff_crosses laterWhole hla hab hbc hi).mp (of_decide_eq_true hi')
  have h₂ := (missing_iff_crosses laterWhole hla hab hbc hj).mp (of_decide_eq_true hj')
  omega

/-- The seeded verifier can omit only a word ending at the old cut. -/
theorem explicit_iff_full_after_cut {a c : ℕ} {I : ℕ × ℕ}
    (ha : 0 < a) (hac : a < c) (he : a < I.2) :
    I ∈ subproofShape 0 c a true ↔ I ∈ subproofShape 0 c a false := by
  rw [walkShape_eq_subproofShape c a true ha hac, walkShape_eq_subproofShape c a false ha hac]
  have hne : ∀ k : ℕ, I ≠ (k, a) := by
    rintro k rfl
    exact Nat.lt_irrefl _ he
  by_cases hp : pow2 a <;> simp [verifierShape, hp, hne]

/-- An interval is a missing direct explicit word exactly when it belongs
to the direct full frontier and strictly crosses the shared cut. -/
theorem missing_word_iff_full_crossing {a b c : ℕ} {I : ℕ × ℕ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    (I ∈ subproofShape 0 c a true ∧ I ∉ subproofShape 0 b a true ∧
      I ∉ subproofShape 0 c b true) ↔
      I ∈ subproofShape 0 c a false ∧ I.1 < b ∧ b < I.2 := by
  constructor
  · intro ⟨hI, hm⟩
    have h := (missing_iff_crosses true ha hab hbc.le hI).mp hm
    exact ⟨(explicit_iff_full_after_cut ha (by omega : a < c) (by omega)).mp hI, h⟩
  · intro ⟨hF, h⟩
    have hI := (explicit_iff_full_after_cut ha (by omega : a < c) (by omega)).mpr hF
    exact ⟨hI, (missing_iff_crosses true ha hab hbc.le hI).mpr h⟩

end Minerva.Experiments.HistoryTreeSplice

/-- info: 'Minerva.Experiments.HistoryTreeSplice.split_of_right_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.split_of_right_prefix

/-- info: 'Minerva.Experiments.HistoryTreeSplice.canonical_prefix_restriction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.canonical_prefix_restriction

/-- info: 'Minerva.Experiments.HistoryTreeSplice.shape_word_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.shape_word_bounds

/-- info: 'Minerva.Experiments.HistoryTreeSplice.restrictWord' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.restrictWord

/-- info: 'Minerva.Experiments.HistoryTreeSplice.restrict_subproofShape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.restrict_subproofShape

/-- info: 'Minerva.Experiments.HistoryTreeSplice.word_in_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.word_in_first

/-- info: 'Minerva.Experiments.HistoryTreeSplice.CanonicalJoinClosed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.CanonicalJoinClosed

/-- info: 'Minerva.Experiments.HistoryTreeSplice.root_of_full_frontier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.root_of_full_frontier

/-- info: 'Minerva.Experiments.HistoryTreeSplice.enclose' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.enclose

/-- info: 'Minerva.Experiments.HistoryTreeSplice.newRootTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.newRootTrace

/-- info: 'Minerva.Experiments.HistoryTreeSplice.newRootTrace_eq_verifier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.newRootTrace_eq_verifier

/-- info: 'Minerva.Experiments.HistoryTreeSplice.trace_reached_by_runWalk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.trace_reached_by_runWalk

/-- info: 'Minerva.Experiments.HistoryTreeSplice.direct_word_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.direct_word_origin

/-- info: 'Minerva.Experiments.HistoryTreeSplice.direct_shape_coverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.direct_shape_coverage

/-- info: 'Minerva.Experiments.HistoryTreeSplice.missing_iff_crosses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.missing_iff_crosses

/-- info: 'Minerva.Experiments.HistoryTreeSplice.shape_words_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.shape_words_disjoint

/-- info: 'Minerva.Experiments.HistoryTreeSplice.at_most_one_missing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.at_most_one_missing

/-- info: 'Minerva.Experiments.HistoryTreeSplice.explicit_iff_full_after_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.explicit_iff_full_after_cut

/-- info: 'Minerva.Experiments.HistoryTreeSplice.missing_word_iff_full_crossing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.missing_word_iff_full_crossing
