import Minerva.Order.ChipStraightLineLowerBound
import MinervaOrder.CanonicalWordsRepetition

/-!
# Capped chip-firing closures and the capped greedy rule

 slice CC1 (register O64; report `R:95-125`, `R:235-239`). It also closes slice
K1 (O41), the open direction of fact K5 prompt (intake item M2). K4, K5 and K8
are facts prompt.

Question. For the chip rule `chipStep t out` from `c`, which score is the maximal capped run
under a cap `b`, and which legal word is the least word of a score?

Answer.

* `config_eq_comparator`: after a legal word of score `s` the configuration is
  `c + A s` in ℤ, with `A s v = ∑ u, s u (out u v - [u = v] t v)` (fact K8
 prompt).
* `legal_score_le_comparator` (first exceedance, least action): if `c + A h` is stable, then
  every legal score is at most `h`. The proof uses only `0 ≤ out`, which the ℕ type gives. It
  uses no symmetry and no incoming balance.
* `close t out c b` is the greatest attainable score below `b`. It exists by `attainable_max`
  and a finite search (`exists_greatest`). `isClosure_iff_eq_close`: it is the unique score `q`
  with `q ≤ b`, `q` attainable, and every unsaturated letter disabled at `c + A q` (`R:103`).
  This is the uniqueness step of Theorem C (`R:109-111`). `close_eq_of_maximal_run` gives the
  run form of `R:103`: a legal word in the box that no unsaturated letter extends has the
  closure as its score. `close_mono_cap` and `close_le_close_add` give monotonicity in the cap
  and in added chips.
* `chip_exchange` (fact K4 prompt intake item M3): if `score u ≰ score w`
  for legal `u` and `w`, then some `x` with `score w x < score u x` extends `w`. It follows
  from the closure law.
* K1, `multiCanon_iff_capped_greedy`: for an attainable `p`, `multiCanon p = W` exactly when
  `W` has score `p`, is legal, and at each position no smaller letter is enabled that has fired
  fewer than `p` times so far. The generic form `multiCanon_iff_cappedRun` holds for every
  machine with the commuting diamond. The "only if" direction moves an enabled smaller letter
  to the front by `bubble`; it needs no exchange property.

The quota clause is necessary: on the path `a - b - s` with four chips at `b`, the least word of
score `(0, 2)` is `b b`, but `a` is enabled after the first `b` (`path_quota_pin`).

Pins (`Fin 2`, `a = 0`, `b = 1`): the path `a - b - s` with thresholds `(1, 2)` and `M = 4`
chips at `b` has least word `(b a)^3` (`path_multiCanon_pin`), closure `(3, 3)` under a large
cap and `(1, 2)` under the cap `(1, 3)` (`path_close_pin`). With one chip at `b`, the score
`(1, 1)` has a stable nonnegative endpoint but is not attainable, so the attainability clause of
`IsClosure` is necessary (`path_endpoint_pin`, `R:117`). The batching obstruction at `W = 4`
(`R:235-239`, Q369), the pair with four parallel edges and one sink edge at `a`, has least
word `(a b)^4` and closure `(4, 4)` (`par_pin`).

The leaf comes after `ChipStraightLineLowerBound` (for `GreedyRun`) and
`MinervaOrder.CanonicalWordsRepetition`; it imports exactly these two.

Non-claims. No MEMBER algorithm, no separator, no transcript certificate, no complexity
statement, no Rust. `close` is noncomputable (`Classical.choose`); nothing here computes it,
bit-polynomially or otherwise (Q369). The batch-addition identity of `R:123` (adding chips in
batches and closing after each equals closing once) is owed to CC3; `close_le_close_add` is
monotonicity only. The run form of `R:53` (the capped greedy run cannot get stuck before `p`)
is not stated; it follows from `chip_exchange` by induction. Theorem C and the UP ∩ coUP
bound are not mechanized.
-/

namespace Minerva.Order.ChipCappedClosure

open MinervaOrder.CanonicalWordsRepetition Minerva.Order.ChipStraightLineLowerBound

/-! ## The capped greedy rule for a commuting diamond -/

section Greedy

variable {α Q : Type*} [LinearOrder α] (δ : Q → α → Option Q)

/-- A capped greedy run from state `s`: every letter is enabled, and no smaller letter that
occurs later in the word is enabled at its position. -/
def CappedRun : Q → List α → Prop
  | _, [] => True
  | s, y :: W => (∀ x < y, x ∈ W → δ s x = none) ∧ ∃ s', δ s y = some s' ∧ CappedRun s' W

variable {δ}

theorem CappedRun.run : ∀ {s : Q} {W : List α}, CappedRun δ s W → ∃ s', runFrom δ s W = some s'
  | s, [], _ => ⟨s, rfl⟩
  | _, _ :: _, ⟨_, s', hs, hW⟩ => by
    obtain ⟨t, ht⟩ := CappedRun.run hW
    exact ⟨t, by simp only [runFrom, hs, Option.bind_some]; exact ht⟩

/-- A greedy run without the quota clause is a capped greedy run. -/
theorem cappedRun_of_greedyRun : ∀ {s : Q} {W : List α}, GreedyRun δ s W → CappedRun δ s W
  | _, [], _ => trivial
  | _, _ :: _, ⟨hlt, s', hs, hW⟩ => ⟨fun x hx _ => hlt x hx, s', hs, cappedRun_of_greedyRun hW⟩

/-- **No runnable permutation is smaller.** A runnable word with the letters of a capped greedy
run is not lexicographically below it. -/
theorem not_lex_of_cappedRun : ∀ {s : Q} (W w : List α), CappedRun δ s W →
    (∃ s', runFrom δ s w = some s') → w.Perm W → ¬List.Lex (· < ·) w W
  | _, [], w, _, _, hp, hl => by
    rw [List.perm_nil.mp hp] at hl
    exact List.not_lex_nil hl
  | _, _ :: _, [], _, _, hp, _ => absurd hp (by simp)
  | s, y :: W, x :: w, ⟨hlt, s', hs, hW⟩, ⟨t, ht⟩, hp, hl => by
    simp only [runFrom, Option.bind_eq_some_iff] at ht
    obtain ⟨sx, hsx, ht⟩ := ht
    rcases List.cons_lex_cons_iff.mp hl with h | ⟨rfl, h⟩
    · have hxW : x ∈ W := by
        rcases List.mem_cons.mp (hp.subset List.mem_cons_self) with e | e
        · exact absurd (e ▸ h) (lt_irrefl y)
        · exact e
      rw [hlt x h hxW] at hsx
      cases hsx
    · rw [hs, Option.some.injEq] at hsx
      subst hsx
      exact not_lex_of_cappedRun W w hW ⟨t, ht⟩ ((List.perm_cons x).mp hp) h

omit [LinearOrder α] in
theorem lex_append_left {r : α → α → Prop} {l₁ l₂ : List α} (h : List.Lex r l₁ l₂) :
    ∀ c : List α, List.Lex r (c ++ l₁) (c ++ l₂)
  | [] => h
  | _ :: c => List.Lex.cons (lex_append_left h c)

variable [DecidableEq α] {q₀ : Q}

/-- **A capped greedy run is the canonical word of its score.** -/
theorem multiCanon_eq_of_cappedRun (h : CommutingDiamond δ q₀)
    [DecidablePred (lift (ofMachine h)).Feasible] {W : List α} {σ : α →₀ ℕ}
    (hg : CappedRun δ q₀ W) (hs : score W = σ) : multiCanon (ofMachine h) σ = W := by
  have hW : (ofMachine h).legal W := hg.run
  have hA : Attainable (ofMachine h) σ := ⟨W, hW, hs⟩
  obtain ⟨hl, hsc⟩ := multiCanon_legal (ofMachine h) hA
  rcases multi_canon_lex (ofMachine h) hA hW hs with e | lt
  · exact e.symm
  · exact absurd lt (not_lex_of_cappedRun W _ hg hl
      (score_eq_iff_perm.mp (hsc.trans hs.symm)))

/-- **Moving an enabled smaller letter forward.** If `u ++ y :: v` is legal, and after `u` a
letter `x < y` that occurs in `v` is enabled, then a legal permutation is lexicographically
smaller. -/
theorem exists_lex_smaller (h : CommutingDiamond δ q₀) {u v : List α} {x y : α} {s sx r : Q}
    (hu : runFrom δ q₀ u = some s) (hrun : runFrom δ s (y :: v) = some r)
    (hx : δ s x = some sx) (hxy : x < y) (hxv : x ∈ v) :
    ∃ w', (ofMachine h).legal w' ∧ w'.Perm (u ++ y :: v) ∧
      List.Lex (· < ·) w' (u ++ y :: v) := by
  obtain ⟨v₁, v₂, rfl, hxv₁⟩ := exists_split_first hxv
  rw [show y :: (v₁ ++ x :: v₂) = (y :: v₁) ++ x :: v₂ by rfl, runFrom_append,
    Option.bind_eq_some_iff] at hrun
  obtain ⟨s₁, hs₁, hrun⟩ := hrun
  simp only [runFrom, Option.bind_eq_some_iff] at hrun
  obtain ⟨s₂, hs₂, hrun⟩ := hrun
  have hxn : x ∉ y :: v₁ := by
    rw [List.mem_cons, not_or]
    exact ⟨ne_of_lt hxy, hxv₁⟩
  obtain ⟨s', hs', hrun'⟩ := bubble h (y :: v₁) ⟨u, hu⟩ hx hxn hs₁
  rw [hs₂, Option.some.injEq] at hs'
  subst hs'
  refine ⟨u ++ x :: (y :: v₁ ++ v₂), ⟨r, ?_⟩, ?_, ?_⟩
  · rw [runFrom_append, hu, Option.bind_some]
    simp only [runFrom, hx, Option.bind_some]
    rw [runFrom_append, hrun', Option.bind_some]
    exact hrun
  · refine List.Perm.append_left u ?_
    exact (List.perm_middle (l₁ := y :: v₁)).symm
  · exact lex_append_left (List.Lex.rel hxy) u

/-- **The canonical word is a capped greedy run.** -/
theorem cappedRun_multiCanon (h : CommutingDiamond δ q₀)
    [DecidablePred (lift (ofMachine h)).Feasible] {σ : α →₀ ℕ}
    (hσ : Attainable (ofMachine h) σ) : CappedRun δ q₀ (multiCanon (ofMachine h) σ) := by
  obtain ⟨⟨r, hr⟩, hsc⟩ := multiCanon_legal (ofMachine h) hσ
  suffices key : ∀ (rest u : List α) (s : Q), u ++ rest = multiCanon (ofMachine h) σ →
      runFrom δ q₀ u = some s → CappedRun δ s rest from key _ [] q₀ rfl rfl
  intro rest
  induction rest with
  | nil => intro _ _ _ _; trivial
  | cons y v ih =>
    intro u s he hu
    have hrun : runFrom δ s (y :: v) = some r := by
      rw [← he, runFrom_append, hu, Option.bind_some] at hr
      exact hr
    refine ⟨fun x hxy hxv => ?_, ?_⟩
    · cases hx : δ s x with
      | none => rfl
      | some sx =>
        exfalso
        obtain ⟨w', hw', hp, hl⟩ := exists_lex_smaller h hu hrun hx hxy hxv
        have hws : score w' = σ := by
          rw [score_eq_iff_perm.mpr hp, he, hsc]
        rw [he] at hp hl
        rcases multi_canon_lex (ofMachine h) hσ hw' hws with e | lt
        · rw [e] at hl
          exact List.lt_irrefl _ hl
        · exact List.lt_irrefl _ (List.lt_trans lt hl)
    · simp only [runFrom, Option.bind_eq_some_iff] at hrun
      obtain ⟨s', hs', -⟩ := hrun
      refine ⟨s', hs', ih (u ++ [y]) s' (by rw [← he]; simp) ?_⟩
      rw [runFrom_concat, hu, Option.bind_some]
      exact hs'

/-- **K1 for a commuting diamond.** For an attainable score `σ`, the canonical word of `σ` is
`W` exactly when `W` has score `σ` and is a capped greedy run. -/
theorem multiCanon_iff_cappedRun (h : CommutingDiamond δ q₀)
    [DecidablePred (lift (ofMachine h)).Feasible] {σ : α →₀ ℕ}
    (hσ : Attainable (ofMachine h) σ) {W : List α} :
    multiCanon (ofMachine h) σ = W ↔ score W = σ ∧ CappedRun δ q₀ W := by
  constructor
  · rintro rfl
    exact ⟨(multiCanon_legal (ofMachine h) hσ).2, cappedRun_multiCanon h hσ⟩
  · rintro ⟨hs, hg⟩
    exact multiCanon_eq_of_cappedRun h hg hs

/-- The positional capped greedy test for a score `p`: the word runs, and at each position no
smaller letter is enabled that has fired fewer than `p` times so far. -/
def IsCappedGreedy (δ : Q → α → Option Q) (q₀ : Q) (p : α →₀ ℕ) (W : List α) : Prop :=
  (∃ r, runFrom δ q₀ W = some r) ∧ ∀ u y v s, W = u ++ y :: v → runFrom δ q₀ u = some s →
    ∀ x < y, score u x < p x → δ s x = none

omit [DecidableEq α] in
theorem cappedRun_iff_positional : ∀ (W : List α) (s : Q), CappedRun δ s W ↔
    (∃ r, runFrom δ s W = some r) ∧ ∀ u y v s', W = u ++ y :: v → runFrom δ s u = some s' →
      ∀ x < y, x ∈ v → δ s' x = none
  | [], s => by
    refine ⟨fun _ => ⟨⟨s, rfl⟩, fun u y v _ he => absurd he.symm (by simp)⟩, fun _ => trivial⟩
  | y :: W, s => by
    constructor
    · intro hg
      refine ⟨hg.run, fun u y' v s' he hu x hxy hxv => ?_⟩
      obtain ⟨hlt, s₁, hs₁, hW⟩ := hg
      cases u with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        simp only [runFrom, Option.some.injEq] at hu
        subst hu
        exact hlt x hxy hxv
      | cons a u =>
        simp only [List.cons_append, List.cons.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        simp only [runFrom, hs₁, Option.bind_some] at hu
        exact ((cappedRun_iff_positional _ s₁).mp hW).2 u y' v s' rfl hu x hxy hxv
    · rintro ⟨⟨r, hr⟩, hpos⟩
      simp only [runFrom, Option.bind_eq_some_iff] at hr
      obtain ⟨s₁, hs₁, hr⟩ := hr
      refine ⟨fun x hxy hxW => hpos [] y W s rfl rfl x hxy hxW, s₁, hs₁, ?_⟩
      refine (cappedRun_iff_positional W s₁).mpr ⟨⟨r, hr⟩, fun u y' v s' he hu => ?_⟩
      refine hpos (y :: u) y' v s' (by rw [he]; rfl) ?_
      simp only [runFrom, hs₁, Option.bind_some]
      exact hu

omit [LinearOrder α] in
theorem score_lt_iff_mem {u v : List α} {x y : α} (hxy : x ≠ y) :
    score u x < score (u ++ y :: v) x ↔ x ∈ v := by
  rw [score_apply, score_apply, List.count_append, List.count_cons, beq_false_of_ne hxy.symm]
  simp only [Bool.false_eq_true, if_false, Nat.add_zero, Nat.lt_add_right_iff_pos,
    List.count_pos_iff]

/-- The recursive and the positional capped greedy tests agree on words of score `p`. -/
theorem cappedRun_iff_isCappedGreedy {W : List α} {p : α →₀ ℕ} (hW : score W = p) :
    CappedRun δ q₀ W ↔ IsCappedGreedy δ q₀ p W := by
  rw [cappedRun_iff_positional, IsCappedGreedy]
  refine and_congr_right fun _ => ?_
  constructor
  · intro H u y v s he hu x hxy hlt
    refine H u y v s he hu x hxy ?_
    rw [← hW, he] at hlt
    exact (score_lt_iff_mem (ne_of_lt hxy)).mp hlt
  · intro H u y v s he hu x hxy hxv
    refine H u y v s he hu x hxy ?_
    rw [← hW, he]
    exact (score_lt_iff_mem (ne_of_lt hxy)).mpr hxv

end Greedy

/-! ## The signed comparator -/

section Comparator

variable {α : Type*} [Fintype α] [DecidableEq α] (t : α → ℕ) (out : α → α → ℕ)

/-- The signed comparator (fact K8 prompt):
`A s v = ∑ u, s u (out u v - [u = v] t v)` in ℤ. -/
def comparator (s : α → ℕ) (v : α) : ℤ :=
  ∑ u, (s u : ℤ) * ((out u v : ℤ) - if u = v then (t v : ℤ) else 0)

/-- The signed endpoint `c + A s`. -/
def endpoint (c s : α → ℕ) (v : α) : ℤ := c v + comparator t out s v

/-- The firing language of the chip rule from `c`. -/
abbrev chipLang (c : α → ℕ) : MultiLanguage α := ofMachine (chip_commutingDiamond t out c)

omit [Fintype α] in
theorem chipStep_some {d d' : α → ℕ} {v : α} (h : chipStep t out d v = some d') :
    t v ≤ d v ∧ ∀ x, (d' x : ℤ) = d x + out v x - if x = v then (t v : ℤ) else 0 := by
  unfold chipStep at h
  split_ifs at h with hv
  simp only [Option.some.injEq] at h
  subst h
  refine ⟨hv, fun x => ?_⟩
  by_cases hx : x = v
  · subst hx
    simp only [if_true]
    omega
  · simp only [if_neg hx]
    omega

omit [Fintype α] in
theorem chipStep_enabled {d : α → ℕ} {v : α} :
    (∃ d', chipStep t out d v = some d') ↔ t v ≤ d v := by
  unfold chipStep
  split_ifs with hv
  · exact ⟨fun _ => hv, fun _ => ⟨_, rfl⟩⟩
  · exact ⟨fun ⟨_, h⟩ => absurd h (by simp), fun h => absurd h hv⟩

theorem comparator_cons (a : α) (w : List α) (v : α) :
    comparator t out (score (a :: w)) v =
      comparator t out (score w) v + ((out a v : ℤ) - if a = v then (t v : ℤ) else 0) := by
  have hs : ∀ u, (score (a :: w) u : ℤ) = score w u + if u = a then 1 else 0 := by
    intro u
    rw [score_apply, score_apply, List.count_cons]
    by_cases hu : u = a
    · subst hu
      simp
    · simp [hu, Ne.symm hu]
  unfold comparator
  simp only [hs, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- **The comparator law (fact K8 prompt).** After a legal word of score `s`
from `c`, the configuration is `c + A s` in ℤ. -/
theorem config_eq_comparator : ∀ (w : List α) (c d : α → ℕ),
    runFrom (chipStep t out) c w = some d → ∀ v, (d v : ℤ) = endpoint t out c (score w) v
  | [], c, d, h, v => by
    simp only [runFrom, Option.some.injEq] at h
    subst h
    simp [endpoint, comparator, score_apply]
  | a :: w, c, d, h, v => by
    simp only [runFrom, Option.bind_eq_some_iff] at h
    obtain ⟨c', hc', h⟩ := h
    rw [config_eq_comparator w c' d h v, endpoint, endpoint, comparator_cons,
      (chipStep_some t out hc').2 v]
    by_cases hav : a = v
    · subst hav
      simp only [if_true]
      ring
    · simp only [if_neg hav, if_neg (Ne.symm hav)]
      ring

/-- The comparator is monotone at `v` in the counts of the other letters. -/
theorem comparator_le {s q : α → ℕ} {v : α} (hle : ∀ x, s x ≤ q x) (heq : s v = q v) :
    comparator t out s v ≤ comparator t out q v := by
  unfold comparator
  apply Finset.sum_le_sum
  intro u _
  by_cases huv : u = v
  · subst huv
    rw [heq]
  · rw [if_neg huv, sub_zero]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle u) (Int.natCast_nonneg _)

/-- A letter extends a legal word exactly when its endpoint reaches the threshold. -/
theorem legal_concat_iff {c : α → ℕ} {w : List α} (hw : (chipLang t out c).legal w) (v : α) :
    (chipLang t out c).legal (w ++ [v]) ↔ (t v : ℤ) ≤ endpoint t out c (score w) v := by
  obtain ⟨d, hd⟩ := hw
  have hdv := config_eq_comparator t out w c d hd v
  rw [← hdv]
  show (∃ d', runFrom (chipStep t out) c (w ++ [v]) = some d') ↔ _
  rw [runFrom_concat, hd, Option.bind_some, chipStep_enabled]
  omega

/-- **First exceedance.** If, at every prefix `u` of a legal word followed by `v`, the count
`score u v = q v` forces `v` to be disabled at `c + A q`, then the score of the word is at most
`q`. -/
theorem score_le_of_firstExceedance {c q : α → ℕ} {w : List α}
    (hw : (chipLang t out c).legal w)
    (H : ∀ u v, u ++ [v] <+: w → score u v = q v → endpoint t out c q v < t v) :
    ∀ x, score w x ≤ q x := by
  induction w using List.reverseRecOn with
  | nil => intro x; simp [score_apply]
  | append_singleton u a ih =>
    have hu : (chipLang t out c).legal u := (chipLang t out c).hered u [a] hw
    have ihu := ih hu fun u' v h e => H u' v (h.trans (List.prefix_append u [a])) e
    intro x
    rw [score_apply, List.count_append]
    by_cases hxa : x = a
    · subst hxa
      rw [List.count_singleton_self]
      by_contra hlt
      have heq : score u x = q x := by
        have := ihu x
        rw [score_apply] at this ⊢
        omega
      have hstop := H u x List.prefix_rfl heq
      have hen := (legal_concat_iff t out hu x).mp hw
      have hmono := comparator_le t out (s := score u) ihu heq
      unfold endpoint at hstop hen
      omega
    · rw [List.count_singleton, if_neg (by simpa using Ne.symm hxa), Nat.add_zero]
      have := ihu x
      rwa [score_apply] at this

/-- **Least action (`R:103-111`).** If `c + A h` is stable, every legal score is at most `h`.
The proof uses only `0 ≤ out`. -/
theorem legal_score_le_comparator {c h : α → ℕ} (hs : ∀ v, endpoint t out c h v < t v)
    {w : List α} (hw : (chipLang t out c).legal w) : ∀ x, score w x ≤ h x :=
  score_le_of_firstExceedance t out hw fun _ v _ _ => hs v

end Comparator

/-! ## Capped closures -/

section Closure

variable {α : Type*} [Fintype α] [DecidableEq α] (t : α → ℕ) (out : α → α → ℕ) (c : α → ℕ)

/-- `q` is a capped closure under the cap `b`: `q ≤ b`, `q` is attainable, and every letter `v`
with `q v < b v` is disabled at `c + A q`. -/
def IsClosure (b q : α →₀ ℕ) : Prop :=
  q ≤ b ∧ Attainable (chipLang t out c) q ∧ ∀ v, q v < b v → endpoint t out c q v < t v

variable {t out c}

/-- **A closure bounds the box.** Every attainable score below the cap is below a closure. -/
theorem le_of_isClosure {b q p : α →₀ ℕ} (hq : IsClosure t out c b q)
    (hp : Attainable (chipLang t out c) p) (hpb : p ≤ b) : p ≤ q := by
  obtain ⟨w, hw, rfl⟩ := hp
  refine Finsupp.le_def.mpr (score_le_of_firstExceedance t out hw fun u v hu e => hq.2.2 v ?_)
  obtain ⟨r, rfl⟩ := hu
  have h1 : score u v + 1 ≤ score (u ++ [v] ++ r) v := by
    simp [score_apply, List.count_append]
  have h2 := Finsupp.le_def.mp hpb v
  omega

/-- **Uniqueness.** Two closures under one cap are equal. -/
theorem isClosure_unique {b q q' : α →₀ ℕ} (hq : IsClosure t out c b q)
    (hq' : IsClosure t out c b q') : q = q' :=
  le_antisymm (le_of_isClosure hq' hq.2.1 hq.1) (le_of_isClosure hq hq'.2.1 hq'.1)

variable (t out c)

omit [Fintype α] in
theorem attainable_zero : Attainable (chipLang t out c) 0 :=
  ⟨[], (chipLang t out c).root, by ext; simp [score_apply]⟩

/-- **The box has a greatest attainable score.** -/
theorem exists_greatest (b : α →₀ ℕ) : ∃ q, Attainable (chipLang t out c) q ∧ q ≤ b ∧
    ∀ p, Attainable (chipLang t out c) p → p ≤ b → p ≤ q := by
  classical
  let P : ℕ → Prop := fun n => ∃ p, Attainable (chipLang t out c) p ∧ p ≤ b ∧ ∑ x, p x = n
  have h0 : P 0 := ⟨0, attainable_zero t out c, Finsupp.le_def.mpr fun _ => Nat.zero_le _, by simp⟩
  obtain ⟨q, hq, hqb, hqs⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le (∑ x, b x)) h0
  refine ⟨q, hq, hqb, fun p hp hpb => ?_⟩
  obtain ⟨ρ, hρ, hρe⟩ := attainable_max _ hq hp
  have hρb : ρ ≤ b := Finsupp.le_def.mpr fun x => by
    rw [hρe]
    exact max_le (Finsupp.le_def.mp hqb x) (Finsupp.le_def.mp hpb x)
  have hle : ∑ x, ρ x ≤ Nat.findGreatest P (∑ x, b x) :=
    Nat.le_findGreatest (Finset.sum_le_sum fun x _ => Finsupp.le_def.mp hρb x) ⟨ρ, hρ, hρb, rfl⟩
  have hqρ : ∀ x, q x ≤ ρ x := fun x => by
    rw [hρe]
    exact le_max_left _ _
  have heq : ∀ x ∈ Finset.univ, q x = ρ x :=
    (Finset.sum_eq_sum_iff_of_le fun x _ => hqρ x).mp
      (le_antisymm (Finset.sum_le_sum fun x _ => hqρ x) (hqs ▸ hle))
  exact Finsupp.le_def.mpr fun x => by
    rw [heq x (Finset.mem_univ x), hρe]
    exact le_max_right _ _

/-- The capped closure `Close(c, b)`: the greatest attainable score below the cap `b`. -/
noncomputable def close (b : α →₀ ℕ) : α →₀ ℕ := (exists_greatest t out c b).choose

variable {b : α →₀ ℕ}

theorem close_attainable : Attainable (chipLang t out c) (close t out c b) :=
  (exists_greatest t out c b).choose_spec.1

theorem close_le : close t out c b ≤ b := (exists_greatest t out c b).choose_spec.2.1

theorem le_close {p : α →₀ ℕ} (hp : Attainable (chipLang t out c) p) (hpb : p ≤ b) :
    p ≤ close t out c b :=
  (exists_greatest t out c b).choose_spec.2.2 p hp hpb

/-- The closure satisfies the three closure conditions. -/
theorem close_isClosure : IsClosure t out c b (close t out c b) := by
  refine ⟨close_le t out c, close_attainable t out c, fun v hv => ?_⟩
  by_contra hne
  obtain ⟨w, hw, hws⟩ := close_attainable t out c (b := b)
  have hen : (chipLang t out c).legal (w ++ [v]) :=
    (legal_concat_iff t out hw v).mpr (by rw [hws]; omega)
  have hsw : ∀ x, score w x = close t out c b x := fun x => DFunLike.congr_fun hws x
  have hle := Finsupp.le_def.mp (le_close t out c (b := b) (p := score (w ++ [v])) ⟨_, hen, rfl⟩
    (Finsupp.le_def.mpr fun x => ?_)) v
  · rw [score_apply, List.count_append, List.count_singleton_self, ← score_apply, hsw] at hle
    omega
  · rw [score_apply, List.count_append, ← score_apply, hsw]
    by_cases hx : x = v
    · subst hx
      rw [List.count_singleton_self]
      omega
    · rw [List.count_singleton, if_neg (by simpa using Ne.symm hx), Nat.add_zero]
      exact Finsupp.le_def.mp (close_le t out c) x

/-- **The closure law (`R:103-111`).** A score is the capped closure exactly when it lies in the
box, is attainable, and leaves every unsaturated letter disabled. -/
theorem isClosure_iff_eq_close {q : α →₀ ℕ} : IsClosure t out c b q ↔ q = close t out c b := by
  constructor
  · intro hq
    exact isClosure_unique hq (close_isClosure t out c)
  · rintro rfl
    exact close_isClosure t out c

/-- **Run form of the closure (`R:103`).** If a legal word in the box is not extended by any
letter below its cap, its score is the closure. -/
theorem close_eq_of_maximal_run {w : List α} (hw : (chipLang t out c).legal w)
    (hb : score w ≤ b) (hmax : ∀ x, score w x < b x → ¬(chipLang t out c).legal (w ++ [x])) :
    score w = close t out c b :=
  (isClosure_iff_eq_close t out c).mp ⟨hb, ⟨w, hw, rfl⟩, fun v hv => by
    by_contra hge
    exact hmax v hv ((legal_concat_iff t out hw v).mpr (by omega))⟩

/-- The closure is monotone in the cap. -/
theorem close_mono_cap {b b' : α →₀ ℕ} (h : b ≤ b') : close t out c b ≤ close t out c b' :=
  le_close t out c (close_attainable t out c) ((close_le t out c).trans h)

omit [Fintype α] in
theorem chipStep_add {d e a : α → ℕ} {v : α} (h : chipStep t out d v = some e) :
    chipStep t out (fun x => d x + a x) v = some fun x => e x + a x := by
  unfold chipStep at h ⊢
  split_ifs at h with hv
  simp only [Option.some.injEq] at h
  subst h
  rw [if_pos (show t v ≤ d v + a v by omega)]
  congr 1
  funext x
  by_cases hx : x = v
  · subst hx
    simp only [if_true]
    omega
  · simp only [if_neg hx]
    omega

omit [Fintype α] in
theorem runFrom_add (a : α → ℕ) : ∀ (w : List α) (d e : α → ℕ),
    runFrom (chipStep t out) d w = some e →
      runFrom (chipStep t out) (fun x => d x + a x) w = some fun x => e x + a x
  | [], d, e, h => by
    simp only [runFrom, Option.some.injEq] at h ⊢
    rw [h]
  | v :: w, d, e, h => by
    simp only [runFrom, Option.bind_eq_some_iff] at h
    obtain ⟨d', hd', h⟩ := h
    simp only [runFrom, chipStep_add t out hd', Option.bind_some]
    exact runFrom_add a w d' e h

omit [Fintype α] in
/-- Added chips keep every attainable score attainable. -/
theorem attainable_add (a : α → ℕ) {p : α →₀ ℕ} (hp : Attainable (chipLang t out c) p) :
    Attainable (chipLang t out fun x => c x + a x) p := by
  obtain ⟨w, ⟨e, he⟩, hs⟩ := hp
  exact ⟨w, ⟨_, runFrom_add t out a w c e he⟩, hs⟩

/-- **Added chips.** The closure is monotone in the configuration. This is monotonicity only,
not the batch-addition identity of `R:123`. -/
theorem close_le_close_add (a : α → ℕ) :
    close t out c b ≤ close t out (fun x => c x + a x) b :=
  le_close t out _ (attainable_add t out c a (close_attainable t out c)) (close_le t out c)

/-- **Chip-rule exchange (fact K4 prompt intake item M3).** If
`score u ≰ score w` for legal `u` and `w`, some letter `x` with `score w x < score u x`
extends `w`. -/
theorem chip_exchange {u w : List α} (hu : (chipLang t out c).legal u)
    (hw : (chipLang t out c).legal w) (hnot : ¬score u ≤ score w) :
    ∃ x, score w x < score u x ∧ (chipLang t out c).legal (w ++ [x]) := by
  by_contra hno
  simp only [not_exists, not_and] at hno
  obtain ⟨ρ, hρ, hρe⟩ := attainable_max (chipLang t out c) ⟨u, hu, rfl⟩ ⟨w, hw, rfl⟩
  have hcl : IsClosure t out c ρ (score w) := by
    refine ⟨Finsupp.le_def.mpr fun x => by rw [hρe]; exact le_max_right _ _, ⟨w, hw, rfl⟩,
      fun v hv => ?_⟩
    rw [hρe] at hv
    have hlt : score w v < score u v := by omega
    by_contra hge
    exact hno v hlt ((legal_concat_iff t out hw v).mpr (by omega))
  exact hnot (le_of_isClosure hcl ⟨u, hu, rfl⟩
    (Finsupp.le_def.mpr fun x => by rw [hρe]; exact le_max_left _ _))

end Closure

/-! ## K1 for the chip rule -/

section ChipGreedy

variable {α : Type*} [Fintype α] [DecidableEq α] [LinearOrder α] (t : α → ℕ)
  (out : α → α → ℕ) (c : α → ℕ)

omit [Fintype α] in
/-- **K1, the capped greedy rule.** For an attainable score `p` of the chip rule, the least
legal word of score `p` is `W` exactly when `W` has score `p`, runs, and at each position no
smaller letter is enabled that has fired fewer than `p` times so far. -/
theorem multiCanon_iff_capped_greedy [DecidablePred (lift (chipLang t out c)).Feasible]
    {p : α →₀ ℕ} (hp : Attainable (chipLang t out c) p) {W : List α} :
    multiCanon (chipLang t out c) p = W ↔ score W = p ∧ IsCappedGreedy (chipStep t out) c p W := by
  rw [multiCanon_iff_cappedRun _ hp]
  exact ⟨fun ⟨hs, hg⟩ => ⟨hs, (cappedRun_iff_isCappedGreedy hs).mp hg⟩,
    fun ⟨hs, hg⟩ => ⟨hs, (cappedRun_iff_isCappedGreedy hs).mpr hg⟩⟩

end ChipGreedy

/-! ## Pins -/

section Pins

/-- A decision procedure for capped greedy runs, by the recursion of `CappedRun`. -/
instance cappedRunDecidable {α Q : Type*} [LinearOrder α] [Fintype α] (δ : Q → α → Option Q)
    [∀ s x, Decidable (δ s x = none)] : ∀ (s : Q) (W : List α), Decidable (CappedRun δ s W)
  | _, [] => isTrue trivial
  | s, y :: W =>
    match hy : δ s y with
    | none => isFalse fun ⟨_, _, hs, _⟩ => by rw [hy] at hs; cases hs
    | some s' =>
      letI := cappedRunDecidable δ s' W
      decidable_of_iff ((∀ x < y, x ∈ W → δ s x = none) ∧ CappedRun δ s' W)
        ⟨fun ⟨h1, h2⟩ => ⟨h1, s', hy, h2⟩, fun ⟨h1, s'', hs, h2⟩ => by
          rw [hy, Option.some.injEq] at hs
          subst hs
          exact ⟨h1, h2⟩⟩

/-- A score on `Fin 2`. -/
noncomputable def vec (x y : ℕ) : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![x, y]

theorem vec_apply_zero (x y : ℕ) : vec x y 0 = x := rfl

theorem vec_apply_one (x y : ℕ) : vec x y 1 = y := rfl

theorem vec_le_iff {x y x' y' : ℕ} : vec x y ≤ vec x' y' ↔ x ≤ x' ∧ y ≤ y' := by
  rw [Finsupp.le_def]
  exact ⟨fun h => ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ i => by fin_cases i; exacts [h0, h1]⟩

/-- Path thresholds: `1` at `a`, `2` at `b` (one edge to `a`, one to the sink). -/
def pathT : Fin 2 → ℕ := ![1, 2]

/-- Path edges: `a - b`. -/
def pathOut : Fin 2 → Fin 2 → ℕ := ![![0, 1], ![1, 0]]

/-- The start: `M` chips at `b`. -/
def pathStart (M : ℕ) : Fin 2 → ℕ := ![0, M]

theorem path_score_pin : score ([1, 0, 1, 0, 1, 0] : List (Fin 2)) = vec 3 3 := by
  ext x
  fin_cases x <;> rfl

/-- **E6 at `M = 4`.** The least word of score `(3, 3)` is `(b a)^3`. -/
theorem path_multiCanon_pin [DecidablePred (lift (chipLang pathT pathOut (pathStart 4))).Feasible] :
    multiCanon (chipLang pathT pathOut (pathStart 4)) (vec 3 3) = [1, 0, 1, 0, 1, 0] := by
  refine multiCanon_eq_of_cappedRun _ ?_ path_score_pin
  decide +kernel

/-- **The quota clause is necessary.** The least word of score `(0, 2)` is `b b`, but it is not
a greedy run without the quota clause: `a` is enabled after the first `b`. -/
theorem path_quota_pin [DecidablePred (lift (chipLang pathT pathOut (pathStart 4))).Feasible] :
    multiCanon (chipLang pathT pathOut (pathStart 4)) (vec 0 2) = [1, 1] ∧
      ¬GreedyRun (chipStep pathT pathOut) (pathStart 4) [1, 1] := by
  refine ⟨multiCanon_eq_of_cappedRun _ (by decide +kernel) (by ext x; fin_cases x <;> rfl), ?_⟩
  rintro ⟨-, s, hs, h, -⟩
  have e : s = ![1, 2] := by
    simp only [chipStep, pathT, pathStart, pathOut] at hs
    rw [← Option.some.inj hs]
    funext x
    fin_cases x <;> rfl
  subst e
  exact absurd (h 0 (by decide)) (by decide)

/-- **The closure of E6.** Under a large cap the closure is the full stabilization `(3, 3)`;
under the cap `(1, 3)` it is `(1, 2)`, strictly below. -/
theorem path_close_pin :
    close pathT pathOut (pathStart 4) (vec 5 5) = vec 3 3 ∧
      close pathT pathOut (pathStart 4) (vec 1 3) = vec 1 2 ∧ vec 1 2 < vec 3 3 := by
  refine ⟨((isClosure_iff_eq_close _ _ _).mp ⟨vec_le_iff.mpr (by omega),
      ⟨_, ⟨_, rfl⟩, path_score_pin⟩, fun v _ => ?_⟩).symm,
    ((isClosure_iff_eq_close _ _ _).mp ⟨vec_le_iff.mpr (by omega),
      ⟨[1, 0, 1], ⟨_, rfl⟩, by ext x; fin_cases x <;> rfl⟩, fun v hv => ?_⟩).symm,
    lt_of_le_of_ne (vec_le_iff.mpr (by omega)) fun h => ?_⟩
  · fin_cases v <;> decide
  · fin_cases v
    · exact absurd hv (by decide)
    · decide
  · have := DFunLike.congr_fun h 1
    simp [vec_apply_one] at this

/-- **The endpoint obstruction (`R:117`).** With one chip at `b`, the score `(1, 1)` has
the stable endpoint `(0, 0)`, but it is not attainable: the zero comparator is stable, so every
legal score is zero. The closure under the cap `(1, 1)` is zero. -/
theorem path_endpoint_pin :
    (∀ v, endpoint pathT pathOut (pathStart 1) (vec 1 1) v = 0) ∧
      ¬Attainable (chipLang pathT pathOut (pathStart 1)) (vec 1 1) ∧
      close pathT pathOut (pathStart 1) (vec 1 1) = 0 := by
  have hstab : ∀ v, endpoint pathT pathOut (pathStart 1) 0 v < pathT v := by
    intro v; fin_cases v <;> decide
  refine ⟨fun v => by fin_cases v <;> decide, ?_, ?_⟩
  · rintro ⟨w, hw, hs⟩
    have := legal_score_le_comparator pathT pathOut hstab hw 0
    rw [hs] at this
    exact absurd this (by decide)
  · refine ((isClosure_iff_eq_close _ _ _).mp
      ⟨Finsupp.le_def.mpr fun _ => Nat.zero_le _, attainable_zero _ _ _, fun v _ => ?_⟩).symm
    exact hstab v

/-- Thresholds of the parallel pair: `W + 1` at `a` (one sink edge), `W` at `b`. -/
def parT (W : ℕ) : Fin 2 → ℕ := ![W + 1, W]

/-- `W` parallel edges between `a` and `b`. -/
def parOut (W : ℕ) : Fin 2 → Fin 2 → ℕ := ![![0, W], ![W, 0]]

/-- The start: `2 W` chips at `a`. -/
def parStart (W : ℕ) : Fin 2 → ℕ := ![2 * W, 0]

/-- **The batching obstruction at `W = 4` (`R:235-239`, Q369).** The least word of score
`(4, 4)` is `(a b)^4`, and it is the closure under a large cap. -/
theorem par_pin [DecidablePred (lift (chipLang (parT 4) (parOut 4) (parStart 4))).Feasible] :
    multiCanon (chipLang (parT 4) (parOut 4) (parStart 4)) (vec 4 4) = [0, 1, 0, 1, 0, 1, 0, 1] ∧
      close (parT 4) (parOut 4) (parStart 4) (vec 9 9) = vec 4 4 := by
  have hs : score ([0, 1, 0, 1, 0, 1, 0, 1] : List (Fin 2)) = vec 4 4 := by
    ext x
    fin_cases x <;> rfl
  refine ⟨multiCanon_eq_of_cappedRun _ (by decide +kernel) hs, ?_⟩
  refine ((isClosure_iff_eq_close _ _ _).mp ⟨vec_le_iff.mpr (by omega),
    ⟨_, ⟨_, rfl⟩, hs⟩, fun v _ => ?_⟩).symm
  fin_cases v <;> decide

end Pins

end Minerva.Order.ChipCappedClosure

/-! ## Axiom footprints -/

/-- info: 'Minerva.Order.ChipCappedClosure.CappedRun' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.CappedRun

/-- info: 'Minerva.Order.ChipCappedClosure.CappedRun.run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.CappedRun.run

/-- info: 'Minerva.Order.ChipCappedClosure.cappedRun_of_greedyRun' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.cappedRun_of_greedyRun

/-- info: 'Minerva.Order.ChipCappedClosure.not_lex_of_cappedRun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.not_lex_of_cappedRun

/-- info: 'Minerva.Order.ChipCappedClosure.lex_append_left' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.lex_append_left

/-- info: 'Minerva.Order.ChipCappedClosure.multiCanon_eq_of_cappedRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.multiCanon_eq_of_cappedRun

/-- info: 'Minerva.Order.ChipCappedClosure.exists_lex_smaller' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.exists_lex_smaller

/-- info: 'Minerva.Order.ChipCappedClosure.cappedRun_multiCanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.cappedRun_multiCanon

/-- info: 'Minerva.Order.ChipCappedClosure.multiCanon_iff_cappedRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.multiCanon_iff_cappedRun

/-- info: 'Minerva.Order.ChipCappedClosure.IsCappedGreedy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.IsCappedGreedy

/-- info: 'Minerva.Order.ChipCappedClosure.cappedRun_iff_positional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.cappedRun_iff_positional

/-- info: 'Minerva.Order.ChipCappedClosure.score_lt_iff_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.score_lt_iff_mem

/-- info: 'Minerva.Order.ChipCappedClosure.cappedRun_iff_isCappedGreedy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.cappedRun_iff_isCappedGreedy

/-- info: 'Minerva.Order.ChipCappedClosure.comparator' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.comparator

/-- info: 'Minerva.Order.ChipCappedClosure.endpoint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.endpoint

/-- info: 'Minerva.Order.ChipCappedClosure.chipStep_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.chipStep_some

/-- info: 'Minerva.Order.ChipCappedClosure.chipStep_enabled' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.chipStep_enabled

/-- info: 'Minerva.Order.ChipCappedClosure.comparator_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.comparator_cons

/-- info: 'Minerva.Order.ChipCappedClosure.config_eq_comparator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.config_eq_comparator

/-- info: 'Minerva.Order.ChipCappedClosure.comparator_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.comparator_le

/-- info: 'Minerva.Order.ChipCappedClosure.legal_concat_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.legal_concat_iff

/-- info: 'Minerva.Order.ChipCappedClosure.score_le_of_firstExceedance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.score_le_of_firstExceedance

/-- info: 'Minerva.Order.ChipCappedClosure.legal_score_le_comparator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.legal_score_le_comparator

/-- info: 'Minerva.Order.ChipCappedClosure.IsClosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.IsClosure

/-- info: 'Minerva.Order.ChipCappedClosure.le_of_isClosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.le_of_isClosure

/-- info: 'Minerva.Order.ChipCappedClosure.isClosure_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.isClosure_unique

/-- info: 'Minerva.Order.ChipCappedClosure.attainable_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.attainable_zero

/-- info: 'Minerva.Order.ChipCappedClosure.exists_greatest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.exists_greatest

/-- info: 'Minerva.Order.ChipCappedClosure.close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.close

/-- info: 'Minerva.Order.ChipCappedClosure.close_attainable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.close_attainable

/-- info: 'Minerva.Order.ChipCappedClosure.close_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.close_le

/-- info: 'Minerva.Order.ChipCappedClosure.le_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.le_close

/-- info: 'Minerva.Order.ChipCappedClosure.close_isClosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.close_isClosure

/-- info: 'Minerva.Order.ChipCappedClosure.isClosure_iff_eq_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.isClosure_iff_eq_close

/-- info: 'Minerva.Order.ChipCappedClosure.close_eq_of_maximal_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.close_eq_of_maximal_run

/-- info: 'Minerva.Order.ChipCappedClosure.close_mono_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.close_mono_cap

/-- info: 'Minerva.Order.ChipCappedClosure.chipStep_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.chipStep_add

/-- info: 'Minerva.Order.ChipCappedClosure.runFrom_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.runFrom_add

/-- info: 'Minerva.Order.ChipCappedClosure.attainable_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.attainable_add

/-- info: 'Minerva.Order.ChipCappedClosure.close_le_close_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.close_le_close_add

/-- info: 'Minerva.Order.ChipCappedClosure.chip_exchange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.chip_exchange

/-- info: 'Minerva.Order.ChipCappedClosure.multiCanon_iff_capped_greedy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.multiCanon_iff_capped_greedy

/-- info: 'Minerva.Order.ChipCappedClosure.vec_apply_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.vec_apply_zero

/-- info: 'Minerva.Order.ChipCappedClosure.vec_apply_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.vec_apply_one

/-- info: 'Minerva.Order.ChipCappedClosure.vec_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.vec_le_iff

/-- info: 'Minerva.Order.ChipCappedClosure.path_score_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.path_score_pin

/-- info: 'Minerva.Order.ChipCappedClosure.path_multiCanon_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.path_multiCanon_pin

/-- info: 'Minerva.Order.ChipCappedClosure.path_quota_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.path_quota_pin

/-- info: 'Minerva.Order.ChipCappedClosure.path_close_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.path_close_pin

/-- info: 'Minerva.Order.ChipCappedClosure.path_endpoint_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.path_endpoint_pin

/-- info: 'Minerva.Order.ChipCappedClosure.par_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.par_pin

/-- info: 'Minerva.Order.ChipCappedClosure.chipLang' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.chipLang

/-- info: 'Minerva.Order.ChipCappedClosure.cappedRunDecidable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.cappedRunDecidable

/-- info: 'Minerva.Order.ChipCappedClosure.vec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.vec

/-- info: 'Minerva.Order.ChipCappedClosure.pathT' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.pathT

/-- info: 'Minerva.Order.ChipCappedClosure.pathOut' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.pathOut

/-- info: 'Minerva.Order.ChipCappedClosure.pathStart' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.pathStart

/-- info: 'Minerva.Order.ChipCappedClosure.parT' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.parT

/-- info: 'Minerva.Order.ChipCappedClosure.parOut' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.parOut

/-- info: 'Minerva.Order.ChipCappedClosure.parStart' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Order.ChipCappedClosure.parStart
