import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card

/-!
# Lead layouts: at most four points route every pair

## The question

Points `u` of a finite linearly ordered index set carry coordinates `x u` and `y u` in a
linearly ordered abelian group `K`, with sum `s u = x u + y u`. The ordered pair `(u, v)` is
routable (`Routable`) when `x` does not fall from `u` to `v` or no point has its `x` strictly
between, the same for `y`, and `s` does not rise or no point has its `s` strictly between.
How many distinct points can have every forward pair `u < v` routable? How many when `x`, `y`
and `s` are each injective?

## What the module owns

* `Routable x y u v`, the predicate above. The witness ranges over all points, earlier or
  later than both ends.
* `card_le_four` (L1): distinct points indexed by `Fin n` with every forward pair routable
  number at most four.
* `card_le_two` (L2): if `x`, `y` and `s` are each injective, they number at most two.
* `four_attained` (L3): four is attained over `ℤ` by `(0, 0)`, `(-4, -4)`, `(-4, 0)`,
  `(0, -4)` in this order.
* `routable_layers` (L4): `m` layers of `B` points, point `r` of layer `l` at
  `(-2 B l, B l + r)`; every pair from layer `l` to layer `l + 1` is routable among all the
  points.

Private steps. `Skip t u v`: the coordinate `t` does not fall from `u` to `v`, or no point has
its `t` strictly between. A routable pair skips in `x`, `y` and `-s` (`skip_x`, `skip_y`,
`skip_neg_sum`). `exists_fall`: of two distinct points, one of three coordinates with sum zero
strictly falls. `two_values` (two-value lemma): if `t` falls from the least point `a` to the
greatest point `b` and every forward pair skips in `t`, every point has `t` equal to `t a` or
`t b`. `class_card_le_two` (class bound): if `g + h = -t`, every forward pair skips in `g` and
in `h`, and `t` and `g` together determine a point, then each level set of `t` has at most two
points. `card_le_four_core` combines the two over any finite linear order of points.

## Proof

Write `f₁ = x`, `f₂ = y`, `f₃ = -s`, so `f₁ + f₂ + f₃ = 0`; each clause of `Routable` says that
a falling `fᵢ` skips every value of every point. For two distinct points the three changes sum
to zero and are not all zero, so some `fᵢ` strictly falls. Apply this to the first point `a`
and the last point `b`. A point `w` with `fᵢ w` strictly between is a witness against
`(a, b)`; if `fᵢ w > fᵢ a`, the pair `(w, b)` falls over the value `fᵢ a`; if `fᵢ w < fᵢ b`,
the pair `(a, w)` falls over `fᵢ b`. So `fᵢ` takes two values. On a level set of `fᵢ` the
other two coordinates `g` and `h` have constant sum, so they order its points oppositely.
Three points with `g p < g q < g r` are impossible: if `p` comes before `r`, then `h` falls
from `p` to `r` over `h q`; if `r` comes first, then `g` falls from `r` to `p` over `g q`. So
`n ≤ 2 + 2`. For L2 the falling coordinate is injective, so its two values belong to the first
and the last point only, and a third point cannot exist. L3 is decided over `Fin 4` and `ℤ`.
For L4, `x` falls from `-2 B l` to `-2 B (l + 1)` and no multiple of `2 B` lies strictly
between; `y` rises since `r < B`; `s` does not rise since `r' < B`.

## Non-claims

The module states nothing about lock programs, threads, crossings or connectors; it is a
statement about finite point sets. The premise `hinj` of `card_le_four` cannot be dropped:
copies of one point make every pair routable for every `n`. That instance is not pinned.
Routability survives deleting points, so the routable pairs contain no five-clique; the Turán
counts that follow, the bound `3 (n - 1)` without repeated coordinates, and the reading of L4
as layered reachability are paper statements of the session note, not theorems here. L4 is
stated for consecutive layers only.

## Citations

The statements arose from our three-thread lock problem on 14 November 2026: routability is
the one-way crossing rule for connector legs. L1 and L2 are Theorem L1 and Corollary L2 of the
 report, 14 November 2026, and the two-level lemma of the Closeout section of the session
note `2026-11-14-fable-three-lock-threads-and-exclusion-mazes.adoc`, two independent paper
proofs. The finite check is `docs/miscellany/2026-11-14-q449-closeout-layout.lean`. L4 is the
layered construction of the same Closeout section.
-/

namespace Minerva.Experiments.Deadlock.LeadLayout

variable {K : Type*} [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K] {ι : Type*}

/-- The pair `(u, v)` is routable: the first coordinate does not fall from `u` to `v`, or no
point has a first coordinate strictly between; the same for the second coordinate; and the sum
does not rise, or no point has a sum strictly between. -/
def Routable (x y : ι → K) (u v : ι) : Prop :=
  (x u ≤ x v ∨ ∀ w, ¬(x v < x w ∧ x w < x u)) ∧
  (y u ≤ y v ∨ ∀ w, ¬(y v < y w ∧ y w < y u)) ∧
  (x v + y v ≤ x u + y u ∨ ∀ w, ¬(x u + y u < x w + y w ∧ x w + y w < x v + y v))

/-! ## One coordinate at a time -/

/-- The coordinate `t` does not fall from `u` to `v`, or no point has its `t` strictly
between: a falling coordinate skips no value. -/
private def Skip (t : ι → K) (u v : ι) : Prop :=
  t u ≤ t v ∨ ∀ w, ¬(t v < t w ∧ t w < t u)

omit [IsOrderedAddMonoid K] in
/-- A routable pair skips in the first coordinate. -/
private lemma skip_x {x y : ι → K} {u v : ι} (h : Routable x y u v) : Skip x u v := h.1

omit [IsOrderedAddMonoid K] in
/-- A routable pair skips in the second coordinate. -/
private lemma skip_y {x y : ι → K} {u v : ι} (h : Routable x y u v) : Skip y u v := h.2.1

/-- A routable pair skips in the negated sum. -/
private lemma skip_neg_sum {x y : ι → K} {u v : ι} (h : Routable x y u v) :
    Skip (fun w => -(x w + y w)) u v := by
  rcases h.2.2 with h | h
  · exact Or.inl (neg_le_neg h)
  · exact Or.inr fun w hw => h w ⟨neg_lt_neg_iff.mp hw.2, neg_lt_neg_iff.mp hw.1⟩

/-- Equal sums with a strictly larger first summand have a strictly smaller second one. -/
private lemma lt_of_add_eq_add {a b a' b' : K} (h : a + b = a' + b') (ha : a < a') :
    b' < b := by
  by_contra hb
  exact (add_lt_add_of_lt_of_le ha (not_lt.mp hb)).ne h

/-- Three coordinates with sum zero: from `u` to `v` one of them strictly falls, unless `u`
and `v` agree in the first two. -/
private lemma exists_fall {a b c : ι → K} (hsum : ∀ w, a w + b w + c w = 0) {u v : ι}
    (hne : a u = a v → b u = b v → False) : a v < a u ∨ b v < b u ∨ c v < c u := by
  by_contra hcon
  simp only [not_or, not_lt] at hcon
  obtain ⟨ha, hb, hc⟩ := hcon
  have key : a u + b u + c u = a v + b v + c v := by rw [hsum, hsum]
  rcases ha.lt_or_eq with ha' | ha'
  · exact (add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le ha' hb) hc).ne key
  rcases hb.lt_or_eq with hb' | hb'
  · exact (add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt ha hb') hc).ne key
  exact hne ha' hb'

/-! ## The two-value lemma and the class bound -/

omit [AddCommGroup K] [IsOrderedAddMonoid K] in
/-- Two-value lemma. If every forward pair skips in `t` and `t` falls from the least point `a`
to the greatest point `b`, then every point has `t` equal to `t a` or to `t b`. -/
private lemma two_values [LinearOrder ι] {t : ι → K} (ht : ∀ u v, u < v → Skip t u v)
    {a b : ι} (ha : ∀ w, a ≤ w) (hb : ∀ w, w ≤ b) (hfall : t b < t a) (w : ι) :
    t w = t a ∨ t w = t b := by
  have hab : a < b := lt_of_le_of_ne (ha b) (by rintro rfl; exact lt_irrefl _ hfall)
  have hAB := (ht a b hab).resolve_left (not_le.mpr hfall)
  rcases lt_trichotomy (t w) (t a) with h1 | h1 | h1
  · rcases lt_trichotomy (t w) (t b) with h2 | h2 | h2
    · have haw : a < w := lt_of_le_of_ne (ha w) (by rintro rfl; exact lt_irrefl _ h1)
      exact absurd ⟨h2, hfall⟩ ((ht a w haw).resolve_left (not_le.mpr h1) b)
    · exact Or.inr h2
    · exact absurd ⟨h2, h1⟩ (hAB w)
  · exact Or.inl h1
  · have hwb : w < b :=
      lt_of_le_of_ne (hb w) (by rintro rfl; exact lt_irrefl _ (hfall.trans h1))
    exact absurd ⟨hfall, h1⟩ ((ht w b hwb).resolve_left (not_le.mpr (hfall.trans h1)) a)

/-- Three points with a constant sum `g + h` cannot have `g` strictly increasing along
`p`, `q`, `r` when every forward pair skips in `g` and in `h`. -/
private lemma class_sorted [LinearOrder ι] {g h : ι → K} (hg : ∀ u v, u < v → Skip g u v)
    (hh : ∀ u v, u < v → Skip h u v) {c : K} {p q r : ι}
    (hp : g p + h p = c) (hq : g q + h q = c) (hr : g r + h r = c)
    (hpq : g p < g q) (hqr : g q < g r) : False := by
  have h1 : h q < h p := lt_of_add_eq_add (hp.trans hq.symm) hpq
  have h2 : h r < h q := lt_of_add_eq_add (hq.trans hr.symm) hqr
  have hne : p ≠ r := by rintro rfl; exact lt_irrefl _ (hpq.trans hqr)
  rcases hne.lt_or_gt with hpr | hrp
  · exact (hh p r hpr).elim (fun e => not_le.mpr (h2.trans h1) e) (fun e => e q ⟨h2, h1⟩)
  · exact (hg r p hrp).elim (fun e => not_le.mpr (hpq.trans hqr) e) (fun e => e q ⟨hpq, hqr⟩)

/-- Three points with a constant sum `g + h` cannot have pairwise distinct values of `g` when
every forward pair skips in `g` and in `h`. -/
private lemma class_three [LinearOrder ι] {g h : ι → K} (hg : ∀ u v, u < v → Skip g u v)
    (hh : ∀ u v, u < v → Skip h u v) {c : K} {p q r : ι}
    (hp : g p + h p = c) (hq : g q + h q = c) (hr : g r + h r = c)
    (hpq : g p ≠ g q) (hpr : g p ≠ g r) (hqr : g q ≠ g r) : False := by
  rcases hpq.lt_or_gt with h1 | h1 <;> rcases hpr.lt_or_gt with h2 | h2 <;>
    rcases hqr.lt_or_gt with h3 | h3 <;>
    first
    | exact class_sorted hg hh hp hq hr ‹_› ‹_›
    | exact class_sorted hg hh hp hr hq ‹_› ‹_›
    | exact class_sorted hg hh hq hp hr ‹_› ‹_›
    | exact class_sorted hg hh hq hr hp ‹_› ‹_›
    | exact class_sorted hg hh hr hp hq ‹_› ‹_›
    | exact class_sorted hg hh hr hq hp ‹_› ‹_›

/-- Class bound. If `g + h = -t`, every forward pair skips in `g` and in `h`, and `t` and `g`
together determine a point, then each level set of `t` has at most two points. -/
private lemma class_card_le_two [LinearOrder ι] [Fintype ι] {t g h : ι → K}
    (hcls : ∀ w, g w + h w = -t w) (hinj : ∀ u v, t u = t v → g u = g v → u = v)
    (hg : ∀ u v, u < v → Skip g u v) (hh : ∀ u v, u < v → Skip h u v) (A : K) :
    (Finset.univ.filter fun w => t w = A).card ≤ 2 := by
  by_contra hlt
  obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ := Finset.two_lt_card.mp (not_le.mp hlt)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq hr
  have hc : ∀ w, t w = A → g w + h w = -A := fun w hw => by rw [← hw]; exact hcls w
  exact class_three hg hh (hc p hp) (hc q hq) (hc r hr)
    (fun e => hpq (hinj p q (hp.trans hq.symm) e))
    (fun e => hpr (hinj p r (hp.trans hr.symm) e))
    (fun e => hqr (hinj q r (hq.trans hr.symm) e))

/-- Three coordinates with sum zero over a finite linear order of points, every forward pair
skipping in each, `t` and `g` determining a point, and `t` falling from the least point to the
greatest: at most four points. -/
private lemma card_le_four_core [LinearOrder ι] [Fintype ι] {t g h : ι → K}
    (hsum : ∀ w, t w + g w + h w = 0) (hinj : ∀ u v, t u = t v → g u = g v → u = v)
    (ht : ∀ u v, u < v → Skip t u v) (hg : ∀ u v, u < v → Skip g u v)
    (hh : ∀ u v, u < v → Skip h u v) {a b : ι} (ha : ∀ w, a ≤ w) (hb : ∀ w, w ≤ b)
    (hfall : t b < t a) : Fintype.card ι ≤ 4 := by
  have hcls : ∀ w, g w + h w = -t w := fun w =>
    eq_neg_of_add_eq_zero_right ((add_assoc _ _ _).symm.trans (hsum w))
  let A := Finset.univ.filter fun w => t w = t a
  let B := Finset.univ.filter fun w => t w = t b
  calc Fintype.card ι = (Finset.univ : Finset ι).card := Finset.card_univ.symm
    _ ≤ (A ∪ B).card := Finset.card_le_card fun w _ => by
      simp [A, B, two_values ht ha hb hfall w]
    _ ≤ A.card + B.card := Finset.card_union_le A B
    _ ≤ 2 + 2 := Nat.add_le_add (class_card_le_two hcls hinj hg hh _)
        (class_card_le_two hcls hinj hg hh _)

/-! ## The targets -/

/-- L1. Distinct points in which every forward pair is routable number at most four. -/
theorem card_le_four {n : ℕ} (x y : Fin n → K)
    (hinj : ∀ u v, x u = x v → y u = y v → u = v)
    (h : ∀ u v, u < v → Routable x y u v) : n ≤ 4 := by
  by_contra hn
  have hn : 4 < n := not_le.mp hn
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨n - 1, by omega⟩
  have ha : ∀ w, a ≤ w := fun w => by rw [Fin.le_def]; simp [a]
  have hb : ∀ w, w ≤ b := fun w => by rw [Fin.le_def]; simp [b]; omega
  have hab : a ≠ b := by intro e; rw [Fin.ext_iff] at e; simp [a, b] at e; omega
  let c : Fin n → K := fun w => -(x w + y w)
  have hx : ∀ u v, u < v → Skip x u v := fun u v huv => skip_x (h u v huv)
  have hy : ∀ u v, u < v → Skip y u v := fun u v huv => skip_y (h u v huv)
  have hc : ∀ u v, u < v → Skip c u v := fun u v huv => skip_neg_sum (h u v huv)
  have hcxy : ∀ u v, c u = c v → x u = x v → y u = y v := fun u v e1 e2 => by
    have e : x u + y u = x v + y v := neg_inj.mp e1
    rw [e2] at e
    exact add_left_cancel e
  have hsum : ∀ w, x w + y w + c w = 0 := fun w => add_neg_cancel _
  have hcard : Fintype.card (Fin n) ≤ 4 := by
    rcases exists_fall hsum (fun e1 e2 => hab (hinj a b e1 e2)) with hf | hf | hf
    · exact card_le_four_core hsum hinj hx hy hc ha hb hf
    · exact card_le_four_core (t := y) (g := x) (h := c)
        (fun w => by rw [add_comm (y w)]; exact hsum w) (fun u v e1 e2 => hinj u v e2 e1)
        hy hx hc ha hb hf
    · exact card_le_four_core (t := c) (g := x) (h := y)
        (fun w => by rw [add_assoc, add_comm]; exact hsum w)
        (fun u v e1 e2 => hinj u v e2 (hcxy u v e1 e2)) hc hx hy ha hb hf
  rw [Fintype.card_fin] at hcard
  omega

omit [AddCommGroup K] [IsOrderedAddMonoid K] in
/-- An injective coordinate that falls from the least point to the greatest, with every
forward pair skipping in it: every point is one of the two ends. -/
private lemma eq_ends_of_injective [LinearOrder ι] {t : ι → K} (hinj : Function.Injective t)
    (ht : ∀ u v, u < v → Skip t u v) {a b : ι} (ha : ∀ w, a ≤ w) (hb : ∀ w, w ≤ b)
    (hfall : t b < t a) (w : ι) : w = a ∨ w = b :=
  (two_values ht ha hb hfall w).imp (fun e => hinj e) (fun e => hinj e)

/-- L2. If the two coordinates and the sum are each injective, at most two. -/
theorem card_le_two {n : ℕ} (x y : Fin n → K)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hs : Function.Injective fun w => x w + y w)
    (h : ∀ u v, u < v → Routable x y u v) : n ≤ 2 := by
  by_contra hn
  have hn : 2 < n := not_le.mp hn
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨n - 1, by omega⟩
  let m : Fin n := ⟨1, by omega⟩
  have ha : ∀ w, a ≤ w := fun w => by rw [Fin.le_def]; simp [a]
  have hb : ∀ w, w ≤ b := fun w => by rw [Fin.le_def]; simp [b]; omega
  have hab : a ≠ b := by intro e; rw [Fin.ext_iff] at e; simp [a, b] at e; omega
  have hm : ¬(m = a ∨ m = b) := by
    simp [m, a, b, Fin.ext_iff]
    omega
  let c : Fin n → K := fun w => -(x w + y w)
  have hc : Function.Injective c := fun u v e => hs (neg_inj.mp e)
  have hsum : ∀ w, x w + y w + c w = 0 := fun w => add_neg_cancel _
  rcases exists_fall hsum (fun e _ => hab (hx e)) with hf | hf | hf
  · exact hm (eq_ends_of_injective hx (fun u v huv => skip_x (h u v huv)) ha hb hf m)
  · exact hm (eq_ends_of_injective hy (fun u v huv => skip_y (h u v huv)) ha hb hf m)
  · exact hm (eq_ends_of_injective hc (fun u v huv => skip_neg_sum (h u v huv)) ha hb hf m)

/-- L3. Four is attained: `(0, 0)`, `(-4, -4)`, `(-4, 0)`, `(0, -4)`. -/
theorem four_attained :
    ∃ x y : Fin 4 → ℤ, (∀ u v, x u = x v → y u = y v → u = v) ∧
      ∀ u v, u < v → Routable x y u v := by
  refine ⟨![0, -4, -4, 0], ![0, -4, 0, -4], ?_, ?_⟩
  · decide
  · unfold Routable
    decide

/-- L4. Layers on vertical lines: with `B` points per layer at `(-2 B l, B l + r)`, every pair
from one layer to the next is routable among all the points. -/
theorem routable_layers (B : ℕ) (m : ℕ) (l : Fin m) (hl : (l : ℕ) + 1 < m) (r r' : Fin B) :
    Routable (ι := Fin m × Fin B) (fun p => -(2 * (B : ℤ) * (p.1 : ℕ)))
      (fun p => (B : ℤ) * (p.1 : ℕ) + (p.2 : ℕ)) (l, r) (⟨(l : ℕ) + 1, hl⟩, r') := by
  have hr : ((r : ℕ) : ℤ) < B := by exact_mod_cast r.isLt
  have hr' : ((r' : ℕ) : ℤ) < B := by exact_mod_cast r'.isLt
  refine ⟨Or.inr ?_, Or.inl ?_, Or.inl ?_⟩
  · rintro ⟨⟨k, hk⟩, j⟩ ⟨h1, h2⟩
    simp only at h1 h2
    push_cast at h1 h2
    rcases le_or_gt k l with hkl | hkl
    · have : 2 * (B : ℤ) * k ≤ 2 * B * l :=
        Int.mul_le_mul_of_nonneg_left (by exact_mod_cast hkl) (by omega)
      omega
    · have : 2 * (B : ℤ) * ((l : ℕ) + 1) ≤ 2 * B * k :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
  · simp only
    push_cast
    simp only [Int.mul_add, Int.mul_one]
    omega
  · simp only
    push_cast
    simp only [Int.mul_add, Int.mul_one]
    omega

end Minerva.Experiments.Deadlock.LeadLayout

/-- info: 'Minerva.Experiments.Deadlock.LeadLayout.card_le_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.Deadlock.LeadLayout.card_le_four

/-- info: 'Minerva.Experiments.Deadlock.LeadLayout.card_le_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.Deadlock.LeadLayout.card_le_two

/-- info: 'Minerva.Experiments.Deadlock.LeadLayout.four_attained' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.Deadlock.LeadLayout.four_attained

/-- info: 'Minerva.Experiments.Deadlock.LeadLayout.routable_layers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.Deadlock.LeadLayout.routable_layers
