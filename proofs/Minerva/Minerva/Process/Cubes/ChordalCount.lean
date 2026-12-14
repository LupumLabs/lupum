import Minerva.Process.Cubes.Chordal
import Minerva.Process.Cubes.Transpose
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.IntervalCases

/-! # Vector systems: chordal pair graphs and the count at the source

Under the top-filling axiom (`CubeAxiom`) with every pair graph chordal (`Chordal`), for any finite
type of threads: if a first step cancels and two first steps start a square at every shift, then
`J2Local_of_start_chordal`, the source form class by class (`J2Local`), and
`J2_of_start_chordal`, the count recursion at the source (`J2`). Cancellation and start squares
are hypotheses here; `ChordalStep` proves them.

By `J2_of_local` of `StartCount` it is enough to show, for each class, that the nonempty legal
start cubes that begin it have alternating sum one. Let `V` be the first letters of the class.

* The start cubes that begin the class are the cliques of the pair graph inside `V`
  (`begins_iff_pairs`). A clique is a legal start cube by the top-filling axiom, by induction on
  the size of a face (`legal_up_of_pairs`); it begins the class by induction on its size, seen
  from one of its letters, with a square and cancellation for each other letter
  (`beginsWith_of_pairs`).
* `V` is connected in the pair graph: along a flip path the first letter stays, or moves over a
  legal square (`first_walk`).
* A finite nonempty connected graph in which every cycle of length at least four has a chord has
  clique Euler characteristic one (`euler_chordal`). Induction on the number of vertices: remove
  a vertex `v` farthest from a root, so that the rest stays connected (`exists_gConn_erase`).
  The cliques through `v` are the cones over the cliques of its neighbourhood
  (`cliqueSum_insert`), and the neighbourhood is connected (`gConn_nbhd`): a shortest path
  between two of its parts has no chord and no inner vertex next to `v`, so with `v` it closes a
  chordless cycle of length at least four.

In print, the local hypothesis is 1-Leray future links (cited); the 1-Leray clique complexes are
those of chordal graphs: Margolis, Saliola and Steinberg, Journal of the European Mathematical
Society 17 (2015), Prop. 4.8, pp. 3057-3058. -/

namespace Minerva.Process.Cubes

open Relation

/-! ## Cliques of a chordal graph -/

section Graph

variable {α : Type*} (adj : α → α → Prop)

/-- The pairwise adjacent sets. -/
def GClique (A : Finset α) : Prop := ∀ a ∈ A, ∀ b ∈ A, a ≠ b → adj a b

/-- A step inside `W`. -/
def GStep (W : Finset α) (a b : α) : Prop := a ∈ W ∧ b ∈ W ∧ adj a b

/-- `W` is connected. -/
def GConn (W : Finset α) : Prop := ∀ x ∈ W, ∀ y ∈ W, ReflTransGen (GStep adj W) x y

/-- A path of length `m` inside `W`, with vertices `p 0, ..., p m`. -/
def GPath (W : Finset α) (p : ℕ → α) (m : ℕ) : Prop :=
  (∀ k ≤ m, p k ∈ W) ∧ ∀ k < m, adj (p k) (p (k + 1))

open Classical in
/-- The alternating count of the cliques of `V`, the empty one included. -/
noncomputable def cliqueSum (V : Finset α) : ℤ :=
  ∑ A ∈ V.powerset, if GClique adj A then (-1) ^ A.card else 0

variable {adj}

theorem gPath_trunc {W : Finset α} {p : ℕ → α} {m k : ℕ} (hp : GPath adj W p m) (hk : k ≤ m) :
    GPath adj W p k :=
  ⟨fun i hi => hp.1 i (hi.trans hk), fun i hi => hp.2 i (lt_of_lt_of_le hi hk)⟩

theorem gPath_drop {W : Finset α} {p : ℕ → α} {m k : ℕ} (hp : GPath adj W p m) (hk : k ≤ m) :
    GPath adj W (fun i => p (i + k)) (m - k) := by
  refine ⟨fun i hi => hp.1 _ (by omega), fun i hi => ?_⟩
  show adj (p (i + k)) (p (i + 1 + k))
  rw [show i + 1 + k = i + k + 1 by omega]
  exact hp.2 _ (by omega)

/-- Cutting `d` steps after `p i`: the new path goes from `p i` to `p (i + 1 + d)`. -/
theorem gPath_shortcut {W : Finset α} {p : ℕ → α} {m i d : ℕ} (hp : GPath adj W p m)
    (hid : i + d ≤ m) (h1 : i + d < m → adj (p i) (p (i + 1 + d)))
    (h2 : i + d = m → p i = p m) :
    ∃ q, GPath adj W q (m - d) ∧ q 0 = p 0 ∧ q (m - d) = p m := by
  refine ⟨fun k => if k ≤ i then p k else p (k + d), ⟨fun k hk => ?_, fun k hk => ?_⟩, ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact hp.1 k (by omega)
    · exact hp.1 _ (by omega)
  · dsimp only
    by_cases hki : k + 1 ≤ i
    · rw [if_pos (by omega), if_pos hki]
      exact hp.2 k (by omega)
    · by_cases hk' : k = i
      · rw [if_pos (by omega), if_neg hki, hk']
        exact h1 (by omega)
      · rw [if_neg (by omega), if_neg hki, show k + 1 + d = k + d + 1 by omega]
        exact hp.2 _ (by omega)
  · simp
  · dsimp only
    split_ifs with h
    · rw [show m - d = i by omega]
      exact h2 (by omega)
    · rw [show m - d + d = m by omega]

theorem rtg_of_gPath {W : Finset α} {p : ℕ → α} :
    ∀ {m : ℕ}, GPath adj W p m → ReflTransGen (GStep adj W) (p 0) (p m)
  | 0, _ => ReflTransGen.refl
  | m + 1, hp => (rtg_of_gPath (gPath_trunc hp (Nat.le_succ m))).tail
      ⟨hp.1 m (by omega), hp.1 (m + 1) le_rfl, hp.2 m (by omega)⟩

theorem gPath_of_rtg {W : Finset α} {x y : α} (hx : x ∈ W) (h : ReflTransGen (GStep adj W) x y) :
    ∃ m p, GPath adj W p m ∧ p 0 = x ∧ p m = y := by
  induction h with
  | refl => exact ⟨0, fun _ => x, ⟨fun _ _ => hx, fun _ h => absurd h (Nat.not_lt_zero _)⟩, rfl, rfl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨m, p, hp, h0, hm⟩ := ih
    refine ⟨m + 1, fun k => if k ≤ m then p k else c, ⟨fun k hk => ?_, fun k hk => ?_⟩, ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact hp.1 k ‹_›
      · exact hbc.2.1
    · dsimp only
      by_cases h : k + 1 ≤ m
      · rw [if_pos (by omega), if_pos h]
        exact hp.2 k (by omega)
      · rw [if_pos (by omega), if_neg h, show k = m by omega, hm]
        exact hbc.2.2
    · simp [h0]
    · simp

theorem gStep_symm (symm : ∀ a b, adj a b → adj b a) {W : Finset α} {a b : α}
    (h : GStep adj W a b) : GStep adj W b a :=
  ⟨h.2.1, h.1, symm _ _ h.2.2⟩

theorem rtg_gStep_symm (symm : ∀ a b, adj a b → adj b a) {W : Finset α} {a b : α}
    (h : ReflTransGen (GStep adj W) a b) : ReflTransGen (GStep adj W) b a := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hbc ih => exact ReflTransGen.head (gStep_symm symm hbc) ih

/-- A connected graph on two vertices or more keeps connected without a vertex farthest from a
root. -/
theorem exists_gConn_erase [DecidableEq α] (symm : ∀ a b, adj a b → adj b a) {V : Finset α} (hc : GConn adj V)
    (h2 : 1 < V.card) : ∃ v ∈ V, GConn adj (V.erase v) := by
  classical
  obtain ⟨r, hr⟩ : V.Nonempty := Finset.card_pos.mp (by omega)
  have hex : ∀ x, ∃ m, x ∈ V → ∃ p, GPath adj V p m ∧ p 0 = r ∧ p m = x := by
    intro x
    by_cases hx : x ∈ V
    · obtain ⟨m, p, hp⟩ := gPath_of_rtg hr (hc r hr x hx)
      exact ⟨m, fun _ => ⟨p, hp⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  obtain ⟨d, hd, hmin⟩ : ∃ d : α → ℕ, (∀ x ∈ V, ∃ p, GPath adj V p (d x) ∧ p 0 = r ∧ p (d x) = x) ∧
      ∀ x k p, GPath adj V p k → p 0 = r → p k = x → d x ≤ k :=
    ⟨fun x => Nat.find (hex x), fun x hx => Nat.find_spec (hex x) hx,
      fun x k p hp h0 hk => Nat.find_min' (hex x) fun _ => ⟨p, hp, h0, hk⟩⟩
  obtain ⟨v, hv, hmax⟩ := V.exists_max_image d ⟨r, hr⟩
  have hreach : ∀ x ∈ V.erase v, ReflTransGen (GStep adj (V.erase v)) r x := by
    intro x hx
    obtain ⟨hxv, hxV⟩ := Finset.mem_erase.mp hx
    obtain ⟨p, hp, h0, hpx⟩ := hd x hxV
    have hne : ∀ k ≤ d x, p k ≠ v := by
      intro k hk hpk
      have h1 := hmin v k p (gPath_trunc hp hk) h0 hpk
      have h2 := hmax x hxV
      have hkx : k = d x := by omega
      exact hxv (by rw [← hpx, ← hkx, hpk])
    have hp' : GPath adj (V.erase v) p (d x) :=
      ⟨fun k hk => Finset.mem_erase.mpr ⟨hne k hk, hp.1 k hk⟩, hp.2⟩
    have := rtg_of_gPath hp'
    rwa [h0, hpx] at this
  have hrv : r ≠ v := by
    intro hrv
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2
    have hr0 : d r = 0 := Nat.le_zero.mp (hmin r 0 (fun _ => r)
      ⟨fun _ _ => hr, fun _ h => absurd h (Nat.not_lt_zero _)⟩ rfl rfl)
    have key : ∀ x ∈ V, x = r := by
      intro x hx
      have hx0 : d x = 0 := by
        have := hmax x hx
        rw [← hrv, hr0] at this
        omega
      obtain ⟨p, -, hp0, hpx⟩ := hd x hx
      rw [hx0] at hpx
      rw [← hpx, hp0]
    exact hab ((key a ha).trans (key b hb).symm)
  refine ⟨v, hv, fun x hx y hy => ?_⟩
  have hr' : r ∈ V.erase v := Finset.mem_erase.mpr ⟨hrv, hr⟩
  exact (rtg_gStep_symm symm (hreach x hx)).trans (hreach y hy)

theorem fin_val_add_one_four {n : ℕ} (i : Fin (n + 4)) :
    ((i + 1 : Fin (n + 4)) : ℕ) = if (i : ℕ) = n + 3 then 0 else (i : ℕ) + 1 := by
  rw [Fin.val_add_one]
  by_cases h : (i : ℕ) = n + 3
  · rw [if_pos (Fin.ext h), if_pos h]
  · rw [if_neg (fun e => h (by rw [e]; rfl)), if_neg h]

/-- In a chordal graph, the neighbourhood of a vertex outside a connected set `W`, inside `W`, is
connected. -/
theorem gConn_nbhd (symm : ∀ a b, adj a b → adj b a)
    (chordal : ∀ (n : ℕ) (c : Fin (n + 4) → α), Function.Injective c →
      (∀ i, adj (c i) (c (i + 1))) →
      ∃ i j : Fin (n + 4), j ≠ i ∧ j ≠ i + 1 ∧ i ≠ j + 1 ∧ adj (c i) (c j))
    {W N : Finset α} {v : α} (hv : v ∉ W) (hW : GConn adj W)
    (hN : ∀ x, x ∈ N ↔ x ∈ W ∧ adj v x) : GConn adj N := by
  have main : ∀ m p, GPath adj W p m → p 0 ∈ N → p m ∈ N →
      ReflTransGen (GStep adj N) (p 0) (p m) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    intro p hp h0 hm
    by_cases hshort : ∃ m' < m, ∃ q, GPath adj W q m' ∧ q 0 = p 0 ∧ q m' = p m
    · obtain ⟨m', hm', q, hq, hq0, hqm⟩ := hshort
      have := ih m' hm' q hq (hq0 ▸ h0) (hqm ▸ hm)
      rwa [hq0, hqm] at this
    by_cases hint : ∃ k, 0 < k ∧ k < m ∧ p k ∈ N
    · obtain ⟨k, hk0, hkm, hk⟩ := hint
      have h1 := ih k hkm p (gPath_trunc hp hkm.le) h0 hk
      have h2 := ih (m - k) (by omega) (fun i => p (i + k)) (gPath_drop hp hkm.le)
        (by simpa using hk) (by simpa [Nat.sub_add_cancel hkm.le] using hm)
      simp only [zero_add, Nat.sub_add_cancel hkm.le] at h2
      exact h1.trans h2
    push Not at hshort hint
    rcases m with _ | _ | n
    · exact ReflTransGen.refl
    · exact ReflTransGen.single ⟨h0, hm, hp.2 0 (by omega)⟩
    exfalso
    have hpW : ∀ k ≤ n + 2, p k ∈ W := hp.1
    have hpv : ∀ k ≤ n + 2, p k ≠ v := fun k hk e => hv (e ▸ hpW k hk)
    have hv0 : adj v (p 0) := ((hN _).mp h0).2
    have hvm : adj v (p (n + 2)) := ((hN _).mp hm).2
    have hinner : ∀ k, 0 < k → k < n + 2 → ¬ adj v (p k) :=
      fun k hk0 hkm ha => hint k hk0 hkm ((hN _).mpr ⟨hpW k (by omega), ha⟩)
    have hdist : ∀ i j, i < j → j ≤ n + 2 → p i ≠ p j := by
      intro i j hij hjm he
      obtain ⟨q, hq, hq0, hqm⟩ := gPath_shortcut hp (i := i) (d := j - i) (by omega)
        (fun h => by
          rw [show i + 1 + (j - i) = j + 1 by omega, he]
          exact hp.2 j (by omega))
        (fun h => by rw [he, show j = n + 2 by omega])
      exact hshort _ (by omega) q hq hq0 hqm
    have hchord : ∀ i j, i + 2 ≤ j → j ≤ n + 2 → ¬ adj (p i) (p j) := by
      intro i j hij hjm ha
      obtain ⟨q, hq, hq0, hqm⟩ := gPath_shortcut hp (i := i) (d := j - i - 1) (by omega)
        (fun _ => by rw [show i + 1 + (j - i - 1) = j by omega]; exact ha)
        (fun h => absurd h (by omega))
      exact hshort _ (by omega) q hq hq0 hqm
    obtain ⟨c, hc⟩ : ∃ c : Fin (n + 4) → α,
        ∀ i, c i = if (i : ℕ) = 0 then v else p ((i : ℕ) - 1) := ⟨_, fun _ => rfl⟩
    have hinj : Function.Injective c := by
      intro i j hij
      rw [hc, hc] at hij
      apply Fin.ext
      have hi := i.isLt
      have hj := j.isLt
      by_cases hi0 : (i : ℕ) = 0 <;> by_cases hj0 : (j : ℕ) = 0
      · omega
      · rw [if_pos hi0, if_neg hj0] at hij
        exact absurd hij.symm (hpv _ (by omega))
      · rw [if_neg hi0, if_pos hj0] at hij
        exact absurd hij (hpv _ (by omega))
      · rw [if_neg hi0, if_neg hj0] at hij
        by_contra hne
        rcases Nat.lt_or_gt_of_ne (show (i : ℕ) - 1 ≠ (j : ℕ) - 1 by omega) with h | h
        · exact hdist _ _ h (by omega) hij
        · exact hdist _ _ h (by omega) hij.symm
    have hstep : ∀ i, adj (c i) (c (i + 1)) := by
      intro i
      have hi := i.isLt
      rw [hc, hc, fin_val_add_one_four]
      by_cases h3 : (i : ℕ) = n + 3
      · rw [if_pos h3, if_pos rfl, if_neg (show ¬ (i : ℕ) = 0 by omega),
          show (i : ℕ) - 1 = n + 2 by omega]
        exact symm _ _ hvm
      · rw [if_neg h3, if_neg (show ¬ (i : ℕ) + 1 = 0 by omega), Nat.add_sub_cancel]
        by_cases hi0 : (i : ℕ) = 0
        · rw [if_pos hi0, hi0]
          exact hv0
        · rw [if_neg hi0]
          have := hp.2 ((i : ℕ) - 1) (by omega)
          rwa [show (i : ℕ) - 1 + 1 = (i : ℕ) by omega] at this
    obtain ⟨i, j, hji, hji1, hij1, hadj⟩ := chordal n c hinj hstep
    have hi := i.isLt
    have hj := j.isLt
    have hji' : (j : ℕ) ≠ i := fun e => hji (Fin.ext e)
    have hA : ((i : ℕ) = n + 3 ∧ (j : ℕ) ≠ 0) ∨ ((i : ℕ) ≠ n + 3 ∧ (j : ℕ) ≠ i + 1) := by
      have e : (j : ℕ) ≠ ((i + 1 : Fin (n + 4)) : ℕ) := fun e => hji1 (Fin.ext e)
      rw [fin_val_add_one_four] at e
      by_cases h3 : (i : ℕ) = n + 3
      · rw [if_pos h3] at e
        exact Or.inl ⟨h3, e⟩
      · rw [if_neg h3] at e
        exact Or.inr ⟨h3, e⟩
    have hB : ((j : ℕ) = n + 3 ∧ (i : ℕ) ≠ 0) ∨ ((j : ℕ) ≠ n + 3 ∧ (i : ℕ) ≠ j + 1) := by
      have e : (i : ℕ) ≠ ((j + 1 : Fin (n + 4)) : ℕ) := fun e => hij1 (Fin.ext e)
      rw [fin_val_add_one_four] at e
      by_cases h3 : (j : ℕ) = n + 3
      · rw [if_pos h3] at e
        exact Or.inl ⟨h3, e⟩
      · rw [if_neg h3] at e
        exact Or.inr ⟨h3, e⟩
    rw [hc, hc] at hadj
    by_cases hi0 : (i : ℕ) = 0
    · rw [if_pos hi0, if_neg (show ¬ (j : ℕ) = 0 by omega)] at hadj
      exact hinner ((j : ℕ) - 1) (by omega) (by omega) hadj
    · rw [if_neg hi0] at hadj
      by_cases hj0 : (j : ℕ) = 0
      · rw [if_pos hj0] at hadj
        exact hinner ((i : ℕ) - 1) (by omega) (by omega) (symm _ _ hadj)
      · rw [if_neg hj0] at hadj
        rcases (show (i : ℕ) - 1 + 2 ≤ (j : ℕ) - 1 ∨ (j : ℕ) - 1 + 2 ≤ (i : ℕ) - 1 by omega)
          with h | h
        · exact hchord _ _ h (by omega) hadj
        · exact hchord _ _ h (by omega) (symm _ _ hadj)
  intro x hx y hy
  have hxW := ((hN x).mp hx).1
  obtain ⟨m, p, hp, h0, hm⟩ := gPath_of_rtg hxW (hW x hxW y ((hN y).mp hy).1)
  have := main m p hp (h0 ▸ hx) (hm ▸ hy)
  rwa [h0, hm] at this

theorem gClique_insert [DecidableEq α] (symm : ∀ a b, adj a b → adj b a) {v : α} {t : Finset α} (hv : v ∉ t) :
    GClique adj (insert v t) ↔ GClique adj t ∧ ∀ x ∈ t, adj v x := by
  constructor
  · intro h
    exact ⟨fun a ha b hb hab =>
        h a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hab,
      fun x hx => h v (Finset.mem_insert_self v t) x (Finset.mem_insert_of_mem hx)
        fun e => hv (e ▸ hx)⟩
  · rintro ⟨h, hx⟩ a ha b hb hab
    rw [Finset.mem_insert] at ha hb
    rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
    · exact absurd rfl hab
    · exact hx b hb'
    · exact symm _ _ (hx a ha')
    · exact h a ha' b hb' hab

/-- The cliques through a new vertex are the cones over the cliques of its neighbourhood. -/
theorem cliqueSum_insert [DecidableEq α] (symm : ∀ a b, adj a b → adj b a) {v : α} {W N : Finset α}
    (hv : v ∉ W) (hN : ∀ x, x ∈ N ↔ x ∈ W ∧ adj v x) :
    cliqueSum adj (insert v W) = cliqueSum adj W - cliqueSum adj N := by
  have hNW : N ⊆ W := fun x hx => ((hN x).mp hx).1
  unfold cliqueSum
  rw [Finset.sum_powerset_insert hv, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine (Finset.sum_subset (Finset.powerset_mono.mpr hNW) ?_).symm.trans ?_
  · intro t ht htN
    have htW := Finset.mem_powerset.mp ht
    have hvt : v ∉ t := fun h => hv (htW h)
    obtain ⟨x, hxt, hxN⟩ := Finset.not_subset.mp (fun h => htN (Finset.mem_powerset.mpr h))
    rw [if_neg]
    intro hc
    exact hxN ((hN x).mpr ⟨htW hxt, ((gClique_insert symm hvt).mp hc).2 x hxt⟩)
  · refine Finset.sum_congr rfl fun t ht => ?_
    have htN := Finset.mem_powerset.mp ht
    have hvt : v ∉ t := fun h => hv (hNW (htN h))
    rw [Finset.card_insert_of_notMem hvt, pow_succ]
    by_cases hc : GClique adj t
    · rw [if_pos ((gClique_insert symm hvt).mpr ⟨hc, fun x hx => ((hN x).mp (htN hx)).2⟩),
        if_pos hc]
      ring
    · rw [if_neg (fun h => hc ((gClique_insert symm hvt).mp h).1), if_neg hc, neg_zero]

/-- A connected chordal graph: the cliques, the empty one included, cancel. -/
theorem cliqueSum_eq_zero [DecidableEq α] (symm : ∀ a b, adj a b → adj b a) (irrefl : ∀ a, ¬ adj a a)
    (chordal : ∀ (n : ℕ) (c : Fin (n + 4) → α), Function.Injective c →
      (∀ i, adj (c i) (c (i + 1))) →
      ∃ i j : Fin (n + 4), j ≠ i ∧ j ≠ i + 1 ∧ i ≠ j + 1 ∧ adj (c i) (c j))
    (V : Finset α) : V.Nonempty → GConn adj V → cliqueSum adj V = 0 := by
  induction V using Finset.strongInduction with
  | H V ih =>
  intro hne hc
  classical
  by_cases h1 : V.card = 1
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    have hcl : ∀ A : Finset α, A ⊆ {a} → GClique adj A := by
      intro A hA x hx y hy hxy
      exact absurd ((Finset.mem_singleton.mp (hA hx)).trans
        (Finset.mem_singleton.mp (hA hy)).symm) hxy
    unfold cliqueSum
    have hp : ({a} : Finset α).powerset = {∅, {a}} := by
      ext A
      simp [Finset.subset_singleton_iff]
    rw [hp, Finset.sum_pair (by simp), if_pos (hcl _ (Finset.empty_subset _)),
      if_pos (hcl _ subset_rfl)]
    simp
  · have h2 : 1 < V.card := by have := hne.card_pos; omega
    obtain ⟨v, hv, hcv⟩ := exists_gConn_erase symm hc h2
    have hvW : v ∉ V.erase v := Finset.notMem_erase v V
    have hN : ∀ x, x ∈ (V.erase v).filter (adj v) ↔ x ∈ V.erase v ∧ adj v x :=
      fun x => Finset.mem_filter
    have hWne : (V.erase v).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hv]
      omega
    have hNne : ((V.erase v).filter (adj v)).Nonempty := by
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h2
      obtain ⟨w, hw, hwv⟩ : ∃ w ∈ V, w ≠ v := by
        by_cases hxv : x = v
        · exact ⟨y, hy, fun e => hxy (hxv.trans e.symm)⟩
        · exact ⟨x, hx, hxv⟩
      rcases ReflTransGen.cases_head (hc v hv w hw) with e | ⟨z, hz, -⟩
      · exact absurd e.symm hwv
      · exact ⟨z, (hN z).mpr ⟨Finset.mem_erase.mpr
          ⟨fun e => irrefl v (e ▸ hz.2.2), hz.2.1⟩, hz.2.2⟩⟩
    have hcN := gConn_nbhd symm chordal hvW hcv hN
    have e := cliqueSum_insert symm hvW hN
    rw [Finset.insert_erase hv] at e
    rw [e, ih _ (Finset.erase_ssubset hv) hWne hcv,
      ih _ ((Finset.filter_subset _ _).trans_ssubset (Finset.erase_ssubset hv)) hNne hcN,
      sub_zero]

open Classical in
/-- A finite nonempty connected graph in which every cycle of length at least four has a chord:
the nonempty cliques have alternating sum one. -/
theorem euler_chordal [DecidableEq α] (symm : ∀ a b, adj a b → adj b a) (irrefl : ∀ a, ¬ adj a a)
    (chordal : ∀ (n : ℕ) (c : Fin (n + 4) → α), Function.Injective c →
      (∀ i, adj (c i) (c (i + 1))) →
      ∃ i j : Fin (n + 4), j ≠ i ∧ j ≠ i + 1 ∧ i ≠ j + 1 ∧ adj (c i) (c j))
    {V : Finset α} (hne : V.Nonempty) (hc : GConn adj V) :
    ∑ A ∈ V.powerset.filter (fun A => A.Nonempty ∧ GClique adj A),
      (-1 : ℤ) ^ (A.card + 1) = 1 := by
  have h0 := cliqueSum_eq_zero symm irrefl chordal V hne hc
  unfold cliqueSum at h0
  rw [Finset.sum_filter]
  have e : ∀ A ∈ V.powerset,
      (if A.Nonempty ∧ GClique adj A then (-1 : ℤ) ^ (A.card + 1) else 0) =
        (if A = ∅ then 1 else 0) - (if GClique adj A then (-1 : ℤ) ^ A.card else 0) := by
    intro A _
    by_cases hA : A = ∅
    · subst hA
      have : GClique adj (∅ : Finset α) := fun a ha => absurd ha (Finset.notMem_empty a)
      simp [this]
    · have hA' : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA
      by_cases hcl : GClique adj A
      · simp [hA, hA', hcl, pow_succ]
      · simp [hA, hcl]
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, h0, Finset.sum_ite_eq']
  simp

end Graph

/-! ## The start cubes that begin a class are the cliques of its first letters -/

section Systems

variable {Θ : Type*} [DecidableEq Θ] {S : VSys Θ}

theorem up_up_zero_eq {B C D : Finset Θ} (hB : ∀ m, m ∈ B ↔ m ∈ C ∨ m ∈ D)
    (hD : ∀ m ∈ D, m ∉ C) : up (up 0 C) D = up 0 B := by
  funext m
  simp only [up, Pi.zero_apply]
  by_cases hmD : m ∈ D
  · rw [if_pos hmD, if_neg (hD m hmD), if_pos ((hB m).mpr (Or.inr hmD))]
  · by_cases hmC : m ∈ C
    · rw [if_neg hmD, if_pos hmC, if_pos ((hB m).mpr (Or.inl hmC))]
    · rw [if_neg hmD, if_neg hmC, if_neg fun h => ((hB m).mp h).elim hmC hmD]

/-- The top-filling axiom fills every face of a set of letters with legal pairs. -/
theorem legal_up_of_pairs (cube : CubeAxiom S) {A : Finset Θ} (h0 : S.legal (up 0 ∅))
    (h1 : ∀ a ∈ A, S.legal (vec [a])) (h2 : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → S.legal (vec [a, b])) :
    ∀ n, ∀ B ⊆ A, B.card = n → S.legal (up 0 B) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro B hB hn
  rcases Nat.lt_or_ge n 3 with hn3 | hn3
  · interval_cases n
    · rw [Finset.card_eq_zero.mp hn]
      exact h0
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hn
      rw [up_zero_eq_vec (List.nodup_singleton a) (by simp)]
      exact h1 a (hB (Finset.mem_singleton_self a))
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hn
      rw [up_zero_pair hab]
      exact h2 a (hB (by simp)) b (hB (by simp)) hab
  · obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ := Finset.two_lt_card.mp (by omega : 2 < B.card)
    have hC : ∀ m, m ∈ ((B.erase i).erase j).erase k ↔ m ∈ B ∧ m ≠ i ∧ m ≠ j ∧ m ≠ k := by
      intro m
      simp only [Finset.mem_erase]
      tauto
    have facet : ∀ x ∈ B, S.legal (up 0 (B.erase x)) := fun x hx =>
      ih _ (by rw [Finset.card_erase_of_mem hx]; omega) _ ((Finset.erase_subset x B).trans hB) rfl
    have f1 : up (up 0 (((B.erase i).erase j).erase k)) {i, j} = up 0 (B.erase k) :=
      up_up_zero_eq (fun m => by
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, hC]
        grind) (fun m hm => by
        simp only [Finset.mem_insert, Finset.mem_singleton, hC] at hm ⊢
        grind)
    have f2 : up (up 0 (((B.erase i).erase j).erase k)) {i, k} = up 0 (B.erase j) :=
      up_up_zero_eq (fun m => by
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, hC]
        grind) (fun m hm => by
        simp only [Finset.mem_insert, Finset.mem_singleton, hC] at hm ⊢
        grind)
    have f3 : up (up 0 (((B.erase i).erase j).erase k)) {j, k} = up 0 (B.erase i) :=
      up_up_zero_eq (fun m => by
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, hC]
        grind) (fun m hm => by
        simp only [Finset.mem_insert, Finset.mem_singleton, hC] at hm ⊢
        grind)
    have f4 : up (up 0 (((B.erase i).erase j).erase k)) {i, j, k} = up 0 B :=
      up_up_zero_eq (fun m => by
        simp only [Finset.mem_insert, Finset.mem_singleton, hC]
        grind) (fun m hm => by
        simp only [Finset.mem_insert, Finset.mem_singleton, hC] at hm ⊢
        grind)
    rw [← f4]
    exact cube _ i j k hij hjk hik (by rw [f1]; exact facet k hk) (by rw [f2]; exact facet j hj)
      (by rw [f3]; exact facet i hi)

/-- A set of letters with legal letters and legal pairs is a legal start cube. -/
theorem startCube_of_pairs (cube : CubeAxiom S) {A : Finset Θ} (h0 : S.legal (up 0 ∅))
    (h1 : ∀ a ∈ A, S.legal (vec [a])) (h2 : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → S.legal (vec [a, b])) :
    StartCube S A :=
  fun B hB => legal_up_of_pairs cube h0 h1 h2 _ B hB rfl

/-- First letters of a class with legal pairs begin the class together: seen from one of them,
each other one is a first letter (a square, then cancellation), and the pairs stay legal (the
top-filling axiom). -/
theorem beginsWith_of_pairs : ∀ (n : ℕ) (S : VSys Θ), CubeAxiom S →
    (∀ x, LeftCancel (S.shift x)) → (∀ x, StartsSquare (S.shift x)) →
    ∀ (A : Finset Θ), A.card = n → ∀ r, IsRun S r →
    (∀ a ∈ A, ∃ y, Flips S r (a :: y)) → (∀ a ∈ A, ∀ b ∈ A, a ≠ b → S.legal (vec [a, b])) →
    BeginsWith S r A
  | 0, _, _, _, _, A, hA, r, _, _, _ =>
    ⟨[], r, List.nodup_nil, by rw [Finset.card_eq_zero.mp hA]; rfl, ReflTransGen.refl⟩
  | n + 1, S, cube, cancel, square, A, hA, r, hr, hfirst, hpair => by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    have sq : StartsSquare S := by simpa only [shift_zero_self] using square 0
    have canc : LeftCancel S := by simpa only [shift_zero_self] using cancel 0
    obtain ⟨u, hu⟩ := hfirst a ha
    have hru : IsRun S (a :: u) := flips_isRun hr hu
    have ha1 : IsRun S [a] := isRun_of_prefix hru (by simp)
    obtain ⟨l, y, hl, hlA, hf⟩ := beginsWith_of_pairs n (S.shift (vec [a]))
      (cubeAxiom_shift S cube _) (fun x => by rw [shift_shift]; exact cancel _)
      (fun x => by rw [shift_shift]; exact square _) (A.erase a)
      (by rw [Finset.card_erase_of_mem ha, hA, Nat.add_sub_cancel]) u (isRun_shift_of_cons hru)
      (fun b hb => by
        obtain ⟨hba, hbA⟩ := Finset.mem_erase.mp hb
        obtain ⟨y, hy⟩ := first_square sq hr (Ne.symm hba) ⟨u, hu⟩ (hfirst b hbA)
          (hpair a ha b hbA (Ne.symm hba))
        exact ⟨y, canc a u (b :: y) ((flips_symm hu).trans hy)⟩)
      (fun b hb c hc hbc => by
        obtain ⟨hba, hbA⟩ := Finset.mem_erase.mp hb
        obtain ⟨hca, hcA⟩ := Finset.mem_erase.mp hc
        exact shift_legal_triple.mpr (legal_triple cube (Ne.symm hba) hbc (Ne.symm hca)
          (hpair a ha b hbA (Ne.symm hba)) (hpair a ha c hcA (Ne.symm hca)) (hpair b hbA c hcA hbc)))
    have hal : a ∉ l := fun h => by
      have : a ∈ l.toFinset := List.mem_toFinset.mpr h
      rw [hlA] at this
      exact Finset.notMem_erase a A this
    refine ⟨a :: l, y, List.nodup_cons.mpr ⟨hal, hl⟩, ?_,
      hu.trans (flips_append_left (z := [a]) ha1 hf)⟩
    rw [List.toFinset_cons, hlA, Finset.insert_erase ha]

/-- The legal start cubes that begin a class are the sets of its first letters with legal pairs. -/
theorem begins_iff_pairs (cube : CubeAxiom S) (cancel : ∀ x, LeftCancel (S.shift x))
    (square : ∀ x, StartsSquare (S.shift x)) {r : List Θ} (hr : IsRun S r) (A : Finset Θ) :
    StartCube S A ∧ BeginsWith S r A ↔
      (∀ a ∈ A, ∃ y, Flips S r (a :: y)) ∧ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → S.legal (vec [a, b]) := by
  constructor
  · intro h
    refine ⟨fun a ha => (begins_single_iff hr).mp
      (begins_mono hr h (Finset.singleton_subset_iff.mpr ha)), fun a ha b hb hab => ?_⟩
    rw [← up_zero_pair hab]
    exact h.1 _ (Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩)
  · rintro ⟨h1, h2⟩
    exact ⟨startCube_of_pairs cube (legal_up_empty hr)
        (fun a ha => legal_single_of_first hr (h1 a ha)) h2,
      beginsWith_of_pairs _ S cube cancel square A rfl r hr h1 h2⟩

theorem flip_ne_nil {x y : List Θ} (h : Flip S x y) : x ≠ [] := by
  cases h
  simp

/-- Along a flip path the first letter stays, or moves to an adjacent first letter. -/
theorem first_walk {r : List Θ} {V : Finset Θ} (hV : ∀ a, a ∈ V ↔ ∃ y, Flips S r (a :: y))
    {a : Θ} {u w : List Θ} (hu : Flips S r (a :: u)) (h : Flips S (a :: u) w) :
    ∀ c z, w = c :: z → ReflTransGen (GStep (PairAdj S) V) a c := by
  induction h with
  | refl =>
    intro c z e
    obtain ⟨rfl, -⟩ := List.cons.inj e
    exact ReflTransGen.refl
  | @tail w1 w2 h12 hf ih =>
    intro c z e
    subst e
    cases w1 with
    | nil => exact absurd rfl (flip_ne_nil hf)
    | cons d z1 =>
      have hd := ih d z1 rfl
      rcases flip_cons_cases hf with ⟨b, y, rfl, e2, hdb, h1, h2⟩ | ⟨x', e2, -⟩
      · obtain ⟨rfl, rfl⟩ := List.cons.inj e2
        refine hd.tail ⟨(hV d).mpr ⟨c :: y, hu.trans h12⟩, (hV c).mpr ⟨d :: y, hu.trans
          (h12.tail hf)⟩, hdb, isRun_legal (isRun_of_prefix h1 (by simp)),
          isRun_legal (isRun_of_prefix h2 (by simp)), isRun_legal (isRun_of_prefix h1 (by simp))⟩
      · obtain ⟨rfl, -⟩ := List.cons.inj e2
        exact hd

/-- The first letters of a class are connected in the pair graph. -/
theorem gConn_first {r : List Θ} {V : Finset Θ} (hV : ∀ a, a ∈ V ↔ ∃ y, Flips S r (a :: y)) :
    GConn (PairAdj S) V := by
  intro a ha b hb
  obtain ⟨u, hu⟩ := (hV a).mp ha
  obtain ⟨v, hv⟩ := (hV b).mp hb
  exact first_walk hV hu ((flips_symm hu).trans hv) b v rfl

end Systems

/-! ## The count at the source -/

variable {Θ : Type*} [DecidableEq Θ]

/-- Cancellation and start squares at every shift, the top-filling axiom and chordal pair graphs
give the source form class by class. -/
theorem J2Local_of_start_chordal (S : VSys Θ) [Fintype Θ] (cube : CubeAxiom S)
    (ch : Chordal S) (cancel : ∀ x, LeftCancel (S.shift x))
    (square : ∀ x, StartsSquare (S.shift x)) : J2Local S := by
  classical
  intro r hr hne
  obtain ⟨a, y, rfl⟩ : ∃ a y, r = a :: y := by
    cases r with
    | nil => exact absurd rfl hne
    | cons a y => exact ⟨a, y, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : Finset Θ, ∀ b, b ∈ V ↔ ∃ z, Flips S (a :: y) (b :: z) :=
    ⟨Finset.univ.filter fun b => ∃ z, Flips S (a :: y) (b :: z), fun b => by simp⟩
  have h0 : S.legal 0 := by
    have := legal_up_empty hr
    rwa [up_empty] at this
  have hch : ChordalAt S := by
    have := ch 0 h0
    rwa [shift_zero_self] at this
  have hsymm : ∀ b c, PairAdj S b c → PairAdj S c b := fun b c ⟨h1, h2, h3, h4⟩ =>
    ⟨Ne.symm h1, h3, h2, legal_of_vec_eq h4 (vec_perm (List.Perm.swap c b []))⟩
  have hirr : ∀ b, ¬ PairAdj S b b := fun b h => h.1 rfl
  have key := euler_chordal hsymm hirr hch ⟨a, (hV a).mpr ⟨y, ReflTransGen.refl⟩⟩ (gConn_first hV)
  refine Eq.trans (Finset.sum_congr ?_ fun _ _ => rfl) key
  ext A
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset]
  rw [begins_iff_pairs cube cancel square hr]
  constructor
  · rintro ⟨hA, h1, h2⟩
    exact ⟨fun x hx => (hV x).mpr (h1 x hx), hA, fun x hx z hz hxz =>
      ⟨hxz, legal_single_of_first hr (h1 x hx), legal_single_of_first hr (h1 z hz),
        h2 x hx z hz hxz⟩⟩
  · rintro ⟨hAV, hA, hc⟩
    exact ⟨hA, fun x hx => (hV x).mp (hAV hx), fun x hx z hz hxz => (hc x hx z hz hxz).2.2.2⟩

/-- Cancellation and start squares at every shift, the top-filling axiom and chordal pair graphs
give the source recursion. -/
theorem J2_of_start_chordal (S : VSys Θ) [Fintype Θ] (cube : CubeAxiom S)
    (ch : Chordal S) (cancel : ∀ x, LeftCancel (S.shift x))
    (square : ∀ x, StartsSquare (S.shift x)) : J2 S := by
  classical
  refine J2_of_local cancel fun r hr hne => ?_
  rw [local_sum_eq]
  exact J2Local_of_start_chordal S cube ch cancel square r hr hne

end Minerva.Process.Cubes

/-- info: 'Minerva.Process.Cubes.gPath_trunc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.gPath_trunc

/-- info: 'Minerva.Process.Cubes.gPath_drop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.gPath_drop

/-- info: 'Minerva.Process.Cubes.gPath_shortcut' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.gPath_shortcut

/-- info: 'Minerva.Process.Cubes.rtg_of_gPath' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.rtg_of_gPath

/-- info: 'Minerva.Process.Cubes.gPath_of_rtg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.gPath_of_rtg

/-- info: 'Minerva.Process.Cubes.gStep_symm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.gStep_symm

/-- info: 'Minerva.Process.Cubes.rtg_gStep_symm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.rtg_gStep_symm

/-- info: 'Minerva.Process.Cubes.exists_gConn_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.exists_gConn_erase

/-- info: 'Minerva.Process.Cubes.fin_val_add_one_four' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.fin_val_add_one_four

/-- info: 'Minerva.Process.Cubes.gConn_nbhd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.gConn_nbhd

/-- info: 'Minerva.Process.Cubes.gClique_insert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.gClique_insert

/-- info: 'Minerva.Process.Cubes.cliqueSum_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.cliqueSum_insert

/-- info: 'Minerva.Process.Cubes.cliqueSum_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.cliqueSum_eq_zero

/-- info: 'Minerva.Process.Cubes.euler_chordal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.euler_chordal

/-- info: 'Minerva.Process.Cubes.up_up_zero_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.up_up_zero_eq

/-- info: 'Minerva.Process.Cubes.legal_up_of_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.legal_up_of_pairs

/-- info: 'Minerva.Process.Cubes.startCube_of_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.startCube_of_pairs

/-- info: 'Minerva.Process.Cubes.beginsWith_of_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.beginsWith_of_pairs

/-- info: 'Minerva.Process.Cubes.begins_iff_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.begins_iff_pairs

/-- info: 'Minerva.Process.Cubes.flip_ne_nil' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.flip_ne_nil

/-- info: 'Minerva.Process.Cubes.first_walk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.first_walk

/-- info: 'Minerva.Process.Cubes.gConn_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.gConn_first

/-- info: 'Minerva.Process.Cubes.J2Local_of_start_chordal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.J2Local_of_start_chordal

/-- info: 'Minerva.Process.Cubes.J2_of_start_chordal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.J2_of_start_chordal
