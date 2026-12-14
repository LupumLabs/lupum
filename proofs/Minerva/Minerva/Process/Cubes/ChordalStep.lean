import Minerva.Process.Cubes.Chordal

/-! # Vector systems: with chordal pair graphs a first step cancels and starts a square

Under the top-filling axiom (`CubeAxiom`) with every pair graph chordal (`Chordal`), for any
number of threads: `leftCancel_of_chordal`, a first step cancels (`LeftCancel`);
`startsSquare_of_chordal`, two first steps of a class over a legal `e a + e b` start a square of
it (`StartsSquare`). Also `chordal_shift`, chordality is seen from every vector, and
`chordal_of_card_le_three`, with at most three threads every pair graph is chordal.

As in `FirstStep`, a flip path from the run `a :: u` is read by its first letters. A *linked
walk* (`Linked`) records the first letters met so far, listed from the last back to `a`, with the
tail at which the last letter was entered: each change of first letter is a flip of the first two
steps over a pair of the pair graph, and between two changes the tails are joined seen from the
first letter. Every flip extends a linked walk. At the end of a walk, letters `p, q, p` shorten to
`p` by cancellation seen from `e q`, and letters `p, q, r` with `r`, `p` adjacent shorten to
`p, r` by a square seen from `e q`, once the axiom at the origin makes `e p + e q + e r` legal;
both use the statements at a shorter length (`shorten_back`, `shorten_square`). Shortening at the
end until no triple shortens gives a *reduced* walk (`Reduced`, `reduce_walk`).

In a chordal graph a reduced walk has no repeated letter and no chord (`walk_far`): a shortest
offending pair closes a cycle of at least four distinct letters without a chord. So a reduced walk
that returns to its first letter has one letter (`walk_closed_eq`: the first step cancels), and a
reduced walk whose ends are adjacent has two letters (`walk_closed_adj`: the square). -/

namespace Minerva.Process.Cubes

open Relation

variable {Θ : Type*} [DecidableEq Θ]

/-! ## Chordality seen from a vector; at most three threads -/

/-- Chordality is seen from every vector. -/
theorem chordal_shift (S : VSys Θ) (h : Chordal S) (x : Θ → ℕ) :
    Chordal (S.shift x) := by
  intro y hy
  rw [shift_shift]
  exact h (x + y) hy

/-- At most three threads: there is no cycle of four distinct letters. -/
theorem chordal_of_card_le_three (S : VSys Θ) [Fintype Θ] (h : Fintype.card Θ ≤ 3) :
    Chordal S := by
  intro x _ n c hc _
  have := Fintype.card_le_of_injective c hc
  simp only [Fintype.card_fin] at this
  omega

/-! ## Chordal graphs: a reduced walk does not close -/

section Graph

omit [DecidableEq Θ]

variable {R : Θ → Θ → Prop}

theorem fin_val_succ_lt {n : ℕ} (i : Fin (n + 4)) (h : (i : ℕ) + 1 < n + 4) :
    ((i + 1 : Fin (n + 4)) : ℕ) = (i : ℕ) + 1 := by
  rw [Fin.val_add_one, if_neg]
  intro e
  rw [e, Fin.val_last] at h
  omega

theorem fin_val_succ_last {n : ℕ} (i : Fin (n + 4)) (h : (i : ℕ) = n + 3) :
    ((i + 1 : Fin (n + 4)) : ℕ) = 0 := by
  rw [Fin.val_add_one, if_pos]
  ext
  rw [h, Fin.val_last]

/-- A cycle `c 0, ..., c (k - 1)` of at least four distinct letters in a chordal graph has a
chord: two letters adjacent in the graph and not consecutive on the cycle. -/
theorem chord_of_cycle (hsym : ∀ x y, R x y → R y x)
    (hch : ∀ (n : ℕ) (c : Fin (n + 4) → Θ), Function.Injective c →
      (∀ i : Fin (n + 4), R (c i) (c (i + 1))) →
        ∃ i j : Fin (n + 4), j ≠ i ∧ j ≠ i + 1 ∧ i ≠ j + 1 ∧ R (c i) (c j))
    (c : ℕ → Θ) (k : ℕ) (hk : 4 ≤ k) (hinj : ∀ s t, s < t → t < k → c s ≠ c t)
    (hadj : ∀ t, t + 1 < k → R (c t) (c (t + 1))) (hclose : R (c (k - 1)) (c 0)) :
    ∃ s t, s + 2 ≤ t ∧ t < k ∧ (0 < s ∨ t + 1 < k) ∧ R (c s) (c t) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 4 := ⟨k - 4, by omega⟩
  have hi : Function.Injective fun i : Fin (n + 4) => c i := by
    intro i j e
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact hinj _ _ h j.2 e
    · exact hinj _ _ h i.2 e.symm
  have ha : ∀ i : Fin (n + 4), R (c i) (c ((i + 1 : Fin (n + 4)) : ℕ)) := by
    intro i
    by_cases h : (i : ℕ) + 1 < n + 4
    · rw [fin_val_succ_lt i h]
      exact hadj _ h
    · have h' : (i : ℕ) = n + 3 := by omega
      rw [fin_val_succ_last i h', h']
      rw [show n + 4 - 1 = n + 3 by omega] at hclose
      exact hclose
  obtain ⟨i, j, hji, hj1, hi1, hR⟩ := hch n _ hi ha
  have hi2 := i.2
  have hj2 := j.2
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hji) with h | h
  · refine ⟨j, i, ?_, i.2, ?_, hsym _ _ hR⟩
    · by_contra h2
      exact hi1 (Fin.ext (by rw [fin_val_succ_lt j (by omega)]; omega))
    · by_contra h2
      exact hj1 (Fin.ext (by rw [fin_val_succ_last i (by omega)]; omega))
  · refine ⟨i, j, ?_, j.2, ?_, hR⟩
    · by_contra h2
      exact hj1 (Fin.ext (by rw [fin_val_succ_lt i (by omega)]; omega))
    · by_contra h2
      exact hi1 (Fin.ext (by rw [fin_val_succ_last j (by omega)]; omega))

/-- In a chordal graph, a walk `w 0, ..., w m` with consecutive letters adjacent and no letter
equal or adjacent to the letter two places on has no two letters at distance at least two that
are equal or adjacent. -/
theorem walk_far (hsym : ∀ x y, R x y → R y x) (hirr : ∀ x, ¬ R x x)
    (hch : ∀ (n : ℕ) (c : Fin (n + 4) → Θ), Function.Injective c →
      (∀ i : Fin (n + 4), R (c i) (c (i + 1))) →
        ∃ i j : Fin (n + 4), j ≠ i ∧ j ≠ i + 1 ∧ i ≠ j + 1 ∧ R (c i) (c j))
    (w : ℕ → Θ) (m : ℕ) (hadj : ∀ k, k < m → R (w k) (w (k + 1)))
    (hred : ∀ k, k + 2 ≤ m → w k ≠ w (k + 2) ∧ ¬ R (w k) (w (k + 2))) :
    ∀ d i, 2 ≤ d → i + d ≤ m → w i ≠ w (i + d) ∧ ¬ R (w i) (w (i + d)) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro i hd hm
  have good : ∀ s t, s + 2 ≤ t → t ≤ d → t - s < d →
      w (i + s) ≠ w (i + t) ∧ ¬ R (w (i + s)) (w (i + t)) := by
    intro s t h1 h2 h3
    have := ih (t - s) h3 (i + s) (by omega) (by omega)
    rwa [show i + s + (t - s) = i + t by omega] at this
  have step : ∀ t, i + t < m → R (w (i + t)) (w (i + (t + 1))) := fun t ht => by
    rw [← Nat.add_assoc]
    exact hadj _ ht
  have near : ∀ s, i + s < m → w (i + s) ≠ w (i + (s + 1)) := by
    intro s hs e
    have := step s hs
    rw [← e] at this
    exact hirr _ this
  have hne : w i ≠ w (i + d) := by
    intro heq
    by_cases h2 : d = 2
    · subst h2
      exact (hred i hm).1 heq
    by_cases h3 : d = 3
    · subst h3
      have := hadj (i + 2) (by omega)
      rw [show i + 2 + 1 = i + 3 by omega, ← heq] at this
      exact (hred i (by omega)).2 (hsym _ _ this)
    have hclose : R (w (i + (d - 1))) (w (i + 0)) := by
      have := hadj (i + (d - 1)) (by omega)
      rw [show i + (d - 1) + 1 = i + d by omega, ← heq] at this
      exact this
    obtain ⟨s, t, hst, ht, -, hR⟩ := chord_of_cycle hsym hch (fun t => w (i + t)) d (by omega)
      (fun s t hst htd => by
        by_cases h1 : t = s + 1
        · subst h1
          exact near s (by omega)
        · exact (good s t (by omega) (by omega) (by omega)).1)
      (fun t ht => step t (by omega)) hclose
    exact (good s t hst (by omega) (by omega)).2 hR
  refine ⟨hne, fun hR => ?_⟩
  by_cases h2 : d = 2
  · subst h2
    exact (hred i hm).2 hR
  have hclose : R (w (i + (d + 1 - 1))) (w (i + 0)) := by
    rw [show d + 1 - 1 = d by omega]
    exact hsym _ _ hR
  obtain ⟨s, t, hst, ht, hout, hR'⟩ := chord_of_cycle hsym hch (fun t => w (i + t)) (d + 1)
    (by omega)
    (fun s t hst htd => by
      by_cases h0 : s = 0 ∧ t = d
      · obtain ⟨rfl, rfl⟩ := h0
        exact hne
      · by_cases h1 : t = s + 1
        · subst h1
          exact near s (by omega)
        · exact (good s t (by omega) (by omega) (by omega)).1)
    (fun t ht => step t (by omega)) hclose
  exact (good s t hst (by omega) (by omega)).2 hR'

/-- In a chordal graph, a reduced walk that returns to its first letter has one letter. -/
theorem walk_closed_eq (hsym : ∀ x y, R x y → R y x) (hirr : ∀ x, ¬ R x x)
    (hch : ∀ (n : ℕ) (c : Fin (n + 4) → Θ), Function.Injective c →
      (∀ i : Fin (n + 4), R (c i) (c (i + 1))) →
        ∃ i j : Fin (n + 4), j ≠ i ∧ j ≠ i + 1 ∧ i ≠ j + 1 ∧ R (c i) (c j))
    (w : ℕ → Θ) (m : ℕ) (hadj : ∀ k, k < m → R (w k) (w (k + 1)))
    (hred : ∀ k, k + 2 ≤ m → w k ≠ w (k + 2) ∧ ¬ R (w k) (w (k + 2))) (h : w 0 = w m) :
    m = 0 := by
  by_contra hm0
  by_cases hm1 : m = 1
  · subst hm1
    have h1 : R (w 0) (w 1) := hadj 0 (by omega)
    rw [← h] at h1
    exact hirr _ h1
  · have := (walk_far hsym hirr hch w m hadj hred m 0 (by omega) (by omega)).1
    rw [Nat.zero_add] at this
    exact this h

/-- In a chordal graph, a reduced walk whose ends are adjacent has two letters. -/
theorem walk_closed_adj (hsym : ∀ x y, R x y → R y x) (hirr : ∀ x, ¬ R x x)
    (hch : ∀ (n : ℕ) (c : Fin (n + 4) → Θ), Function.Injective c →
      (∀ i : Fin (n + 4), R (c i) (c (i + 1))) →
        ∃ i j : Fin (n + 4), j ≠ i ∧ j ≠ i + 1 ∧ i ≠ j + 1 ∧ R (c i) (c j))
    (w : ℕ → Θ) (m : ℕ) (hadj : ∀ k, k < m → R (w k) (w (k + 1)))
    (hred : ∀ k, k + 2 ≤ m → w k ≠ w (k + 2) ∧ ¬ R (w k) (w (k + 2)))
    (h : R (w 0) (w m)) :
    m = 1 := by
  by_contra hm1
  by_cases hm0 : m = 0
  · subst hm0
    exact hirr _ h
  · have := (walk_far hsym hirr hch w m hadj hred m 0 (by omega) (by omega)).2
    rw [Nat.zero_add] at this
    exact this h

end Graph

/-! ## The pair graph -/

variable {S : VSys Θ}

theorem pairAdj_symm {a b : Θ} (h : PairAdj S a b) : PairAdj S b a :=
  ⟨Ne.symm h.1, h.2.2.1, h.2.1, legal_of_vec_eq h.2.2.2 (vec_perm (List.Perm.swap b a []))⟩

/-- A second step adjacent to the first is a run seen from it. -/
theorem isRun_shift_of_pairAdj {p q : Θ} (h : PairAdj S p q) :
    IsRun (S.shift (vec [p])) [q] := by
  intro z hz
  have e : [q].inits = [[], [q]] := rfl
  rw [e] at hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · show S.legal (vec [p] + vec [])
    rw [vec_nil, add_zero]
    exact h.2.1
  · show S.legal (vec [p] + vec [q])
    rw [← vec_cons]
    exact h.2.2.2

/-- The pair graph at the origin is chordal as soon as some run starts there. -/
theorem chordalAt_of_isRun (ch : Chordal S) {r : List Θ} (hr : IsRun S r) : ChordalAt S := by
  have h0 : S.legal 0 := by
    have := isRun_legal (isRun_of_prefix hr List.nil_prefix)
    rwa [vec_nil] at this
  have := ch 0 h0
  rwa [shift_zero_self] at this

/-! ## Linked walks of first letters -/

/-- A linked walk of first letters from `(a, u)`, listed from the last letter back to `a`, with
the tail at which the last letter was entered. A step from `p` entered at `e` to `q`: `e` is
joined to `q :: y` seen from `e p`, over the pair `p q` of the pair graph; `q` is entered at
`p :: y`. -/
inductive Linked (S : VSys Θ) (a : Θ) (u : List Θ) : List Θ → List Θ → Prop
  | start : Linked S a u [a] u
  | step {p : Θ} {rest e : List Θ} (q : Θ) (y : List Θ) : Linked S a u (p :: rest) e →
      Flips (S.shift (vec [p])) e (q :: y) → PairAdj S p q →
        Linked S a u (q :: p :: rest) (p :: y)

variable {a : Θ} {u : List Θ}

theorem linked_cons_cons {q p : Θ} {rest e : List Θ} (h : Linked S a u (q :: p :: rest) e) :
    ∃ e₀ y, Linked S a u (p :: rest) e₀ ∧ Flips (S.shift (vec [p])) e₀ (q :: y) ∧
      PairAdj S p q ∧ e = p :: y := by
  cases h with
  | step q y hl hf hp => exact ⟨_, y, hl, hf, hp, rfl⟩

theorem linked_single {d : Θ} {e : List Θ} (h : Linked S a u [d] e) : d = a ∧ e = u := by
  cases h with
  | start => exact ⟨rfl, rfl⟩

/-- Every entry tail has the length of `u`. -/
theorem linked_length {L e : List Θ} (h : Linked S a u L e) : e.length = u.length := by
  induction h with
  | start => rfl
  | step q y _ hf _ ih =>
    have := (perm_of_vec (flips_vec hf)).length_eq
    simp only [List.length_cons] at this ⊢
    omega

/-- The last letter followed by its entry tail is a run. -/
theorem linked_isRun (hu : IsRun S (a :: u)) {L e : List Θ} (h : Linked S a u L e) :
    ∀ d L', L = d :: L' → IsRun S (d :: e) := by
  induction h with
  | start =>
    intro d L' hL
    obtain ⟨rfl, rfl⟩ := List.cons.inj hL
    exact hu
  | @step p rest e q y _ hf hp ih =>
    intro d L' hL
    obtain ⟨rfl, rfl⟩ := List.cons.inj hL
    have hpe := ih p rest rfl
    have h1 : IsRun S [p] := isRun_of_prefix hpe (by simp)
    have h2 : IsRun S (p :: q :: y) := flips_isRun hpe (flips_append_left (z := [p]) h1 hf)
    exact isRun_swap (u := []) h2 hp.2.2.1

/-- Consecutive letters of a linked walk are adjacent. -/
theorem linked_adj {L e : List Θ} (h : Linked S a u L e) (x : Θ) :
    ∀ k, k + 1 < L.length → PairAdj S (L.getD k x) (L.getD (k + 1) x) := by
  induction h with
  | start =>
    intro k hk
    simp at hk
  | step q y _ _ hp ih =>
    intro k hk
    rcases k with _ | k
    · exact pairAdj_symm hp
    · simp only [List.getD_cons_succ]
      exact ih k (by simp only [List.length_cons] at hk ⊢; omega)

/-- A linked walk ends (in the listing: starts) at `a`. -/
theorem linked_last {L e : List Θ} (h : Linked S a u L e) (x : Θ) :
    L.getD (L.length - 1) x = a := by
  induction h with
  | start => rfl
  | step q y _ _ _ ih =>
    simp only [List.length_cons, Nat.add_sub_cancel, List.getD_cons_succ] at ih ⊢
    exact ih

/-! ## Reduced walks -/

/-- No three consecutive letters `r, q, p` with `r = p` or `r`, `p` adjacent. -/
def Reduced (S : VSys Θ) : List Θ → Prop
  | r :: q :: p :: rest => (r ≠ p ∧ ¬ PairAdj S r p) ∧ Reduced S (q :: p :: rest)
  | _ => True

theorem reduced_cons_cons_cons {r q p : Θ} {rest : List Θ} :
    Reduced S (r :: q :: p :: rest) ↔
      (r ≠ p ∧ ¬ PairAdj S r p) ∧ Reduced S (q :: p :: rest) :=
  Iff.rfl

theorem reduced_nil : Reduced S [] := trivial

theorem reduced_single (x : Θ) : Reduced S [x] := trivial

theorem reduced_pair (x y : Θ) : Reduced S [x, y] := trivial

theorem reduced_tail {x : Θ} : ∀ {L : List Θ}, Reduced S (x :: L) → Reduced S L
  | [], _ => reduced_nil
  | [_], _ => reduced_single _
  | _ :: _ :: _, h => (reduced_cons_cons_cons.mp h).2

theorem reduced_get (x : Θ) (k : ℕ) : ∀ {L : List Θ}, Reduced S L → k + 2 < L.length →
    L.getD k x ≠ L.getD (k + 2) x ∧ ¬ PairAdj S (L.getD k x) (L.getD (k + 2) x) := by
  induction k with
  | zero =>
    intro L h hk
    rcases L with _ | ⟨r, _ | ⟨q, _ | ⟨p, rest⟩⟩⟩
    · simp at hk
    · simp at hk
    · simp at hk
    · exact (reduced_cons_cons_cons.mp h).1
  | succ k ih =>
    intro L h hk
    rcases L with _ | ⟨r, L⟩
    · simp at hk
    · have := ih (reduced_tail h) (by simp only [List.length_cons] at hk; omega)
      simp only [show k + 1 + 2 = (k + 2) + 1 by omega, List.getD_cons_succ]
      exact this

/-! ## Shortening at the end of a walk -/

/-- Letters `p, q, p` at the end shorten to `p`, by cancellation seen from `e q`. -/
theorem shorten_back
    (hc : ∀ (q p : Θ) (y y' : List Θ), y.length < u.length →
      Flips (S.shift (vec [q])) (p :: y) (p :: y') →
        Flips ((S.shift (vec [q])).shift (vec [p])) y y')
    {p q : Θ} {rest e : List Θ} (h : Linked S a u (p :: q :: p :: rest) e) :
    ∃ e', Linked S a u (p :: rest) e' ∧ Flips (S.shift (vec [p])) e' e := by
  obtain ⟨e₁, y', h₁, hf₁, -, rfl⟩ := linked_cons_cons h
  obtain ⟨e₀, y, h₀, hf₀, hpq, rfl⟩ := linked_cons_cons h₁
  have hy : y.length < u.length := by
    have := linked_length h₁
    simp only [List.length_cons] at this
    omega
  have hc' := hc q p y y' hy hf₁
  rw [shift_comm] at hc'
  exact ⟨e₀, h₀,
    hf₀.trans (flips_append_left (z := [q]) (isRun_shift_of_pairAdj hpq) hc')⟩

/-- Letters `p, q, r` at the end with `r`, `p` adjacent shorten to `p, r`, by a square seen from
`e q` over the cube `e p + e q + e r` at the origin. -/
theorem shorten_square (hS : CubeAxiom S) (hu : IsRun S (a :: u))
    (hs : ∀ (q p r : Θ) (y y' : List Θ), y.length < u.length → p ≠ r →
      Flips (S.shift (vec [q])) (p :: y) (r :: y') → (S.shift (vec [q])).legal (vec [p, r]) →
        ∃ z, Flips ((S.shift (vec [q])).shift (vec [p])) y (r :: z) ∧
          Flips ((S.shift (vec [q])).shift (vec [r])) y' (p :: z))
    {r q p : Θ} {rest e : List Θ} (h : Linked S a u (r :: q :: p :: rest) e) (hrp : r ≠ p)
    (hadj : PairAdj S r p) :
    ∃ e', Linked S a u (r :: p :: rest) e' ∧ Flips (S.shift (vec [r])) e' e := by
  obtain ⟨e₁, y', h₁, hf₁, hqr, rfl⟩ := linked_cons_cons h
  obtain ⟨e₀, y, h₀, hf₀, hpq, rfl⟩ := linked_cons_cons h₁
  have hy : y.length < u.length := by
    have := linked_length h₁
    simp only [List.length_cons] at this
    omega
  have hpr := pairAdj_symm hadj
  have hqp := pairAdj_symm hpq
  have hrq := pairAdj_symm hqr
  have hqpr : S.legal (vec [q, p, r]) :=
    legal_triple hS hqp.1 hpr.1 hqr.1 hqp.2.2.2 hqr.2.2.2 hpr.2.2.2
  obtain ⟨z, hz₁, hz₂⟩ := hs q p r y y' hy (Ne.symm hrp) hf₁ (shift_legal_triple.mpr hqpr)
  rw [shift_comm] at hz₁
  rw [shift_comm] at hz₂
  -- seen from `e p`: `e₀` is joined to `q :: y`, to `q :: r :: z`, and by a flip to `r :: q :: z`
  have hp0 : IsRun (S.shift (vec [p])) e₀ := isRun_shift_of_cons (linked_isRun hu h₀ p rest rfl)
  have hqy : IsRun (S.shift (vec [p])) (q :: y) := flips_isRun hp0 hf₀
  have l₁ := flips_append_left (z := [q]) (isRun_shift_of_pairAdj hpq) hz₁
  have r₁ : IsRun (S.shift (vec [p])) (q :: r :: z) := flips_isRun hqy l₁
  have r₂ : IsRun (S.shift (vec [p])) (r :: q :: z) :=
    isRun_swap (u := []) r₁ (shift_legal_pair.mpr hpr.2.2.2)
  have hstep : Flips (S.shift (vec [p])) e₀ (r :: q :: z) :=
    (hf₀.trans l₁).tail (Flip.mk [] z q r hqr.1 r₁ r₂)
  -- seen from `e r`: `q :: y'` is joined to `q :: p :: z`, and by a flip to `p :: q :: z`
  have hr0 : IsRun (S.shift (vec [r])) (q :: y') :=
    isRun_shift_of_cons (linked_isRun hu h r (q :: p :: rest) rfl)
  have l₂ := flips_append_left (z := [q]) (isRun_shift_of_pairAdj hrq) hz₂
  have s₁ : IsRun (S.shift (vec [r])) (q :: p :: z) := flips_isRun hr0 l₂
  have s₂ : IsRun (S.shift (vec [r])) (p :: q :: z) :=
    isRun_swap (u := []) s₁ (shift_legal_pair.mpr hadj.2.2.2)
  exact ⟨p :: q :: z, Linked.step r (q :: z) h₀ hstep hpr,
    flips_symm (l₂.tail (Flip.mk [] z q p hqp.1 s₁ s₂))⟩

/-- A linked walk whose letters before the last are reduced is replaced by a reduced linked walk
with the same last letter, entered at a joined tail. -/
theorem reduce_walk (hS : CubeAxiom S) (hu : IsRun S (a :: u))
    (hc : ∀ (q p : Θ) (y y' : List Θ), y.length < u.length →
      Flips (S.shift (vec [q])) (p :: y) (p :: y') →
        Flips ((S.shift (vec [q])).shift (vec [p])) y y')
    (hs : ∀ (q p r : Θ) (y y' : List Θ), y.length < u.length → p ≠ r →
      Flips (S.shift (vec [q])) (p :: y) (r :: y') → (S.shift (vec [q])).legal (vec [p, r]) →
        ∃ z, Flips ((S.shift (vec [q])).shift (vec [p])) y (r :: z) ∧
          Flips ((S.shift (vec [q])).shift (vec [r])) y' (p :: z))
    (N : ℕ) : ∀ (L : List Θ) (d : Θ) (e : List Θ), L.length ≤ N →
      Linked S a u (d :: L) e → Reduced S L →
        ∃ L' e', Linked S a u (d :: L') e' ∧ Reduced S (d :: L') ∧
          Flips (S.shift (vec [d])) e' e := by
  induction N with
  | zero =>
    intro L d e hN h _
    rcases L with _ | ⟨q, L⟩
    · exact ⟨[], e, h, reduced_single d, ReflTransGen.refl⟩
    · simp at hN
  | succ N ih =>
    intro L d e hN h hL
    rcases L with _ | ⟨q, _ | ⟨p, rest⟩⟩
    · exact ⟨[], e, h, reduced_single d, ReflTransGen.refl⟩
    · exact ⟨[q], e, h, reduced_pair d q, ReflTransGen.refl⟩
    · by_cases hb : d ≠ p ∧ ¬ PairAdj S d p
      · exact ⟨q :: p :: rest, e, h, reduced_cons_cons_cons.mpr ⟨hb, hL⟩,
          ReflTransGen.refl⟩
      · by_cases hdp : d = p
        · subst hdp
          obtain ⟨e', h', hf⟩ := shorten_back hc h
          exact ⟨rest, e', h', reduced_tail hL, hf⟩
        · have hadj : PairAdj S d p := by
            by_contra hn
            exact hb ⟨hdp, hn⟩
          obtain ⟨e₁, h₁, hf₁⟩ := shorten_square hS hu hs h hdp hadj
          obtain ⟨L', e', h', hL', hf'⟩ := ih (p :: rest) d e₁
            (by simp only [List.length_cons] at hN ⊢; omega) h₁ (reduced_tail hL)
          exact ⟨L', e', h', hL', hf'.trans hf₁⟩

/-! ## The two first-step statements -/

/-- At a target with first letter `a`, the reduced walk has one letter: the first step cancels. -/
theorem cancel_of_walk (ch : Chordal S) {v : List Θ}
    (H : IsRun S (a :: u) → ∀ w, Flips S (a :: u) w →
      ∃ d x L e, w = d :: x ∧ Linked S a u (d :: L) e ∧ Reduced S (d :: L) ∧
        Flips (S.shift (vec [d])) e x)
    (hf : Flips S (a :: u) (a :: v)) : Flips (S.shift (vec [a])) u v := by
  rcases flips_eq_or_isRun hf with e | hr
  · obtain rfl := (List.cons.inj e).2
    exact ReflTransGen.refl
  · obtain ⟨d, x, L, e, he, hL, hred, hex⟩ := H hr _ hf
    obtain ⟨rfl, rfl⟩ := List.cons.inj he
    have hlast := linked_last hL a
    simp only [List.length_cons, Nat.add_sub_cancel] at hlast
    have hm := walk_closed_eq (R := PairAdj S) (fun _ _ => pairAdj_symm) (fun _ h => h.1 rfl)
      (chordalAt_of_isRun ch hr) (fun k => (a :: L).getD k a) L.length
      (fun k hk => linked_adj hL a k (by simp only [List.length_cons]; omega))
      (fun k hk => reduced_get a k hred (by simp only [List.length_cons]; omega))
      (by
        show (a :: L).getD 0 a = (a :: L).getD L.length a
        rw [hlast, List.getD_cons_zero])
    rcases L with _ | ⟨q, L⟩
    · obtain ⟨-, rfl⟩ := linked_single hL
      exact hex
    · simp at hm

/-- At a target with first letter `b` over a legal `e a + e b`, the reduced walk has two letters:
a square. -/
theorem square_of_walk (ch : Chordal S) {b : Θ} {v : List Θ}
    (H : IsRun S (a :: u) → ∀ w, Flips S (a :: u) w →
      ∃ d x L e, w = d :: x ∧ Linked S a u (d :: L) e ∧ Reduced S (d :: L) ∧
        Flips (S.shift (vec [d])) e x)
    (hab : a ≠ b) (hf : Flips S (a :: u) (b :: v)) (hl : S.legal (vec [a, b])) :
    ∃ y, Flips (S.shift (vec [a])) u (b :: y) ∧ Flips (S.shift (vec [b])) v (a :: y) := by
  rcases flips_eq_or_isRun hf with e | hr
  · exact absurd (List.cons.inj e).1 hab
  · have hr' : IsRun S (b :: v) := flips_isRun hr hf
    have hba : PairAdj S b a := ⟨Ne.symm hab, isRun_legal (isRun_of_prefix hr' (by simp)),
      isRun_legal (isRun_of_prefix hr (by simp)),
      legal_of_vec_eq hl (vec_perm (List.Perm.swap b a []))⟩
    obtain ⟨d, x, L, e, he, hL, hred, hex⟩ := H hr _ hf
    obtain ⟨rfl, rfl⟩ := List.cons.inj he
    have hlast := linked_last hL b
    simp only [List.length_cons, Nat.add_sub_cancel] at hlast
    have hm := walk_closed_adj (R := PairAdj S) (fun _ _ => pairAdj_symm) (fun _ h => h.1 rfl)
      (chordalAt_of_isRun ch hr) (fun k => (b :: L).getD k b) L.length
      (fun k hk => linked_adj hL b k (by simp only [List.length_cons]; omega))
      (fun k hk => reduced_get b k hred (by simp only [List.length_cons]; omega))
      (by
        show PairAdj S ((b :: L).getD 0 b) ((b :: L).getD L.length b)
        rw [hlast, List.getD_cons_zero]
        exact hba)
    rcases L with _ | ⟨c, _ | ⟨c', L⟩⟩
    · simp at hm
    · have hc : c = a := hlast
      subst hc
      obtain ⟨e₀, y, h₀, hf₀, -, rfl⟩ := linked_cons_cons hL
      obtain ⟨-, rfl⟩ := linked_single h₀
      exact ⟨y, hf₀, flips_symm hex⟩
    · simp at hm

/-- The pair graph chordal at every vector, the axiom: every run of the class of the run
`a :: u` is some `d :: x`, reached by a reduced linked walk. -/
theorem walk_of_flips (n : ℕ) : ∀ (S : VSys Θ), CubeAxiom S → Chordal S → ∀ (a : Θ)
    (u : List Θ), u.length = n → IsRun S (a :: u) → ∀ w, Flips S (a :: u) w →
      ∃ d x L e, w = d :: x ∧ Linked S a u (d :: L) e ∧ Reduced S (d :: L) ∧
        Flips (S.shift (vec [d])) e x := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hS hch a u hn hu w hw
  -- the two consequences at shorter lengths, seen from a first step
  have hc : ∀ (q p : Θ) (y y' : List Θ), y.length < u.length →
      Flips (S.shift (vec [q])) (p :: y) (p :: y') →
        Flips ((S.shift (vec [q])).shift (vec [p])) y y' :=
    fun q p y y' hy hf => cancel_of_walk (chordal_shift S hch _)
      (ih y.length (by omega) _ (cubeAxiom_shift S hS _) (chordal_shift S hch _)
        p y rfl) hf
  have hs : ∀ (q p r : Θ) (y y' : List Θ), y.length < u.length → p ≠ r →
      Flips (S.shift (vec [q])) (p :: y) (r :: y') → (S.shift (vec [q])).legal (vec [p, r]) →
        ∃ z, Flips ((S.shift (vec [q])).shift (vec [p])) y (r :: z) ∧
          Flips ((S.shift (vec [q])).shift (vec [r])) y' (p :: z) :=
    fun q p r y y' hy hpr hf hl => square_of_walk (chordal_shift S hch _)
      (ih y.length (by omega) _ (cubeAxiom_shift S hS _) (chordal_shift S hch _)
        p y rfl) hpr hf hl
  induction hw with
  | refl => exact ⟨a, u, [], u, rfl, Linked.start, reduced_single a, ReflTransGen.refl⟩
  | @tail w w' _ hflip ihp =>
    obtain ⟨d, x, L, e, rfl, hL, hred, hex⟩ := ihp
    rcases flip_cons_cases hflip with ⟨b, z, rfl, rfl, hdb, h1, h2⟩ | ⟨x', rfl, hfx⟩
    · -- the first two steps are exchanged: the walk gains the letter `b`, then is reduced
      have hdb' : PairAdj S d b := ⟨hdb, isRun_legal (isRun_of_prefix h1 (by simp)),
        isRun_legal (isRun_of_prefix h2 (by simp)), isRun_legal (isRun_of_prefix h1 (by simp))⟩
      obtain ⟨L', e', hL', hred', hf'⟩ := reduce_walk hS hu hc hs _ (d :: L) b (d :: z) le_rfl
        (Linked.step b z hL hex hdb') hred
      exact ⟨b, d :: z, L', e', rfl, hL', hred', hf'⟩
    · -- a flip seen from the first step
      exact ⟨d, x', L, e, rfl, hL, hred, hex.tail hfx⟩

/-- Top-filling axiom and chordal pair graphs: a first step cancels. -/
theorem leftCancel_of_chordal (S : VSys Θ) (cube : CubeAxiom S) (ch : Chordal S) :
    LeftCancel S :=
  fun a u _ hf => cancel_of_walk ch (walk_of_flips u.length S cube ch a u rfl) hf

/-- Top-filling axiom and chordal pair graphs: two first steps over a legal vertex start a
square. -/
theorem startsSquare_of_chordal (S : VSys Θ) (cube : CubeAxiom S) (ch : Chordal S) :
    StartsSquare S :=
  fun a _ u _ hab hf hl => square_of_walk ch (walk_of_flips u.length S cube ch a u rfl) hab hf hl

end Minerva.Process.Cubes

/-- info: 'Minerva.Process.Cubes.chordal_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.chordal_shift

/-- info: 'Minerva.Process.Cubes.chordal_of_card_le_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.chordal_of_card_le_three

/-- info: 'Minerva.Process.Cubes.fin_val_succ_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.fin_val_succ_lt

/-- info: 'Minerva.Process.Cubes.fin_val_succ_last' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.fin_val_succ_last

/-- info: 'Minerva.Process.Cubes.chord_of_cycle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.chord_of_cycle

/-- info: 'Minerva.Process.Cubes.walk_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.walk_far

/-- info: 'Minerva.Process.Cubes.walk_closed_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.walk_closed_eq

/-- info: 'Minerva.Process.Cubes.walk_closed_adj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.walk_closed_adj

/-- info: 'Minerva.Process.Cubes.pairAdj_symm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.pairAdj_symm

/-- info: 'Minerva.Process.Cubes.isRun_shift_of_pairAdj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.isRun_shift_of_pairAdj

/-- info: 'Minerva.Process.Cubes.chordalAt_of_isRun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.chordalAt_of_isRun

/-- info: 'Minerva.Process.Cubes.linked_cons_cons' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.linked_cons_cons

/-- info: 'Minerva.Process.Cubes.linked_single' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.linked_single

/-- info: 'Minerva.Process.Cubes.linked_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.linked_length

/-- info: 'Minerva.Process.Cubes.linked_isRun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.linked_isRun

/-- info: 'Minerva.Process.Cubes.linked_adj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.linked_adj

/-- info: 'Minerva.Process.Cubes.linked_last' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.linked_last

/-- info: 'Minerva.Process.Cubes.reduced_cons_cons_cons' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.reduced_cons_cons_cons

/-- info: 'Minerva.Process.Cubes.reduced_nil' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.reduced_nil

/-- info: 'Minerva.Process.Cubes.reduced_single' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.reduced_single

/-- info: 'Minerva.Process.Cubes.reduced_pair' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.reduced_pair

/-- info: 'Minerva.Process.Cubes.reduced_tail' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.reduced_tail

/-- info: 'Minerva.Process.Cubes.reduced_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.reduced_get

/-- info: 'Minerva.Process.Cubes.shorten_back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.shorten_back

/-- info: 'Minerva.Process.Cubes.shorten_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.shorten_square

/-- info: 'Minerva.Process.Cubes.reduce_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.reduce_walk

/-- info: 'Minerva.Process.Cubes.cancel_of_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.cancel_of_walk

/-- info: 'Minerva.Process.Cubes.square_of_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.square_of_walk

/-- info: 'Minerva.Process.Cubes.walk_of_flips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.walk_of_flips

/-- info: 'Minerva.Process.Cubes.leftCancel_of_chordal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.leftCancel_of_chordal

/-- info: 'Minerva.Process.Cubes.startsSquare_of_chordal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.startsSquare_of_chordal
