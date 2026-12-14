import Minerva.Process.Cubes.JoinsGrid

/-! # Vector systems: least common extensions under block pair graphs

`hasJoins_of_block`: under the top-filling axiom with every pair graph a block graph (`Chordal`
and `DiamondFree`), two classes with a common extension have a least one; with three threads the
axiom alone suffices (`hasJoins_of_cubeAxiom_three`), and then the prefixes of a class form a
lattice (`hasMeets_of_block`, `hasMeets_of_cubeAxiom_three`).

The graph lemma (`walk_unique`). Strong induction on the length `m` of the first walk `p`, for
every second walk `q` of every length `m'`. In a chordal graph a reduced walk returning to its
first letter has length zero, and one whose ends are adjacent has length one (`walk_closed_eq`,
`walk_closed_adj`), so `m` is zero or one exactly when `m'` is, and then the walks agree. Let
both be at least two. If `p 1 = q 1`, the induction hypothesis applies to the walks shifted by
one. Otherwise the shifted first walk `p 1, ..., p m` is compared with a second reduced walk from
`p 1` to `p m`: `p 1, p 0, q 1, ..., q m'` if `p 1` and `q 1` are not adjacent, and
`p 1, q 1, ..., q m'` if they are (reduced, since `q 0`, `q 2` with the adjacent common
neighbours `p 1`, `q 1` would form a diamond). Either way the second letter, `p 0` or `q 1`,
equals `p 2`, against reducedness of `p` at `p 0`.

First steps. Every letter of a linked walk of first letters is a first letter of the class
(`linked_getD_first`). Two first letters of a run are joined by a reduced linked walk
(`walk_of_flips`); with `walk_unique`, every letter of a reduced walk of the pair graph between
two first steps is a first letter of every common extension of both (`below_of_walk_unique`).
The least common extension of the ends of a reduced walk `w` of length `m`, by induction on `m`
(`atomJoin_of_walk`): with `m = 0` it is `[w 0]`. Otherwise let `a = w 0`, `c = w 1`,
`b = w m`, and `M = c :: M'` (up to flips) the least common extension of `c` and `b`. Every
common extension of `a` and `b` begins with `c` and with `a`, so with the square `c :: a :: y`,
and seen from `c` the tail `a :: y` extends `M'`. With `l'` the least common extension of `[a]`
and `M'` seen from `c` (a shorter class), the answer is `c :: l'` (`atomJoin_step`).

The assembly (`hasJoinsUpTo_of_block`): induction on the length of the common extension over all
systems at once, the first steps from shorter classes (`atomJoinsUpTo_succ_of_block`) and the
classes from the first steps (`hasJoinsUpTo_succ`). -/

namespace Minerva.Process.Cubes

open Relation Grid

/-! ## Two reduced walks with the same ends in a block graph -/

/-- In a chordal graph with no diamond, two reduced walks with the same ends are equal. A walk
is reduced if no letter equals or is adjacent to the letter two places on (in a chordal graph:
an induced path, `walk_far`). -/
theorem walk_unique {α : Type*} {R : α → α → Prop}
    (hsym : ∀ x y, R x y → R y x) (hirr : ∀ x, ¬ R x x)
    (hch : ∀ (n : ℕ) (c : Fin (n + 4) → α), Function.Injective c →
      (∀ i : Fin (n + 4), R (c i) (c (i + 1))) →
        ∃ i j : Fin (n + 4), j ≠ i ∧ j ≠ i + 1 ∧ i ≠ j + 1 ∧ R (c i) (c j))
    (hdia : ∀ a b c d : α, a ≠ b → R a c → R a d → R b c → R b d → R c d → R a b)
    (w w' : ℕ → α) (m m' : ℕ)
    (hadj : ∀ k, k < m → R (w k) (w (k + 1)))
    (hred : ∀ k, k + 2 ≤ m → w k ≠ w (k + 2) ∧ ¬ R (w k) (w (k + 2)))
    (hadj' : ∀ k, k < m' → R (w' k) (w' (k + 1)))
    (hred' : ∀ k, k + 2 ≤ m' → w' k ≠ w' (k + 2) ∧ ¬ R (w' k) (w' (k + 2)))
    (h0 : w 0 = w' 0) (hm : w m = w' m') :
    m = m' ∧ ∀ k, k ≤ m → w k = w' k := by
  induction m using Nat.strong_induction_on generalizing w w' m' with
  | _ m ih =>
  rcases Nat.lt_or_ge m 2 with hlt | hm2
  · -- the first walk has length zero or one, and so has the second
    obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · obtain rfl := walk_closed_eq hsym hirr hch w' m' hadj' hred' (h0.symm.trans hm)
      refine ⟨rfl, fun k hk => ?_⟩
      obtain rfl : k = 0 := by omega
      exact h0
    · obtain rfl := walk_closed_adj hsym hirr hch w' m' hadj' hred'
        (by rw [← h0, ← hm]; exact hadj 0 Nat.zero_lt_one)
      refine ⟨rfl, fun k hk => ?_⟩
      obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · exact h0
      · exact hm
  -- the second walk has length at least two
  have hm2' : 2 ≤ m' := by
    by_contra hc
    obtain rfl | rfl : m' = 0 ∨ m' = 1 := by omega
    · have := walk_closed_eq hsym hirr hch w m hadj hred (h0.trans hm.symm)
      omega
    · have := walk_closed_adj hsym hirr hch w m hadj hred
        (by rw [h0, hm]; exact hadj' 0 Nat.zero_lt_one)
      omega
  -- the first walk shifted by one
  have sadj : ∀ k, k < m - 1 → R (w (k + 1)) (w (k + 1 + 1)) :=
    fun k hk => hadj (k + 1) (by omega)
  have sred : ∀ k, k + 2 ≤ m - 1 →
      w (k + 1) ≠ w (k + 2 + 1) ∧ ¬ R (w (k + 1)) (w (k + 2 + 1)) := fun k hk => by
    rw [show k + 2 + 1 = k + 1 + 2 by omega]
    exact hred (k + 1) (by omega)
  have send : w (m - 1 + 1) = w' m' := by
    rw [Nat.sub_add_cancel (by omega)]
    exact hm
  by_cases e1 : w 1 = w' 1
  · -- the same second letter: both walks shifted by one
    obtain ⟨hmm, hag⟩ := ih (m - 1) (by omega) (fun k => w (k + 1)) (fun k => w' (k + 1))
      (m' - 1) sadj sred (fun k hk => hadj' (k + 1) (by omega))
      (fun k hk => by
        rw [show k + 2 + 1 = k + 1 + 2 by omega]
        exact hred' (k + 1) (by omega))
      e1
      (by
        show w (m - 1 + 1) = w' (m' - 1 + 1)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ m')]
        exact send)
    refine ⟨by omega, fun k hk => ?_⟩
    rcases k with _ | k
    · exact h0
    · exact hag k (by omega)
  · exfalso
    have hp02 := hred 0 hm2
    have hq02 := hred' 0 hm2'
    have hp01 : R (w' 0) (w 1) := by
      have := hadj 0 (by omega)
      rwa [h0] at this
    by_cases a1 : R (w 1) (w' 1)
    · -- `p 1`, `q 1` adjacent: compare with `p 1, q 1, ..., q m'`
      have n2 : w 1 ≠ w' 2 := by
        intro e
        rw [e] at hp01
        exact hq02.2 hp01
      have r2 : ¬ R (w 1) (w' 2) := fun h =>
        hq02.2 (hdia (w' 0) (w' 2) (w 1) (w' 1) hq02.1 hp01 (hadj' 0 (by omega))
          (hsym _ _ h) (hsym _ _ (hadj' 1 (by omega))) a1)
      obtain ⟨-, hag⟩ := ih (m - 1) (by omega) (fun k => w (k + 1))
        (fun k => if k = 0 then w 1 else w' k) m' sadj sred
        (fun k hk => by
          rcases k with _ | k
          · simpa using a1
          · simpa using hadj' (k + 1) hk)
        (fun k hk => by
          rcases k with _ | k
          · simpa using And.intro n2 r2
          · simpa using hred' (k + 1) hk)
        (by simp) (by simpa [show m' ≠ 0 by omega] using send)
      have e2 := hag 1 (by omega)
      simp only [one_ne_zero, if_false] at e2
      have := hadj' 0 (by omega)
      rw [← h0, zero_add, ← e2] at this
      exact hp02.2 this
    · -- `p 1`, `q 1` not adjacent: compare with `p 1, p 0, q 1, ..., q m'`
      obtain ⟨-, hag⟩ := ih (m - 1) (by omega) (fun k => w (k + 1))
        (fun k => if k = 0 then w 1 else w' (k - 1)) (m' + 1) sadj sred
        (fun k hk => by
          rcases k with _ | k
          · simpa using hsym _ _ hp01
          · simpa using hadj' k (by omega))
        (fun k hk => by
          rcases k with _ | k
          · simpa using And.intro e1 a1
          · simpa using hred' k (by omega))
        (by simp) (by simpa using send)
      have e2 := hag 1 (by omega)
      simp only [one_ne_zero, if_false, Nat.sub_self] at e2
      exact hp02.1 (h0.trans e2.symm)

variable {Θ : Type*} [DecidableEq Θ]

section Walks

variable {S : VSys Θ}

/-! ## Letters of a linked walk -/

/-- The last letter of a linked walk followed by its entry tail is in the class. -/
theorem linked_flips_first {a : Θ} {u : List Θ} (hu : IsRun S (a :: u)) {L e : List Θ}
    (h : Linked S a u L e) : ∀ d L', L = d :: L' → Flips S (a :: u) (d :: e) := by
  induction h with
  | start =>
    intro d L' hL
    obtain ⟨rfl, rfl⟩ := List.cons.inj hL
    exact ReflTransGen.refl
  | @step p rest e q y hl hf hp ih =>
    intro d L' hL
    obtain ⟨rfl, rfl⟩ := List.cons.inj hL
    have hpe := ih p rest rfl
    have hrun : IsRun S (p :: e) := linked_isRun hu hl p rest rfl
    have h1 : IsRun S [p] := isRun_of_prefix hrun (by simp)
    have h2 : Flips S (p :: e) (p :: q :: y) := flips_append_left (z := [p]) h1 hf
    have r1 : IsRun S (p :: q :: y) := flips_isRun hrun h2
    have r2 : IsRun S (q :: p :: y) := isRun_swap (u := []) r1 hp.2.2.1
    exact (hpe.trans h2).tail (Flip.mk [] y p q hp.1 r1 r2)

/-- Every letter of a linked walk is a first letter of the class. -/
theorem linked_getD_first {a : Θ} {u : List Θ} (hu : IsRun S (a :: u)) {L e : List Θ}
    (h : Linked S a u L e) (x : Θ) :
    ∀ i, i < L.length → ∃ y, Flips S (a :: u) (L.getD i x :: y) := by
  induction h with
  | start =>
    intro i hi
    simp only [List.length_singleton, Nat.lt_one_iff] at hi
    subst hi
    exact ⟨u, by simp only [List.getD_cons_zero]; exact ReflTransGen.refl⟩
  | @step p rest e q y hl hf hp ih =>
    intro i hi
    rcases i with _ | i
    · refine ⟨p :: y, ?_⟩
      simp only [List.getD_cons_zero]
      exact linked_flips_first hu (Linked.step q y hl hf hp) q (p :: rest) rfl
    · simp only [List.getD_cons_succ]
      exact ih i (by simp only [List.length_cons] at hi ⊢; omega)

/-! ## A reduced walk of the pair graph lies in every common extension -/

/-- Every letter of a reduced walk of the pair graph at the origin between two first letters of
the class of a run `q` is a first letter of that class. -/
theorem below_of_walk_unique (cube : CubeAxiom S) (ch : Chordal S) (dia : DiamondFree S)
    (w : ℕ → Θ) (m : ℕ) (hadj : ∀ k, k < m → PairAdj S (w k) (w (k + 1)))
    (hred : ∀ k, k + 2 ≤ m → w k ≠ w (k + 2) ∧ ¬ PairAdj S (w k) (w (k + 2)))
    (q : List Θ) (hq : IsRun S q) (h0 : Below S [w 0] q) (hm : Below S [w m] q) :
    ∀ i, i ≤ m → Below S [w i] q := by
  obtain ⟨u, hu⟩ := h0
  obtain ⟨v, hv⟩ := hm
  change Flips S (w 0 :: u) q at hu
  change Flips S (w m :: v) q at hv
  have hrv : IsRun S (w m :: v) := flips_isRun hq (flips_symm hv)
  obtain ⟨d, x, L, e, he, hL, hLred, -⟩ :=
    walk_of_flips v.length S cube ch (w m) v rfl hrv (w 0 :: u) (hv.trans (flips_symm hu))
  obtain ⟨rfl, rfl⟩ := List.cons.inj he
  have hlast := linked_last hL (w 0)
  simp only [List.length_cons, Nat.add_sub_cancel] at hlast
  have hl0 : S.legal 0 := by
    have := isRun_legal (isRun_of_prefix hq List.nil_prefix)
    rwa [vec_nil] at this
  have hdia : DiamondFreeAt S := by
    have := dia 0 hl0
    rwa [shift_zero_self] at this
  obtain ⟨hmL, heq⟩ := walk_unique (R := PairAdj S) (fun _ _ => pairAdj_symm)
    (fun _ h => h.1 rfl) (chordalAt_of_isRun ch hq) hdia w (fun k => (w 0 :: L).getD k (w 0)) m
    L.length hadj hred
    (fun k hk => linked_adj hL (w 0) k (by simp only [List.length_cons]; omega))
    (fun k hk => reduced_get (w 0) k hLred (by simp only [List.length_cons]; omega))
    (by simp) hlast.symm
  intro i hi
  obtain ⟨y, hy⟩ := linked_getD_first hrv hL (w 0) i (by simp only [List.length_cons]; omega)
  refine ⟨y, ?_⟩
  show Flips S (w i :: y) q
  rw [heq i hi]
  exact (flips_symm hy).trans hv

/-! ## The least common extension of two first steps -/

/-- One step of the walk: `a`, `c` adjacent, `c` a first letter of every common extension of `a`
and `b`, and `M` the least common extension of `c` and `b`; seen from `c` the shorter classes
have least common extensions. Then `a` and `b` have a least common extension. -/
theorem atomJoin_step (cancel : LeftCancel S) (square : StartsSquare S) {n : ℕ} {a b c : Θ}
    (ih : HasJoinsUpTo (S.shift (vec [c])) n) (hac : PairAdj S a c)
    {k : List Θ} (hk : IsRun S k) (hkn : k.length ≤ n + 1) (hak : Below S [a] k)
    (hbk : Below S [b] k)
    (hcq : ∀ q, IsRun S q → Below S [a] q → Below S [b] q → Below S [c] q)
    {M : List Θ} (hcM : Below S [c] M) (hbM : Below S [b] M)
    (hM : ∀ q, IsRun S q → Below S [c] q → Below S [b] q → Below S M q) :
    ∃ l, Below S [a] l ∧ Below S [b] l ∧
      ∀ q, IsRun S q → Below S [a] q → Below S [b] q → Below S l q := by
  -- every common extension of `a` and `b` is joined to some `c :: a :: y`, with `M' ≤ a :: y`
  -- seen from `c`
  obtain ⟨M', hM'⟩ := hcM
  have red : ∀ q, IsRun S q → Below S [a] q → Below S [b] q →
      ∃ y, Flips S (c :: a :: y) q ∧ Below (S.shift (vec [c])) M' (a :: y) := by
    intro q hq haq hbq
    have hcq' := hcq q hq haq hbq
    obtain ⟨u₁, h₁⟩ := haq
    obtain ⟨u₂, h₂⟩ := hcq'
    change Flips S (a :: u₁) q at h₁
    change Flips S (c :: u₂) q at h₂
    obtain ⟨y, -, hy⟩ := square a c u₁ u₂ hac.1 (h₁.trans (flips_symm h₂)) hac.2.2.2
    have hc1 : IsRun S [c] := isRun_of_prefix (flips_isRun hq (flips_symm h₂)) (by simp)
    have hyq : Flips S (c :: a :: y) q :=
      (flips_append_left (z := [c]) hc1 (flips_symm hy)).trans h₂
    obtain ⟨z, hz⟩ := hM q hq ⟨u₂, h₂⟩ hbq
    have h1 : IsRun S (M ++ z) := flips_isRun hq (flips_symm hz)
    have h2 : Flips S (M ++ z) ((c :: M') ++ z) := flips_append_right (flips_symm hM') h1
    have h3 : Flips S (c :: (M' ++ z)) (c :: a :: y) :=
      (flips_symm h2).trans (hz.trans (flips_symm hyq))
    exact ⟨y, hyq, z, cancel c _ _ h3⟩
  obtain ⟨y, hy, hMy⟩ := red k hk hak hbk
  have hcay : IsRun S (c :: a :: y) := flips_isRun hk (flips_symm hy)
  have hlen : (a :: y).length ≤ n := by
    have := (perm_of_vec (flips_vec hy)).length_eq
    simp only [List.length_cons] at this ⊢
    omega
  have hc1 : IsRun S [c] := isRun_of_prefix hcay (by simp)
  have hay : IsRun (S.shift (vec [c])) (a :: y) := isRun_shift_of_cons hcay
  obtain ⟨l', hal', hMl', hl'⟩ := ih (a :: y) [a] M' hlen hay ⟨y, ReflTransGen.refl⟩ hMy
  have hl'r : IsRun (S.shift (vec [c])) l' := by
    obtain ⟨s, hs⟩ := hl' (a :: y) hay ⟨y, ReflTransGen.refl⟩ hMy
    exact isRun_of_prefix (flips_isRun hay (flips_symm hs)) (List.prefix_append _ _)
  have hcl : IsRun S (c :: l') := isRun_append_iff.mpr ⟨hc1, hl'r⟩
  refine ⟨c :: l', ?_, ?_, ?_⟩
  · -- `a` and `c` are exchanged at the start
    obtain ⟨t, ht⟩ := hal'
    have h1 : Flips S (c :: a :: t) (c :: l') := flips_append_left (z := [c]) hc1 ht
    have r1 : IsRun S (c :: a :: t) := flips_isRun hcl (flips_symm h1)
    have r2 : IsRun S (a :: c :: t) := isRun_swap (u := []) r1 hac.2.1
    exact ⟨c :: t, (ReflTransGen.single (Flip.mk [] t a c hac.1 r2 r1)).trans h1⟩
  · -- `b ≤ M ≤ c :: l'`
    obtain ⟨s, hs⟩ := hMl'
    have h1 : Flips S (c :: (M' ++ s)) (c :: l') := flips_append_left (z := [c]) hc1 hs
    have r1 : IsRun S ((c :: M') ++ s) := flips_isRun hcl (flips_symm h1)
    have h2 : Flips S ((c :: M') ++ s) (M ++ s) := flips_append_right hM' r1
    exact below_trans hcl hbM ⟨s, (flips_symm h2).trans h1⟩
  · intro q hq haq hbq
    obtain ⟨y', hy', hMy'⟩ := red q hq haq hbq
    have hay' : IsRun (S.shift (vec [c])) (a :: y') :=
      isRun_shift_of_cons (flips_isRun hq (flips_symm hy'))
    obtain ⟨s, hs⟩ := hl' (a :: y') hay' ⟨y', ReflTransGen.refl⟩ hMy'
    exact ⟨s, (flips_append_left (z := [c]) hc1 hs).trans hy'⟩

/-- Induction on the length of a reduced walk of the pair graph: its two ends, with a common
extension of length at most `n + 1`, have a least common extension. -/
theorem atomJoin_of_walk (cube : CubeAxiom S) (ch : Chordal S) (dia : DiamondFree S) (n : ℕ)
    (ih : ∀ x, HasJoinsUpTo (S.shift x) n) (m : ℕ) :
    ∀ w : ℕ → Θ, (∀ i, i < m → PairAdj S (w i) (w (i + 1))) →
      (∀ i, i + 2 ≤ m → w i ≠ w (i + 2) ∧ ¬ PairAdj S (w i) (w (i + 2))) →
      ∀ k, IsRun S k → k.length ≤ n + 1 → Below S [w 0] k → Below S [w m] k →
        ∃ l, Below S [w 0] l ∧ Below S [w m] l ∧
          ∀ q, IsRun S q → Below S [w 0] q → Below S [w m] q → Below S l q := by
  induction m with
  | zero =>
    intro w _ _ k _ _ h0 _
    exact ⟨[w 0], ⟨[], ReflTransGen.refl⟩, ⟨[], ReflTransGen.refl⟩, fun q _ h _ => h⟩
  | succ m ihm =>
    intro w hadj hred k hk hkn h0 hm
    have hfirst := below_of_walk_unique cube ch dia w (m + 1) hadj hred
    obtain ⟨M, hcM, hbM, hM⟩ := ihm (fun i => w (i + 1))
      (fun i hi => hadj (i + 1) (by omega))
      (fun i hi => by
        have h := hred (i + 1) (by omega)
        rwa [show i + 1 + 2 = i + 2 + 1 by omega] at h)
      k hk hkn (hfirst k hk h0 hm 1 (by omega)) hm
    exact atomJoin_step (c := w 1) (leftCancel_of_chordal S cube ch)
      (startsSquare_of_chordal S cube ch) (ih _) (hadj 0 (by omega)) hk hkn h0 hm
      (fun q hq ha hb => hfirst q hq ha hb 1 (by omega)) hcM hbM hM

end Walks

/-- Block pair graphs give the least common extensions of first steps, one length at a time. -/
theorem atomJoinsUpTo_succ_of_block (S : VSys Θ) (cube : CubeAxiom S) (ch : Chordal S)
    (dia : DiamondFree S) (n : ℕ) (ih : ∀ x, HasJoinsUpTo (S.shift x) n) :
    AtomJoinsUpTo S (n + 1) := by
  intro k a b hkn hk ha hb
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  change Flips S (a :: u) k at hu
  change Flips S (b :: v) k at hv
  have hru : IsRun S (a :: u) := flips_isRun hk (flips_symm hu)
  obtain ⟨d, x, L, e, he, hL, hLred, -⟩ :=
    walk_of_flips u.length S cube ch a u rfl hru (b :: v) (hu.trans (flips_symm hv))
  obtain ⟨rfl, rfl⟩ := List.cons.inj he
  have hlast := linked_last hL b
  simp only [List.length_cons, Nat.add_sub_cancel] at hlast
  have H := atomJoin_of_walk cube ch dia n ih L.length (fun i => (b :: L).getD i b)
    (fun i hi => linked_adj hL b i (by simp only [List.length_cons]; omega))
    (fun i hi => reduced_get b i hLred (by simp only [List.length_cons]; omega))
    k hk hkn
  simp only [List.getD_cons_zero, hlast] at H
  obtain ⟨l, hbl, hal, hl⟩ := H ⟨v, hv⟩ ⟨u, hu⟩
  exact ⟨l, hal, hbl, fun q hq haq hbq => hl q hq hbq haq⟩

/-! ## Assembly -/

/-- Induction on the length of the common extension, over all systems. -/
theorem hasJoinsUpTo_of_block (n : ℕ) :
    ∀ S : VSys Θ, CubeAxiom S → Chordal S → DiamondFree S → HasJoinsUpTo S n := by
  induction n with
  | zero => exact fun S _ _ _ => hasJoinsUpTo_zero S
  | succ n ih =>
    intro S cube ch dia
    have ihx : ∀ x, HasJoinsUpTo (S.shift x) n := fun x =>
      ih _ (cubeAxiom_shift S cube x) (chordal_shift S ch x) (diamondFree_shift S dia x)
    exact hasJoinsUpTo_succ S
      (fun x => leftCancel_of_chordal _ (cubeAxiom_shift S cube x) (chordal_shift S ch x))
      n ihx (atomJoinsUpTo_succ_of_block S cube ch dia n ihx)

/-- Top-filling axiom, every pair graph a block graph: two classes with a common extension have
a least one. -/
theorem hasJoins_of_block (S : VSys Θ) (cube : CubeAxiom S) (ch : Chordal S)
    (dia : DiamondFree S) : HasJoins S :=
  (hasJoins_iff_upTo S).2 fun n => hasJoinsUpTo_of_block n S cube ch dia

/-- With three threads the top-filling axiom alone. -/
theorem hasJoins_of_cubeAxiom_three (S : VSys (Fin 3)) (h : CubeAxiom S) : HasJoins S :=
  hasJoins_of_block S h (chordal_of_card_le_three S (by simp))
    (diamondFree_of_card_le_three S (by simp))

/-- Under block pair graphs the prefixes of a class form a lattice. -/
theorem hasMeets_of_block (S : VSys Θ) (cube : CubeAxiom S) (ch : Chordal S)
    (dia : DiamondFree S) : HasMeets S :=
  hasMeets_of_hasJoins S (hasJoins_of_block S cube ch dia)

/-- With three threads under the top-filling axiom the prefixes of a class form a lattice. -/
theorem hasMeets_of_cubeAxiom_three (S : VSys (Fin 3)) (h : CubeAxiom S) : HasMeets S :=
  hasMeets_of_hasJoins S (hasJoins_of_cubeAxiom_three S h)

end Minerva.Process.Cubes

/-- info: 'Minerva.Process.Cubes.walk_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.walk_unique

/-- info: 'Minerva.Process.Cubes.linked_flips_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.linked_flips_first

/-- info: 'Minerva.Process.Cubes.linked_getD_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.linked_getD_first

/-- info: 'Minerva.Process.Cubes.below_of_walk_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.below_of_walk_unique

/-- info: 'Minerva.Process.Cubes.atomJoin_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.atomJoin_step

/-- info: 'Minerva.Process.Cubes.atomJoin_of_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.atomJoin_of_walk

/-- info: 'Minerva.Process.Cubes.atomJoinsUpTo_succ_of_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.atomJoinsUpTo_succ_of_block

/-- info: 'Minerva.Process.Cubes.hasJoinsUpTo_of_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.hasJoinsUpTo_of_block

/-- info: 'Minerva.Process.Cubes.hasJoins_of_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.hasJoins_of_block

/-- info: 'Minerva.Process.Cubes.hasJoins_of_cubeAxiom_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.hasJoins_of_cubeAxiom_three

/-- info: 'Minerva.Process.Cubes.hasMeets_of_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.hasMeets_of_block

/-- info: 'Minerva.Process.Cubes.hasMeets_of_cubeAxiom_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.hasMeets_of_cubeAxiom_three
