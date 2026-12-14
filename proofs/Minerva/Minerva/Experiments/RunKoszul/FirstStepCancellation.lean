import Minerva.Experiments.RunKoszul.ForwardFailures

/-!
# First-step cancellation with one forward-failure type absent

Word-level lemmas of the missing-type theorem, over `ForwardFailures`.

* `noType_shift`: `NoType S j k` gives `NoType` of `S.shift (vec z)` for every run `z`.
  `noType_comm`: `NoType S a c ↔ NoType S c a`. `forwardCube_iff_forall_noType`:
  `ForwardCube S ↔ ∀ a c, NoType S a c`.
* `exists_front_swap_of_flips_of_head_ne`: if `d :: u` is flip-related to a word not beginning
  with `d`, then `u`, seen from `e d`, is flip-related to some `e :: y` with `e ≠ d`, and
  `d :: e :: y` and `e :: d :: y` are runs. `flips_tail_of_only_first`: if `d :: u` and
  `d :: v` are flip-related and every word flip-related to `d :: u` begins with `d`, then `u`
  and `v` are flip-related seen from `e d`.
* `transport` (the packet's Lemma 4.2), with `ThreeDirections i j k` and no hypothesis on
  failures: if `j` and `k` are first letters of the class of a run `r` and no word of the class
  begins with `j :: k`, then for some `n` a word of the class begins with `n` letters `i`, there
  is a forward failure of type `{j, k}` with third direction `i` at
  `x = vec (List.replicate n i)`, and `up x {i, j, k} ≤ vec r`.
* `pair_prefix` (Corollary 4.3): with `ThreeDirections i j k` and `NoType S j k`, if `j` and `k`
  are first letters of the class of a run, some word of the class begins with `j :: k`.
* `cancel_absent` (Theorem 4.1, cancellation part): with `ThreeDirections i j k` and
  `NoType S j k`, `CancelDir S j` and `CancelDir S k`.
-/

namespace Minerva.Experiments.RunKoszul

open Minerva.Process.Cubes Relation

variable {Θ : Type*} [DecidableEq Θ] {S : VSys Θ}

/-! ## Small word lemmas -/

private theorem len_of_flips {a b : List Θ} (h : Flips S a b) : a.length = b.length :=
  (perm_of_vec (flips_vec h)).length_eq

/-- Exchange of the first two steps, when the new first step is legal. -/
private theorem flip_front {c d : Θ} {y : List Θ} (hcd : c ≠ d) (h : IsRun S (c :: d :: y))
    (hd : S.legal (vec [d])) : Flip S (c :: d :: y) (d :: c :: y) :=
  Flip.mk [] y c d hcd h (isRun_swap (u := []) h hd)

/-- Exchange of the second and third steps, when the new vertex is legal. -/
private theorem flip_second {a c d : Θ} {y : List Θ} (hcd : c ≠ d)
    (h : IsRun S (a :: c :: d :: y)) (hd : S.legal (vec [a, d])) :
    Flip S (a :: c :: d :: y) (a :: d :: c :: y) :=
  Flip.mk [a] y c d hcd h (isRun_swap (u := [a]) h hd)

/-- Flips seen from a first step lift behind it. -/
private theorem lift_cons {c : Θ} {p q : List Θ} (hc : IsRun S [c])
    (h : Flips (S.shift (vec [c])) p q) : Flips S (c :: p) (c :: q) :=
  flips_append_left hc h

private theorem legal_swap {a b : Θ} (h : S.legal (vec [a, b])) : S.legal (vec [b, a]) :=
  legal_of_vec_eq h (vec_perm (List.Perm.swap b a []))

private theorem legal_swap3 {a b c : Θ} (h : S.legal (vec [a, b, c])) :
    S.legal (vec [b, a, c]) :=
  legal_of_vec_eq h (vec_perm (List.Perm.swap b a [c]))

private theorem le_vec_append (l w : List Θ) : vec l ≤ vec (l ++ w) := by
  intro t
  simp only [vec_append, Pi.add_apply]
  omega

/-- The cube after `x` on `{a, b, c}` is legal except possibly at `x + e a + e c`. -/
private theorem cube_words {x : List Θ} {a b c : Θ} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hx : IsRun S x) (ha : S.legal (vec (x ++ [a]))) (hb : S.legal (vec (x ++ [b])))
    (hc : S.legal (vec (x ++ [c]))) (hab' : S.legal (vec (x ++ [a, b])))
    (hbc' : S.legal (vec (x ++ [b, c]))) (habc : S.legal (vec (x ++ [a, b, c]))) :
    ∀ A ⊆ ({a, b, c} : Finset Θ), A ≠ {a, c} → S.legal (up (vec x) A) := by
  have h0 : S.legal (vec (x ++ [])) := by rw [List.append_nil]; exact isRun_legal hx
  intro A hA hne
  have hnd : ([a, b, c].filter fun z => decide (z ∈ A)).Nodup :=
    List.Nodup.filter _ (by simp [hab, hbc, hac])
  have hlA : ([a, b, c].filter fun z => decide (z ∈ A)).toFinset = A := by
    ext z
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    refine ⟨fun h => h.2, fun hz => ⟨?_, hz⟩⟩
    have := hA hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact this
  rw [up_eq_vec hnd hlA]
  by_cases h1 : a ∈ A <;> by_cases h2 : b ∈ A <;> by_cases h3 : c ∈ A <;>
    simp only [List.filter_cons, List.filter_nil, h1, h2, h3, decide_true, decide_false,
      if_true, if_false, Bool.false_eq_true] <;>
    first
    | assumption
    | exfalso
      apply hne
      ext z
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hz
        have := hA hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd hz h2
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact h1
        · exact h3

/-- With type `{a, c}` absent, the vertex `x + e a + e c` of a cube legal elsewhere is legal. -/
private theorem legal_of_noType {a b c : Θ} (h : NoType S a c) (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) {x : List Θ} (hx : IsRun S x) (ha : S.legal (vec (x ++ [a])))
    (hb : S.legal (vec (x ++ [b]))) (hc : S.legal (vec (x ++ [c])))
    (hab' : S.legal (vec (x ++ [a, b]))) (hbc' : S.legal (vec (x ++ [b, c])))
    (habc : S.legal (vec (x ++ [a, b, c]))) : S.legal (vec (x ++ [a, c])) := by
  rw [← up_eq_vec (A := {a, c}) (by simp [hac]) (by simp)]
  by_contra hn
  exact h _ ⟨x, hx, rfl⟩ b ⟨hab, hbc, hac, cube_words hab hbc hac hx ha hb hc hab' hbc' habc, hn⟩

private theorem fwdFailure_shift {x y : Θ → ℕ} {a b c : Θ} :
    FwdFailure (S.shift x) y a b c ↔ FwdFailure S (x + y) a b c := by
  simp only [FwdFailure, VSys.shift, up_add]

private theorem fwdFailure_comm_aux {x : Θ → ℕ} {a b c : Θ} (h : FwdFailure S x a b c) :
    FwdFailure S x c b a := by
  obtain ⟨hab, hbc, hac, hA, hn⟩ := h
  have e1 : ({c, b, a} : Finset Θ) = {a, b, c} := by
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have e2 : ({c, a} : Finset Θ) = {a, c} := Finset.pair_comm c a
  refine ⟨hbc.symm, hab.symm, hac.symm, fun A hA' hne => hA A ?_ ?_, ?_⟩
  · rwa [e1] at hA'
  · rwa [e2] at hne
  · rwa [e2]

/-! ## The statements -/

omit [DecidableEq Θ] in
theorem ThreeDirections.swap {i j k : Θ} (h : ThreeDirections i j k) : ThreeDirections i k j :=
  ⟨h.ik, h.ij, h.jk.symm, fun a => (h.cover a).elim Or.inl fun h1 =>
    h1.elim (fun h2 => Or.inr (Or.inr h2)) fun h2 => Or.inr (Or.inl h2)⟩

theorem fwdFailure_comm {x : Θ → ℕ} {a b c : Θ} :
    FwdFailure S x a b c ↔ FwdFailure S x c b a :=
  ⟨fwdFailure_comm_aux, fwdFailure_comm_aux⟩

theorem noType_comm {a c : Θ} : NoType S a c ↔ NoType S c a :=
  ⟨fun h x hx b hF => h x hx b (fwdFailure_comm_aux hF),
    fun h x hx b hF => h x hx b (fwdFailure_comm_aux hF)⟩

theorem noType_shift {j k : Θ} (h : NoType S j k) {z : List Θ} (hz : IsRun S z) :
    NoType (S.shift (vec z)) j k := by
  intro y hy b hF
  exact h _ (reached_shift hz hy) b (fwdFailure_shift.mp hF)

theorem forwardCube_iff_forall_noType : ForwardCube S ↔ ∀ a c : Θ, NoType S a c := by
  constructor
  · rintro h a c x hx b ⟨hab, hbc, hac, hA, hn⟩
    exact hn (h x hx a b c hab hbc hac hA)
  · intro h x hx a b c hab hbc hac hA
    by_contra hn
    exact h a c x hx b ⟨hab, hbc, hac, hA, hn⟩

/-- A flip path from `d :: u` stays at `d` with the tails joined seen from `e d`, or has left `d`
by an exchange of the first two steps. -/
private theorem first_cases {d : Θ} {u w : List Θ} (hf : Flips S (d :: u) w) :
    (∃ x, w = d :: x ∧ Flips (S.shift (vec [d])) u x) ∨
    ∃ e y, e ≠ d ∧ Flips (S.shift (vec [d])) u (e :: y) ∧ IsRun S (d :: e :: y) ∧
      IsRun S (e :: d :: y) := by
  induction hf with
  | refl => exact Or.inl ⟨u, rfl, ReflTransGen.refl⟩
  | tail _ hflip ih =>
    rcases ih with ⟨x, rfl, hx⟩ | hr
    · rcases flip_cons_cases hflip with ⟨b, y, rfl, rfl, hdb, h1, h2⟩ | ⟨x', rfl, hfx⟩
      · exact Or.inr ⟨b, y, Ne.symm hdb, hx, h1, h2⟩
      · exact Or.inl ⟨x', rfl, hx.tail hfx⟩
    · exact Or.inr hr

/-- If `d :: u` is flip-related to a word not beginning with `d`, then `u`, seen from `e d`, is
flip-related to some `e :: y` with `e ≠ d`, and `d :: e :: y` and `e :: d :: y` are runs. -/
theorem exists_front_swap_of_flips_of_head_ne {d : Θ} {u w : List Θ} (hf : Flips S (d :: u) w)
    (hw : ∀ y, w ≠ d :: y) :
    ∃ e y, e ≠ d ∧ Flips (S.shift (vec [d])) u (e :: y) ∧ IsRun S (d :: e :: y) ∧
      IsRun S (e :: d :: y) := by
  rcases first_cases hf with ⟨x, rfl, -⟩ | h
  · exact absurd rfl (hw x)
  · exact h

/-- If `d :: u` and `d :: v` are flip-related and every word flip-related to `d :: u` begins
with `d`, then `u` and `v` are flip-related seen from `e d`. -/
theorem flips_tail_of_only_first {d : Θ} {u v : List Θ} (hf : Flips S (d :: u) (d :: v))
    (h : ∀ e y, Flips S (d :: u) (e :: y) → e = d) : Flips (S.shift (vec [d])) u v := by
  rcases first_cases hf with ⟨x, hx, hux⟩ | ⟨e, y, hed, hu, h1, h2⟩
  · obtain rfl := (List.cons.inj hx).2
    exact hux
  · have hd1 : IsRun S [d] := isRun_of_prefix h1 (by simp)
    have hp : Flips S (d :: u) (e :: d :: y) :=
      (lift_cons hd1 hu).tail (flip_front (Ne.symm hed) h1 (isRun_legal
        (isRun_of_prefix h2 (by simp))))
    exact absurd (h e (d :: y) hp) hed

/-! ## Transport -/

/-- The conclusion of `transport`. -/
private def TConcl (T : VSys Θ) (i j k : Θ) (r : List Θ) : Prop :=
  ∃ n w, Flips T r (List.replicate n i ++ w) ∧
    FwdFailure T (vec (List.replicate n i)) j i k ∧
    up (vec (List.replicate n i)) {i, j, k} ≤ vec r

/-- The exchange `i k → k i` after a phase `i` whose tail reaches `j`. -/
private theorem transport_hard {i j k : Θ} (h3 : ThreeDirections i j k) {n : ℕ}
    (ih : ∀ m < n, ∀ (T : VSys Θ) (r : List Θ), r.length = m → IsRun T r → FirstLetter T r j →
      FirstLetter T r k → (¬ ∃ y, Flips T r (j :: k :: y)) → TConcl T i j k r)
    {T : VSys Θ} {r u z y : List Θ} (hlen : r.length = n) (hr : IsRun T r)
    (hu : Flips T r (j :: u)) (hn : ¬ ∃ y, Flips T r (j :: k :: y))
    (hrw : Flips T r (i :: k :: z)) (hxy : Flips (T.shift (vec [i])) (k :: z) (j :: y))
    (h1 : IsRun T (i :: k :: z)) (h2 : IsRun T (k :: i :: z)) : TConcl T i j k r := by
  have hS1 : IsRun T [i] := isRun_of_prefix h1 (by simp)
  have hkz : IsRun (T.shift (vec [i])) (k :: z) := isRun_shift_of_cons h1
  have hzlen : (k :: z).length < n := by
    have := len_of_flips hrw
    simp only [List.length_cons] at this ⊢
    omega
  by_cases hp : ∃ v', Flips (T.shift (vec [i])) (k :: z) (j :: k :: v')
  · obtain ⟨v', hv'⟩ := hp
    have hr' : Flips T r (i :: j :: k :: v') := hrw.trans (lift_cons hS1 hv')
    have hijk : IsRun T (i :: j :: k :: v') := flips_isRun hr hr'
    have hnil : IsRun T [] := isRun_of_prefix hr ⟨_, rfl⟩
    have li : T.legal (vec [i]) := isRun_legal hS1
    have lj : T.legal (vec [j]) := isRun_legal (isRun_of_prefix (flips_isRun hr hu) (by simp))
    have lk : T.legal (vec [k]) := isRun_legal (isRun_of_prefix h2 (by simp))
    have lij : T.legal (vec [i, j]) := isRun_legal (isRun_of_prefix hijk (by simp))
    have lik : T.legal (vec [i, k]) := isRun_legal (isRun_of_prefix h1 (by simp))
    have lijk : T.legal (vec [i, j, k]) := isRun_legal (isRun_of_prefix hijk (by simp))
    by_cases ljk : T.legal (vec [j, k])
    · exfalso
      have f1 := flip_front h3.ij hijk lj
      have f2 := flip_second h3.ik (flip_isRun_right f1) ljk
      exact hn ⟨i :: v', (hr'.tail f1).tail f2⟩
    · refine ⟨0, r, ?_, ?_, ?_⟩
      · exact ReflTransGen.refl
      · show FwdFailure T (vec []) j i k
        refine ⟨h3.ij.symm, h3.ik, h3.jk, cube_words (x := []) h3.ij.symm h3.ik h3.jk hnil
          lj li lk (legal_swap lij) lik (legal_swap3 lijk), ?_⟩
        rw [up_eq_vec (u := []) (l := [j, k]) (by simp [h3.jk]) (by simp)]
        exact ljk
      · show up (vec []) {i, j, k} ≤ vec r
        rw [up_eq_vec (u := []) (l := [i, j, k]) (by simp [h3.ij, h3.ik, h3.jk]) (by simp),
          flips_vec hr']
        exact le_vec_append [i, j, k] v'
  · obtain ⟨m, w, hw1, hw2, hw3⟩ :=
      ih _ hzlen (T.shift (vec [i])) (k :: z) rfl hkz ⟨y, hxy⟩ ⟨z, ReflTransGen.refl⟩ hp
    refine ⟨m + 1, w, ?_, ?_, ?_⟩
    · rw [List.replicate_succ, List.cons_append]
      exact hrw.trans (lift_cons hS1 hw1)
    · rw [List.replicate_succ, vec_cons]
      exact fwdFailure_shift.mp hw2
    · rw [List.replicate_succ, vec_cons, up_add, flips_vec hrw, vec_cons i (k :: z)]
      intro t
      have h4 : up (vec (List.replicate m i)) {i, j, k} t ≤ vec (k :: z) t := hw3 t
      simp only [Pi.add_apply]
      omega

private theorem transport_aux {i j k : Θ} (h3 : ThreeDirections i j k) (n : ℕ) :
    ∀ (T : VSys Θ) (r : List Θ), r.length = n → IsRun T r → FirstLetter T r j → FirstLetter T r k →
      (¬ ∃ y, Flips T r (j :: k :: y)) → TConcl T i j k r := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rintro T r hlen hr ⟨u, hu⟩ ⟨v, hv⟩ hn
  have key : ∀ w, Flips T (j :: u) w →
      (∃ x, w = j :: x) ∨ TConcl T i j k r ∨
        (∃ x y, w = i :: x ∧ Flips (T.shift (vec [i])) x (j :: y)) := by
    intro w hw
    induction hw with
    | refl => exact Or.inl ⟨u, rfl⟩
    | @tail w w' hpath hflip ihw =>
      have hrw : Flips T r w := hu.trans hpath
      rcases ihw with ⟨x, rfl⟩ | hW | ⟨x, y, rfl, hxy⟩
      · rcases flip_cons_cases hflip with ⟨b, z, rfl, rfl, hjb, h1, h2⟩ | ⟨x', rfl, -⟩
        · rcases h3.cover b with hb | hb | hb <;> subst b
          · exact Or.inr (Or.inr ⟨j :: z, z, rfl, ReflTransGen.refl⟩)
          · exact absurd rfl hjb
          · exact absurd ⟨z, hrw⟩ hn
        · exact Or.inl ⟨x', rfl⟩
      · exact Or.inr (Or.inl hW)
      · rcases flip_cons_cases hflip with ⟨b, z, rfl, rfl, hib, h1, h2⟩ | ⟨x', rfl, hfx⟩
        · rcases h3.cover b with hb | hb | hb <;> subst b
          · exact absurd rfl hib
          · exact Or.inl ⟨i :: z, rfl⟩
          · exact Or.inr (Or.inl (transport_hard h3 ih hlen hr hu hn hrw hxy h1 h2))
        · exact Or.inr (Or.inr ⟨x', y, rfl, ReflTransGen.head (flip_symm hfx) hxy⟩)
  rcases key _ ((flips_symm hu).trans hv) with ⟨x, e⟩ | hW | ⟨x, y, e, -⟩
  · exact absurd (List.cons.inj e).1 (Ne.symm h3.jk)
  · exact hW
  · exact absurd (List.cons.inj e).1 (Ne.symm h3.ik)

/-- The packet's Lemma 4.2, with no hypothesis on failures: if `j` and `k` are first letters of
the class of the run `r` and no word of the class begins with `j :: k`, then for some `n` a word
of the class begins with `n` letters `i`, there is a forward failure of type `{j, k}` with third
direction `i` at `x = vec (List.replicate n i)`, and `up x {i, j, k} ≤ vec r`. -/
theorem transport {i j k : Θ} (h3 : ThreeDirections i j k) {r : List Θ} (hr : IsRun S r)
    (hj : FirstLetter S r j) (hk : FirstLetter S r k) (hn : ¬ ∃ y, Flips S r (j :: k :: y)) :
    ∃ n w, Flips S r (List.replicate n i ++ w) ∧
      FwdFailure S (vec (List.replicate n i)) j i k ∧
      up (vec (List.replicate n i)) {i, j, k} ≤ vec r :=
  transport_aux h3 _ S r rfl hr hj hk hn

/-- The packet's Corollary 4.3: with `NoType S j k`, if `j` and `k` are first letters of the
class of the run `r`, some word of the class begins with `j :: k`. -/
theorem pair_prefix {i j k : Θ} (h3 : ThreeDirections i j k) (h : NoType S j k) {r : List Θ}
    (hr : IsRun S r) (hj : FirstLetter S r j) (hk : FirstLetter S r k) :
    ∃ y, Flips S r (j :: k :: y) := by
  by_contra hn
  obtain ⟨n, w, hf, hF, -⟩ := transport h3 hr hj hk hn
  have hrun : IsRun S (List.replicate n i ++ w) := flips_isRun hr hf
  exact h _ ⟨List.replicate n i, isRun_of_prefix hrun (List.prefix_append _ _), rfl⟩ i hF

/-! ## Cancellation -/

/-- The normal form of a flip path from `j :: u` by its first letters. -/
private def CInv (T : VSys Θ) (i j k : Θ) (u w : List Θ) : Prop :=
  (∃ x, w = j :: x ∧ Flips (T.shift (vec [j])) u x) ∨
  (∃ x y, w = k :: x ∧ Flips (T.shift (vec [j])) u (k :: y) ∧
    Flips (T.shift (vec [k])) x (j :: y)) ∨
  (∃ x y, w = i :: x ∧ Flips (T.shift (vec [j])) u (i :: y) ∧
    Flips (T.shift (vec [i])) x (j :: y)) ∨
  (∃ x y w0, w = i :: x ∧ Flips (T.shift (vec [j])) u (k :: y) ∧ IsRun T (k :: j :: y) ∧
    Flips (T.shift (vec [k])) (j :: y) (i :: w0) ∧ Flips (T.shift (vec [i])) x (k :: w0))

section Cancel

variable {i j k : Θ} {n : ℕ}

/-- The exchange `i k → k i` from phases `j, i`. -/
private theorem case3k (h3 : ThreeDirections i j k)
    (IHj : ∀ (T : VSys Θ), NoType T j k → ∀ u v : List Θ, u.length < n →
      Flips T (j :: u) (j :: v) → Flips (T.shift (vec [j])) u v)
    (IHk : ∀ (T : VSys Θ), NoType T j k → ∀ u v : List Θ, u.length < n →
      Flips T (k :: u) (k :: v) → Flips (T.shift (vec [k])) u v)
    {T : VSys Θ} (hT : NoType T j k) {u y z : List Θ} (hr : IsRun T (j :: u))
    (hz : z.length < n) (hy1 : Flips (T.shift (vec [j])) u (i :: y))
    (hx : Flips (T.shift (vec [i])) (k :: z) (j :: y))
    (h1 : IsRun T (i :: k :: z)) (h2 : IsRun T (k :: i :: z)) :
    ∃ y', Flips (T.shift (vec [j])) u (k :: y') ∧
      Flips (T.shift (vec [k])) (i :: z) (j :: y') := by
  have hi1 : IsRun T [i] := isRun_of_prefix h1 (by simp)
  have hiT : NoType (T.shift (vec [i])) j k := noType_shift hT hi1
  have hkz : IsRun (T.shift (vec [i])) (k :: z) := isRun_shift_of_cons h1
  obtain ⟨w0, hpp⟩ := pair_prefix h3 hiT hkz ⟨y, hx⟩ ⟨z, ReflTransGen.refl⟩
  have hjkw : IsRun (T.shift (vec [i])) (j :: k :: w0) := flips_isRun hkz hpp
  -- the cube at the origin
  have hnil : IsRun T [] := isRun_of_prefix hr ⟨_, rfl⟩
  have lj : T.legal (vec [j]) := isRun_legal (isRun_of_prefix hr (by simp))
  have li : T.legal (vec [i]) := isRun_legal hi1
  have lk : T.legal (vec [k]) := isRun_legal (isRun_of_prefix h2 (by simp))
  have lik : T.legal (vec [i, k]) := isRun_legal (isRun_of_prefix h1 (by simp))
  have lij : T.legal (vec [i, j]) :=
    shift_legal_pair.mp (isRun_legal (isRun_of_prefix hjkw (by simp)))
  have lijk : T.legal (vec [i, j, k]) :=
    shift_legal_triple.mp (isRun_legal (isRun_of_prefix hjkw (by simp)))
  have ljk : T.legal (vec [j, k]) :=
    legal_of_noType (x := []) hT h3.ij.symm h3.ik h3.jk hnil lj li lk (legal_swap lij) lik
      (legal_swap3 lijk)
  -- `j :: y ~ j :: k :: w0` seen from `e i`, cancel `j`
  have hyl : y.length < n := by
    have := len_of_flips hx
    simp only [List.length_cons] at this
    omega
  have hb := IHj _ hiT y (k :: w0) hyl ((flips_symm hx).trans hpp)
  rw [shift_comm] at hb
  -- `u ~ i :: y ~ i :: k :: w0 ~ k :: i :: w0` seen from `e j`
  have hiy : IsRun (T.shift (vec [j])) (i :: y) := flips_isRun (isRun_shift_of_cons hr) hy1
  have hc1 : Flips (T.shift (vec [j])) (i :: y) (i :: k :: w0) :=
    lift_cons (isRun_of_prefix hiy (by simp)) hb
  have hikw : IsRun (T.shift (vec [j])) (i :: k :: w0) := flips_isRun hiy hc1
  have hc : Flips (T.shift (vec [j])) u (k :: i :: w0) :=
    (hy1.trans hc1).tail (flip_front h3.ik hikw (shift_legal_pair.mpr ljk))
  -- `k :: z ~ k :: j :: w0` seen from `e i`, cancel `k`
  have hd : Flips (T.shift (vec [i])) (k :: z) (k :: j :: w0) :=
    hpp.tail (flip_front h3.jk hjkw (shift_legal_pair.mpr lik))
  have he := IHk _ hiT z (j :: w0) hz hd
  rw [shift_comm] at he
  -- `i :: z ~ i :: j :: w0 ~ j :: i :: w0` seen from `e k`
  have hiz : IsRun (T.shift (vec [k])) (i :: z) := isRun_shift_of_cons h2
  have hf1 : Flips (T.shift (vec [k])) (i :: z) (i :: j :: w0) :=
    lift_cons (isRun_of_prefix hiz (by simp)) he
  have hijw : IsRun (T.shift (vec [k])) (i :: j :: w0) := flips_isRun hiz hf1
  exact ⟨i :: w0, hc, hf1.tail (flip_front h3.ij hijw (shift_legal_pair.mpr (legal_swap ljk)))⟩

/-- The exchange `i j → j i` from phases `j, k, i`. -/
private theorem case4j (h3 : ThreeDirections i j k)
    (IHj : ∀ (T : VSys Θ), NoType T j k → ∀ u v : List Θ, u.length < n →
      Flips T (j :: u) (j :: v) → Flips (T.shift (vec [j])) u v)
    (IHk : ∀ (T : VSys Θ), NoType T j k → ∀ u v : List Θ, u.length < n →
      Flips T (k :: u) (k :: v) → Flips (T.shift (vec [k])) u v)
    {T : VSys Θ} (hT : NoType T j k) {u y z w0 : List Θ} (hr : IsRun T (j :: u))
    (hu : u.length = n) (hz : z.length < n) (hy1 : Flips (T.shift (vec [j])) u (k :: y))
    (hyr : IsRun T (k :: j :: y)) (hjy : Flips (T.shift (vec [k])) (j :: y) (i :: w0))
    (hx : Flips (T.shift (vec [i])) (j :: z) (k :: w0))
    (h1 : IsRun T (i :: j :: z)) (h2 : IsRun T (j :: i :: z)) :
    Flips (T.shift (vec [j])) u (i :: z) := by
  have hi1 : IsRun T [i] := isRun_of_prefix h1 (by simp)
  have hiT : NoType (T.shift (vec [i])) j k := noType_shift hT hi1
  have hkT : NoType (T.shift (vec [k])) j k := noType_shift hT (isRun_of_prefix hyr (by simp))
  have hjz : IsRun (T.shift (vec [i])) (j :: z) := isRun_shift_of_cons h1
  obtain ⟨v0, hpp⟩ := pair_prefix h3 hiT hjz ⟨z, ReflTransGen.refl⟩ ⟨w0, hx⟩
  have hjkv : IsRun (T.shift (vec [i])) (j :: k :: v0) := flips_isRun hjz hpp
  have hkw : IsRun (T.shift (vec [i])) (k :: w0) := flips_isRun hjz hx
  have lik : T.legal (vec [i, k]) :=
    shift_legal_pair.mp (isRun_legal (isRun_of_prefix hkw (by simp)))
  -- `k :: w0 ~ k :: j :: v0` seen from `e i`, cancel `k`; `j :: z ~ j :: k :: v0`, cancel `j`
  have hk1 : Flips (T.shift (vec [i])) (k :: w0) (k :: j :: v0) :=
    (flips_symm hx).trans (hpp.tail (flip_front h3.jk hjkv (shift_legal_pair.mpr lik)))
  have hwl : w0.length < n := by
    have := len_of_flips hx
    simp only [List.length_cons] at this
    omega
  have hc1 := IHk _ hiT w0 (j :: v0) hwl hk1
  rw [shift_comm] at hc1
  have hc2 := IHj _ hiT z (k :: v0) hz hpp
  rw [shift_comm] at hc2
  -- `j :: y ~ i :: w0 ~ i :: j :: v0 ~ j :: i :: v0` seen from `e k`, cancel `j`
  have hjyr : IsRun (T.shift (vec [k])) (j :: y) := isRun_shift_of_cons hyr
  have hiw : IsRun (T.shift (vec [k])) (i :: w0) := flips_isRun hjyr hjy
  have hk2 : Flips (T.shift (vec [k])) (i :: w0) (i :: j :: v0) :=
    lift_cons (isRun_of_prefix hiw (by simp)) hc1
  have hijv : IsRun (T.shift (vec [k])) (i :: j :: v0) := flips_isRun hiw hk2
  have lkj : (T.shift (vec [k])).legal (vec [j]) := isRun_legal (isRun_of_prefix hjyr (by simp))
  have hk3 : Flips (T.shift (vec [k])) (j :: y) (j :: i :: v0) :=
    (hjy.trans hk2).tail (flip_front h3.ij hijv lkj)
  have hyl : y.length < n := by
    have := len_of_flips hy1
    simp only [List.length_cons] at this
    omega
  have hc3 := IHj _ hkT y (i :: v0) hyl hk3
  rw [shift_comm] at hc3
  -- `u ~ k :: y ~ k :: i :: v0 ~ i :: k :: v0 ~ i :: z` seen from `e j`
  have hky : IsRun (T.shift (vec [j])) (k :: y) := flips_isRun (isRun_shift_of_cons hr) hy1
  have hj1 : Flips (T.shift (vec [j])) (k :: y) (k :: i :: v0) :=
    lift_cons (isRun_of_prefix hky (by simp)) hc3
  have hkiv : IsRun (T.shift (vec [j])) (k :: i :: v0) := flips_isRun hky hj1
  have lji : (T.shift (vec [j])).legal (vec [i]) :=
    shift_legal_pair.mpr (isRun_legal (isRun_of_prefix h2 (by simp)))
  have hj2 : Flips (T.shift (vec [j])) u (i :: k :: v0) :=
    (hy1.trans hj1).tail (flip_front (Ne.symm h3.ik) hkiv lji)
  have hiz : IsRun (T.shift (vec [j])) (i :: z) := isRun_shift_of_cons h2
  have hj3 : Flips (T.shift (vec [j])) (i :: z) (i :: k :: v0) :=
    lift_cons (isRun_of_prefix hiz (by simp)) hc2
  exact hj2.trans (flips_symm hj3)

/-- One flip keeps the normal form. -/
private theorem cinv_step (h3 : ThreeDirections i j k)
    (IHj : ∀ (T : VSys Θ), NoType T j k → ∀ u v : List Θ, u.length < n →
      Flips T (j :: u) (j :: v) → Flips (T.shift (vec [j])) u v)
    (IHk : ∀ (T : VSys Θ), NoType T j k → ∀ u v : List Θ, u.length < n →
      Flips T (k :: u) (k :: v) → Flips (T.shift (vec [k])) u v)
    {T : VSys Θ} (hT : NoType T j k) {u w w' : List Θ} (hu : u.length = n)
    (hr : IsRun T (j :: u)) (hpath : Flips T (j :: u) w) (hflip : Flip T w w')
    (hI : CInv T i j k u w) : CInv T i j k u w' := by
  have hur : IsRun (T.shift (vec [j])) u := isRun_shift_of_cons hr
  have hlw : w.length = n + 1 := by
    rw [← len_of_flips hpath, List.length_cons, hu]
  rcases hI with ⟨x, rfl, hx⟩ | ⟨x, y, rfl, hy1, hx⟩ | ⟨x, y, rfl, hy1, hx⟩ |
    ⟨x, y, w0, rfl, hy1, hyr, hjy, hx⟩
  · -- one phase `j`
    rcases flip_cons_cases hflip with ⟨b, z, rfl, rfl, hab, h1, h2⟩ | ⟨x', rfl, hfx⟩
    · rcases h3.cover b with hb | hb | hb <;> subst b
      · exact Or.inr (Or.inr (Or.inl ⟨j :: z, z, rfl, hx, ReflTransGen.refl⟩))
      · exact absurd rfl hab
      · exact Or.inr (Or.inl ⟨j :: z, z, rfl, hx, ReflTransGen.refl⟩)
    · exact Or.inl ⟨x', rfl, hx.tail hfx⟩
  · -- phases `j, k`
    rcases flip_cons_cases hflip with ⟨b, z, rfl, rfl, hab, h1, h2⟩ | ⟨x', rfl, hfx⟩
    · have hz : z.length < n := by
        simp only [List.length_cons] at hlw
        omega
      rcases h3.cover b with hb | hb | hb <;> subst b
      · have hk1 : IsRun T [k] := isRun_of_prefix h1 (by simp)
        exact Or.inr (Or.inr (Or.inr ⟨k :: z, y, z, rfl, hy1,
          flips_isRun h1 (lift_cons hk1 hx), flips_symm hx, ReflTransGen.refl⟩))
      · have hkT : NoType (T.shift (vec [k])) j k :=
          noType_shift hT (isRun_of_prefix h1 (by simp))
        have hc := IHj _ hkT z y hz hx
        rw [shift_comm] at hc
        have hky : IsRun (T.shift (vec [j])) (k :: y) := flips_isRun hur hy1
        exact Or.inl ⟨k :: z, rfl,
          hy1.trans (flips_symm (lift_cons (isRun_of_prefix hky (by simp)) hc))⟩
      · exact absurd rfl hab
    · exact Or.inr (Or.inl ⟨x', y, rfl, hy1, ReflTransGen.head (flip_symm hfx) hx⟩)
  · -- phases `j, i`
    rcases flip_cons_cases hflip with ⟨b, z, rfl, rfl, hab, h1, h2⟩ | ⟨x', rfl, hfx⟩
    · have hz : z.length < n := by
        simp only [List.length_cons] at hlw
        omega
      rcases h3.cover b with hb | hb | hb <;> subst b
      · exact absurd rfl hab
      · have hiT : NoType (T.shift (vec [i])) j k :=
          noType_shift hT (isRun_of_prefix h1 (by simp))
        have hc := IHj _ hiT z y hz hx
        rw [shift_comm] at hc
        have hiy : IsRun (T.shift (vec [j])) (i :: y) := flips_isRun hur hy1
        exact Or.inl ⟨i :: z, rfl,
          hy1.trans (flips_symm (lift_cons (isRun_of_prefix hiy (by simp)) hc))⟩
      · obtain ⟨y', hy1', hx'⟩ := case3k h3 IHj IHk hT hr hz hy1 hx h1 h2
        exact Or.inr (Or.inl ⟨i :: z, y', rfl, hy1', hx'⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨x', y, rfl, hy1, ReflTransGen.head (flip_symm hfx) hx⟩))
  · -- phases `j, k, i`
    rcases flip_cons_cases hflip with ⟨b, z, rfl, rfl, hab, h1, h2⟩ | ⟨x', rfl, hfx⟩
    · have hz : z.length < n := by
        simp only [List.length_cons] at hlw
        omega
      rcases h3.cover b with hb | hb | hb <;> subst b
      · exact absurd rfl hab
      · exact Or.inl ⟨i :: z, rfl, case4j h3 IHj IHk hT hr hu hz hy1 hyr hjy hx h1 h2⟩
      · have hiT : NoType (T.shift (vec [i])) j k :=
          noType_shift hT (isRun_of_prefix h1 (by simp))
        have hc := IHk _ hiT z w0 hz hx
        rw [shift_comm] at hc
        have hS : IsRun (T.shift (vec [k])) [i] :=
          isRun_of_prefix (isRun_shift_of_cons h2) (by simp)
        exact Or.inr (Or.inl ⟨i :: z, y, rfl, hy1, (lift_cons hS hc).trans (flips_symm hjy)⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨x', y, w0, rfl, hy1, hyr, hjy,
        ReflTransGen.head (flip_symm hfx) hx⟩))

/-- Cancellation of `j` at length `n`, from cancellation of `j` and `k` at shorter lengths. -/
private theorem cancel_step (h3 : ThreeDirections i j k)
    (IHj : ∀ (T : VSys Θ), NoType T j k → ∀ u v : List Θ, u.length < n →
      Flips T (j :: u) (j :: v) → Flips (T.shift (vec [j])) u v)
    (IHk : ∀ (T : VSys Θ), NoType T j k → ∀ u v : List Θ, u.length < n →
      Flips T (k :: u) (k :: v) → Flips (T.shift (vec [k])) u v)
    (T : VSys Θ) (hT : NoType T j k) (u v : List Θ) (hu : u.length = n)
    (hf : Flips T (j :: u) (j :: v)) : Flips (T.shift (vec [j])) u v := by
  rcases flips_eq_or_isRun hf with e | hr
  · obtain rfl := (List.cons.inj e).2
    exact ReflTransGen.refl
  have key : ∀ w, Flips T (j :: u) w → CInv T i j k u w := by
    intro w hw
    induction hw with
    | refl => exact Or.inl ⟨u, rfl, ReflTransGen.refl⟩
    | tail hpath hflip ih => exact cinv_step h3 IHj IHk hT hu hr hpath hflip ih
  rcases key _ hf with ⟨x, e, hx⟩ | ⟨x, y, e, -⟩ | ⟨x, y, e, -⟩ | ⟨x, y, w0, e, -⟩
  · obtain rfl := (List.cons.inj e).2
    exact hx
  · exact absurd (List.cons.inj e).1 h3.jk
  · exact absurd (List.cons.inj e).1 (Ne.symm h3.ij)
  · exact absurd (List.cons.inj e).1 (Ne.symm h3.ij)

end Cancel

private theorem cancel_len {i j k : Θ} (h3 : ThreeDirections i j k) (n : ℕ) :
    ∀ (T : VSys Θ), NoType T j k → ∀ u v : List Θ, u.length = n →
      (Flips T (j :: u) (j :: v) → Flips (T.shift (vec [j])) u v) ∧
      (Flips T (k :: u) (k :: v) → Flips (T.shift (vec [k])) u v) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro T hT u v hu
  have IHj : ∀ (T : VSys Θ), NoType T j k → ∀ u v : List Θ, u.length < n →
      Flips T (j :: u) (j :: v) → Flips (T.shift (vec [j])) u v :=
    fun T hT u v hlt hf => (ih _ hlt T hT u v rfl).1 hf
  have IHk : ∀ (T : VSys Θ), NoType T j k → ∀ u v : List Θ, u.length < n →
      Flips T (k :: u) (k :: v) → Flips (T.shift (vec [k])) u v :=
    fun T hT u v hlt hf => (ih _ hlt T hT u v rfl).2 hf
  exact ⟨cancel_step h3 IHj IHk T hT u v hu,
    cancel_step h3.swap (fun T hT => IHk T (noType_comm.mpr hT))
      (fun T hT => IHj T (noType_comm.mpr hT)) T (noType_comm.mp hT) u v hu⟩

/-- The cancellation part of the packet's Theorem 4.1: with `NoType S j k`, first steps `j` and
`k` cancel. -/
theorem cancel_absent {i j k : Θ} (h3 : ThreeDirections i j k) (h : NoType S j k) :
    CancelDir S j ∧ CancelDir S k :=
  ⟨fun u v hf => (cancel_len h3 _ S h u v rfl).1 hf,
    fun u v hf => (cancel_len h3 _ S h u v rfl).2 hf⟩

end Minerva.Experiments.RunKoszul

/-- info: 'Minerva.Experiments.RunKoszul.ThreeDirections.swap' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.ThreeDirections.swap

/-- info: 'Minerva.Experiments.RunKoszul.fwdFailure_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.fwdFailure_comm

/-- info: 'Minerva.Experiments.RunKoszul.noType_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.noType_comm

/-- info: 'Minerva.Experiments.RunKoszul.noType_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.noType_shift

/-- info: 'Minerva.Experiments.RunKoszul.forwardCube_iff_forall_noType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.forwardCube_iff_forall_noType

/-- info: 'Minerva.Experiments.RunKoszul.exists_front_swap_of_flips_of_head_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.exists_front_swap_of_flips_of_head_ne

/-- info: 'Minerva.Experiments.RunKoszul.flips_tail_of_only_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.flips_tail_of_only_first

/-- info: 'Minerva.Experiments.RunKoszul.transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.transport

/-- info: 'Minerva.Experiments.RunKoszul.pair_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.pair_prefix

/-- info: 'Minerva.Experiments.RunKoszul.cancel_absent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.cancel_absent
