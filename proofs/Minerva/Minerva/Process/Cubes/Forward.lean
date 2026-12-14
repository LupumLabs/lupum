import Minerva.Process.Cubes.Local
import Mathlib.Tactic.Abel

/-! # Vector systems: the forward cube axiom gives cancellation and the upward diamond

`rightCancel_of_forward`: under Droste's forward cube axiom (`ForwardCube`) a last step cancels
(`RightCancel`). Also left cancellation (`flips_cancel_left`) and the upward diamond lemma
(`diamond_of_forward`, `upward_diamond`).

Residuals. `Resid S a w v`: `w = p ++ a :: t` with no `a` in `p`, `v = p ++ t`, and `a :: v` is a
run (every step of `p` stays legal when taken after `a`). A flip of `w` keeps a residual, up to one
flip of the system seen from `e a` (`resid_flip`); the forward cube axiom enters once, for a flip
inside `p`. So every run of the class of `a :: u` has a residual after `a`, in the class of `u`
seen from `e a` (`resid_flips`). Left cancellation and the diamond follow; right cancellation
follows by induction on the length, moving the origin to the first step.

In print: left cancellation and conditional joins, Dehornoy et al., Foundations of Garside
Theory, Prop. II.4.16 (4.17), whose cube condition on the edge presentation is `ForwardCube` (an
identification by hand, not checked here); right cancellation for concurrent automata, Bracho,
Droste and Kuske, Theoretical Computer Science 174 (1997), Prop. 2.10 (reported, not read by us).
The proofs here are independent of both. -/

namespace Minerva.Process.Cubes

open Relation

variable {Θ : Type*} [DecidableEq Θ]

/-! ## Vectors -/

theorem vec_nil : vec ([] : List Θ) = 0 := by
  funext i
  simp [vec]

theorem vec_append (u v : List Θ) : vec (u ++ v) = vec u + vec v := by
  funext i
  simp [vec, List.count_append]

theorem vec_cons (a : Θ) (u : List Θ) : vec (a :: u) = vec [a] + vec u :=
  vec_append [a] u

theorem vec_perm {u v : List Θ} (h : u.Perm v) : vec u = vec v :=
  funext fun i => h.count_eq i

theorem vec_cons_single (a : Θ) (u : List Θ) : vec (a :: u) = Pi.single a 1 + vec u := by
  funext i
  simp only [vec, List.count_cons, Pi.add_apply, Pi.single_apply]
  by_cases h : i = a
  · subst h; simp [add_comm]
  · simp [h, Ne.symm h]

/-- Equality of the vectors of two explicit words. -/
local macro "vec_eq" : tactic =>
  `(tactic| ((simp only [vec_cons_single, vec_append, vec_nil, add_zero, zero_add]) <;> abel))

/-- `x + 1_A` is the vector of a word to `x` followed by a duplicate-free word over `A`. -/
theorem up_eq_vec {u l : List Θ} {A : Finset Θ} (hl : l.Nodup) (hA : l.toFinset = A) :
    up (vec u) A = vec (u ++ l) := by
  funext i
  simp only [up, vec, List.count_append]
  by_cases hi : i ∈ A
  · have : i ∈ l := by rw [← hA] at hi; exact List.mem_toFinset.mp hi
    rw [if_pos hi, List.count_eq_one_of_mem hl this]
  · have : i ∉ l := fun h => hi (by rw [← hA]; exact List.mem_toFinset.mpr h)
    rw [if_neg hi, List.count_eq_zero_of_not_mem this, add_zero]

theorem up_add (x y : Θ → ℕ) (A : Finset Θ) : up (x + y) A = x + up y A := by
  funext i
  simp only [up, Pi.add_apply]
  split_ifs <;> omega

/-! ## Runs -/

variable {S : VSys Θ}

theorem isRun_append_singleton {u : List Θ} {x : Θ} :
    IsRun S (u ++ [x]) ↔ IsRun S u ∧ S.legal (vec (u ++ [x])) := by
  constructor
  · intro h
    exact ⟨isRun_of_prefix h (List.prefix_append _ _), isRun_legal h⟩
  · rintro ⟨h, hx⟩ z hz
    rw [List.inits_append, List.mem_append] at hz
    rcases hz with hz | hz
    · exact h z hz
    · simp only [List.inits, List.tail_cons, List.map_cons, List.map_nil, List.mem_singleton] at hz
      rw [hz]
      exact hx

/-- Replacing a prefix of a run by a run with the same steps keeps a run. -/
theorem isRun_append_perm {u u' v : List Θ} (h : IsRun S (u ++ v)) (h' : IsRun S u')
    (hp : u'.Perm u) : IsRun S (u' ++ v) := by
  intro z hz
  rw [List.inits_append, List.mem_append] at hz
  rcases hz with hz | hz
  · exact h' z hz
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hz
    have hl' : l <+: v := (List.mem_inits l v).mp (List.mem_of_mem_tail hl)
    have := h (u ++ l) ((List.mem_inits _ _).mpr ((List.prefix_append_right_inj u).mpr hl'))
    show S.legal (vec (u' ++ l))
    rwa [vec_append, vec_perm hp, ← vec_append]

theorem legal_of_vec_eq {u u' : List Θ} (h : S.legal (vec u)) (e : vec u = vec u') :
    S.legal (vec u') := e ▸ h

/-- A flip of the run `u ++ c :: d :: y`: only the vertex after `u ++ [d]` is new. -/
theorem isRun_swap {u y : List Θ} {c d : Θ} (h : IsRun S (u ++ c :: d :: y))
    (hd : S.legal (vec (u ++ [d]))) : IsRun S (u ++ d :: c :: y) := by
  have hu : IsRun S u := isRun_of_prefix h (List.prefix_append _ _)
  have hcd : IsRun S (u ++ [c, d]) := isRun_of_prefix h (by simp)
  have hp : (u ++ [d, c]).Perm (u ++ [c, d]) := (List.Perm.swap c d []).append_left u
  have hdc : IsRun S (u ++ [d, c]) := by
    have e : u ++ [d, c] = (u ++ [d]) ++ [c] := by simp
    rw [e, isRun_append_singleton]
    refine ⟨isRun_append_singleton.mpr ⟨hu, hd⟩, ?_⟩
    rw [← e]
    exact legal_of_vec_eq (isRun_legal hcd) (vec_perm hp.symm)
  have := isRun_append_perm (v := y) (by simpa using h) hdc hp
  simpa using this

/-! ## The system seen from a run -/

/-- The system seen from `x`: `y` is legal iff `x + y` is. -/
def VSys.shift (S : VSys Θ) (x : Θ → ℕ) : VSys Θ := ⟨fun y => S.legal (x + y)⟩

theorem shift_nil : S.shift (vec []) = S := by
  cases S
  simp [VSys.shift, vec_nil]

omit [DecidableEq Θ] in
theorem shift_shift (x y : Θ → ℕ) : (S.shift x).shift y = S.shift (x + y) := by
  simp only [VSys.shift, add_assoc]

theorem isRun_append_iff {z u : List Θ} :
    IsRun S (z ++ u) ↔ IsRun S z ∧ IsRun (S.shift (vec z)) u := by
  constructor
  · intro h
    refine ⟨isRun_of_prefix h (List.prefix_append _ _), fun l hl => ?_⟩
    have := h (z ++ l) ((List.mem_inits _ _).mpr
      ((List.prefix_append_right_inj z).mpr ((List.mem_inits _ _).mp hl)))
    show S.legal (vec z + vec l)
    rwa [← vec_append]
  · rintro ⟨hz, hu⟩ w hw
    rw [List.inits_append, List.mem_append] at hw
    rcases hw with hw | hw
    · exact hz w hw
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hw
      have := hu l (List.mem_of_mem_tail hl)
      show S.legal (vec (z ++ l))
      rw [vec_append]
      exact this

theorem flip_append_left {z u v : List Θ} (hz : IsRun S z) (h : Flip (S.shift (vec z)) u v) :
    Flip S (z ++ u) (z ++ v) := by
  cases h with
  | mk p w i j hij h1 h2 =>
    have := Flip.mk (S := S) (z ++ p) w i j hij
      (by rw [List.append_assoc]; exact isRun_append_iff.mpr ⟨hz, h1⟩)
      (by rw [List.append_assoc]; exact isRun_append_iff.mpr ⟨hz, h2⟩)
    simpa using this

theorem flips_append_left {z u v : List Θ} (hz : IsRun S z) (h : Flips (S.shift (vec z)) u v) :
    Flips S (z ++ u) (z ++ v) := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hf ih => exact ih.tail (flip_append_left hz hf)

/-- Flips of a prefix extend to flips of the run. -/
theorem flips_append_right {x x' l : List Θ} (hx : Flips S x x') (h : IsRun S (x ++ l)) :
    Flips S (x ++ l) (x' ++ l) := by
  have hx0 : IsRun S x := isRun_of_prefix h (List.prefix_append _ _)
  induction hx with
  | refl => exact ReflTransGen.refl
  | @tail y y' hxy hf ih =>
    have hy := flips_isRun hx0 hxy
    have h1 : IsRun S (y ++ l) := isRun_append_perm h hy (perm_of_vec (flips_vec hxy)).symm
    have h2 : IsRun S (y' ++ l) :=
      isRun_append_perm h (flip_isRun_right hf)
        (perm_of_vec ((flips_vec hxy).trans (flip_vec hf))).symm
    exact ih.tail (flip_append hf h1 h2)

theorem reached_shift {z : List Θ} (hz : IsRun S z) {y : Θ → ℕ}
    (h : Reached (S.shift (vec z)) y) :
    Reached S (vec z + y) := by
  obtain ⟨r, hr, rfl⟩ := h
  exact ⟨z ++ r, isRun_append_iff.mpr ⟨hz, hr⟩, vec_append z r⟩

theorem forwardCube_shift (h : ForwardCube S) {z : List Θ} (hz : IsRun S z) :
    ForwardCube (S.shift (vec z)) := by
  intro y hy a b c hab hbc hac hA
  show S.legal (vec z + up y {a, c})
  rw [← up_add]
  exact h _ (reached_shift hz hy) a b c hab hbc hac fun A hA' hne => by
    rw [up_add]
    exact hA A hA' hne

/-! ## The forward cube axiom on words -/

/-- If after the run `x` the steps `a`, `b`, `c`, `a b`, `b c`, `a b c` are legal, so is `a c`. -/
theorem forward_word (h : ForwardCube S) {x : List Θ} {a b c : Θ} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) (hx : IsRun S x) (ha : S.legal (vec (x ++ [a])))
    (hb : S.legal (vec (x ++ [b]))) (hc : S.legal (vec (x ++ [c])))
    (hab' : S.legal (vec (x ++ [a, b]))) (hbc' : S.legal (vec (x ++ [b, c])))
    (habc : S.legal (vec (x ++ [a, b, c]))) : S.legal (vec (x ++ [a, c])) := by
  have h0 : S.legal (vec (x ++ [])) := by rw [List.append_nil]; exact isRun_legal hx
  have key := h (vec x) ⟨x, hx, rfl⟩ a b c hab hbc hac
  rw [← up_eq_vec (A := {a, c}) (by simp [hac]) (by simp)]
  apply key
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

/-! ## Residuals -/

/-- `v` is the residual of `w` after `a`: `w = p ++ a :: t` with no `a` in `p`, `v = p ++ t`, and
`a :: v` is a run. -/
def Resid (S : VSys Θ) (a : Θ) (w v : List Θ) : Prop :=
  ∃ p t, w = p ++ a :: t ∧ a ∉ p ∧ v = p ++ t ∧ IsRun S (a :: v)

theorem isRun_shift_of_cons {a : Θ} {l : List Θ} (h : IsRun S (a :: l)) :
    IsRun (S.shift (vec [a])) l :=
  (isRun_append_iff (z := [a]) (u := l)).mp h |>.2

/-- One flip keeps a residual, up to one flip seen from `e a`. -/
theorem resid_flip (h : ForwardCube S) {a : Θ} {w w' v : List Θ} (hw : Resid S a w v)
    (hf : Flip S w w') :
    ∃ v', Resid S a w' v' ∧ (v' = v ∨ Flip (S.shift (vec [a])) v v') := by
  cases hf with
  | mk x y c d hcd h1 h2 =>
  obtain ⟨p, t, he, hap, rfl, hrun⟩ := hw
  rcases List.append_eq_append_iff.mp he with ⟨e, rfl, he2⟩ | ⟨e, rfl, he2⟩
  · rcases List.cons_eq_append_iff.mp he2 with ⟨rfl, he3⟩ | ⟨e1, rfl, he3⟩
    · -- the flip moves `a` to the right: `x ++ a :: d :: y`
      simp only [List.cons.injEq] at he3
      obtain ⟨rfl, rfl⟩ := he3
      refine ⟨(x ++ []) ++ d :: y, ⟨x ++ [d], y, by simp, ?_, by simp, hrun⟩, Or.inl rfl⟩
      simp only [List.append_nil] at hap
      simp [hap, hcd]
    · rcases List.cons_eq_append_iff.mp he3 with ⟨rfl, he4⟩ | ⟨e2, rfl, rfl⟩
      · -- the flip moves `a` to the left: `x ++ c :: a :: y`
        simp only [List.cons.injEq] at he4
        obtain ⟨rfl, rfl⟩ := he4
        refine ⟨(x ++ [c]) ++ t, ⟨x, c :: t, rfl, ?_, by simp, hrun⟩, Or.inl rfl⟩
        exact fun hm => hap (List.mem_append_left _ hm)
      · -- the flip is inside `p = x ++ c :: d :: e2`: the forward cube axiom
        have hca : c ≠ a := fun e => hap (by simp [e])
        have hda : d ≠ a := fun e => hap (by simp [e])
        have hx : IsRun S x := isRun_of_prefix h1 (List.prefix_append _ _)
        have hrun' : IsRun S ((a :: x) ++ c :: d :: (e2 ++ t)) := by simpa using hrun
        have hlx : ∀ l, a :: x ++ l <+: a :: x ++ c :: d :: (e2 ++ t) →
            S.legal (vec (a :: x ++ l)) := fun l hl => isRun_legal (isRun_of_prefix hrun' hl)
        have hd : S.legal (vec (x ++ [d, a])) :=
          forward_word h hcd.symm hca hda hx
            (isRun_legal (isRun_of_prefix h2 (show x ++ [d] <+: _ by simp)))
            (isRun_legal (isRun_of_prefix h1 (show x ++ [c] <+: _ by simp)))
            (legal_of_vec_eq (hlx [] (by simp)) (by vec_eq))
            (legal_of_vec_eq (isRun_legal (isRun_of_prefix h1 (show x ++ [c, d] <+: _ by simp)))
              (by vec_eq))
            (legal_of_vec_eq (hlx [c] (by simp)) (by vec_eq))
            (legal_of_vec_eq (hlx [c, d] (by simp)) (by vec_eq))
        have hrun2 : IsRun S ((a :: x) ++ d :: c :: (e2 ++ t)) :=
          isRun_swap hrun' (legal_of_vec_eq hd (by vec_eq))
        refine ⟨x ++ d :: c :: (e2 ++ t), ⟨x ++ d :: c :: e2, t, by simp, ?_, by simp, ?_⟩,
          Or.inr ?_⟩
        · simp only [List.mem_append, List.mem_cons, not_or] at hap ⊢
          tauto
        · simpa using hrun2
        · have := Flip.mk (S := S.shift (vec [a])) x (e2 ++ t) c d hcd
            (isRun_shift_of_cons (by simpa using hrun)) (isRun_shift_of_cons (by simpa using hrun2))
          simpa using this
  · rcases List.cons_eq_append_iff.mp he2 with ⟨rfl, he3⟩ | ⟨e', rfl, rfl⟩
    · -- again the flip moves `a` to the right
      simp only [List.cons.injEq] at he3
      obtain ⟨rfl, rfl⟩ := he3
      refine ⟨p ++ d :: y, ⟨p ++ [d], y, by simp, ?_, by simp, hrun⟩, Or.inl rfl⟩
      simp [hap, hcd]
    · -- the flip is after `a`: `x = p ++ a :: e'`
      have hrun' : IsRun S ((a :: (p ++ e')) ++ c :: d :: y) := by simpa using hrun
      have hd : S.legal (vec ((a :: (p ++ e')) ++ [d])) :=
        legal_of_vec_eq (isRun_legal (isRun_of_prefix h2 (show p ++ a :: e' ++ [d] <+: _ by simp)))
          (by vec_eq)
      have hrun2 := isRun_swap hrun' hd
      refine ⟨p ++ (e' ++ d :: c :: y),
        ⟨p, e' ++ d :: c :: y, by simp, hap, rfl, by simpa using hrun2⟩,
        Or.inr ?_⟩
      have := Flip.mk (S := S.shift (vec [a])) (p ++ e') y c d hcd
        (isRun_shift_of_cons (by simpa using hrun)) (isRun_shift_of_cons (by simpa using hrun2))
      simpa using this

/-- Every run of the class of `a :: u` has a residual after `a`, in the class of `u` seen from
`e a`. -/
theorem resid_flips (h : ForwardCube S) {a : Θ} {u w : List Θ} (hu : IsRun S (a :: u))
    (hf : Flips S (a :: u) w) : ∃ v, Resid S a w v ∧ Flips (S.shift (vec [a])) u v := by
  induction hf with
  | refl => exact ⟨u, ⟨[], u, rfl, by simp, rfl, hu⟩, ReflTransGen.refl⟩
  | tail _ hf ih =>
    obtain ⟨v, hv, hfl⟩ := ih
    obtain ⟨v', hv', h'⟩ := resid_flip h hv hf
    refine ⟨v', hv', ?_⟩
    rcases h' with rfl | h'
    · exact hfl
    · exact hfl.tail h'

/-- A letter whose ladder is legal moves to the front by flips. -/
theorem flips_ladder {a : Θ} {p : List Θ} :
    ∀ {t : List Θ}, a ∉ p → IsRun S (p ++ a :: t) →
    IsRun S (a :: (p ++ t)) → Flips S (p ++ a :: t) (a :: (p ++ t)) := by
  induction p using List.reverseRecOn with
  | nil => intro t _ _ _; exact ReflTransGen.refl
  | append_singleton p c ih =>
    intro t hap h1 h2
    have hca : c ≠ a := fun e => hap (by simp [e])
    have hap' : a ∉ p := fun hm => hap (List.mem_append_left _ hm)
    have h1' : IsRun S (p ++ c :: a :: t) := by simpa using h1
    have hpa : S.legal (vec (p ++ [a])) :=
      legal_of_vec_eq (isRun_legal (isRun_of_prefix h2 (show a :: p <+: _ by simp))) (by vec_eq)
    have h3 : IsRun S (p ++ a :: c :: t) := isRun_swap h1' hpa
    have step : Flip S (p ++ c :: a :: t) (p ++ a :: c :: t) := Flip.mk p t c a hca h1' h3
    have rest := ih (t := c :: t) hap' h3 (by simpa using h2)
    have := (ReflTransGen.single step).trans rest
    simpa using this

/-- The front lemma: in the class of `a :: u` every run moves its first `a` to the front. -/
theorem front_of_forward (h : ForwardCube S) {a : Θ} {u w : List Θ} (hu : IsRun S (a :: u))
    (hf : Flips S (a :: u) w) :
    ∃ p t, w = p ++ a :: t ∧ a ∉ p ∧ Flips S w (a :: (p ++ t)) ∧
      Flips (S.shift (vec [a])) u (p ++ t) := by
  obtain ⟨v, ⟨p, t, rfl, hap, rfl, hrun⟩, hfl⟩ := resid_flips h hu hf
  exact ⟨p, t, rfl, hap, flips_ladder hap (flips_isRun hu hf) hrun, hfl⟩

/-! ## Left cancellation -/

theorem flips_cancel_cons (h : ForwardCube S) {a : Θ} {u v : List Θ} (hu : IsRun S (a :: u))
    (hf : Flips S (a :: u) (a :: v)) : Flips (S.shift (vec [a])) u v := by
  obtain ⟨v', ⟨p, t, he, hap, rfl, -⟩, hfl⟩ := resid_flips h hu hf
  cases p with
  | nil =>
    simp only [List.nil_append, List.cons.injEq, true_and] at he
    subst he
    simpa using hfl
  | cons b p =>
    simp only [List.cons_append, List.cons.injEq] at he
    simp [he.1] at hap

/-- Left cancellation: flips between two runs with a common prefix `z` are flips seen from `z`. -/
theorem flips_cancel_left (h : ForwardCube S) {z u v : List Θ} (hu : IsRun S (z ++ u))
    (hf : Flips S (z ++ u) (z ++ v)) : Flips (S.shift (vec z)) u v := by
  induction z generalizing S with
  | nil => rw [shift_nil]; simpa using hf
  | cons a z ih =>
    have ha : IsRun S [a] := isRun_of_prefix hu (by simp)
    have h1 := flips_cancel_cons h (u := z ++ u) (v := z ++ v) hu hf
    have h2 := ih (forwardCube_shift h ha) (isRun_shift_of_cons hu) h1
    rwa [shift_shift, ← vec_cons] at h2

/-! ## The upward diamond -/

/-- If `x ++ [a]` and `x ++ [b]` are prefixes of the class of `r`, `a ≠ b`, the square at `x` is
legal and `x ++ [a, b]` is a prefix of the class. -/
theorem diamond_of_forward (h : ForwardCube S) {r x : List Θ} {a b : Θ} (hab : a ≠ b)
    (hr : IsRun S r) (ha : Below S (x ++ [a]) r) (hb : Below S (x ++ [b]) r) :
    IsRun S (x ++ [a, b]) ∧ IsRun S (x ++ [b, a]) ∧ Below S (x ++ [a, b]) r := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  have hu1 : IsRun S (x ++ a :: u) := by simpa using flips_isRun hr (flips_symm hu)
  have hv1 : IsRun S (x ++ b :: v) := by simpa using flips_isRun hr (flips_symm hv)
  have hx : IsRun S x := isRun_of_prefix hu1 (List.prefix_append _ _)
  have hf : Flips S (x ++ a :: u) (x ++ b :: v) := by simpa using hu.trans (flips_symm hv)
  have hF := forwardCube_shift h hx
  have hc := flips_cancel_left h hu1 hf
  have hau : IsRun (S.shift (vec x)) (a :: u) := (isRun_append_iff.mp hu1).2
  obtain ⟨w, ⟨p, t, he, hap, rfl, hrun⟩, hfl⟩ := resid_flips hF hau hc
  cases p with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at he
    exact absurd he.1.symm hab
  | cons b' p =>
    simp only [List.cons_append, List.cons.injEq] at he
    obtain ⟨rfl, -⟩ := he
    have hxab : IsRun S (x ++ a :: b :: (p ++ t)) := by
      simpa using isRun_append_iff.mpr ⟨hx, hrun⟩
    have h1 : IsRun S (x ++ [a, b]) := isRun_of_prefix hxab (by simp)
    refine ⟨h1, ?_, ⟨p ++ t, ?_⟩⟩
    · have hxb : IsRun S (x ++ [b]) := isRun_of_prefix hv1 (by simp)
      have e : x ++ [b, a] = (x ++ [b]) ++ [a] := by simp
      rw [e, isRun_append_singleton]
      exact ⟨hxb, legal_of_vec_eq (isRun_legal h1) (by vec_eq)⟩
    · have ha1 : IsRun (S.shift (vec x)) [a] := isRun_of_prefix hau (by simp)
      have l1 := flips_append_left hx (flips_append_left ha1 hfl)
      have l1' : Flips S (x ++ a :: u) (x ++ a :: b :: (p ++ t)) := by simpa using l1
      have hu' : Flips S (x ++ a :: u) r := by simpa using hu
      have := (flips_symm l1').trans hu'
      simpa using this

/-- The diamond with the second prefix replaced by an equivalent one: if `x ++ a :: u` and
`x' ++ b :: v` are joined by flips, `x` and `x'` too, and `a ≠ b`, then the square at `x` is legal
and the class has a run beginning with `x ++ [a, b]`. -/
theorem upward_diamond (h : ForwardCube S) {x x' u v : List Θ} {a b : Θ} (hab : a ≠ b)
    (h1 : IsRun S (x ++ a :: u)) (hx : Flips S x x') (hf : Flips S (x ++ a :: u) (x' ++ b :: v)) :
    IsRun S (x ++ [a, b]) ∧ IsRun S (x ++ [b, a]) ∧
      ∃ w, Flips S (x ++ a :: b :: w) (x ++ a :: u) := by
  have hx0 : IsRun S x := isRun_of_prefix h1 (List.prefix_append _ _)
  have h2 : IsRun S (x' ++ b :: v) := flips_isRun h1 hf
  have h2' : IsRun S (x ++ b :: v) :=
    isRun_append_perm h2 hx0 (perm_of_vec (flips_vec hx))
  have hb : Below S (x ++ [b]) (x ++ a :: u) :=
    ⟨v, by simpa using (flips_append_right hx h2').trans (flips_symm hf)⟩
  have ha : Below S (x ++ [a]) (x ++ a :: u) := ⟨u, by simpa using ReflTransGen.refl⟩
  obtain ⟨r1, r2, w, hw⟩ := diamond_of_forward h hab h1 ha hb
  exact ⟨r1, r2, w, by simpa using hw⟩

/-! ## Right cancellation -/

theorem vec_eq_of_append {r q : List Θ} {i : Θ} (h : vec (r ++ [i]) = vec (q ++ [i])) :
    vec r = vec q := by
  rw [vec_append, vec_append] at h
  exact add_right_cancel h

theorem rightCancel_aux :
    ∀ (n : ℕ) (S : VSys Θ), ForwardCube S → ∀ (r q : List Θ) (i : Θ),
    r.length = n → IsRun S (r ++ [i]) → IsRun S (q ++ [i]) → Flips S (r ++ [i]) (q ++ [i]) →
      Flips S r q := by
  intro n
  induction n with
  | zero =>
    intro S _ r q i hn _ _ hf
    obtain rfl : r = [] := List.length_eq_zero_iff.mp hn
    have hv := vec_eq_of_append (flips_vec hf)
    obtain rfl : q = [] := List.Perm.eq_nil (perm_of_vec hv).symm
    exact ReflTransGen.refl
  | succ n ih =>
    intro S h r q i hn h1 h2 hf
    obtain ⟨a, r', rfl⟩ : ∃ a r', r = a :: r' := by
      cases r with
      | nil => simp at hn
      | cons a r' => exact ⟨a, r', rfl⟩
    have hv := vec_eq_of_append (flips_vec hf)
    have haq : a ∈ q := by
      have := congrFun hv a
      simp only [vec] at this
      exact List.count_pos_iff.mp (by rw [← this]; simp)
    have h1' : IsRun S (a :: (r' ++ [i])) := by simpa using h1
    obtain ⟨v, ⟨p, t, he, hap, rfl, hrun⟩, hfl⟩ :=
      resid_flips h h1' (by simpa using hf)
    obtain ⟨t', rfl, rfl⟩ : ∃ t', t = t' ++ [i] ∧ q = p ++ a :: t' := by
      rcases List.eq_nil_or_concat t with rfl | ⟨t', j, rfl⟩
      · obtain ⟨rfl, -⟩ := List.append_inj' he rfl
        exact absurd haq hap
      · have he' : q ++ [i] = (p ++ a :: t') ++ [j] := by simpa using he
        obtain ⟨rfl, hij⟩ := List.append_inj' he' rfl
        simp only [List.cons.injEq, and_true] at hij
        subst hij
        exact ⟨t', by simp, rfl⟩
    have ha : IsRun S [a] := isRun_of_prefix h1 (by simp)
    have hc := ih (S.shift (vec [a])) (forwardCube_shift h ha) r' (p ++ t') i (by simpa using hn)
      (isRun_shift_of_cons h1') (isRun_shift_of_cons (by simpa using hrun)) (by simpa using hfl)
    have lift : Flips S (a :: r') (a :: (p ++ t')) := flips_append_left (z := [a]) ha hc
    have lad : Flips S (p ++ a :: t') (a :: (p ++ t')) :=
      flips_ladder hap (isRun_of_prefix h2 (by simp)) (isRun_of_prefix hrun (by simp))
    exact lift.trans (flips_symm lad)

variable (S) in
/-- The forward cube axiom gives right cancellation. -/
theorem rightCancel_of_forward (h : ForwardCube S) : RightCancel S :=
  fun r q i h1 h2 hf => rightCancel_aux r.length S h r q i rfl h1 h2 hf

end Minerva.Process.Cubes

/-- info: 'Minerva.Process.Cubes.vec_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.vec_nil

/-- info: 'Minerva.Process.Cubes.vec_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.vec_append

/-- info: 'Minerva.Process.Cubes.vec_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.vec_cons

/-- info: 'Minerva.Process.Cubes.vec_perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.vec_perm

/-- info: 'Minerva.Process.Cubes.vec_cons_single' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.vec_cons_single

/-- info: 'Minerva.Process.Cubes.up_eq_vec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.up_eq_vec

/-- info: 'Minerva.Process.Cubes.up_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.up_add

/-- info: 'Minerva.Process.Cubes.isRun_append_singleton' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.isRun_append_singleton

/-- info: 'Minerva.Process.Cubes.isRun_append_perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.isRun_append_perm

/-- info: 'Minerva.Process.Cubes.legal_of_vec_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.legal_of_vec_eq

/-- info: 'Minerva.Process.Cubes.isRun_swap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.isRun_swap

/-- info: 'Minerva.Process.Cubes.shift_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.shift_nil

/-- info: 'Minerva.Process.Cubes.shift_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.shift_shift

/-- info: 'Minerva.Process.Cubes.isRun_append_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.isRun_append_iff

/-- info: 'Minerva.Process.Cubes.flip_append_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.flip_append_left

/-- info: 'Minerva.Process.Cubes.flips_append_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.flips_append_left

/-- info: 'Minerva.Process.Cubes.flips_append_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.flips_append_right

/-- info: 'Minerva.Process.Cubes.reached_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.reached_shift

/-- info: 'Minerva.Process.Cubes.forwardCube_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.forwardCube_shift

/-- info: 'Minerva.Process.Cubes.forward_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.forward_word

/-- info: 'Minerva.Process.Cubes.isRun_shift_of_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.isRun_shift_of_cons

/-- info: 'Minerva.Process.Cubes.resid_flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.resid_flip

/-- info: 'Minerva.Process.Cubes.resid_flips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.resid_flips

/-- info: 'Minerva.Process.Cubes.flips_ladder' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.flips_ladder

/-- info: 'Minerva.Process.Cubes.front_of_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.front_of_forward

/-- info: 'Minerva.Process.Cubes.flips_cancel_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.flips_cancel_cons

/-- info: 'Minerva.Process.Cubes.flips_cancel_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.flips_cancel_left

/-- info: 'Minerva.Process.Cubes.diamond_of_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.diamond_of_forward

/-- info: 'Minerva.Process.Cubes.upward_diamond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.upward_diamond

/-- info: 'Minerva.Process.Cubes.vec_eq_of_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.vec_eq_of_append

/-- info: 'Minerva.Process.Cubes.rightCancel_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.rightCancel_aux

/-- info: 'Minerva.Process.Cubes.rightCancel_of_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.rightCancel_of_forward
