import Minerva.Process.Cubes.ChordalAll
import Minerva.Process.Cubes.Three

/-! # Vector systems: tables of the count recursion, and elimination orders

## The question

A program fills a table by the alternating sum over the legal cubes below each vector and checks
the local hypotheses of the count. What must such a program establish, stated without reference
to the program, for its table to count run classes?

## What the module owns

* `IsEulerTable S f`: `f` satisfies the count recursion; one at a legal origin, zero at an
  illegal one, and at every other vector the alternating sum over the legal cubes below it.
* `chord_of_elimination`, `chordalAt_of_elimination`: an order in which the later neighbours of
  every vertex are pairwise adjacent (a perfect elimination order) gives a chord in every cycle of
  at least four letters, so a checker for chordality may remove simplicial vertices instead of
  looking at cycles.
* `classes_origin`, `isEulerTable_unique`, `isEulerTable_congr`, `isEulerTable_classes`,
  `eulerTable_eq_classes`, `eulerTable_eq_classes_of_chordal`, `eulerTable_eq_classes_three`.

## The answer

A table satisfying the recursion, where the recursion theorem `I2` holds. The recursion has one
solution (`isEulerTable_unique`), determined below a target by the legal vectors below it
(`isEulerTable_congr`); under `I2` the class count is one (`isEulerTable_classes`), so every
table counts classes (`eulerTable_eq_classes`). That holds under the top-filling axiom with
chordal pair graphs (`eulerTable_eq_classes_of_chordal`) and with three threads under the
top-filling axiom alone (`eulerTable_eq_classes_three`). A perfect elimination order of the pair
graph at every legal vector certifies chordality (`chordalAt_of_elimination`).

* Elimination orders. The letter of least rank on a cycle of at least four letters has its two
  cycle neighbours of larger rank and distinct, so they are adjacent: with `p` the letter before
  it, the chord joins `p` and `p + 2`, which are not consecutive since the cycle has at least four
  letters.
* Tables. By strong induction on the sum of the coordinates: a legal cube below `t` only reads
  legality below `t`, and its foot has a smaller sum.

## Not claimed

* No program is verified here.
-/

namespace Minerva.Process.Cubes

/-! ## Elimination orders -/

section Elimination

/-- On a cycle of `n + 4` letters, a step of `k` places with `0 < k < n + 4` moves. -/
theorem fin_add_ofNat_ne {n : ℕ} (x : Fin (n + 4)) {k : ℕ} (h0 : 0 < k) (hk : k < n + 4) :
    x + Fin.ofNat (n + 4) k ≠ x := by
  intro e
  have e' : Fin.ofNat (n + 4) k = 0 := add_left_cancel (e.trans (add_zero x).symm)
  have := congrArg Fin.val e'
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt hk, Fin.val_zero] at this
  omega

/-- A perfect elimination order gives a chord in every cycle of length at least four: the
letter of least rank on the cycle has its two cycle neighbours adjacent. -/
theorem chord_of_elimination {α : Type*} {R : α → α → Prop} (rank : α → ℕ)
    (hinj : Function.Injective rank)
    (hsimp : ∀ v a b, R v a → R v b → rank v < rank a → rank v < rank b → a ≠ b → R a b)
    (n : ℕ) (c : Fin (n + 4) → α) (hc : Function.Injective c)
    (hadj : ∀ i : Fin (n + 4), R (c i) (c (i + 1))) (hsym : ∀ x y, R x y → R y x) :
    ∃ i j : Fin (n + 4), j ≠ i ∧ j ≠ i + 1 ∧ i ≠ j + 1 ∧ R (c i) (c j) := by
  obtain ⟨i, -, hmin⟩ :=
    Finset.exists_min_image Finset.univ (fun k => rank (c k)) Finset.univ_nonempty
  obtain ⟨p, rfl⟩ : ∃ p : Fin (n + 4), p + 1 = i := ⟨i - 1, sub_add_cancel i 1⟩
  have lt : ∀ k, k ≠ p + 1 → rank (c (p + 1)) < rank (c k) := fun k hk =>
    lt_of_le_of_ne (hmin k (Finset.mem_univ _)) fun e => hk (hc (hinj e)).symm
  have n1 : ∀ x : Fin (n + 4), x + 1 ≠ x := fun x =>
    fin_add_ofNat_ne x (k := 1) (by omega) (by omega)
  have n2 : ∀ x : Fin (n + 4), x + 1 + 1 ≠ x := fun x => by
    rw [add_assoc, show (1 + 1 : Fin (n + 4)) = Fin.ofNat (n + 4) 2 from
      Fin.ext (by simp [Fin.val_add])]
    exact fin_add_ofNat_ne x (k := 2) (by omega) (by omega)
  have n3 : ∀ x : Fin (n + 4), x + 1 + 1 + 1 ≠ x := fun x => by
    rw [add_assoc, add_assoc, show (1 + (1 + 1) : Fin (n + 4)) = Fin.ofNat (n + 4) 3 from
      Fin.ext (by simp [Fin.val_add])]
    exact fin_add_ofNat_ne x (k := 3) (by omega) (by omega)
  have ha : R (c (p + 1)) (c (p + 1 + 1)) := hadj _
  have hb : R (c (p + 1)) (c p) := hsym _ _ (hadj p)
  refine ⟨p, p + 1 + 1, n2 p, n1 (p + 1), fun e => n3 p e.symm, ?_⟩
  exact hsimp _ _ _ hb ha (lt _ fun e => n1 p e.symm) (lt _ (n1 (p + 1)))
    fun e => n2 p (hc e).symm

end Elimination

variable {Θ : Type*} [DecidableEq Θ]

/-- A perfect elimination order of the pair graph at the origin makes it chordal. -/
theorem chordalAt_of_elimination (S : VSys Θ) (rank : Θ → ℕ) (hinj : Function.Injective rank)
    (hsimp : ∀ v a b, PairAdj S v a → PairAdj S v b → rank v < rank a → rank v < rank b →
      a ≠ b → PairAdj S a b) : ChordalAt S :=
  fun n c hc hadj =>
    chord_of_elimination rank hinj hsimp n c hc hadj fun _ _ h => pairAdj_symm h

/-! ## Tables of the count recursion -/

open Classical in
/-- `f` satisfies the count recursion: one at a legal origin, zero at an illegal one, and at
every other vector the alternating sum over the legal cubes below it. -/
def IsEulerTable [Fintype Θ] (S : VSys Θ) (f : (Θ → ℕ) → ℤ) : Prop :=
  f (fun _ => 0) = (if S.legal (fun _ => 0) then 1 else 0) ∧
    ∀ t : Θ → ℕ, t ≠ (fun _ => 0) →
      f t = ∑ A ∈ (Finset.univ : Finset (Finset Θ)).filter fun A => A.Nonempty ∧ Cube S t A,
        (-1) ^ (A.card + 1) * f (down t A)

variable (S : VSys Θ)

open Classical in
/-- One class at a legal origin, none at an illegal one. -/
theorem classes_origin :
    classes S (fun _ => 0) = if S.legal (fun _ => 0) then 1 else 0 := by
  by_cases h : S.legal (fun _ => 0)
  · rw [if_pos h]
    exact classes_zero h
  · rw [if_neg h]
    exact classes_eq_zero h _

/-- A nonempty legal cube has a foot of smaller coordinate sum. -/
theorem sum_down_lt [Fintype Θ] {t : Θ → ℕ} {A : Finset Θ} (hA : A.Nonempty)
    (hpos : ∀ i ∈ A, 0 < t i) : ∑ i, down t A i < ∑ i, t i := by
  obtain ⟨a, ha⟩ := hA
  refine Finset.sum_lt_sum (fun i _ => down_le t A i) ⟨a, Finset.mem_univ _, ?_⟩
  have := hpos a ha
  simp only [down, if_pos ha]
  omega

/-- The recursion determines the table below a target from the legal vectors below it: two
systems with the same legal vectors below `t` have the same value at `t`. -/
theorem isEulerTable_congr [Fintype Θ] {S' : VSys Θ} {f g : (Θ → ℕ) → ℤ}
    (hf : IsEulerTable S f) (hg : IsEulerTable S' g) (t : Θ → ℕ)
    (h : ∀ x, (∀ i, x i ≤ t i) → (S.legal x ↔ S'.legal x)) : f t = g t := by
  classical
  obtain ⟨hf0, hfs⟩ := hf
  obtain ⟨hg0, hgs⟩ := hg
  suffices H : ∀ m (t : Θ → ℕ), ∑ i, t i = m →
      (∀ x, (∀ i, x i ≤ t i) → (S.legal x ↔ S'.legal x)) → f t = g t from H _ t rfl h
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro t hm h
  by_cases ht : t = fun _ => 0
  · subst ht
    have h0 := h (fun _ => 0) fun i => le_refl _
    rw [hf0, hg0]
    by_cases hl : S.legal (fun _ => 0)
    · rw [if_pos hl, if_pos (h0.mp hl)]
    · rw [if_neg hl, if_neg fun hl' => hl (h0.mpr hl')]
  · rw [hfs t ht, hgs t ht]
    have hcube : ∀ A, Cube S t A ↔ Cube S' t A := fun A =>
      and_congr Iff.rfl (forall_congr' fun B => imp_congr_right fun _ =>
        h _ fun i => down_le t B i)
    refine Finset.sum_congr (Finset.filter_congr fun A _ => and_congr Iff.rfl (hcube A))
      fun A hA => ?_
    obtain ⟨hne, hc⟩ := (Finset.mem_filter.mp hA).2
    rw [ih _ (hm ▸ sum_down_lt hne hc.1) (down t A) rfl fun x hx =>
      h x fun i => (hx i).trans (down_le t A i)]

/-- The count recursion has one solution. -/
theorem isEulerTable_unique [Fintype Θ] {f g : (Θ → ℕ) → ℤ} (hf : IsEulerTable S f)
    (hg : IsEulerTable S g) : f = g :=
  funext fun t => isEulerTable_congr S hf hg t fun _ _ => Iff.rfl

/-- Under `I2` the class count is the table. -/
theorem isEulerTable_classes [Fintype Θ] (h : I2 S) :
    IsEulerTable S fun t => (classes S t : ℤ) := by
  unfold IsEulerTable
  refine ⟨?_, fun t ht => h t ht⟩
  dsimp only
  rw [classes_origin]
  split_ifs <;> simp

/-- Under `I2` a table of the count recursion counts the classes. -/
theorem eulerTable_eq_classes [Fintype Θ] (h : I2 S) {f : (Θ → ℕ) → ℤ}
    (hf : IsEulerTable S f) (t : Θ → ℕ) : f t = classes S t :=
  congrFun (isEulerTable_unique S hf (isEulerTable_classes S h)) t

/-- Top-filling axiom and chordal pair graphs: a table of the count recursion counts the
classes. -/
theorem eulerTable_eq_classes_of_chordal [Fintype Θ] (cube : CubeAxiom S) (ch : Chordal S)
    {f : (Θ → ℕ) → ℤ} (hf : IsEulerTable S f) (t : Θ → ℕ) : f t = classes S t :=
  eulerTable_eq_classes S (I2_of_chordal S cube ch) hf t

/-- Three threads and the top-filling axiom: a table of the count recursion counts the classes. -/
theorem eulerTable_eq_classes_three (S : VSys (Fin 3)) (cube : CubeAxiom S)
    {f : (Fin 3 → ℕ) → ℤ} (hf : IsEulerTable S f) (t : Fin 3 → ℕ) : f t = classes S t :=
  eulerTable_eq_classes S (I2_of_cubeAxiom_three S cube) hf t

end Minerva.Process.Cubes

/-- info: 'Minerva.Process.Cubes.fin_add_ofNat_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.fin_add_ofNat_ne

/-- info: 'Minerva.Process.Cubes.chord_of_elimination' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.chord_of_elimination

/-- info: 'Minerva.Process.Cubes.chordalAt_of_elimination' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.chordalAt_of_elimination

/-- info: 'Minerva.Process.Cubes.classes_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.classes_origin

/-- info: 'Minerva.Process.Cubes.sum_down_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.sum_down_lt

/-- info: 'Minerva.Process.Cubes.isEulerTable_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.isEulerTable_congr

/-- info: 'Minerva.Process.Cubes.isEulerTable_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.isEulerTable_unique

/-- info: 'Minerva.Process.Cubes.isEulerTable_classes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.isEulerTable_classes

/-- info: 'Minerva.Process.Cubes.eulerTable_eq_classes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.eulerTable_eq_classes

/-- info: 'Minerva.Process.Cubes.eulerTable_eq_classes_of_chordal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.eulerTable_eq_classes_of_chordal

/-- info: 'Minerva.Process.Cubes.eulerTable_eq_classes_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.eulerTable_eq_classes_three
