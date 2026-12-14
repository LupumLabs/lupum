import Minerva.Process.Cubes.Local
import Mathlib.Algebra.BigOperators.Fin

/-! # Vector systems: three exhibits against the top-filling axiom, kernel-checked

Three one-step boxes satisfy `CubeAxiom` (three legal squares at a vector close to a cube):
in `box100` the forward axiom holds and `I1` fails; in `box110` the forward axiom and `I3`
fail; in `fourCycle` `I2` fails. So `CubeAxiom` gives none of `ForwardCube`, `I1`, `I3`, `I2`,
and `ForwardCube` does not give `I1`.

Tools for one-step boxes: Boolean checkers for legality, runs and move-minimality, an
enumeration of the runs of a given length, and rounds of flips from one run. A class count
is one when every enumerated run to the target is reached from one run. The checks run in
the kernel (`decide +kernel`). Public for `Collinear` and `JoinsExhibit`: the checkers `legalB`,
`runB`, `reach` and the theorems `legalB_iff`, `runB_iff`, `flips_of_reach`, `cube_box_iff`,
`box_cubeAxiom`.

* `box100`: `012` respects the dependence order of the class of `102` (empty: no step is
  before another in both `102` and `201`) and is not a run.
* `box110`: at `0` with `a, b, c = 0, 2, 1` the only illegal vertex is `110`; `120` is
  move-minimal and `021` is a smaller run of its class.
* `fourCycle`: one class at `1111`; eight nonempty legal cubes below it (four steps, four
  squares), each with one class below, so the signed sum is `4 - 4 = 0`. Its path space to
  `1111` is a circle up to homotopy by Ziemiański 2016, Prop. 5.3 (numbering of arXiv
  1502.04498v1); the hypothesis of that proposition was checked by finite search, not here. -/

namespace Minerva.Process.Cubes

open Relation

section Tools

variable {Θ : Type*} [DecidableEq Θ] {S : VSys Θ}

private theorem isRun_of_append {s w : List Θ} (h : IsRun S (s ++ w)) : IsRun S s :=
  fun u hu => h u ((List.mem_inits _ _).mpr
    (((List.mem_inits _ _).mp hu).trans (List.prefix_append s w)))

private theorem flip_props {a b : List Θ} (h : Flip S a b) :
    IsRun S a ∧ IsRun S b ∧ vec a = vec b := by
  obtain ⟨u, w, i, j, _, h1, h2⟩ := h
  exact ⟨h1, h2, funext fun x => ((List.Perm.swap j i w).append_left u).count_eq x⟩

private theorem flips_class {t : Θ → ℕ} (a : RunsTo S t) {q : List Θ} (h : Flips S a.1 q) :
    ∃ hq : IsRun S q ∧ vec q = t, (Quot.mk _ a : Class S t) = Quot.mk _ ⟨q, hq⟩ := by
  induction h with
  | refl => exact ⟨a.2, rfl⟩
  | tail _ hf ih =>
    obtain ⟨hq, he⟩ := ih
    obtain ⟨-, h2, hv⟩ := flip_props hf
    exact ⟨⟨h2, hv.symm.trans hq.2⟩, he.trans (Quot.sound hf)⟩

/-- Words from `q` by one exchange of adjacent distinct letters. -/
private def flipsOf : List Θ → List (List Θ)
  | a :: b :: l => (if a = b then [] else [b :: a :: l]) ++ (flipsOf (b :: l)).map (a :: ·)
  | _ => []

private theorem mem_flipsOf : ∀ {q q' : List Θ}, q' ∈ flipsOf q →
    ∃ u w i j, i ≠ j ∧ q = u ++ i :: j :: w ∧ q' = u ++ j :: i :: w
  | a :: b :: l, q', h => by
    simp only [flipsOf, List.mem_append, List.mem_map] at h
    rcases h with h | ⟨p, hp, rfl⟩
    · split_ifs at h with hab
      · simp at h
      · rw [List.mem_singleton] at h
        exact ⟨[], l, a, b, hab, rfl, h⟩
    · obtain ⟨u, w, i, j, hij, h1, rfl⟩ := mem_flipsOf hp
      exact ⟨a :: u, w, i, j, hij, by rw [h1]; rfl, rfl⟩
  | [], _, h | [_], _, h => by simp [flipsOf] at h

/-- All splittings `(p, s)` with `p ++ s = l`. -/
private def splits : List Θ → List (List Θ × List Θ)
  | [] => [([], [])]
  | x :: l => ([], x :: l) :: (splits l).map fun p => (x :: p.1, p.2)

omit [DecidableEq Θ] in
private theorem mem_splits : ∀ u v : List Θ, (u, v) ∈ splits (u ++ v)
  | [], [] => by simp [splits]
  | [], _ :: _ => by simp [splits]
  | x :: u, v => by
    simp only [List.cons_append, splits, List.mem_cons, List.mem_map]
    exact Or.inr ⟨(u, v), mem_splits u v, rfl⟩

private theorem mem_foldr_insert {l acc : List (List Θ)} {x : List Θ} :
    x ∈ l.foldr List.insert acc ↔ x ∈ l ∨ x ∈ acc := by
  induction l with
  | nil => simp
  | cons y l ih => simp [List.foldr_cons, List.mem_insert_iff, ih, or_assoc]

variable {K : ℕ}

/-- Legality in `box L`. -/
def legalB (L : List (Fin K → ℕ)) (x : Fin K → ℕ) : Bool :=
  (List.finRange K).all (fun i => decide (x i ≤ 1)) &&
    !L.any fun v => (List.finRange K).all fun i => v i == x i

theorem legalB_iff (L : List (Fin K → ℕ)) (x : Fin K → ℕ) :
    legalB L x = true ↔ (box L).legal x := by
  simp only [legalB, box, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    decide_eq_true_eq, forall_const, Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
  refine and_congr_right fun _ => ⟨fun h hx => h x hx fun _ => rfl, fun h v hv hvx => ?_⟩
  exact h (funext hvx ▸ hv)

def runB (L : List (Fin K → ℕ)) (r : List (Fin K)) : Bool :=
  r.inits.all fun u => legalB L (vec u)

theorem runB_iff (L : List (Fin K → ℕ)) (r : List (Fin K)) :
    runB L r = true ↔ IsRun (box L) r := by
  simp only [runB, List.all_eq_true, legalB_iff, IsRun]

private def vecB (q : List (Fin K)) (t : Fin K → ℕ) : Bool :=
  (List.finRange K).all fun i => q.count i == t i

private theorem vecB_iff (q : List (Fin K)) (t : Fin K → ℕ) : vecB q t = true ↔ vec q = t := by
  simp only [vecB, List.all_eq_true, List.mem_finRange, beq_iff_eq, forall_const, funext_iff,
    vec]

private theorem length_eq_sum {q : List (Fin K)} {t : Fin K → ℕ} (h : vec q = t) :
    q.length = (List.ofFn t).sum := by
  rw [List.sum_ofFn, ← h]
  have := Multiset.sum_count_eq_card (s := Finset.univ) (m := (q : Multiset (Fin K))) (by simp)
  simpa [vec] using this.symm

/-- Runs of length `n`, by extension. -/
private def runsLen (L : List (Fin K → ℕ)) : ℕ → List (List (Fin K))
  | 0 => [[]]
  | n + 1 => (runsLen L n).flatMap fun r =>
      ((List.finRange K).map fun i => r ++ [i]).filter (runB L)

private theorem mem_runsLen (L : List (Fin K → ℕ)) {r : List (Fin K)} (h : IsRun (box L) r) :
    r ∈ runsLen L r.length := by
  induction r using List.reverseRecOn with
  | nil => simp [runsLen]
  | append_singleton s i ih =>
    rw [List.length_append, List.length_singleton, runsLen, List.mem_flatMap]
    refine ⟨s, ih (isRun_of_append h), List.mem_filter.mpr ⟨?_, (runB_iff L _).mpr h⟩⟩
    exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩

private def nbrs (L : List (Fin K → ℕ)) (q : List (Fin K)) : List (List (Fin K)) :=
  (flipsOf q).filter (runB L)

/-- One round of flips from every word of `s`. -/
private def grow (L : List (Fin K → ℕ)) (s : List (List (Fin K))) : List (List (Fin K)) :=
  s.foldr (fun x acc => (x :: nbrs L x).foldr List.insert acc) []

private theorem mem_grow {L : List (Fin K → ℕ)} {s : List (List (Fin K))} {x : List (Fin K)}
    (h : x ∈ grow L s) : ∃ y ∈ s, x = y ∨ x ∈ nbrs L y := by
  induction s with
  | nil => simp [grow] at h
  | cons y s ih =>
    have h1 : x ∈ (y :: nbrs L y).foldr List.insert (grow L s) := h
    rcases mem_foldr_insert.mp h1 with h | h
    · exact ⟨y, List.mem_cons_self .., List.mem_cons.mp h⟩
    · obtain ⟨z, hz, hxz⟩ := ih h
      exact ⟨z, List.mem_cons_of_mem _ hz, hxz⟩

/-- The runs reached from `r0` within `k` rounds of flips. -/
def reach (L : List (Fin K → ℕ)) (r0 : List (Fin K)) : ℕ → List (List (Fin K))
  | 0 => [r0]
  | k + 1 => grow L (reach L r0 k)

private theorem reach_spec (L : List (Fin K → ℕ)) {r0 : List (Fin K)} (h0 : runB L r0 = true) :
    ∀ k, ∀ x ∈ reach L r0 k, runB L x = true ∧ Flips (box L) r0 x
  | 0, x, h => by
    rw [reach, List.mem_singleton] at h
    rw [h]
    exact ⟨h0, .refl⟩
  | k + 1, x, h => by
    obtain ⟨y, hy, rfl | hx⟩ := mem_grow h
    · exact reach_spec L h0 k _ hy
    · obtain ⟨hy1, hy2⟩ := reach_spec L h0 k y hy
      obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
      obtain ⟨u, w, i, j, hij, rfl, rfl⟩ := mem_flipsOf h1
      exact ⟨h2, hy2.tail (Flip.mk u w i j hij ((runB_iff L _).mp hy1) ((runB_iff L _).mp h2))⟩

/-- Every run to `t` is reached from the run `r0` to `t` within `k` rounds of flips. -/
private def oneClass (L : List (Fin K → ℕ)) (t : Fin K → ℕ) (r0 : List (Fin K)) (k : ℕ) :
    Bool :=
  runB L r0 && vecB r0 t &&
    (runsLen L (List.ofFn t).sum).all fun q => !vecB q t || decide (q ∈ reach L r0 k)

private theorem classes_eq_one (L : List (Fin K → ℕ)) (t : Fin K → ℕ) (r0 : List (Fin K))
    (k : ℕ) (h : oneClass L t r0 k = true) : classes (box L) t = 1 := by
  simp only [oneClass, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  obtain ⟨⟨h0, ht⟩, hall⟩ := h
  let a0 : RunsTo (box L) t := ⟨r0, (runB_iff L r0).mp h0, (vecB_iff r0 t).mp ht⟩
  have key : ∀ a : RunsTo (box L) t, (Quot.mk _ a0 : Class (box L) t) = Quot.mk _ a := by
    intro a
    have hm := mem_runsLen L a.2.1
    rw [length_eq_sum a.2.2] at hm
    rcases hall a.1 hm with hv | hr
    · exact absurd ((vecB_iff _ _).mpr a.2.2) (by simp [hv])
    · obtain ⟨hq, he⟩ := flips_class a0 (reach_spec L h0 k a.1 hr).2
      exact he
  rw [classes, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun x y => ?_⟩, ⟨Quot.mk _ a0⟩⟩
  induction x using Quot.ind
  induction y using Quot.ind
  exact (key _).symm.trans (key _)

/-- Word `w` is reached from the run `r0` within `k` rounds of flips. -/
theorem flips_of_reach (L : List (Fin K → ℕ)) (r0 w : List (Fin K)) (k : ℕ)
    (h : (runB L r0 && decide (w ∈ reach L r0 k)) = true) : Flips (box L) r0 w := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact (reach_spec L h.1 k w h.2).2

/-- `oneClass` from the first run to `t` in the enumeration. -/
private def oneClassAuto (L : List (Fin K → ℕ)) (t : Fin K → ℕ) (k : ℕ) : Bool :=
  match (runsLen L (List.ofFn t).sum).find? (vecB · t) with
  | some r0 => oneClass L t r0 k
  | none => false

private theorem classes_eq_one_auto (L : List (Fin K → ℕ)) (t : Fin K → ℕ) (k : ℕ)
    (h : oneClassAuto L t k = true) : classes (box L) t = 1 := by
  unfold oneClassAuto at h
  split at h
  · exact classes_eq_one L t _ k h
  · simp at h

/-- No move of a letter left past a block gives a smaller run. -/
private def moveMinB (L : List (Fin K → ℕ)) (r : List (Fin K)) : Bool :=
  (splits r).all fun p => (splits p.1).all fun q => match p.2 with
    | [] => true
    | a :: w => decide (a ∈ q.2) || !runB L (q.1 ++ a :: q.2 ++ w) ||
        !decide (q.1 ++ a :: q.2 ++ w < r)

private theorem moveMin_of (L : List (Fin K → ℕ)) (r : List (Fin K))
    (h : moveMinB L r = true) : MoveMinimal (box L) r := by
  intro u v a w hr hav hrun hlt
  have hp : (u ++ v, a :: w) ∈ splits r := hr ▸ mem_splits _ _
  have := List.all_eq_true.mp (List.all_eq_true.mp h _ hp) _ (mem_splits u v)
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    at this
  rcases this with (h1 | h1) | h1
  · exact hav h1
  · exact Bool.false_ne_true (h1.symm.trans ((runB_iff L _).mpr hrun))
  · exact h1 hlt

/-- A box whose illegal vectors each have a zero among any three threads satisfies the
top-filling axiom. -/
theorem box_cubeAxiom (L : List (Fin K → ℕ))
    (hL : ∀ i j k : Fin K, i ≠ j → j ≠ k → i ≠ k → ∀ v ∈ L, v i = 0 ∨ v j = 0 ∨ v k = 0) :
    CubeAxiom (box L) := by
  intro x i j k hij hjk hik h1 h2 _
  obtain ⟨b1, -⟩ := h1
  obtain ⟨b2, -⟩ := h2
  have xi : x i = 0 := by have := b1 i; simp [up] at this; omega
  have xj : x j = 0 := by have := b1 j; simp [up] at this; omega
  have xk : x k = 0 := by have := b2 k; simp [up] at this; omega
  have hv : ∀ m, m = i ∨ m = j ∨ m = k → up x {i, j, k} m = 1 := by
    intro m hm
    simp only [up, Finset.mem_insert, Finset.mem_singleton, if_pos hm]
    rcases hm with rfl | rfl | rfl <;> omega
  refine ⟨fun l => ?_, fun hmem => ?_⟩
  · by_cases hl : l = i ∨ l = j ∨ l = k
    · exact (hv l hl).le
    · have := b1 l
      simp only [up, Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rw [if_neg hl]
      rwa [if_neg (by tauto)] at this
  · rcases hL i j k hij hjk hik _ hmem with h | h | h
    · rw [hv i (by tauto)] at h; exact one_ne_zero h
    · rw [hv j (by tauto)] at h; exact one_ne_zero h
    · rw [hv k (by tauto)] at h; exact one_ne_zero h

private theorem box_forward (L : List (Fin K → ℕ))
    (hL : ∀ a c : Fin K, a ≠ c → ∀ v ∈ L, v a = 0 ∨ v c = 0) : ForwardCube (box L) := by
  intro x _ a b c hab hbc hac h
  have hne : ({a, b, c} : Finset (Fin K)) ≠ {a, c} := by
    intro he
    have hb : b ∈ ({a, c} : Finset (Fin K)) := he ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl
    · exact hab rfl
    · exact hbc rfl
  obtain ⟨b3, -⟩ := h {a, b, c} subset_rfl hne
  refine ⟨fun l => ?_, fun hmem => ?_⟩
  · have := b3 l
    simp only [up, Finset.mem_insert, Finset.mem_singleton] at this ⊢
    split_ifs at this ⊢ <;> omega
  · rcases hL a c hac _ hmem with h | h <;> simp [up] at h

theorem cube_box_iff (L : List (Fin K → ℕ)) (t : Fin K → ℕ) (A : Finset (Fin K)) :
    Cube (box L) t A ↔ (∀ i ∈ A, 0 < t i) ∧ ∀ B ∈ A.powerset, legalB L (down t B) = true := by
  simp only [Cube, Finset.mem_powerset, legalB_iff]

private theorem filter_eq_of_iff {α : Type*} [Fintype α] {p : α → Prop} {_ : DecidablePred p}
    {s : Finset α} (h : ∀ a, p a ↔ a ∈ s) : Finset.univ.filter p = s := by
  ext a
  simp [h]

end Tools

/-! ## `100` illegal -/

theorem box100_cubeAxiom : CubeAxiom box100 :=
  box_cubeAxiom _ (by decide)

theorem box100_forward : ForwardCube box100 :=
  box_forward _ (by decide)

/-- The class of `102` is `{102, 120, 210, 201}`; no step is before another in both `102`
and `201`, so `012` respects the dependence order, but `012` is not a run. -/
theorem box100_not_I1 : ¬ I1 box100 := by
  intro h
  have hr : IsRun box100 [1, 0, 2] := (runB_iff [![1, 0, 0]] _).mp (by decide +kernel)
  have hq : Flips box100 [1, 0, 2] [2, 0, 1] :=
    flips_of_reach [![1, 0, 0]] _ _ 3 (by decide +kernel)
  have hw : ¬ IsRun box100 [0, 1, 2] := fun hw =>
    absurd ((runB_iff [![1, 0, 0]] _).mpr hw) (by decide +kernel)
  have hc : ∀ i : Fin 3, List.count i [1, 0, 2] = 1 := by decide
  have key : ∀ i j : Fin 3,
      ¬ (Before [1, 0, 2] (i, 0) (j, 0) ∧ Before [2, 0, 1] (i, 0) (j, 0)) := by
    unfold Before
    decide
  refine hw (flips_isRun hr ((h _ _ hr).mpr ⟨List.Perm.swap 1 0 [2], ?_⟩))
  rintro ⟨i, n⟩ ⟨j, m⟩ hn hm hd
  dsimp only at hn hm
  rw [hc] at hn hm
  obtain rfl : n = 0 := by omega
  obtain rfl : m = 0 := by omega
  exact (key i j ⟨hd _ .refl, hd _ hq⟩).elim

/-! ## `110` illegal -/

theorem box110_cubeAxiom : CubeAxiom box110 :=
  box_cubeAxiom _ (by decide)

/-- At `x = 0` with `a, b, c = 0, 2, 1` the only illegal vertex is `110`. -/
theorem box110_not_forward : ¬ ForwardCube box110 := by
  intro h
  have hc : ∀ A : Finset (Fin 3), A ≠ {0, 1} →
      legalB [![1, 1, 0]] (up (fun _ => 0) A) = true := by
    decide +kernel
  have h0 : Reached box110 (fun _ => 0) := ⟨[], (runB_iff [![1, 1, 0]] _).mp (by decide), rfl⟩
  exact absurd ((legalB_iff _ _).mpr (h _ h0 0 2 1 (by decide) (by decide) (by decide)
    fun A _ hA => (legalB_iff _ _).mp (hc A hA))) (by decide +kernel)

/-- `120` is move-minimal, but `021` is a smaller run of its class. -/
theorem box110_not_I3 : ¬ I3 box110 := by
  intro h
  have hr : IsRun box110 [1, 2, 0] := (runB_iff [![1, 1, 0]] _).mp (by decide +kernel)
  have hq : Flips box110 [1, 2, 0] [0, 2, 1] :=
    flips_of_reach [![1, 1, 0]] _ _ 3 (by decide +kernel)
  have hm : MoveMinimal box110 [1, 2, 0] := moveMin_of [![1, 1, 0]] _ (by decide +kernel)
  exact absurd ((h _ hr).mpr hm _ hq) (by decide)

/-! ## `1100` and `0011` illegal -/

theorem fourCycle_cubeAxiom : CubeAxiom fourCycle :=
  box_cubeAxiom _ (by decide)

/-- One class at `1111`; the legal cubes below are the four steps and the four squares
`{0, 2}, {0, 3}, {1, 2}, {1, 3}`, each with one class below, so the sum is `4 - 4 = 0`. -/
theorem fourCycle_not_I2 : ¬ I2 fourCycle := by
  intro h
  have h1 := h (fun _ => 1) (fun he => by simpa using congrFun he 0)
  have hdec : ∀ A : Finset (Fin 4), (A.Nonempty ∧ ((∀ i ∈ A, 0 < (fun _ => 1 : Fin 4 → ℕ) i) ∧
      ∀ B ∈ A.powerset, legalB [![1, 1, 0, 0], ![0, 0, 1, 1]] (down (fun _ => 1) B) = true)) ↔
      A ∈ ({{0}, {1}, {2}, {3}, {0, 2}, {0, 3}, {1, 2}, {1, 3}} : Finset (Finset (Fin 4))) := by
    decide +kernel
  rw [filter_eq_of_iff (p := fun A => A.Nonempty ∧ Cube fourCycle (fun _ => 1) A)
    fun A => (and_congr_right fun _ => cube_box_iff _ _ _).trans (hdec A)] at h1
  have hval : ∀ A ∈ ({{0}, {1}, {2}, {3}, {0, 2}, {0, 3}, {1, 2}, {1, 3}} :
      Finset (Finset (Fin 4))), classes fourCycle (down (fun _ => 1) A) = 1 := by
    intro A hA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact classes_eq_one_auto _ _ 4 (by decide +kernel)
  have htop : classes fourCycle (fun _ => 1) = 1 :=
    classes_eq_one_auto _ _ 8 (by decide +kernel)
  rw [Finset.sum_congr rfl fun A hA => by rw [hval A hA], htop] at h1
  revert h1
  decide +kernel

/-- info: 'Minerva.Process.Cubes.legalB_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.legalB_iff

/-- info: 'Minerva.Process.Cubes.runB_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.runB_iff

/-- info: 'Minerva.Process.Cubes.flips_of_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.flips_of_reach

/-- info: 'Minerva.Process.Cubes.cube_box_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.cube_box_iff

/-- info: 'Minerva.Process.Cubes.box_cubeAxiom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.box_cubeAxiom

/-- info: 'Minerva.Process.Cubes.box100_cubeAxiom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.box100_cubeAxiom

/-- info: 'Minerva.Process.Cubes.box100_forward' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.box100_forward

/-- info: 'Minerva.Process.Cubes.box100_not_I1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.box100_not_I1

/-- info: 'Minerva.Process.Cubes.box110_cubeAxiom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.box110_cubeAxiom

/-- info: 'Minerva.Process.Cubes.box110_not_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.box110_not_forward

/-- info: 'Minerva.Process.Cubes.box110_not_I3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.box110_not_I3

/-- info: 'Minerva.Process.Cubes.fourCycle_cubeAxiom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.fourCycle_cubeAxiom

/-- info: 'Minerva.Process.Cubes.fourCycle_not_I2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.fourCycle_not_I2

end Minerva.Process.Cubes
