import Minerva.Experiments.RunKoszul.ForwardFailures

/-!
# Two finite exhibits for the missing-type theorem

* `box332Without121And211`: on `Fin 3`, the points with `x 0 ≤ 3`, `x 1 ≤ 3`, `x 2 ≤ 2` other
  than `121` and `211`. `legal_origin_cube_not_koszulExact`: every vertex of the unit cube at the
  origin is legal (`StartCube box332Without121And211 Finset.univ`), the failure bases are exactly
  `011`, `020`, `101` and `200`, and `K(0, 332)` is not exact. So a legal unit cube at the origin
  does not make `K(0, t)` exact.
* `box222Without111`: the points with `x 0 ≤ 2`, `x 1 ≤ 2`, `x 2 ≤ 2` other than `111`
  (Example D). `three_bases_one_per_type_not_koszulExact`: the failure bases are exactly `001`,
  `010` and `100`, with a forward failure of type `{0, 1}` at `001`, of type `{0, 2}` at `010` and
  of type `{1, 2}` at `100`, and `K(0, 222)` is not exact. So the three bases that
  `every_type_at_three_bases_of_not_koszulExact` requires can be all the failure bases.

Method. Legality is a Boolean function, and runs, flip chains through listed words and forward
failures are checked by `decide`. Non-exactness: a cycle `z` and a cell `e` that is a face of no
cell, with `z e ≠ 0`; the coefficient of `e` in every boundary is `0`. For
`box332Without121And211`, `z` is the difference of two cells on the cube `{0, 1}` whose faces
agree; for `box222Without111`, `z` is the hollow triangle on the cubes `{0, 1}`, `{0, 2}`,
`{1, 2}`.
-/

namespace Minerva.Experiments.RunKoszul

open Minerva.Process.Cubes Relation

/-! ## The two systems -/

/-- Box `332` with exactly `121` and `211` illegal. -/
def box332Without121And211 : VSys (Fin 3) :=
  ⟨fun x => x 0 ≤ 3 ∧ x 1 ≤ 3 ∧ x 2 ≤ 2 ∧ x ≠ ![1, 2, 1] ∧ x ≠ ![2, 1, 1]⟩

/-- Box `222` with exactly `111` illegal (Example D). -/
def box222Without111 : VSys (Fin 3) := ⟨fun x => x 0 ≤ 2 ∧ x 1 ≤ 2 ∧ x 2 ≤ 2 ∧ x ≠ ![1, 1, 1]⟩

/-! ## Legality as a Boolean function -/

private theorem vec3_eq_iff (x : Fin 3 → ℕ) (p q r : ℕ) :
    x = ![p, q, r] ↔ x 0 = p ∧ x 1 = q ∧ x 2 = r := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h0, h1, h2⟩
    funext i
    match i with
    | 0 => simpa using h0
    | 1 => simpa using h1
    | 2 => simpa using h2

private def h6B (x : Fin 3 → ℕ) : Bool :=
  decide (x 0 ≤ 3) && decide (x 1 ≤ 3) && decide (x 2 ≤ 2) &&
    !(x 0 == 1 && x 1 == 2 && x 2 == 1) && !(x 0 == 2 && x 1 == 1 && x 2 == 1)

private theorem h6B_iff (x : Fin 3 → ℕ) : box332Without121And211.legal x ↔ h6B x = true := by
  simp [box332Without121And211, h6B, vec3_eq_iff]; tauto

private def dB (x : Fin 3 → ℕ) : Bool :=
  decide (x 0 ≤ 2) && decide (x 1 ≤ 2) && decide (x 2 ≤ 2) &&
    !(x 0 == 1 && x 1 == 1 && x 2 == 1)

private theorem dB_iff (x : Fin 3 → ℕ) : box222Without111.legal x ↔ dB x = true := by
  simp [box222Without111, dB, vec3_eq_iff]; tauto

private def allSets : List (Finset (Fin 3)) :=
  [∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}]

private theorem mem_allSets : ∀ A : Finset (Fin 3), A ∈ allSets := by decide

/-! ## Runs and flip chains, decided -/

/-- A run from `x`, checked letter by letter. -/
private def runB (L : (Fin 3 → ℕ) → Bool) (x : Fin 3 → ℕ) : List (Fin 3) → Bool
  | [] => L x
  | a :: w => L x && runB L (x + vec [a]) w

private theorem isRun_of_runB {S : VSys (Fin 3)} {L : (Fin 3 → ℕ) → Bool}
    (hL : ∀ y, S.legal y ↔ L y = true) :
    ∀ (w : List (Fin 3)) (x : Fin 3 → ℕ), runB L x w = true → IsRun (S.shift x) w
  | [], x, h => by
    intro u hu
    simp only [List.inits, List.mem_singleton] at hu
    subst hu
    show S.legal (x + vec [])
    rw [vec_nil, add_zero]
    exact (hL x).mpr h
  | a :: w, x, h => by
    simp only [runB, Bool.and_eq_true] at h
    exact isRun_cons_shift (S := S) ((hL x).mpr h.1) (isRun_of_runB hL w _ h.2)

/-- `v` is `w` with two adjacent distinct letters exchanged. -/
private def swapB : List (Fin 3) → List (Fin 3) → Bool
  | a :: b :: w, c :: d :: v =>
    (a != b && c == b && d == a && w == v) || (a == c && swapB (b :: w) (d :: v))
  | _, _ => false

private theorem swapB_spec : ∀ (w v : List (Fin 3)), swapB w v = true →
    ∃ u y i j, i ≠ j ∧ w = u ++ i :: j :: y ∧ v = u ++ j :: i :: y
  | a :: b :: w, c :: d :: v, h => by
    simp only [swapB, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨hab, h1⟩, h2⟩, h3⟩ | ⟨hac, h⟩
    · exact ⟨[], w, a, b, hab, rfl, by rw [h1, h2, h3]; rfl⟩
    · obtain ⟨u, y, i, j, hij, h1, h2⟩ := swapB_spec _ _ h
      exact ⟨a :: u, y, i, j, hij, by rw [h1]; rfl, by rw [h2, ← hac]; rfl⟩
  | [], _, h => by simp [swapB] at h
  | [_], _, h => by simp [swapB] at h
  | _ :: _ :: _, [], h => by simp [swapB] at h
  | _ :: _ :: _, [_], h => by simp [swapB] at h

/-- A chain of flips from `s` to `e` through the words of `l`, seen from `x`. -/
private def chainB (L : (Fin 3 → ℕ) → Bool) (x : Fin 3 → ℕ) (s e : List (Fin 3)) :
    List (List (Fin 3)) → Bool
  | [] => s == e
  | w :: l => swapB s w && runB L x s && runB L x w && chainB L x w e l

private theorem flips_of_chainB {S : VSys (Fin 3)} {L : (Fin 3 → ℕ) → Bool}
    (hL : ∀ y, S.legal y ↔ L y = true) (x : Fin 3 → ℕ) (e : List (Fin 3)) :
    ∀ (l : List (List (Fin 3))) (s : List (Fin 3)), chainB L x s e l = true →
      Flips (S.shift x) s e
  | [], s, h => by
    simp only [chainB, beq_iff_eq] at h
    subst h; exact ReflTransGen.refl
  | w :: l, s, h => by
    simp only [chainB, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hs, h1⟩, h2⟩, h3⟩ := h
    obtain ⟨u, y, i, j, hij, rfl, rfl⟩ := swapB_spec _ _ hs
    exact ReflTransGen.head (Flip.mk u y i j hij (isRun_of_runB hL _ _ h1)
      (isRun_of_runB hL _ _ h2)) (flips_of_chainB hL x e l _ h3)

/-! ## Forward failures and start cubes, decided -/

private def fwdB (L : (Fin 3 → ℕ) → Bool) (x : Fin 3 → ℕ) (a b c : Fin 3) : Bool :=
  (a != b && b != c && a != c && !L (up x {a, c})) &&
    allSets.all fun A => !(decide (A ⊆ {a, b, c}) && decide (A ≠ {a, c})) || L (up x A)

private theorem fwd_iff {S : VSys (Fin 3)} {L : (Fin 3 → ℕ) → Bool}
    (hL : ∀ y, S.legal y ↔ L y = true) (x : Fin 3 → ℕ) (a b c : Fin 3) :
    FwdFailure S x a b c ↔ fwdB L x a b c = true := by
  simp [FwdFailure, fwdB, List.all_eq_true, mem_allSets, hL]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨⟨⟨⟨h1, h2⟩, h3⟩, h5⟩, fun A => ?_⟩
    by_cases hA : A ⊆ {a, b, c}
    · by_cases hA2 : A = {a, c}
      · exact Or.inl (Or.inr hA2)
      · exact Or.inr (h4 A hA hA2)
    · exact Or.inl (Or.inl hA)
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h5⟩, h4⟩
    refine ⟨h1, h2, h3, fun A hA hA2 => ?_, h5⟩
    rcases h4 A with (h | h) | h
    · exact absurd hA h
    · exact absurd h hA2
    · exact h

private theorem base_iff {S : VSys (Fin 3)} {L : (Fin 3 → ℕ) → Bool}
    (hL : ∀ y, S.legal y ↔ L y = true) (x : Fin 3 → ℕ) :
    FailureBase S x ↔ ∃ a b c, fwdB L x a b c = true := by
  simp only [FailureBase, fwd_iff hL]

/-- A failure base is legal. -/
private theorem legal_of_fwd {S : VSys (Fin 3)} {x : Fin 3 → ℕ} {a b c : Fin 3}
    (h : FwdFailure S x a b c) : S.legal x := by
  have := h.2.2.2.1 ∅ (Finset.empty_subset _) (Finset.insert_ne_empty a {c}).symm
  have e : up x ∅ = x := by funext i; simp [up]
  rwa [e] at this

private theorem startCube_of_check {S : VSys (Fin 3)} {L : (Fin 3 → ℕ) → Bool}
    (hL : ∀ y, S.legal y ↔ L y = true) (A : Finset (Fin 3))
    (h : (allSets.all fun B => !decide (B ⊆ A) || L (up 0 B)) = true) : StartCube S A := by
  intro B hB
  rw [hL]
  have := List.all_eq_true.mp h B (mem_allSets B)
  simpa [hB] using this

/-! ## Cells of `K(0, t)` -/

section Cells

variable {Θ : Type*} [LinearOrder Θ] {S : VSys Θ} {t : Θ → ℕ}

/-- Equal cells have equal cubes and flip-related tails. -/
private theorem cell_eq_flips {A A' : Finset Θ} {hc : StartCube S A} {hc' : StartCube S A'}
    {hp : ∀ i ∈ A, 0 < t i} {hp' : ∀ i ∈ A', 0 < t i}
    {y : RunsTo (S.shift (up 0 A)) (down t A)} {y' : RunsTo (S.shift (up 0 A')) (down t A')}
    (h : (⟨A, hc, hp, Quot.mk _ y⟩ : KCell S t) = ⟨A', hc', hp', Quot.mk _ y'⟩) :
    A = A' ∧ Flips (S.shift (up 0 A)) y.1 y'.1 := by
  injection h with h1 h2
  subst h1
  exact ⟨rfl, mk_eq_iff.mp (eq_of_heq h2)⟩

/-- A cell that is a face of no cell has coefficient `0` in every boundary. -/
private theorem kbd_apply_eq_zero (e : KCell S t)
    (he : ∀ b : KCell S t, ∀ a ∈ b.A, b.face a ≠ e) (w : KCell S t →₀ ℤ) : kbd w e = 0 := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add w₁ w₂ h₁ h₂ => rw [map_add, Finsupp.add_apply, h₁, h₂, add_zero]
  | single b c =>
    rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, map_zsmul, kbd_single,
      Finsupp.smul_apply, cellBd, Finsupp.finsetSum_apply,
      Finset.sum_eq_zero fun a ha => by
        rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne' (he b a ha), smul_zero], smul_zero]

private theorem not_exact_of (z : KCell S t →₀ ℤ) (hz : kbd z = 0) (e : KCell S t)
    (he : ∀ b : KCell S t, ∀ a ∈ b.A, b.face a ≠ e) (hze : z e ≠ 0) : ¬ KoszulExact S t := by
  intro hex
  obtain ⟨w, hw⟩ := hex z hz
  apply hze
  rw [← hw]
  exact kbd_apply_eq_zero e he w

end Cells

/-! ## H6 -/

private theorem h6_start : StartCube box332Without121And211 Finset.univ := by
  intro B _
  rw [h6B_iff]
  have h : allSets.all (fun B => h6B (up 0 B)) = true := by decide
  exact List.all_eq_true.mp h B (mem_allSets B)

private theorem h6_bases : ∀ x, FailureBase box332Without121And211 x ↔
    x = ![0, 1, 1] ∨ x = ![0, 2, 0] ∨ x = ![1, 0, 1] ∨ x = ![2, 0, 0] := by
  intro x
  constructor
  · intro hb
    obtain ⟨a, b, c, hf⟩ := hb
    have hx := (h6B_iff x).mp (legal_of_fwd hf)
    have hf' := (fwd_iff h6B_iff x a b c).mp hf
    have e : x = ![x 0, x 1, x 2] := (vec3_eq_iff _ _ _ _).mpr ⟨rfl, rfl, rfl⟩
    simp only [h6B, Bool.and_eq_true, decide_eq_true_eq] at hx
    have key : ∀ (p q : Fin 4) (r : Fin 3) (a b c : Fin 3),
        fwdB h6B ![p.val, q.val, r.val] a b c = true →
        (p.val = 0 ∧ q.val = 1 ∧ r.val = 1) ∨ (p.val = 0 ∧ q.val = 2 ∧ r.val = 0) ∨
          (p.val = 1 ∧ q.val = 0 ∧ r.val = 1) ∨ (p.val = 2 ∧ q.val = 0 ∧ r.val = 0) := by
      decide
    rw [e] at hf'
    have := key ⟨x 0, by omega⟩ ⟨x 1, by omega⟩ ⟨x 2, by omega⟩ a b c hf'
    simpa [vec3_eq_iff] using this
  · rintro (rfl | rfl | rfl | rfl) <;> exact (base_iff h6B_iff _).mpr (by decide)

private def e1 : KCell box332Without121And211 ![3, 3, 2] :=
  ⟨{0, 1}, fun B _ => h6_start B (Finset.subset_univ B), by decide,
    Quot.mk _ ⟨[0, 0, 1, 1, 2, 2], isRun_of_runB h6B_iff _ _ (by decide), by decide⟩⟩

private def e2 : KCell box332Without121And211 ![3, 3, 2] :=
  ⟨{0, 1}, fun B _ => h6_start B (Finset.subset_univ B), by decide,
    Quot.mk _ ⟨[2, 2, 0, 0, 1, 1], isRun_of_runB h6B_iff _ _ (by decide), by decide⟩⟩

/-- The faces at `010`: `[0, 0, 0, 1, 1, 2, 2]` and `[0, 2, 2, 0, 0, 1, 1]` are one class. -/
private theorem e_face0 : e1.face 0 = e2.face 0 := by
  unfold e1 e2
  rw [KCell.face_mk _ _ _ (by decide), KCell.face_mk _ _ _ (by decide)]
  exact KCell.eq_of_flips rfl _ _ _ _ _ _ (flips_of_chainB h6B_iff _ _ [[0, 0, 1, 0, 1, 2, 2],
    [0, 0, 1, 1, 0, 2, 2], [0, 1, 0, 1, 0, 2, 2], [0, 1, 1, 0, 0, 2, 2], [0, 1, 1, 0, 2, 0, 2],
    [0, 1, 1, 2, 0, 0, 2], [1, 0, 1, 2, 0, 0, 2], [1, 1, 0, 2, 0, 0, 2], [1, 1, 0, 2, 0, 2, 0],
    [1, 1, 2, 0, 0, 2, 0], [1, 1, 2, 0, 2, 0, 0], [1, 1, 2, 2, 0, 0, 0], [1, 2, 1, 2, 0, 0, 0],
    [1, 2, 2, 1, 0, 0, 0], [2, 1, 2, 1, 0, 0, 0], [2, 2, 1, 1, 0, 0, 0], [2, 2, 1, 0, 1, 0, 0],
    [2, 2, 0, 1, 1, 0, 0], [2, 2, 0, 1, 0, 1, 0], [2, 2, 0, 0, 1, 1, 0], [2, 2, 0, 0, 1, 0, 1],
    [2, 2, 0, 0, 0, 1, 1], [2, 0, 2, 0, 0, 1, 1], [0, 2, 2, 0, 0, 1, 1]] _ (by decide))

/-- The faces at `100`: `[1, 0, 0, 1, 1, 2, 2]` and `[1, 2, 2, 0, 0, 1, 1]` are one class. -/
private theorem e_face1 : e1.face 1 = e2.face 1 := by
  unfold e1 e2
  rw [KCell.face_mk _ _ _ (by decide), KCell.face_mk _ _ _ (by decide)]
  exact KCell.eq_of_flips rfl _ _ _ _ _ _ (flips_of_chainB h6B_iff _ _ [[1, 0, 0, 1, 2, 1, 2],
    [1, 0, 0, 1, 2, 2, 1], [1, 0, 0, 2, 1, 2, 1], [1, 0, 0, 2, 2, 1, 1], [0, 1, 0, 2, 2, 1, 1],
    [0, 0, 1, 2, 2, 1, 1], [0, 0, 2, 1, 2, 1, 1], [0, 0, 2, 2, 1, 1, 1], [0, 2, 0, 2, 1, 1, 1],
    [0, 2, 2, 0, 1, 1, 1], [2, 0, 2, 0, 1, 1, 1], [2, 2, 0, 0, 1, 1, 1], [2, 2, 0, 1, 0, 1, 1],
    [2, 2, 1, 0, 0, 1, 1], [2, 1, 2, 0, 0, 1, 1], [1, 2, 2, 0, 0, 1, 1]] _ (by decide))

private theorem kbd_h6 : kbd (Finsupp.single e1 1 - Finsupp.single e2 1) = 0 := by
  rw [map_sub, kbd_single, kbd_single, sub_eq_zero]
  show ∑ a ∈ ({0, 1} : Finset (Fin 3)),
      sgn ({0, 1} : Finset (Fin 3)) a • Finsupp.single (e1.face a) (1 : ℤ) =
    ∑ a ∈ ({0, 1} : Finset (Fin 3)), sgn ({0, 1} : Finset (Fin 3)) a • Finsupp.single (e2.face a) 1
  refine Finset.sum_congr rfl fun a ha => ?_
  have : a = 0 ∨ a = 1 := by simpa using ha
  rcases this with rfl | rfl
  · rw [e_face0]
  · rw [e_face1]

/-- In the class of `[0, 0, 1, 1, 2, 2]` seen from `110`, no word begins with `2`: `211` and
`121` are illegal. -/
private theorem head_ne_two {w w' : List (Fin 3)}
    (h : Flips (box332Without121And211.shift (up 0 {0, 1})) w w') (hw : w.head? ≠ some 2) :
    w'.head? ≠ some 2 := by
  induction h with
  | refl => exact hw
  | tail _ hf ih =>
    cases hf with
    | mk u v i j hij h1 h2 =>
      cases u with
      | nil =>
        intro hj
        simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hj ih
        subst hj
        have hl := h2 [2, i] (by simp)
        have key : ∀ i : Fin 3, i ≠ 2 → h6B (up 0 {0, 1} + vec [2, i]) = false := by decide
        have := (h6B_iff _).mp hl
        rw [key i fun e => ih (by rw [e])] at this
        exact Bool.false_ne_true this
      | cons d u => simpa using ih

/-- `e1` is a face of no cell: the tail of such a face would begin with `2`. -/
private theorem e1_ne_face (b : KCell box332Without121And211 ![3, 3, 2]) (a : Fin 3)
    (ha : a ∈ b.A) :
    b.face a ≠ e1 := by
  obtain ⟨A, hc, hp, d⟩ := b
  induction d using Quot.ind with
  | mk y =>
  simp only at ha
  intro h
  rw [KCell.face_mk hc hp y ha] at h
  obtain ⟨hA, hf⟩ := cell_eq_flips h
  have key : ∀ a : Fin 3, a ∉ ({0, 1} : Finset (Fin 3)) → a = 2 := by decide
  have ha2 : a = 2 := key a (hA ▸ Finset.notMem_erase a A)
  subst ha2
  have hf2 :
      Flips (box332Without121And211.shift (up 0 (A.erase 2))) (2 :: y.1) [0, 0, 1, 1, 2, 2] := hf
  rw [hA] at hf2
  exact head_ne_two (flips_symm hf2) (by decide) rfl

private theorem e2_ne_e1 : e2 ≠ e1 := by
  intro h
  obtain ⟨-, hf⟩ := cell_eq_flips h
  exact head_ne_two (flips_symm hf) (by decide) rfl

private theorem h6_not_exact : ¬ KoszulExact box332Without121And211 ![3, 3, 2] := by
  refine not_exact_of _ kbd_h6 e1 e1_ne_face ?_
  rw [Finsupp.sub_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne' e2_ne_e1]
  decide

/-- Every vertex of the unit cube at the origin is legal in `box332Without121And211`, its failure
bases are exactly `011`, `020`, `101`, `200`, and `K(0, 332)` is not exact. -/
theorem legal_origin_cube_not_koszulExact :
    StartCube box332Without121And211 Finset.univ ∧
      (∀ x, FailureBase box332Without121And211 x ↔
        x = ![0, 1, 1] ∨ x = ![0, 2, 0] ∨ x = ![1, 0, 1] ∨ x = ![2, 0, 0]) ∧
      ¬ KoszulExact box332Without121And211 ![3, 3, 2] :=
  ⟨h6_start, h6_bases, h6_not_exact⟩

/-! ## Example D -/

private theorem d_bases : ∀ x, FailureBase box222Without111 x ↔
    x = ![0, 0, 1] ∨ x = ![0, 1, 0] ∨ x = ![1, 0, 0] := by
  intro x
  constructor
  · intro hb
    obtain ⟨a, b, c, hf⟩ := hb
    have hx := (dB_iff x).mp (legal_of_fwd hf)
    have hf' := (fwd_iff dB_iff x a b c).mp hf
    have e : x = ![x 0, x 1, x 2] := (vec3_eq_iff _ _ _ _).mpr ⟨rfl, rfl, rfl⟩
    simp only [dB, Bool.and_eq_true, decide_eq_true_eq] at hx
    have key : ∀ (p q r : Fin 3) (a b c : Fin 3),
        fwdB dB ![p.val, q.val, r.val] a b c = true →
        (p.val = 0 ∧ q.val = 0 ∧ r.val = 1) ∨ (p.val = 0 ∧ q.val = 1 ∧ r.val = 0) ∨
          (p.val = 1 ∧ q.val = 0 ∧ r.val = 0) := by decide
    rw [e] at hf'
    have := key ⟨x 0, by omega⟩ ⟨x 1, by omega⟩ ⟨x 2, by omega⟩ a b c hf'
    simpa [vec3_eq_iff] using this
  · rintro (rfl | rfl | rfl) <;> exact (base_iff dB_iff _).mpr (by decide)

private def c01 : KCell box222Without111 ![2, 2, 2] :=
  ⟨{0, 1}, startCube_of_check dB_iff _ (by decide), by decide,
    Quot.mk _ ⟨[0, 1, 2, 2], isRun_of_runB dB_iff _ _ (by decide), by decide⟩⟩

private def c02 : KCell box222Without111 ![2, 2, 2] :=
  ⟨{0, 2}, startCube_of_check dB_iff _ (by decide), by decide,
    Quot.mk _ ⟨[0, 2, 1, 1], isRun_of_runB dB_iff _ _ (by decide), by decide⟩⟩

private def c12 : KCell box222Without111 ![2, 2, 2] :=
  ⟨{1, 2}, startCube_of_check dB_iff _ (by decide), by decide,
    Quot.mk _ ⟨[1, 2, 0, 0], isRun_of_runB dB_iff _ _ (by decide), by decide⟩⟩

/-- The vertex on `{1}`, seen from `010`. -/
private theorem d_face1 : c01.face 0 = c12.face 2 := by
  unfold c01 c12
  rw [KCell.face_mk _ _ _ (by decide), KCell.face_mk _ _ _ (by decide)]
  exact KCell.eq_of_flips (by decide) _ _ _ _ _ _ (flips_of_chainB dB_iff _ _ [[0, 1, 0, 2, 2],
    [0, 1, 2, 0, 2], [1, 0, 2, 0, 2], [1, 2, 0, 0, 2], [1, 2, 0, 2, 0], [1, 2, 2, 0, 0],
    [2, 1, 2, 0, 0]] _ (by decide))

/-- The vertex on `{0}`, seen from `100`. -/
private theorem d_face0 : c01.face 1 = c02.face 2 := by
  unfold c01 c02
  rw [KCell.face_mk _ _ _ (by decide), KCell.face_mk _ _ _ (by decide)]
  exact KCell.eq_of_flips (by decide) _ _ _ _ _ _ (flips_of_chainB dB_iff _ _ [[1, 0, 2, 1, 2],
    [0, 1, 2, 1, 2], [0, 2, 1, 1, 2], [0, 2, 1, 2, 1], [0, 2, 2, 1, 1], [2, 0, 2, 1, 1]] _
    (by decide))

/-- The vertex on `{2}`, seen from `001`. -/
private theorem d_face2 : c12.face 1 = c02.face 0 := by
  unfold c12 c02
  rw [KCell.face_mk _ _ _ (by decide), KCell.face_mk _ _ _ (by decide)]
  exact KCell.eq_of_flips (by decide) _ _ _ _ _ _ (flips_of_chainB dB_iff _ _ [[1, 2, 1, 0, 0],
    [1, 2, 0, 1, 0], [2, 1, 0, 1, 0], [2, 0, 1, 1, 0], [2, 0, 1, 0, 1], [2, 0, 0, 1, 1],
    [0, 2, 0, 1, 1], [0, 0, 2, 1, 1]] _ (by decide))

/-- The boundary of an edge cell `{i, j}`, `i < j`. -/
private theorem cellBd_pair {S : VSys (Fin 3)} {t : Fin 3 → ℕ} (b : KCell S t) {i j : Fin 3}
    (hb : b.A = {i, j}) (hij : i < j) :
    cellBd b = Finsupp.single (b.face i) 1 - Finsupp.single (b.face j) 1 := by
  have hs : sgn ({i, j} : Finset (Fin 3)) j = -1 := by
    simp only [sgn]
    rw [show (({i, j} : Finset (Fin 3)).filter (· < j)) = {i} by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, h⟩
        · rfl
        · exact absurd h (lt_irrefl _)
      · rintro rfl
        exact ⟨Or.inl rfl, hij⟩]
    simp
  rw [cellBd, hb, Finset.sum_pair hij.ne, sgn_of_le (fun x hx => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact le_rfl
    · exact hij.le), hs, one_smul, neg_smul, one_smul, sub_eq_add_neg]

/-- The hollow triangle is a cycle. -/
private theorem kbd_d :
    kbd (Finsupp.single c01 1 - Finsupp.single c02 1 + Finsupp.single c12 1) = 0 := by
  rw [map_add, map_sub, kbd_single, kbd_single, kbd_single,
    cellBd_pair c01 (i := 0) (j := 1) rfl (by decide),
    cellBd_pair c02 (i := 0) (j := 2) rfl (by decide),
    cellBd_pair c12 (i := 1) (j := 2) rfl (by decide), d_face2, ← d_face1, ← d_face0]
  abel

/-- `c01` is a face of no cell: no cell has the cube `{0, 1, 2}`. -/
private theorem c01_ne_face (b : KCell box222Without111 ![2, 2, 2]) (a : Fin 3) (ha : a ∈ b.A) :
    b.face a ≠ c01 := by
  intro h
  have hA : b.A.erase a = {0, 1} := by rw [← KCell.face_A b ha, h]; rfl
  have key : ∀ a : Fin 3, a ∉ ({0, 1} : Finset (Fin 3)) → a = 2 := by decide
  have ha2 : a = 2 := key a (hA ▸ Finset.notMem_erase a b.A)
  subst ha2
  have key2 : ∀ i : Fin 3, i ≠ 2 → i ∈ ({0, 1} : Finset (Fin 3)) := by decide
  have hsub : ({0, 1, 2} : Finset (Fin 3)) ⊆ b.A := by
    intro i _
    by_cases h2 : i = 2
    · rw [h2]; exact ha
    · have : i ∈ b.A.erase 2 := by rw [hA]; exact key2 i h2
      exact Finset.mem_of_mem_erase this
  have := (dB_iff _).mp (b.cube _ hsub)
  exact absurd this (by decide)

private theorem d_not_exact : ¬ KoszulExact box222Without111 ![2, 2, 2] := by
  refine not_exact_of _ kbd_d c01 c01_ne_face ?_
  have h2 : c02 ≠ c01 := fun h => absurd (congrArg KCell.A h) (by decide)
  have h3 : c12 ≠ c01 := fun h => absurd (congrArg KCell.A h) (by decide)
  rw [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne' h2,
    Finsupp.single_eq_of_ne' h3]
  decide

/-- The failure bases of `box222Without111` are exactly `001`, `010`, `100`, with forward failures
of types `{0, 1}`, `{0, 2}` and `{1, 2}` there, and `K(0, 222)` is not exact. -/
theorem three_bases_one_per_type_not_koszulExact :
    (∀ x, FailureBase box222Without111 x ↔ x = ![0, 0, 1] ∨ x = ![0, 1, 0] ∨ x = ![1, 0, 0]) ∧
      FwdFailure box222Without111 ![0, 0, 1] 0 2 1 ∧ FwdFailure box222Without111 ![0, 1, 0] 0 1 2 ∧
      FwdFailure box222Without111 ![1, 0, 0] 1 0 2 ∧ ¬ KoszulExact box222Without111 ![2, 2, 2] :=
  ⟨d_bases, (fwd_iff dB_iff _ _ _ _).mpr (by decide), (fwd_iff dB_iff _ _ _ _).mpr (by decide),
    (fwd_iff dB_iff _ _ _ _).mpr (by decide), d_not_exact⟩

end Minerva.Experiments.RunKoszul

/-- info: 'Minerva.Experiments.RunKoszul.legal_origin_cube_not_koszulExact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.legal_origin_cube_not_koszulExact

/-- info: 'Minerva.Experiments.RunKoszul.three_bases_one_per_type_not_koszulExact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.three_bases_one_per_type_not_koszulExact
