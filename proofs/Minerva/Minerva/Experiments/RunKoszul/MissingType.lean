import Minerva.Experiments.RunKoszul.MissingTypeCells

/-!
# The missing-type theorem in three directions

The statements T1, T2, T3 and their hand proof are the packet's. `K(x, x + t)` is
`K(0, t)` of `S.shift x`. The contracting homotopy is two-stage:
`twoStageHomotopy (dir₁ i j k) (dir₂ i j k)` (`twoStageHomotopy_contract` with
`uniqueExtensions_dir₂` and `defect_mem`).

* `koszulContractible_of_noType` (T1 at the origin): with `ThreeDirections i j k` and
  `NoType S j k`, `K(0, t)` is contractible over `ℤ` for every `t ≠ 0`.
* `koszulContractible_shift_of_type_missing` (T1): with exactly three directions, if `j ≠ k` and
  there is no forward failure of type `{j, k}` at any point, then `K(x, x + t)` is contractible
  over `ℤ` for every legal `x` and every `t ≠ 0`.
* `koszul_contractible_three`: with `ThreeDirections i j k` and `ForwardCube S`, `K(0, t)` is
  contractible over `ℤ` for every `t ≠ 0`.
* `every_type_at_three_bases_of_not_koszulExact` (T2): with exactly three directions, if
  `K(x, x + t)` is not exact for some legal `x` and some `t ≠ 0`, then for all `j ≠ k` there is a
  forward failure of type `{j, k}`, and there are three distinct failure bases.
* `koszulContractible_shift_of_two_bases` (T3): with exactly three directions, if every failure
  base is one of two points, then `K(x, x + t)` is contractible over `ℤ` for every legal `x` and
  every `t ≠ 0`.
* `fwdFailure_type_eq`: with `ThreeDirections i j k`, two forward failures at one point have the
  same type. `koszulExact_of_koszulContractible`: a contractible `K(0, t)` is exact.
* `cell_eq_of_comp_eq_of_not_mem`: with `ThreeDirections i j k` and `NoType S j k`, two cells of
  `K(0, t)` without `i` that have the same cube and the same composite are equal.
* `leftCancel_of_two_absent`: with `ThreeDirections i j k`, `NoType S j k` and `NoType S i k`,
  `LeftCancel S`. `cancelDir_shift_of_noType`: with `ThreeDirections i j k` and `NoType S j k`,
  `CancelDir` holds for `j` and for `k` in `S.shift (vec z)` for every run `z`.
-/

namespace Minerva.Experiments.RunKoszul

open Minerva.Process.Cubes Relation

/-! ## T1 -/

/-- T1 at the origin: with `ThreeDirections i j k` and `NoType S j k`, `K(0, t)` is contractible
over `ℤ` for every `t ≠ 0`. The homotopy is `twoStageHomotopy (dir₁ i j k) (dir₂ i j k)`. -/
theorem koszulContractible_of_noType :
    ∀ (Θ : Type) [LinearOrder Θ] (S : VSys Θ) (i j k : Θ), ThreeDirections i j k → NoType S j k →
      ∀ t : Θ → ℕ, t ≠ 0 → KoszulContractible S t := by
  intro Θ _ S i j k h3 h t ht
  exact ⟨twoStageHomotopy (dir₁ i j k) (dir₂ i j k),
    twoStageHomotopy_contract (uniqueExtensions_dir₂ h3 h) (defect_mem h3 h ht)⟩

section Glue

variable {Θ : Type*}

/-- A contracting homotopy makes a complex exact. -/
theorem koszulExact_of_koszulContractible [LinearOrder Θ] {S : VSys Θ} {t : Θ → ℕ}
    (h : KoszulContractible S t) : KoszulExact S t := by
  intro z hz
  obtain ⟨H, hH⟩ := h
  refine ⟨H z, ?_⟩
  have := hH z
  rwa [hz, map_zero, add_zero] at this

variable [DecidableEq Θ]

/-- A failure seen from `x` is a failure at `x + y`. -/
theorem fwdFailure_shift {S : VSys Θ} {x y : Θ → ℕ} {a b c : Θ} :
    FwdFailure (S.shift x) y a b c ↔ FwdFailure S (x + y) a b c := by
  simp only [FwdFailure, VSys.shift, ← up_add]

/-- With three directions, the third direction of a pair. -/
theorem exists_threeDirections_of_ne [Fintype Θ] (h3 : Fintype.card Θ = 3) {j k : Θ} (hjk : j ≠ k) :
    ∃ i, ThreeDirections i j k := by
  have hc : ({j, k} : Finset Θ).card = 2 := Finset.card_pair hjk
  have hlt : ({j, k} : Finset Θ).card < (Finset.univ : Finset Θ).card := by
    rw [hc, Finset.card_univ, h3]; omega
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
  have hij : i ≠ j := hi.1
  have hik : i ≠ k := hi.2
  have hall : ({i, j, k} : Finset Θ) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [h3, Finset.card_insert_of_notMem (by simp [hij, hik]), hc]
  refine ⟨i, ⟨hij, hik, hjk, fun a => ?_⟩⟩
  have : a ∈ ({i, j, k} : Finset Θ) := hall ▸ Finset.mem_univ a
  simpa only [Finset.mem_insert, Finset.mem_singleton] using this

/-- Two failure types at one base agree, when the three directions are all the directions. -/
theorem fwdFailure_type_eq {i j k : Θ} (h3 : ThreeDirections i j k) {S : VSys Θ} {x : Θ → ℕ}
    {a b c a' b' c' : Θ}
    (h : FwdFailure S x a b c) (h' : FwdFailure S x a' b' c') :
    ({a, c} : Finset Θ) = {a', c'} := by
  obtain ⟨hab, hbc, hac, hall, -⟩ := h
  obtain ⟨-, -, -, -, hill⟩ := h'
  by_contra hne
  apply hill
  apply hall
  · intro z hz
    have cov : ∀ w : Θ, w = a ∨ w = b ∨ w = c := by
      intro w
      rcases h3.cover a with rfl | rfl | rfl <;> rcases h3.cover b with rfl | rfl | rfl <;>
        rcases h3.cover c with rfl | rfl | rfl <;>
        first
        | exact absurd rfl hab | exact absurd rfl hbc | exact absurd rfl hac
        | (rcases h3.cover w with rfl | rfl | rfl <;> simp)
    rcases cov z with rfl | rfl | rfl <;> simp
  · exact fun e => hne e.symm

end Glue

/-- T1, the missing-type theorem: with exactly three directions, if `j ≠ k` and there is no
forward failure of type `{j, k}` at any point, then `K(x, x + t)` is contractible over `ℤ` for
every legal `x` and every `t ≠ 0`. -/
theorem koszulContractible_shift_of_type_missing :
    ∀ (Θ : Type) [LinearOrder Θ] [Fintype Θ], Fintype.card Θ = 3 →
      ∀ (S : VSys Θ) (j k : Θ), j ≠ k → (∀ x b, ¬ FwdFailure S x j b k) →
        ∀ x, S.legal x → ∀ t : Θ → ℕ, t ≠ 0 → KoszulContractible (S.shift x) t := by
  intro Θ _ _ hcard S j k hjk hno x hx t ht
  obtain ⟨i, h3⟩ := exists_threeDirections_of_ne hcard hjk
  refine koszulContractible_of_noType Θ (S.shift x) i j k h3 (fun y _ b hf => hno (x + y) b ?_) t ht
  exact fwdFailure_shift.mp hf

/-- The three-direction case of `koszul_contractible`: with `ThreeDirections i j k` and
`ForwardCube S`, `K(0, t)` is contractible over `ℤ` for every `t ≠ 0`. -/
theorem koszul_contractible_three {Θ : Type} [LinearOrder Θ] {S : VSys Θ} {i j k : Θ}
    (h3 : ThreeDirections i j k) (h : ForwardCube S) {t : Θ → ℕ} (ht : t ≠ 0) :
    KoszulContractible S t :=
  koszulContractible_of_noType Θ S i j k h3 (forwardCube_iff_forall_noType.mp h j k) t ht

/-! ## T2 and T3 -/

section Count

variable {Θ : Type} [LinearOrder Θ] [Fintype Θ]

omit [LinearOrder Θ] in
/-- With exactly three directions, three of them are all the directions. -/
theorem exists_threeDirections_of_card (hcard : Fintype.card Θ = 3) :
    ∃ p q r : Θ, ThreeDirections p q r := by
  obtain ⟨e⟩ : Nonempty (Fin 3 ≃ Θ) := ⟨(Fintype.equivFinOfCardEq hcard).symm⟩
  refine ⟨e 0, e 1, e 2, ⟨fun h => by simpa using e.injective h,
    fun h => by simpa using e.injective h, fun h => by simpa using e.injective h, fun a => ?_⟩⟩
  obtain ⟨n, rfl⟩ := e.surjective a
  have h3n : ∀ m : Fin 3, m = 0 ∨ m = 1 ∨ m = 2 := by decide
  rcases h3n n with rfl | rfl | rfl <;> simp

omit [Fintype Θ] in
/-- A missing type, unless every type occurs. -/
theorem exists_missing_type_or_every_type (S : VSys Θ) {p q r : Θ} (h3 : ThreeDirections p q r) :
    (∃ j k, j ≠ k ∧ ∀ x b, ¬ FwdFailure S x j b k) ∨
      ((∃ x b, FwdFailure S x q b r) ∧ (∃ x b, FwdFailure S x p b r) ∧
        ∃ x b, FwdFailure S x p b q) := by
  by_cases h1 : ∃ x b, FwdFailure S x q b r
  · by_cases h2 : ∃ x b, FwdFailure S x p b r
    · by_cases h4 : ∃ x b, FwdFailure S x p b q
      · exact Or.inr ⟨h1, h2, h4⟩
      · exact Or.inl ⟨p, q, h3.ij, fun x b hf => h4 ⟨x, b, hf⟩⟩
    · exact Or.inl ⟨p, r, h3.ik, fun x b hf => h2 ⟨x, b, hf⟩⟩
  · exact Or.inl ⟨q, r, h3.jk, fun x b hf => h1 ⟨x, b, hf⟩⟩

omit [Fintype Θ] in
/-- Failures of the three types sit at three distinct bases. -/
theorem distinct_bases_of_three_types {S : VSys Θ} {p q r : Θ} (h3 : ThreeDirections p q r)
    {x₁ x₂ x₃ : Θ → ℕ} {b₁ b₂ b₃ : Θ} (f₁ : FwdFailure S x₁ q b₁ r) (f₂ : FwdFailure S x₂ p b₂ r)
    (f₃ : FwdFailure S x₃ p b₃ q) : x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ := by
  have notin : ∀ {u v w : Θ}, w ≠ u → w ≠ v → w ∉ ({u, v} : Finset Θ) := by
    intro u v w h1 h2 hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with hw | hw
    · exact h1 hw
    · exact h2 hw
  have ne_of : ∀ {s s' : Finset Θ} {w : Θ}, w ∈ s → w ∉ s' → s ≠ s' :=
    fun hw hw' e => hw' (e ▸ hw)
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · subst e
    exact ne_of (w := q) (by simp) (notin h3.ij.symm h3.jk) (fwdFailure_type_eq h3 f₁ f₂)
  · subst e
    exact ne_of (w := r) (by simp) (notin h3.ik.symm h3.jk.symm) (fwdFailure_type_eq h3 f₁ f₃)
  · subst e
    exact ne_of (w := r) (by simp) (notin h3.ik.symm h3.jk.symm) (fwdFailure_type_eq h3 f₂ f₃)

end Count

/-- T2: with exactly three directions, if `K(x, x + t)` is not exact for some legal `x` and
some `t ≠ 0`, then for all `j ≠ k` there is a forward failure of type `{j, k}`, and there are
three distinct failure bases. -/
theorem every_type_at_three_bases_of_not_koszulExact :
    ∀ (Θ : Type) [LinearOrder Θ] [Fintype Θ], Fintype.card Θ = 3 → ∀ S : VSys Θ,
      (∃ x, S.legal x ∧ ∃ t : Θ → ℕ, t ≠ 0 ∧ ¬ KoszulExact (S.shift x) t) →
        (∀ j k : Θ, j ≠ k → ∃ x b, FwdFailure S x j b k) ∧
          ∃ x₁ x₂ x₃, x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧
            FailureBase S x₁ ∧ FailureBase S x₂ ∧ FailureBase S x₃ := by
  intro Θ _ _ hcard S hbad
  obtain ⟨x, hx, t, ht, hne⟩ := hbad
  have every : ∀ j k : Θ, j ≠ k → ∃ y b, FwdFailure S y j b k := by
    intro j k hjk
    by_contra hno
    exact hne (koszulExact_of_koszulContractible
      (koszulContractible_shift_of_type_missing Θ hcard S j k hjk
        (fun y b hf => hno ⟨y, b, hf⟩) x hx t ht))
  refine ⟨every, ?_⟩
  obtain ⟨p, q, r, h3⟩ := exists_threeDirections_of_card hcard
  obtain ⟨x₁, b₁, f₁⟩ := every q r h3.jk
  obtain ⟨x₂, b₂, f₂⟩ := every p r h3.ik
  obtain ⟨x₃, b₃, f₃⟩ := every p q h3.ij
  obtain ⟨d₁, d₂, d₃⟩ := distinct_bases_of_three_types h3 f₁ f₂ f₃
  exact ⟨x₁, x₂, x₃, d₁, d₂, d₃, ⟨_, _, _, f₁⟩, ⟨_, _, _, f₂⟩, ⟨_, _, _, f₃⟩⟩

/-- T3: with exactly three directions, if every failure base is one of two points, then
`K(x, x + t)` is contractible over `ℤ` for every legal `x` and every `t ≠ 0`. -/
theorem koszulContractible_shift_of_two_bases :
    ∀ (Θ : Type) [LinearOrder Θ] [Fintype Θ], Fintype.card Θ = 3 → ∀ S : VSys Θ,
      (∃ x₁ x₂, ∀ x, FailureBase S x → x = x₁ ∨ x = x₂) →
        ∀ x, S.legal x → ∀ t : Θ → ℕ, t ≠ 0 → KoszulContractible (S.shift x) t := by
  intro Θ _ _ hcard S ⟨y₁, y₂, hy⟩ x hx t ht
  obtain ⟨p, q, r, h3⟩ := exists_threeDirections_of_card hcard
  rcases exists_missing_type_or_every_type S h3 with
    ⟨j, k, hjk, hno⟩ | ⟨⟨x₁, b₁, f₁⟩, ⟨x₂, b₂, f₂⟩, ⟨x₃, b₃, f₃⟩⟩
  · exact koszulContractible_shift_of_type_missing Θ hcard S j k hjk hno x hx t ht
  · exfalso
    obtain ⟨d₁, d₂, d₃⟩ := distinct_bases_of_three_types h3 f₁ f₂ f₃
    rcases hy x₁ ⟨_, _, _, f₁⟩ with e₁ | e₁ <;> rcases hy x₂ ⟨_, _, _, f₂⟩ with e₂ | e₂ <;>
      rcases hy x₃ ⟨_, _, _, f₃⟩ with e₃ | e₃ <;> subst_vars <;>
      first | exact d₁ rfl | exact d₂ rfl | exact d₃ rfl

/-! ## Cancellation after a run, and in every direction -/

/-- With `ThreeDirections i j k` and `NoType S j k`, first steps `j` and `k` cancel in
`S.shift (vec z)` for every run `z`. -/
theorem cancelDir_shift_of_noType :
    ∀ (Θ : Type) [DecidableEq Θ] (S : VSys Θ) (i j k : Θ), ThreeDirections i j k → NoType S j k →
      ∀ z : List Θ, IsRun S z → CancelDir (S.shift (vec z)) j ∧ CancelDir (S.shift (vec z)) k :=
  fun _ _ _ _ _ _ h3 h _ hz => cancel_absent h3 (noType_shift h hz)

/-- With `ThreeDirections i j k`, `NoType S j k` and `NoType S i k`, first steps cancel in every
direction. -/
theorem leftCancel_of_two_absent {Θ : Type*} [DecidableEq Θ] {S : VSys Θ} {i j k : Θ}
    (h3 : ThreeDirections i j k) (hjk : NoType S j k) (hik : NoType S i k) : LeftCancel S := by
  have h3' : ThreeDirections j i k := ⟨h3.ij.symm, h3.jk, h3.ik, fun a => by
    rcases h3.cover a with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)⟩
  intro a
  rcases h3.cover a with rfl | rfl | rfl
  · exact (cancel_absent h3' hik).1
  · exact (cancel_absent h3 hjk).1
  · exact (cancel_absent h3 hjk).2

/-! ## The cells without `i` -/

section IFree

variable {Θ : Type*} [DecidableEq Θ]

/-- With `ThreeDirections i j k` and `NoType S j k`, a common prefix of letters `j` and `k`
cancels. -/
theorem flips_cancel_prefix_of_noType {i j k : Θ} (h3 : ThreeDirections i j k) :
    ∀ (z : List Θ) {S : VSys Θ} {u v : List Θ}, NoType S j k → (∀ a ∈ z, a = j ∨ a = k) →
      IsRun S (z ++ u) → Flips S (z ++ u) (z ++ v) → Flips (S.shift (vec z)) u v
  | [], S, u, v, _, _, _, hf => by rw [shift_nil]; simpa using hf
  | a :: z, S, u, v, h, hz, hr, hf => by
    have ha : IsRun S [a] := isRun_of_prefix hr (by simp)
    have hca : CancelDir S a := by
      rcases hz a (List.mem_cons_self ..) with rfl | rfl
      · exact (cancel_absent h3 h).1
      · exact (cancel_absent h3 h).2
    have h1 := hca (z ++ u) (z ++ v) (by simpa using hf)
    have h2 := flips_cancel_prefix_of_noType h3 z (noType_shift h ha)
      (fun b hb => hz b (List.mem_cons_of_mem _ hb)) (isRun_shift_of_cons (by simpa using hr)) h1
    rwa [shift_shift, ← vec_cons] at h2

end IFree

/-- With `ThreeDirections i j k` and `NoType S j k`, two cells of `K(0, t)` without `i` that have
the same cube and the same composite are equal. -/
theorem cell_eq_of_comp_eq_of_not_mem :
    ∀ (Θ : Type) [LinearOrder Θ] (S : VSys Θ) (i j k : Θ), ThreeDirections i j k → NoType S j k →
      ∀ (t : Θ → ℕ) (b b' : KCell S t), i ∉ b.A → b.A = b'.A → b.comp = b'.comp → b = b' := by
  intro Θ _ S i j k h3 h t b b' hi hA hc
  obtain ⟨A, hcb, hpb, d⟩ := b
  obtain ⟨A', hcb', hpb', d'⟩ := b'
  simp only at hA hi
  subst hA
  induction d using Quot.ind with
  | mk y =>
  induction d' using Quot.ind with
  | mk y' =>
  have hf : Flips S (A.toList ++ y.1) (A.toList ++ y'.1) := mk_eq_iff.mp hc
  have hl : ∀ a ∈ A.toList, a = j ∨ a = k := by
    intro a ha
    have haA := Finset.mem_toList.mp ha
    rcases h3.cover a with rfl | hj | hk
    · exact absurd haA hi
    · exact Or.inl hj
    · exact Or.inr hk
  have := flips_cancel_prefix_of_noType h3 A.toList h hl (startRun hcb hpb y).2.1 hf
  rw [vec_toList] at this
  exact KCell.eq_of_flips rfl _ _ _ _ _ _ this

end Minerva.Experiments.RunKoszul

/-- info: 'Minerva.Experiments.RunKoszul.koszulContractible_of_noType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.koszulContractible_of_noType

/-- info: 'Minerva.Experiments.RunKoszul.koszulExact_of_koszulContractible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.koszulExact_of_koszulContractible

/-- info: 'Minerva.Experiments.RunKoszul.fwdFailure_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.fwdFailure_shift

/-- info: 'Minerva.Experiments.RunKoszul.exists_threeDirections_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.exists_threeDirections_of_ne

/-- info: 'Minerva.Experiments.RunKoszul.fwdFailure_type_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.fwdFailure_type_eq

/-- info: 'Minerva.Experiments.RunKoszul.koszulContractible_shift_of_type_missing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.koszulContractible_shift_of_type_missing

/-- info: 'Minerva.Experiments.RunKoszul.koszul_contractible_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.koszul_contractible_three

/-- info: 'Minerva.Experiments.RunKoszul.exists_threeDirections_of_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.exists_threeDirections_of_card

/-- info: 'Minerva.Experiments.RunKoszul.exists_missing_type_or_every_type' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.exists_missing_type_or_every_type

/-- info: 'Minerva.Experiments.RunKoszul.distinct_bases_of_three_types' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.distinct_bases_of_three_types

/-- info: 'Minerva.Experiments.RunKoszul.every_type_at_three_bases_of_not_koszulExact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.every_type_at_three_bases_of_not_koszulExact

/-- info: 'Minerva.Experiments.RunKoszul.koszulContractible_shift_of_two_bases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.koszulContractible_shift_of_two_bases

/-- info: 'Minerva.Experiments.RunKoszul.cancelDir_shift_of_noType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.cancelDir_shift_of_noType

/-- info: 'Minerva.Experiments.RunKoszul.leftCancel_of_two_absent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.leftCancel_of_two_absent

/-- info: 'Minerva.Experiments.RunKoszul.flips_cancel_prefix_of_noType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.flips_cancel_prefix_of_noType

/-- info: 'Minerva.Experiments.RunKoszul.cell_eq_of_comp_eq_of_not_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.cell_eq_of_comp_eq_of_not_mem
