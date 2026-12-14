import Minerva.Experiments.RunKoszul.ForwardFailures

/-!
# Cones on a direction per class, and a two-stage contracting homotopy

On `K(0, t)` of `RunKoszul`, with a direction `V κ` chosen for each class `κ`:

* `ExtendsBy v b b'`: `v ∈ b'.A` and the `v`-face of `b'` is `b`. `ContainsOrExtends V b`:
  `V b.comp ∈ b.A`, or `b` has an extension by `V b.comp`. `UniqueExtensions V`: two cells of one
  class that contain its direction and have the same face there are equal.
  `containsOrExtendsSpan V`: the chains supported on cells with `ContainsOrExtends V`.
* `coneMap V`: a cell `b` with `V b.comp ∉ b.A` and an extension by `V b.comp` goes to
  `sgn b'.A (V b.comp) • b'` for a chosen extension `b'`; every other cell goes to `0`.
  `coneMap_contract`: under `UniqueExtensions V`,
  `kbd (coneMap V z) + coneMap V (kbd z) = z` for every `z ∈ containsOrExtendsSpan V`.
* `twoStageHomotopy V₁ V₂ = coneMap V₁ + coneMap V₂ ∘ (1 - kbd ∘ coneMap V₁ - coneMap V₁ ∘ kbd)`.
  `twoStageHomotopy_contract`: under `UniqueExtensions V₂`, if
  `1 - kbd ∘ coneMap V₁ - coneMap V₁ ∘ kbd` sends every cell into `containsOrExtendsSpan V₂`,
  then `kbd (twoStageHomotopy V₁ V₂ z) + twoStageHomotopy V₁ V₂ (kbd z) = z` for every `z`.
* `KCell.eq_of_face`: two cells containing `a` with the same `a`-face are equal when
  `CancelDir` holds for `a` seen from the top of the face's cube.
* `coneCell_mem_containsOrExtendsSpan`: the cone of a cell lies in `containsOrExtendsSpan W` when
  every extension of the cell by its `V`-direction has `ContainsOrExtends W`.
-/

namespace Minerva.Experiments.RunKoszul

open Minerva.Process.Cubes Relation

variable {Θ : Type*} [LinearOrder Θ] {S : VSys Θ} {t : Θ → ℕ}

/-- `b'` extends `b` by the direction `v`. -/
def ExtendsBy (v : Θ) (b b' : KCell S t) : Prop := v ∈ b'.A ∧ b'.face v = b

/-- `b` contains the cone direction `V b.comp` of its class, or extends by it. -/
def ContainsOrExtends (V : Class S t → Θ) (b : KCell S t) : Prop :=
  V b.comp ∈ b.A ∨ ∃ b', ExtendsBy (V b.comp) b b'

/-- Extensions by the cone directions `V` are unique: two cells of one class that contain its
direction and have the same face there are equal. -/
def UniqueExtensions (V : Class S t → Θ) : Prop :=
  ∀ b b' : KCell S t, b.comp = b'.comp → V b.comp ∈ b.A → V b.comp ∈ b'.A →
    b.face (V b.comp) = b'.face (V b.comp) → b = b'

open Classical in
/-- The cone on the direction of the class, on one cell. -/
noncomputable def coneCell (V : Class S t → Θ) (b : KCell S t) : KCell S t →₀ ℤ :=
  if h : V b.comp ∉ b.A ∧ ∃ b', ExtendsBy (V b.comp) b b' then
    sgn h.2.choose.A (V b.comp) • Finsupp.single h.2.choose 1
  else 0

/-- The cone, on chains. -/
noncomputable def coneMap (V : Class S t → Θ) : (KCell S t →₀ ℤ) →ₗ[ℤ] (KCell S t →₀ ℤ) :=
  Finsupp.linearCombination ℤ (coneCell V)

/-- Chains of cells with `ContainsOrExtends V`. -/
def containsOrExtendsSpan (V : Class S t → Θ) : Submodule ℤ (KCell S t →₀ ℤ) :=
  Finsupp.supported ℤ ℤ {b | ContainsOrExtends V b}

private theorem sgn_mul_self (A : Finset Θ) (a : Θ) : sgn A a * sgn A a = 1 := by
  simp only [sgn, ← mul_pow]
  norm_num

/-- The sign identity of the cone: deleting `v` then `a` against deleting `a` then `v`. -/
private theorem sgn_pair {B : Finset Θ} {a v : Θ} (ha : a ∈ B) (hv : v ∈ B) (hne : a ≠ v) :
    sgn B v * sgn B a + sgn (B.erase v) a * sgn (B.erase a) v = 0 := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [sgn_erase_of_le h.le, sgn_erase_of_lt ha h]; ring
  · rw [sgn_erase_of_lt hv h, sgn_erase_of_le h.le]; ring

private theorem extBy_comp {v : Θ} {b c : KCell S t} (h : ExtendsBy v b c) : c.comp = b.comp := by
  have := KCell.comp_face c h.1
  rw [h.2] at this
  exact this.symm

private theorem extBy_unique {V : Class S t → Θ} (hU : UniqueExtensions V) {b c d : KCell S t}
    (hc : ExtendsBy (V b.comp) b c) (hd : ExtendsBy (V b.comp) b d) : c = d := by
  have e1 := extBy_comp hc
  have e2 := extBy_comp hd
  refine hU c d (e1.trans e2.symm) ?_ ?_ ?_
  · rw [e1]; exact hc.1
  · rw [e1]; exact hd.1
  · rw [e1, hc.2, hd.2]

private theorem coneCell_of_mem {V : Class S t → Θ} {b : KCell S t} (h : V b.comp ∈ b.A) :
    coneCell V b = 0 := by
  unfold coneCell
  rw [dif_neg (fun h' => h'.1 h)]

private theorem coneCell_of_ext {V : Class S t → Θ} (hU : UniqueExtensions V) {b c : KCell S t}
    (hv : V b.comp ∉ b.A) (hc : ExtendsBy (V b.comp) b c) :
    coneCell V b = sgn c.A (V b.comp) • Finsupp.single c 1 := by
  have h : V b.comp ∉ b.A ∧ ∃ b', ExtendsBy (V b.comp) b b' := ⟨hv, c, hc⟩
  unfold coneCell
  rw [dif_pos h, extBy_unique hU h.2.choose_spec hc]

private theorem coneMap_single (V : Class S t → Θ) (b : KCell S t) :
    coneMap V (Finsupp.single b 1) = coneCell V b := by
  simp [coneMap]

private theorem coneMap_cellBd (V : Class S t → Θ) (b : KCell S t) :
    coneMap V (cellBd b) = ∑ a ∈ b.A, sgn b.A a • coneCell V (b.face a) := by
  simp only [cellBd, map_sum, map_zsmul, coneMap_single]

/-- The contraction identity on one cell with `ContainsOrExtends V`. -/
private theorem coneMap_contract_single {V : Class S t → Θ} (hU : UniqueExtensions V)
    {b : KCell S t} (hb : ContainsOrExtends V b) :
    kbd (coneCell V b) + coneMap V (cellBd b) = Finsupp.single b 1 := by
  rw [coneMap_cellBd]
  by_cases hv : V b.comp ∈ b.A
  · rw [coneCell_of_mem hv, map_zero, zero_add, ← Finset.add_sum_erase b.A _ hv]
    rw [Finset.sum_eq_zero fun a ha => by
      have hab : a ≠ V b.comp := Finset.ne_of_mem_erase ha
      have ha' := Finset.mem_of_mem_erase ha
      have hmem : V (b.face a).comp ∈ (b.face a).A := by
        rw [KCell.comp_face b ha', KCell.face_A b ha']
        exact Finset.mem_erase.mpr ⟨Ne.symm hab, hv⟩
      rw [coneCell_of_mem hmem, smul_zero]]
    have hfv : V (b.face (V b.comp)).comp ∉ (b.face (V b.comp)).A := by
      rw [KCell.comp_face b hv, KCell.face_A b hv]
      exact Finset.notMem_erase _ _
    have hext : ExtendsBy (V (b.face (V b.comp)).comp) (b.face (V b.comp)) b := by
      rw [KCell.comp_face b hv]
      exact ⟨hv, rfl⟩
    rw [add_zero, coneCell_of_ext hU hfv hext, KCell.comp_face b hv, smul_smul, sgn_mul_self,
      one_smul]
  · obtain ⟨c, hc⟩ := hb.resolve_left hv
    have hbA : b.A = c.A.erase (V b.comp) := by
      have := KCell.face_A c hc.1
      rwa [hc.2] at this
    have hterm : ∀ a ∈ b.A, sgn b.A a • coneCell V (b.face a) =
        (sgn b.A a * sgn (c.A.erase a) (V b.comp)) • Finsupp.single (c.face a) (1 : ℤ) := by
      intro a ha
      have hac : a ∈ c.A := by
        have := ha
        rw [hbA] at this
        exact Finset.mem_of_mem_erase this
      have hav : a ≠ V b.comp := fun e => hv (e ▸ ha)
      have hfv : V (b.face a).comp ∉ (b.face a).A := by
        rw [KCell.comp_face b ha, KCell.face_A b ha]
        exact fun h => hv (Finset.mem_of_mem_erase h)
      have hext : ExtendsBy (V (b.face a).comp) (b.face a) (c.face a) := by
        rw [KCell.comp_face b ha]
        refine ⟨?_, ?_⟩
        · rw [KCell.face_A c hac]
          exact Finset.mem_erase.mpr ⟨Ne.symm hav, hc.1⟩
        · rw [KCell.face_face c hac hc.1 hav, hc.2]
      rw [coneCell_of_ext hU hfv hext, KCell.comp_face b ha, KCell.face_A c hac, smul_smul]
    rw [coneCell_of_ext hU hv hc, map_zsmul, kbd_single, cellBd, Finset.sum_congr rfl hterm,
      ← Finset.add_sum_erase c.A _ hc.1, hbA, hc.2, smul_add, smul_smul, sgn_mul_self, one_smul,
      Finset.smul_sum, add_assoc, ← Finset.sum_add_distrib, add_eq_left]
    refine Finset.sum_eq_zero fun a ha => ?_
    rw [smul_smul, ← add_smul,
      sgn_pair (Finset.mem_of_mem_erase ha) hc.1 (Finset.ne_of_mem_erase ha), zero_smul]

/-- Under `UniqueExtensions V`, the cone is a contracting homotopy on `containsOrExtendsSpan V`. -/
theorem coneMap_contract {V : Class S t → Θ} (hU : UniqueExtensions V) {z : KCell S t →₀ ℤ}
    (hz : z ∈ containsOrExtendsSpan V) : kbd (coneMap V z) + coneMap V (kbd z) = z := by
  conv_rhs => rw [← Finsupp.sum_single z]
  conv_lhs => rw [← Finsupp.sum_single z]
  simp only [Finsupp.sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [← mul_one (z b), ← smul_eq_mul, ← Finsupp.smul_single, map_zsmul, map_zsmul, map_zsmul,
    map_zsmul, ← smul_add, coneMap_single, kbd_single,
    coneMap_contract_single hU ((Finsupp.mem_supported _ _).mp hz hb)]

/-- The two-stage homotopy `h₁ + h₂ ∘ (1 - ∂ h₁ - h₁ ∂)`. -/
noncomputable def twoStageHomotopy (V₁ V₂ : Class S t → Θ) :
    (KCell S t →₀ ℤ) →ₗ[ℤ] (KCell S t →₀ ℤ) :=
  coneMap V₁ + coneMap V₂ ∘ₗ (LinearMap.id - kbd ∘ₗ coneMap V₁ - coneMap V₁ ∘ₗ kbd)

/-- Under `UniqueExtensions V₂`, if `1 - kbd ∘ coneMap V₁ - coneMap V₁ ∘ kbd` sends every cell into
`containsOrExtendsSpan V₂`, the two-stage homotopy is a contracting homotopy. -/
theorem twoStageHomotopy_contract {V₁ V₂ : Class S t → Θ} (hU : UniqueExtensions V₂)
    (hP : ∀ b : KCell S t, Finsupp.single b 1 - kbd (coneMap V₁ (Finsupp.single b 1)) -
      coneMap V₁ (kbd (Finsupp.single b 1)) ∈ containsOrExtendsSpan V₂) :
    ∀ z, kbd (twoStageHomotopy V₁ V₂ z) + twoStageHomotopy V₁ V₂ (kbd z) = z := by
  have e : ∀ w, w - kbd (coneMap V₁ w) - coneMap V₁ (kbd w) =
      (LinearMap.id - kbd ∘ₗ coneMap V₁ - coneMap V₁ ∘ₗ kbd :
        (KCell S t →₀ ℤ) →ₗ[ℤ] (KCell S t →₀ ℤ)) w := fun _ => rfl
  have hPmem : ∀ w, w - kbd (coneMap V₁ w) - coneMap V₁ (kbd w) ∈ containsOrExtendsSpan V₂ := by
    intro w
    rw [e, ← Finsupp.sum_single w, Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun b _ => ?_
    rw [← mul_one (w b), ← smul_eq_mul, ← Finsupp.smul_single, map_zsmul, ← e]
    exact Submodule.smul_mem _ _ (hP b)
  intro z
  have hQ := coneMap_contract hU (hPmem z)
  have hkQ : kbd (z - kbd (coneMap V₁ z) - coneMap V₁ (kbd z)) =
      kbd z - kbd (coneMap V₁ (kbd z)) - coneMap V₁ (kbd (kbd z)) := by
    rw [map_sub, map_sub, kbd_kbd, kbd_kbd, map_zero, sub_zero, sub_zero]
  rw [hkQ] at hQ
  simp only [twoStageHomotopy, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.id_apply, map_add]
  rw [add_add_add_comm, hQ]
  abel

/-- Two cells containing `a` with the same `a`-face are equal when first steps `a` cancel seen
from the top of the face's cube. -/
theorem KCell.eq_of_face {b b' : KCell S t} {a : Θ} (ha : a ∈ b.A) (ha' : a ∈ b'.A)
    (hf : b.face a = b'.face a) (hc : CancelDir (S.shift (up 0 (b.A.erase a))) a) : b = b' := by
  obtain ⟨A, hc0, hp, d⟩ := b
  obtain ⟨A', hc0', hp', d'⟩ := b'
  induction d using Quot.ind with
  | mk y =>
  induction d' using Quot.ind with
  | mk y' =>
  simp only at ha ha' hc
  rw [KCell.face_mk hc0 hp y ha, KCell.face_mk hc0' hp' y' ha'] at hf
  have hA : A = A' := by
    have h1 := congrArg KCell.A hf
    simp only at h1
    rw [← Finset.insert_erase ha, h1, Finset.insert_erase ha']
  subst hA
  rw [KCell.mk.injEq] at hf
  have hfl := mk_eq_iff.mp (eq_of_heq hf.2)
  have h2 := hc y.1 y'.1 hfl
  rw [shift_shift, up_erase_add ha] at h2
  exact KCell.eq_of_flips rfl hc0 hc0' hp hp' y y' h2

/-- The cone of a cell lies in `containsOrExtendsSpan W` when every extension of the cell by its
direction has `ContainsOrExtends W`. -/
theorem coneCell_mem_containsOrExtendsSpan {V W : Class S t → Θ} {b : KCell S t}
    (h : ∀ b', ExtendsBy (V b.comp) b b' → ContainsOrExtends W b') :
    coneCell V b ∈ containsOrExtendsSpan W := by
  unfold coneCell
  split_ifs with hb
  · exact Submodule.smul_mem _ _ (Finsupp.single_mem_supported ℤ _ (h _ hb.2.choose_spec))
  · exact Submodule.zero_mem _

end Minerva.Experiments.RunKoszul

/-- info: 'Minerva.Experiments.RunKoszul.coneMap_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.coneMap_contract

/-- info: 'Minerva.Experiments.RunKoszul.twoStageHomotopy_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.twoStageHomotopy_contract

/-- info: 'Minerva.Experiments.RunKoszul.KCell.eq_of_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.KCell.eq_of_face

/-- info: 'Minerva.Experiments.RunKoszul.coneCell_mem_containsOrExtendsSpan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.coneCell_mem_containsOrExtendsSpan
