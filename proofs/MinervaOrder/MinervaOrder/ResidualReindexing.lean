/-
Residual-preserving reindexing of lower-set lattices.

Reindexing along a monotone map has two directions. Direct image with
lower closure is the left adjoint; inverse image is its right adjoint.
Each direction preserves co-Heyting subtraction under its own exact
condition, and the two conditions do not coincide. This module owns
the classification: order reflection is exactly direct subtraction
preservation at any preorders; for a partial-order target, upward
exact lifting is exactly inverse subtraction preservation and
downward exact lifting is exactly inverse implication preservation,
while their sufficiency directions hold at any preorders; upward
cofinal lifting is exactly inverse boundary preservation. Essential
surjectivity, the dependent-product condition, classifies the
counit and is not a residual condition.

The module states each law on the canonical lattice `LowerSet`. It
installs no instance on a raw carrier and exports no boundary
operation on a repair carrier; `Coheyting.boundary` appears only as
the Mathlib lattice term whose transport is classified. Typed repair
transport lives in `ResidualTransport`.
-/
import Mathlib.Order.Heyting.Boundary
import Mathlib.Order.Heyting.Hom
import Mathlib.Order.Preorder.Finite
import Mathlib.Order.UpperLower.CompleteLattice
import MinervaOrder.WorldReindexing

namespace MinervaOrder

namespace ResidualReindexing

open WorldReindexing

variable {α β γ : Type*}

/-! ## Residual membership formulas -/

/-- Co-Heyting subtraction on lower sets is the lower closure of the
set difference. -/
theorem sdiff_eq_lowerClosure [Preorder α] (A B : LowerSet α) :
    A \ B = lowerClosure ((A : Set α) \ (B : Set α)) := by
  refine le_antisymm ?_ ?_
  · rw [sdiff_le_iff]
    intro a ha
    refine LowerSet.mem_sup_iff.mpr ?_
    by_cases hb : a ∈ B
    · exact Or.inl hb
    · exact Or.inr (subset_lowerClosure ⟨ha, hb⟩)
  · intro p hp
    obtain ⟨a, ⟨haA, haB⟩, hpa⟩ := mem_lowerClosure.mp hp
    have hsup : a ∈ B ⊔ A \ B :=
      (le_sup_sdiff : A ≤ B ⊔ A \ B) haA
    rcases LowerSet.mem_sup_iff.mp hsup with hmem | hmem
    · exact absurd hmem haB
    · exact (A \ B).lower hpa hmem

@[simp]
theorem mem_sdiff [Preorder α] (A B : LowerSet α) (p : α) :
    p ∈ A \ B ↔ ∃ a, a ∈ A ∧ a ∉ B ∧ p ≤ a := by
  rw [sdiff_eq_lowerClosure]
  simp only [mem_lowerClosure, Set.mem_sdiff, SetLike.mem_coe]
  exact ⟨fun ⟨a, ⟨haA, haB⟩, hpa⟩ => ⟨a, haA, haB, hpa⟩,
    fun ⟨a, haA, haB, hpa⟩ => ⟨a, ⟨haA, haB⟩, hpa⟩⟩

/-- Heyting implication on lower sets is the predecessor-relative
inclusion predicate. -/
@[simp]
theorem mem_himp [Preorder α] (A B : LowerSet α) (p : α) :
    p ∈ A ⇨ B ↔ ∀ q, q ≤ p → q ∈ A → q ∈ B := by
  constructor
  · intro hp q hqp hqA
    exact (himp_inf_le : (A ⇨ B) ⊓ A ≤ B)
      (LowerSet.mem_inf_iff.mpr ⟨(A ⇨ B).lower hqp hp, hqA⟩)
  · intro hp
    have hS : (⟨{r | ∀ q, q ≤ r → q ∈ A → q ∈ B},
        fun r' r hrr' hr' q hqr hqA =>
          hr' q (hqr.trans hrr') hqA⟩ : LowerSet α) ≤ A ⇨ B := by
      rw [le_himp_iff]
      intro r hr
      obtain ⟨hrS, hrA⟩ := LowerSet.mem_inf_iff.mp hr
      exact hrS r le_rfl hrA
    exact hS hp

/-- Direct image of a principal lower set is principal. -/
@[simp]
theorem lowerMap_Iic [Preorder α] [Preorder β] (f : α →o β) (a : α) :
    lowerMap f (LowerSet.Iic a) = LowerSet.Iic (f a) := by
  refine SetLike.ext fun q => ?_
  simp only [mem_lowerMap, LowerSet.mem_Iic_iff]
  exact ⟨fun ⟨p, hpa, hqp⟩ => hqp.trans (f.mono hpa),
    fun hq => ⟨a, le_rfl, hq⟩⟩

/-! ## Inverse image and the adjunction -/

/-- Inverse image of a lower set, the right adjoint to `lowerMap`. -/
def lowerComap [Preorder α] [Preorder β] (f : α →o β) :
    LowerSet β →o LowerSet α where
  toFun target :=
    { carrier := f ⁻¹' (target : Set β)
      lower' := fun _ _ hba ha => target.lower (f.mono hba) ha }
  monotone' _ _ h _ ha := h ha

@[simp]
theorem mem_lowerComap [Preorder α] [Preorder β] (f : α →o β)
    (target : LowerSet β) (a : α) :
    a ∈ lowerComap f target ↔ f a ∈ target :=
  Iff.rfl

@[simp]
theorem lowerComap_bot [Preorder α] [Preorder β] (f : α →o β) :
    lowerComap f (⊥ : LowerSet β) = ⊥ :=
  SetLike.ext fun a => by simp

@[simp]
theorem lowerComap_top [Preorder α] [Preorder β] (f : α →o β) :
    lowerComap f (⊤ : LowerSet β) = ⊤ :=
  SetLike.ext fun a => by simp

@[simp]
theorem lowerComap_sup [Preorder α] [Preorder β] (f : α →o β)
    (left right : LowerSet β) :
    lowerComap f (left ⊔ right) =
      lowerComap f left ⊔ lowerComap f right :=
  SetLike.ext fun a => by
    simp [LowerSet.mem_sup_iff]

@[simp]
theorem lowerComap_inf [Preorder α] [Preorder β] (f : α →o β)
    (left right : LowerSet β) :
    lowerComap f (left ⊓ right) =
      lowerComap f left ⊓ lowerComap f right :=
  SetLike.ext fun a => by
    simp [LowerSet.mem_inf_iff]

@[simp]
theorem lowerComap_id [Preorder α] :
    lowerComap (OrderHom.id : α →o α) = OrderHom.id := by
  refine OrderHom.ext _ _ (funext fun target => ?_)
  exact SetLike.ext fun a => Iff.rfl

@[simp]
theorem lowerComap_comp [Preorder α] [Preorder β] [Preorder γ]
    (g : β →o γ) (f : α →o β) :
    lowerComap (g.comp f) =
      (lowerComap f).comp (lowerComap g) := by
  refine OrderHom.ext _ _ (funext fun target => ?_)
  exact SetLike.ext fun a => Iff.rfl

/-- The reindexing adjunction: direct image with lower closure is
left adjoint to inverse image. -/
theorem lowerMap_galoisConnection [Preorder α] [Preorder β]
    (f : α →o β) :
    GaloisConnection (lowerMap f) (lowerComap f) := by
  intro A C
  constructor
  · intro h a ha
    exact h ((mem_lowerMap f A (f a)).mpr ⟨a, ha, le_rfl⟩)
  · intro h b hb
    obtain ⟨a, ha, hba⟩ := (mem_lowerMap f A b).mp hb
    exact C.lower hba (h ha)

/-! ## Elementary map conditions -/

/-- The map reflects order. On posets this is exactly an order
embedding. -/
def OrderReflecting [Preorder α] [Preorder β] (f : α →o β) : Prop :=
  ∀ ⦃x y : α⦄, f x ≤ f y → x ≤ y

/-- Every target successor of an image has an exact source lift:
`f` maps `↑p` onto `↑(f p)`. -/
def UpLift [Preorder α] [Preorder β] (f : α →o β) : Prop :=
  ∀ ⦃p : α⦄ ⦃q : β⦄, f p ≤ q → ∃ p', p ≤ p' ∧ f p' = q

/-- Every target predecessor of an image has an exact source lift. -/
def DownLift [Preorder α] [Preorder β] (f : α →o β) : Prop :=
  ∀ ⦃p : α⦄ ⦃q : β⦄, q ≤ f p → ∃ p', p' ≤ p ∧ f p' = q

/-- Every common target lower bound of two images lies below the
image of a common source lower bound. -/
def CommonLowerLift [Preorder α] [Preorder β] (f : α →o β) : Prop :=
  ∀ ⦃a b : α⦄ ⦃q : β⦄, q ≤ f a → q ≤ f b →
    ∃ c, c ≤ a ∧ c ≤ b ∧ q ≤ f c

/-- Every target successor of an image is dominated by the image of a
source successor. Weaker than `UpLift`: the lift may overshoot. -/
def UpCofinal [Preorder α] [Preorder β] (f : α →o β) : Prop :=
  ∀ ⦃p : α⦄ ⦃q : β⦄, f p ≤ q → ∃ p', p ≤ p' ∧ q ≤ f p'

theorem UpLift.upCofinal [Preorder α] [Preorder β] {f : α →o β}
    (h : UpLift f) : UpCofinal f := fun _ _ hpq =>
  let ⟨p', hpp', hfp'⟩ := h hpq
  ⟨p', hpp', hfp'.ge⟩

theorem OrderReflecting.comp [Preorder α] [Preorder β] [Preorder γ]
    {g : β →o γ} {f : α →o β}
    (hg : OrderReflecting g) (hf : OrderReflecting f) :
    OrderReflecting (g.comp f) := fun _ _ h => hf (hg h)

theorem UpLift.comp [Preorder α] [Preorder β] [Preorder γ]
    {g : β →o γ} {f : α →o β} (hg : UpLift g) (hf : UpLift f) :
    UpLift (g.comp f) := by
  intro p r hpr
  obtain ⟨q', hq', hgq'⟩ := hg hpr
  obtain ⟨p', hp', hfp'⟩ := hf hq'
  exact ⟨p', hp', by simp [OrderHom.comp_coe, Function.comp, hfp', hgq']⟩

theorem DownLift.comp [Preorder α] [Preorder β] [Preorder γ]
    {g : β →o γ} {f : α →o β} (hg : DownLift g) (hf : DownLift f) :
    DownLift (g.comp f) := by
  intro p r hpr
  obtain ⟨q', hq', hgq'⟩ := hg hpr
  obtain ⟨p', hp', hfp'⟩ := hf hq'
  exact ⟨p', hp', by simp [OrderHom.comp_coe, Function.comp, hfp', hgq']⟩

theorem CommonLowerLift.comp [Preorder α] [Preorder β] [Preorder γ]
    {g : β →o γ} {f : α →o β}
    (hg : CommonLowerLift g) (hf : CommonLowerLift f) :
    CommonLowerLift (g.comp f) := by
  intro a b r hra hrb
  obtain ⟨c', hc'a, hc'b, hrc'⟩ := hg hra hrb
  obtain ⟨c, hca, hcb, hc'c⟩ := hf hc'a hc'b
  exact ⟨c, hca, hcb, hrc'.trans (g.mono hc'c)⟩

theorem UpCofinal.comp [Preorder α] [Preorder β] [Preorder γ]
    {g : β →o γ} {f : α →o β} (hg : UpCofinal g) (hf : UpCofinal f) :
    UpCofinal (g.comp f) := by
  intro p r hpr
  obtain ⟨q', hq', hrq'⟩ := hg hpr
  obtain ⟨p', hp', hq'p'⟩ := hf hq'
  exact ⟨p', hp', hrq'.trans (g.mono hq'p')⟩

/-! ## Universal lax residual laws

Every monotone map has these inequalities. They are the sound
fallback; reversing any of them requires the exact condition of the
matching classification below. -/

theorem sdiff_lowerMap_le [Preorder α] [Preorder β] (f : α →o β)
    (A B : LowerSet α) :
    lowerMap f A \ lowerMap f B ≤ lowerMap f (A \ B) :=
  sdiff_le_iff.mpr <| by
    rw [← lowerMap_sup]
    exact lowerMap_mono f le_sup_sdiff

theorem sdiff_lowerComap_le [Preorder α] [Preorder β] (f : α →o β)
    (C D : LowerSet β) :
    lowerComap f C \ lowerComap f D ≤ lowerComap f (C \ D) :=
  sdiff_le_iff.mpr <| by
    rw [← lowerComap_sup]
    exact (lowerComap f).mono le_sup_sdiff

theorem lowerComap_himp_le [Preorder α] [Preorder β] (f : α →o β)
    (C D : LowerSet β) :
    lowerComap f (C ⇨ D) ≤ lowerComap f C ⇨ lowerComap f D :=
  le_himp_iff.mpr <| by
    rw [← lowerComap_inf]
    exact (lowerComap f).mono himp_inf_le

/-! ## Direct image: subtraction is order reflection

The direct classification is the fully-faithful side of the
adjunction: unit equality, injectivity, and subtraction preservation
coincide, and none of them is a surjectivity condition. -/

/-- Exact direct subtraction under order reflection. -/
theorem lowerMap_sdiff_of_orderReflecting [Preorder α] [Preorder β]
    {f : α →o β} (hf : OrderReflecting f) (A B : LowerSet α) :
    lowerMap f (A \ B) = lowerMap f A \ lowerMap f B := by
  refine le_antisymm ?_ (sdiff_lowerMap_le f A B)
  intro q hq
  obtain ⟨p, hp, hqp⟩ := (mem_lowerMap f (A \ B) q).mp hq
  obtain ⟨a, haA, haB, hpa⟩ := (mem_sdiff A B p).mp hp
  refine (mem_sdiff _ _ q).mpr ⟨f a, ?_, ?_, hqp.trans (f.mono hpa)⟩
  · exact (mem_lowerMap f A (f a)).mpr ⟨a, haA, le_rfl⟩
  · intro hmem
    obtain ⟨b, hbB, hab⟩ := (mem_lowerMap f B (f a)).mp hmem
    exact haB (B.lower (hf hab) hbB)

/-- Direct image preserves co-Heyting subtraction exactly when the
map reflects order. The necessity direction probes principal pairs. -/
theorem lowerMap_sdiff_iff_orderReflecting [Preorder α] [Preorder β]
    (f : α →o β) :
    (∀ A B : LowerSet α,
      lowerMap f (A \ B) = lowerMap f A \ lowerMap f B) ↔
      OrderReflecting f := by
  refine ⟨fun h x y hxy => ?_,
    fun hf A B => lowerMap_sdiff_of_orderReflecting hf A B⟩
  by_contra hxy'
  have hbot :
      lowerMap f (LowerSet.Iic x) \ lowerMap f (LowerSet.Iic y) = ⊥ := by
    rw [lowerMap_Iic, lowerMap_Iic, sdiff_eq_bot_iff]
    intro q hq
    exact LowerSet.mem_Iic_iff.mpr
      ((LowerSet.mem_Iic_iff.mp hq).trans hxy)
  have hmem :
      f x ∈ lowerMap f (LowerSet.Iic x \ LowerSet.Iic y) :=
    (mem_lowerMap _ _ _).mpr
      ⟨x, (mem_sdiff _ _ _).mpr
        ⟨x, LowerSet.mem_Iic_iff.mpr le_rfl,
          fun hc => hxy' (LowerSet.mem_Iic_iff.mp hc), le_rfl⟩,
        le_rfl⟩
  rw [h, hbot] at hmem
  simp at hmem

/-- Unit equality is order reflection: the counit-free half of the
adjunction detects exactly the embeddings. -/
theorem lowerComap_lowerMap_eq_iff_orderReflecting
    [Preorder α] [Preorder β] (f : α →o β) :
    (∀ A : LowerSet α, lowerComap f (lowerMap f A) = A) ↔
      OrderReflecting f := by
  constructor
  · intro h x y hxy
    have hx : x ∈ lowerComap f (lowerMap f (LowerSet.Iic y)) :=
      (mem_lowerComap _ _ _).mpr
        ((mem_lowerMap _ _ _).mpr
          ⟨y, LowerSet.mem_Iic_iff.mpr le_rfl, hxy⟩)
    rw [h] at hx
    exact LowerSet.mem_Iic_iff.mp hx
  · intro hf A
    refine le_antisymm ?_ ((lowerMap_galoisConnection f).le_u_l A)
    intro p hp
    obtain ⟨a, ha, hpa⟩ :=
      (mem_lowerMap f A (f p)).mp ((mem_lowerComap _ _ _).mp hp)
    exact A.lower (hf hpa) ha

/-- Injectivity of direct image is order reflection. -/
theorem lowerMap_injective_iff_orderReflecting
    [Preorder α] [Preorder β] (f : α →o β) :
    Function.Injective (lowerMap f) ↔ OrderReflecting f := by
  constructor
  · intro h x y hxy
    have hsup :
        lowerMap f (LowerSet.Iic x ⊔ LowerSet.Iic y) =
          lowerMap f (LowerSet.Iic y) := by
      rw [lowerMap_sup, lowerMap_Iic, lowerMap_Iic]
      refine sup_eq_right.mpr fun q hq => ?_
      exact LowerSet.mem_Iic_iff.mpr
        ((LowerSet.mem_Iic_iff.mp hq).trans hxy)
    have hIic := h hsup
    have hx : x ∈ LowerSet.Iic x ⊔ LowerSet.Iic y :=
      LowerSet.mem_sup_iff.mpr
        (Or.inl (LowerSet.mem_Iic_iff.mpr le_rfl))
    rw [hIic] at hx
    exact LowerSet.mem_Iic_iff.mp hx
  · intro hf
    exact Function.LeftInverse.injective
      (fun A => (lowerComap_lowerMap_eq_iff_orderReflecting f).mpr hf A)

/-! ## Direct image: meets are lifting laws

Meets and subtraction are independent for direct image. Binary meets
are a common-lower-bound lifting law; all finite meets, top included,
are exactly a left adjoint to the base map. -/

/-- Direct image preserves binary meets exactly under common-lower
lifting. The necessity direction probes principal pairs. -/
theorem lowerMap_inf_iff_commonLowerLift [Preorder α] [Preorder β]
    (f : α →o β) :
    (∀ A B : LowerSet α,
      lowerMap f (A ⊓ B) = lowerMap f A ⊓ lowerMap f B) ↔
      CommonLowerLift f := by
  constructor
  · intro h a b q hqa hqb
    have hq : q ∈ lowerMap f (LowerSet.Iic a ⊓ LowerSet.Iic b) := by
      rw [h, lowerMap_Iic, lowerMap_Iic]
      exact LowerSet.mem_inf_iff.mpr
        ⟨LowerSet.mem_Iic_iff.mpr hqa, LowerSet.mem_Iic_iff.mpr hqb⟩
    obtain ⟨c, hc, hqc⟩ := (mem_lowerMap _ _ _).mp hq
    obtain ⟨hca, hcb⟩ := LowerSet.mem_inf_iff.mp hc
    exact ⟨c, LowerSet.mem_Iic_iff.mp hca,
      LowerSet.mem_Iic_iff.mp hcb, hqc⟩
  · intro hf A B
    refine le_antisymm
      (le_inf (lowerMap_mono f inf_le_left)
        (lowerMap_mono f inf_le_right)) ?_
    intro q hq
    obtain ⟨hqA, hqB⟩ := LowerSet.mem_inf_iff.mp hq
    obtain ⟨a, haA, hqa⟩ := (mem_lowerMap f A q).mp hqA
    obtain ⟨b, hbB, hqb⟩ := (mem_lowerMap f B q).mp hqB
    obtain ⟨c, hca, hcb, hqc⟩ := hf hqa hqb
    exact (mem_lowerMap _ _ _).mpr
      ⟨c, LowerSet.mem_inf_iff.mpr
        ⟨A.lower hca haA, B.lower hcb hbB⟩, hqc⟩

/-- Under a left adjoint to the base map, direct image is inverse
image along the adjoint. -/
theorem mem_lowerMap_of_galoisConnection [Preorder α] [Preorder β]
    {f : α →o β} {g : β → α} (hgc : GaloisConnection g f)
    (A : LowerSet α) (q : β) :
    q ∈ lowerMap f A ↔ g q ∈ A := by
  constructor
  · intro hq
    obtain ⟨a, ha, hqa⟩ := (mem_lowerMap _ _ _).mp hq
    exact A.lower ((hgc q a).mpr hqa) ha
  · intro hq
    exact (mem_lowerMap _ _ _).mpr ⟨g q, hq, hgc.le_u_l q⟩

theorem lowerMap_inf_of_galoisConnection [Preorder α] [Preorder β]
    {f : α →o β} {g : β → α} (hgc : GaloisConnection g f)
    (A B : LowerSet α) :
    lowerMap f (A ⊓ B) = lowerMap f A ⊓ lowerMap f B :=
  SetLike.ext fun q => by
    simp only [LowerSet.mem_inf_iff, mem_lowerMap_of_galoisConnection hgc]

theorem lowerMap_top_of_galoisConnection [Preorder α] [Preorder β]
    {f : α →o β} {g : β → α} (hgc : GaloisConnection g f) :
    lowerMap f (⊤ : LowerSet α) = ⊤ :=
  SetLike.ext fun q => by
    simp only [mem_lowerMap_of_galoisConnection hgc]
    simp

/-- Direct image preserves all finite meets, top included, exactly
when the base map has a left adjoint. Finiteness turns the directed
source cones into least elements. -/
theorem lowerMap_inf_top_iff_exists_leftAdjoint
    [PartialOrder α] [PartialOrder β] [Finite α] (f : α →o β) :
    ((∀ A B : LowerSet α,
        lowerMap f (A ⊓ B) = lowerMap f A ⊓ lowerMap f B) ∧
      lowerMap f (⊤ : LowerSet α) = ⊤) ↔
      ∃ g : β → α, GaloisConnection g f := by
  constructor
  · rintro ⟨hinf, htop⟩
    have hcll := (lowerMap_inf_iff_commonLowerLift f).mp hinf
    have hleast : ∀ q : β, ∃ m, q ≤ f m ∧ ∀ x, q ≤ f x → m ≤ x := by
      intro q
      have hne : {p : α | q ≤ f p}.Nonempty := by
        have hq : q ∈ lowerMap f (⊤ : LowerSet α) := by
          rw [htop]; trivial
        obtain ⟨p, _, hqp⟩ := (mem_lowerMap _ _ _).mp hq
        exact ⟨p, hqp⟩
      obtain ⟨m, hm⟩ :=
        Set.toFinite {p : α | q ≤ f p} |>.exists_minimal hne
      refine ⟨m, hm.prop, fun x hx => ?_⟩
      obtain ⟨c, hcm, hcx, hqc⟩ := hcll hm.prop hx
      exact (hm.le_of_le hqc hcm).trans hcx
    choose g hg hgle using hleast
    exact ⟨g, fun q p => ⟨fun h => (hg q).trans (f.mono h),
      fun h => hgle q p h⟩⟩
  · rintro ⟨g, hgc⟩
    exact ⟨fun A B => lowerMap_inf_of_galoisConnection hgc A B,
      lowerMap_top_of_galoisConnection hgc⟩

/-! ## Inverse image: the two residuals are lifting laws

Inverse image is already a bounded lattice homomorphism. The two
residuals are independent cone conditions: subtraction is upward
exact lifting, implication is downward exact lifting. Sufficiency
holds at any preorders. The equality-based lifting laws are exact
for a partial-order target; a raw preorder target needs lifting up
to mutual comparability, which stays gated on a consumer. -/

/-- Exact inverse subtraction under upward exact lifting. -/
theorem lowerComap_sdiff_of_upLift [Preorder α] [Preorder β]
    {f : α →o β} (hf : UpLift f) (C D : LowerSet β) :
    lowerComap f (C \ D) = lowerComap f C \ lowerComap f D := by
  refine le_antisymm ?_ (sdiff_lowerComap_le f C D)
  intro p hp
  obtain ⟨q, hqC, hqD, hpq⟩ :=
    (mem_sdiff C D (f p)).mp ((mem_lowerComap _ _ _).mp hp)
  obtain ⟨p', hpp', hfp'⟩ := hf hpq
  exact (mem_sdiff _ _ p).mpr
    ⟨p', (mem_lowerComap _ _ _).mpr (hfp' ▸ hqC),
      fun hc => hqD (hfp' ▸ (mem_lowerComap _ _ _).mp hc), hpp'⟩

/-- Inverse image preserves co-Heyting subtraction exactly under
upward exact lifting. The necessity direction probes the shell
`Iic q \ Iio q`. -/
theorem lowerComap_sdiff_iff_upLift [Preorder α] [PartialOrder β]
    (f : α →o β) :
    (∀ C D : LowerSet β,
      lowerComap f (C \ D) = lowerComap f C \ lowerComap f D) ↔
      UpLift f := by
  refine ⟨fun h p q hpq => ?_,
    fun hf C D => lowerComap_sdiff_of_upLift hf C D⟩
  have hshell : LowerSet.Iic q \ LowerSet.Iio q = LowerSet.Iic q := by
    refine le_antisymm sdiff_le fun r hr => ?_
    exact (mem_sdiff _ _ r).mpr
      ⟨q, LowerSet.mem_Iic_iff.mpr le_rfl,
        fun hc => lt_irrefl q (LowerSet.mem_Iio_iff.mp hc),
        LowerSet.mem_Iic_iff.mp hr⟩
  have hp : p ∈ lowerComap f (LowerSet.Iic q \ LowerSet.Iio q) := by
    rw [hshell]
    exact (mem_lowerComap _ _ _).mpr (LowerSet.mem_Iic_iff.mpr hpq)
  rw [h] at hp
  obtain ⟨p', hp'C, hp'D, hpp'⟩ := (mem_sdiff _ _ p).mp hp
  have hle : f p' ≤ q :=
    LowerSet.mem_Iic_iff.mp ((mem_lowerComap _ _ _).mp hp'C)
  refine ⟨p', hpp', hle.antisymm ?_⟩
  by_contra hqle
  exact hp'D ((mem_lowerComap _ _ _).mpr
    (LowerSet.mem_Iio_iff.mpr (hle.lt_of_ne fun he => hqle he.ge)))

/-- Exact inverse implication under downward exact lifting. -/
theorem lowerComap_himp_of_downLift [Preorder α] [Preorder β]
    {f : α →o β} (hf : DownLift f) (C D : LowerSet β) :
    lowerComap f (C ⇨ D) = lowerComap f C ⇨ lowerComap f D := by
  refine le_antisymm (lowerComap_himp_le f C D) ?_
  intro p hp
  refine (mem_lowerComap _ _ _).mpr ((mem_himp C D (f p)).mpr ?_)
  intro q hqp hqC
  obtain ⟨p', hp'p, hfp'⟩ := hf hqp
  have hp'D := (mem_himp _ _ p).mp hp p' hp'p
    ((mem_lowerComap _ _ _).mpr (hfp' ▸ hqC))
  exact hfp' ▸ (mem_lowerComap _ _ _).mp hp'D

/-- Inverse image preserves Heyting implication exactly under
downward exact lifting. Same shell, opposite cone. -/
theorem lowerComap_himp_iff_downLift [Preorder α] [PartialOrder β]
    (f : α →o β) :
    (∀ C D : LowerSet β,
      lowerComap f (C ⇨ D) = lowerComap f C ⇨ lowerComap f D) ↔
      DownLift f := by
  refine ⟨fun h p q hqp => ?_,
    fun hf C D => lowerComap_himp_of_downLift hf C D⟩
  by_contra hnone
  push Not at hnone
  have hsource : p ∈
      lowerComap f (LowerSet.Iic q) ⇨ lowerComap f (LowerSet.Iio q) := by
    refine (mem_himp _ _ p).mpr fun p' hp'p hp'C => ?_
    have hle : f p' ≤ q :=
      LowerSet.mem_Iic_iff.mp ((mem_lowerComap _ _ _).mp hp'C)
    exact (mem_lowerComap _ _ _).mpr (LowerSet.mem_Iio_iff.mpr
      (hle.lt_of_ne fun he => hnone p' hp'p he))
  rw [← h] at hsource
  have hq := (mem_himp _ _ (f p)).mp
    ((mem_lowerComap _ _ _).mp hsource) q hqp
    (LowerSet.mem_Iic_iff.mpr le_rfl)
  exact lt_irrefl q (LowerSet.mem_Iio_iff.mp hq)

/-! ## Counit, Frobenius, and co-Frobenius

Counit equality is the surjectivity condition and is unrelated
to either residual. The two Frobenius laws re-express the two cone
liftings at the adjunction level and belong to different adjunctions:
Frobenius to `lowerMap ⊣ lowerComap`, co-Frobenius to
`lowerComap ⊣ forallMap`. -/

/-- Counit equality is surjectivity of the base map. -/
theorem lowerMap_lowerComap_eq_iff_surjective
    [Preorder α] [PartialOrder β] (f : α →o β) :
    (∀ C : LowerSet β, lowerMap f (lowerComap f C) = C) ↔
      Function.Surjective f := by
  constructor
  · intro h q
    have hq : q ∈ lowerMap f (lowerComap f (LowerSet.Iic q)) := by
      rw [h]
      exact LowerSet.mem_Iic_iff.mpr le_rfl
    obtain ⟨a, ha, hqa⟩ := (mem_lowerMap _ _ _).mp hq
    exact ⟨a, (LowerSet.mem_Iic_iff.mp
      ((mem_lowerComap _ _ _).mp ha)).antisymm hqa⟩
  · intro h C
    refine le_antisymm ((lowerMap_galoisConnection f).l_u_le C) ?_
    intro q hq
    obtain ⟨a, rfl⟩ := h q
    exact (mem_lowerMap _ _ _).mpr
      ⟨a, (mem_lowerComap _ _ _).mpr hq, le_rfl⟩

/-- The Frobenius law for `lowerMap ⊣ lowerComap` is exactly downward
exact lifting, hence exactly inverse Heyting preservation. -/
theorem frobenius_iff_downLift [Preorder α] [PartialOrder β]
    (f : α →o β) :
    (∀ (U : LowerSet α) (V : LowerSet β),
      lowerMap f (U ⊓ lowerComap f V) = lowerMap f U ⊓ V) ↔
      DownLift f := by
  constructor
  · intro h p q hqp
    have hq : q ∈ lowerMap f (LowerSet.Iic p ⊓ lowerComap f (LowerSet.Iic q)) := by
      rw [h, lowerMap_Iic]
      exact LowerSet.mem_inf_iff.mpr
        ⟨LowerSet.mem_Iic_iff.mpr hqp, LowerSet.mem_Iic_iff.mpr le_rfl⟩
    obtain ⟨p', hp', hqp'⟩ := (mem_lowerMap _ _ _).mp hq
    obtain ⟨hp'p, hp'V⟩ := LowerSet.mem_inf_iff.mp hp'
    exact ⟨p', LowerSet.mem_Iic_iff.mp hp'p,
      (LowerSet.mem_Iic_iff.mp
        ((mem_lowerComap _ _ _).mp hp'V)).antisymm hqp'⟩
  · intro hf U V
    refine le_antisymm ?_ ?_
    · intro q hq
      obtain ⟨p, hp, hqp⟩ := (mem_lowerMap _ _ _).mp hq
      obtain ⟨hpU, hpV⟩ := LowerSet.mem_inf_iff.mp hp
      exact LowerSet.mem_inf_iff.mpr
        ⟨(mem_lowerMap _ _ _).mpr ⟨p, hpU, hqp⟩,
          V.lower hqp ((mem_lowerComap _ _ _).mp hpV)⟩
    · intro q hq
      obtain ⟨hqU, hqV⟩ := LowerSet.mem_inf_iff.mp hq
      obtain ⟨p, hpU, hqp⟩ := (mem_lowerMap _ _ _).mp hqU
      obtain ⟨p', hp'p, hfp'⟩ := hf hqp
      refine (mem_lowerMap _ _ _).mpr
        ⟨p', LowerSet.mem_inf_iff.mpr
          ⟨U.lower hp'p hpU,
            (mem_lowerComap _ _ _).mpr (hfp' ▸ hqV)⟩, hfp'.ge⟩

/-- The universal quantification map, right adjoint to inverse
image. -/
def forallMap [Preorder α] [Preorder β] (f : α →o β) :
    LowerSet α →o LowerSet β where
  toFun source :=
    { carrier := {q | ∀ p, f p ≤ q → p ∈ source}
      lower' := fun _ _ hq'q hq p hfp => hq p (hfp.trans hq'q) }
  monotone' _ _ h _ hq p hfp := h (hq p hfp)

@[simp]
theorem mem_forallMap [Preorder α] [Preorder β] (f : α →o β)
    (source : LowerSet α) (q : β) :
    q ∈ forallMap f source ↔ ∀ p, f p ≤ q → p ∈ source :=
  Iff.rfl

/-- Inverse image is left adjoint to universal quantification. -/
theorem lowerComap_galoisConnection [Preorder α] [Preorder β]
    (f : α →o β) :
    GaloisConnection (lowerComap f) (forallMap f) := by
  intro C A
  constructor
  · intro h _ hq p hfp
    exact h ((mem_lowerComap _ _ _).mpr (C.lower hfp hq))
  · intro h p hp
    exact (mem_forallMap _ _ _).mp (h hp) p le_rfl

/-- The co-Frobenius law for `lowerComap ⊣ forallMap` is exactly
upward exact lifting, hence exactly inverse co-Heyting
preservation. -/
theorem cofrobenius_iff_upLift [Preorder α] [PartialOrder β]
    (f : α →o β) :
    (∀ (U : LowerSet α) (V : LowerSet β),
      forallMap f (U ⊔ lowerComap f V) = forallMap f U ⊔ V) ↔
      UpLift f := by
  constructor
  · intro h p q hpq
    have hU : ∀ x : α, ¬ p ≤ x → x ∈
        (⟨{x | ¬ p ≤ x}, fun x' x hx'x hx hpx' =>
          hx (hpx'.trans hx'x)⟩ : LowerSet α) :=
      fun _ hx => hx
    by_cases hqf : q ≤ f p
    · exact ⟨p, le_rfl, hpq.antisymm hqf⟩
    · by_contra hnone
      push Not at hnone
      have hmem : q ∈ forallMap f
          ((⟨{x | ¬ p ≤ x}, fun x' x hx'x hx hpx' =>
            hx (hpx'.trans hx'x)⟩ : LowerSet α) ⊔
            lowerComap f (LowerSet.Iio q)) := by
        refine (mem_forallMap _ _ _).mpr fun x hfx => ?_
        refine LowerSet.mem_sup_iff.mpr ?_
        by_cases hpx : p ≤ x
        · refine Or.inr ((mem_lowerComap _ _ _).mpr
            (LowerSet.mem_Iio_iff.mpr (hfx.lt_of_ne fun he => ?_)))
          exact hnone x hpx he
        · exact Or.inl (hU x hpx)
      rw [h] at hmem
      rcases LowerSet.mem_sup_iff.mp hmem with hq | hq
      · exact ((mem_forallMap _ _ _).mp hq p hpq) le_rfl
      · exact lt_irrefl q (LowerSet.mem_Iio_iff.mp hq)
  · intro hf U V
    refine le_antisymm ?_ ?_
    · intro q hq
      by_cases hqV : q ∈ V
      · exact LowerSet.mem_sup_iff.mpr (Or.inr hqV)
      · refine LowerSet.mem_sup_iff.mpr
          (Or.inl ((mem_forallMap _ _ _).mpr fun p hfp => ?_))
        obtain ⟨p', hpp', hfp'⟩ := hf hfp
        rcases LowerSet.mem_sup_iff.mp
            ((mem_forallMap _ _ _).mp hq p' (hfp' ▸ le_rfl)) with
          hp' | hp'
        · exact U.lower hpp' hp'
        · exact absurd (hfp' ▸ (mem_lowerComap _ _ _).mp hp') hqV
    · intro q hq p hfp
      rcases LowerSet.mem_sup_iff.mp hq with hq' | hq'
      · exact LowerSet.mem_sup_iff.mpr
          (Or.inl ((mem_forallMap _ _ _).mp hq' p hfp))
      · exact LowerSet.mem_sup_iff.mpr
          (Or.inr ((mem_lowerComap _ _ _).mpr (V.lower hfp hq')))

/-! ## The selected boundary

`Coheyting.boundary` is a lattice term, not a repair export.
Inverse-image transport of the boundary alone is strictly weaker than
inverse subtraction: cofinal lifting suffices, exact lifting does
not follow. -/

/-- Boundary membership on lower sets: inside with an escape above. -/
theorem mem_boundary [Preorder α] (C : LowerSet α) (p : α) :
    p ∈ Coheyting.boundary C ↔ p ∈ C ∧ ∃ q, p ≤ q ∧ q ∉ C := by
  rw [Coheyting.boundary, ← top_sdiff']
  constructor
  · intro hp
    obtain ⟨hpC, hpn⟩ := LowerSet.mem_inf_iff.mp hp
    obtain ⟨q, _, hqC, hpq⟩ := (mem_sdiff _ _ _).mp hpn
    exact ⟨hpC, q, hpq, hqC⟩
  · rintro ⟨hpC, q, hpq, hqC⟩
    exact LowerSet.mem_inf_iff.mpr
      ⟨hpC, (mem_sdiff _ _ _).mpr ⟨q, trivial, hqC, hpq⟩⟩

/-- Inverse image commutes with the boundary exactly under upward
cofinal lifting. Strictly weaker than `UpLift`: the skipped-point
countermodel keeps the boundary and loses subtraction. -/
theorem lowerComap_boundary_iff_upCofinal [Preorder α] [Preorder β]
    (f : α →o β) :
    (∀ C : LowerSet β,
      lowerComap f (Coheyting.boundary C) =
        Coheyting.boundary (lowerComap f C)) ↔
      UpCofinal f := by
  constructor
  · intro h p q hpq
    by_cases hqf : q ≤ f p
    · exact ⟨p, le_rfl, hqf⟩
    · have hlower : IsLowerSet {r : β | ¬ q ≤ r} :=
        fun r' r hr'r hr hqr' => hr (hqr'.trans hr'r)
      have hp : p ∈ lowerComap f
          (Coheyting.boundary (⟨{r | ¬ q ≤ r}, hlower⟩ : LowerSet β)) :=
        (mem_lowerComap _ _ _).mpr ((mem_boundary _ _).mpr
          ⟨hqf, q, hpq, fun hc => hc le_rfl⟩)
      rw [h] at hp
      obtain ⟨-, p', hpp', hp'⟩ := (mem_boundary _ _).mp hp
      exact ⟨p', hpp', not_not.mp
        fun hc => hp' ((mem_lowerComap _ _ _).mpr hc)⟩
  · intro hf C
    refine SetLike.ext fun p => ?_
    rw [mem_lowerComap, mem_boundary, mem_boundary, mem_lowerComap]
    constructor
    · rintro ⟨hpC, r, hfpr, hrC⟩
      obtain ⟨p', hpp', hrp'⟩ := hf hfpr
      exact ⟨hpC, p', hpp',
        fun hc => hrC (C.lower hrp' hc)⟩
    · rintro ⟨hpC, p', hpp', hp'C⟩
      exact ⟨hpC, f p', f.mono hpp', hp'C⟩

/-- One-sided direct boundary transport under order reflection.
Equality needs the left adjoint as well; direct subtraction alone
does not carry the boundary. -/
theorem lowerMap_boundary_le_of_orderReflecting [Preorder α]
    [Preorder β] {f : α →o β} (hf : OrderReflecting f)
    (A : LowerSet α) :
    lowerMap f (Coheyting.boundary A) ≤
      Coheyting.boundary (lowerMap f A) := by
  intro q hq
  obtain ⟨x, hx, hqx⟩ := (mem_lowerMap _ _ _).mp hq
  obtain ⟨hxA, y, hxy, hyA⟩ := (mem_boundary _ _).mp hx
  refine (mem_boundary _ _).mpr
    ⟨(mem_lowerMap _ _ _).mpr ⟨x, hxA, hqx⟩, f y,
      hqx.trans (f.mono hxy), ?_⟩
  intro hc
  obtain ⟨a, haA, hya⟩ := (mem_lowerMap _ _ _).mp hc
  exact hyA (A.lower (hf hya) haA)

/-- One-sided direct boundary transport under a left adjoint, in the
opposite direction. -/
theorem boundary_lowerMap_le_of_galoisConnection [Preorder α]
    [Preorder β] {f : α →o β} {g : β → α}
    (hgc : GaloisConnection g f) (A : LowerSet α) :
    Coheyting.boundary (lowerMap f A) ≤
      lowerMap f (Coheyting.boundary A) := by
  intro q hq
  obtain ⟨hqA, r, hqr, hrA⟩ := (mem_boundary _ _).mp hq
  refine (mem_lowerMap_of_galoisConnection hgc _ q).mpr
    ((mem_boundary _ _).mpr
      ⟨(mem_lowerMap_of_galoisConnection hgc A q).mp hqA, g r,
        hgc.monotone_l hqr, ?_⟩)
  exact fun hc => hrA ((mem_lowerMap_of_galoisConnection hgc A r).mpr hc)

/-- Direct boundary equality under order reflection plus a left
adjoint. -/
theorem lowerMap_boundary_of_orderReflecting_of_galoisConnection
    [Preorder α] [Preorder β] {f : α →o β} {g : β → α}
    (hf : OrderReflecting f) (hgc : GaloisConnection g f)
    (A : LowerSet α) :
    lowerMap f (Coheyting.boundary A) =
      Coheyting.boundary (lowerMap f A) :=
  le_antisymm (lowerMap_boundary_le_of_orderReflecting hf A)
    (boundary_lowerMap_le_of_galoisConnection hgc A)

/-! ## Bundled homomorphisms

Each constructor demands exactly its structural premises. None is an
instance: the carriers are canonical, the premises are per-map. -/

/-- Inverse image as a co-Heyting homomorphism, exactly under upward
exact lifting. -/
def pullCoheytingHom [Preorder α] [Preorder β] {f : α →o β}
    (hf : UpLift f) : CoheytingHom (LowerSet β) (LowerSet α) where
  toLatticeHom :=
    { toSupHom := ⟨fun C => lowerComap f C, lowerComap_sup f⟩
      map_inf' := lowerComap_inf f }
  map_top' := lowerComap_top f
  map_sdiff' := lowerComap_sdiff_of_upLift hf

/-- Inverse image as a Heyting homomorphism, exactly under downward
exact lifting. -/
def pullHeytingHom [Preorder α] [Preorder β] {f : α →o β}
    (hf : DownLift f) : HeytingHom (LowerSet β) (LowerSet α) where
  toLatticeHom :=
    { toSupHom := ⟨fun C => lowerComap f C, lowerComap_sup f⟩
      map_inf' := lowerComap_inf f }
  map_bot' := lowerComap_bot f
  map_himp' := lowerComap_himp_of_downLift hf

/-- Inverse image as a bi-Heyting homomorphism under both exact
liftings. -/
def pullBiheytingHom [Preorder α] [Preorder β] {f : α →o β}
    (hup : UpLift f) (hdown : DownLift f) :
    BiheytingHom (LowerSet β) (LowerSet α) where
  toLatticeHom :=
    { toSupHom := ⟨fun C => lowerComap f C, lowerComap_sup f⟩
      map_inf' := lowerComap_inf f }
  map_himp' := lowerComap_himp_of_downLift hdown
  map_sdiff' := lowerComap_sdiff_of_upLift hup

/-- Direct image as a co-Heyting homomorphism: order reflection for
subtraction, a left adjoint for meets and top. Subtraction alone does
not earn this bundle. -/
def pushCoheytingHom [Preorder α] [Preorder β] {f : α →o β}
    {g : β → α} (hf : OrderReflecting f)
    (hgc : GaloisConnection g f) :
    CoheytingHom (LowerSet α) (LowerSet β) where
  toLatticeHom :=
    { toSupHom := ⟨fun A => lowerMap f A, lowerMap_sup f⟩
      map_inf' := lowerMap_inf_of_galoisConnection hgc }
  map_top' := lowerMap_top_of_galoisConnection hgc
  map_sdiff' := lowerMap_sdiff_of_orderReflecting hf

end ResidualReindexing

end MinervaOrder

/-! ## Axiom footprint -/

/-- info: 'MinervaOrder.ResidualReindexing.sdiff_eq_lowerClosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.sdiff_eq_lowerClosure

/-- info: 'MinervaOrder.ResidualReindexing.mem_sdiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.mem_sdiff

/-- info: 'MinervaOrder.ResidualReindexing.mem_himp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.mem_himp

/-- info: 'MinervaOrder.ResidualReindexing.lowerMap_Iic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.lowerMap_Iic

/-- info: 'MinervaOrder.ResidualReindexing.mem_lowerComap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.mem_lowerComap

/-- info: 'MinervaOrder.ResidualReindexing.lowerComap_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.lowerComap_bot

/-- info: 'MinervaOrder.ResidualReindexing.lowerComap_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.lowerComap_top

/-- info: 'MinervaOrder.ResidualReindexing.lowerComap_sup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.lowerComap_sup

/-- info: 'MinervaOrder.ResidualReindexing.lowerComap_inf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.lowerComap_inf

/-- info: 'MinervaOrder.ResidualReindexing.lowerComap_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.lowerComap_id

/-- info: 'MinervaOrder.ResidualReindexing.lowerComap_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.lowerComap_comp

/-- info: 'MinervaOrder.ResidualReindexing.lowerMap_galoisConnection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.lowerMap_galoisConnection

/-- info: 'MinervaOrder.ResidualReindexing.UpLift.upCofinal' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.UpLift.upCofinal

/-- info: 'MinervaOrder.ResidualReindexing.OrderReflecting.comp' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.OrderReflecting.comp

/-- info: 'MinervaOrder.ResidualReindexing.UpLift.comp' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.UpLift.comp

/-- info: 'MinervaOrder.ResidualReindexing.DownLift.comp' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.DownLift.comp

/-- info: 'MinervaOrder.ResidualReindexing.CommonLowerLift.comp' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.CommonLowerLift.comp

/-- info: 'MinervaOrder.ResidualReindexing.UpCofinal.comp' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.UpCofinal.comp

/-- info: 'MinervaOrder.ResidualReindexing.sdiff_lowerMap_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.sdiff_lowerMap_le

/-- info: 'MinervaOrder.ResidualReindexing.sdiff_lowerComap_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.sdiff_lowerComap_le

/-- info: 'MinervaOrder.ResidualReindexing.lowerComap_himp_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.lowerComap_himp_le

/-- info: 'MinervaOrder.ResidualReindexing.lowerMap_sdiff_of_orderReflecting' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.lowerMap_sdiff_of_orderReflecting

/-- info: 'MinervaOrder.ResidualReindexing.lowerMap_sdiff_iff_orderReflecting' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.lowerMap_sdiff_iff_orderReflecting

/-- info: 'MinervaOrder.ResidualReindexing.lowerComap_lowerMap_eq_iff_orderReflecting' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.lowerComap_lowerMap_eq_iff_orderReflecting

/-- info: 'MinervaOrder.ResidualReindexing.lowerMap_injective_iff_orderReflecting' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.lowerMap_injective_iff_orderReflecting

/-- info: 'MinervaOrder.ResidualReindexing.lowerMap_inf_iff_commonLowerLift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.lowerMap_inf_iff_commonLowerLift

/-- info: 'MinervaOrder.ResidualReindexing.mem_lowerMap_of_galoisConnection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.mem_lowerMap_of_galoisConnection

/-- info: 'MinervaOrder.ResidualReindexing.lowerMap_inf_of_galoisConnection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.lowerMap_inf_of_galoisConnection

/-- info: 'MinervaOrder.ResidualReindexing.lowerMap_top_of_galoisConnection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.lowerMap_top_of_galoisConnection

/-- info: 'MinervaOrder.ResidualReindexing.lowerMap_inf_top_iff_exists_leftAdjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.lowerMap_inf_top_iff_exists_leftAdjoint

/-- info: 'MinervaOrder.ResidualReindexing.lowerComap_sdiff_of_upLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.lowerComap_sdiff_of_upLift

/-- info: 'MinervaOrder.ResidualReindexing.lowerComap_sdiff_iff_upLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.lowerComap_sdiff_iff_upLift

/-- info: 'MinervaOrder.ResidualReindexing.lowerComap_himp_of_downLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.lowerComap_himp_of_downLift

/-- info: 'MinervaOrder.ResidualReindexing.lowerComap_himp_iff_downLift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.lowerComap_himp_iff_downLift

/-- info: 'MinervaOrder.ResidualReindexing.lowerMap_lowerComap_eq_iff_surjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.lowerMap_lowerComap_eq_iff_surjective

/-- info: 'MinervaOrder.ResidualReindexing.frobenius_iff_downLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.frobenius_iff_downLift

/-- info: 'MinervaOrder.ResidualReindexing.mem_forallMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.mem_forallMap

/-- info: 'MinervaOrder.ResidualReindexing.lowerComap_galoisConnection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.lowerComap_galoisConnection

/-- info: 'MinervaOrder.ResidualReindexing.cofrobenius_iff_upLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.cofrobenius_iff_upLift

/-- info: 'MinervaOrder.ResidualReindexing.mem_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.mem_boundary

/-- info: 'MinervaOrder.ResidualReindexing.lowerComap_boundary_iff_upCofinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.lowerComap_boundary_iff_upCofinal

/-- info: 'MinervaOrder.ResidualReindexing.lowerMap_boundary_le_of_orderReflecting' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.lowerMap_boundary_le_of_orderReflecting

/-- info: 'MinervaOrder.ResidualReindexing.boundary_lowerMap_le_of_galoisConnection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.boundary_lowerMap_le_of_galoisConnection

/-- info: 'MinervaOrder.ResidualReindexing.lowerMap_boundary_of_orderReflecting_of_galoisConnection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.lowerMap_boundary_of_orderReflecting_of_galoisConnection

/-- info: 'MinervaOrder.ResidualReindexing.pullCoheytingHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.pullCoheytingHom

/-- info: 'MinervaOrder.ResidualReindexing.pullHeytingHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.pullHeytingHom

/-- info: 'MinervaOrder.ResidualReindexing.pullBiheytingHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.pullBiheytingHom

/-- info: 'MinervaOrder.ResidualReindexing.pushCoheytingHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.pushCoheytingHom
