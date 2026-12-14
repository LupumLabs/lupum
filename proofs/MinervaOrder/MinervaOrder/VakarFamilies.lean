/-
the concrete split families / powerset-algebra data used to interpret
Vákár's Definition 5.3.2. Contexts retain the terminal base and trailing
coordinates. Computation objects retain their algebra, not only their carrier.
This is an unbundled presentation of the required categorical fragment.
-/
import MinervaOrder.VakarPowerset

namespace MinervaOrder.VakarFamilies

open VakarPowerset

/-- A powerset Eilenberg-Moore algebra, including its two laws. -/
structure Algebra where
  Carrier : Type
  join : Set Carrier → Carrier
  unit : ∀ x, join {x} = x
  assoc : ∀ S : Set (Set Carrier), join (⋃₀ S) = join (join '' S)

/-- Algebra morphisms preserve the complete powerset action. -/
structure AlgebraHom (K L : Algebra) where
  map : K.Carrier → L.Carrier
  preserves : ∀ S, map (K.join S) = L.join (map '' S)

/-- The chosen free algebra uses the actual powerset and union. -/
abbrev free (A : Type) : Algebra where
  Carrier := Set A
  join := Set.sUnion
  unit := Set.sUnion_singleton
  assoc := by
    intro S
    ext x
    simp only [Set.mem_sUnion, Set.mem_image]
    constructor
    · rintro ⟨t, ⟨T, hT, ht⟩, hx⟩
      exact ⟨⋃₀ T, ⟨T, hT, rfl⟩, t, ht, hx⟩
    · rintro ⟨_, ⟨T, hT, rfl⟩, t, ht, hx⟩
      exact ⟨t, ⟨T, hT, ht⟩, hx⟩

/-- Ordinary extension is the algebra action after direct image. -/
def ordinary {A : Type} (K : Algebra) (f : A → K.Carrier) (S : Set A) :
    K.Carrier := K.join (f '' S)

theorem ordinary_singleton {A : Type} (K : Algebra) (f : A → K.Carrier) (a : A) :
    ordinary K f {a} = f a := by
  simp only [ordinary, Set.image_singleton, K.unit]

theorem ordinary_free {I A : Type} (g : I → Set A) (S : Set I) :
    ordinary (free A) g S = bind S g := by
  ext a
  simp [ordinary, free, VakarPowerset.bind]

/-- The adjunction's extension is an algebra map, even for an arbitrary f. -/
def freeLift {A : Type} (K : Algebra) (f : A → K.Carrier) : AlgebraHom (free A) K where
  map := ordinary K f
  preserves := by
    intro S
    change K.join (f '' ⋃₀ S) = K.join ((fun t => K.join (f '' t)) '' S)
    have himage : f '' ⋃₀ S = ⋃₀ ((fun t => f '' t) '' S) := by
      ext x
      simp only [Set.mem_image, Set.mem_sUnion]
      constructor
      · rintro ⟨a, ⟨t, ht, ha⟩, rfl⟩
        exact ⟨f '' t, ⟨t, ht, rfl⟩, a, ha, rfl⟩
      · rintro ⟨_, ⟨t, ht, rfl⟩, a, ha, rfl⟩
        exact ⟨a, ⟨t, ht, ha⟩, rfl⟩
    rw [himage, K.assoc, Set.image_image]

/-- The free/forgetful homset comparison has a unique inverse. -/
theorem freeLift_unique {A : Type} (K : Algebra) (f : A → K.Carrier)
    (h : AlgebraHom (free A) K) (hh : ∀ a, h.map {a} = f a) :
    h.map = ordinary K f := by
  funext S
  have hS : (⋃₀ ((fun a : A => {a}) '' S)) = S := by
    ext a
    simp
  have hp := h.preserves ((fun a : A => {a}) '' S)
  change h.map (⋃₀ ((fun a : A => {a}) '' S)) = _ at hp
  simpa only [hS, Set.image_image, hh, ordinary] using hp

theorem algebraHom_ext {K L : Algebra} (h k : AlgebraHom K L) (he : h.map = k.map) :
    h = k := by
  cases h
  cases k
  cases he
  rfl

/-- The actual free/forgetful adjunction homset bijection, in coordinates. -/
def freeForgetful (A : Type) (K : Algebra) : AlgebraHom (free A) K ≃ (A → K.Carrier) where
  toFun h a := h.map {a}
  invFun := freeLift K
  left_inv h := algebraHom_ext _ _ (freeLift_unique K (fun a => h.map {a}) h
    (fun _ => rfl)).symm
  right_inv f := funext (ordinary_singleton K f)

/-- Positive control: constant computation targets obey unrestricted composition. -/
theorem ordinary_comp {I A : Type} (K : Algebra) (f : A → K.Carrier)
    (g : I → Set A) (S : Set I) :
    ordinary K f (bind S g) = ordinary K (fun i => ordinary K f (g i)) S := by
  have h := (freeLift K f).preserves (g '' S)
  change ordinary K f (ordinary (free A) g S) = K.join ((ordinary K f) '' (g '' S)) at h
  rw [ordinary_free] at h
  simpa only [Set.image_image, ordinary] using h

/-- Value-fibre morphisms are arbitrary pointwise functions. -/
abbrev VHom {X : Type} (A B : X → Type) := ∀ x, A x → B x

/-- The chosen terminal object of a value fibre. -/
abbrev terminal (X : Type) : X → Type := fun _ => Unit

/-- The forgetful object map acts pointwise on the complete algebra family. -/
abbrev forget {X : Type} (H : X → Algebra) : X → Type := fun x => (H x).Carrier

/-- Sections are morphisms from the terminal object, including its argument. -/
abbrev Section {X : Type} (H : X → Algebra) := VHom (terminal X) (forget H)

/-- Split object substitution is precomposition of all algebra data. -/
def reindex {X Y : Type} (H : Y → Algebra) (r : X → Y) : X → Algebra := H ∘ r

/-- Split substitution of a section. -/
def reindexSection {X Y : Type} {H : Y → Algebra} (s : Section H) (r : X → Y) :
    Section (reindex H r) := fun x => s (r x)

/-- Context comprehension in the value families. -/
abbrev Comprehension (X : Type) (A : X → Type) := (x : X) × A x

/-- The terminal base extended by a constant value type. -/
abbrev Base (A : Type) := Comprehension Unit (fun _ => A)

/-- A further terminal trailing value family; no coordinate is erased. -/
abbrev Padded (A : Type) := Comprehension (Base A) (fun _ => Unit)

abbrev basePoint {A : Type} (a : A) : Base A := ⟨(), a⟩

abbrev point {A : Type} (a : A) : Padded A := ⟨basePoint a, ()⟩

/-- The context map induced by a value map, retaining the base coordinate. -/
abbrev baseMap {A B : Type} (r : A → B) (x : Base A) : Base B := ⟨x.1, r x.2⟩

/-- The comprehension lift q for the terminal trailing family. -/
abbrev paddedMap {A B : Type} (r : A → B) (x : Padded A) : Padded B :=
  ⟨baseMap r x.1, x.2⟩

theorem paddedMap_comp {A B C : Type} (r : A → B) (s : B → C) :
    paddedMap s ∘ paddedMap r = paddedMap (s ∘ r) := rfl

theorem paddedMap_bind_singleton {I A : Type} (g : I → Set A) :
    paddedMap (fun S => bind S g) ∘ paddedMap (fun i => {i}) = paddedMap g := by
  funext x
  simp only [Function.comp_apply, paddedMap, baseMap, bind_singleton]

/-- Pointwise free computation family over a padded powerset context. -/
abbrev freeFamily {A : Type} (B : Set A → Set Unit) : Padded (Set A) → Algebra :=
  fun x => free {u : Unit // u ∈ B x.1.2}

/-- This is equality of whole algebras, including their union actions. -/
theorem freeFamily_reindex {I A : Type} (B : Set A → Set Unit) (r : Set I → Set A) :
    reindex (freeFamily B) (paddedMap r) = freeFamily (B ∘ r) := rfl

/-- Encode a possibly untyped raw set by restricting it to the actual fibre. -/
def encode (T R : Set Unit) : Set {u : Unit // u ∈ T} := {u | u.val ∈ R}

/-- Erasure is direct image along subtype projection; it preserves outcomes. -/
def erase {T : Set Unit} (R : Set {u : Unit // u ∈ T}) : Set Unit :=
  Subtype.val '' R

theorem erase_subset {T : Set Unit} (R : Set {u : Unit // u ∈ T}) : erase R ⊆ T := by
  rintro _ ⟨u, _, rfl⟩
  exact u.property

theorem erase_encode {T R : Set Unit} (h : R ⊆ T) : erase (encode T R) = R := by
  ext u
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact hv
  · intro hu
    exact ⟨⟨u, h hu⟩, hu, rfl⟩

theorem encode_erase {T : Set Unit} (R : Set {u : Unit // u ∈ T}) :
    encode T (erase R) = R := by
  ext u
  constructor
  · rintro ⟨v, hv, he⟩
    have huv : v = u := Subtype.ext he
    simpa only [huv] using hv
  · intro hu
    exact ⟨u, hu, rfl⟩

/-- Free computation on empty evidence still has its empty computation. -/
theorem free_empty_unique (s : (free {u : Unit // u ∈ (∅ : Set Unit)}).Carrier) :
    s = ∅ := by
  ext u
  exact False.elim u.property

/-- Empty and singleton computations on inhabited evidence remain distinct. -/
theorem free_unit_distinct : (∅ : (free Unit).Carrier) ≠ {()} := by
  intro h
  have hu : () ∈ ({()} : Set Unit) := rfl
  rw [← h] at hu
  exact hu

end MinervaOrder.VakarFamilies

/-! Exact transitive axiom footprints, including the constructed adapter. -/

/-- info: 'MinervaOrder.VakarFamilies.ordinary_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VakarFamilies.ordinary_singleton

/-- info: 'MinervaOrder.VakarFamilies.ordinary_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VakarFamilies.ordinary_free

/-- info: 'MinervaOrder.VakarFamilies.freeLift_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VakarFamilies.freeLift_unique

/-- info: 'MinervaOrder.VakarFamilies.algebraHom_ext' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.VakarFamilies.algebraHom_ext

/-- info: 'MinervaOrder.VakarFamilies.ordinary_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VakarFamilies.ordinary_comp

/-- info: 'MinervaOrder.VakarFamilies.paddedMap_comp' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.VakarFamilies.paddedMap_comp

/-- info: 'MinervaOrder.VakarFamilies.paddedMap_bind_singleton' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VakarFamilies.paddedMap_bind_singleton

/-- info: 'MinervaOrder.VakarFamilies.freeFamily_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VakarFamilies.freeFamily_reindex

/-- info: 'MinervaOrder.VakarFamilies.erase_subset' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.VakarFamilies.erase_subset

/-- info: 'MinervaOrder.VakarFamilies.erase_encode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VakarFamilies.erase_encode

/-- info: 'MinervaOrder.VakarFamilies.encode_erase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VakarFamilies.encode_erase

/-- info: 'MinervaOrder.VakarFamilies.free_empty_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VakarFamilies.free_empty_unique

/-- info: 'MinervaOrder.VakarFamilies.free_unit_distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VakarFamilies.free_unit_distinct

/-- info: 'MinervaOrder.VakarFamilies.free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VakarFamilies.free

/-- info: 'MinervaOrder.VakarFamilies.freeLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VakarFamilies.freeLift

/-- info: 'MinervaOrder.VakarFamilies.freeForgetful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VakarFamilies.freeForgetful
