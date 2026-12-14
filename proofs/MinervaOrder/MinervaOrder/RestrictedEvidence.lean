import MinervaOrder.FunctorToTypesSlice
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Finite.Prod

/-!
Discrete evidence diagrams with certified predecessor lifting.
The ambient functor category supplies displays; only certified natural maps
preserve predecessor aggregation under substitution.
-/

namespace MinervaOrder.RestrictedEvidence

open CategoryTheory FunctorToTypesSlice

universe u v w

variable {C : Type u} [Category.{v} C]

/-- Finiteness of inverse fibres supplies no inverse-search algorithm. -/
def FiniteTransport (D : C ⥤ Type w) : Prop :=
  ∀ {s t : C} (f : s ⟶ t) (y : D.obj t), {x | D.map f x = y}.Finite

theorem finite_constant (X : Type w) : FiniteTransport ((Functor.const C).obj X) := by
  intro s t f y
  exact Set.finite_singleton y

/-- Every compatible predecessor lifts along this world transition. -/
def LiftsAlong {D E : C ⥤ Type w} (θ : D ⟶ E) {s t : C} (f : s ⟶ t) : Prop :=
  ∀ (d : D.obj t) (y : E.obj s),
    E.map f y = θ.app t d →
      ∃ x : D.obj s, D.map f x = d ∧ θ.app s x = y

def Lifts {D E : C ⥤ Type w} (θ : D ⟶ E) : Prop :=
  ∀ {s t : C} (f : s ⟶ t), LiftsAlong θ f

/-- Cartesian substitution additionally makes every compatible lift unique. -/
def Cartesian {D E : C ⥤ Type w} (θ : D ⟶ E) : Prop :=
  Lifts θ ∧ ∀ {s t : C} (f : s ⟶ t) {x y : D.obj s},
    D.map f x = D.map f y → θ.app s x = θ.app s y → x = y

structure Tail (C : Type u) [Category.{v} C] where
  diagram : C ⥤ Type w
  finite_transport : FiniteTransport diagram

structure Substitution (D E : C ⥤ Type w) where
  map : D ⟶ E
  lifts : Lifts map

variable {D E F : C ⥤ Type w}

def Substitution.id (D : C ⥤ Type w) : Substitution D D where
  map := 𝟙 D
  lifts _ _ y h := ⟨y, h, rfl⟩

def Substitution.ofIso (e : D ≅ E) : Substitution D E where
  map := e.hom
  lifts f d y h := by
    refine ⟨e.inv.app _ y, ?_, ?_⟩
    · rw [← e.inv.naturality_apply, h]
      change (e.hom ≫ e.inv).app _ d = d
      simp
    · change (e.inv ≫ e.hom).app _ y = y
      simp

def Substitution.comp (θ : Substitution D E) (ρ : Substitution E F) :
    Substitution D F where
  map := θ.map ≫ ρ.map
  lifts f d y h := by
    obtain ⟨z, hz, hρ⟩ := ρ.lifts f (θ.map.app _ d) y h
    obtain ⟨x, hx, hθ⟩ := θ.lifts f d z hz
    exact ⟨x, hx, by change ρ.map.app _ (θ.map.app _ x) = y; rw [hθ, hρ]⟩

theorem Substitution.ext {θ ρ : Substitution D E} (h : θ.map = ρ.map) : θ = ρ := by
  cases θ
  cases ρ
  cases h
  rfl

theorem Substitution.id_comp (θ : Substitution D E) : (id D).comp θ = θ := by
  apply Substitution.ext
  simp [comp, id]

theorem Substitution.comp_id (θ : Substitution D E) : θ.comp (id E) = θ := by
  apply Substitution.ext
  simp [comp, id]

theorem Substitution.comp_assoc {G : C ⥤ Type w} (θ : Substitution D E)
    (ρ : Substitution E F) (σ : Substitution F G) :
    (θ.comp ρ).comp σ = θ.comp (ρ.comp σ) := by
  apply Substitution.ext
  simp [comp]

/-- Reindexing a display retains its exact fibre maps. -/
def reindex (θ : D ⟶ E) (B : E.Elements ⥤ Type w) : D.Elements ⥤ Type w :=
  CategoryOfElements.map θ ⋙ B

theorem finite_reindex (θ : D ⟶ E) (B : E.Elements ⥤ Type w)
    (hB : FiniteTransport B) : FiniteTransport (reindex θ B) := by
  intro s t f y
  exact hB ((CategoryOfElements.map θ).map f) y

def Tail.reindex (B : Tail E.Elements) (θ : D ⟶ E) : Tail D.Elements where
  diagram := RestrictedEvidence.reindex θ B.diagram
  finite_transport := finite_reindex θ B.diagram B.finite_transport

private theorem element_map_heq (B : E.Elements ⥤ Type w)
    {s t : C} {x : E.obj s} {y z : E.obj t} (f : s ⟶ t)
    (hy : E.map f x = y) (hz : E.map f x = z) (b : B.obj ⟨s, x⟩) :
    B.map (CategoryOfElements.homMk ⟨s, x⟩ ⟨t, y⟩ f hy) b ≍
      B.map (CategoryOfElements.homMk ⟨s, x⟩ ⟨t, z⟩ f hz) b := by
  subst y
  subst z
  rfl

/-- Canonical extension keeps the dependent payload, including its index. -/
def extensionMap (θ : D ⟶ E) (B : E.Elements ⥤ Type w) :
    totalFunctor (reindex θ B) ⟶ totalFunctor B where
  app c := ↾fun x ↦ ⟨θ.app c x.1, x.2⟩
  naturality s t f := by
    ext ⟨d, b⟩
    change (⟨θ.app t (D.map f d), _⟩ : Σ e, B.obj ⟨t, e⟩) =
      ⟨E.map f (θ.app s d), _⟩
    have h := θ.naturality_apply f d
    apply Sigma.ext h
    exact element_map_heq B f h.symm rfl b

theorem liftsAlong_extension (θ : D ⟶ E) (B : E.Elements ⥤ Type w)
    {s t : C} (f : s ⟶ t) (lifts : LiftsAlong θ f) :
    LiftsAlong (extensionMap θ B) f := by
  intro d y h
  rcases d with ⟨d, c⟩
  rcases y with ⟨y, b⟩
  have hb : E.map f y = θ.app t d := congrArg Sigma.fst h
  obtain ⟨x, hx, hθ⟩ := lifts d y hb
  subst y
  refine ⟨⟨x, b⟩, ?_, rfl⟩
  apply Sigma.ext hx
  exact (element_map_heq B f (by simpa [hx] using hb) rfl b).trans
    (Sigma.mk.inj h).2

theorem lifts_extension (θ : Substitution D E) (B : E.Elements ⥤ Type w) :
    Lifts (extensionMap θ.map B) :=
  fun f => liftsAlong_extension θ.map B f (θ.lifts f)

def Substitution.extend (θ : Substitution D E) (B : E.Elements ⥤ Type w) :
    Substitution (totalFunctor (reindex θ.map B)) (totalFunctor B) where
  map := extensionMap θ.map B
  lifts := lifts_extension θ B

theorem extensionMap_comp (θ : D ⟶ E) (ρ : E ⟶ F) (B : F.Elements ⥤ Type w) :
    extensionMap (θ ≫ ρ) B = extensionMap θ (reindex ρ B) ≫ extensionMap ρ B := rfl

theorem Substitution.extend_comp (θ : Substitution D E) (ρ : Substitution E F)
    (B : F.Elements ⥤ Type w) :
    (θ.comp ρ).extend B = (θ.extend (reindex ρ.map B)).comp (ρ.extend B) := by
  apply Substitution.ext
  rfl

theorem finite_total (hD : FiniteTransport D) (B : D.Elements ⥤ Type w)
    (hB : FiniteTransport B) : FiniteTransport (totalFunctor B) := by
  intro s t f y
  apply Set.Finite.of_finite_fibers Sigma.fst
  · apply (hD f y.1).subset
    rintro _ ⟨x, hx, rfl⟩
    exact congrArg Sigma.fst hx
  · rintro d ⟨⟨x, b⟩, hx, rfl⟩
    let source : D.Elements := ⟨s, x⟩
    let target : D.Elements := ⟨t, D.map f x⟩
    let k : source ⟶ target :=
      CategoryOfElements.homMk _ _ f rfl
    apply ((hB k (B.map k b)).image (Sigma.mk x)).subset
    rintro ⟨z, c⟩ ⟨hz, he⟩
    change z = x at he
    subst z
    refine ⟨c, ?_, rfl⟩
    exact eq_of_heq (Sigma.mk.inj (hz.trans hx.symm)).2

def Tail.extend (D : Tail C) (B : Tail D.diagram.Elements) : Tail C where
  diagram := totalFunctor B.diagram
  finite_transport := finite_total D.finite_transport B.diagram B.finite_transport

/-- A section is readable without being a certified context substitution. -/
structure ReadOnlyValue (B : D.Elements ⥤ Type w) where
  app : ∀ x, B.obj x
  natural : ∀ {x y} (f : x ⟶ y), B.map f (app x) = app y

def ReadOnlyValue.graph {B : D.Elements ⥤ Type w} (v : ReadOnlyValue B) :
    D ⟶ totalFunctor B where
  app s := ↾fun x ↦ ⟨x, v.app ⟨s, x⟩⟩
  naturality s t f := by
    ext x
    exact Sigma.ext rfl (heq_of_eq
      (v.natural (CategoryOfElements.homMk ⟨s, x⟩ ⟨t, D.map f x⟩ f rfl)).symm)

def ReadOnlyValue.ofMap (θ : D ⟶ E) :
    ReadOnlyValue (CategoryOfElements.π D ⋙ E) where
  app x := θ.app x.1 x.2
  natural f := by
    change E.map f.val (θ.app _ _) = θ.app _ _
    rw [← θ.naturality_apply, f.property]

theorem graph_lifts_iff {B : D.Elements ⥤ Type w} (v : ReadOnlyValue B) :
    Lifts v.graph ↔ ∀ {s t : D.Elements} (f : s ⟶ t) (b : B.obj s),
      B.map f b = v.app t → b = v.app s := by
  constructor
  · intro hv s t f b hb
    rcases s with ⟨s, x⟩
    rcases t with ⟨t, y⟩
    rcases f with ⟨f, hf⟩
    change s ⟶ t at f
    change D.map f x = y at hf
    subst y
    have h : (totalFunctor B).map f ⟨x, b⟩ = v.graph.app t (D.map f x) :=
      Sigma.ext rfl (heq_of_eq hb)
    obtain ⟨z, _, hz⟩ := hv f (D.map f x) ⟨x, b⟩ h
    have hzx : z = x := congrArg Sigma.fst hz
    subst z
    exact (eq_of_heq (Sigma.mk.inj hz).2).symm
  · intro hv s t f d y h
    rcases y with ⟨x, b⟩
    have hx : D.map f x = d := congrArg Sigma.fst h
    subst d
    refine ⟨x, rfl, ?_⟩
    exact Sigma.ext rfl (heq_of_eq
      (hv (CategoryOfElements.homMk ⟨s, x⟩ ⟨t, D.map f x⟩ f rfl) b
        (eq_of_heq (Sigma.mk.inj h).2)).symm)

theorem graph_cartesian_iff {B : D.Elements ⥤ Type w} (v : ReadOnlyValue B) :
    Cartesian v.graph ↔ Lifts v.graph := by
  constructor
  · exact And.left
  · intro h
    refine ⟨h, ?_⟩
    intro s t f x y _ he
    exact congrArg Sigma.fst he

def product (D E : C ⥤ Type w) : C ⥤ Type w where
  obj s := D.obj s × E.obj s
  map f := ↾fun x ↦ (D.map f x.1, E.map f x.2)
  map_id s := by ext x <;> simp
  map_comp f g := by ext x <;> simp

def forget (D : C ⥤ Type w) : D ⟶ (Functor.const C).obj PUnit where
  app _ := ↾fun _ ↦ PUnit.unit

def diagonal (D : C ⥤ Type w) : D ⟶ product D D where
  app _ := ↾fun x ↦ (x, x)

theorem forget_lifts_iff (D : C ⥤ Type w) :
    Lifts (forget D) ↔ ∀ {s t : C} (f : s ⟶ t), Function.Surjective (D.map f) := by
  constructor
  · intro h s t f d
    obtain ⟨x, hx, _⟩ := h f d PUnit.unit rfl
    exact ⟨x, hx⟩
  · intro h s t f d y _
    obtain ⟨x, hx⟩ := h f d
    refine ⟨x, hx, ?_⟩
    change PUnit.unit = y
    cases y
    rfl

theorem diagonal_lifts_iff (D : C ⥤ Type w) :
    Lifts (diagonal D) ↔ ∀ {s t : C} (f : s ⟶ t), Function.Injective (D.map f) := by
  constructor
  · intro h s t f x y he
    obtain ⟨z, _, hz⟩ := h f (D.map f x) (x, y) (Prod.ext rfl he.symm)
    exact (congrArg Prod.fst hz).symm.trans (congrArg Prod.snd hz)
  · intro h s t f d y he
    have h₁ : D.map f y.1 = d := congrArg Prod.fst he
    have h₂ : D.map f y.2 = d := congrArg Prod.snd he
    exact ⟨y.1, h₁, Prod.ext rfl (h f (h₁.trans h₂.symm))⟩

theorem structural_lifts_iff (D : C ⥤ Type w) :
    Lifts (forget D) ∧ Lifts (diagonal D) ↔
      ∀ {s t : C} (f : s ⟶ t), Function.Bijective (D.map f) := by
  rw [forget_lifts_iff, diagonal_lifts_iff]
  constructor
  · rintro ⟨hs, hi⟩ s t f
    exact ⟨hi f, hs f⟩
  · intro h
    exact ⟨fun f => (h f).2, fun f => (h f).1⟩

/-- The ambient pullback does not assert a universal property among substitutions. -/
def pullback (θ : D ⟶ E) (ρ : F ⟶ E) : C ⥤ Type w where
  obj s := {p : D.obj s × F.obj s // θ.app s p.1 = ρ.app s p.2}
  map f := ↾fun p ↦ ⟨(D.map f p.1.1, F.map f p.1.2), by
    rw [θ.naturality_apply, ρ.naturality_apply, p.2]⟩
  map_id s := by ext p <;> simp
  map_comp f g := by ext p <;> simp

def pullbackProjection (θ : D ⟶ E) (ρ : F ⟶ E) : pullback θ ρ ⟶ F where
  app _ := ↾fun p ↦ p.1.2

theorem lifts_pullback (θ : Substitution D E) (ρ : F ⟶ E) :
    Lifts (pullbackProjection θ.map ρ) := by
  intro s t f p z hz
  obtain ⟨x, hx, he⟩ := θ.lifts f p.1.1 (ρ.app s z) (by
    rw [← ρ.naturality_apply, hz]
    exact p.2.symm)
  refine ⟨⟨(x, z), he⟩, ?_, rfl⟩
  apply Subtype.ext
  exact Prod.ext hx hz

theorem finite_pullback (θ : D ⟶ E) (ρ : F ⟶ E)
    (hD : FiniteTransport D) (hF : FiniteTransport F) :
    FiniteTransport (pullback θ ρ) := by
  intro s t f y
  apply Set.Finite.of_finite_image
    (f := fun x : (pullback θ ρ).obj s => x.1)
  · apply ((hD f y.1.1).prod (hF f y.1.2)).subset
    rintro _ ⟨x, hx, rfl⟩
    have he : (D.map f x.1.1, F.map f x.1.2) = y.1 := congrArg Subtype.val hx
    exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
  · intro x _ z _ h
    exact Subtype.ext h

def Substitution.pullback (θ : Substitution D E) (ρ : F ⟶ E) :
    Substitution (RestrictedEvidence.pullback θ.map ρ) F where
  map := pullbackProjection θ.map ρ
  lifts := lifts_pullback θ ρ

end MinervaOrder.RestrictedEvidence


/-- info: 'MinervaOrder.RestrictedEvidence.finite_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.finite_constant

/-- info: 'MinervaOrder.RestrictedEvidence.Substitution.ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Substitution.ext

/-- info: 'MinervaOrder.RestrictedEvidence.Substitution.id_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Substitution.id_comp

/-- info: 'MinervaOrder.RestrictedEvidence.Substitution.comp_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Substitution.comp_id

/-- info: 'MinervaOrder.RestrictedEvidence.Substitution.comp_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Substitution.comp_assoc

/-- info: 'MinervaOrder.RestrictedEvidence.finite_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.finite_reindex

/-- info: 'MinervaOrder.RestrictedEvidence.lifts_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.lifts_extension

/-- info: 'MinervaOrder.RestrictedEvidence.extensionMap_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.extensionMap_comp

/-- info: 'MinervaOrder.RestrictedEvidence.Substitution.extend_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Substitution.extend_comp

/-- info: 'MinervaOrder.RestrictedEvidence.finite_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.finite_total

/-- info: 'MinervaOrder.RestrictedEvidence.graph_lifts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.graph_lifts_iff

/-- info: 'MinervaOrder.RestrictedEvidence.graph_cartesian_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.graph_cartesian_iff

/-- info: 'MinervaOrder.RestrictedEvidence.forget_lifts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.forget_lifts_iff

/-- info: 'MinervaOrder.RestrictedEvidence.diagonal_lifts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.diagonal_lifts_iff

/-- info: 'MinervaOrder.RestrictedEvidence.structural_lifts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.structural_lifts_iff

/-- info: 'MinervaOrder.RestrictedEvidence.lifts_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.lifts_pullback

/-- info: 'MinervaOrder.RestrictedEvidence.finite_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.finite_pullback

/-- info: 'MinervaOrder.RestrictedEvidence.Substitution.ofIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Substitution.ofIso

/-- info: 'MinervaOrder.RestrictedEvidence.liftsAlong_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.liftsAlong_extension
