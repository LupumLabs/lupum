import MinervaOrder.FutureEvidenceAlgebra
import Minerva.Experiments.FutureEvidence.FutureEvidenceMatrices
import Minerva.Experiments.FutureEvidence.FutureEvidenceRows

/-!
# Native matrices and actual free-algebra morphisms

The global construction uses the existing free adjunction. Applying it on a
future cone gives function values with their actual restriction operation.
Finiteness is needed to recover a matrix from every algebra morphism, not to
interpret a supplied native matrix. No finite-seed representability is assumed.
-/

namespace MinervaOrder.FutureEvidence.FreeHom

open CategoryTheory RestrictedEvidence

universe u

section Global

variable {C : Type u} [Category.{u} C] {A B D : C ⥤ Type u}

def pair (A B : C ⥤ Type u) {c : C} (a : A.obj c) (b : B.obj c) :
    (product A B).obj c := (a, b)

theorem pair_injective {c : C} (a : A.obj c) : Function.Injective (pair A B a) := by
  intro x y h
  exact congrArg Prod.snd h

/-- Each generator receives its entire future row, including delayed evidence. -/
noncomputable def row (M : Computation (product A B)) {c : C} (a : A.obj c) :
    Behavior B c := by
  classical
  refine ⟨fun {d} f =>
    (M.app d).preimage (pair A B (A.map f a)) (pair_injective _).injOn, ?_⟩
  intro d e f g b hb
  apply Finset.mem_preimage.mpr
  have transported := M.transport g (Finset.mem_preimage.mp hb)
  change pair A B (A.map g (A.map f a)) (B.map g b) ∈ M.app e at transported
  exact (A.map_comp_apply f g a).symm ▸ transported

noncomputable def generators (M : Computation (product A B)) : A ⟶ diagram B where
  app _ := ↾(row M)
  naturality c d f := by
    ext a
    apply Behavior.ext
    intro e g
    ext b
    change (b ∈ (M.app e).preimage (pair A B (A.map g (A.map f a)))
      (pair_injective _).injOn) ↔
      b ∈ (M.app e).preimage (pair A B (A.map (f ≫ g) a)) (pair_injective _).injOn
    simp only [Finset.mem_preimage, A.map_comp_apply]

@[simp]
theorem mem_generators (M : Computation (product A B)) {c d : C}
    (f : c ⟶ d) (a : A.obj c) (b : B.obj d) :
    b ∈ (generators M |>.app c a).app f ↔ pair A B (A.map f a) b ∈ M.app d := by
  exact Finset.mem_preimage (hf := (pair_injective (A.map f a)).injOn)

/-- A genuine morphism in the existing Eilenberg–Moore category. -/
noncomputable def toHom (M : Computation (product A B)) :
    monad.free.obj A ⟶ monad.free.obj B :=
  (Algebra.homEquiv A (monad.free.obj B)).symm (generators M)

/-- Relational image on every native input, not just on finite words. -/
theorem mem_toHom (M : Computation (product A B)) {c d : C}
    (R : Behavior A c) (f : c ⟶ d) (b : B.obj d) :
    b ∈ ((toHom M).f.app c R).app f ↔
      ∃ a ∈ R.app f, pair A B a b ∈ M.app d := by
  classical
  have ext := Algebra.homEquiv_symm_apply A (monad.free.obj B) (generators M)
  have applied := congrArg (fun k => k.app c R) ext
  change (toHom M).f.app c R = (R.map (generators M)).join at applied
  rw [applied]
  simp only [Behavior.join, Behavior.map, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨row, ⟨a, ha, rfl⟩, hb⟩
    refine ⟨a, ha, ?_⟩
    have member := (mem_generators M (𝟙 d) a b).mp hb
    simpa only [A.map_id, types_id_apply] using member
  · rintro ⟨a, ha, hb⟩
    refine ⟨(generators M).app d a, ⟨a, ha, rfl⟩, ?_⟩
    apply (mem_generators M (𝟙 d) a b).mpr
    simpa only [A.map_id, types_id_apply] using hb

/-- A supplied matrix is determined by its generator rows even without finite argument fibres. -/
theorem generators_injective : Function.Injective (generators (A := A) (B := B)) := by
  intro M N same
  apply Computation.ext
  intro c
  ext p
  obtain ⟨a, b⟩ := p
  have rows := congrArg (fun k : A ⟶ diagram B => b ∈ (k.app c a).app (𝟙 c)) same
  have left := mem_generators M (𝟙 c) a b
  have right := mem_generators N (𝟙 c) a b
  simp only [A.map_id, types_id_apply] at left right
  exact left.symm.trans ((Iff.of_eq rows).trans right)

theorem toHom_injective : Function.Injective (toHom (A := A) (B := B)) := by
  intro M N same
  apply generators_injective
  exact (Algebra.homEquiv A (monad.free.obj B)).symm.injective same

variable {C' : Type u} [Category.{u} C']

def precomposeMatrix (J : C' ⥤ C) (M : Computation (product A B)) :
    Computation (product (J ⋙ A) (J ⋙ B)) where
  app c := M.app (J.obj c)
  transport {_ _} f {_} member := M.transport (J.map f) member

def pullGenerators (J : C' ⥤ C) (k : A ⟶ diagram B) :
    J ⋙ A ⟶ diagram (J ⋙ B) :=
  Functor.whiskerLeft J k ≫ comparison J B

/-- Restrict the actual generator map and extend it through the same free adjunction. -/
noncomputable def pullHom (J : C' ⥤ C) (f : monad.free.obj A ⟶ monad.free.obj B) :
    monad.free.obj (J ⋙ A) ⟶ monad.free.obj (J ⋙ B) :=
  (Algebra.homEquiv (J ⋙ A) (monad.free.obj (J ⋙ B))).symm
    (pullGenerators J (Algebra.homEquiv A (monad.free.obj B) f))

theorem pullGenerators_generators (J : C' ⥤ C) (M : Computation (product A B)) :
    pullGenerators J (generators M) = generators (precomposeMatrix J M) := by
  ext c a
  apply Behavior.ext
  intro d f
  rfl

theorem pullHom_toHom (J : C' ⥤ C) (M : Computation (product A B)) :
    pullHom J (toHom M) = toHom (precomposeMatrix J M) := by
  apply (Algebra.homEquiv (J ⋙ A) (monad.free.obj (J ⋙ B))).injective
  change _ = Algebra.homEquiv (J ⋙ A) (monad.free.obj (J ⋙ B))
    ((Algebra.homEquiv (J ⋙ A) (monad.free.obj (J ⋙ B))).symm _)
  simp only [pullHom, toHom, Equiv.apply_symm_apply]
  exact pullGenerators_generators J M

variable [∀ c, Finite (A.obj c)]

noncomputable def ofGenerators (k : A ⟶ diagram B) : Computation (product A B) := by
  classical
  letI : ∀ c, Fintype (A.obj c) := fun c => Fintype.ofFinite (A.obj c)
  refine ⟨fun c => Finset.univ.biUnion fun a =>
    ((k.app c a).app (𝟙 c)).image (pair A B a), ?_⟩
  intro c d f p member
  obtain ⟨a, _, member⟩ := Finset.mem_biUnion.mp member
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp member
  apply Finset.mem_biUnion.mpr
  refine ⟨A.map f a, Finset.mem_univ _, Finset.mem_image.mpr ⟨B.map f b, ?_, rfl⟩⟩
  have natural := congrArg (fun R : Behavior B d => R.app (𝟙 d))
    (k.naturality_apply f a)
  change (k.app d (A.map f a)).app (𝟙 d) = (k.app c a).app (f ≫ 𝟙 d) at natural
  rw [natural]
  simpa only [Category.comp_id, Category.id_comp] using (k.app c a).transport (𝟙 c) f hb

@[simp]
theorem mem_ofGenerators (k : A ⟶ diagram B) (c : C) (a : A.obj c) (b : B.obj c) :
    pair A B a b ∈ (ofGenerators k).app c ↔ b ∈ (k.app c a).app (𝟙 c) := by
  classical
  letI : ∀ c, Fintype (A.obj c) := fun c => Fintype.ofFinite (A.obj c)
  change (pair A B a b ∈ Finset.univ.biUnion fun x =>
    ((k.app c x).app (𝟙 c)).image (pair A B x)) ↔ _
  constructor
  · intro member
    obtain ⟨x, _, member⟩ := Finset.mem_biUnion.mp member
    obtain ⟨y, hy, same⟩ := Finset.mem_image.mp member
    have hx : x = a := congrArg Prod.fst same
    have hb : y = b := congrArg Prod.snd same
    subst x
    subst y
    exact hy
  · intro hb
    exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, Finset.mem_image.mpr ⟨b, hb, rfl⟩⟩

theorem ofGenerators_generators (M : Computation (product A B)) :
    ofGenerators (generators M) = M := by
  apply Computation.ext
  intro c
  ext p
  obtain ⟨a, b⟩ := p
  change (pair A B a b ∈ _) ↔ _
  rw [mem_ofGenerators, mem_generators]
  simp only [A.map_id, types_id_apply]
  rfl

theorem generators_ofGenerators (k : A ⟶ diagram B) :
    generators (ofGenerators k) = k := by
  ext c a
  apply Behavior.ext
  intro d f
  ext b
  have natural := congrArg (fun R : Behavior B d => R.app (𝟙 d)) (k.naturality_apply f a)
  change (k.app d (A.map f a)).app (𝟙 d) = (k.app c a).app (f ≫ 𝟙 d) at natural
  have evaluated : b ∈ (k.app d (A.map f a)).app (𝟙 d) ↔ b ∈ (k.app c a).app f := by
    simpa only [Category.comp_id] using Iff.of_eq (congrArg (b ∈ ·) natural)
  exact (mem_generators (ofGenerators k) f a b).trans
    ((mem_ofGenerators k d (A.map f a) b).trans evaluated)

noncomputable def generatorEquiv : (A ⟶ diagram B) ≃ Computation (product A B) where
  toFun := ofGenerators
  invFun := generators
  left_inv := generators_ofGenerators
  right_inv := ofGenerators_generators

/-- The carrier equivalence ranges over actual algebra morphisms and all native matrices. -/
noncomputable def globalEquiv :
    (monad.free.obj A ⟶ monad.free.obj B) ≃ Computation (product A B) :=
  (Algebra.homEquiv A (monad.free.obj B)).trans generatorEquiv

theorem globalEquiv_symm (M : Computation (product A B)) :
    globalEquiv.symm M = toHom M := rfl

/-- Restricting a free map commutes with native input and output precomposition. -/
theorem pullHom_apply (J : C' ⥤ C) (h : monad.free.obj A ⟶ monad.free.obj B)
    {c : C'} (R : Behavior A (J.obj c)) :
    (pullHom J h).f.app c (R.precompose J) = (h.f.app (J.obj c) R).precompose J := by
  obtain ⟨M, rfl⟩ := (globalEquiv (A := A) (B := B)).symm.surjective h
  change (pullHom J (toHom M)).f.app c (R.precompose J) = _
  rw [pullHom_toHom]
  apply Behavior.ext
  intro d f
  ext b
  exact (mem_toHom (precomposeMatrix J M) (R.precompose J) f b).trans
    (mem_toHom M R (J.map f) b).symm

end Global

section Cones

open Seeds

variable {W : Type u} [Preorder W] {A B D : W ⥤ Type u} {root later : W}

def inclusion (root : W) : Cone root ⥤ W where
  obj w := w.val
  map f := homOfLE (leOfHom f)

abbrev onCone (A : W ⥤ Type u) (root : W) := inclusion root ⋙ A

/-- Actual free-algebra morphisms on the entire future cone. -/
abbrev Hom (A B : W ⥤ Type u) (root : W) :=
  monad.free.obj (onCone A root) ⟶ monad.free.obj (onCone B root)

def coneMatrix (M : Behavior (product A B) root) :
    Computation (product (onCone A root) (onCone B root)) where
  app w := M.app (homOfLE w.property)
  transport {w _} f {_} member :=
    M.transport (homOfLE w.property) (homOfLE (leOfHom f)) member

def nativeMatrix (M : Computation (product (onCone A root) (onCone B root))) :
    Behavior (product A B) root where
  app {w} f := M.app ⟨w, leOfHom f⟩
  transport {w z} f g {_} member :=
    M.transport (homOfLE (show (⟨w, leOfHom f⟩ : Cone root) ≤
      ⟨z, (leOfHom f).trans (leOfHom g)⟩ from leOfHom g)) member

def coneMatrixEquiv :
    Computation (product (onCone A root) (onCone B root)) ≃
      Behavior (product A B) root where
  toFun := nativeMatrix
  invFun := coneMatrix
  left_inv M := by
    apply Computation.ext
    intro w
    rfl
  right_inv M := by
    apply Behavior.ext
    intro w f
    rfl

noncomputable def interpret (M : Behavior (product A B) root) : Hom A B root :=
  toHom (coneMatrix M)

theorem interpret_injective : Function.Injective (interpret (A := A) (B := B) (root := root)) := by
  intro M N same
  exact coneMatrixEquiv.symm.injective (toHom_injective same)

/-- Finite birth tests compare the represented maps on every semantic input and future root. -/
theorem seed_hom_eq_iff (p q : List (Seed (product A B) root)) :
    interpret (denote p) = interpret (denote q) ↔
      (∀ s ∈ p, ∃ t ∈ q, t.Reaches s.birth s.value) ∧
      (∀ t ∈ q, ∃ s ∈ p, s.Reaches t.birth t.value) :=
  interpret_injective.eq_iff.trans (denote_eq_iff p q)

/-- Application of a native matrix is the action of its actual cone algebra morphism. -/
theorem mem_interpret (M : Behavior (product A B) root) {w z : Cone root}
    (R : Behavior (onCone A root) w) (f : w ⟶ z) (b : B.obj z.val) :
    b ∈ ((interpret M).f.app w R).app f ↔
      ∃ a ∈ R.app f, pair A B a b ∈ M.app (homOfLE z.property) :=
  mem_toHom (coneMatrix M) R f b

/-- The finite composition algorithm implements composition of actual algebra arrows. -/
theorem compose_realizes_hom (loci : LocusProvider B root)
    (p : List (Seed (product A B) root)) (q : List (Seed (product B D) root)) :
    interpret (denote (compose loci p q)) = interpret (denote p) ≫ interpret (denote q) := by
  apply Monad.Algebra.Hom.ext
  ext w R
  apply Behavior.ext
  intro z f
  ext d
  change d ∈ ((interpret (denote (compose loci p q))).f.app w R).app f ↔
    d ∈ ((interpret (denote q)).f.app w ((interpret (denote p)).f.app w R)).app f
  constructor
  · intro member
    obtain ⟨a, ha, hd⟩ := (mem_interpret _ R f d).mp member
    obtain ⟨b, hb, hc⟩ := (Seeds.compose_realizes loci p q (homOfLE z.property) a d).mp hd
    exact (mem_interpret _ _ f d).mpr
      ⟨b, (mem_interpret _ R f b).mpr ⟨a, ha, hb⟩, hc⟩
  · intro member
    obtain ⟨b, hb, hd⟩ := (mem_interpret _ _ f d).mp member
    obtain ⟨a, ha, hc⟩ := (mem_interpret _ R f b).mp hb
    exact (mem_interpret _ R f d).mpr ⟨a, ha,
      (Seeds.compose_realizes loci p q (homOfLE z.property) a d).mpr ⟨b, hc, hd⟩⟩

def coneEmbedding (h : root ≤ later) : Cone later ⥤ Cone root where
  obj w := ⟨w.val, h.trans w.property⟩
  map f := homOfLE (leOfHom f)

noncomputable def restrict (h : root ≤ later) (f : Hom A B root) : Hom A B later :=
  pullHom (coneEmbedding h) f

theorem restrict_interpret (h : root ≤ later) (M : Behavior (product A B) root) :
    restrict h (interpret M) = interpret (M.restrict (homOfLE h)) := by
  have compatible : precomposeMatrix (coneEmbedding h) (coneMatrix M) =
      coneMatrix (M.restrict (homOfLE h)) := by
    apply Computation.ext
    intro w
    rfl
  have pulled := pullHom_toHom (coneEmbedding h) (coneMatrix M)
  exact pulled.trans (congrArg toHom compatible)

variable [∀ w, Finite (A.obj w)]

instance finiteOnCone (w : Cone root) : Finite ((onCone A root).obj w) :=
  inferInstanceAs (Finite (A.obj w.val))

noncomputable def equiv (A B : W ⥤ Type u) [∀ w, Finite (A.obj w)] (root : W) :
    Hom A B root ≃ Behavior (product A B) root :=
  globalEquiv.trans coneMatrixEquiv

theorem equiv_symm (M : Behavior (product A B) root) :
    (equiv A B root).symm M = interpret M := rfl

theorem interpret_equiv (f : Hom A B root) : interpret (equiv A B root f) = f :=
  (equiv A B root).symm_apply_apply f

theorem equiv_restrict (h : root ≤ later) (f : Hom A B root) :
    equiv A B later (restrict h f) = (equiv A B root f).restrict (homOfLE h) := by
  obtain ⟨M, rfl⟩ := (equiv A B root).symm.surjective f
  change equiv A B later (restrict h (interpret M)) = _
  rw [restrict_interpret]
  change (equiv A B later) ((equiv A B later).symm _) = _
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Function values are transported by restriction of their actual generator maps. -/
noncomputable def homDiagram (A B : W ⥤ Type u) [∀ w, Finite (A.obj w)] : W ⥤ Type u where
  obj := Hom A B
  map h := ↾(restrict (leOfHom h))
  map_id root := by
    ext f : 3
    apply (equiv A B root).injective
    change equiv A B root (restrict (le_refl root) f) = equiv A B root f
    rw [equiv_restrict]
    apply Behavior.ext
    intro w h
    rfl
  map_comp h k := by
    ext f : 3
    apply (equiv A B _).injective
    change equiv A B _ (restrict ((leOfHom h).trans (leOfHom k)) f) =
      equiv A B _ (restrict (leOfHom k) (restrict (leOfHom h) f))
    rw [equiv_restrict, equiv_restrict, equiv_restrict]
    rfl

noncomputable def iso (A B : W ⥤ Type u) [∀ w, Finite (A.obj w)] :
    homDiagram A B ≅ diagram (product A B) :=
  NatIso.ofComponents (fun root => (equiv A B root).toIso) (by
    intro root later h
    ext f
    exact equiv_restrict (leOfHom h) f)

end Cones

end MinervaOrder.FutureEvidence.FreeHom

/-- info: 'MinervaOrder.FutureEvidence.FreeHom.mem_generators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FreeHom.mem_generators

/-- info: 'MinervaOrder.FutureEvidence.FreeHom.mem_toHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FreeHom.mem_toHom

/-- info: 'MinervaOrder.FutureEvidence.FreeHom.generators_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FreeHom.generators_injective

/-- info: 'MinervaOrder.FutureEvidence.FreeHom.toHom_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FreeHom.toHom_injective

/-- info: 'MinervaOrder.FutureEvidence.FreeHom.pullHom_toHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FreeHom.pullHom_toHom

/-- info: 'MinervaOrder.FutureEvidence.FreeHom.ofGenerators_generators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FreeHom.ofGenerators_generators

/-- info: 'MinervaOrder.FutureEvidence.FreeHom.generators_ofGenerators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FreeHom.generators_ofGenerators

/-- info: 'MinervaOrder.FutureEvidence.FreeHom.globalEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FreeHom.globalEquiv

/-- info: 'MinervaOrder.FutureEvidence.FreeHom.pullHom_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FreeHom.pullHom_apply

/-- info: 'MinervaOrder.FutureEvidence.FreeHom.coneMatrixEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FreeHom.coneMatrixEquiv

/-- info: 'MinervaOrder.FutureEvidence.FreeHom.interpret_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FreeHom.interpret_injective

/-- info: 'MinervaOrder.FutureEvidence.FreeHom.seed_hom_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FreeHom.seed_hom_eq_iff

/-- info: 'MinervaOrder.FutureEvidence.FreeHom.mem_interpret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FreeHom.mem_interpret

/-- info: 'MinervaOrder.FutureEvidence.FreeHom.compose_realizes_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FreeHom.compose_realizes_hom

/-- info: 'MinervaOrder.FutureEvidence.FreeHom.restrict_interpret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FreeHom.restrict_interpret

/-- info: 'MinervaOrder.FutureEvidence.FreeHom.interpret_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FreeHom.interpret_equiv

/-- info: 'MinervaOrder.FutureEvidence.FreeHom.equiv_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FreeHom.equiv_restrict

/-- info: 'MinervaOrder.FutureEvidence.FreeHom.iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FreeHom.iso

/-- info: 'MinervaOrder.FutureEvidence.FreeHom.pair_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FreeHom.pair_injective

/-- info: 'MinervaOrder.FutureEvidence.FreeHom.pullGenerators_generators' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FreeHom.pullGenerators_generators

/-- info: 'MinervaOrder.FutureEvidence.FreeHom.mem_ofGenerators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FreeHom.mem_ofGenerators

/-- info: 'MinervaOrder.FutureEvidence.FreeHom.globalEquiv_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FreeHom.globalEquiv_symm

/-- info: 'MinervaOrder.FutureEvidence.FreeHom.equiv_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FreeHom.equiv_symm
