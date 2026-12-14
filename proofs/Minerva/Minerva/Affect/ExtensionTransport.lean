import MinervaOrder.FutureEvidenceDictionaryMap

/-!
# Transport of selected extensions

 Theorem R1 (report lines R:1201-1258) and the directed form of Theorem R2
(R:1310-1341).

A `RestrictionSplit` is a restriction map that is a bijection from an algebraic
class onto bodies, with the extension as inverse. This is the shape of the
landed `AlgebraicSection.restrictEquiv`. For two splits and maps `β` on bodies
and `γ` on sections with `restrict' ∘ γ = β ∘ restrict` (R1a),
`restriction_image_iff` states that `γ` commutes with the extensions if and only
if `γ` maps the algebraic class into the algebraic class. The proof uses no
surjectivity of `β`, no invertibility of `γ`, and no choice.

`AlgebraicSection.split` is the landed split of one positive family.
`algebraic_iff_extend` is R1 for two families on possibly different tails and
motives over one value diagram. `extend_map_iff` is R1 for a motive map that is
not assumed to be a positive map. The landed `extend_map_of_algebraic` is its
direction from class preservation to extension transport
(`extend_map_of_algebraic_eq`).

`DictionaryMap.sectionMap` is the section map of a landed dictionary map: pull
along the tail, then push along the motive. The landed `DictionaryMap.transfer`
is the direction from class preservation to extension transport. New here: the
converse direction (`DictionaryMap.algebraic_of_transfer`), and the iff for an
arbitrary section map that satisfies the restriction square.

`conjugate` is signed conjugation: an algebra isomorphism `h` moves a positive
family to its conjugate family on the target motive, and `conjugateMap` is `h`
as a positive map. Then `conjugate_extend` is the
D4 equation of R:1685-1768 for every family and body.

Orientation. The report writes `c_{σ,τ} : (σ ∘ τ)^* ≅ τ^* σ^*`. The repository
writes `CoherentIndexedCategory.composition σ τ : reindex (σ ≫ τ) ≅ reindex τ ⋙
reindex σ`. Report `c_{σ,τ}` is repository `composition τ σ`. This module uses
no reindexing comparison; the note fixes the reading of R2 at a base change.

Claims: R1 in the abstract form and at the landed algebraic class; the landed
transfer laws as one direction of R1; the converse direction for dictionary
maps; conjugation of positive families.

Non-claims: no all-world R2 with a value-diagram isomorphism `α` that changes
the value diagram; no R3 or R4; no comparison normalizer; no Rust or
extraction contact.
-/

namespace Minerva.Affect.ExtensionTransport

open CategoryTheory MinervaOrder FunctorToTypesSlice RestrictedEvidence
open FutureEvidence Refinement DependentExtension AlgebraicSection

/-- A restriction that is a bijection from an algebraic class onto bodies. The
extension is its inverse. -/
structure RestrictionSplit (Sec Bdy : Type*) where
  restrict : Sec → Bdy
  Algebraic : Sec → Prop
  extend : Bdy → Sec
  extend_algebraic : ∀ b, Algebraic (extend b)
  restrict_extend : ∀ b, restrict (extend b) = b
  extend_restrict : ∀ t, Algebraic t → extend (restrict t) = t

namespace RestrictionSplit

variable {Sec Bdy Sec' Bdy' : Type*}

/-- The bijection from the algebraic class onto bodies. -/
def equiv (S : RestrictionSplit Sec Bdy) : { t : Sec // S.Algebraic t } ≃ Bdy where
  toFun t := S.restrict t.1
  invFun b := ⟨S.extend b, S.extend_algebraic b⟩
  left_inv t := Subtype.ext (S.extend_restrict t.1 t.2)
  right_inv b := S.restrict_extend b

/-- Class preservation gives extension transport. -/
theorem extend_comm_of_preserves (S : RestrictionSplit Sec Bdy) (S' : RestrictionSplit Sec' Bdy')
    (β : Bdy → Bdy') (γ : Sec → Sec') (square : ∀ t, S'.restrict (γ t) = β (S.restrict t))
    (preserves : ∀ t, S.Algebraic t → S'.Algebraic (γ t)) (b : Bdy) :
    γ (S.extend b) = S'.extend (β b) := by
  have same := S'.extend_restrict (γ (S.extend b)) (preserves _ (S.extend_algebraic b))
  rw [square, S.restrict_extend] at same
  exact same.symm

/-- Extension transport gives class preservation. -/
theorem preserves_of_extend_comm (S : RestrictionSplit Sec Bdy) (S' : RestrictionSplit Sec' Bdy')
    (β : Bdy → Bdy') (γ : Sec → Sec') (comm : ∀ b, γ (S.extend b) = S'.extend (β b))
    {t : Sec} (ht : S.Algebraic t) : S'.Algebraic (γ t) := by
  rw [← S.extend_restrict t ht, comm]
  exact S'.extend_algebraic _

/-- Theorem R1. Under the restriction square (R1a), extension transport holds on every body
if and only if the section map preserves the algebraic class. -/
theorem restriction_image_iff (S : RestrictionSplit Sec Bdy) (S' : RestrictionSplit Sec' Bdy')
    (β : Bdy → Bdy') (γ : Sec → Sec') (square : ∀ t, S'.restrict (γ t) = β (S.restrict t)) :
    (∀ b, γ (S.extend b) = S'.extend (β b)) ↔ (∀ t, S.Algebraic t → S'.Algebraic (γ t)) :=
  ⟨fun comm _ ht => preserves_of_extend_comm S S' β γ comm ht,
    fun preserves => extend_comm_of_preserves S S' β γ square preserves⟩

end RestrictionSplit

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}
  {Θ Ψ : (FutureEvidence.diagram A).Elements ⥤ Type u}
  {N : NegativeTail Θ} {M : NegativeTail Ψ}
  {P : Algebra (totalFunctor Θ).Elements} {Q : Algebra (totalFunctor Ψ).Elements}

/-- The landed split of one positive family: singleton restriction, the algebraic class, and
the dependent extension. -/
noncomputable def split (F : PositiveFamily N P) : RestrictionSplit (Section P.A) (Body P) where
  restrict := restrict
  Algebraic := Algebraic F
  extend := extend F
  extend_algebraic := extend_algebraic F
  restrict_extend := restrict_extend F
  extend_restrict _ h := algebraic_extend_restrict F h

theorem split_equiv (F : PositiveFamily N P) : (split F).equiv = restrictEquiv F := rfl

/-- R1 at the landed algebraic class, for two families on possibly different tails and
motives. -/
theorem algebraic_iff_extend (F : PositiveFamily N P) (G : PositiveFamily M Q)
    (β : Body P → Body Q) (γ : Section P.A → Section Q.A)
    (square : ∀ t, restrict (γ t) = β (restrict t)) :
    (∀ b, γ (extend F b) = extend G (β b)) ↔ (∀ t, Algebraic F t → Algebraic G (γ t)) :=
  RestrictionSplit.restriction_image_iff (split F) (split G) β γ square

section Motive

variable {T : Algebra (totalFunctor Θ).Elements}

/-- R1 for a motive map that is not assumed to preserve the positive transports. -/
theorem extend_map_iff (F : PositiveFamily N P) (G : PositiveFamily N T) (k : P ⟶ T) :
    (∀ b, extend F b ≫ k.f = extend G (mapBody k b)) ↔
      (∀ t, Algebraic F t → Algebraic G (t ≫ k.f)) :=
  algebraic_iff_extend F G (mapBody k) (fun t => t ≫ k.f) (fun t => restrict_comp k t)

/-- The landed `extend_map_of_algebraic` is the direction of R1 from class preservation. -/
theorem extend_map_of_algebraic_eq {F : PositiveFamily N P} {G : PositiveFamily N T}
    (h : PositiveMap F G) (b : Body P) :
    ((extend_map_iff F G h.map).mpr (fun _ ht => algebraic_map h ht)) b =
      extend_map_of_algebraic h b := rfl

/-- A motive map that transports every extension preserves the algebraic class. -/
theorem algebraic_of_extend_map {F : PositiveFamily N P} {G : PositiveFamily N T} (k : P ⟶ T)
    (comm : ∀ b, extend F b ≫ k.f = extend G (mapBody k b)) {t : Section P.A}
    (ht : Algebraic F t) : Algebraic G (t ≫ k.f) :=
  (extend_map_iff F G k).mp comm t ht

end Motive

namespace DictionaryMap

variable {F : PositiveFamily N P} {G : PositiveFamily M Q}

/-- The section map of a dictionary map: pull along the tail, then push along the motive. -/
noncomputable def sectionMap (Φ : DictionaryMap F G) (t : Section P.A) : Section Q.A :=
  pullTail Φ.tail t ≫ Φ.motive.map.f

theorem restrict_sectionMap (Φ : DictionaryMap F G) (t : Section P.A) :
    restrict (sectionMap Φ t) = Φ.act (restrict t) := by
  change mapBody Φ.motive.map (restrict (pullTail Φ.tail t)) = _
  rw [restrict_pullTail]
  rfl

/-- R1 at a dictionary map. -/
theorem transfer_iff (Φ : DictionaryMap F G) :
    (∀ b, sectionMap Φ (extend F b) = extend G (Φ.act b)) ↔
      (∀ t, Algebraic F t → Algebraic G (sectionMap Φ t)) :=
  algebraic_iff_extend F G Φ.act (sectionMap Φ) (restrict_sectionMap Φ)

/-- The landed transfer law, in the section-map form. -/
theorem transfer_sectionMap (Φ : DictionaryMap F G) (b : Body P) :
    sectionMap Φ (extend F b) = extend G (Φ.act b) := Φ.transfer b

/-- The directed R2: a dictionary map preserves the algebraic class. The proof is the
pullback and push-forward of the landed preservation lemmas. -/
theorem algebraic_sectionMap (Φ : DictionaryMap F G) {t : Section P.A} (ht : Algebraic F t) :
    Algebraic G (sectionMap Φ t) :=
  algebraic_map Φ.motive (algebraic_pullTail Φ.tail F ht)

/-- The converse direction of R1 at a dictionary map: class preservation follows from the
landed transfer law alone. -/
theorem algebraic_of_transfer (Φ : DictionaryMap F G) {t : Section P.A} (ht : Algebraic F t) :
    Algebraic G (sectionMap Φ t) :=
  (transfer_iff Φ).mp (transfer_sectionMap Φ) t ht

/-- The landed transfer law is the direction of R1 from the directed R2. -/
theorem transfer_of_algebraic (Φ : DictionaryMap F G) (b : Body P) :
    sectionMap Φ (extend F b) = extend G (Φ.act b) :=
  (transfer_iff Φ).mpr (fun _ ht => algebraic_sectionMap Φ ht) b

end DictionaryMap

section Conjugate

variable {T : Algebra (totalFunctor Θ).Elements}

private theorem app_heq {D : Type u} [Category.{u} D] {X Y : D ⥤ Type u} (α : X ⟶ Y)
    {y y' : D} (same : y = y') {v : X.obj y} {v' : X.obj y'} (moved : v ≍ v') :
    α.app y v ≍ α.app y' v' := by
  subst same
  cases moved
  rfl

private theorem algebra_cast_heq {D : Type u} [Category.{u} D] {X Y : Algebra D}
    (same : X = Y) (x : D) (v : X.A.obj x) : (eqToHom same : X ⟶ Y).f.app x v ≍ v := by
  subst same
  rfl

/-- The transport of the conjugate family: undo `h` below, transport, redo `h` above. -/
noncomputable def conjugateTransport (F : PositiveFamily N P) (h : P ≅ T) :
    PositiveTransport Θ N T :=
  (Algebra.reindex (smallerTail Θ N)).map h.inv ≫ F.transport ≫
    (Algebra.reindex (largerTail Θ)).map h.hom

theorem conjugateTransport_apply (F : PositiveFamily N P) (h : P ≅ T)
    (x : (tailContext Θ).Elements)
    (v : T.A.obj ((CategoryOfElements.map (smallerTail Θ N)).obj x)) :
    (conjugateTransport F h).f.app x v =
      h.hom.f.app ((CategoryOfElements.map (largerTail Θ)).obj x)
        (F.transport.f.app x (h.inv.f.app ((CategoryOfElements.map (smallerTail Θ N)).obj x) v)) :=
  rfl

private theorem inv_hom_apply (h : P ≅ T) (x : (totalFunctor Θ).Elements) (v : T.A.obj x) :
    h.hom.f.app x (h.inv.f.app x v) = v :=
  congrArg (fun k : T ⟶ T => k.f.app x v) h.inv_hom_id

private theorem hom_inv_apply (h : P ≅ T) (x : (totalFunctor Θ).Elements) (v : P.A.obj x) :
    h.inv.f.app x (h.hom.f.app x v) = v :=
  congrArg (fun k : P ⟶ P => k.f.app x v) h.hom_inv_id

/-- Signed conjugation. An algebra isomorphism moves a positive family to a lawful family on
its target motive. -/
noncomputable def conjugate (F : PositiveFamily N P) (h : P ≅ T) :
    PositiveFamily N T where
  transport := conjugateTransport F h
  identity := by
    apply (PositiveTransport.identity_apply_iff (conjugateTransport F h)).mpr
    intro x v
    have lower : (CategoryOfElements.map (diagonalTail Θ ≫ smallerTail Θ N)).obj x = x :=
      congrArg (fun f => (CategoryOfElements.map f).obj x) (diagonalTail_smaller Θ N)
    have moved := (PositiveTransport.identity_apply_iff F.transport).mp F.identity x
      (h.inv.f.app ((CategoryOfElements.map (diagonalTail Θ ≫ smallerTail Θ N)).obj x) v)
    rw [conjugateTransport_apply]
    have inner : h.inv.f.app ((CategoryOfElements.map (diagonalTail Θ ≫ smallerTail Θ N)).obj x) v ≍
        h.inv.f.app x (cast (congrArg T.A.obj lower) v) :=
      app_heq h.inv.f lower (cast_heq _ v).symm
    refine (app_heq h.hom.f rfl (moved.trans inner)).trans ?_
    exact (heq_of_eq (inv_hom_apply h x _)).trans (cast_heq _ v)
  composition := by
    apply (PositiveTransport.composition_apply_iff (conjugateTransport F h)).mpr
    intro x v
    rw [conjugateTransport_apply, conjugateTransport_apply, conjugateTransport_apply]
    erw [hom_inv_apply]
    have law := (PositiveTransport.composition_apply_iff F.transport).mp F.composition x
      (h.inv.f.app ((CategoryOfElements.map (firstTail Θ N ≫ smallerTail Θ N)).obj x) v)
    refine (congrArg (h.hom.f.app _) law).trans ?_
    congr 2
    apply eq_of_heq
    have lower : (CategoryOfElements.map (firstTail Θ N ≫ smallerTail Θ N)).obj x =
        (CategoryOfElements.map (compositeTail Θ ≫ smallerTail Θ N)).obj x :=
      congrArg (fun f => (CategoryOfElements.map f).obj x) (chainTail_lower Θ N)
    have moved : v ≍ (eqToHom (congrArg (fun f => (Algebra.reindex f).obj T)
        (chainTail_lower Θ N))).f.app x v :=
      (algebra_cast_heq (congrArg (fun f => (Algebra.reindex f).obj T) (chainTail_lower Θ N)) x v).symm
    exact (algebra_cast_heq _ x _).trans (app_heq h.inv.f lower moved)

/-- The isomorphism `h` as a positive map onto the conjugate family. -/
noncomputable def conjugateMap (F : PositiveFamily N P) (h : P ≅ T) :
    PositiveMap F (conjugate F h) where
  map := h.hom
  preserves := by
    apply Monad.Algebra.Hom.ext
    ext x v
    change h.hom.f.app ((CategoryOfElements.map (largerTail Θ)).obj x)
        (F.transport.f.app x (h.inv.f.app _ (h.hom.f.app _ v))) = _
    rw [hom_inv_apply]
    rfl

theorem conjugateMap_map (F : PositiveFamily N P) (h : P ≅ T) :
    (conjugateMap F h).map = h.hom := rfl

/-- The inverse of `h` as a positive map back from the conjugate family. -/
noncomputable def conjugateInverse (F : PositiveFamily N P) (h : P ≅ T) :
    PositiveMap (conjugate F h) F :=
  PositiveMap.ofInverse (conjugateMap F h) h.inv h.hom_inv_id h.inv_hom_id

/-- D4 for every family: `h` carries each extension to the conjugate extension of the moved
body. -/
theorem conjugate_extend (F : PositiveFamily N P) (h : P ≅ T) (b : Body P) :
    extend F b ≫ h.hom.f = extend (conjugate F h) (mapBody h.hom b) :=
  extend_map_of_algebraic (conjugateMap F h) b

/-- `h` maps the algebraic class of the family into the class of its conjugate. -/
theorem conjugate_algebraic (F : PositiveFamily N P) (h : P ≅ T) {t : Section P.A}
    (ht : Algebraic F t) : Algebraic (conjugate F h) (t ≫ h.hom.f) :=
  algebraic_map (conjugateMap F h) ht

end Conjugate

end Minerva.Affect.ExtensionTransport

/-- info: 'Minerva.Affect.ExtensionTransport.RestrictionSplit' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransport.RestrictionSplit

/-- info: 'Minerva.Affect.ExtensionTransport.RestrictionSplit.equiv' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransport.RestrictionSplit.equiv

/-- info: 'Minerva.Affect.ExtensionTransport.RestrictionSplit.extend_comm_of_preserves' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransport.RestrictionSplit.extend_comm_of_preserves

/-- info: 'Minerva.Affect.ExtensionTransport.RestrictionSplit.preserves_of_extend_comm' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransport.RestrictionSplit.preserves_of_extend_comm

/-- info: 'Minerva.Affect.ExtensionTransport.RestrictionSplit.restriction_image_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransport.RestrictionSplit.restriction_image_iff

/-- info: 'Minerva.Affect.ExtensionTransport.split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransport.split

/-- info: 'Minerva.Affect.ExtensionTransport.split_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransport.split_equiv

/-- info: 'Minerva.Affect.ExtensionTransport.algebraic_iff_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransport.algebraic_iff_extend

/-- info: 'Minerva.Affect.ExtensionTransport.extend_map_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransport.extend_map_iff

/-- info: 'Minerva.Affect.ExtensionTransport.extend_map_of_algebraic_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransport.extend_map_of_algebraic_eq

/-- info: 'Minerva.Affect.ExtensionTransport.algebraic_of_extend_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransport.algebraic_of_extend_map

/-- info: 'Minerva.Affect.ExtensionTransport.DictionaryMap.sectionMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransport.DictionaryMap.sectionMap

/-- info: 'Minerva.Affect.ExtensionTransport.DictionaryMap.restrict_sectionMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransport.DictionaryMap.restrict_sectionMap

/-- info: 'Minerva.Affect.ExtensionTransport.DictionaryMap.transfer_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransport.DictionaryMap.transfer_iff

/-- info: 'Minerva.Affect.ExtensionTransport.DictionaryMap.transfer_sectionMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransport.DictionaryMap.transfer_sectionMap

/-- info: 'Minerva.Affect.ExtensionTransport.DictionaryMap.algebraic_sectionMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransport.DictionaryMap.algebraic_sectionMap

/-- info: 'Minerva.Affect.ExtensionTransport.DictionaryMap.algebraic_of_transfer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransport.DictionaryMap.algebraic_of_transfer

/-- info: 'Minerva.Affect.ExtensionTransport.DictionaryMap.transfer_of_algebraic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransport.DictionaryMap.transfer_of_algebraic

/-- info: 'Minerva.Affect.ExtensionTransport.conjugateTransport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransport.conjugateTransport

/-- info: 'Minerva.Affect.ExtensionTransport.conjugateTransport_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransport.conjugateTransport_apply

/-- info: 'Minerva.Affect.ExtensionTransport.conjugate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransport.conjugate

/-- info: 'Minerva.Affect.ExtensionTransport.conjugateMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransport.conjugateMap

/-- info: 'Minerva.Affect.ExtensionTransport.conjugateMap_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransport.conjugateMap_map

/-- info: 'Minerva.Affect.ExtensionTransport.conjugateInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransport.conjugateInverse

/-- info: 'Minerva.Affect.ExtensionTransport.conjugate_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransport.conjugate_extend

/-- info: 'Minerva.Affect.ExtensionTransport.conjugate_algebraic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransport.conjugate_algebraic
