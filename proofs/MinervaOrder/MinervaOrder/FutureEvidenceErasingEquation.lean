import MinervaOrder.FutureEvidenceDiscardChart
import MinervaOrder.FutureEvidenceReturnPositive
import MinervaOrder.FutureEvidenceOrdinaryAgreement
import MinervaOrder.FutureEvidenceUnrestrictedAssociativity

/-!
# The erasing equation for the exact-return witness body

This module works on the full chart: the unit tail of every profile. It uses
the actual dependent extension `DependentExtension.extend` of the exact-return
positive family and the witness body `x ↦ return (x, refl)`.

At every arrow `f : x ⟶ y` the extension holds every exact-return witness of
`y`. That component is a subsingleton. Thus the component is inhabited exactly
where the restriction of the profile is a return.

Erasure into a constant family is the free map of a value map `k : X ⟶ V`,
read into the constant free algebra of `V`. Canonical discard uses the unit
diagram for `V`. The ordinary bind of `λ a. return ()` is the ordinary side of
`OrdinaryAgreement`. Its component at an arrow is inhabited exactly where the
profile is inhabited.

So the discarded extension equals the ordinary bind exactly on thin profiles.
The equation of current components holds exactly when the current component is
empty or the profile is a return. It therefore holds at every delayed profile.

Pins: P1 and P3 satisfy the equation, P2 fails at the current world, the merge
profile fails at the current world and agrees after the arrow, and the Boolean
pair of `FutureEvidenceUnrestrictedAssociativity` fails at every world. The
equations are statements about this body and this extension. They are not
statements about an arbitrary candidate extension.

Defined: erasure by a value map (`erase`), canonical discard (`discard`), value
erasure (`valueErasure`), the unit kernel and its ordinary bind (`unitKernel`,
`bind`), the witness body and its extension (`witnessBody`,
`witnessExtension`). Proved: the support of each side (`erased_nonempty_iff`,
`bind_nonempty_iff`), the complete equation (`erasing_equation_iff`), and the
current equation (`current_equation_iff`).

Placement. This module extends the existing FutureEvidence family and adds no
new family to the flat `MinervaOrder` tree. It is a leaf after
`FutureEvidenceDiscardChart`, `FutureEvidenceReturnPositive`,
`FutureEvidenceOrdinaryAgreement`, and `FutureEvidenceUnrestrictedAssociativity`.
As in the other modules of the family, the namespace is `FutureEvidence`
followed by the rest of the module name.
-/

namespace MinervaOrder.FutureEvidence.ErasingEquation

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement DependentExtension
open DiscardChart

universe u

variable {C : Type u} [Category.{u} C]

/-! ## Erasure into a constant family -/

section Erasure

variable {A X V : C ⥤ Type u} (π : X ⟶ A)

/-- The base projection of the full chart. -/
abbrev baseMap (A : C ⥤ Type u) :
    totalFunctor (ReturnDisplay.tail A) ⟶ (Functor.const C).obj PUnit :=
  baseProjection (ReturnDisplay.tail A)

/-- A value map read on displayed witnesses. -/
def eraseValue (k : X ⟶ V) :
    ReturnDisplay.totalFamily π ⟶
      CategoryOfElements.map (baseMap A) ⋙ OrdinaryAgreement.values V where
  app z := ↾fun w => k.app z.1 w.val
  naturality z z' f := by
    apply ConcreteCategory.hom_ext
    intro w
    exact k.naturality_apply f.val w.val

/-- The free image of a value map, read into the constant free algebra. -/
noncomputable def erase (k : X ⟶ V) :
    ReturnDisplay.positiveMotive π ⟶
      constantMotive (ReturnDisplay.tail A) (monad.free.obj (OrdinaryAgreement.values V)) :=
  monad.free.map (eraseValue π k) ≫
    ((Algebra.freeReindex (baseMap A)).app (OrdinaryAgreement.values V)).inv

/-- Membership in a component of an erased profile. -/
theorem mem_erase (k : X ⟶ V) (z : (totalFunctor (ReturnDisplay.tail A)).Elements)
    (r : Behavior (ReturnDisplay.totalFamily π) z)
    {e : ((Functor.const C).obj PUnit).Elements} (g : (CategoryOfElements.map (baseMap A)).obj z ⟶ e)
    (b : (OrdinaryAgreement.values V).obj e) :
    b ∈ (((erase π k).f.app z r).app g) ↔
      ∃ w ∈ r.app (ContextLift.arrow (baseMap A) g), k.app e.1 w.val = b := by
  classical
  change b ∈ (((r.map (eraseValue π k)).app (ContextLift.arrow (baseMap A) g)).image
    ((OrdinaryAgreement.values V).map (ContextLift.endpointIso (baseMap A) g).hom)) ↔ _
  rw [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨w, hw, rfl⟩ := (Behavior.mem_map _ _ _ _).mp hy
    exact ⟨w, hw, (V.map_id_apply _ _).symm⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, (Behavior.mem_map _ _ _ _).mpr ⟨w, hw, rfl⟩, V.map_id_apply _ _⟩

/-- An erased component is inhabited exactly where the source component is. -/
theorem erase_nonempty_iff (k : X ⟶ V) (z : (totalFunctor (ReturnDisplay.tail A)).Elements)
    (r : Behavior (ReturnDisplay.totalFamily π) z)
    {e : ((Functor.const C).obj PUnit).Elements}
    (g : (CategoryOfElements.map (baseMap A)).obj z ⟶ e) :
    (((erase π k).f.app z r).app g).Nonempty ↔
      (r.app (ContextLift.arrow (baseMap A) g)).Nonempty := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨w, hw, _⟩ := (mem_erase π k z r g b).mp hb
    exact ⟨w, hw⟩
  · rintro ⟨w, hw⟩
    exact ⟨_, (mem_erase π k z r g _).mpr ⟨w, hw, rfl⟩⟩

/-- The unique map into the unit diagram. -/
def toUnit (X : C ⥤ Type u) : X ⟶ (Functor.const C).obj PUnit where
  app _ := ↾fun _ => PUnit.unit
  naturality _ _ _ := rfl

/-- Canonical discard of displayed return witnesses. -/
noncomputable abbrev discard := erase π (toUnit X)

/-- Value erasure of displayed return witnesses. -/
noncomputable abbrev valueErasure := erase π (𝟙 X)

end Erasure

/-! ## The ordinary bind of the unit kernel -/

/-- The constant free unit algebra `F 1` over the base. -/
noncomputable abbrev unitMotive : Algebra (OrdinaryAgreement.base (C := C)).Elements :=
  monad.free.obj (OrdinaryAgreement.values ((Functor.const C).obj PUnit))

variable (A : C ⥤ Type u)

/-- The kernel `λ a. return ()`. -/
noncomputable def unitKernel : OrdinaryAgreement.values A ⟶ (unitMotive (C := C)).A :=
  Functor.whiskerLeft (CategoryOfElements.π OrdinaryAgreement.base) (toUnit A) ≫
    unit (OrdinaryAgreement.values ((Functor.const C).obj PUnit))

/-- The ordinary bind of a profile with the unit kernel. -/
noncomputable def bind : Section (constantMotive (OrdinaryAgreement.emptyTail A) unitMotive).A :=
  OrdinaryAgreement.ordinary unitMotive (unitKernel A)

/-- The ordinary bind is inhabited at an arrow exactly where the profile is. -/
theorem bind_nonempty_iff (x : (totalFunctor (ReturnAdmission.tail A)).Elements)
    {e : ((Functor.const C).obj PUnit).Elements}
    (g : (CategoryOfElements.map (baseMap A)).obj x ⟶ e) :
    (((bind A).app x PUnit.unit).app g).Nonempty ↔ (x.2.1.app g.val).Nonempty := by
  classical
  rw [bind, OrdinaryAgreement.ordinary_apply]
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨r, hr, _⟩ := (Behavior.mem_join _ g b).mp hb
    obtain ⟨a, ha, _⟩ := (Behavior.mem_map _ _ _ _).mp hr
    exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩
    refine ⟨PUnit.unit, (Behavior.mem_join _ g _).mpr ⟨(unitKernel A).app e a,
      (Behavior.mem_map _ _ _ _).mpr ⟨a, ha, rfl⟩, ?_⟩⟩
    change PUnit.unit ∈ (Behavior.pure (B := OrdinaryAgreement.values ((Functor.const C).obj PUnit))
      (c := e) PUnit.unit).app (𝟙 e)
    rw [Behavior.pure_current]
    exact Finset.mem_singleton_self _

/-! ## The witness body and its extension -/

/-- The witness seed: every returned value is its own exact-return witness. -/
def seed : Section (reindex (unitLift (ReturnAdmission.tail A)) (ReturnAdmission.totalFamily A)) where
  app z := ↾fun _ => ⟨z.2.1, rfl⟩
  naturality z z' k := by
    apply ConcreteCategory.hom_ext
    intro t
    apply Subtype.ext
    exact (congrArg Sigma.fst k.property).symm

/-- The body `x ↦ return (x, refl)`. -/
noncomputable def witnessBody : Body (ReturnAdmission.positiveMotive A) :=
  seed A ≫ Functor.whiskerLeft (CategoryOfElements.map (unitLift (ReturnAdmission.tail A))) (unit _)

/-- The actual dependent extension of the witness body on the full chart. -/
noncomputable def witnessExtension : Section (ReturnAdmission.positiveMotive A).A :=
  extend (ReturnAdmission.positiveFamily A) (witnessBody A)

/-- The discarded witness extension at a profile. -/
noncomputable abbrev erased (x : (totalFunctor (ReturnAdmission.tail A)).Elements) :=
  (discard (𝟙 A)).f.app x ((witnessExtension A).app x PUnit.unit)

/-- The ordinary bind with the unit kernel at a profile. -/
noncomputable abbrev ordinaryAt (x : (totalFunctor (ReturnAdmission.tail A)).Elements) :=
  (bind A).app x PUnit.unit

private theorem family_cast_heq {D : Type u} [Category.{u} D] {F G : D ⥤ Type u}
    (same : F = G) (x : D) (v : F.obj x) : (eqToHom same).app x v ≍ v := by
  subst same
  rfl

private theorem pure_witness_heq (c : C) (e e' : A.obj c) (same : e = e') :
    (Behavior.pure (B := ReturnAdmission.totalFamily A)
      (c := (⟨c, ⟨Behavior.pure e, PUnit.unit⟩⟩ :
        (totalFunctor (ReturnAdmission.tail A)).Elements)) ⟨e, rfl⟩) ≍
    (Behavior.pure (B := ReturnAdmission.totalFamily A)
      (c := (⟨c, ⟨Behavior.pure e', PUnit.unit⟩⟩ :
        (totalFunctor (ReturnAdmission.tail A)).Elements)) ⟨e', rfl⟩) := by
  subst same
  rfl

private theorem current_of_witness (y : (totalFunctor (ReturnAdmission.tail A)).Elements)
    (v : (ReturnAdmission.totalFamily A).obj y) : y.2.1.app (𝟙 y.1) = {v.val} :=
  (congrArg (fun S : Behavior A y.1 => S.app (𝟙 y.1)) v.property).trans (Behavior.pure_current _)

set_option backward.isDefEq.respectTransparency false in
/-- At a generator of a profile, the chosen witness map holds every exact-return witness of
that profile at the current endpoint. -/
theorem chosen_current (y : (totalFunctor (ReturnAdmission.tail A)).Elements)
    (a : (MembershipTransport.generators (ReturnAdmission.tail A)).obj y)
    (v : (ReturnAdmission.totalFamily A).obj y) :
    v ∈ ((chosenMap (ReturnAdmission.positiveFamily A) (witnessBody A)).app y a).app (𝟙 y) := by
  let w : (witnesses (ReturnAdmission.tail A)).Elements := ⟨y.1, ⟨y.2, a⟩⟩
  let u := (eqToHom (congrArg (fun f => reindex f (ReturnAdmission.positiveMotive A).A)
    (bodyIndex_lift (ReturnAdmission.tail A) (ReturnAdmission.negative A)))).app w
      ((witnessBody A).app ((CategoryOfElements.map
        (bodyIndex (ReturnAdmission.tail A) (ReturnAdmission.negative A))).obj w) PUnit.unit)
  have index : ((CategoryOfElements.map
      (bodyIndex (ReturnAdmission.tail A) (ReturnAdmission.negative A))).obj w).2.1 = a.val :=
    congrArg (fun k => k.app y.1 w.2)
      (bodyIndex_argument (ReturnAdmission.tail A) (ReturnAdmission.negative A))
  have hu : u = Behavior.pure (B := ReturnAdmission.totalFamily A)
      (c := (⟨y.1, ⟨Behavior.pure a.val, PUnit.unit⟩⟩ :
        (totalFunctor (ReturnAdmission.tail A)).Elements)) ⟨a.val, rfl⟩ :=
    eq_of_heq ((family_cast_heq _ w _).trans (pure_witness_heq A y.1 _ _ index))
  change v ∈ ((ReturnAdmission.positiveTransport A).f.app
    ((CategoryOfElements.map (choose (ReturnAdmission.tail A))).obj w) u).app (𝟙 y)
  refine (ReturnAdmission.positiveTransport_mem A
    ((CategoryOfElements.map (choose (ReturnAdmission.tail A))).obj w) u v).mpr
      ⟨⟨a.val, rfl⟩, ?_, ?_⟩
  · rw [hu, Behavior.pure_current]
    exact Finset.mem_singleton_self _
  · have member := a.property
    change a.val ∈ y.2.1.app (𝟙 y.1) at member
    rw [current_of_witness A y v, Finset.mem_singleton] at member
    exact member

set_option backward.isDefEq.respectTransparency false in
/-- Every exact-return witness of the endpoint lies in the extension at that arrow. -/
theorem mem_witnessExtension {x y : (totalFunctor (ReturnAdmission.tail A)).Elements} (f : x ⟶ y)
    (v : (ReturnAdmission.totalFamily A).obj y) :
    v ∈ ((witnessExtension A).app x PUnit.unit).app f := by
  classical
  change v ∈ (((classify (evidence (ReturnAdmission.positiveFamily A)
    (witnessBody A))).app x PUnit.unit).join).app f
  rw [Behavior.mem_join, evidence_future]
  have member : v.val ∈ y.2.1.app (𝟙 y.1) := by
    rw [current_of_witness A y v]
    exact Finset.mem_singleton_self _
  exact ⟨_, Finset.mem_image.mpr ⟨⟨v.val, member⟩, Finset.mem_attach _ _, rfl⟩,
    chosen_current A y ⟨v.val, member⟩ v⟩

/-- The extension is inhabited at an arrow exactly where the endpoint profile returns. -/
theorem witnessExtension_nonempty_iff {x y : (totalFunctor (ReturnAdmission.tail A)).Elements}
    (f : x ⟶ y) :
    (((witnessExtension A).app x PUnit.unit).app f).Nonempty ↔ ∃ a, y.2.1 = Behavior.pure a := by
  constructor
  · rintro ⟨v, _⟩
    exact ⟨v.val, v.property⟩
  · rintro ⟨a, same⟩
    exact ⟨⟨a, same⟩, mem_witnessExtension A f ⟨a, same⟩⟩

/-- The discarded extension is inhabited at an arrow exactly where the restriction returns. -/
theorem erased_nonempty_iff (x : (totalFunctor (ReturnAdmission.tail A)).Elements)
    {e : ((Functor.const C).obj PUnit).Elements}
    (g : (CategoryOfElements.map (baseMap A)).obj x ⟶ e) :
    ((erased A x).app g).Nonempty ↔ ∃ a, x.2.1.restrict g.val = Behavior.pure a :=
  (erase_nonempty_iff (𝟙 A) (toUnit A) x _ g).trans (witnessExtension_nonempty_iff A _)

/-! ## The complete and the current equation -/

private theorem punit_finset_eq_iff (s t : Finset PUnit.{u + 1}) :
    s = t ↔ (s.Nonempty ↔ t.Nonempty) := by
  constructor
  · rintro rfl
    exact Iff.rfl
  · intro same
    ext b
    cases b
    constructor
    · intro hb
      obtain ⟨b', hb'⟩ := same.mp ⟨_, hb⟩
      cases b'
      exact hb'
    · intro hb
      obtain ⟨b', hb'⟩ := same.mpr ⟨_, hb⟩
      cases b'
      exact hb'

/-- At an arrow, the two sides agree exactly when the component is nonempty if and only if the
restriction is a return. -/
theorem component_eq_iff (x : (totalFunctor (ReturnAdmission.tail A)).Elements)
    {e : ((Functor.const C).obj PUnit).Elements}
    (g : (CategoryOfElements.map (baseMap A)).obj x ⟶ e) :
    (erased A x).app g = (ordinaryAt A x).app g ↔
      ((x.2.1.app g.val).Nonempty ↔ ∃ a, x.2.1.restrict g.val = Behavior.pure a) := by
  exact ((punit_finset_eq_iff _ _).trans
    (iff_congr (erased_nonempty_iff A x g) (bind_nonempty_iff A x g))).trans Iff.comm

/-- The complete-profile erasing equation holds exactly on thin profiles. -/
theorem erasing_equation_iff (x : (totalFunctor (ReturnAdmission.tail A)).Elements) :
    erased A x = ordinaryAt A x ↔ Thin x.2.1 := by
  rw [thin_iff_nonempty_iff_return]
  constructor
  · intro same d f
    let g : (CategoryOfElements.map (baseMap A)).obj x ⟶
        (⟨d, PUnit.unit⟩ : ((Functor.const C).obj PUnit).Elements) :=
      CategoryOfElements.homMk _ _ f rfl
    exact (component_eq_iff A x g).mp (congrArg (fun R => R.app g) same)
  · intro h
    apply Behavior.ext
    intro e g
    exact (component_eq_iff A x g).mpr (h e.1 g.val)

/-- The current equation holds exactly when the current component is empty or the profile returns. -/
theorem current_equation_iff (x : (totalFunctor (ReturnAdmission.tail A)).Elements) :
    (erased A x).app (𝟙 _) = (ordinaryAt A x).app (𝟙 _) ↔
      (x.2.1.app (𝟙 x.1) = ∅ ∨ ∃ a, x.2.1 = Behavior.pure a) := by
  refine (component_eq_iff A x (𝟙 _)).trans ?_
  change ((x.2.1.app (𝟙 x.1)).Nonempty ↔ ∃ a, x.2.1.restrict (𝟙 x.1) = Behavior.pure a) ↔ _
  rw [restrict_id]
  exact current_iff_empty_or_return _

/-- A delayed profile satisfies the current-component equation. -/
theorem current_equation_of_delayed (x : (totalFunctor (ReturnAdmission.tail A)).Elements)
    (empty : x.2.1.app (𝟙 x.1) = ∅) : (erased A x).app (𝟙 _) = (ordinaryAt A x).app (𝟙 _) :=
  (current_equation_iff A x).mpr (Or.inl empty)

/-! ## Pins -/

open RestrictedEvidence.Examples (World merging step)

/-- A profile of the full chart at a world. -/
def point {A : C ⥤ Type u} {c : C} (R : Behavior A c) :
    (totalFunctor (ReturnAdmission.tail A)).Elements :=
  ⟨c, ⟨R, PUnit.unit⟩⟩

/-- P1 satisfies the complete-profile equation. -/
theorem p1_equation : erased injection (point p1) = ordinaryAt injection (point p1) :=
  (erasing_equation_iff injection (point p1)).mpr p1_thin

/-- P3 satisfies the complete-profile equation with a delayed output. -/
theorem p3_equation : erased injection (point p3) = ordinaryAt injection (point p3) :=
  (erasing_equation_iff injection (point p3)).mpr p3_thin

/-- P2 fails at the current world. -/
theorem p2_current_fails :
    (erased injection (point p2)).app (𝟙 _) ≠
      (ordinaryAt injection (point p2)).app (𝟙 _) := by
  intro same
  rcases (current_equation_iff injection (point p2)).mp same with empty | ⟨a, hp⟩
  · have member : () ∈ p2.app (𝟙 (0 : World)) :=
      (CurrentGenerated.mem_union_iff _ _ _ _).mpr
        (Or.inl (by rw [p1, Behavior.pure_current]; exact Finset.mem_singleton_self _))
    change p2.app (𝟙 0) = ∅ at empty
    rw [empty] at member
    exact Finset.notMem_empty _ member
  · have hp' : p2 = Behavior.pure a := hp
    exact p2_not_thin (by rw [hp']; exact thin_pure a)

/-- The merge profile fails at the current world. -/
theorem merge_current_fails :
    (erased merging (point merge)).app (𝟙 _) ≠
      (ordinaryAt merging (point merge)).app (𝟙 _) := by
  intro same
  rcases (current_equation_iff merging (point merge)).mp same with
    empty | ⟨a, hp⟩
  · have member : false ∈ merge.app (𝟙 (0 : World)) :=
      (CurrentGenerated.mem_union_iff _ _ _ _).mpr
        (Or.inl (by rw [Behavior.pure_current]; exact Finset.mem_singleton_self _))
    change merge.app (𝟙 0) = ∅ at empty
    rw [empty] at member
    exact Finset.notMem_empty _ member
  · have hp' : merge = Behavior.pure a := hp
    exact merge_not_thin (by rw [hp']; exact thin_pure a)

/-- The merge profile agrees after the arrow. -/
theorem merge_step_agrees :
    (erased merging (point merge)).app
        (CategoryOfElements.homMk _
          (⟨1, PUnit.unit⟩ : ((Functor.const World).obj PUnit).Elements) step rfl) =
      (ordinaryAt merging (point merge)).app
        (CategoryOfElements.homMk _
          (⟨1, PUnit.unit⟩ : ((Functor.const World).obj PUnit).Elements) step rfl) := by
  refine (component_eq_iff merging _ _).mpr ?_
  change (merge.app step).Nonempty ↔
    ∃ a, merge.restrict step = Behavior.pure a
  constructor
  · intro _
    exact ⟨(), merge_step⟩
  · rintro ⟨a, h⟩
    refine ⟨a, ?_⟩
    rw [← restrict_current, h, Behavior.pure_current]
    exact Finset.mem_singleton_self _

/-- The Boolean pair is not thin. -/
theorem pair_not_thin (c : C) : ¬ Thin (UnrestrictedAssociativity.pair c) := by
  intro thin
  have current : (⟨false⟩ : ULift.{u} Bool) = ⟨true⟩ :=
    Finset.card_le_one.mp (thin _ (𝟙 c)) _
      (by rw [UnrestrictedAssociativity.pair_current]
          exact Finset.mem_insert_self (⟨false⟩ : ULift.{u} Bool) {⟨true⟩}) _
      (by rw [UnrestrictedAssociativity.pair_current]
          exact Finset.mem_insert_of_mem (s := ({⟨true⟩} : Finset (ULift.{u} Bool)))
            (a := (⟨true⟩ : ULift.{u} Bool)) (b := ⟨false⟩) (Finset.mem_singleton_self _))
  exact Bool.noConfusion (congrArg ULift.down current)

/-- The Boolean pair fails the complete-profile equation at every world. -/
theorem pair_equation_fails (c : C) :
    erased UnrestrictedAssociativity.Values (point (UnrestrictedAssociativity.pair c)) ≠
      ordinaryAt UnrestrictedAssociativity.Values (point (UnrestrictedAssociativity.pair c)) :=
  fun same => pair_not_thin c ((erasing_equation_iff _ _).mp same)

end MinervaOrder.FutureEvidence.ErasingEquation

/-- info: 'MinervaOrder.FutureEvidence.ErasingEquation.baseMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ErasingEquation.baseMap

/-- info: 'MinervaOrder.FutureEvidence.ErasingEquation.eraseValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ErasingEquation.eraseValue

/-- info: 'MinervaOrder.FutureEvidence.ErasingEquation.erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ErasingEquation.erase

/-- info: 'MinervaOrder.FutureEvidence.ErasingEquation.mem_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ErasingEquation.mem_erase

/-- info: 'MinervaOrder.FutureEvidence.ErasingEquation.erase_nonempty_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ErasingEquation.erase_nonempty_iff

/-- info: 'MinervaOrder.FutureEvidence.ErasingEquation.toUnit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ErasingEquation.toUnit

/-- info: 'MinervaOrder.FutureEvidence.ErasingEquation.discard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ErasingEquation.discard

/-- info: 'MinervaOrder.FutureEvidence.ErasingEquation.valueErasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ErasingEquation.valueErasure

/-- info: 'MinervaOrder.FutureEvidence.ErasingEquation.unitMotive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ErasingEquation.unitMotive

/-- info: 'MinervaOrder.FutureEvidence.ErasingEquation.unitKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ErasingEquation.unitKernel

/-- info: 'MinervaOrder.FutureEvidence.ErasingEquation.bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ErasingEquation.bind

/-- info: 'MinervaOrder.FutureEvidence.ErasingEquation.bind_nonempty_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ErasingEquation.bind_nonempty_iff

/-- info: 'MinervaOrder.FutureEvidence.ErasingEquation.seed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ErasingEquation.seed

/-- info: 'MinervaOrder.FutureEvidence.ErasingEquation.witnessBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ErasingEquation.witnessBody

/-- info: 'MinervaOrder.FutureEvidence.ErasingEquation.witnessExtension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ErasingEquation.witnessExtension

/-- info: 'MinervaOrder.FutureEvidence.ErasingEquation.erased' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ErasingEquation.erased

/-- info: 'MinervaOrder.FutureEvidence.ErasingEquation.ordinaryAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ErasingEquation.ordinaryAt

/-- info: 'MinervaOrder.FutureEvidence.ErasingEquation.chosen_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ErasingEquation.chosen_current

/-- info: 'MinervaOrder.FutureEvidence.ErasingEquation.mem_witnessExtension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ErasingEquation.mem_witnessExtension

/-- info: 'MinervaOrder.FutureEvidence.ErasingEquation.witnessExtension_nonempty_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ErasingEquation.witnessExtension_nonempty_iff

/-- info: 'MinervaOrder.FutureEvidence.ErasingEquation.erased_nonempty_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ErasingEquation.erased_nonempty_iff

/-- info: 'MinervaOrder.FutureEvidence.ErasingEquation.component_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ErasingEquation.component_eq_iff

/-- info: 'MinervaOrder.FutureEvidence.ErasingEquation.erasing_equation_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ErasingEquation.erasing_equation_iff

/-- info: 'MinervaOrder.FutureEvidence.ErasingEquation.current_equation_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ErasingEquation.current_equation_iff

/-- info: 'MinervaOrder.FutureEvidence.ErasingEquation.current_equation_of_delayed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ErasingEquation.current_equation_of_delayed

/-- info: 'MinervaOrder.FutureEvidence.ErasingEquation.point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ErasingEquation.point

/-- info: 'MinervaOrder.FutureEvidence.ErasingEquation.p1_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ErasingEquation.p1_equation

/-- info: 'MinervaOrder.FutureEvidence.ErasingEquation.p3_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ErasingEquation.p3_equation

/-- info: 'MinervaOrder.FutureEvidence.ErasingEquation.p2_current_fails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ErasingEquation.p2_current_fails

/-- info: 'MinervaOrder.FutureEvidence.ErasingEquation.merge_current_fails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ErasingEquation.merge_current_fails

/-- info: 'MinervaOrder.FutureEvidence.ErasingEquation.merge_step_agrees' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ErasingEquation.merge_step_agrees

/-- info: 'MinervaOrder.FutureEvidence.ErasingEquation.pair_not_thin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ErasingEquation.pair_not_thin

/-- info: 'MinervaOrder.FutureEvidence.ErasingEquation.pair_equation_fails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ErasingEquation.pair_equation_fails
