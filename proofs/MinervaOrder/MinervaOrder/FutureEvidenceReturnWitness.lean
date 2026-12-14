import MinervaOrder.FutureEvidenceTransportChoice
import MinervaOrder.FutureEvidenceTransportObstruction
import MinervaOrder.FutureEvidenceReturnPositive

/-!
# The return-witness boundary of dependent extension

This module works in the one-world Boolean model of
`FutureEvidenceTransportChoice.lean`. The world category is `Discrete PUnit`
and the value diagram is the constant `Bool`. A profile is a complete future
behavior. The two-valued profile offers both Booleans.

The return-witness family sends a profile to the values it certainly returns.
Its fiber is a singleton at a returning profile and empty at the two-valued
profile. Five pins follow.

First, the free algebra on the return-witness family has one element at the
two-valued profile. Erasing any candidate dependent extension there therefore
gives bottom, while ordinary sequencing of the unit kernel returns the profile
itself. This is the semantic content of the failed typed associativity
instance: the left side is forced to bottom for every candidate dependent
extension, and the right side is the two-valued profile.

Second, the forgetful functor from decorated tails to ordinary displays is not
full. The identity of the shared Boolean display does not lift to a tail map in
either direction. The constant-true section of the strict-false display is not a
tail map out of the unit tail, so terms are not the sections of the display.

Third, a lawful positive dictionary exists on the free algebra of the
return-witness family over the unit tail. Its erasure square nevertheless
fails. Transport then erase gives bottom, and erase then compare gives the
returned singleton.

Fourth, the return-witness family itself carries no forward value comparison.
At the strict inclusion the smaller endpoint holds the true witness and the
larger endpoint holds none, so a comparison there is a map into an empty fiber.
The same empty fiber refuses every witness rule across that inclusion, lawful
or not, and therefore the generator equation of the dictionary.

Fifth, the dictionary carrier is free on no family that carries a forward value
comparison. This pin counts instead. Free fibers over one world hold one
element exactly when their generators vanish. The dictionary carrier holds one
element above the strict inclusion and at least two below it, because bottom
and the witnessed singleton differ there. A candidate family with the same
fibers therefore has empty generators above and inhabited generators below, and
its comparison at the strict inclusion is again a map into an empty fiber. Both
fibers of the carrier are inhabited, so this refusal does not rest on an empty
type.

These are semantic pins. The syntactic half needs a source syntax that the
challenge defers. The five refusals are read at the unit tail over two values,
not at arbitrary tails, value types, or world categories.
-/

namespace MinervaOrder.FutureEvidence.ReturnWitness

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement DependentExtension
open MinervaOrder.FutureEvidence.TransportChoice
  (World Values Tail identityTail strictTail full full_current singleton_ne_full)

private theorem elements_eq {D : World ⥤ Type} {x y : D.Elements} (f : x ⟶ y) : x = y := by
  rcases x with ⟨c, a⟩
  rcases y with ⟨d, b⟩
  have same : c = d := IsDiscrete.eq_of_hom f.val
  subst d
  have arrow : f.val = 𝟙 c := Subsingleton.elim _ _
  have values : a = b := by simpa only [arrow, D.map_id_apply] using f.property
  subst b
  rfl

private theorem elements_endomorphism {D : World ⥤ Type} {x : D.Elements} (f : x ⟶ x) :
    f = 𝟙 x := CategoryOfElements.ext _ _ _ (Subsingleton.elim _ _)

/-! ## The return-witness family -/

abbrev Ret : (FutureEvidence.diagram Values).Elements ⥤ Type :=
  ReturnAdmission.family Values

/-- The single world of the countermodel. -/
def point : World := ⟨PUnit.unit⟩

/-- The profile that offers both Boolean values. -/
noncomputable def pair : Behavior Values point := full point

/-- The profile context element at the two-valued profile. -/
noncomputable def pairPoint : (FutureEvidence.diagram Values).Elements := ⟨point, pair⟩

/-- The two-valued profile offers both values now. -/
theorem pair_current : pair.app (𝟙 point) = ({false, true} : Finset Bool) := full_current point

/-- No returning profile is the two-valued profile. -/
theorem pure_ne_pair (a : Bool) : Behavior.pure (B := Values) (c := point) a ≠ pair :=
  singleton_ne_full point a

/-- The return-witness fiber is empty at the two-valued profile. -/
theorem ret_pair_empty : IsEmpty (Ret.obj pairPoint) :=
  ⟨fun w => pure_ne_pair w.val w.property.symm⟩

/-- Every profile reachable from the two-valued profile also has an empty fiber. -/
theorem ret_empty_from_pair (d : (FutureEvidence.diagram Values).Elements)
    (f : pairPoint ⟶ d) : IsEmpty (Ret.obj d) := by
  have same : pairPoint = d := elements_eq f
  subst same
  exact ret_pair_empty

/-- The free algebra on the return-witness family has one element at the two-valued profile. -/
theorem free_ret_pair_subsingleton :
    Subsingleton ((monad.free.obj Ret).A.obj pairPoint) :=
  Algebra.free_empty_subsingleton Ret pairPoint ret_empty_from_pair

/-! ## The erasure no-go -/

/-- Erasure keeps the witnessed value and discards its identity proof. -/
def retProjection : Ret ⟶ Tail where
  app _ := ↾fun w => w.val
  naturality _ _ _ := rfl

/-- The free image of erasure is an actual algebra morphism. -/
noncomputable def erasure : monad.free.obj Ret ⟶ monad.free.obj Tail :=
  monad.free.map retProjection

/-- The two-valued profile, read in the erased Boolean tail over the same element. -/
noncomputable def pairTail : Behavior Tail pairPoint :=
  FreeTransport.generated ({false, true} : Finset Bool)

/-- The erased two-valued profile offers both values now. -/
theorem pairTail_current : pairTail.app (𝟙 pairPoint) = ({false, true} : Finset Bool) :=
  FreeTransport.generated_current _

/-- Erasing any candidate dependent extension at the two-valued profile gives bottom. -/
theorem erasure_of_any_extension_at_pair
    (K : ∀ z : (FutureEvidence.diagram Values).Elements, (monad.free.obj Ret).A.obj z) :
    erasure.f.app pairPoint (K pairPoint) = Behavior.empty := by
  letI := free_ret_pair_subsingleton
  rw [Subsingleton.elim (K pairPoint) (Algebra.bottom (monad.free.obj Ret) pairPoint),
    Algebra.hom_bottom erasure pairPoint]
  exact Algebra.free_bottom Tail pairPoint

/-- Ordinary sequencing of the unit kernel returns the two-valued profile itself. -/
theorem ordinary_bind_at_pair : (Safety.kleisli (unit Values)).app point pair = pair := by
  rw [Safety.kleisli_apply]
  exact join_map_unit pair

/-- No candidate dependent extension erases to the two-valued profile. -/
theorem return_witness_no_go
    (K : ∀ z : (FutureEvidence.diagram Values).Elements, (monad.free.obj Ret).A.obj z) :
    erasure.f.app pairPoint (K pairPoint) ≠ pairTail := by
  intro same
  have current := congrArg (fun R : Behavior Tail pairPoint => R.app (𝟙 pairPoint)) same
  rw [erasure_of_any_extension_at_pair K, pairTail_current] at current
  change (∅ : Finset Bool) = ({false, true} : Finset Bool) at current
  have member : (false : Bool) ∈ ({false, true} : Finset Bool) := Finset.mem_insert_self _ _
  rw [← current] at member
  exact absurd member (Finset.notMem_empty false)

/-! ## The display is not full -/

/-- The preservation square of a tail map, read at one inclusion and one tail value. -/
theorem negativeMap_apply {Θ Ψ : (FutureEvidence.diagram Values).Elements ⥤ Type}
    {N : NegativeTail Θ} {M : NegativeTail Ψ} (h : NegativeMap N M)
    (x : (Refinement.diagram Values).Elements) (δ : Θ.obj ⟨x.1, x.2.upper⟩) :
    M.restriction.app x (h.map.app ⟨x.1, x.2.upper⟩ δ) =
      h.map.app ⟨x.1, x.2.lower⟩ (N.restriction.app x δ) :=
  congrArg (fun α => α.app x δ) h.preserves

/-- The two-valued profile contains the true value. -/
theorem true_member_pair : (true : Bool) ∈ pair.app (𝟙 point) := by
  rw [pair_current]
  exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

/-- The strict inclusion of the returning singleton into the two-valued profile. -/
noncomputable def strictStep : (Refinement.diagram Values).Elements :=
  ⟨point, ⟨Behavior.pure true, pair, singleton_included pair true true_member_pair⟩⟩

/-- The identity tail keeps the true value across the strict inclusion. -/
theorem identity_restriction_true :
    identityTail.restriction.app strictStep true = true := rfl

/-- The strict tail lowers the true value to false across the strict inclusion. -/
theorem strict_restriction_true :
    strictTail.restriction.app strictStep true = false := by
  classical
  change (if Behavior.pure (B := Values) (c := point) true = pair
    then (true : Bool) else false) = false
  simp only [pure_ne_pair, if_false]

/-- The shared display identity is not a strict-to-identity tail map. -/
theorem identity_not_negativeMap :
    ¬ ∃ h : NegativeMap strictTail identityTail, h.map = 𝟙 TransportChoice.Tail := by
  rintro ⟨h, hmap⟩
  have square := negativeMap_apply h strictStep true
  rw [hmap] at square
  simp only [NatTrans.id_app, types_id_apply] at square
  rw [identity_restriction_true, strict_restriction_true] at square
  exact Bool.noConfusion square

/-- The shared display identity is not an identity-to-strict tail map either. -/
theorem identity_not_negativeMap_reverse :
    ¬ ∃ h : NegativeMap identityTail strictTail, h.map = 𝟙 TransportChoice.Tail := by
  rintro ⟨h, hmap⟩
  have square := negativeMap_apply h strictStep true
  rw [hmap] at square
  simp only [NatTrans.id_app, types_id_apply] at square
  rw [identity_restriction_true, strict_restriction_true] at square
  exact Bool.noConfusion square

/-- The unit tail over the same profile context. -/
abbrev UnitTail : (FutureEvidence.diagram Values).Elements ⥤ Type :=
  CategoryOfElements.π (FutureEvidence.diagram Values) ⋙ (Functor.const World).obj PUnit

/-- The unit tail has identity restrictions. -/
def unitTail : NegativeTail UnitTail := NegativeTail.constant ((Functor.const World).obj PUnit)

/-- The constant-true section of the ordinary Boolean display. -/
def constantTrue : UnitTail ⟶ Tail where
  app _ := ↾fun _ => true
  naturality _ _ _ := rfl

/-- The constant-true display section is not a tail map into the strict tail. -/
theorem constant_true_not_section :
    ¬ ∃ h : NegativeMap unitTail strictTail, h.map = constantTrue := by
  rintro ⟨h, hmap⟩
  have square := negativeMap_apply h strictStep PUnit.unit
  rw [hmap] at square
  change strictTail.restriction.app strictStep true = true at square
  rw [strict_restriction_true] at square
  exact Bool.noConfusion square.symm

/-! ## A lawful positive dictionary whose erasure square fails -/

/-- The return-witness family read in the unit-tail total context. -/
abbrev RetTotal : (totalFunctor UnitTail).Elements ⥤ Type :=
  RestrictedEvidence.reindex (totalProjection UnitTail) Ret

/-- The positive motive is the free algebra on the return-witness family. -/
noncomputable abbrev motive : Algebra (totalFunctor UnitTail).Elements := monad.free.obj RetTotal

/-- Generators at the smaller endpoint of an inclusion. -/
abbrev Dsmall : (tailContext UnitTail).Elements ⥤ Type :=
  CategoryOfElements.map (smallerTail UnitTail unitTail) ⋙ RetTotal

/-- Generators at the larger endpoint of an inclusion. -/
abbrev Dlarge : (tailContext UnitTail).Elements ⥤ Type :=
  CategoryOfElements.map (largerTail UnitTail) ⋙ RetTotal

/-- The smaller endpoint carries the witnesses of the lower profile. -/
theorem lower_generators (x : (tailContext UnitTail).Elements) :
    Dsmall.obj x = { a : Bool // x.2.1.lower = Behavior.pure a } := rfl

/-- The larger endpoint carries the witnesses of the upper profile. -/
theorem upper_generators (x : (tailContext UnitTail).Elements) :
    Dlarge.obj x = { a : Bool // x.2.1.upper = Behavior.pure a } := rfl

/-- Behaviors over one world are settled by their current component. -/
private theorem behavior_ext {D : World ⥤ Type} {B : D.Elements ⥤ Type} {e : D.Elements}
    {R S : Behavior B e} (same : R.app (𝟙 e) = S.app (𝟙 e)) : R = S := by
  apply Behavior.ext
  intro d f
  have h := elements_eq f
  subst h
  rw [elements_endomorphism f]
  exact same

noncomputable abbrev witnessTransfer : Dsmall ⟶ FutureEvidence.diagram Dlarge :=
  ReturnAdmission.witnessTransfer Values

/-- The free extension of the witness rule is an actual positive transport. -/
noncomputable def retTransport : PositiveTransport UnitTail unitTail motive :=
  ((Algebra.freeReindex (smallerTail UnitTail unitTail)).app RetTotal).hom ≫
    (Algebra.homEquiv Dsmall (monad.free.obj Dlarge)).symm witnessTransfer ≫
      ((Algebra.freeReindex (largerTail UnitTail)).app RetTotal).inv

/-- The transport is the ordinary Kleisli extension between the comparison isomorphisms. -/
theorem retTransport_apply (x : (tailContext UnitTail).Elements)
    (v : motive.A.obj ((CategoryOfElements.map (smallerTail UnitTail unitTail)).obj x)) :
    retTransport.f.app x v =
      (((v.precompose (CategoryOfElements.map (smallerTail UnitTail unitTail))).map
        witnessTransfer).join).extendContext (largerTail UnitTail) := by
  change (((Algebra.homEquiv Dsmall (monad.free.obj Dlarge)).symm witnessTransfer).f.app x
    (v.precompose (CategoryOfElements.map (smallerTail UnitTail unitTail)))).extendContext
      (largerTail UnitTail) = _
  rw [Algebra.homEquiv_symm_apply]
  rfl

/-- Reading the transport back in the inclusion context removes the comparison. -/
theorem retTransport_precompose (x : (tailContext UnitTail).Elements)
    (v : motive.A.obj ((CategoryOfElements.map (smallerTail UnitTail unitTail)).obj x)) :
    (retTransport.f.app x v).precompose (CategoryOfElements.map (largerTail UnitTail)) =
      ((v.precompose (CategoryOfElements.map (smallerTail UnitTail unitTail))).map
        witnessTransfer).join := by
  rw [retTransport_apply]
  exact Behavior.precompose_extendContext _ _

open scoped Classical in
/-- The witness rule, written as a case split on the upper profile. -/
theorem witnessTransfer_app (x : (tailContext UnitTail).Elements) (w : Dsmall.obj x) :
    witnessTransfer.app x w =
      if h : x.2.1.upper = Behavior.pure w.val
        then Behavior.pure (B := Dlarge) (c := x) ⟨w.val, h⟩ else Behavior.empty := by
  classical
  apply behavior_ext
  apply Finset.ext
  intro b
  change b ∈ (ReturnAdmission.transferProfile Values x w).app (𝟙 x) ↔ _
  erw [ReturnAdmission.mem_transferProfile, Values.map_id_apply]
  by_cases h : x.2.1.upper = Behavior.pure w.val
  · rw [dif_pos h, Behavior.pure_current, Finset.mem_singleton]
    exact ⟨fun same => Subtype.ext same, fun same => congrArg Subtype.val same⟩
  · rw [dif_neg h]
    constructor
    · intro same
      exact (h (b.property.trans (congrArg Behavior.pure same))).elim
    · exact fun member => (Finset.notMem_empty _ member).elim

open scoped Classical in
/-- The current component of the witness rule is a singleton or empty. -/
theorem witnessTransfer_current (x : (tailContext UnitTail).Elements) (w : Dsmall.obj x) :
    (witnessTransfer.app x w).app (𝟙 x) =
      if h : x.2.1.upper = Behavior.pure w.val
        then {(⟨w.val, h⟩ : Dlarge.obj x)} else ∅ := by
  classical
  rw [witnessTransfer_app]
  by_cases h : x.2.1.upper = Behavior.pure w.val
  · rw [dif_pos h, dif_pos h]
    change ({RetTotal.map ((CategoryOfElements.map (largerTail UnitTail)).map (𝟙 x))
      (⟨w.val, h⟩ : Dlarge.obj x)} : Finset (Dlarge.obj x)) = {⟨w.val, h⟩}
    rw [CategoryTheory.Functor.map_id]
    rfl
  · rw [dif_neg h, dif_neg h]
    rfl

/-- The transport keeps exactly the witnesses that the larger profile still returns. -/
theorem retTransport_mem (x : (tailContext UnitTail).Elements)
    (v : motive.A.obj ((CategoryOfElements.map (smallerTail UnitTail unitTail)).obj x))
    (b : Dlarge.obj x) :
    b ∈ (retTransport.f.app x v).app
        (𝟙 ((CategoryOfElements.map (largerTail UnitTail)).obj x)) ↔
      ∃ w ∈ v.app (𝟙 ((CategoryOfElements.map (smallerTail UnitTail unitTail)).obj x)),
        (w : Dsmall.obj x).val = b.val := by
  classical
  have step : (retTransport.f.app x v).app
      (𝟙 ((CategoryOfElements.map (largerTail UnitTail)).obj x)) =
      (((v.precompose (CategoryOfElements.map (smallerTail UnitTail unitTail))).map
        witnessTransfer).join).app (𝟙 x) := by
    rw [← retTransport_precompose]
    change _ = (retTransport.f.app x v).app
      ((CategoryOfElements.map (largerTail UnitTail)).map (𝟙 x))
    rw [CategoryTheory.Functor.map_id]
  have expand : (((v.precompose (CategoryOfElements.map (smallerTail UnitTail unitTail))).map
      witnessTransfer).join).app (𝟙 x) =
      (v.app (𝟙 ((CategoryOfElements.map (smallerTail UnitTail unitTail)).obj x))).biUnion
        (fun w => (witnessTransfer.app x w).app (𝟙 x)) := by
    simp [Behavior.join, Behavior.map, Behavior.precompose, Finset.image_biUnion,
      CategoryTheory.Functor.map_id]
    rfl
  rw [step, expand]
  constructor
  · intro member
    obtain ⟨w, hw, hb⟩ := Finset.mem_biUnion.mp member
    refine ⟨w, hw, ?_⟩
    rw [witnessTransfer_current] at hb
    by_cases h : x.2.1.upper = Behavior.pure w.val
    · rw [dif_pos h] at hb
      exact (congrArg Subtype.val (Finset.eq_of_mem_singleton hb)).symm
    · rw [dif_neg h] at hb
      exact absurd hb (Finset.notMem_empty _)
  · rintro ⟨w, hw, hb⟩
    refine Finset.mem_biUnion.mpr ⟨w, hw, ?_⟩
    have h : x.2.1.upper = Behavior.pure w.val := by
      rw [hb]
      exact b.property
    rw [witnessTransfer_current, dif_pos h]
    have same : b = (⟨w.val, h⟩ : Dlarge.obj x) := Subtype.ext hb.symm
    rw [same]
    exact Finset.mem_singleton_self _

/-- The transport is the identity at equal profiles. -/
theorem retTransport_identity_apply (x : (totalFunctor UnitTail).Elements)
    (v : motive.A.obj ((CategoryOfElements.map
      (diagonalTail UnitTail ≫ smallerTail UnitTail unitTail)).obj x)) :
    retTransport.f.app ((CategoryOfElements.map (diagonalTail UnitTail)).obj x) v ≍ v := by
  apply heq_of_eq
  apply behavior_ext
  apply Finset.ext
  intro b
  constructor
  · intro member
    obtain ⟨w, hw, hb⟩ :=
      (retTransport_mem ((CategoryOfElements.map (diagonalTail UnitTail)).obj x) v b).mp member
    have same : w = b := Subtype.ext hb
    exact same ▸ hw
  · intro member
    exact (retTransport_mem ((CategoryOfElements.map (diagonalTail UnitTail)).obj x) v b).mpr
      ⟨b, member, rfl⟩

/-- Index changes between equal reindexed algebras act as the identity. -/
private theorem algebraEqToHom_heq
    {X Y : Algebra (chainTailContext UnitTail).Elements} (h : X = Y)
    (x : (chainTailContext UnitTail).Elements) (v : X.A.obj x) :
    (eqToHom h : X ⟶ Y).f.app x v ≍ v := by
  subst h
  rfl

/-- Composites through the middle profile agree with the direct transport. -/
theorem retTransport_composition_apply (x : (chainTailContext UnitTail).Elements)
    (v : motive.A.obj ((CategoryOfElements.map
      (firstTail UnitTail unitTail ≫ smallerTail UnitTail unitTail)).obj x)) :
    retTransport.f.app ((CategoryOfElements.map (lastTail UnitTail)).obj x)
        (retTransport.f.app ((CategoryOfElements.map (firstTail UnitTail unitTail)).obj x) v) =
      retTransport.f.app ((CategoryOfElements.map (compositeTail UnitTail)).obj x)
        ((eqToHom (congrArg (fun f => (Algebra.reindex f).obj motive)
          (chainTail_lower UnitTail unitTail))).f.app x v) := by
  have cast_id : (eqToHom (congrArg (fun f => (Algebra.reindex f).obj motive)
      (chainTail_lower UnitTail unitTail))).f.app x v = v :=
    eq_of_heq (algebraEqToHom_heq (congrArg (fun f => (Algebra.reindex f).obj motive)
      (chainTail_lower UnitTail unitTail)) x v)
  rw [cast_id]
  apply behavior_ext
  apply Finset.ext
  intro b
  constructor
  · intro member
    obtain ⟨w', hw', hb⟩ :=
      (retTransport_mem ((CategoryOfElements.map (lastTail UnitTail)).obj x) _ b).mp member
    obtain ⟨w, hw, step⟩ :=
      (retTransport_mem ((CategoryOfElements.map (firstTail UnitTail unitTail)).obj x) v w').mp hw'
    exact (retTransport_mem ((CategoryOfElements.map (compositeTail UnitTail)).obj x) v b).mpr
      ⟨w, hw, step.trans hb⟩
  · intro member
    obtain ⟨w, hw, hb⟩ :=
      (retTransport_mem ((CategoryOfElements.map (compositeTail UnitTail)).obj x) v b).mp member
    have hlast : x.2.1.last = Behavior.pure (B := Values) (c := x.1) w.val := by
      rw [hb]
      exact b.property
    have hmid : x.2.1.middle = Behavior.pure (B := Values) (c := x.1) w.val :=
      Behavior.Included.antisymm (hlast ▸ x.2.1.lastIncluded)
        (w.property ▸ x.2.1.firstIncluded)
    refine (retTransport_mem ((CategoryOfElements.map (lastTail UnitTail)).obj x) _ b).mpr
      ⟨⟨w.val, hmid⟩, ?_, hb⟩
    exact (retTransport_mem ((CategoryOfElements.map (firstTail UnitTail unitTail)).obj x) v
      ⟨w.val, hmid⟩).mpr ⟨w, hw, rfl⟩

/-- The witness rule is a lawful positive family on the free algebra of the witness family. -/
noncomputable def retFamily : PositiveFamily unitTail motive where
  transport := retTransport
  identity := (PositiveTransport.identity_apply_iff retTransport).mpr retTransport_identity_apply
  composition :=
    (PositiveTransport.composition_apply_iff retTransport).mpr retTransport_composition_apply

theorem retFamily_eq_generic : retFamily = ReturnAdmission.positiveFamily Values := rfl

/-- The ordinary base context of the one-world model. -/
abbrev Base : World ⥤ Type := (Functor.const World).obj PUnit

/-- The ordinary Boolean result values over the base context. -/
abbrev Booleans : Base.Elements ⥤ Type := (Functor.const Base.Elements).obj Bool

/-- Erasure of the witness family into the constant Boolean values. -/
def retValue : RetTotal ⟶ CategoryOfElements.map (baseProjection UnitTail) ⋙ Booleans where
  app _ := ↾fun w => w.val
  naturality _ _ _ := rfl

/-- The free image of erasure, read into the constant free Boolean algebra. -/
noncomputable def erasureMap : motive ⟶ constantMotive UnitTail (monad.free.obj Booleans) :=
  monad.free.map retValue ≫ ((Algebra.freeReindex (baseProjection UnitTail)).app Booleans).inv

/-- The strict inclusion, read in the unit-tail inclusion context. -/
noncomputable def strictTailPoint : (tailContext UnitTail).Elements :=
  ⟨point, ⟨⟨Behavior.pure true, pair, singleton_included pair true true_member_pair⟩, PUnit.unit⟩⟩

/-- The witness that the returning singleton returns the true value. -/
noncomputable def trueWitness :
    RetTotal.obj ((CategoryOfElements.map (smallerTail UnitTail unitTail)).obj strictTailPoint) :=
  ⟨true, rfl⟩

/-- The witnessed singleton in the free algebra at the returning profile. -/
noncomputable def witnessedSingleton :
    motive.A.obj ((CategoryOfElements.map (smallerTail UnitTail unitTail)).obj strictTailPoint) :=
  Behavior.pure (B := RetTotal) trueWitness

/-- Transporting the witnessed singleton to the two-valued profile gives bottom. -/
theorem transport_witnessed_singleton :
    retFamily.transport.f.app strictTailPoint witnessedSingleton = Behavior.empty := by
  apply behavior_ext
  apply Finset.ext
  intro b
  exact absurd b.property.symm (pure_ne_pair b.val)

/-- Erasing the witnessed singleton first gives the returned singleton. -/
theorem erasure_witnessed_singleton :
    erasureMap.f.app ((CategoryOfElements.map (smallerTail UnitTail unitTail)).obj strictTailPoint)
      witnessedSingleton = Behavior.pure (B := Booleans) true := by
  have image : Behavior.pure (B := CategoryOfElements.map (baseProjection UnitTail) ⋙ Booleans)
      (retValue.app _ trueWitness) = witnessedSingleton.map retValue :=
    congrArg (fun α => α.app _ trueWitness) (unit_natural retValue)
  change (witnessedSingleton.map retValue).extendContext (baseProjection UnitTail) = _
  rw [← image]
  exact Behavior.extendContext_pure _ _ _

/-- Context extension keeps the empty behavior empty. -/
private theorem extendContext_empty {B : Base.Elements ⥤ Type}
    (x : (totalFunctor UnitTail).Elements) :
    (Behavior.empty (B := CategoryOfElements.map (baseProjection UnitTail) ⋙ B)
      (c := x)).extendContext (baseProjection UnitTail) = Behavior.empty := by
  classical
  apply Behavior.ext
  intro d f
  exact Finset.image_empty _

/-- The constant free Boolean algebra has the empty behavior as its bottom. -/
theorem constant_bottom (x : (totalFunctor UnitTail).Elements) :
    Algebra.bottom (constantMotive UnitTail (monad.free.obj Booleans)) x = Behavior.empty := by
  have step : Algebra.bottom (constantMotive UnitTail (monad.free.obj Booleans)) x =
      (monad.free.obj Booleans).a.app ((CategoryOfElements.map (baseProjection UnitTail)).obj x)
        ((Behavior.empty
          (B := CategoryOfElements.map (baseProjection UnitTail) ⋙ FutureEvidence.diagram Booleans)
          (c := x)).extendContext (baseProjection UnitTail)) :=
    Algebra.reindex_action (baseProjection UnitTail) (monad.free.obj Booleans) x Behavior.empty
  rw [step, extendContext_empty]
  exact Behavior.ext (fun d f => rfl)

/-- Erasure is not a positive map, so the signed erasure square fails. -/
theorem erasure_not_positiveMap :
    ¬ ∃ h : PositiveMap retFamily (PositiveFamily.constant unitTail (monad.free.obj Booleans)),
      h.map = erasureMap := by
  rintro ⟨h, hmap⟩
  have square := h.preserves_apply strictTailPoint witnessedSingleton
  rw [hmap] at square
  have const_id : ∀ (y : (tailContext UnitTail).Elements)
      (u : (monad.free.obj Booleans).A.obj ⟨y.1, PUnit.unit⟩),
      (PositiveFamily.constant unitTail (monad.free.obj Booleans)).transport.f.app y u = u :=
    fun _ _ => rfl
  rw [const_id] at square
  rw [transport_witnessed_singleton] at square
  have bot : erasureMap.f.app
      ((CategoryOfElements.map (largerTail UnitTail)).obj strictTailPoint) Behavior.empty =
      Behavior.empty := by
    have step := Algebra.hom_bottom erasureMap
      ((CategoryOfElements.map (largerTail UnitTail)).obj strictTailPoint)
    rw [Algebra.free_bottom] at step
    rw [step]
    exact constant_bottom _
  rw [bot, erasure_witnessed_singleton] at square
  exact Safety.empty_ne_pure (D := Booleans) true square.symm

/-! ## The witness family carries no positive decoration -/

/-- No forward value comparison exists for the return-witness family. -/
theorem ret_no_positiveValueTransport :
    IsEmpty (PositiveValueTransport unitTail RetTotal) :=
  ⟨fun ρ => ret_pair_empty.elim (ρ.app strictTailPoint trueWitness)⟩

/-- The return-witness family is a positive value family for no transport data. -/
theorem ret_not_positiveValueFamily :
    IsEmpty (PositiveValueFamily unitTail RetTotal) :=
  ⟨fun F => ret_no_positiveValueTransport.elim F.transport⟩

/-- No rule on witnesses crosses the strict inclusion, lawful or not. -/
theorem no_witness_rule :
    IsEmpty (∀ x : (tailContext UnitTail).Elements,
      RetTotal.obj ((CategoryOfElements.map (smallerTail UnitTail unitTail)).obj x) →
        RetTotal.obj ((CategoryOfElements.map (largerTail UnitTail)).obj x)) :=
  ⟨fun κ => ret_pair_empty.elim (κ strictTailPoint trueWitness)⟩

/-- No rule on witnesses sends every generator of the dictionary to a generator. -/
theorem retFamily_no_generator_rule :
    ¬ ∃ κ : ∀ x : (tailContext UnitTail).Elements,
        RetTotal.obj ((CategoryOfElements.map (smallerTail UnitTail unitTail)).obj x) →
          RetTotal.obj ((CategoryOfElements.map (largerTail UnitTail)).obj x),
      ∀ (x : (tailContext UnitTail).Elements)
        (a : RetTotal.obj ((CategoryOfElements.map (smallerTail UnitTail unitTail)).obj x)),
        retFamily.transport.f.app x (Behavior.pure (B := RetTotal) a) =
          Behavior.pure (B := RetTotal) (κ x a) := by
  rintro ⟨κ, law⟩
  have step := (law strictTailPoint trueWitness).symm.trans transport_witnessed_singleton
  exact Safety.empty_ne_pure _ step.symm

/-! ## The carrier count refuses the free positive reading -/

/-- The smaller endpoint of the strict inclusion, read in the total context. -/
noncomputable abbrev smallStep : (totalFunctor UnitTail).Elements :=
  (CategoryOfElements.map (smallerTail UnitTail unitTail)).obj strictTailPoint

/-- The larger endpoint of the strict inclusion, read in the total context. -/
noncomputable abbrev largeStep : (totalFunctor UnitTail).Elements :=
  (CategoryOfElements.map (largerTail UnitTail)).obj strictTailPoint

/-- Over one world a free fiber holds one element exactly when its generators vanish. -/
theorem free_subsingleton_iff (D : (totalFunctor UnitTail).Elements ⥤ Type)
    (x : (totalFunctor UnitTail).Elements) :
    Subsingleton ((monad.free.obj D).A.obj x) ↔ IsEmpty (D.obj x) := by
  constructor
  · intro one
    exact ⟨fun d => Safety.empty_ne_pure d
      (@Subsingleton.elim _ one Behavior.empty (Behavior.pure d))⟩
  · intro none
    refine Algebra.free_empty_subsingleton D x ?_
    intro d f
    have same : x = d := elements_eq f
    subst same
    exact none

/-- Above the strict inclusion the dictionary carrier holds one element. -/
theorem motive_large_subsingleton : Subsingleton (motive.A.obj largeStep) :=
  (free_subsingleton_iff RetTotal largeStep).mpr ret_pair_empty

/-- Below the strict inclusion bottom and the witnessed singleton are two distinct elements. -/
theorem witnessedSingleton_ne_bottom :
    (Behavior.empty : motive.A.obj smallStep) ≠ witnessedSingleton :=
  Safety.empty_ne_pure trueWitness

/-- The dictionary carrier below the strict inclusion therefore holds more than one element. -/
theorem motive_small_not_subsingleton : ¬ Subsingleton (motive.A.obj smallStep) :=
  fun one => witnessedSingleton_ne_bottom (@Subsingleton.elim _ one _ _)

/-- The dictionary carrier is free on no family that carries a forward value comparison. -/
theorem retFamily_carrier_not_free {D : (totalFunctor UnitTail).Elements ⥤ Type}
    (ρ : PositiveValueTransport unitTail D)
    (carrier : ∀ x : (totalFunctor UnitTail).Elements,
      (monad.free.obj D).A.obj x ≃ motive.A.obj x) : False := by
  haveI large : IsEmpty (D.obj largeStep) := by
    haveI := motive_large_subsingleton
    exact (free_subsingleton_iff D largeStep).mp (carrier largeStep).subsingleton
  have small : Nonempty (D.obj smallStep) := by
    by_contra none
    haveI empty : IsEmpty (D.obj smallStep) := not_nonempty_iff.mp none
    haveI := (free_subsingleton_iff D smallStep).mpr empty
    exact motive_small_not_subsingleton (carrier smallStep).symm.subsingleton
  exact large.false (ρ.app strictTailPoint small.some)

/-- An algebra isomorphism restricts to a bijection of fibers. -/
private noncomputable def isoEquiv {P Q : Algebra (totalFunctor UnitTail).Elements} (e : P ≅ Q)
    (x : (totalFunctor UnitTail).Elements) : P.A.obj x ≃ Q.A.obj x where
  toFun := e.hom.f.app x
  invFun := e.inv.f.app x
  left_inv v := congrArg (fun k : P ⟶ P => k.f.app x v) e.hom_inv_id
  right_inv v := congrArg (fun k : Q ⟶ Q => k.f.app x v) e.inv_hom_id

/-- The dictionary is the free positive family of no positive value family. -/
theorem retFamily_not_free {D : (totalFunctor UnitTail).Elements ⥤ Type}
    (G : PositiveValueFamily unitTail D) (carrier : monad.free.obj D ≅ motive) : False :=
  retFamily_carrier_not_free G.transport (isoEquiv carrier)

end MinervaOrder.FutureEvidence.ReturnWitness

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.Ret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.Ret

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.point' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.point

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.pair

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.pairPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.pairPoint

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.pair_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.pair_current

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.pure_ne_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.pure_ne_pair

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.ret_pair_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.ret_pair_empty

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.ret_empty_from_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.ret_empty_from_pair

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.free_ret_pair_subsingleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.free_ret_pair_subsingleton

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.retProjection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.retProjection

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.erasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.erasure

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.pairTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.pairTail

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.pairTail_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.pairTail_current

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.erasure_of_any_extension_at_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.erasure_of_any_extension_at_pair

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.ordinary_bind_at_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.ordinary_bind_at_pair

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.return_witness_no_go' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.return_witness_no_go

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.negativeMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.negativeMap_apply

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.true_member_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.true_member_pair

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.strictStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.strictStep

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.identity_restriction_true' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.identity_restriction_true

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.strict_restriction_true' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.strict_restriction_true

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.identity_not_negativeMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.identity_not_negativeMap

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.identity_not_negativeMap_reverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.identity_not_negativeMap_reverse

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.unitTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.unitTail

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.constantTrue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.constantTrue

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.constant_true_not_section' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.constant_true_not_section

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.lower_generators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.lower_generators

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.upper_generators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.upper_generators

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.witnessTransfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.witnessTransfer

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.retTransport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.retTransport

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.retTransport_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.retTransport_apply

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.retTransport_precompose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.retTransport_precompose

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.witnessTransfer_app' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.witnessTransfer_app

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.witnessTransfer_current' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.witnessTransfer_current

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.retTransport_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.retTransport_mem

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.retTransport_identity_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.retTransport_identity_apply

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.retTransport_composition_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.retTransport_composition_apply

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.retFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.retFamily

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.retValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.retValue

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.erasureMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.erasureMap

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.strictTailPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.strictTailPoint

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.trueWitness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.trueWitness

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.witnessedSingleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.witnessedSingleton

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.transport_witnessed_singleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.transport_witnessed_singleton

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.erasure_witnessed_singleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.erasure_witnessed_singleton

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.constant_bottom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.constant_bottom

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.erasure_not_positiveMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.erasure_not_positiveMap

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.ret_no_positiveValueTransport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.ret_no_positiveValueTransport

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.ret_not_positiveValueFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.ret_not_positiveValueFamily

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.no_witness_rule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.no_witness_rule

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.retFamily_no_generator_rule' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.retFamily_no_generator_rule

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.free_subsingleton_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.free_subsingleton_iff

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.motive_large_subsingleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.motive_large_subsingleton

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.witnessedSingleton_ne_bottom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.witnessedSingleton_ne_bottom

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.motive_small_not_subsingleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.motive_small_not_subsingleton

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.retFamily_carrier_not_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.retFamily_carrier_not_free

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.retFamily_not_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.retFamily_not_free

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.UnitTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.UnitTail

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.RetTotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.RetTotal

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.motive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.motive

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.Dsmall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.Dsmall

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.Dlarge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.Dlarge

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.retFamily_eq_generic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.retFamily_eq_generic

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.Base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.Base

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.Booleans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.Booleans

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.smallStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.smallStep

/-- info: 'MinervaOrder.FutureEvidence.ReturnWitness.largeStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnWitness.largeStep
