import MinervaOrder.FutureEvidenceRepresentationFusion
import MinervaOrder.FutureEvidenceTransportChoice

/-!
# The ordinary right unit is not a property of the motive carrier

The one-world Boolean model carries a second lawful positive family over the
empty tail and the constant free Boolean result algebra. Its comparison is the
identity at equal profiles and the constant bottom algebra map on every strict
inclusion. The carrier is the carrier of `PositiveFamily.constant`, yet the
unit body extends to bottom at the pair profile.
-/

namespace MinervaOrder.FutureEvidence.RightUnitPin

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement DependentExtension
open OrdinaryAgreement

/-- The one-world empty tail over Boolean profiles. -/
abbrev Tail : (FutureEvidence.diagram TransportChoice.Values).Elements ⥤ Type :=
  emptyTail TransportChoice.Values

/-- The identity restriction of the empty tail. -/
abbrev Ordinary : NegativeTail Tail := emptyNegativeTail TransportChoice.Values

/-- The free algebra on the constant Boolean values. -/
noncomputable abbrev Free :
    Algebra (base (C := TransportChoice.World)).Elements :=
  monad.free.obj (values TransportChoice.Values)

/-- The constant result motive: the same carrier used by `PositiveFamily.constant`. -/
noncomputable abbrev Motive : Algebra (totalFunctor Tail).Elements := constantMotive Tail Free

private theorem elements_eq {D : TransportChoice.World ⥤ Type} {x y : D.Elements} (f : x ⟶ y) :
    x = y := by
  rcases x with ⟨c, a⟩
  rcases y with ⟨d, b⟩
  have same : c = d := IsDiscrete.eq_of_hom f.val
  subst d
  have arrow : f.val = 𝟙 c := Subsingleton.elim _ _
  have values : a = b := by simpa only [arrow, D.map_id_apply] using f.property
  subst b
  rfl

private theorem elements_endomorphism {D : TransportChoice.World ⥤ Type} {x : D.Elements}
    (f : x ⟶ x) : f = 𝟙 x := CategoryOfElements.ext _ _ _ (Subsingleton.elim _ _)

private theorem join_of_empty {W : Type} [Category.{0} W] {X : W ⥤ Type} {c : W}
    (T : Behavior (FutureEvidence.diagram X) c)
    (members : ∀ (d : W) (f : c ⟶ d) (r : Behavior X d), r ∈ T.app f → r = Behavior.empty) :
    T.join = Behavior.empty := by
  classical
  apply Behavior.ext
  intro d f
  change (T.app f).biUnion (fun r => r.app (𝟙 d)) = ∅
  apply Finset.eq_empty_of_forall_notMem
  intro b inside
  obtain ⟨r, hr, hb⟩ := Finset.mem_biUnion.mp inside
  rw [members d f r hr] at hb
  exact Finset.notMem_empty _ hb

private theorem extendContext_members {W : Type} [Category.{0} W] {D E : W ⥤ Type} (θ : D ⟶ E)
    {X : E.Elements ⥤ Type} (p : ∀ w : E.Elements, X.obj w → Prop)
    (closed : ∀ {w w' : E.Elements} (f : w ⟶ w') (b : X.obj w), p w b → p w' (X.map f b))
    {c : D.Elements} (T : Behavior (reindex θ X) c)
    (members : ∀ (z : D.Elements) (f : c ⟶ z) (b : X.obj ((CategoryOfElements.map θ).obj z)),
      b ∈ T.app f → p _ b)
    (w : E.Elements) (f : (CategoryOfElements.map θ).obj c ⟶ w) (b : X.obj w)
    (inside : b ∈ (T.extendContext θ).app f) : p w b := by
  classical
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp inside
  exact closed _ a (members _ _ a ha)

private theorem free_action_empty (w : (base (C := TransportChoice.World)).Elements)
    (T : Behavior Free.A w)
    (members : ∀ z (f : w ⟶ z) r, r ∈ T.app f → r = Behavior.empty) :
    Free.a.app w T = Behavior.empty := join_of_empty T members

/-- The constant free motive sends every all-bottom second-order profile to bottom. -/
theorem motive_action_empty (x : (totalFunctor Tail).Elements) (T : Behavior Motive.A x)
    (members : ∀ z (f : x ⟶ z) r, r ∈ T.app f → r = Behavior.empty) :
    Motive.a.app x T = Behavior.empty :=
  free_action_empty ((CategoryOfElements.map (baseProjection Tail)).obj x)
    (T.extendContext (baseProjection Tail))
    (fun z f r inside =>
      extendContext_members (baseProjection Tail)
        (fun (w : (base (C := TransportChoice.World)).Elements) (b : Free.A.obj w) =>
          b = Behavior.empty)
        (fun _ _ hb => by rw [hb]; rfl) T members z f r inside)

private theorem smaller_action_empty (x : (tailContext Tail).Elements)
    (T : Behavior ((Algebra.reindex (smallerTail Tail Ordinary)).obj Motive).A x)
    (members : ∀ z (f : x ⟶ z) r, r ∈ T.app f → r = Behavior.empty) :
    ((Algebra.reindex (smallerTail Tail Ordinary)).obj Motive).a.app x T = Behavior.empty :=
  motive_action_empty ((CategoryOfElements.map (smallerTail Tail Ordinary)).obj x)
    (T.extendContext (smallerTail Tail Ordinary))
    (fun z f r inside =>
      extendContext_members (smallerTail Tail Ordinary)
        (fun (w : (totalFunctor Tail).Elements) (b : Motive.A.obj w) => b = Behavior.empty)
        (fun _ _ hb => by rw [hb]; rfl) T members z f r inside)

open scoped Classical in
/-- The underlying gate: identity at equal profiles, constant bottom on strict inclusions. -/
noncomputable def gateMap :
    ((Algebra.reindex (smallerTail Tail Ordinary)).obj Motive).A ⟶
      ((Algebra.reindex (smallerTail Tail Ordinary)).obj Motive).A where
  app x := ↾fun R => if x.2.1.lower = x.2.1.upper then R else Behavior.empty
  naturality x y f := by
    have same := elements_eq f
    subst y
    rw [elements_endomorphism f]
    simp

open scoped Classical in
theorem gateMap_apply (x : (tailContext Tail).Elements)
    (R : ((Algebra.reindex (smallerTail Tail Ordinary)).obj Motive).A.obj x) :
    gateMap.app x R = if x.2.1.lower = x.2.1.upper then R else Behavior.empty := rfl

open scoped Classical in
/-- The gate is an algebra endomorphism: constant bottom preserves the whole action. -/
noncomputable def gate :
    ((Algebra.reindex (smallerTail Tail Ordinary)).obj Motive) ⟶
      ((Algebra.reindex (smallerTail Tail Ordinary)).obj Motive) where
  f := gateMap
  h := by
    apply NatTrans.ext
    funext x
    apply ConcreteCategory.hom_ext
    intro S
    change ((Algebra.reindex (smallerTail Tail Ordinary)).obj Motive).a.app x (S.map gateMap) =
      gateMap.app x (((Algebra.reindex (smallerTail Tail Ordinary)).obj Motive).a.app x S)
    by_cases equal : x.2.1.lower = x.2.1.upper
    · have fixed : S.map gateMap = S := by
        classical
        apply Behavior.ext
        intro z f
        have same := elements_eq f
        subst z
        change (S.app f).image (gateMap.app x) = S.app f
        apply Finset.ext
        intro b
        constructor
        · intro inside
          obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp inside
          rw [gateMap_apply, if_pos equal]
          exact hd
        · intro inside
          exact Finset.mem_image.mpr ⟨b, inside, (gateMap_apply x b).trans (if_pos equal)⟩
      rw [fixed, gateMap_apply, if_pos equal]
    · rw [gateMap_apply, if_neg equal]
      refine smaller_action_empty x (S.map gateMap) ?_
      intro z f r inside
      have same := elements_eq f
      subst z
      change r ∈ (S.app f).image (gateMap.app x) at inside
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp inside
      rw [gateMap_apply, if_neg equal]

/-- The positive transport of the nonordinary dictionary. -/
noncomputable def bottomTransport : PositiveTransport Tail Ordinary Motive :=
  gate ≫ constantTransport Ordinary Free

open scoped Classical in
theorem bottomTransport_apply (x : (tailContext Tail).Elements)
    (R : Motive.A.obj ((CategoryOfElements.map (smallerTail Tail Ordinary)).obj x)) :
    bottomTransport.f.app x R = if x.2.1.lower = x.2.1.upper then R else Behavior.empty := rfl

open scoped Classical in
private theorem diagonal_apply (x : (totalFunctor Tail).Elements)
    (R : Motive.A.obj ((CategoryOfElements.map
      (diagonalTail Tail ≫ smallerTail Tail Ordinary)).obj x)) :
    bottomTransport.f.app ((CategoryOfElements.map (diagonalTail Tail)).obj x) R =
      if x.2.1 = x.2.1 then R else Behavior.empty := rfl

open scoped Classical in
private theorem first_apply (x : (chainTailContext Tail).Elements)
    (R : Motive.A.obj ((CategoryOfElements.map
      (firstTail Tail Ordinary ≫ smallerTail Tail Ordinary)).obj x)) :
    bottomTransport.f.app ((CategoryOfElements.map (firstTail Tail Ordinary)).obj x) R =
      if x.2.1.first = x.2.1.middle then R else Behavior.empty := rfl

open scoped Classical in
private theorem last_apply (x : (chainTailContext Tail).Elements)
    (R : Motive.A.obj ((CategoryOfElements.map
      (lastTail Tail ≫ smallerTail Tail Ordinary)).obj x)) :
    bottomTransport.f.app ((CategoryOfElements.map (lastTail Tail)).obj x) R =
      if x.2.1.middle = x.2.1.last then R else Behavior.empty := rfl

open scoped Classical in
private theorem composite_apply (x : (chainTailContext Tail).Elements)
    (R : Motive.A.obj ((CategoryOfElements.map
      (compositeTail Tail ≫ smallerTail Tail Ordinary)).obj x)) :
    bottomTransport.f.app ((CategoryOfElements.map (compositeTail Tail)).obj x) R =
      if x.2.1.first = x.2.1.last then R else Behavior.empty := rfl

private theorem algebra_cast_heq {D : Type} [Category.{0} D] {X Y : Algebra D}
    (same : X = Y) (x : D) (v : X.A.obj x) : (eqToHom same : X ⟶ Y).f.app x v ≍ v := by
  subst same
  rfl

/-- A lawful positive family with the carrier of `PositiveFamily.constant`. Identity and
composition hold because every composite with a strict leg is constant bottom. -/
noncomputable def bottomOnStrict : PositiveFamily Ordinary Motive where
  transport := bottomTransport
  identity := by
    apply (PositiveTransport.identity_apply_iff bottomTransport).mpr
    intro x v
    exact heq_of_eq ((diagonal_apply x v).trans (if_pos rfl))
  composition := by
    classical
    apply (PositiveTransport.composition_apply_iff bottomTransport).mpr
    intro x v
    have cast_value : (eqToHom (congrArg (fun f => (Algebra.reindex f).obj Motive)
        (chainTail_lower Tail Ordinary))).f.app x v = v :=
      eq_of_heq (algebra_cast_heq (congrArg (fun f => (Algebra.reindex f).obj Motive)
        (chainTail_lower Tail Ordinary)) x v)
    rw [cast_value, first_apply, composite_apply]
    by_cases lower : x.2.1.first = x.2.1.middle
    · rw [if_pos lower, last_apply]
      by_cases upper : x.2.1.middle = x.2.1.last
      · rw [if_pos upper, if_pos (lower.trans upper)]
      · have different : x.2.1.first ≠ x.2.1.last := by
          intro same
          exact upper (lower.symm.trans same)
        rw [if_neg upper, if_neg different]
        rfl
    · have different : x.2.1.first ≠ x.2.1.last := by
        intro same
        exact lower (x.2.1.firstIncluded.antisymm (same ▸ x.2.1.lastIncluded))
      rw [if_neg lower, if_neg different, last_apply]
      by_cases upper : x.2.1.middle = x.2.1.last
      · rw [if_pos upper]
        rfl
      · rw [if_neg upper]
        rfl

/-- The unit body `a ↦ Behavior.pure a`, the body of the ordinary right unit. -/
noncomputable def unitBody : Body Motive :=
  body Free (unit (values TransportChoice.Values))

private theorem eqToHom_heq {D : Type} [Category.{0} D] {X Y : D ⥤ Type}
    (same : X = Y) (x : D) (v : X.obj x) : (eqToHom same).app x v ≍ v := by
  subst same
  rfl

/-- The singleton tail context selected by a current witness. -/
def selected (x : (totalFunctor Tail).Elements)
    (a : (MembershipTransport.generators Tail).obj x) : (tailContext Tail).Elements :=
  ⟨x.1, ⟨⟨Behavior.pure a.val, x.2.1, singleton_included x.2.1 a.val a.property⟩, x.2.2⟩⟩

/-- Each selected witness value is its singleton, transported by the chosen comparison. -/
theorem chosen (x : (totalFunctor Tail).Elements)
    (a : (MembershipTransport.generators Tail).obj x) :
    (chosenMap bottomOnStrict unitBody).app x a =
      bottomTransport.f.app (selected x a)
        (Behavior.pure (B := values TransportChoice.Values) (c := ⟨x.1, PUnit.unit⟩) a.val) := by
  let w : (witnesses Tail).Elements := ⟨x.1, ⟨x.2, a⟩⟩
  let v := unitBody.app ((CategoryOfElements.map (bodyIndex Tail Ordinary)).obj w) PUnit.unit
  have moved : (eqToHom (congrArg (fun k => reindex k Motive.A)
      (bodyIndex_lift Tail Ordinary))).app w v = v :=
    eq_of_heq (eqToHom_heq (congrArg (fun k => reindex k Motive.A)
      (bodyIndex_lift Tail Ordinary)) w v)
  have value : v = Behavior.pure (B := values TransportChoice.Values)
      (c := ⟨x.1, PUnit.unit⟩) a.val :=
    congrArg (fun b => (unit (values TransportChoice.Values)).app ⟨x.1, PUnit.unit⟩ b)
      (congrArg (fun k => k.app x.1 w.2) (bodyIndex_argument Tail Ordinary))
  change (bottomTransport.pull (choose Tail)).f.app w
    ((eqToHom (congrArg (fun k => reindex k Motive.A)
      (bodyIndex_lift Tail Ordinary))).app w v) = _
  rw [moved, value]
  rfl

/-- Every witness of the pair profile is a strict inclusion, so every selected value is bottom. -/
theorem chosen_at_pair (c : TransportChoice.World)
    (a : (MembershipTransport.generators Tail).obj ⟨c, ⟨TransportChoice.full c, PUnit.unit⟩⟩) :
    (chosenMap bottomOnStrict unitBody).app ⟨c, ⟨TransportChoice.full c, PUnit.unit⟩⟩ a =
      Behavior.empty := by
  classical
  rw [chosen, bottomTransport_apply]
  exact if_neg (TransportChoice.singleton_ne_full c a.val)

/-- The ordinary right unit fails at this dictionary: the unit body extends to bottom at the
pair profile, not to the profile. Contrast `RepresentationFusion.ordinary_right_unit`, which
returns the profile at `PositiveFamily.constant` with this same carrier. Contrast also
`TransportChoice.strictTail`, which separates dictionaries on the negative side; this pin
separates them on the positive side, where the return-witness square fails. -/
theorem right_unit_fails_at_bottomOnStrict (c : TransportChoice.World) :
    (extend bottomOnStrict unitBody).app ⟨c, ⟨TransportChoice.full c, PUnit.unit⟩⟩ PUnit.unit =
      Behavior.empty := by
  classical
  refine motive_action_empty ⟨c, ⟨TransportChoice.full c, PUnit.unit⟩⟩
    ((classify (evidence bottomOnStrict unitBody)).app
      ⟨c, ⟨TransportChoice.full c, PUnit.unit⟩⟩ PUnit.unit) ?_
  intro z f r inside
  have same := elements_eq f
  subst z
  rw [evidence_future] at inside
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp inside
  exact chosen_at_pair c a

/-- At the ordinary dictionary the same body returns the profile. -/
theorem ordinary_extension :
    extend (PositiveFamily.constant Ordinary Free) unitBody = input TransportChoice.Values :=
  RepresentationFusion.ordinary_right_unit TransportChoice.Values

/-- The two dictionaries share their carrier and their body, yet their extensions differ. -/
theorem bottom_extension_ne_ordinary :
    extend bottomOnStrict unitBody ≠ extend (PositiveFamily.constant Ordinary Free) unitBody := by
  intro same
  let c : TransportChoice.World := ⟨PUnit.unit⟩
  have current := congrArg (fun t : Section Motive.A =>
    (t.app ⟨c, ⟨TransportChoice.full c, PUnit.unit⟩⟩ PUnit.unit).app
      (𝟙 (TransportChoice.basePoint c))) same
  rw [right_unit_fails_at_bottomOnStrict, ordinary_extension] at current
  have ordinary_value :
      ((input TransportChoice.Values).app ⟨c, ⟨TransportChoice.full c, PUnit.unit⟩⟩
        PUnit.unit).app (𝟙 (TransportChoice.basePoint c)) = ({false, true} : Finset Bool) :=
    (congrArg (fun R : Behavior (values TransportChoice.Values)
        (TransportChoice.basePoint c) => R.app (𝟙 (TransportChoice.basePoint c)))
        (input_apply TransportChoice.Values ⟨c, ⟨TransportChoice.full c, PUnit.unit⟩⟩)).trans
      (TransportChoice.full_current c)
  exact (by decide : (∅ : Finset Bool) ≠ {false, true}) (current.trans ordinary_value)

end MinervaOrder.FutureEvidence.RightUnitPin

/-- info: 'MinervaOrder.FutureEvidence.RightUnitPin.Tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RightUnitPin.Tail

/-- info: 'MinervaOrder.FutureEvidence.RightUnitPin.Ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RightUnitPin.Ordinary

/-- info: 'MinervaOrder.FutureEvidence.RightUnitPin.Free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RightUnitPin.Free

/-- info: 'MinervaOrder.FutureEvidence.RightUnitPin.Motive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RightUnitPin.Motive

/-- info: 'MinervaOrder.FutureEvidence.RightUnitPin.motive_action_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RightUnitPin.motive_action_empty

/-- info: 'MinervaOrder.FutureEvidence.RightUnitPin.gateMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RightUnitPin.gateMap

/-- info: 'MinervaOrder.FutureEvidence.RightUnitPin.gateMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RightUnitPin.gateMap_apply

/-- info: 'MinervaOrder.FutureEvidence.RightUnitPin.gate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RightUnitPin.gate

/-- info: 'MinervaOrder.FutureEvidence.RightUnitPin.bottomTransport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RightUnitPin.bottomTransport

/-- info: 'MinervaOrder.FutureEvidence.RightUnitPin.bottomTransport_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RightUnitPin.bottomTransport_apply

/-- info: 'MinervaOrder.FutureEvidence.RightUnitPin.bottomOnStrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RightUnitPin.bottomOnStrict

/-- info: 'MinervaOrder.FutureEvidence.RightUnitPin.unitBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RightUnitPin.unitBody

/-- info: 'MinervaOrder.FutureEvidence.RightUnitPin.selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RightUnitPin.selected

/-- info: 'MinervaOrder.FutureEvidence.RightUnitPin.chosen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RightUnitPin.chosen

/-- info: 'MinervaOrder.FutureEvidence.RightUnitPin.chosen_at_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RightUnitPin.chosen_at_pair

/-- info: 'MinervaOrder.FutureEvidence.RightUnitPin.right_unit_fails_at_bottomOnStrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RightUnitPin.right_unit_fails_at_bottomOnStrict

/-- info: 'MinervaOrder.FutureEvidence.RightUnitPin.ordinary_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RightUnitPin.ordinary_extension

/-- info: 'MinervaOrder.FutureEvidence.RightUnitPin.bottom_extension_ne_ordinary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RightUnitPin.bottom_extension_ne_ordinary
