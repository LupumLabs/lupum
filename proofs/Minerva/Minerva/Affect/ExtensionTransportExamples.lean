import Minerva.Affect.ExtensionTransport
import MinervaOrder.FutureEvidenceRightUnitPin

/-!
# Three dictionaries on one algebra

The positive control (R:1685-1768). One world, the empty tail, and the
constant free motive on the records `Bool × Bool`. A record `(x, v)` is a
witness `x` with payload `v`. Three lawful positive families share this motive:

* `inclusion` (S_0): the landed `PositiveFamily.constant`, identity transport;
* `twisted` (S_1): the conjugate of S_0 by `swap`, which exchanges the payloads of
  true witnesses at the pair profile and is the identity at every other profile;
* `bottom` (S_⊥): identity at equal profiles, bottom on strict inclusions.

The body `pureBody` returns the record `(a, false)` at the singleton profile of
`a`. The three extensions at the pair profile are `{(f,0),(t,0)}`,
`{(f,0),(t,1)}`, and `∅`, as in the oracle `a_b_dictionaries.py`.

Deviation from the oracle. The oracle types the carrier at profile `R` as the
subsets of the records with witness in `R` (sizes 1, 2, 4, 8). This file uses
the constant carrier on all of `Bool × Bool`. The three dictionaries, `swap`,
and the body map the typed records into typed records, so the mixed results
are the same. The landed constant family and its agreement lemma apply only to
a constant carrier.

Pins: the three extensions are pairwise distinct; the identity motive map is not
a positive map from S_0 to S_1 and does not preserve the algebraic class;
`swap` is a positive map from S_0 to S_1, preserves the class, and carries each
S_0 extension to the S_1 extension of the same body (D4); no positive map from
S_0 to S_⊥, and none from S_⊥ to S_0, has a left inverse.
-/

namespace Minerva.Affect.ExtensionTransportExamples

open CategoryTheory MinervaOrder FunctorToTypesSlice RestrictedEvidence
open FutureEvidence Refinement DependentExtension AlgebraicSection OrdinaryAgreement
open ExtensionTransport

abbrev World := TransportChoice.World
abbrev Tail := RightUnitPin.Tail
abbrev Ordinary := RightUnitPin.Ordinary

/-- A record is a witness with a payload. -/
abbrev Records : (base (C := World)).Elements ⥤ Type := (Functor.const _).obj (Bool × Bool)

noncomputable abbrev Free : Algebra (base (C := World)).Elements := monad.free.obj Records

/-- The constant free motive on records. -/
noncomputable abbrev Motive : Algebra (totalFunctor Tail).Elements := constantMotive Tail Free

private theorem elements_eq {D : World ⥤ Type} {x y : D.Elements} (f : x ⟶ y) : x = y := by
  rcases x with ⟨c, a⟩
  rcases y with ⟨d, b⟩
  have same : c = d := IsDiscrete.eq_of_hom f.val
  subst d
  have arrow : f.val = 𝟙 c := Subsingleton.elim _ _
  have values : a = b := by simpa only [arrow, D.map_id_apply] using f.property
  subst b
  rfl

private theorem elements_endomorphism {D : World ⥤ Type} {x : D.Elements}
    (f : x ⟶ x) : f = 𝟙 x := CategoryOfElements.ext _ _ _ (Subsingleton.elim _ _)

private theorem map_congr_point {D : World ⥤ Type} {X Y : D.Elements ⥤ Type} {x : D.Elements}
    (S : Behavior X x) {θ ρ : X ⟶ Y} (same : θ.app x = ρ.app x) : S.map θ = S.map ρ := by
  classical
  apply Behavior.ext
  intro z f
  have point := elements_eq f
  subst z
  change (S.app f).image (θ.app x) = (S.app f).image (ρ.app x)
  rw [same]

private theorem map_identity {D : World ⥤ Type} {X : D.Elements ⥤ Type} {x : D.Elements}
    (S : Behavior X x) : S.map (𝟙 X) = S := by
  classical
  apply Behavior.ext
  intro z f
  change (S.app f).image id = S.app f
  exact Finset.image_id

/-! ## S_0 and S_⊥ -/

/-- S_0: the landed constant family. Its transport is the identity. -/
noncomputable abbrev inclusion : PositiveFamily Ordinary Motive := PositiveFamily.constant Ordinary Free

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

/-- The motive sends every all-bottom second-order profile to bottom. -/
theorem motive_action_empty (x : (totalFunctor Tail).Elements) (T : Behavior Motive.A x)
    (members : ∀ z (f : x ⟶ z) r, r ∈ T.app f → r = Behavior.empty) :
    Motive.a.app x T = Behavior.empty :=
  join_of_empty (T.extendContext (baseProjection Tail))
    (fun z f r inside =>
      extendContext_members (baseProjection Tail)
        (fun (w : (base (C := World)).Elements) (b : Free.A.obj w) => b = Behavior.empty)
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
/-- Identity at equal profiles, constant bottom on strict inclusions. -/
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
/-- The gate is an algebra endomorphism. -/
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
        refine (map_congr_point S (θ := gateMap) (ρ := 𝟙 _) ?_).trans (map_identity S)
        apply ConcreteCategory.hom_ext
        intro b
        exact (gateMap_apply x b).trans (if_pos equal)
      rw [fixed, gateMap_apply, if_pos equal]
    · rw [gateMap_apply, if_neg equal]
      refine smaller_action_empty x (S.map gateMap) ?_
      intro z f r inside
      have same := elements_eq f
      subst z
      classical
      change r ∈ (S.app f).image (gateMap.app x) at inside
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp inside
      rw [gateMap_apply, if_neg equal]

/-- The positive transport of S_⊥. -/
noncomputable def bottomTransport : PositiveTransport Tail Ordinary Motive :=
  gate ≫ constantTransport Ordinary Free

open scoped Classical in
theorem bottomTransport_apply (x : (tailContext Tail).Elements)
    (R : Motive.A.obj ((CategoryOfElements.map (smallerTail Tail Ordinary)).obj x)) :
    bottomTransport.f.app x R = if x.2.1.lower = x.2.1.upper then R else Behavior.empty := rfl

private theorem algebra_cast_heq {D : Type} [Category.{0} D] {X Y : Algebra D}
    (same : X = Y) (x : D) (v : X.A.obj x) : (eqToHom same : X ⟶ Y).f.app x v ≍ v := by
  subst same
  rfl

/-- S_⊥: a lawful positive family on the same motive. -/
noncomputable def bottom : PositiveFamily Ordinary Motive where
  transport := bottomTransport
  identity := by
    apply (PositiveTransport.identity_apply_iff bottomTransport).mpr
    intro x v
    exact heq_of_eq (show bottomTransport.f.app ((CategoryOfElements.map (diagonalTail Tail)).obj x) v = v
      from if_pos rfl)
  composition := by
    classical
    apply (PositiveTransport.composition_apply_iff bottomTransport).mpr
    intro x v
    have cast_value : (eqToHom (congrArg (fun f => (Algebra.reindex f).obj Motive)
        (chainTail_lower Tail Ordinary))).f.app x v = v :=
      eq_of_heq (algebra_cast_heq (congrArg (fun f => (Algebra.reindex f).obj Motive)
        (chainTail_lower Tail Ordinary)) x v)
    rw [cast_value, bottomTransport_apply, bottomTransport_apply]
    change (if x.2.1.middle = x.2.1.last then
        (if x.2.1.first = x.2.1.middle then v else Behavior.empty) else Behavior.empty) =
      (if x.2.1.first = x.2.1.last then v else Behavior.empty)
    by_cases lower : x.2.1.first = x.2.1.middle
    · by_cases upper : x.2.1.middle = x.2.1.last
      · rw [if_pos upper, if_pos lower, if_pos (lower.trans upper)]
      · have different : x.2.1.first ≠ x.2.1.last := by
          intro same
          exact upper (lower.symm.trans same)
        rw [if_neg upper, if_neg different]
    · have different : x.2.1.first ≠ x.2.1.last := by
        intro same
        exact lower (x.2.1.firstIncluded.antisymm (same ▸ x.2.1.lastIncluded))
      rw [if_neg lower, if_neg different]
      split <;> rfl

/-! ## The swap and S_1 -/

/-- Exchange the payload of a true witness. -/
def swapRecord (r : Bool × Bool) : Bool × Bool := if r.1 then (r.1, !r.2) else r

theorem swapRecord_swapRecord (r : Bool × Bool) : swapRecord (swapRecord r) = r := by
  rcases r with ⟨x, v⟩
  cases x <;> cases v <;> rfl

def swapRecords : Records ⟶ Records where
  app _ := ↾swapRecord
  naturality _ _ _ := rfl

open scoped Classical in
/-- The current component of a moved behavior is the image of the current component. -/
theorem map_app {W : Type} [Category.{0} W] {X Y : W ⥤ Type} (θ : X ⟶ Y) {c d : W}
    (R : Behavior X c) (f : c ⟶ d) : (R.map θ).app f = (R.app f).image (θ.app d) := rfl

theorem map_swap_swap {c : (base (C := World)).Elements} (R : Behavior Records c) :
    (R.map swapRecords).map swapRecords = R := by
  classical
  apply Behavior.ext
  intro d f
  rw [map_app, map_app]
  ext r
  constructor
  · intro member
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    change swapRecord (swapRecord p) ∈ _
    rw [swapRecord_swapRecord]
    exact hp
  · intro member
    exact Finset.mem_image.mpr ⟨swapRecord r,
      Finset.mem_image.mpr ⟨r, member, rfl⟩, swapRecord_swapRecord r⟩

/-- The pair profile of a world. -/
noncomputable abbrev full (c : World) := TransportChoice.full c

open scoped Classical in
/-- Swap the true payloads at the pair profile; the identity at every other profile. -/
noncomputable def swapMap : Motive.A ⟶ Motive.A where
  app x := ↾fun R => if x.2.1 = full x.1 then R.map swapRecords else R
  naturality x y f := by
    have same := elements_eq f
    subst y
    rw [elements_endomorphism f]
    simp

open scoped Classical in
theorem swapMap_apply (x : (totalFunctor Tail).Elements) (R : Motive.A.obj x) :
    swapMap.app x R = if x.2.1 = full x.1 then R.map swapRecords else R := rfl

/-- The free algebra map of the record swap, at every profile. -/
noncomputable def swapAll : Motive ⟶ Motive :=
  (Algebra.reindex (baseProjection Tail)).map (monad.free.map swapRecords)

theorem swapAll_apply (x : (totalFunctor Tail).Elements) (R : Motive.A.obj x) :
    swapAll.f.app x R = R.map swapRecords := rfl

/-- The swap is an algebra endomorphism of the motive. -/
noncomputable def swap : Motive ⟶ Motive where
  f := swapMap
  h := by
    apply NatTrans.ext
    funext x
    apply ConcreteCategory.hom_ext
    intro S
    change Motive.a.app x (S.map swapMap) = swapMap.app x (Motive.a.app x S)
    by_cases pair : x.2.1 = full x.1
    · have moved : S.map swapMap = S.map swapAll.f := by
        refine map_congr_point S ?_
        apply ConcreteCategory.hom_ext
        intro b
        exact (swapMap_apply x b).trans (if_pos pair)
      rw [moved, swapMap_apply, if_pos pair, ← swapAll_apply]
      exact (Algebra.hom_action swapAll x S).symm
    · have fixed : S.map swapMap = S := by
        refine (map_congr_point S (θ := swapMap) (ρ := 𝟙 _) ?_).trans (map_identity S)
        apply ConcreteCategory.hom_ext
        intro b
        exact (swapMap_apply x b).trans (if_neg pair)
      rw [fixed, swapMap_apply, if_neg pair]

open scoped Classical in
theorem swap_apply (x : (totalFunctor Tail).Elements) (R : Motive.A.obj x) :
    swap.f.app x R = if x.2.1 = full x.1 then R.map swapRecords else R := rfl

theorem swap_swap : swap ≫ swap = 𝟙 Motive := by
  classical
  apply Monad.Algebra.Hom.ext
  ext x R
  change swapMap.app x (swapMap.app x R) = R
  rw [swapMap_apply, swapMap_apply]
  by_cases pair : x.2.1 = full x.1
  · rw [if_pos pair, if_pos pair]
    exact map_swap_swap R
  · rw [if_neg pair, if_neg pair]

/-- The swap is an involution of the motive. -/
noncomputable def swapIso : Motive ≅ Motive where
  hom := swap
  inv := swap
  hom_inv_id := swap_swap
  inv_hom_id := swap_swap

/-- S_1: the conjugate of S_0 by the swap. -/
noncomputable abbrev twisted : PositiveFamily Ordinary Motive := conjugate inclusion swapIso

/-! ## The body and the three extensions -/

/-- The record of payload zero for a witness. -/
def record : values TransportChoice.Values ⟶ Records where
  app _ := ↾fun a => (a, false)
  naturality _ _ _ := rfl

/-- The same body for all three dictionaries: the witness with payload zero. -/
noncomputable def pureBody : Body Motive := body Free (record ≫ unit Records)

/-- The pair profile as a point of the total context. -/
noncomputable abbrev pairPoint (c : World) : (totalFunctor Tail).Elements :=
  ⟨c, ⟨full c, PUnit.unit⟩⟩

/-- The current component of a section at the pair profile. -/
noncomputable def atPair (t : Section Motive.A) (c : World) : Finset (Bool × Bool) :=
  (t.app (pairPoint c) PUnit.unit).app (𝟙 (TransportChoice.basePoint c))

private theorem all_mem (a : Bool) : a ∈ ({false, true} : Finset Bool) := by
  cases a <;> decide

/-- At the pair profile, S_0 returns exactly the records of payload zero. -/
theorem mem_inclusion_extension (c : World) (r : Records.obj (TransportChoice.basePoint c)) :
    r ∈ atPair (extend inclusion pureBody) c ↔ r.2 = false := by
  classical
  unfold atPair pureBody
  rw [agreement_apply]
  constructor
  · intro member
    obtain ⟨R, hR, hr⟩ := Finset.mem_biUnion.mp member
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hR
    exact congrArg Prod.snd (Finset.mem_singleton.mp hr)
  · intro zero
    refine Finset.mem_biUnion.mpr ⟨Behavior.pure (B := Records)
      (c := TransportChoice.basePoint c) (r.1, false), Finset.mem_image.mpr ⟨r.1, ?_, rfl⟩, ?_⟩
    · change r.1 ∈ (full c).app (𝟙 c)
      rw [TransportChoice.full_current]
      exact all_mem r.1
    · exact Finset.mem_singleton.mpr (Prod.ext rfl zero)

theorem inclusion_extension (c : World) :
    atPair (extend inclusion pureBody) c = {(false, false), (true, false)} := by
  ext r
  refine (mem_inclusion_extension c r).trans ?_
  revert r
  decide

/-- The swap is the identity on every singleton profile, so it fixes every body. -/
theorem swap_fixes_body (b : Body Motive) : mapBody swap b = b := by
  classical
  ext x t
  change swapMap.app _ (b.app x t) = b.app x t
  exact if_neg (TransportChoice.singleton_ne_full x.1 x.2.1)

/-- D4: the swap carries the S_0 extension of each body to its S_1 extension. -/
theorem swap_extend (b : Body Motive) : extend inclusion b ≫ swap.f = extend twisted b := by
  have moved := conjugate_extend inclusion swapIso b
  rw [show mapBody swapIso.hom b = b from swap_fixes_body b] at moved
  exact moved

/-- At the pair profile, S_1 returns the swapped records of payload zero. -/
theorem mem_twisted_extension (c : World) (r : Records.obj (TransportChoice.basePoint c)) :
    r ∈ atPair (extend twisted pureBody) c ↔ (swapRecord r).2 = false := by
  classical
  rw [← mem_inclusion_extension c]
  unfold atPair
  rw [← swap_extend]
  change r ∈ (swapMap.app (pairPoint c) ((extend inclusion pureBody).app (pairPoint c)
    PUnit.unit)).app (𝟙 (TransportChoice.basePoint c)) ↔ _
  rw [swapMap_apply, if_pos rfl, map_app]
  constructor
  · intro member
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp member
    change swapRecord (swapRecord q) ∈ _
    rw [swapRecord_swapRecord]
    exact hq
  · intro member
    exact Finset.mem_image.mpr ⟨swapRecord r, member, swapRecord_swapRecord r⟩

theorem twisted_extension (c : World) :
    atPair (extend twisted pureBody) c = {(false, false), (true, true)} := by
  ext r
  refine (mem_twisted_extension c r).trans ?_
  revert r
  decide

open scoped Classical in
theorem bottom_chosen_at_pair (c : World)
    (a : (MembershipTransport.generators Tail).obj (pairPoint c)) :
    (chosenMap bottom pureBody).app (pairPoint c) a = Behavior.empty := by
  change (bottomTransport.pull (choose Tail)).f.app _ _ = _
  exact if_neg (TransportChoice.singleton_ne_full c a.val)

theorem bottom_extension (c : World) : atPair (extend bottom pureBody) c = ∅ := by
  classical
  have empty : (extend bottom pureBody).app (pairPoint c) PUnit.unit = Behavior.empty := by
    refine motive_action_empty (pairPoint c)
      ((classify (evidence bottom pureBody)).app (pairPoint c) PUnit.unit) ?_
    intro z f r inside
    have same := elements_eq f
    subst z
    rw [evidence_future] at inside
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp inside
    exact bottom_chosen_at_pair c a
  unfold atPair
  rw [empty]
  rfl

/-- The three lawful dictionaries give three distinct extensions of the same body. -/
theorem extensions_differ_positive :
    extend inclusion pureBody ≠ extend twisted pureBody ∧
      extend inclusion pureBody ≠ extend bottom pureBody ∧
      extend twisted pureBody ≠ extend bottom pureBody := by
  let c : World := ⟨PUnit.unit⟩
  refine ⟨fun same => ?_, fun same => ?_, fun same => ?_⟩
  · have current := congrArg (fun t => atPair t c) same
    simp only [inclusion_extension, twisted_extension] at current
    exact absurd current (by decide)
  · have current := congrArg (fun t => atPair t c) same
    simp only [inclusion_extension, bottom_extension] at current
    exact absurd current (by decide)
  · have current := congrArg (fun t => atPair t c) same
    simp only [twisted_extension, bottom_extension] at current
    exact absurd current (by decide)

/-! ## Signed comparisons -/

/-- The strict tail context from the singleton profile of `a` to the pair profile. -/
noncomputable def strictPoint (c : World) (a : Bool) : (tailContext Tail).Elements :=
  ⟨c, ⟨⟨Behavior.pure a, full c, singleton_included (full c) a (by
    rw [TransportChoice.full_current]
    exact all_mem a)⟩, PUnit.unit⟩⟩

theorem strictPoint_strict (c : World) (a : Bool) :
    (strictPoint c a).2.1.lower ≠ (strictPoint c a).2.1.upper :=
  TransportChoice.singleton_ne_full c a

/-- The pure behavior of one record at the base point. -/
noncomputable abbrev point (c : World) (r : Bool × Bool) : Behavior Records (TransportChoice.basePoint c) :=
  Behavior.pure r

theorem point_ne (c : World) {r s : Bool × Bool} (different : r ≠ s) : point c r ≠ point c s := by
  intro same
  have current := congrArg (fun R : Behavior Records _ =>
    R.app (𝟙 (TransportChoice.basePoint c))) same
  change ({r} : Finset (Bool × Bool)) = {s} at current
  exact different (Finset.singleton_injective current)

/-- The singleton profile of a witness as a point of the total context. -/
noncomputable abbrev singletonPoint (c : World) (a : Bool) : (totalFunctor Tail).Elements :=
  ⟨c, ⟨Behavior.pure a, PUnit.unit⟩⟩

theorem twisted_transport_strict (c : World) (v : Behavior Records (TransportChoice.basePoint c)) :
    twisted.transport.f.app (strictPoint c true) v = v.map swapRecords := by
  classical
  have inner : swapMap.app (singletonPoint c true) v = v :=
    if_neg (TransportChoice.singleton_ne_full c true)
  have outer : swapMap.app (pairPoint c) v = v.map swapRecords := if_pos rfl
  change swapMap.app (pairPoint c) (swapMap.app (singletonPoint c true) v) = _
  rw [inner, outer]

/-- The identity motive map is not a positive map from S_0 to S_1. -/
theorem identity_not_signed_map : ¬ ∃ k : PositiveMap inclusion twisted, k.map = 𝟙 Motive := by
  rintro ⟨k, identity⟩
  let c : World := ⟨PUnit.unit⟩
  have square := k.preserves_apply (strictPoint c true) (point c (true, false))
  rw [identity] at square
  change twisted.transport.f.app (strictPoint c true) (point c (true, false)) =
    point c (true, false) at square
  rw [twisted_transport_strict] at square
  classical
  have current := congrArg (fun R : Behavior Records _ =>
    R.app (𝟙 (TransportChoice.basePoint c))) square
  rw [map_app] at current
  erw [Finset.image_singleton] at current
  exact absurd (Finset.singleton_injective current : ((true, true) : Bool × Bool) = (true, false))
    (by decide)

/-- The swap is a positive map from S_0 to S_1. -/
noncomputable def swapSignedMap : PositiveMap inclusion twisted := conjugateMap inclusion swapIso

theorem swapSignedMap_map : swapSignedMap.map = swap := rfl

/-- D4 at the pure body. -/
theorem swap_pure_extend : extend inclusion pureBody ≫ swap.f = extend twisted pureBody :=
  swap_extend pureBody

/-- The swap satisfies the positive square from S_0 to S_1, and D4 holds for every body. -/
theorem h_signed_map : ∃ k : PositiveMap inclusion twisted,
    k.map = swap ∧ ∀ b, extend inclusion b ≫ swap.f = extend twisted b :=
  ⟨swapSignedMap, swapSignedMap_map, swap_extend⟩

/-- The swap maps the S_0 algebraic class into the S_1 class. -/
theorem h_preserves_class {t : Section Motive.A} (ht : Algebraic inclusion t) :
    Algebraic twisted (t ≫ swap.f) :=
  algebraic_map swapSignedMap ht

/-- R1 at the identity: the identity section map does not preserve the class, since it does
not carry the S_0 extension to the S_1 extension. -/
theorem identity_not_preserves_class :
    ¬ ∀ t, Algebraic inclusion t → Algebraic twisted t := by
  intro preserves
  have comm := (algebraic_iff_extend inclusion twisted id id (fun _ => rfl)).mpr preserves pureBody
  exact extensions_differ_positive.1 comm

/-- At a strict context S_⊥ forces every positive map out of S_0 to be bottom at the pair
profile. -/
theorem into_bottom_constant (k : PositiveMap inclusion bottom) (c : World)
    (v : Behavior Records (TransportChoice.basePoint c)) :
    k.map.f.app (pairPoint c) v = Behavior.empty := by
  classical
  have square := k.preserves_apply (strictPoint c true) v
  have gate : ∀ w, bottom.transport.f.app (strictPoint c true) w = Behavior.empty :=
    fun _ => if_neg (strictPoint_strict c true)
  rw [gate] at square
  exact square.symm

/-- S_⊥ is lawful but not conjugate to S_0: no positive map from S_0 to S_⊥ has a left
inverse. S_0 is injective on the strict fibre, S_⊥ is not. -/
theorem bottom_not_conjugate :
    ¬ ∃ (k : PositiveMap inclusion bottom) (back : Motive ⟶ Motive), k.map ≫ back = 𝟙 Motive := by
  rintro ⟨k, back, inverse⟩
  let c : World := ⟨PUnit.unit⟩
  have recover (v : Behavior Records (TransportChoice.basePoint c)) :
      back.f.app (pairPoint c) Behavior.empty = v := by
    rw [← into_bottom_constant k c v]
    exact congrArg (fun m : Motive ⟶ Motive => m.f.app (pairPoint c) v) inverse
  exact point_ne c (show ((false, false) : Bool × Bool) ≠ (true, false) by decide)
    ((recover _).symm.trans (recover _))

/-- At a strict context S_0 forces every positive map out of S_⊥ to be constant at the
singleton profile. -/
theorem out_of_bottom_constant (k : PositiveMap bottom inclusion) (c : World)
    (v : Behavior Records (TransportChoice.basePoint c)) :
    k.map.f.app (singletonPoint c true) v = k.map.f.app (pairPoint c) Behavior.empty := by
  classical
  have square := k.preserves_apply (strictPoint c true) v
  have gate : ∀ w, bottom.transport.f.app (strictPoint c true) w = Behavior.empty :=
    fun _ => if_neg (strictPoint_strict c true)
  rw [gate] at square
  exact square

/-- No positive map from S_⊥ to S_0 has a left inverse. -/
theorem bottom_not_conjugate_back :
    ¬ ∃ (k : PositiveMap bottom inclusion) (back : Motive ⟶ Motive), k.map ≫ back = 𝟙 Motive := by
  rintro ⟨k, back, inverse⟩
  let c : World := ⟨PUnit.unit⟩
  have recover (v : Behavior Records (TransportChoice.basePoint c)) :
      back.f.app (singletonPoint c true) (k.map.f.app (pairPoint c) Behavior.empty) = v := by
    rw [← out_of_bottom_constant k c v]
    exact congrArg (fun m : Motive ⟶ Motive => m.f.app (singletonPoint c true) v) inverse
  exact point_ne c (show ((false, false) : Bool × Bool) ≠ (true, false) by decide)
    ((recover _).symm.trans (recover _))

end Minerva.Affect.ExtensionTransportExamples

/-- info: 'Minerva.Affect.ExtensionTransportExamples.World' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.World

/-- info: 'Minerva.Affect.ExtensionTransportExamples.Tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.Tail

/-- info: 'Minerva.Affect.ExtensionTransportExamples.Ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.Ordinary

/-- info: 'Minerva.Affect.ExtensionTransportExamples.Records' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.Records

/-- info: 'Minerva.Affect.ExtensionTransportExamples.Free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.Free

/-- info: 'Minerva.Affect.ExtensionTransportExamples.Motive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.Motive

/-- info: 'Minerva.Affect.ExtensionTransportExamples.inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.inclusion

/-- info: 'Minerva.Affect.ExtensionTransportExamples.motive_action_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.motive_action_empty

/-- info: 'Minerva.Affect.ExtensionTransportExamples.gateMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.gateMap

/-- info: 'Minerva.Affect.ExtensionTransportExamples.gateMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.gateMap_apply

/-- info: 'Minerva.Affect.ExtensionTransportExamples.gate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.gate

/-- info: 'Minerva.Affect.ExtensionTransportExamples.bottomTransport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.bottomTransport

/-- info: 'Minerva.Affect.ExtensionTransportExamples.bottomTransport_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.bottomTransport_apply

/-- info: 'Minerva.Affect.ExtensionTransportExamples.bottom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.bottom

/-- info: 'Minerva.Affect.ExtensionTransportExamples.swapRecord' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.swapRecord

/-- info: 'Minerva.Affect.ExtensionTransportExamples.swapRecord_swapRecord' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.swapRecord_swapRecord

/-- info: 'Minerva.Affect.ExtensionTransportExamples.swapRecords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.swapRecords

/-- info: 'Minerva.Affect.ExtensionTransportExamples.map_app' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.map_app

/-- info: 'Minerva.Affect.ExtensionTransportExamples.map_swap_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.map_swap_swap

/-- info: 'Minerva.Affect.ExtensionTransportExamples.full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.full

/-- info: 'Minerva.Affect.ExtensionTransportExamples.swapMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.swapMap

/-- info: 'Minerva.Affect.ExtensionTransportExamples.swapMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.swapMap_apply

/-- info: 'Minerva.Affect.ExtensionTransportExamples.swapAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.swapAll

/-- info: 'Minerva.Affect.ExtensionTransportExamples.swapAll_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.swapAll_apply

/-- info: 'Minerva.Affect.ExtensionTransportExamples.swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.swap

/-- info: 'Minerva.Affect.ExtensionTransportExamples.swap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.swap_apply

/-- info: 'Minerva.Affect.ExtensionTransportExamples.swap_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.swap_swap

/-- info: 'Minerva.Affect.ExtensionTransportExamples.swapIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.swapIso

/-- info: 'Minerva.Affect.ExtensionTransportExamples.twisted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.twisted

/-- info: 'Minerva.Affect.ExtensionTransportExamples.record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.record

/-- info: 'Minerva.Affect.ExtensionTransportExamples.pureBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.pureBody

/-- info: 'Minerva.Affect.ExtensionTransportExamples.pairPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.pairPoint

/-- info: 'Minerva.Affect.ExtensionTransportExamples.atPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.atPair

/-- info: 'Minerva.Affect.ExtensionTransportExamples.mem_inclusion_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.mem_inclusion_extension

/-- info: 'Minerva.Affect.ExtensionTransportExamples.inclusion_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.inclusion_extension

/-- info: 'Minerva.Affect.ExtensionTransportExamples.swap_fixes_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.swap_fixes_body

/-- info: 'Minerva.Affect.ExtensionTransportExamples.swap_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.swap_extend

/-- info: 'Minerva.Affect.ExtensionTransportExamples.mem_twisted_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.mem_twisted_extension

/-- info: 'Minerva.Affect.ExtensionTransportExamples.twisted_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.twisted_extension

/-- info: 'Minerva.Affect.ExtensionTransportExamples.bottom_chosen_at_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.bottom_chosen_at_pair

/-- info: 'Minerva.Affect.ExtensionTransportExamples.bottom_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.bottom_extension

/-- info: 'Minerva.Affect.ExtensionTransportExamples.extensions_differ_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.extensions_differ_positive

/-- info: 'Minerva.Affect.ExtensionTransportExamples.strictPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.strictPoint

/-- info: 'Minerva.Affect.ExtensionTransportExamples.strictPoint_strict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.strictPoint_strict

/-- info: 'Minerva.Affect.ExtensionTransportExamples.point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.point

/-- info: 'Minerva.Affect.ExtensionTransportExamples.point_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.point_ne

/-- info: 'Minerva.Affect.ExtensionTransportExamples.singletonPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.singletonPoint

/-- info: 'Minerva.Affect.ExtensionTransportExamples.twisted_transport_strict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.twisted_transport_strict

/-- info: 'Minerva.Affect.ExtensionTransportExamples.identity_not_signed_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.identity_not_signed_map

/-- info: 'Minerva.Affect.ExtensionTransportExamples.swapSignedMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.swapSignedMap

/-- info: 'Minerva.Affect.ExtensionTransportExamples.swapSignedMap_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.swapSignedMap_map

/-- info: 'Minerva.Affect.ExtensionTransportExamples.swap_pure_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.swap_pure_extend

/-- info: 'Minerva.Affect.ExtensionTransportExamples.h_signed_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.h_signed_map

/-- info: 'Minerva.Affect.ExtensionTransportExamples.h_preserves_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.h_preserves_class

/-- info: 'Minerva.Affect.ExtensionTransportExamples.identity_not_preserves_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.identity_not_preserves_class

/-- info: 'Minerva.Affect.ExtensionTransportExamples.into_bottom_constant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.into_bottom_constant

/-- info: 'Minerva.Affect.ExtensionTransportExamples.bottom_not_conjugate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.bottom_not_conjugate

/-- info: 'Minerva.Affect.ExtensionTransportExamples.out_of_bottom_constant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.out_of_bottom_constant

/-- info: 'Minerva.Affect.ExtensionTransportExamples.bottom_not_conjugate_back' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.bottom_not_conjugate_back
