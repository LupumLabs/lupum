import MinervaOrder.FutureEvidenceErasingEquation
import MinervaOrder.FutureEvidenceTailPositive
import MinervaOrder.FutureEvidencePositiveFree
import MinervaOrder.FutureEvidenceDerivationBase

/-!
# The safe chart certifies erasure of return witnesses

This module reads a restriction-closed hereditary chart as a subterminal
negative tail. The functor map of the tail family gives restriction along world
arrows. The tail restriction gives heredity along inclusions. The safe chart of a display `π`
has one tail value exactly at the safe profiles. No separate chart type is
necessary.

Every negative tail maps to the full chart (`toFull`). Pull the displayed W2
family and the constant free family of a value diagram `V` back along that map.
Erasure by a value map `k : X ⟶ V` is then a positive map on the tail exactly
when every profile that carries a tail value is safe. Subterminality is not
used. The theorem holds for every value map. Canonical discard and value
erasure are two instances, so both are positive on the same tails. A tail
admits positive discard exactly when it maps to the safe chart, so the safe
chart is the largest such chart.

On the safe chart, a smaller returned profile inside a larger safe profile is
equal to it. So the return family carries a forward value comparison, and the
W2 family is its free positive family: the canonical identification of carriers
is a positive map in both directions. The two obstructions of the full chart
that `FutureEvidenceReturnWitness` pins at the strict Boolean inclusion
(`ret_no_positiveValueTransport`, `retFamily_not_free`) do not occur on this
chart.

The constant target is pulled back from the full chart. Its transport is the
identity. The proof of necessity tests the returned generator at the inclusion
of its return into an unsafe restriction, at the current endpoint.

Defined: the safe chart and its tail (`chart`, `safeTail`), the maps to the
full chart and to the safe chart (`toFull`, `toChart`), the pulled-back families
(`w2`, `target`), erasure on a tail (`eraseOn`, `erasePositive`), discard and
value erasure on the safe chart (`safeDiscard`, `safeValueErasure`), and the
return family on the safe chart (`retFamily`). Proved: the chart theorem
(`erase_positive_iff`) and its discard forms (`discard_positive_iff`,
`discard_positive_iff_valueErasure`, `discard_positive_iff_toChart`), the
identification with the free family (`freeToW2_map`, `w2ToFree`), and the
Boolean refutation on the full chart (`full_discard_not_positive`).

Placement. This module extends the existing FutureEvidence family and adds no
new family to the flat `MinervaOrder` tree. It is a leaf after
`FutureEvidenceErasingEquation`, `FutureEvidenceTailPositive`,
`FutureEvidencePositiveFree`, and `FutureEvidenceDerivationBase`. As in the
other modules of the family, the namespace is `FutureEvidence` followed by the
rest of the module name.
-/

namespace MinervaOrder.FutureEvidence.SafeChart

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement
open DiscardChart ErasingEquation

universe u

variable {C : Type u} [Category.{u} C] {A X V : C ⥤ Type u} (π : X ⟶ A)

/-! ## The safe chart as a subterminal negative tail -/

/-- The safe chart: one tail value at each safe profile, and none at the other profiles. -/
def chart : (FutureEvidence.diagram A).Elements ⥤ Type u where
  obj z := ULift (PLift (Safe π z.2))
  map f := ↾fun h => ⟨⟨by
    have safe := safe_restrict π _ f.val h.down.down
    change Safe π ((FutureEvidence.diagram A).map f.val _) at safe
    rwa [f.property] at safe⟩⟩

/-- The safe chart is subterminal. -/
theorem chart_subsingleton (z : (FutureEvidence.diagram A).Elements) :
    Subsingleton ((chart π).obj z) :=
  inferInstanceAs (Subsingleton (ULift (PLift (Safe π z.2))))

/-- The safe chart is a negative tail: a profile inside a safe profile is safe. -/
def safeTail : NegativeTail (chart π) where
  restriction := {
    app p := ↾fun h => ⟨⟨safe_of_included π p.2.included h.down.down⟩⟩
    naturality _ _ _ := rfl }
  identity _ _ _ := rfl
  composition _ _ _ := rfl

variable {π}

/-- Every tail maps to the full chart. -/
def toFull {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u} (N : NegativeTail Θ) :
    NegativeMap N (ReturnDisplay.negative A) where
  map := { app _ := ↾fun _ => PUnit.unit, naturality _ _ _ := rfl }
  preserves := rfl

/-- A tail maps to the safe chart when every profile with a tail value is safe. -/
def toChart {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u} (N : NegativeTail Θ)
    (safe : ∀ (c : C) (R : Behavior A c), Θ.obj ⟨c, R⟩ → Safe π R) :
    NegativeMap N (safeTail π) where
  map := {
    app z := ↾fun δ => ⟨⟨safe z.1 z.2 δ⟩⟩
    naturality _ _ _ := rfl }
  preserves := rfl

variable (π)

/-! ## The pulled-back families -/

section Families

variable {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u} (N : NegativeTail Θ)

/-- The displayed W2 family on a tail. -/
noncomputable abbrev w2 :=
  (toFull N).positiveFamily (ReturnDisplay.positiveFamily π)

/-- The constant free family of `V` on a tail, with identity transport. -/
noncomputable abbrev target (V : C ⥤ Type u) :=
  (toFull N).positiveFamily (PositiveFamily.constant (ReturnDisplay.negative A)
    (monad.free.obj (OrdinaryAgreement.values V)))

/-- Erasure by a value map, read on a tail. -/
noncomputable abbrev eraseOn (k : X ⟶ V) :=
  (Algebra.reindex (totalNatTrans (toFull N).map)).map (erase π k)

end Families

/-! ## The square on the full chart -/

private theorem family_cast_heq {D : Type u} [Category.{u} D] {F G : D ⥤ Type u}
    (same : F = G) (x : D) (v : F.obj x) : (eqToHom same).app x v ≍ v := by
  subst same
  rfl

private theorem context_ext {Y : C ⥤ Type u} (θ : Y ⟶ totalFunctor (ReturnDisplay.tail A))
    {x : Y.Elements} {R S : Behavior (ReturnDisplay.totalFamily π) ((CategoryOfElements.map θ).obj x)}
    (same : ∀ (y : Y.Elements) (f : x ⟶ y),
      R.app ((CategoryOfElements.map θ).map f) = S.app ((CategoryOfElements.map θ).map f)) :
    R = S := by
  have eq : R.precompose (CategoryOfElements.map θ) =
      S.precompose (CategoryOfElements.map θ) := Behavior.ext same
  have lifted := congrArg (fun v => v.extendContext θ) eq
  simpa only [Behavior.extendContext_precompose] using lifted

set_option backward.isDefEq.respectTransparency false in
/-- If the larger profile is the return of the same value, transport sends the returned
generator to the returned generator. -/
theorem transport_pure (x : (tailContext (ReturnDisplay.tail A)).Elements)
    (w : (ReturnDisplay.lowerFamily π).obj x)
    (upper : x.2.1.upper = Behavior.pure (π.app x.1 w.val)) :
    (ReturnDisplay.positiveTransport π).f.app x (Behavior.pure w) =
      Behavior.pure (B := ReturnDisplay.totalFamily π)
        (⟨w.val, upper⟩ : (ReturnDisplay.upperFamily π).obj x) := by
  apply context_ext π (largerTail (ReturnDisplay.tail A))
  intro y f
  apply Finset.ext
  intro b
  rw [ReturnDisplay.positiveTransport_future, Behavior.pure_app_mem]
  constructor
  · rintro ⟨w', hw', same⟩
    have moved := (Behavior.pure_app_mem w _ w').mp hw'
    apply Subtype.ext
    exact same.symm.trans (congrArg Subtype.val moved)
  · intro same
    refine ⟨(ReturnDisplay.totalFamily π).map
      ((CategoryOfElements.map (smallerTail (ReturnDisplay.tail A) (ReturnDisplay.negative A))).map f) w,
      (Behavior.pure_app_mem w _ _).mpr rfl, ?_⟩
    exact (congrArg Subtype.val same).symm

/-- The future arrow of the inclusion context over a base arrow. -/
def liftArrow (x : (tailContext (ReturnDisplay.tail A)).Elements)
    {e : ((Functor.const C).obj PUnit).Elements}
    (g : (CategoryOfElements.map (baseMap A)).obj
      ((CategoryOfElements.map (largerTail (ReturnDisplay.tail A))).obj x) ⟶ e) :
    x ⟶ (⟨e.1, (tailContext (ReturnDisplay.tail A)).map g.val x.2⟩ :
      (tailContext (ReturnDisplay.tail A)).Elements) :=
  CategoryOfElements.homMk _ _ g.val rfl

set_option backward.isDefEq.respectTransparency false in
/-- If the larger profile of an inclusion is safe, erasure commutes with witness transport at
that inclusion, for every input. -/
theorem erase_transport (k : X ⟶ V) (x : (tailContext (ReturnDisplay.tail A)).Elements)
    (safe : Safe π x.2.1.upper)
    (v : (ReturnDisplay.positiveMotive π).A.obj
      ((CategoryOfElements.map (smallerTail (ReturnDisplay.tail A) (ReturnDisplay.negative A))).obj x)) :
    (erase π k).f.app ((CategoryOfElements.map (largerTail (ReturnDisplay.tail A))).obj x)
        ((ReturnDisplay.positiveTransport π).f.app x v) =
      (erase π k).f.app
        ((CategoryOfElements.map (smallerTail (ReturnDisplay.tail A) (ReturnDisplay.negative A))).obj x) v := by
  apply Behavior.ext
  intro e g
  apply Finset.ext
  intro b
  rw [mem_erase, mem_erase]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨w', hw', same⟩ := (ReturnDisplay.positiveTransport_future π (liftArrow x g) v w).mp hw
    exact ⟨w', hw', by rw [same]⟩
  · rintro ⟨w, hw, rfl⟩
    have lower := w.property
    change x.2.1.lower.restrict g.val = Behavior.pure (π.app e.1 w.val) at lower
    have member : π.app e.1 w.val ∈ x.2.1.upper.app g.val := by
      apply x.2.1.included e.1 g.val
      rw [← restrict_current, lower, Behavior.pure_current]
      exact Finset.mem_singleton_self _
    let w' : (ReturnDisplay.upperFamily π).obj
        (⟨e.1, (tailContext (ReturnDisplay.tail A)).map g.val x.2⟩ :
          (tailContext (ReturnDisplay.tail A)).Elements) :=
      ⟨w.val, safe _ g.val w.val member⟩
    exact ⟨w', (ReturnDisplay.positiveTransport_future π (liftArrow x g) v w').mpr ⟨w, hw, rfl⟩,
      rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- Include the return of a current displayed value into a profile that is not that return.
At this inclusion the returned generator separates the two sides of the square. -/
theorem erase_transport_ne (k : X ⟶ V) {d : C} (R : Behavior A d) (y : X.obj d)
    (member : π.app d y ∈ R.app (𝟙 d)) (different : R ≠ Behavior.pure (π.app d y)) :
    let x : (tailContext (ReturnDisplay.tail A)).Elements :=
      ⟨d, ⟨⟨Behavior.pure (π.app d y), R,
        DependentExtension.singleton_included R (π.app d y) member⟩, PUnit.unit⟩⟩
    (erase π k).f.app ((CategoryOfElements.map (largerTail (ReturnDisplay.tail A))).obj x)
        ((ReturnDisplay.positiveTransport π).f.app x
          (Behavior.pure (B := ReturnDisplay.totalFamily π) ⟨y, rfl⟩)) ≠
      (erase π k).f.app
        ((CategoryOfElements.map (smallerTail (ReturnDisplay.tail A) (ReturnDisplay.negative A))).obj x)
          (Behavior.pure (B := ReturnDisplay.totalFamily π) ⟨y, rfl⟩) := by
  intro x same
  let g := 𝟙 ((CategoryOfElements.map (baseMap A)).obj
    ((CategoryOfElements.map (largerTail (ReturnDisplay.tail A))).obj x))
  have nonempty := (erase_nonempty_iff π k
    ((CategoryOfElements.map (smallerTail (ReturnDisplay.tail A) (ReturnDisplay.negative A))).obj x)
    (Behavior.pure (B := ReturnDisplay.totalFamily π) ⟨y, rfl⟩) g).mpr
      ⟨_, (Behavior.pure_app_mem _ _ _).mpr rfl⟩
  rw [← same, erase_nonempty_iff] at nonempty
  obtain ⟨w, hw⟩ := nonempty
  obtain ⟨w', hw', value⟩ := (ReturnDisplay.positiveTransport_future π (liftArrow x g) _ w).mp hw
  have hw'' := (Behavior.pure_app_mem _ _ _).mp hw'
  have upper := w.property
  change R.restrict (𝟙 d) = Behavior.pure (π.app d w.val) at upper
  rw [restrict_id, ← value, hw''] at upper
  apply different
  rw [upper]
  exact congrArg (fun z => Behavior.pure (π.app d z)) (X.map_id_apply _ _)

/-! ## The chart theorem -/

section Chart

variable {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u} (N : NegativeTail Θ)

private theorem cast_id {P : Algebra (totalFunctor (ReturnDisplay.tail A)).Elements}
    (x : (tailContext Θ).Elements)
    (v : (reindex (smallerTail Θ N ≫ totalNatTrans (toFull N).map) P.A).obj x) :
    (eqToHom (congrArg (fun f => reindex f P.A) (toFull N).smaller_square.symm)).app x v = v :=
  eq_of_heq (family_cast_heq _ x v)

/-- If every profile with a tail value is safe, erasure is a positive map on the tail. -/
noncomputable def erasePositive (k : X ⟶ V)
    (safe : ∀ (c : C) (R : Behavior A c), Θ.obj ⟨c, R⟩ → Safe π R) :
    PositiveMap (w2 π N) (target N V) where
  map := eraseOn π N k
  preserves := by
    apply Monad.Algebra.Hom.ext
    apply NatTrans.ext
    funext x
    apply ConcreteCategory.hom_ext
    intro v
    change (NegativeMap.positiveTransport (toFull N)
        (PositiveFamily.constant (ReturnDisplay.negative A)
          (monad.free.obj (OrdinaryAgreement.values V))).transport).f.app x
        ((erase π k).f.app _ v) =
      (erase π k).f.app _ ((NegativeMap.positiveTransport (toFull N)
        (ReturnDisplay.positiveFamily π).transport).f.app x v)
    rw [NegativeMap.positiveTransport_apply, NegativeMap.positiveTransport_apply, cast_id, cast_id]
    exact (erase_transport π k ((CategoryOfElements.map (toFull N).onTail).obj x)
      (safe x.1 x.2.1.upper x.2.2) v).symm

/-- The chart theorem. For every negative tail and every value map, erasure is a positive map
exactly when every profile with a tail value is safe. -/
theorem erase_positive_iff (k : X ⟶ V) :
    (∃ m : PositiveMap (w2 π N) (target N V), m.map = eraseOn π N k) ↔
      ∀ (c : C) (R : Behavior A c), Θ.obj ⟨c, R⟩ → Safe π R := by
  constructor
  · rintro ⟨m, hm⟩ c R δ
    by_contra notSafe
    simp only [Safe, not_forall] at notSafe
    obtain ⟨d, f, y, member, different⟩ := notSafe
    let source : (FutureEvidence.diagram A).Elements := ⟨c, R⟩
    let z : (FutureEvidence.diagram A).Elements := ⟨d, R.restrict f⟩
    let arrow : source ⟶ z := CategoryOfElements.homMk _ _ f rfl
    have current : π.app d y ∈ (R.restrict f).app (𝟙 d) := by
      rw [restrict_current]
      exact member
    let x : (tailContext Θ).Elements :=
      ⟨d, ⟨⟨Behavior.pure (π.app d y), R.restrict f,
        DependentExtension.singleton_included _ _ current⟩, Θ.map arrow δ⟩⟩
    have square := m.preserves_apply x (Behavior.pure (B := ReturnDisplay.totalFamily π) ⟨y, rfl⟩)
    rw [hm] at square
    change (NegativeMap.positiveTransport (toFull N)
        (PositiveFamily.constant (ReturnDisplay.negative A)
          (monad.free.obj (OrdinaryAgreement.values V))).transport).f.app x
        ((erase π k).f.app _ _) =
      (erase π k).f.app _ ((NegativeMap.positiveTransport (toFull N)
        (ReturnDisplay.positiveFamily π).transport).f.app x _) at square
    rw [NegativeMap.positiveTransport_apply, NegativeMap.positiveTransport_apply, cast_id,
      cast_id] at square
    exact erase_transport_ne π k (R.restrict f) y current different square.symm
  · intro safe
    exact ⟨erasePositive π N k safe, rfl⟩

/-- Canonical discard is positive on a tail exactly when every profile with a tail value is
safe. -/
theorem discard_positive_iff :
    (∃ m : PositiveMap (w2 π N) (target N ((Functor.const C).obj PUnit)),
        m.map = eraseOn π N (toUnit X)) ↔
      ∀ (c : C) (R : Behavior A c), Θ.obj ⟨c, R⟩ → Safe π R :=
  erase_positive_iff π N (toUnit X)

/-- Value erasure is positive on a tail exactly when every profile with a tail value is
safe. -/
theorem valueErasure_positive_iff :
    (∃ m : PositiveMap (w2 π N) (target N X), m.map = eraseOn π N (𝟙 X)) ↔
      ∀ (c : C) (R : Behavior A c), Θ.obj ⟨c, R⟩ → Safe π R :=
  erase_positive_iff π N (𝟙 X)

/-- Discard and value erasure are positive on the same tails. -/
theorem discard_positive_iff_valueErasure :
    (∃ m : PositiveMap (w2 π N) (target N ((Functor.const C).obj PUnit)),
        m.map = eraseOn π N (toUnit X)) ↔
      ∃ m : PositiveMap (w2 π N) (target N X), m.map = eraseOn π N (𝟙 X) :=
  (discard_positive_iff π N).trans (valueErasure_positive_iff π N).symm

/-- A tail admits positive discard exactly when it maps to the safe chart. -/
theorem discard_positive_iff_toChart :
    (∃ m : PositiveMap (w2 π N) (target N ((Functor.const C).obj PUnit)),
        m.map = eraseOn π N (toUnit X)) ↔ Nonempty (NegativeMap N (safeTail π)) := by
  rw [discard_positive_iff]
  constructor
  · intro safe
    exact ⟨toChart N safe⟩
  · rintro ⟨h⟩ c R δ
    exact (h.map.app ⟨c, R⟩ δ).down.down

end Chart

/-- Canonical discard on the safe chart. -/
noncomputable def safeDiscard :
    PositiveMap (w2 π (safeTail π)) (target (safeTail π) ((Functor.const C).obj PUnit)) :=
  erasePositive π (safeTail π) (toUnit X) (fun _ _ h => h.down.down)

/-- Value erasure on the safe chart. -/
noncomputable def safeValueErasure : PositiveMap (w2 π (safeTail π)) (target (safeTail π) X) :=
  erasePositive π (safeTail π) (𝟙 X) (fun _ _ h => h.down.down)

/-- For the Boolean model over a world category with an object `c`, discard is not positive on
the full chart. -/
theorem full_discard_not_positive (c : C) :
    ¬ ∃ m : PositiveMap (w2 (𝟙 UnrestrictedAssociativity.Values)
          (ReturnDisplay.negative UnrestrictedAssociativity.Values))
        (target (ReturnDisplay.negative UnrestrictedAssociativity.Values) ((Functor.const C).obj PUnit)),
      m.map = eraseOn (𝟙 UnrestrictedAssociativity.Values)
        (ReturnDisplay.negative UnrestrictedAssociativity.Values) (toUnit _) := by
  intro positive
  have safe := (discard_positive_iff _ _).mp positive c (UnrestrictedAssociativity.pair c) PUnit.unit
  exact pair_not_thin c (thin_of_safe _ safe)

/-- For the identity display the safe chart is the thin chart. -/
theorem chart_id_obj (z : (FutureEvidence.diagram A).Elements) :
    Nonempty ((chart (𝟙 A)).obj z) ↔ Thin z.2 :=
  ⟨fun ⟨h⟩ => thin_of_safe _ h.down.down, fun h => ⟨⟨⟨safe_of_thin _ h⟩⟩⟩⟩

/-! ## The free positive family of returns on the safe chart -/

/-- The return-witness family on the safe chart. -/
abbrev retSafe : (totalFunctor (chart π)).Elements ⥤ Type u :=
  reindex (totalNatTrans (toFull (safeTail π)).map) (ReturnDisplay.totalFamily π)

set_option backward.isDefEq.respectTransparency false in
/-- A return inside a safe profile is that profile, so witnesses move forward. -/
def retTransport : PositiveValueTransport (safeTail π) (retSafe π) where
  app x := ↾fun w => ⟨w.val, by
    have lower := w.property
    change x.2.1.lower = Behavior.pure (π.app x.1 w.val) at lower
    apply Safe.eq_pure x.2.2.down.down
    apply x.2.1.included x.1 (𝟙 x.1)
    rw [lower, Behavior.pure_current]
    exact Finset.mem_singleton_self _⟩
  naturality _ _ _ := rfl

/-- The return family is a positive value family on the safe chart. -/
def retFamily : PositiveValueFamily (safeTail π) (retSafe π) where
  transport := retTransport π
  identity := (PositiveValueTransport.identity_apply_iff _).mpr (fun _ _ => HEq.rfl)
  composition := by
    apply (PositiveValueTransport.composition_apply_iff _).mpr
    intro x v
    rfl

/-- The generator map of the W2 family on the safe chart. -/
noncomputable def generatorMap : PositiveValueMap (retFamily π) (w2 π (safeTail π)).toValue where
  map := Functor.whiskerLeft (CategoryOfElements.map (totalNatTrans (toFull (safeTail π)).map))
    (unit (ReturnDisplay.totalFamily π))
  preserves := by
    apply NatTrans.ext
    funext x
    apply ConcreteCategory.hom_ext
    intro w
    change (NegativeMap.positiveTransport (toFull (safeTail π))
        (ReturnDisplay.positiveFamily π).transport).f.app x
          (Behavior.pure (B := ReturnDisplay.totalFamily π) w) =
      Behavior.pure (B := ReturnDisplay.totalFamily π) ((retTransport π).app x w)
    rw [NegativeMap.positiveTransport_apply, cast_id (safeTail π)]
    exact transport_pure π ((CategoryOfElements.map (toFull (safeTail π)).onTail).obj x) w _

/-- The canonical identification of the free family with the W2 family is positive. -/
noncomputable def freeToW2 : PositiveMap (retFamily π).free (w2 π (safeTail π)) :=
  (generatorMap π).extend

/-- The identification is the inverse of the free reindexing isomorphism. -/
theorem freeToW2_map :
    (freeToW2 π).map =
      ((Algebra.freeReindex (totalNatTrans (toFull (safeTail π)).map)).app
        (ReturnDisplay.totalFamily π)).inv := by
  apply (Algebra.homEquiv (retSafe π) _).injective
  rw [Algebra.homEquiv_apply, Algebra.homEquiv_apply]
  refine (congrArg PositiveValueMap.map (PositiveValueMap.generators_extend (generatorMap π))).trans ?_
  apply NatTrans.ext
  funext x
  apply ConcreteCategory.hom_ext
  intro w
  exact (Behavior.extendContext_pure (B := ReturnDisplay.totalFamily π)
    (totalNatTrans (toFull (safeTail π)).map) x w).symm

/-- The inverse identification is positive too. -/
noncomputable def w2ToFree : PositiveMap (w2 π (safeTail π)) (retFamily π).free :=
  (freeToW2 π).symmOfIso
    ((Algebra.freeReindex (totalNatTrans (toFull (safeTail π)).map)).app
      (ReturnDisplay.totalFamily π)).symm
    (freeToW2_map π).symm

end MinervaOrder.FutureEvidence.SafeChart

/-- info: 'MinervaOrder.FutureEvidence.SafeChart.chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeChart.chart

/-- info: 'MinervaOrder.FutureEvidence.SafeChart.chart_subsingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeChart.chart_subsingleton

/-- info: 'MinervaOrder.FutureEvidence.SafeChart.safeTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeChart.safeTail

/-- info: 'MinervaOrder.FutureEvidence.SafeChart.toFull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeChart.toFull

/-- info: 'MinervaOrder.FutureEvidence.SafeChart.toChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeChart.toChart

/-- info: 'MinervaOrder.FutureEvidence.SafeChart.w2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeChart.w2

/-- info: 'MinervaOrder.FutureEvidence.SafeChart.target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeChart.target

/-- info: 'MinervaOrder.FutureEvidence.SafeChart.eraseOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeChart.eraseOn

/-- info: 'MinervaOrder.FutureEvidence.SafeChart.transport_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeChart.transport_pure

/-- info: 'MinervaOrder.FutureEvidence.SafeChart.liftArrow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeChart.liftArrow

/-- info: 'MinervaOrder.FutureEvidence.SafeChart.erase_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeChart.erase_transport

/-- info: 'MinervaOrder.FutureEvidence.SafeChart.erase_transport_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeChart.erase_transport_ne

/-- info: 'MinervaOrder.FutureEvidence.SafeChart.erasePositive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeChart.erasePositive

/-- info: 'MinervaOrder.FutureEvidence.SafeChart.erase_positive_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeChart.erase_positive_iff

/-- info: 'MinervaOrder.FutureEvidence.SafeChart.discard_positive_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeChart.discard_positive_iff

/-- info: 'MinervaOrder.FutureEvidence.SafeChart.valueErasure_positive_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeChart.valueErasure_positive_iff

/-- info: 'MinervaOrder.FutureEvidence.SafeChart.discard_positive_iff_valueErasure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeChart.discard_positive_iff_valueErasure

/-- info: 'MinervaOrder.FutureEvidence.SafeChart.discard_positive_iff_toChart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeChart.discard_positive_iff_toChart

/-- info: 'MinervaOrder.FutureEvidence.SafeChart.safeDiscard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeChart.safeDiscard

/-- info: 'MinervaOrder.FutureEvidence.SafeChart.safeValueErasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeChart.safeValueErasure

/-- info: 'MinervaOrder.FutureEvidence.SafeChart.full_discard_not_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeChart.full_discard_not_positive

/-- info: 'MinervaOrder.FutureEvidence.SafeChart.chart_id_obj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeChart.chart_id_obj

/-- info: 'MinervaOrder.FutureEvidence.SafeChart.retSafe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeChart.retSafe

/-- info: 'MinervaOrder.FutureEvidence.SafeChart.retTransport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeChart.retTransport

/-- info: 'MinervaOrder.FutureEvidence.SafeChart.retFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeChart.retFamily

/-- info: 'MinervaOrder.FutureEvidence.SafeChart.generatorMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeChart.generatorMap

/-- info: 'MinervaOrder.FutureEvidence.SafeChart.freeToW2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeChart.freeToW2

/-- info: 'MinervaOrder.FutureEvidence.SafeChart.freeToW2_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeChart.freeToW2_map

/-- info: 'MinervaOrder.FutureEvidence.SafeChart.w2ToFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeChart.w2ToFree
