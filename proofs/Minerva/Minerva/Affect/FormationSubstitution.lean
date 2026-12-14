import Minerva.Affect.Formation

/-! Smart value substitution with explicit signed and free-algebra comparisons. -/

namespace Minerva.Affect.Formation

open CategoryTheory MinervaOrder FunctorToTypesSlice RestrictedEvidence
open FutureEvidence Refinement DependentExtension

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}

private def substituteStep {source target : Tail A} (value : Value target) :
    Substitution source target → Value source :=
  match value with
  | .constant _ B => fun _ => .constant source B
  | .member _ => fun _ => .member source
  | .record B => fun h => .subst h (.record B)
  | .controlledRecord view => fun h => .subst h (.controlledRecord view)
  | .stable descriptor V => fun h => .stable (h.comp descriptor) V
  | .subst g value => fun h => .subst (h.comp g) value

/-- One smart step preserves identity and keeps unsupported normalization residual. -/
def Value.substitute {source target : Tail A} (h : Substitution source target) :
    Value target → Value source :=
  match h with
  | .id _ => fun value => value
  | h => fun value => substituteStep value h

theorem Value.substitute_id {tail : Tail A} (value : Value tail) :
    value.substitute (.id tail) = value := rfl

theorem Value.substitute_constant {source target : Tail A}
    (h : Substitution source target) (B : C ⥤ Type u) :
    (Value.constant target B).substitute h = .constant source B := by
  cases h <;> rfl

theorem Value.substitute_member {source target : Tail A}
    (h : Substitution source target) :
    (Value.member target).substitute h = .member source := by
  cases h <;> rfl

/-- Smart codes have exactly the structural pullback interpretation. -/
theorem Value.substitute_interpret {source target : Tail A}
    (h : Substitution source target) (value : Value target) :
    (value.substitute h).interpret =
      reindex (totalNatTrans h.interpret.map) value.interpret := by
  cases h <;> cases value <;> rfl

theorem Value.substitute_composition {source middle target : Tail A}
    (h : Substitution source middle) (k : Substitution middle target) (value : Value target) :
    ((value.substitute k).substitute h).interpret = (value.substitute (h.comp k)).interpret := by
  rw [Value.substitute_interpret, Value.substitute_interpret, Value.substitute_interpret]
  rfl

private theorem family_cast_heq {K : Type u} [Category.{u} K] {B D : K ⥤ Type u}
    (same : B = D) (x : K) (v : B.obj x) : (eqToHom same).app x v ≍ v := by
  subst D
  rfl

private def constantComparison {source target : Tail A}
    (h : Substitution source target) (B : C ⥤ Type u) :
    PositiveValueMap (Value.constant source B).family
      (ValuePullback.pullFamily h.interpret (Value.constant target B).family) where
  map := eqToHom (rfl : (Value.constant source B).interpret =
    reindex (totalNatTrans h.interpret.map) (Value.constant target B).interpret)
  preserves := by ext x v; rfl

private def memberComparison {source target : Tail A}
    (h : Substitution source target) :
    PositiveValueMap (Value.member source).family
      (ValuePullback.pullFamily h.interpret (Value.member target).family) where
  map := eqToHom (rfl : (Value.member source).interpret =
    reindex (totalNatTrans h.interpret.map) (Value.member target).interpret)
  preserves := by
    ext x v
    apply Subtype.ext
    rfl

private def stableComparison {source target : Tail A} {D : Type u}
    (h : Substitution source target)
    (d : Substitution target (.constant ((Functor.const C).obj D))) (V : D → Type u) :
    PositiveValueMap (Value.stable (h.comp d) V).family
      (ValuePullback.pullFamily h.interpret (Value.stable d V).family) where
  map := eqToHom (rfl : (Value.stable (h.comp d) V).interpret =
    reindex (totalNatTrans h.interpret.map) (Value.stable d V).interpret)
  preserves := by
    ext x v
    change (ValuePullback.pullTransport h.interpret
      (StableAppend.positiveValueFamily d.interpret V).transport).app x v =
        (StableAppend.positiveValueFamily (h.comp d).interpret V).transport.app x v
    let moved := (eqToHom (congrArg (fun f => reindex f (Value.stable d V).interpret)
      h.interpret.smaller_square.symm)).app x v
    have first := heq_of_eq (ValuePullback.pullTransport_apply h.interpret
      (StableAppend.positiveValueFamily d.interpret V).transport x v)
    have target := heq_of_eq (StableAppend.positive_transport d.interpret V
      ((CategoryOfElements.map h.interpret.onTail).obj x) moved)
    have source := heq_of_eq (StableAppend.positive_transport (h.comp d).interpret V x v)
    exact eq_of_heq ((first.trans (target.trans ((cast_heq _ _).trans
      (family_cast_heq (congrArg (fun f => reindex f (Value.stable d V).interpret)
        h.interpret.smaller_square.symm) x v)))).trans
          (source.trans (cast_heq _ _)).symm)

private def stepComparison {source target : Tail A} (value : Value target) :
    (h : Substitution source target) →
      PositiveValueMap (substituteStep value h).family
        (ValuePullback.pullFamily h.interpret value.family) :=
  match value with
  | .constant _ B => fun h => constantComparison h B
  | .member _ => fun h => memberComparison h
  | .record B => fun h => PositiveValueMap.id (Value.subst h (.record B)).family
  | .controlledRecord view => fun h => PositiveValueMap.id (Value.subst h (.controlledRecord view)).family
  | .stable descriptor V => fun h => stableComparison h descriptor V
  | .subst g value => fun h => ValuePullback.compositionInverse h.interpret g.interpret value.family

/-- Normalization respects the independently specified positive transport. -/
def Value.substituteComparison {source target : Tail A} (h : Substitution source target)
    (value : Value target) :
    PositiveValueMap (value.substitute h).family
      (ValuePullback.pullFamily h.interpret value.family) := by
  cases h with
  | id _ => exact ValuePullback.identityInverse value.family
  | fst _ right => exact stepComparison value (.fst _ right)
  | snd left _ => exact stepComparison value (.snd left _)
  | pair f g => exact stepComparison value (.pair f g)
  | comp f g => exact stepComparison value (.comp f g)
  | constant f => exact stepComparison value (.constant f)
  | lengths view => exact stepComparison value (.lengths view)
  | bound => exact stepComparison value .bound
  | selected => exact stepComparison value .selected
  | zeroSelection => exact stepComparison value .zeroSelection
  | fullSelection => exact stepComparison value .fullSelection

theorem Value.substituteComparison_map {source target : Tail A}
    (h : Substitution source target) (value : Value target) :
    (value.substituteComparison h).map = eqToHom (value.substitute_interpret h) := by
  cases h <;> cases value <;> rfl

private def inverseValueComparison
    {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u} {N : NegativeTail Θ}
    {B D : (totalFunctor Θ).Elements ⥤ Type u}
    (F : PositiveValueFamily N B) (G : PositiveValueFamily N D) (same : B = D)
    (forward : PositiveValueMap F G) (map : forward.map = eqToHom same) :
    PositiveValueMap G F where
  map := eqToHom same.symm
  preserves := by
    subst D
    ext x v
    have law := forward.preserves_apply x v
    rw [map] at law
    exact law.symm

/-- The inverse compares child carriers and does not invert the parent substitution. -/
def Value.substituteInverseComparison {source target : Tail A}
    (h : Substitution source target) (value : Value target) :
    PositiveValueMap (ValuePullback.pullFamily h.interpret value.family)
      (value.substitute h).family :=
  inverseValueComparison _ _ (value.substitute_interpret h)
    (value.substituteComparison h) (value.substituteComparison_map h)

theorem Value.substituteInverseComparison_map {source target : Tail A}
    (h : Substitution source target) (value : Value target) :
    (value.substituteInverseComparison h).map =
      eqToHom (value.substitute_interpret h).symm := rfl

private theorem whiskerLeft_cast {K : Type u} [Category.{u} K] {X Y : K ⥤ Type u}
    (h : X ⟶ Y) {B D : Y.Elements ⥤ Type u} (same : B = D) :
    Functor.whiskerLeft (CategoryOfElements.map h) (eqToHom same) =
      eqToHom (congrArg (fun F => reindex h F) same) := by
  subst D
  rfl

private theorem cast_four {K : Type (u + 1)} [Category.{u} K] {W X Y Z T : K}
    (p : W = X) (q : X = Y) (r : Y = Z) (s : Z = T) :
    eqToHom p ≫ eqToHom q ≫ eqToHom r ≫ eqToHom s =
      eqToHom (p.trans (q.trans (r.trans s))) := by
  simp only [eqToHom_trans]

/-- Signed normalization composes at the literal parent image and its child comparisons. -/
def Value.substituteComposition {source middle target : Tail A}
    (h : Substitution source middle) (k : Substitution middle target) (value : Value target) :
    PositiveValueMap ((value.substitute k).substitute h).family
      (value.substitute (h.comp k)).family :=
  ((value.substitute k).substituteComparison h).comp
    ((ValuePullback.pullMap h.interpret (value.substituteComparison k)).comp
      ((ValuePullback.compositionComparison h.interpret k.interpret value.family).comp
        (value.substituteInverseComparison (h.comp k))))

theorem Value.substituteComposition_map {source middle target : Tail A}
    (h : Substitution source middle) (k : Substitution middle target) (value : Value target) :
    (value.substituteComposition h k).map = eqToHom (value.substitute_composition h k) := by
  change ((value.substitute k).substituteComparison h).map ≫
      (Functor.whiskerLeft (CategoryOfElements.map (totalNatTrans h.interpret.map))
        (value.substituteComparison k).map ≫
          (eqToHom (ValuePullback.reindex_comp h.interpret k.interpret value.interpret) ≫
            (value.substituteInverseComparison (h.comp k)).map)) = _
  rw [Value.substituteComparison_map, Value.substituteComparison_map,
    Value.substituteInverseComparison_map, whiskerLeft_cast]
  exact cast_four ((value.substitute k).substitute_interpret h)
    (congrArg (fun D => reindex (totalNatTrans h.interpret.map) D)
      (value.substitute_interpret k))
    (ValuePullback.reindex_comp h.interpret k.interpret value.interpret)
    (value.substitute_interpret (h.comp k)).symm

def Value.substituteCompositionInverse {source middle target : Tail A}
    (h : Substitution source middle) (k : Substitution middle target) (value : Value target) :
    PositiveValueMap (value.substitute (h.comp k)).family
      ((value.substitute k).substitute h).family :=
  inverseValueComparison _ _ (value.substitute_composition h k)
    (value.substituteComposition h k) (value.substituteComposition_map h k)

theorem Value.substituteCompositionInverse_map {source middle target : Tail A}
    (h : Substitution source middle) (k : Substitution middle target) (value : Value target) :
    (value.substituteCompositionInverse h k).map =
      eqToHom (value.substitute_composition h k).symm := rfl

theorem Value.substituteComposition_left_inverse {source middle target : Tail A}
    (h : Substitution source middle) (k : Substitution middle target) (value : Value target) :
    (value.substituteComposition h k).comp (value.substituteCompositionInverse h k) =
      PositiveValueMap.id ((value.substitute k).substitute h).family := by
  apply PositiveValueMap.ext
  change (value.substituteComposition h k).map ≫
    (value.substituteCompositionInverse h k).map = 𝟙 _
  simp only [Value.substituteComposition_map, Value.substituteCompositionInverse_map,
    eqToHom_trans, eqToHom_refl]

theorem Value.substituteComposition_right_inverse {source middle target : Tail A}
    (h : Substitution source middle) (k : Substitution middle target) (value : Value target) :
    (value.substituteCompositionInverse h k).comp (value.substituteComposition h k) =
      PositiveValueMap.id (value.substitute (h.comp k)).family := by
  apply PositiveValueMap.ext
  change (value.substituteCompositionInverse h k).map ≫
    (value.substituteComposition h k).map = 𝟙 _
  simp only [Value.substituteCompositionInverse_map, Value.substituteComposition_map,
    eqToHom_trans, eqToHom_refl]

private theorem reindex_cast_pure {K : Type u} [Category.{u} K] {T U : K ⥤ Type u}
    {α β : T ⟶ U} (same : α = β) (B : U.Elements ⥤ Type u) (x : T.Elements)
    (v : B.obj ((CategoryOfElements.map α).obj x)) :
    (eqToHom (congrArg (fun f => reindex f (FutureEvidence.diagram B)) same)).app x
        (Behavior.pure v) =
      Behavior.pure (B := B)
        ((eqToHom (congrArg (fun f => reindex f B) same)).app x v) := by
  subst β
  rfl

private noncomputable def freeReindexPositive
    {Θ Ψ : (FutureEvidence.diagram A).Elements ⥤ Type u}
    {N : NegativeTail Θ} {M : NegativeTail Ψ}
    {B : (totalFunctor Ψ).Elements ⥤ Type u}
    (h : NegativeMap N M) (F : PositiveValueFamily M B) :
    PositiveMap (ValuePullback.pullFamily h F).free (h.positiveFamily F.free) where
  map := ((Algebra.freeReindex (totalNatTrans h.map)).app B).inv
  preserves := by
    apply Algebra.reindex_free_hom_ext (smallerTail Θ N)
      (CategoryOfElements.map (totalNatTrans h.map) ⋙ B)
    intro x v
    change (h.positiveFamily F.free).transport.f.app x
        ((Behavior.pure (B := reindex (totalNatTrans h.map) B) v).extendContext
          (totalNatTrans h.map)) =
      (((ValuePullback.pullFamily h F).transport.free.f.app x (Behavior.pure v)).extendContext
        (totalNatTrans h.map))
    have first := Behavior.extendContext_pure (totalNatTrans h.map)
      ((CategoryOfElements.map (smallerTail Θ N)).obj x) v
    have pulled := NegativeMap.positiveTransport_apply h F.free.transport x
      (Behavior.pure (B := B) v)
    have moved := reindex_cast_pure h.smaller_square.symm B x v
    let w := (eqToHom (congrArg (fun f => reindex f B) h.smaller_square.symm)).app x v
    have target := F.transport.free_pure ((CategoryOfElements.map h.onTail).obj x) w
    have values := ValuePullback.pullTransport_apply h F.transport x v
    have source := (ValuePullback.pullFamily h F).transport.free_pure x v
    have last := Behavior.extendContext_pure (totalNatTrans h.map)
      ((CategoryOfElements.map (largerTail Θ)).obj x)
      ((ValuePullback.pullFamily h F).transport.app x v)
    exact (congrArg ((h.positiveFamily F.free).transport.f.app x) first).trans
      (pulled.trans ((congrArg (F.free.transport.f.app
        ((CategoryOfElements.map h.onTail).obj x)) moved).trans
          (target.trans ((congrArg (Behavior.pure (B := B)) values.symm).trans
            (last.symm.trans (congrArg
              (Behavior.extendContext (totalNatTrans h.map)) source.symm))))))

private noncomputable def freeReindexInversePositive
    {Θ Ψ : (FutureEvidence.diagram A).Elements ⥤ Type u}
    {N : NegativeTail Θ} {M : NegativeTail Ψ}
    {B : (totalFunctor Ψ).Elements ⥤ Type u}
    (h : NegativeMap N M) (F : PositiveValueFamily M B) :
    PositiveMap (h.positiveFamily F.free) (ValuePullback.pullFamily h F).free where
  map := ((Algebra.freeReindex (totalNatTrans h.map)).app B).hom
  preserves := by
    have key := (freeReindexPositive h F).preserves
    let comparison := ((Algebra.freeReindex (totalNatTrans h.map)).app B).symm
    change (Algebra.reindex (smallerTail Θ N)).map comparison.inv ≫
        (ValuePullback.pullFamily h F).free.transport =
      (h.positiveFamily F.free).transport ≫
        (Algebra.reindex (largerTail Θ)).map comparison.inv
    refine (((Algebra.reindex (smallerTail Θ N)).mapIso comparison).inv_comp_eq).mpr ?_
    exact (((Algebra.reindex (largerTail Θ)).mapIso comparison).eq_comp_inv).mpr key.symm

/-- Value formation and computation substitution compare through the actual free reindexing. -/
noncomputable def Value.freeComparison {source target : Tail A}
    (h : Substitution source target) (value : Value target) :
    (Computation.free (value.substitute h)).interpret ≅
      (Computation.subst h (.free value)).interpret :=
  monad.free.mapIso (eqToIso (value.substitute_interpret h)) ≪≫
    ((Algebra.freeReindex (totalNatTrans h.interpret.map)).app value.interpret).symm

theorem Value.freeComparison_forward {source target : Tail A}
    (h : Substitution source target) (value : Value target)
    (x : (totalFunctor source.context).Elements) (R : Behavior (value.substitute h).interpret x) :
    (value.freeComparison h).hom.f.app x R =
      (R.map (eqToHom (value.substitute_interpret h))).extendContext
        (totalNatTrans h.interpret.map) := rfl

theorem Value.freeComparison_backward {source target : Tail A}
    (h : Substitution source target) (value : Value target)
    (x : (totalFunctor source.context).Elements)
    (R : Behavior value.interpret
      ((CategoryOfElements.map (totalNatTrans h.interpret.map)).obj x)) :
    (value.freeComparison h).inv.f.app x R =
      (R.precompose (CategoryOfElements.map (totalNatTrans h.interpret.map))).map
        (eqToHom (value.substitute_interpret h).symm) := rfl

private theorem map_pure {K : Type u} [Category.{u} K] {B D : K ⥤ Type u}
    (f : B ⟶ D) (x : K) (v : B.obj x) :
    (Behavior.pure v).map f = Behavior.pure (B := D) (f.app x v) :=
  (congrArg (fun g => g.app x v) (unit_natural f)).symm

theorem Value.freeComparison_pure {source target : Tail A}
    (h : Substitution source target) (value : Value target)
    (x : (totalFunctor source.context).Elements) (v : (value.substitute h).interpret.obj x) :
    (value.freeComparison h).hom.f.app x (Behavior.pure v) =
      Behavior.pure (B := value.interpret)
        ((eqToHom (value.substitute_interpret h)).app x v) := by
  rw [Value.freeComparison_forward, map_pure]
  exact Behavior.extendContext_pure (totalNatTrans h.interpret.map) x _

theorem Value.freeComparison_inverse_pure {source target : Tail A}
    (h : Substitution source target) (value : Value target)
    (x : (totalFunctor source.context).Elements)
    (v : value.interpret.obj ((CategoryOfElements.map (totalNatTrans h.interpret.map)).obj x)) :
    (value.freeComparison h).inv.f.app x (Behavior.pure v) =
      Behavior.pure (B := (value.substitute h).interpret)
        ((eqToHom (value.substitute_interpret h).symm).app x v) := by
  rw [Value.freeComparison_backward, comparison_unit]
  exact map_pure (eqToHom (value.substitute_interpret h).symm) x v

theorem Value.freeComparison_left_inverse {source target : Tail A}
    (h : Substitution source target) (value : Value target)
    (x : (totalFunctor source.context).Elements) (R : Behavior (value.substitute h).interpret x) :
    (value.freeComparison h).inv.f.app x ((value.freeComparison h).hom.f.app x R) = R :=
  congrArg (fun f => f.f.app x R) (value.freeComparison h).hom_inv_id

theorem Value.freeComparison_right_inverse {source target : Tail A}
    (h : Substitution source target) (value : Value target)
    (x : (totalFunctor source.context).Elements)
    (R : Behavior value.interpret
      ((CategoryOfElements.map (totalNatTrans h.interpret.map)).obj x)) :
    (value.freeComparison h).hom.f.app x ((value.freeComparison h).inv.f.app x R) = R :=
  congrArg (fun f => f.f.app x R) (value.freeComparison h).inv_hom_id

/-- Multiplication is preserved for every nested behavior. -/
theorem Value.freeComparison_action {source target : Tail A}
    (h : Substitution source target) (value : Value target)
    (x : (totalFunctor source.context).Elements)
    (R : Behavior (Computation.free (value.substitute h)).interpret.A x) :
    (value.freeComparison h).hom.f.app x R.join =
      (Computation.subst h (.free value)).interpret.a.app x
        (R.map (value.freeComparison h).hom.f) :=
  Algebra.hom_action (value.freeComparison h).hom x R

theorem Value.freeComparison_inverse_action {source target : Tail A}
    (h : Substitution source target) (value : Value target)
    (x : (totalFunctor source.context).Elements)
    (R : Behavior (Computation.subst h (.free value)).interpret.A x) :
    (value.freeComparison h).inv.f.app x
        ((Computation.subst h (.free value)).interpret.a.app x R) =
      (R.map (value.freeComparison h).inv.f).join :=
  Algebra.hom_action (value.freeComparison h).inv x R

noncomputable def Value.freeComparisonPositive {source target : Tail A}
    (h : Substitution source target) (value : Value target) :
    PositiveMap (Computation.free (value.substitute h)).family
      (Computation.subst h (.free value)).family :=
  (value.substituteComparison h).free.comp (freeReindexPositive h.interpret value.family)

theorem Value.freeComparisonPositive_map {source target : Tail A}
    (h : Substitution source target) (value : Value target) :
    (value.freeComparisonPositive h).map = (value.freeComparison h).hom :=
  congrArg (fun f => monad.free.map f ≫
    ((Algebra.freeReindex (totalNatTrans h.interpret.map)).app value.interpret).inv)
      (value.substituteComparison_map h)

noncomputable def Value.freeComparisonInversePositive {source target : Tail A}
    (h : Substitution source target) (value : Value target) :
    PositiveMap (Computation.subst h (.free value)).family
      (Computation.free (value.substitute h)).family :=
  (freeReindexInversePositive h.interpret value.family).comp
    (value.substituteInverseComparison h).free

theorem Value.freeComparisonInversePositive_map {source target : Tail A}
    (h : Substitution source target) (value : Value target) :
    (value.freeComparisonInversePositive h).map = (value.freeComparison h).inv := rfl

theorem Value.freeComparison_precompose {source target : Tail A}
    (h : Substitution source target) (value : Value target)
    (x : (totalFunctor source.context).Elements) (R : Behavior (value.substitute h).interpret x) :
    ((value.freeComparison h).hom.f.app x R).precompose
        (CategoryOfElements.map (totalNatTrans h.interpret.map)) =
      R.map (eqToHom (value.substitute_interpret h)) := by
  rw [Value.freeComparison_forward]
  exact Behavior.precompose_extendContext (totalNatTrans h.interpret.map) _

open scoped Classical in
theorem Value.freeComparison_future {source target : Tail A}
    (h : Substitution source target) (value : Value target)
    {x y : (totalFunctor source.context).Elements} (f : x ⟶ y)
    (R : Behavior (value.substitute h).interpret x) :
    ((value.freeComparison h).hom.f.app x R).app
        ((CategoryOfElements.map (totalNatTrans h.interpret.map)).map f) =
      (R.app f).image ((eqToHom (value.substitute_interpret h)).app y) :=
  congrArg (fun Q => Q.app f) (value.freeComparison_precompose h x R)

/-- Eligible extension commutes at the explicit comparison and mapped pure boundary. -/
theorem Value.freeExtension_comparison {source target : Tail A}
    (h : Substitution source target) (value : Value target)
    (body : Body (Computation.free (value.substitute h)).interpret) :
    (Computation.free (value.substitute h)).extension.1 body ≫ (value.freeComparison h).hom.f =
      (Computation.subst h (.free value)).extension.1
        (mapBody (value.freeComparison h).hom body) := by
  have law := extend_map (value.freeComparisonPositive h) body
  rw [Value.freeComparisonPositive_map] at law
  exact law

theorem Value.pulledFreeExtension_comparison {source target : Tail A}
    (h : Substitution source target) (value : Value target)
    (body : Body (Computation.subst h (.free value)).interpret) :
    (Computation.subst h (.free value)).extension.1 body ≫ (value.freeComparison h).inv.f =
      (Computation.free (value.substitute h)).extension.1
        (mapBody (value.freeComparison h).inv body) := by
  have law := extend_map (value.freeComparisonInversePositive h) body
  rw [Value.freeComparisonInversePositive_map] at law
  exact law

/-- Pull an existing body first; arbitrary new bodies need not descend. -/
theorem Value.freeExtension_original_body {source target : Tail A}
    (h : Substitution source target) (value : Value target)
    (body : Body (Computation.free value).interpret) :
    (Computation.free (value.substitute h)).extension.1
        (mapBody (value.freeComparison h).inv (TailSubstitution.body h.interpret body)) ≫
          (value.freeComparison h).hom.f =
      Section.precompose (CategoryOfElements.map (totalNatTrans h.interpret.map))
        ((Computation.free value).extension.1 body) := by
  rw [Value.freeExtension_comparison, mapBody_comp, Iso.inv_hom_id, mapBody_id]
  exact TailSubstitution.extend_pull h.interpret (Computation.free value).family body

end Minerva.Affect.Formation

/-- info: 'Minerva.Affect.Formation.Value.substitute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Value.substitute

/-- info: 'Minerva.Affect.Formation.Value.substitute_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Value.substitute_id

/-- info: 'Minerva.Affect.Formation.Value.substitute_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Value.substitute_constant

/-- info: 'Minerva.Affect.Formation.Value.substitute_member' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Value.substitute_member

/-- info: 'Minerva.Affect.Formation.Value.substitute_interpret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Value.substitute_interpret

/-- info: 'Minerva.Affect.Formation.Value.substitute_composition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Value.substitute_composition

/-- info: 'Minerva.Affect.Formation.Value.substituteComparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Value.substituteComparison

/-- info: 'Minerva.Affect.Formation.Value.substituteComparison_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Value.substituteComparison_map

/-- info: 'Minerva.Affect.Formation.Value.substituteInverseComparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Value.substituteInverseComparison

/-- info: 'Minerva.Affect.Formation.Value.substituteInverseComparison_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Value.substituteInverseComparison_map

/-- info: 'Minerva.Affect.Formation.Value.substituteComposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Value.substituteComposition

/-- info: 'Minerva.Affect.Formation.Value.substituteComposition_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Value.substituteComposition_map

/-- info: 'Minerva.Affect.Formation.Value.substituteCompositionInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Value.substituteCompositionInverse

/-- info: 'Minerva.Affect.Formation.Value.substituteCompositionInverse_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Value.substituteCompositionInverse_map

/-- info: 'Minerva.Affect.Formation.Value.substituteComposition_left_inverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Value.substituteComposition_left_inverse

/-- info: 'Minerva.Affect.Formation.Value.substituteComposition_right_inverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Value.substituteComposition_right_inverse

/-- info: 'Minerva.Affect.Formation.Value.freeComparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Value.freeComparison

/-- info: 'Minerva.Affect.Formation.Value.freeComparison_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Value.freeComparison_forward

/-- info: 'Minerva.Affect.Formation.Value.freeComparison_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Value.freeComparison_backward

/-- info: 'Minerva.Affect.Formation.Value.freeComparison_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Value.freeComparison_pure

/-- info: 'Minerva.Affect.Formation.Value.freeComparison_inverse_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Value.freeComparison_inverse_pure

/-- info: 'Minerva.Affect.Formation.Value.freeComparison_left_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Value.freeComparison_left_inverse

/-- info: 'Minerva.Affect.Formation.Value.freeComparison_right_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Value.freeComparison_right_inverse

/-- info: 'Minerva.Affect.Formation.Value.freeComparison_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Value.freeComparison_action

/-- info: 'Minerva.Affect.Formation.Value.freeComparison_inverse_action' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Value.freeComparison_inverse_action

/-- info: 'Minerva.Affect.Formation.Value.freeComparisonPositive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Value.freeComparisonPositive

/-- info: 'Minerva.Affect.Formation.Value.freeComparisonPositive_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Value.freeComparisonPositive_map

/-- info: 'Minerva.Affect.Formation.Value.freeComparisonInversePositive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Value.freeComparisonInversePositive

/-- info: 'Minerva.Affect.Formation.Value.freeComparisonInversePositive_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Value.freeComparisonInversePositive_map

/-- info: 'Minerva.Affect.Formation.Value.freeComparison_precompose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Value.freeComparison_precompose

/-- info: 'Minerva.Affect.Formation.Value.freeComparison_future' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Value.freeComparison_future

/-- info: 'Minerva.Affect.Formation.Value.freeExtension_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Value.freeExtension_comparison

/-- info: 'Minerva.Affect.Formation.Value.pulledFreeExtension_comparison' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Value.pulledFreeExtension_comparison

/-- info: 'Minerva.Affect.Formation.Value.freeExtension_original_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Value.freeExtension_original_body
