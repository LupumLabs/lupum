import Minerva.Affect.DependentCode.NestedFinalTable
import Minerva.Integration.DependentCodeDcbpvMinusComposition

/-! The full-algebra cocycle of the lexical done/call assembly in the chosen minus model.
 N7 and N7id (report R:116-232), by the Q1-B reduction (R:206-208).

`DependentCodeDcbpvMinusComposition` proves C2 and C3 on the original term only. This module
proves them as equations of full algebra maps out of the whole result algebra.

N7 (`n7`). For tables `first` then `second`, the cast `χ`, then the direct comparison of the
composite table, then `compositionCertificate`, equals the successive comparisons. `χ` is
`eqToHom` along `Formed.subst_comp_raw`: the result object depends on the raw code, and
`Code.subst` changes origin expressions, so `χ` is not definitionally the identity.

N7id (`n7id`). The cast `χ_id` along `Formed.subst_id_raw`, then the identity table's
comparison, then `identityCertificate`, is the identity.

Route. The structural part is model coherence: `zeta_paste` (from
`CoherentIndexedCategory.associativity`), `zeta_natural`, and `zeta_unit` (from
`CoherentIndexedCategory.identity_left`). The generator part is syntactic: `generators_comp` and
`generators_id` follow from `Nested.finalTable_comp` and `Nested.finalTable_id`, which use
`formation_unique`, `derivation_unique` and `ScopedSubst.lift_comp`.

Route merging. A merge of two motive routes may now cite `n7` and `n7id`, with the casts `χ`,
`χ_id` and the base-equality casts of the certificates kept explicit. A merge may not identify
raw certificate trees, raw tables or dictionaries by semantic equality. No comparison
normalizer is introduced; it stays deferred until a consumer composes stored certificates. -/

namespace Minerva.Integration.DependentCodeDcbpvMinus

open CategoryTheory MinervaOrder FunctorToTypesSlice RestrictedEvidence
open FutureEvidence Refinement DependentExtension
open Minerva.Affect Minerva.Affect.DependentCode

/-! ## Structural comparisons of a coherent indexed category

A structural comparison is a base-equality cast followed by a composition comparison. These are
general laws. They stay here because the flat `MinervaOrder` tree is closed to new families. -/

section Model

variable {B : Type*} [Category B]

/-- Pasting. Along `q = a ≫ b` over a common base, the comparison of `q`, then the composition
comparison of `a` and `b`, equals the comparison of `a`, then `a` applied to the comparison of
`b`. The proof is `CoherentIndexedCategory.associativity`. -/
theorem zeta_paste (D : CoherentIndexedCategory B) {base source middle target : B}
    (sourceProjection : source ⟶ base) (middleProjection : middle ⟶ base)
    (targetProjection : target ⟶ base) (a : source ⟶ middle) (b : middle ⟶ target)
    (q : source ⟶ target) (overA : a ≫ middleProjection = sourceProjection)
    (overB : b ≫ targetProjection = middleProjection)
    (overQ : q ≫ targetProjection = sourceProjection) (composite : q = a ≫ b)
    (Y : D.Fiber base) :
    (eqToHom (congrArg (fun f => (D.reindex f).obj Y) overQ.symm) ≫
        (D.composition q targetProjection).hom.app Y) ≫
      (eqToHom (congrArg (fun f => (D.reindex f).obj ((D.reindex targetProjection).obj Y))
          composite) ≫
        (D.composition a b).hom.app ((D.reindex targetProjection).obj Y)) =
    (eqToHom (congrArg (fun f => (D.reindex f).obj Y) overA.symm) ≫
        (D.composition a middleProjection).hom.app Y) ≫
      (D.reindex a).map
        (eqToHom (congrArg (fun f => (D.reindex f).obj Y) overB.symm) ≫
          (D.composition b targetProjection).hom.app Y) := by
  subst composite overA overB
  simp only [eqToHom_refl, Category.id_comp]
  rw [D.associativity a b targetProjection Y]
  simp only [Category.assoc]
  erw [eqToHom_refl, Category.id_comp]

/-- Naturality of a structural comparison in its object. -/
theorem zeta_natural (D : CoherentIndexedCategory B) {base source target : B}
    (sourceProjection : source ⟶ base) (targetProjection : target ⟶ base) (x : source ⟶ target)
    (over : x ≫ targetProjection = sourceProjection) {Y Y' : D.Fiber base} (g : Y ⟶ Y') :
    (eqToHom (congrArg (fun f => (D.reindex f).obj Y) over.symm) ≫
        (D.composition x targetProjection).hom.app Y) ≫
        (D.reindex x).map ((D.reindex targetProjection).map g) =
      (D.reindex sourceProjection).map g ≫
        (eqToHom (congrArg (fun f => (D.reindex f).obj Y') over.symm) ≫
          (D.composition x targetProjection).hom.app Y') := by
  subst over
  simp only [eqToHom_refl, Category.id_comp]
  exact ((D.composition x targetProjection).hom.naturality g).symm

/-- Unit. For an endomorphism `x = 𝟙`, the comparison of `x`, then the identity comparison,
is the identity. The proof is `CoherentIndexedCategory.identity_left`. -/
theorem zeta_unit (D : CoherentIndexedCategory B) {base point : B} (projection : point ⟶ base)
    (x : point ⟶ point) (identity : x = 𝟙 point) (over : x ≫ projection = projection)
    (Y : D.Fiber base) :
    (eqToHom (congrArg (fun f => (D.reindex f).obj Y) over.symm) ≫
        (D.composition x projection).hom.app Y) ≫
      (eqToHom (congrArg (fun f => (D.reindex f).obj ((D.reindex projection).obj Y)) identity) ≫
        (D.identity point).hom.app ((D.reindex projection).obj Y)) = 𝟙 _ := by
  subst identity
  have drop : ∀ (same : (D.reindex (𝟙 point)).obj ((D.reindex projection).obj Y) =
      (D.reindex (𝟙 point)).obj ((D.reindex projection).obj Y))
      (f : (D.reindex (𝟙 point)).obj ((D.reindex projection).obj Y) ⟶
        (D.reindex projection).obj Y),
      eqToHom same ≫ f = f := fun _ _ => by simp
  simp only [Category.assoc]
  erw [drop]
  erw [D.identity_left projection Y]
  simp

end Model

variable {C : Type} [Category C] {A : C ⥤ Type}

/-! ## Generator maps -/

/-- The snapshot map of a composite table is the composite of the snapshot maps. -/
theorem snapshotMap_comp {source middle target : Context} (first : TypedSubst source middle)
    (second : TypedSubst middle target) (outer : Formation.Tail A) :
    snapshotMap (first.comp second) outer =
      (snapshotMap first outer).comp (snapshotMap second outer) := by
  apply PositiveValueMap.ext
  ext world snapshot
  exact Nested.pullSnapshot_composition_eq first second snapshot

/-- The snapshot map of an identity table is the identity. -/
theorem snapshotMap_id {ctx : Context} (contextFormed : CtxOK ctx) (outer : Formation.Tail A) :
    snapshotMap (TypedSubst.id contextFormed) outer = PositiveValueMap.id _ := by
  apply PositiveValueMap.ext
  ext world snapshot
  exact (Nested.pullSnapshot_identity_iff contextFormed snapshot).mpr (formation_unique _ _)

/-- The reindexed free map of a table respects heterogeneous equality of the table, after the
cast of its source snapshot algebra. -/
theorem free_map_heq {source source' target base : Context} (outer : Formation.Tail A)
    (sources : source = source') (table : TypedSubst source' target)
    (table' : TypedSubst source target) (same : table ≍ table')
    (projection : inputContext base outer ⟶ totalFunctor outer.context) :
    eqToHom (congrArg (fun S => ((dcbpvMinus C).computations.reindex projection).obj
        (monad.free.obj (Nested.snapshotValues S outer))) sources) ≫
      ((dcbpvMinus C).computations.reindex projection).map (snapshotMap table outer).free.map =
    ((dcbpvMinus C).computations.reindex projection).map (snapshotMap table' outer).free.map := by
  subst sources
  cases eq_of_heq same
  simp only [eqToHom_refl, Category.id_comp]

/-- The Q1-B generator equation, composition. After the cast `χ`, the free map of the direct
final table equals the free maps of the two final tables in sequence. -/
theorem generators_comp {source middle destination : Context} {code : Nested.Code}
    (formed : Nested.Formed destination code) (first : TypedSubst source middle)
    (second : TypedSubst middle destination) (outer : Formation.Tail A) :
    eqToHom (congrArg (fun c : Nested.Code =>
        ((dcbpvMinus C).computations.reindex (inputProjection source outer)).obj
        (monad.free.obj (Nested.snapshotValues (c.finalContext source) outer)))
        (Nested.Formed.subst_comp_raw first second formed)) ≫
      ((dcbpvMinus C).computations.reindex (inputProjection source outer)).map
        (snapshotMap (Nested.finalTable formed (first.comp second)) outer).free.map =
    ((dcbpvMinus C).computations.reindex (inputProjection source outer)).map
        (snapshotMap (Nested.finalTable (formed.subst second) first) outer).free.map ≫
      ((dcbpvMinus C).computations.reindex (inputProjection source outer)).map
        (snapshotMap (Nested.finalTable formed second) outer).free.map := by
  have generators := free_map_heq outer
    (congrArg (fun c : Nested.Code => c.finalContext source)
      (Nested.Formed.subst_comp_raw first second formed))
    _ _ (Nested.finalTable_comp formed first second) (inputProjection source outer)
  rw [snapshotMap_comp, PositiveValueMap.free_comp] at generators
  rw [← Functor.map_comp]
  exact generators

/-- The Q1-B generator equation, identity. After the cast `χ_id`, the free map of the identity
table's final table is the identity. -/
theorem generators_id {ctx : Context} {code : Nested.Code} (formed : Nested.Formed ctx code)
    (contextFormed : CtxOK ctx) (outer : Formation.Tail A) :
    eqToHom (congrArg (fun c : Nested.Code =>
        ((dcbpvMinus C).computations.reindex (inputProjection ctx outer)).obj
        (monad.free.obj (Nested.snapshotValues (c.finalContext ctx) outer)))
        (Nested.Formed.subst_id_raw formed contextFormed).symm) ≫
      ((dcbpvMinus C).computations.reindex (inputProjection ctx outer)).map
        (snapshotMap (Nested.finalTable formed (TypedSubst.id contextFormed)) outer).free.map =
    𝟙 _ := by
  have generators := free_map_heq outer
    (congrArg (fun c : Nested.Code => c.finalContext ctx)
      (Nested.Formed.subst_id_raw formed contextFormed).symm)
    _ _ (Nested.finalTable_id formed contextFormed) (inputProjection ctx outer)
  rw [snapshotMap_id, PositiveValueMap.free_id] at generators
  refine generators.trans ?_
  exact CategoryTheory.Functor.map_id _ _

/-! ## N7 and N7id -/

/-- N7. The cast `χ` along `Formed.subst_comp_raw`, the direct comparison of the composite table,
and the composition certificate equal the successive comparisons, as full algebra maps. -/
theorem n7 {source middle destination : Context} {code : Nested.Code}
    (formed : Nested.Formed destination code) (first : TypedSubst source middle)
    (second : TypedSubst middle destination) (outer : Formation.Tail A) :
    eqToHom (congrArg (fun c : Nested.Code =>
        ((dcbpvMinus C).computations.reindex (inputProjection source outer)).obj
        (monad.free.obj (Nested.snapshotValues (c.finalContext source) outer)))
        (Nested.Formed.subst_comp_raw first second formed)) ≫
      resultComparison formed (first.comp second) outer ≫
        (compositionCertificate first second outer (target formed outer)).hom =
    resultComparison (formed.subst second) first outer ≫
      ((dcbpvMinus C).computations.reindex (contextMap first outer)).map
        (resultComparison formed second outer) := by
  have paste := zeta_paste (dcbpvMinus C).computations
    (inputProjection source outer) (inputProjection middle outer)
    (inputProjection destination outer)
    (contextMap first outer) (contextMap second outer) (contextMap (first.comp second) outer)
    (contextMap_projection first outer) (contextMap_projection second outer)
    (contextMap_projection (first.comp second) outer) (contextMap_composition first second outer)
    (monad.free.obj (Nested.snapshotValues (code.finalContext destination) outer))
  have natural := zeta_natural (dcbpvMinus C).computations
    (inputProjection source outer) (inputProjection middle outer) (contextMap first outer)
    (contextMap_projection first outer)
    (snapshotMap (Nested.finalTable formed second) outer).free.map
  have generators := generators_comp formed first second outer
  show eqToHom (congrArg (fun c : Nested.Code =>
        ((dcbpvMinus C).computations.reindex (inputProjection source outer)).obj
        (monad.free.obj (Nested.snapshotValues (c.finalContext source) outer)))
        (Nested.Formed.subst_comp_raw first second formed)) ≫
      (((dcbpvMinus C).computations.reindex (inputProjection source outer)).map
          (snapshotMap (Nested.finalTable formed (first.comp second)) outer).free.map ≫
        (eqToHom (congrArg (fun f => ((dcbpvMinus C).computations.reindex f).obj
            (monad.free.obj (Nested.snapshotValues (code.finalContext destination) outer)))
            (contextMap_projection (first.comp second) outer).symm) ≫
          ((dcbpvMinus C).computations.composition (contextMap (first.comp second) outer)
            (inputProjection destination outer)).hom.app
              (monad.free.obj (Nested.snapshotValues (code.finalContext destination) outer)))) ≫
      (eqToHom (congrArg (fun f => ((dcbpvMinus C).computations.reindex f).obj
          (((dcbpvMinus C).computations.reindex (inputProjection destination outer)).obj
            (monad.free.obj (Nested.snapshotValues (code.finalContext destination) outer))))
          (contextMap_composition first second outer)) ≫
        ((dcbpvMinus C).computations.composition (contextMap first outer)
          (contextMap second outer)).hom.app
            (((dcbpvMinus C).computations.reindex (inputProjection destination outer)).obj
              (monad.free.obj (Nested.snapshotValues (code.finalContext destination) outer)))) =
    (((dcbpvMinus C).computations.reindex (inputProjection source outer)).map
          (snapshotMap (Nested.finalTable (formed.subst second) first) outer).free.map ≫
        (eqToHom (congrArg (fun f => ((dcbpvMinus C).computations.reindex f).obj
            (monad.free.obj
              (Nested.snapshotValues ((code.subst second.data).finalContext middle) outer)))
            (contextMap_projection first outer).symm) ≫
          ((dcbpvMinus C).computations.composition (contextMap first outer)
            (inputProjection middle outer)).hom.app
              (monad.free.obj
                (Nested.snapshotValues ((code.subst second.data).finalContext middle) outer)))) ≫
      ((dcbpvMinus C).computations.reindex (contextMap first outer)).map
        (((dcbpvMinus C).computations.reindex (inputProjection middle outer)).map
            (snapshotMap (Nested.finalTable formed second) outer).free.map ≫
          (eqToHom (congrArg (fun f => ((dcbpvMinus C).computations.reindex f).obj
              (monad.free.obj (Nested.snapshotValues (code.finalContext destination) outer)))
              (contextMap_projection second outer).symm) ≫
            ((dcbpvMinus C).computations.composition (contextMap second outer)
              (inputProjection destination outer)).hom.app
                (monad.free.obj (Nested.snapshotValues (code.finalContext destination) outer))))
  simp only [Category.assoc, Functor.map_comp] at paste natural ⊢
  rw [← Category.assoc (eqToHom _), generators, Category.assoc, paste]
  refine congrArg (_ ≫ ·) ?_
  exact ((reassoc_of% natural) _).symm

/-- N7id. The cast `χ_id` along `Formed.subst_id_raw`, the identity table's comparison, and the
identity certificate compose to the identity, as full algebra maps. -/
theorem n7id {ctx : Context} {code : Nested.Code} (formed : Nested.Formed ctx code)
    (contextFormed : CtxOK ctx) (outer : Formation.Tail A) :
    eqToHom (congrArg (fun c : Nested.Code =>
        ((dcbpvMinus C).computations.reindex (inputProjection ctx outer)).obj
        (monad.free.obj (Nested.snapshotValues (c.finalContext ctx) outer)))
        (Nested.Formed.subst_id_raw formed contextFormed).symm) ≫
      resultComparison formed (TypedSubst.id contextFormed) outer ≫
        (identityCertificate contextFormed outer (target formed outer)).hom = 𝟙 _ := by
  have unit := zeta_unit (dcbpvMinus C).computations (inputProjection ctx outer)
    (contextMap (TypedSubst.id contextFormed) outer) (contextMap_id contextFormed outer)
    (contextMap_projection (TypedSubst.id contextFormed) outer)
    (monad.free.obj (Nested.snapshotValues (code.finalContext ctx) outer))
  have generators := generators_id formed contextFormed outer
  show eqToHom (congrArg (fun c : Nested.Code =>
        ((dcbpvMinus C).computations.reindex (inputProjection ctx outer)).obj
        (monad.free.obj (Nested.snapshotValues (c.finalContext ctx) outer)))
        (Nested.Formed.subst_id_raw formed contextFormed).symm) ≫
      (((dcbpvMinus C).computations.reindex (inputProjection ctx outer)).map
          (snapshotMap (Nested.finalTable formed (TypedSubst.id contextFormed)) outer).free.map ≫
        (eqToHom (congrArg (fun f => ((dcbpvMinus C).computations.reindex f).obj
            (monad.free.obj (Nested.snapshotValues (code.finalContext ctx) outer)))
            (contextMap_projection (TypedSubst.id contextFormed) outer).symm) ≫
          ((dcbpvMinus C).computations.composition (contextMap (TypedSubst.id contextFormed) outer)
            (inputProjection ctx outer)).hom.app
              (monad.free.obj (Nested.snapshotValues (code.finalContext ctx) outer)))) ≫
      (eqToHom (congrArg (fun f => ((dcbpvMinus C).computations.reindex f).obj
          (((dcbpvMinus C).computations.reindex (inputProjection ctx outer)).obj
            (monad.free.obj (Nested.snapshotValues (code.finalContext ctx) outer))))
          (contextMap_id contextFormed outer)) ≫
        ((dcbpvMinus C).computations.identity (inputContext ctx outer)).hom.app
            (((dcbpvMinus C).computations.reindex (inputProjection ctx outer)).obj
              (monad.free.obj (Nested.snapshotValues (code.finalContext ctx) outer)))) = 𝟙 _
  simp only [Category.assoc] at unit ⊢
  rw [← Category.assoc (eqToHom _), generators, Category.id_comp]
  exact unit

end Minerva.Integration.DependentCodeDcbpvMinus

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinus.zeta_paste' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinus.zeta_paste

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinus.zeta_natural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinus.zeta_natural

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinus.zeta_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinus.zeta_unit

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinus.snapshotMap_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinus.snapshotMap_comp

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinus.snapshotMap_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinus.snapshotMap_id

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinus.free_map_heq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinus.free_map_heq

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinus.generators_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinus.generators_comp

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinus.generators_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinus.generators_id

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinus.n7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinus.n7

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinus.n7id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinus.n7id
