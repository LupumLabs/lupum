import MinervaOrder.FutureEvidenceSafeChart
import MinervaOrder.FutureEvidenceDependentExtensionMaps
import MinervaOrder.FutureEvidenceTailSubstitution

/-!
# The erasing law of certified discard on the safe chart

The schema AH states that a positive map `h` after the dependent
extension of a body is the extension of the body followed by `h`. This module
takes `h = F(!)`, canonical discard. On the safe chart, canonical discard is
a positive map (`FutureEvidenceSafeChart`). The positive-map clause
`DependentExtension.extend_map` then commutes discard with the dependent
extension of every body. The constant target is the pullback of the constant
free family of the full chart. `TailSubstitution.extend_pull` moves the
extension of the erased body to the full chart. There `OrdinaryAgreement.agreement`
identifies it with the ordinary bind of the erased kernel.

So the erased extension of every body on the safe chart is the ordinary bind of
its erased kernel. At one safe profile of the full chart the same equation
holds, because the extension at that profile is the extension on the safe
chart. For the exact-return witness body the erased kernel is
`λ a. return ()`, and the equation is the complete-profile erasing equation of
`FutureEvidenceErasingEquation` at every thin profile. A first-stage kernel
whose values are safe profiles therefore satisfies the erasing law along its
whole image.

The module states the erasing instance only. It does not state associativity
for every nested bind and it adds no derivation grammar.

Defined: the base change of the safe chart (`chartMap`), the erased kernels
(`erasedKernel`, `kernel`), and the reading of a kernel as a map into the full
chart (`kernelPoint`). Proved: AH for discard (`discard_extend`), the erasing
law on the safe chart (`erasing_law`), its form at one safe profile
(`erasing_at_safe`), the witness-body instances (`witness_erasing_of_thin`,
`witness_erasing_law`), and the kernel corollary (`erasing_along_kernel`).

Placement. This module extends the existing FutureEvidence family and adds no
new family to the flat `MinervaOrder` tree. It is a leaf after
`FutureEvidenceSafeChart`, `FutureEvidenceDependentExtensionMaps`, and
`FutureEvidenceTailSubstitution`. As in the other modules of the family, the
namespace is `FutureEvidence` followed by the rest of the module name.
-/

namespace MinervaOrder.FutureEvidence.CertifiedErasure

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement DependentExtension
open DiscardChart ErasingEquation SafeChart

universe u

variable {C : Type u} [Category.{u} C] {A X : C ⥤ Type u} (π : X ⟶ A)

/-- The base change from the safe chart to the full chart. -/
abbrev chartMap : totalFunctor (chart π) ⟶ totalFunctor (ReturnDisplay.tail A) :=
  totalNatTrans (toFull (safeTail π)).map

/-- The W2 motive on the safe chart. -/
noncomputable abbrev safeMotive :=
  (Algebra.reindex (chartMap π)).obj (ReturnDisplay.positiveMotive π)

/-- Every return is safe, so the singleton context lifts into the safe chart. -/
def liftSingleton : singletonContext (ReturnDisplay.tail A) ⟶ singletonContext (chart π) where
  app _ := ↾fun z => ⟨z.1, ⟨⟨safe_pure π z.1⟩⟩⟩
  naturality _ _ _ := rfl

/-- A body over the constant motive on the safe chart, read on the full chart. -/
def fullBody {Q : Algebra (OrdinaryAgreement.base (C := C)).Elements}
    (b : Body ((Algebra.reindex (chartMap π)).obj (constantMotive (ReturnDisplay.tail A) Q))) :
    Body (constantMotive (ReturnDisplay.tail A) Q) where
  app z := b.app ((CategoryOfElements.map (liftSingleton π)).obj z)
  naturality _ _ k := b.naturality ((CategoryOfElements.map (liftSingleton π)).map k)

/-- Pulling the full-chart reading back to the safe chart returns the body. -/
theorem body_fullBody {Q : Algebra (OrdinaryAgreement.base (C := C)).Elements}
    (b : Body ((Algebra.reindex (chartMap π)).obj (constantMotive (ReturnDisplay.tail A) Q))) :
    TailSubstitution.body (toFull (safeTail π)) (fullBody π b) = b := rfl

/-- AH for canonical discard: for every body on the safe chart, discard commutes with the
dependent extension. -/
theorem discard_extend (b : Body (safeMotive π)) :
    extend (w2 π (safeTail π)) b ≫ (safeDiscard π).map.f =
      extend (target (safeTail π) ((Functor.const C).obj PUnit)) (mapBody (safeDiscard π).map b) :=
  extend_map (safeDiscard π) b

/-- The erased kernel of a body on the safe chart. -/
noncomputable def erasedKernel (b : Body (safeMotive π)) :
    OrdinaryAgreement.values A ⟶ (unitMotive (C := C)).A :=
  OrdinaryAgreement.bodyMap unitMotive (fullBody π (mapBody (safeDiscard π).map b))

/-- The erasing law on the safe chart: the erased extension is the ordinary bind. -/
theorem erasing_law (b : Body (safeMotive π)) :
    extend (w2 π (safeTail π)) b ≫ (safeDiscard π).map.f =
      (OrdinaryAgreement.ordinary unitMotive (erasedKernel π b)).precompose
        (CategoryOfElements.map (chartMap π)) := by
  rw [discard_extend, ← body_fullBody π (mapBody (safeDiscard π).map b),
    TailSubstitution.extend_pull]
  have same : fullBody π (mapBody (safeDiscard π).map b) =
      OrdinaryAgreement.body unitMotive (erasedKernel π b) :=
    ((OrdinaryAgreement.bodyEquiv unitMotive).right_inv _).symm
  rw [same]
  exact congrArg (fun s => s.precompose (CategoryOfElements.map (chartMap π)))
    (OrdinaryAgreement.agreement unitMotive (erasedKernel π b))

/-- The erased kernel of a body on the full chart. -/
noncomputable def kernel (b : Body (ReturnDisplay.positiveMotive π)) :
    OrdinaryAgreement.values A ⟶ (unitMotive (C := C)).A :=
  OrdinaryAgreement.bodyMap unitMotive (mapBody (ErasingEquation.discard π) b)

/-- At a safe profile of the full chart, discard of the extension is the ordinary bind. -/
theorem erasing_at_safe (b : Body (ReturnDisplay.positiveMotive π))
    (x : (totalFunctor (ReturnDisplay.tail A)).Elements) (safe : Safe π x.2.1) :
    (ErasingEquation.discard π).f.app x
        ((extend (ReturnDisplay.positiveFamily π) b).app x PUnit.unit) =
      (OrdinaryAgreement.ordinary unitMotive (kernel π b)).app x PUnit.unit := by
  let x' : (totalFunctor (chart π)).Elements := ⟨x.1, ⟨x.2.1, ⟨⟨safe⟩⟩⟩⟩
  have law := congrArg (fun s => s.app x' PUnit.unit)
    (erasing_law π (TailSubstitution.body (toFull (safeTail π)) b))
  have pulled := congrArg (fun s => s.app x' PUnit.unit)
    (TailSubstitution.extend_pull (toFull (safeTail π)) (ReturnDisplay.positiveFamily π) b)
  change (safeDiscard π).map.f.app x' ((extend (w2 π (safeTail π))
    (TailSubstitution.body (toFull (safeTail π)) b)).app x' PUnit.unit) = _ at law
  rw [pulled] at law
  exact law

/-! ## The witness body -/

/-- The erased witness body is the unit kernel. -/
theorem kernel_witnessBody (A : C ⥤ Type u) : kernel (𝟙 A) (witnessBody A) = unitKernel A := by
  apply NatTrans.ext
  funext z
  apply ConcreteCategory.hom_ext
  intro a
  rcases z with ⟨c, ⟨⟩⟩
  change ((Behavior.pure (B := ReturnAdmission.totalFamily A)
      (c := (⟨c, ⟨Behavior.pure a, PUnit.unit⟩⟩ :
        (totalFunctor (ReturnAdmission.tail A)).Elements))
      ⟨a, rfl⟩).map (eraseValue (𝟙 A) (toUnit A))).extendContext (baseMap A) =
    Behavior.pure (B := OrdinaryAgreement.values ((Functor.const C).obj PUnit)) PUnit.unit
  rw [Behavior.map_pure]
  exact Behavior.extendContext_pure (baseMap A) _ _

/-- The erasing equation at a thin profile, obtained through AH. -/
theorem witness_erasing_of_thin (A : C ⥤ Type u)
    (x : (totalFunctor (ReturnAdmission.tail A)).Elements) (thin : Thin x.2.1) :
    erased A x = ordinaryAt A x := by
  have law := erasing_at_safe (𝟙 A) (witnessBody A) x ((safe_id_iff_thin _).mpr thin)
  rw [kernel_witnessBody] at law
  exact law

/-- On the thin chart, the erased witness extension is the ordinary bind of `λ a. return ()`. -/
theorem witness_erasing_law (A : C ⥤ Type u) :
    extend (w2 (𝟙 A) (safeTail (𝟙 A)))
        (TailSubstitution.body (toFull (safeTail (𝟙 A))) (witnessBody A)) ≫
        (safeDiscard (𝟙 A)).map.f =
      Section.precompose (CategoryOfElements.map (chartMap (𝟙 A))) (bind A) := by
  have law := erasing_law (𝟙 A) (TailSubstitution.body (toFull (safeTail (𝟙 A))) (witnessBody A))
  have same : erasedKernel (𝟙 A)
      (TailSubstitution.body (toFull (safeTail (𝟙 A))) (witnessBody A)) = unitKernel A :=
    kernel_witnessBody A
  rw [same] at law
  exact law

/-! ## A first-stage kernel with safe values -/

variable {Y : C ⥤ Type u}

/-- A first-stage kernel, read as a map into the full chart. -/
def kernelPoint (g : Y ⟶ FutureEvidence.diagram A) : Y ⟶ totalFunctor (ReturnDisplay.tail A) where
  app c := ↾fun y => ⟨g.app c y, PUnit.unit⟩
  naturality c d f := by
    apply ConcreteCategory.hom_ext
    intro y
    apply Sigma.ext
    · exact g.naturality_apply f y
    · rfl

/-- Along a kernel with safe values, discard of the extension is the ordinary bind. -/
theorem erasing_along_kernel (g : Y ⟶ FutureEvidence.diagram A)
    (safe : ∀ (c : C) (y : Y.obj c), Safe π (g.app c y))
    (b : Body (ReturnDisplay.positiveMotive π)) :
    Section.precompose.{u} (CategoryOfElements.map (kernelPoint g))
        (extend (ReturnDisplay.positiveFamily π) b ≫ (ErasingEquation.discard π).f) =
      Section.precompose.{u} (CategoryOfElements.map (kernelPoint g))
        (OrdinaryAgreement.ordinary unitMotive (kernel π b)) := by
  apply NatTrans.ext
  funext z
  apply ConcreteCategory.hom_ext
  intro t
  cases t
  exact erasing_at_safe π b ((CategoryOfElements.map (kernelPoint g)).obj z) (safe z.1 z.2)

end MinervaOrder.FutureEvidence.CertifiedErasure

/-- info: 'MinervaOrder.FutureEvidence.CertifiedErasure.chartMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CertifiedErasure.chartMap

/-- info: 'MinervaOrder.FutureEvidence.CertifiedErasure.safeMotive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CertifiedErasure.safeMotive

/-- info: 'MinervaOrder.FutureEvidence.CertifiedErasure.liftSingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CertifiedErasure.liftSingleton

/-- info: 'MinervaOrder.FutureEvidence.CertifiedErasure.fullBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CertifiedErasure.fullBody

/-- info: 'MinervaOrder.FutureEvidence.CertifiedErasure.body_fullBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CertifiedErasure.body_fullBody

/-- info: 'MinervaOrder.FutureEvidence.CertifiedErasure.discard_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CertifiedErasure.discard_extend

/-- info: 'MinervaOrder.FutureEvidence.CertifiedErasure.erasedKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CertifiedErasure.erasedKernel

/-- info: 'MinervaOrder.FutureEvidence.CertifiedErasure.erasing_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CertifiedErasure.erasing_law

/-- info: 'MinervaOrder.FutureEvidence.CertifiedErasure.kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CertifiedErasure.kernel

/-- info: 'MinervaOrder.FutureEvidence.CertifiedErasure.erasing_at_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CertifiedErasure.erasing_at_safe

/-- info: 'MinervaOrder.FutureEvidence.CertifiedErasure.kernel_witnessBody' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CertifiedErasure.kernel_witnessBody

/-- info: 'MinervaOrder.FutureEvidence.CertifiedErasure.witness_erasing_of_thin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CertifiedErasure.witness_erasing_of_thin

/-- info: 'MinervaOrder.FutureEvidence.CertifiedErasure.witness_erasing_law' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CertifiedErasure.witness_erasing_law

/-- info: 'MinervaOrder.FutureEvidence.CertifiedErasure.kernelPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CertifiedErasure.kernelPoint

/-- info: 'MinervaOrder.FutureEvidence.CertifiedErasure.erasing_along_kernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.CertifiedErasure.erasing_along_kernel
