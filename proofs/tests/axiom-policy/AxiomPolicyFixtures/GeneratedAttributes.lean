import AxiomPolicyFixtures.Provider
import Mathlib.Tactic.CategoryTheory.Reassoc
import Mathlib.Tactic.Simps.Basic

namespace AxiomPolicyFixtures.GeneratedAttributes

axiom structureCapability : Prop

@[ext]
structure GeneratedStructure where
  proof : structureCapability

structure ExtCarrier where
  value : Nat

axiom extCarrierEq {left right : ExtCarrier} :
  left.value = right.value → left = right

@[ext]
theorem ExtCarrier.ext {left right : ExtCarrier}
    (value : left.value = right.value) : left = right :=
  extCarrierEq value

axiom projectionValue : Nat

structure ProjectionCarrier where
  first : Nat
  second : Nat

@[simps]
noncomputable def generatedProjection : ProjectionCarrier where
  first := projectionValue
  second := 0

open CategoryTheory

universe u

variable {C : Type u} [Category C] {X Y Z : C}

axiom compositionEq (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z) :
  f ≫ g = h

@[reassoc]
theorem generatedComposition (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z) :
    f ≫ g = h :=
  compositionEq f g h

run_cmd do
  assertExactAxioms ``GeneratedStructure #[``structureCapability]
  assertExactAxioms ``GeneratedStructure.mk #[``structureCapability]
  assertExactAxioms ``GeneratedStructure.ext #[``structureCapability]
  assertExactAxioms ``GeneratedStructure.ext_iff #[``structureCapability]
  assertExactAxioms ``ExtCarrier.ext #[``extCarrierEq]
  assertExactAxioms ``ExtCarrier.ext_iff #[``extCarrierEq]
  assertExactAxioms ``generatedProjection #[``projectionValue]
  assertExactAxioms ``generatedProjection_first #[``projectionValue]
  assertExactAxioms ``generatedProjection_second #[``projectionValue]
  assertExactAxioms ``generatedComposition #[``compositionEq]
  assertExactAxioms ``generatedComposition_assoc #[``Quot.sound, ``compositionEq]

end AxiomPolicyFixtures.GeneratedAttributes
