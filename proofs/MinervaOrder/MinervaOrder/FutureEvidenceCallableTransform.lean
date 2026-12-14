import MinervaOrder.FutureEvidenceCallablePayload

/-!
# Native dependent affine application

The output retains the payload length, changes its whole input behavior, and
flips its bits. Idempotence of affine application preserves admission.
-/

namespace MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable

open CategoryTheory Seeds

universe u

variable {Atom : Type u} {root target : Finset Atom}

theorem apply_idempotent (callable : NativeCallable Atom root)
    (input : Behavior (unitDisplay Atom) root) :
    callable.apply (callable.apply input) = callable.apply input := by
  classical
  apply Behavior.ext
  intro endpoint f
  ext b
  have unique : b = PUnit.unit := Subsingleton.elim _ _
  subst b
  rw [NativeCallable.mem_apply, NativeCallable.mem_apply]
  tauto

namespace Payload

variable {callable left right : NativeCallable Atom root}

noncomputable def transform (payload : Payload callable) : Payload callable where
  input := callable.apply payload.input
  bits := payload.bits.map Bool.not
  admitted := by
    rcases payload.admitted with empty | member
    · exact Or.inl (by simp [empty])
    · exact Or.inr (by rwa [apply_idempotent])

theorem transform_input (payload : Payload callable) :
    payload.transform.input = callable.apply payload.input := rfl

theorem transform_bits (payload : Payload callable) :
    payload.transform.bits = payload.bits.map Bool.not := rfl

theorem transform_length (payload : Payload callable) :
    payload.transform.bits.length = payload.bits.length := List.length_map _

theorem transform_cast (same : left = right) (payload : Payload left) :
    (payload.cast same).transform = payload.transform.cast same := by
  cases same
  rfl

theorem transform_restrict (payload : Payload callable) (f : root ⟶ target) :
    payload.transform.restrict f = (payload.restrict f).transform := by
  apply Payload.ext
  · exact apply_restrict callable payload.input f
  · rfl

theorem transform_natural {x y : (NativeCallable.diagram Atom).Elements} (f : x ⟶ y)
    (payload : Payload x.2) :
    (family Atom).map f payload.transform = ((family Atom).map f payload).transform := by
  change (payload.transform.restrict f.val).cast f.property =
    ((payload.restrict f.val).cast f.property).transform
  rw [transform_restrict, transform_cast]
  rfl

/-- The result fiber names the actual input payload and entire output behavior. -/
structure Output (payload : Payload callable) where
  value : Payload callable
  length_eq : value.bits.length = payload.bits.length
  input_eq : value.input = callable.apply payload.input

namespace Output

@[ext]
theorem ext {payload : Payload callable} {x y : Output payload}
    (value : x.value = y.value) : x = y := by
  cases x
  cases y
  cases value
  rfl

noncomputable def transform (payload : Payload callable) : Output payload :=
  ⟨payload.transform, transform_length payload, rfl⟩

def family (Atom : Type u) : (Payload.family Atom).Elements ⥤ Type u where
  obj x := Output x.2
  map {x y} f := ↾fun output => {
    value := (Payload.family Atom).map f.val output.value
    length_eq := by
      rw [Payload.family_bits, output.length_eq]
      have bits := congrArg Payload.bits f.property
      rw [Payload.family_bits] at bits
      exact congrArg List.length bits
    input_eq := by
      rw [Payload.family_input, output.input_eq, apply_restrict]
      have input := congrArg Payload.input f.property
      rw [Payload.family_input] at input
      rw [show x.1.2.restrict f.val.val = y.1.2 from f.val.property, input]
  }
  map_id x := by
    apply ConcreteCategory.hom_ext
    intro output
    apply Output.ext
    exact (Payload.family Atom).map_id_apply x.1 output.value
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro output
    apply Output.ext
    exact (Payload.family Atom).map_comp_apply f.val g.val output.value

theorem family_value {x y : (Payload.family Atom).Elements} (f : x ⟶ y)
    (output : Output x.2) :
    ((family Atom).map f output).value = (Payload.family Atom).map f.val output.value := rfl

noncomputable def resultSection (Atom : Type u) : Section (family Atom) where
  app x := ↾fun _ => transform x.2
  naturality x y f := by
    apply ConcreteCategory.hom_ext
    intro point
    apply Output.ext
    symm
    change (Payload.family Atom).map f.val x.2.transform = y.2.transform
    rw [transform_natural, f.property]

end Output
end Payload
end MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.apply_idempotent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.apply_idempotent

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.transform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.transform

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.transform_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.transform_input

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.transform_bits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.transform_bits

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.transform_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.transform_length

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.transform_cast' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.transform_cast

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.transform_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.transform_restrict

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.transform_natural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.transform_natural

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.Output' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.Output

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.Output.ext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.Output.ext

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.Output.transform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.Output.transform

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.Output.family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.Output.family

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.Output.family_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.Output.family_value

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.Output.resultSection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.Output.resultSection
