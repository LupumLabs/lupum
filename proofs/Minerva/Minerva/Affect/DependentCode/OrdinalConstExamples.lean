import Minerva.Affect.DependentCode.AdmissionCompleteness
import Minerva.Affect.DependentCode.InterpretationSubstitution

/-! Checked closed ordinals retain their complete coordinates through admission,
weakening and the existing finite substitution operations. -/

namespace Minerva.Affect.DependentCode.OrdinalConstExamples

open Admission

/-- Every descriptor admits its in-range literal children. -/
theorem admission (ctx : Context) (formed : CtxOK ctx) (descriptor : Tri) (child : Nat)
    (bounded : child < descriptor.width) :
    inferOperation formed (.ordinalConst descriptor child) =
      .ok ⟨.value .ordinal (.tri descriptor), .ordinalConst descriptor child bounded⟩ := by
  simp [inferOperation, bounded]

/-- The maximum child and both interior Two children are represented without projection. -/
theorem coordinate_controls :
    (inferOperation CtxOK.nil (.ordinalConst .zero 1)).isOk = true ∧
    (inferOperation CtxOK.nil (.ordinalConst .one 2)).isOk = true ∧
    (inferOperation CtxOK.nil (.ordinalConst .two 1)).isOk = true ∧
    (inferOperation CtxOK.nil (.ordinalConst .two 2)).isOk = true ∧
    (inferOperation CtxOK.nil (.ordinalConst .two 3)).isOk = true := by
  decide

theorem out_of_bounds (descriptor : Tri) :
    inferOperation CtxOK.nil (.ordinalConst descriptor descriptor.width) =
      .error ⟨[], .ordinalChildOutOfBounds descriptor descriptor.width⟩ ∧
    ¬ Nonempty (Has [] (.ordinalConst descriptor descriptor.width)
      (.value .ordinal (.tri descriptor))) := by
  refine ⟨by simp [inferOperation], ?_⟩
  apply (checkHas_refusal_iff CtxOK.nil _ _).mp
  exact ⟨⟨[], .ordinalChildOutOfBounds descriptor descriptor.width⟩, by
    simp [checkHas, inferOperation, Bind.bind, Except.bind]⟩

theorem nested_bound_error :
    inferOperation CtxOK.nil (.pack .ordinal (.tri .one) (.ordinalConst .one 3)) =
      .error ⟨[.packValue], .ordinalChildOutOfBounds .one 3⟩ := rfl

theorem substitution_and_lifting (descriptor : Tri) (child : Nat)
    {source target : Nat} (σ : ScopedSubst source target) :
    (Expr.ordinalConst descriptor child).subst σ.root.raw σ.image = .ordinalConst descriptor child ∧
    (Expr.ordinalConst descriptor child).subst σ.lift.root.raw σ.lift.image = .ordinalConst descriptor child :=
  ⟨rfl, rfl⟩

/-- The interpreted result retains both the descriptor and its exact bounded child. -/
theorem whole_packet {ctx : Context} {carrier : Type} (descriptor : Tri) (child : Nat)
    (bounded : child < descriptor.width) (env : BareEnv ctx carrier) (point : carrier) :
    (evalOperation (.ordinalConst descriptor child bounded) env point).1 = descriptor.interpret ∧
    (evalOperation (.ordinalConst descriptor child bounded) env point).2.val = child := by
  cases descriptor <;> exact ⟨rfl, rfl⟩

theorem typed_substitution_and_weakening {source target : Context} {carrier : Type}
    (σ : TypedSubst source target) (descriptor : Tri) (child : Nat)
    (bounded : child < descriptor.width) (env : BareEnv source carrier) (point : carrier)
    (inclusion : Context.Inclusion source (source ++ [⟨.ordinal, .tri descriptor⟩])) :
    evalOperation (σ.applyHas (.ordinalConst descriptor child bounded)) env point =
      evalOperation (.ordinalConst descriptor child bounded) (σ.pullEnv env) point ∧
    Nonempty (Has (source ++ [⟨.ordinal, .tri descriptor⟩]) (.ordinalConst descriptor child)
      (.value .ordinal (.tri descriptor))) :=
  ⟨eval_packet_substitution σ (.ordinalConst descriptor child bounded) env point,
    ⟨Derivation.weaken inclusion (.ordinalConst descriptor child bounded)⟩⟩

end Minerva.Affect.DependentCode.OrdinalConstExamples

/-- info: 'Minerva.Affect.DependentCode.OrdinalConstExamples.admission' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.OrdinalConstExamples.admission
/-- info: 'Minerva.Affect.DependentCode.OrdinalConstExamples.coordinate_controls' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.OrdinalConstExamples.coordinate_controls
/-- info: 'Minerva.Affect.DependentCode.OrdinalConstExamples.out_of_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.OrdinalConstExamples.out_of_bounds
/-- info: 'Minerva.Affect.DependentCode.OrdinalConstExamples.nested_bound_error' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.OrdinalConstExamples.nested_bound_error
/-- info: 'Minerva.Affect.DependentCode.OrdinalConstExamples.substitution_and_lifting' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.OrdinalConstExamples.substitution_and_lifting
/-- info: 'Minerva.Affect.DependentCode.OrdinalConstExamples.whole_packet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.OrdinalConstExamples.whole_packet
/-- info: 'Minerva.Affect.DependentCode.OrdinalConstExamples.typed_substitution_and_weakening' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.OrdinalConstExamples.typed_substitution_and_weakening
