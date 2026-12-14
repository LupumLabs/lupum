import Minerva.Affect.DependentCode.NestedAdmission
import Minerva.Affect.DependentCode.ScheduledSubstitution
import Minerva.Affect.DependentCode.TypedSubstitution

/-! Substitution traverses every lexical call and lifts the existing finite
whole-packet table at each fresh declaration. Raw laws require admitted syntax;
out-of-range malformed expressions have no identity guarantee. -/

namespace Minerva.Affect.DependentCode.Nested

/-- The only binder operation is the existing scoped whole-packet table lift. -/
def Code.subst {source target : Nat} (code : Code) (σ : ScopedSubst source target) : Code :=
  match code with
  | .done => .done
  | .call family origin producer continuation =>
      .call family (origin.subst σ.root.raw σ.image)
        (producer.subst σ.root.raw σ.image) (continuation.subst σ.lift)

private theorem subst_heq {source target otherSource otherTarget : Nat}
    (σ : ScopedSubst source target) (τ : ScopedSubst otherSource otherTarget)
    (sources : source = otherSource) (targets : target = otherTarget)
    (same : HEq σ τ) (code : Code) : code.subst σ = code.subst τ := by
  cases sources
  cases targets
  cases eq_of_heq same
  rfl

/-- Each recursive typing step uses the actual typed lift, including its fresh field. -/
def Formed.subst {source target : Context} {code : Code}
    (σ : TypedSubst source target) (formed : Formed target code) :
    Formed source (code.subst σ.data) :=
  match formed with
  | .done => .done
  | .call (family := family) (origin := origin) (continuation := continuation)
      originTyping producer body => by
      change Formed source (.call family _ _ _)
      refine .call (σ.applyHas originTyping) (Scheduled.Formed.subst σ producer) ?_
      have next := Formed.subst (σ.lift family origin originTyping) body
      rw [subst_heq _ _
        (by simp only [List.length_append, List.length_singleton])
        (by simp only [List.length_append, List.length_singleton])
        (TypedSubst.lift_data σ family origin originTyping) continuation] at next
      exact next

def Program.subst {source target : Context} (σ : TypedSubst source target)
    (program : Program target) : Program source where
  raw := program.raw.subst σ.data
  context := σ.sourceFormed
  formed := program.formed.subst σ

private theorem expr_id {width : Nat} (expression : Expr) (bounded : expression.Scoped width) :
    expression.subst (ScopedSubst.id width).root.raw (ScopedSubst.id width).image = expression :=
  congrArg ScopedExpr.raw (ScopedSubst.applyExpr_id ⟨expression, bounded⟩)

private theorem expr_comp {source middle target : Nat}
    (σ : ScopedSubst source middle) (τ : ScopedSubst middle target)
    (expression : Expr) (bounded : expression.Scoped target) :
    (expression.subst τ.root.raw τ.image).subst σ.root.raw σ.image =
      expression.subst (σ.comp τ).root.raw (σ.comp τ).image :=
  (congrArg ScopedExpr.raw (ScopedSubst.applyExpr_comp σ τ ⟨expression, bounded⟩)).symm

private theorem formed_id {ctx : Context} {code : Code} (formed : Formed ctx code) :
    code.subst (ScopedSubst.id ctx.length) = code := by
  induction formed with
  | done => rfl
  | @call ctx family origin producer continuation annotation source body ih =>
      simp only [Code.subst, ScopedSubst.lift_id]
      rw [expr_id _ annotation.scoped, Scheduled.Formed.subst_id_scoped source]
      apply congrArg (Code.call _ _ _)
      have width : (ctx ++ [(⟨family, origin⟩ : FieldDecl)]).length = ctx.length + 1 := by
        simp only [List.length_append, List.length_singleton]
      exact (congrArg (fun width => continuation.subst (ScopedSubst.id width)) width).symm.trans ih

private theorem formed_comp {ctx : Context} {code : Code} (formed : Formed ctx code) :
    ∀ {source middle : Nat} (σ : ScopedSubst source middle) (τ : ScopedSubst middle ctx.length),
      (code.subst τ).subst σ = code.subst (σ.comp τ) := by
  induction formed with
  | done => intro source middle σ τ; rfl
  | @call ctx family origin producer continuation annotation emitted body ih =>
      intro source middle σ τ
      simp only [Code.subst]
      rw [expr_comp σ τ _ annotation.scoped, Scheduled.Formed.subst_comp_scoped emitted σ τ]
      apply congrArg (Code.call _ _ _)
      rw [show (ctx ++ [(⟨family, origin⟩ : FieldDecl)]).length = ctx.length + 1 from by
        simp only [List.length_append, List.length_singleton]] at ih
      exact (ih σ.lift τ.lift).trans
        (congrArg (Code.subst _) (ScopedSubst.lift_comp σ τ))

/-- The identity law concerns all of the original admitted syntax, not only outputs. -/
theorem Formed.subst_id_raw {ctx : Context} {code : Code} (formed : Formed ctx code)
    (contextFormed : CtxOK ctx) : code.subst (TypedSubst.id contextFormed).data = code :=
  formed_id formed

/-- Apply target-to-middle first, then middle-to-source; every binder is lifted. -/
theorem Formed.subst_comp_raw {source middle target : Context} {code : Code}
    (σ : TypedSubst source middle) (τ : TypedSubst middle target) (formed : Formed target code) :
    (code.subst τ.data).subst σ.data = code.subst (σ.comp τ).data :=
  formed_comp formed σ.data τ.data

/-- Typed substitution produces a new recursively admitted tree with its exact raw syntax. -/
theorem Program.admit_subst {source target : Context} (σ : TypedSubst source target)
    (program : Program target) :
    ∃ checked, Admission.admit source (program.raw.subst σ.data) = .ok checked :=
  Admission.admit_complete (program.subst σ)

end Minerva.Affect.DependentCode.Nested

/-- info: 'Minerva.Affect.DependentCode.Nested.Code.subst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Code.subst

/-- info: 'Minerva.Affect.DependentCode.Nested.Formed.subst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Formed.subst

/-- info: 'Minerva.Affect.DependentCode.Nested.Program.subst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Program.subst

/-- info: 'Minerva.Affect.DependentCode.Nested.Formed.subst_id_raw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Formed.subst_id_raw

/-- info: 'Minerva.Affect.DependentCode.Nested.Formed.subst_comp_raw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Formed.subst_comp_raw

/-- info: 'Minerva.Affect.DependentCode.Nested.Program.admit_subst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Program.admit_subst
