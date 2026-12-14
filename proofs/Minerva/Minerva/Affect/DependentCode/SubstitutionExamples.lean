import Minerva.Affect.DependentCode.Substitution

/-!
Scope and simultaneous substitution preserve complete raw annotations.
These controls do not establish family formation, equality typing or semantics.
-/

namespace Minerva.Affect.DependentCode.SubstitutionExamples

private def sigma : ScopedSubst 3 2 where
  root := ⟨.tri .two, rfl⟩
  images := [⟨.field 2, rfl⟩, ⟨.field 0, rfl⟩]
  length := rfl

private def tau : ScopedSubst 2 1 where
  root := ⟨.fst .tri .bool (.pair .tri .bool .root (.bit false)), rfl⟩
  images := [⟨.pack .ordinal .root (.field 0), rfl⟩]
  length := rfl

private def narrow : ScopedSubst 1 3 where
  root := ⟨.tri .one, rfl⟩
  images := [⟨.field 0, rfl⟩, ⟨.ordinalZero .root, rfl⟩, ⟨.ordinalLast .root, rfl⟩]
  length := rfl

private def rootAt (width : Nat) : ScopedExpr width := ⟨.root, rfl⟩
private def field0At1 : ScopedExpr 1 := ⟨.field 0, rfl⟩
private def field1At2 : ScopedExpr 2 := ⟨.field 1, rfl⟩

/-- Both root and field images compose through three genuinely unequal widths. -/
theorem unequal_width_nonidentity_composition :
    sigma.root.raw ≠ (.root : Expr) ∧ tau.root.raw ≠ (.root : Expr) ∧
      (sigma.lookup (0 : Fin 2)).raw = .field 2 ∧
      (sigma.lookup (1 : Fin 2)).raw = .field 0 ∧
      (sigma.comp tau).root.raw =
        .fst .tri .bool (.pair .tri .bool (.tri .two) (.bit false)) ∧
      ((sigma.comp tau).lookup (0 : Fin 1)).raw = .pack .ordinal (.tri .two) (.field 2) ∧
      ((sigma.comp tau).applyExpr (rootAt 1)).raw =
        (sigma.applyExpr (tau.applyExpr (rootAt 1))).raw ∧
      ((sigma.comp tau).applyExpr field0At1).raw =
        (sigma.applyExpr (tau.applyExpr field0At1)).raw ∧
      ((sigma.comp tau).applyExpr field0At1).raw.Scoped 3 := by
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl,
    ((sigma.comp tau).applyExpr field0At1).scoped⟩
  · intro same
    cases same
  · intro same
    cases same

/-- Scope distinguishes an invalid fresh index from a valid different raw replacement. -/
theorem lifted_fresh_level_uses_source_width :
    (narrow.lift.lookup (3 : Fin 4)).raw = .field 1 ∧
      (narrow.lift.lookup (0 : Fin 4)).raw = .field 0 ∧
      (narrow.lift.lookup (1 : Fin 4)).raw = .ordinalZero .root ∧
      (Expr.field 1).scope 2 = true ∧ (Expr.field 3).scope 2 = false ∧
      ((sigma.comp tau).lift.lookup (1 : Fin 2)).raw = .field 3 ∧
      (Expr.field 1).scope 4 = true ∧
      (Expr.field 1 : Expr) ≠ ((sigma.comp tau).lift.lookup (1 : Fin 2)).raw ∧
      ((sigma.comp tau).lift.lookup (0 : Fin 2)).raw =
        ((sigma.comp tau).lookup (0 : Fin 1)).raw := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  intro same
  have levels : (1 : Nat) = 3 := Expr.field.inj same
  exact (by decide : (1 : Nat) ≠ 3) levels

private def metadataPlan : EqPlan :=
  .trans (.packet .ordinal) (.pack .ordinal .root (.field 1))
    (.symm (.fstPair .tri .bool (.field 0) (.bit true)))
    (.refl (.packet .ordinal) (.pack .ordinal .root (.field 0)))

private def metadataExpr : Expr :=
  .convert .bits (.pack .ordinal .root (.field 0))
    (.pack .ordinal (.tri .one) (.field 1)) metadataPlan
    (.bitsPattern (.pack .ordinal .root (.field 1)) (.bit true) (.bit false))

private def metadata : ScopedExpr 2 := ⟨metadataExpr, rfl⟩
private def metadataEquality : ScopedPlan 2 := ⟨metadataPlan, rfl⟩

private def expectedPlan : EqPlan :=
  .trans (.packet .ordinal) (.pack .ordinal (.tri .two) (.field 0))
    (.symm (.fstPair .tri .bool (.field 2) (.bit true)))
    (.refl (.packet .ordinal) (.pack .ordinal (.tri .two) (.field 2)))

private def expectedExpr : Expr :=
  .convert .bits (.pack .ordinal (.tri .two) (.field 2))
    (.pack .ordinal (.tri .one) (.field 0)) expectedPlan
    (.bitsPattern (.pack .ordinal (.tri .two) (.field 0)) (.bit true) (.bit false))

/-- Pack origins, both conversion endpoints and every equality-plan annotation are traversed. -/
theorem metadata_traversal_retains_all_endpoints :
    (sigma.applyExpr metadata).raw = expectedExpr ∧
      (sigma.applyPlan metadataEquality).raw = expectedPlan ∧
      (sigma.applyExpr metadata).raw.Scoped 3 ∧
      (sigma.applyPlan metadataEquality).raw.Scoped 3 ∧
      metadataExpr.scope 2 = true ∧ metadataPlan.scope 2 = true := by
  exact ⟨rfl, rfl, (sigma.applyExpr metadata).scoped,
    (sigma.applyPlan metadataEquality).scoped, rfl, rfl⟩

/-- Hidden forward references fail scope; scope alone admits unvalidated sort annotations. -/
theorem metadata_scope_refusals_are_raw_only :
    (Expr.pack .ordinal (.field 2) (.bit true)).scope 2 = false ∧
      (Expr.convert .ordinal (.field 2) .root (.refl .tri .root) (.tri .one)).scope 2 = false ∧
      (Expr.convert .ordinal .root (.field 2) (.refl .tri .root) (.tri .one)).scope 2 = false ∧
      (Expr.convert .ordinal .root .root (.refl .tri (.field 2)) (.tri .one)).scope 2 = false ∧
      (EqPlan.refl .tri (.field 2)).scope 2 = false ∧
      (EqPlan.fstPair .tri .bool (.field 2) (.bit false)).scope 2 = false ∧
      (EqPlan.symm (.refl .tri (.field 2))).scope 2 = false ∧
      (EqPlan.trans .tri (.field 2) (.refl .tri .root) (.refl .tri .root)).scope 2 = false ∧
      (Expr.field 1).scope 1 = false ∧
      (Expr.convert .ordinal (.bit false) (.bit true)
        (.refl .bool (.bit false)) (.bitsFill (.field 0) (.bit true))).scope 1 = true ∧
      (Expr.field 0).scope 1 = true ∧ (Expr.ordinalLast .root).scope 1 = true ∧
      (Expr.field 0 : Expr) ≠ .ordinalLast .root := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro same
  cases same

/-- Widening and lifting retain existing absolute levels without incrementing them. -/
theorem append_preserves_absolute_prefix_levels :
    (field0At1.widen (by decide : 1 ≤ 2)).raw = .field 0 ∧
      (field1At2.widen (by decide : 2 ≤ 3)).raw = .field 1 ∧
      (metadataEquality.widen (by decide : 2 ≤ 3)).raw = metadataPlan ∧
      (Expr.field 2).scope 2 = false ∧ (Expr.field 2).scope 3 = true ∧
      (sigma.lift.lookup (0 : Fin 3)).raw = (sigma.lookup (0 : Fin 2)).raw ∧
      (sigma.lift.lookup (1 : Fin 3)).raw = (sigma.lookup (1 : Fin 2)).raw ∧
      (sigma.lift.lookup (2 : Fin 3)).raw = .field 3 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Width-zero tables and universal traversal laws include every raw constructor. -/
theorem zero_width_and_universal_traversal :
    (ScopedSubst.id 0).images = [] ∧
      ((ScopedSubst.id 0).comp (ScopedSubst.id 0)).images = [] ∧
      ((ScopedSubst.id 0).applyExpr (rootAt 0)).raw = .root ∧
      ((ScopedSubst.id 0).comp (ScopedSubst.id 0)).root.raw = .root ∧
      (ScopedSubst.id 0).lift.images.length = 1 ∧
      ((ScopedSubst.id 0).lift.lookup (0 : Fin 1)).raw = .field 0 ∧
      (∀ e : ScopedExpr 0, (ScopedSubst.id 0).applyExpr e = e) ∧
      (∀ q : ScopedPlan 0, (ScopedSubst.id 0).applyPlan q = q) ∧
      (∀ e : ScopedExpr 1, (sigma.comp tau).applyExpr e = sigma.applyExpr (tau.applyExpr e)) ∧
      (∀ q : ScopedPlan 1, (sigma.comp tau).applyPlan q = sigma.applyPlan (tau.applyPlan q)) ∧
      (∀ e : Expr, e.subst .root Expr.field = e) ∧
      (∀ q : EqPlan, q.subst .root Expr.field = q) ∧
      (∀ e : Expr,
        (e.subst tau.root.raw tau.image).subst sigma.root.raw sigma.image =
          e.subst (tau.root.raw.subst sigma.root.raw sigma.image)
            (fun j => (tau.image j).subst sigma.root.raw sigma.image)) ∧
      (∀ q : EqPlan,
        (q.subst tau.root.raw tau.image).subst sigma.root.raw sigma.image =
          q.subst (tau.root.raw.subst sigma.root.raw sigma.image)
            (fun j => (tau.image j).subst sigma.root.raw sigma.image)) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, ScopedSubst.applyExpr_id, ScopedSubst.applyPlan_id,
    ScopedSubst.applyExpr_comp sigma tau, ScopedSubst.applyPlan_comp sigma tau,
    Expr.subst_id, EqPlan.subst_id,
    Expr.subst_fusion tau.root.raw sigma.root.raw tau.image sigma.image,
    EqPlan.subst_fusion tau.root.raw sigma.root.raw tau.image sigma.image⟩

end Minerva.Affect.DependentCode.SubstitutionExamples

/-- info: 'Minerva.Affect.DependentCode.SubstitutionExamples.unequal_width_nonidentity_composition' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SubstitutionExamples.unequal_width_nonidentity_composition

/-- info: 'Minerva.Affect.DependentCode.SubstitutionExamples.lifted_fresh_level_uses_source_width' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SubstitutionExamples.lifted_fresh_level_uses_source_width

/-- info: 'Minerva.Affect.DependentCode.SubstitutionExamples.metadata_traversal_retains_all_endpoints' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SubstitutionExamples.metadata_traversal_retains_all_endpoints

/-- info: 'Minerva.Affect.DependentCode.SubstitutionExamples.metadata_scope_refusals_are_raw_only' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SubstitutionExamples.metadata_scope_refusals_are_raw_only

/-- info: 'Minerva.Affect.DependentCode.SubstitutionExamples.append_preserves_absolute_prefix_levels' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SubstitutionExamples.append_preserves_absolute_prefix_levels

/-- info: 'Minerva.Affect.DependentCode.SubstitutionExamples.zero_width_and_universal_traversal' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SubstitutionExamples.zero_width_and_universal_traversal
