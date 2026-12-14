import Minerva.Affect.DependentCode.TypedSubstitution

/-! Finite pure typing controls; no evaluation or runtime outcome is asserted. -/

namespace Minerva.Affect.DependentCode.TypedSubstitutionExamples

private abbrev origin : Expr := .pack .ordinal .root (.field 0)
private abbrev mappedOrigin : Expr := .pack .ordinal .root (.ordinalLast .root)
private abbrev target : Context := [⟨.ordinal, .root⟩]
private abbrev source : Context := target ++ [⟨.bits, origin⟩]

private def targetFormed : CtxOK target := .append .nil .root
private def sourceFormed : CtxOK source :=
  .append targetFormed (.pack .root (.field rfl .root))

private def computedData : ScopedSubst source.length target.length where
  root := ⟨.root, rfl⟩
  images := [⟨.ordinalLast .root, rfl⟩]
  length := rfl

private def computed : TypedSubst source target where
  data := computedData
  sourceFormed := sourceFormed
  targetFormed := targetFormed
  rootTyping := .root
  fieldTyping j f r lookup := by
    cases j with
    | zero =>
      change some (⟨.ordinal, .root⟩ : FieldDecl) = some ⟨f, r⟩ at lookup
      cases Option.some.inj lookup
      exact .ordinalLast .root
    | succ j => simp [target] at lookup

private def boolRoot : ScopedSubst source.length target.length where
  root := ⟨.bit false, rfl⟩
  images := [⟨.ordinalLast .root, rfl⟩]
  length := rfl

private def boolImage : ScopedSubst source.length target.length where
  root := ⟨.root, rfl⟩
  images := [⟨.bit true, rfl⟩]
  length := rfl

/-- Scope cannot certify a Boolean root or a Boolean image at an ordinal declaration. -/
theorem scoped_mistyped_tables_refused :
    boolRoot.root.raw.Scoped source.length ∧
      (boolImage.lookup (0 : Fin target.length)).raw.Scoped source.length ∧
      computed.data = computedData ∧ Nonempty (TypedSubst source target) ∧
      ¬ (∃ σ : TypedSubst source target, σ.data = boolRoot) ∧
      ¬ (∃ σ : TypedSubst source target, σ.data = boolImage) := by
  refine ⟨rfl, rfl, rfl, ⟨computed⟩, ?_, ?_⟩
  · intro ⟨σ, same⟩
    have typing := σ.rootTyping
    rw [same] at typing
    cases typing
  · intro ⟨σ, same⟩
    have typing := σ.fieldTyping 0 .ordinal .root (rfl : target[0]? = some ⟨.ordinal, .root⟩)
    rw [same] at typing
    change Has source (.bit true) (.value .ordinal .root) at typing
    cases typing

private def targetRead : Has target origin (.read (.packet .ordinal)) :=
  .pack .root (.field rfl .root)
private abbrev bits : Expr := .bitsPattern origin (.bit true) (.bit false)
private abbrev mappedBits : Expr := .bitsPattern mappedOrigin (.bit true) (.bit false)
private def targetBits : Has target bits (.value .bits origin) :=
  .bitsPattern targetRead (.bit true) (.bit false)

/-- A computed image changes the dependent origin while retaining a real typing derivation. -/
theorem computed_image_retains_dependent_metadata :
    (computed.data.lookup (0 : Fin target.length)).raw = .ordinalLast .root ∧
      (computed.data.lookup (0 : Fin target.length)).raw ≠ (.field 0 : Expr) ∧
      Nonempty (Has source mappedOrigin (.read (.packet .ordinal))) ∧
      (computed.applyHas targetRead).toScoped.raw = mappedOrigin ∧
      (computed.applyHas targetRead).toScoped = computed.data.applyExpr targetRead.toScoped ∧
      Nonempty (Has source mappedBits (.value .bits mappedOrigin)) ∧
      (computed.applyHas targetBits).toScoped.raw = mappedBits ∧
      (Has.originRead (computed.applyHas targetBits)).toScoped.raw = mappedOrigin := by
  refine ⟨rfl, ?_, ⟨computed.applyHas targetRead⟩, rfl,
    computed.applyHas_toScoped targetRead, ⟨computed.applyHas targetBits⟩, rfl, rfl⟩
  intro same
  cases same

private abbrev projected : Expr :=
  .fst (.packet .ordinal) .bool (.pair (.packet .ordinal) .bool origin (.bit false))
private abbrev mappedProjected : Expr :=
  .fst (.packet .ordinal) .bool (.pair (.packet .ordinal) .bool mappedOrigin (.bit false))
private abbrev beta : EqPlan := .fstPair (.packet .ordinal) .bool origin (.bit false)
private def betaTyped : EqDeriv target (.packet .ordinal) projected origin beta :=
  .fstPair targetRead (.bit false)
private abbrev plan : EqPlan :=
  .trans (.packet .ordinal) origin (.refl (.packet .ordinal) origin) (.symm beta)
private def planTyped : EqDeriv target (.packet .ordinal) origin projected plan :=
  .trans (.refl targetRead) (.symm betaTyped)
private def alternativeTyped : EqDeriv target (.packet .ordinal) origin projected (.symm beta) :=
  .symm betaTyped
private abbrev converted : Expr := .convert .bits origin projected plan bits
private def convertedTyped : Has target converted (.value .bits projected) :=
  .convert targetBits planTyped
private abbrev mappedBeta : EqPlan :=
  .fstPair (.packet .ordinal) .bool mappedOrigin (.bit false)
private abbrev mappedPlan : EqPlan :=
  .trans (.packet .ordinal) mappedOrigin (.refl (.packet .ordinal) mappedOrigin)
    (.symm mappedBeta)
private abbrev mappedConverted : Expr :=
  .convert .bits mappedOrigin mappedProjected mappedPlan mappedBits

/-- Supported conversion traverses both endpoints, the trans middle, plans and result origin. -/
theorem converted_endpoints_and_plans_remain_typed :
    origin ≠ projected ∧ plan ≠ .symm beta ∧
      (computed.applyEq planTyped).toScoped.raw = mappedPlan ∧
      (computed.applyEq planTyped).toScoped = computed.data.applyPlan planTyped.toScoped ∧
      Nonempty (EqDeriv source (.packet .ordinal) mappedOrigin mappedProjected mappedPlan) ∧
      (computed.applyEq alternativeTyped).toScoped.raw = .symm mappedBeta ∧
      Nonempty (EqDeriv source (.packet .ordinal) mappedOrigin mappedProjected (.symm mappedBeta)) ∧
      (computed.applyHas convertedTyped).toScoped.raw = mappedConverted ∧
      Nonempty (Has source mappedConverted (.value .bits mappedProjected)) ∧
      (Has.originRead (computed.applyHas convertedTyped)).toScoped.raw = mappedProjected := by
  refine ⟨?_, ?_, rfl, computed.applyEq_toScoped planTyped,
    ⟨computed.applyEq planTyped⟩, rfl, ⟨computed.applyEq alternativeTyped⟩,
    rfl, ⟨computed.applyHas convertedTyped⟩, rfl⟩
  · intro same
    cases same
  · intro same
    cases same

private abbrev wide : Context := source ++ [⟨.ordinal, .root⟩]
private def wideFormed : CtxOK wide := .append sourceFormed .root
private abbrev outerOrdinal : Expr := .ordinalZero (.tri .two)
private abbrev outerOrigin : Expr := .pack .ordinal (.tri .two) outerOrdinal
private abbrev outerBits : Expr := .bitsPattern outerOrigin (.bit false) (.bit true)
private def outerData : ScopedSubst wide.length source.length where
  root := ⟨.tri .two, rfl⟩
  images := [⟨outerOrdinal, rfl⟩, ⟨outerBits, rfl⟩]
  length := rfl
private def outer : TypedSubst wide source where
  data := outerData
  sourceFormed := wideFormed
  targetFormed := sourceFormed
  rootTyping := .tri .two
  fieldTyping j f r lookup := by
    cases j with
    | zero =>
      change some (⟨.ordinal, .root⟩ : FieldDecl) = some ⟨f, r⟩ at lookup
      cases Option.some.inj lookup
      exact .ordinalZero (.tri .two)
    | succ j =>
      cases j with
      | zero =>
        change some (⟨.bits, origin⟩ : FieldDecl) = some ⟨f, r⟩ at lookup
        cases Option.some.inj lookup
        exact .bitsPattern (.pack (.tri .two) (.ordinalZero (.tri .two)))
          (.bit false) (.bit true)
      | succ j => simp [source, target] at lookup

/-- Three unequal widths compose with exact erased applications, including typed identity. -/
theorem unequal_width_composition_and_identity :
    wide.length = 3 ∧ source.length = 2 ∧ target.length = 1 ∧
      (outer.comp computed).data.root.raw = .tri .two ∧
      ((outer.comp computed).data.lookup (0 : Fin target.length)).raw =
        .ordinalLast (.tri .two) ∧
      ((outer.comp computed).applyHas targetRead).toScoped.raw =
        .pack .ordinal (.tri .two) (.ordinalLast (.tri .two)) ∧
      ((outer.comp computed).applyHas targetRead).toScoped =
        (outer.applyHas (computed.applyHas targetRead)).toScoped ∧
      ((outer.comp computed).applyEq planTyped).toScoped =
        (outer.applyEq (computed.applyEq planTyped)).toScoped ∧
      ((Node.operation converted).subst (outer.comp computed).data.root.raw
          (outer.comp computed).data.image =
          ((Node.operation converted).subst computed.data.root.raw computed.data.image).subst
            outer.data.root.raw outer.data.image ∧
        (Statement.has (.value .bits projected)).subst (outer.comp computed).data.root.raw
          (outer.comp computed).data.image =
          ((Statement.has (.value .bits projected)).subst computed.data.root.raw
            computed.data.image).subst outer.data.root.raw outer.data.image) ∧
      ((Node.equality plan).subst (outer.comp computed).data.root.raw
          (outer.comp computed).data.image =
          ((Node.equality plan).subst computed.data.root.raw computed.data.image).subst
            outer.data.root.raw outer.data.image ∧
        (Statement.equal (.packet .ordinal) origin projected).subst
          (outer.comp computed).data.root.raw (outer.comp computed).data.image =
          ((Statement.equal (.packet .ordinal) origin projected).subst computed.data.root.raw
            computed.data.image).subst outer.data.root.raw outer.data.image) ∧
      ((Node.operation converted).subst (TypedSubst.id targetFormed).data.root.raw
          (TypedSubst.id targetFormed).data.image = .operation converted ∧
        (Statement.has (.value .bits projected)).subst (TypedSubst.id targetFormed).data.root.raw
          (TypedSubst.id targetFormed).data.image = .has (.value .bits projected)) ∧
      ((TypedSubst.id targetFormed).applyHas targetRead).toScoped.raw = origin ∧
      ((TypedSubst.id targetFormed).applyEq planTyped).toScoped.raw = plan ∧
      (TypedSubst.id (CtxOK.nil : CtxOK [])).data.images = [] ∧
      ((TypedSubst.id (CtxOK.nil : CtxOK [])).applyHas (.root : Has [] .root (.read .tri))).toScoped.raw =
        .root := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl,
    TypedSubst.applyHas_comp_toScoped outer computed targetRead,
    TypedSubst.applyEq_comp_toScoped outer computed planTyped,
    TypedSubst.comp_indices outer computed convertedTyped,
    TypedSubst.comp_indices outer computed planTyped,
    TypedSubst.id_indices targetFormed convertedTyped,
    TypedSubst.applyHas_id_raw targetFormed targetRead,
    TypedSubst.applyEq_id_raw targetFormed planTyped, rfl, rfl⟩

private abbrev liftedSource : Context := source ++ [⟨.bits, mappedOrigin⟩]
private abbrev liftedTarget : Context := target ++ [⟨.bits, origin⟩]
private def lifted : TypedSubst liftedSource liftedTarget :=
  computed.lift .bits origin targetRead
private def targetFresh : Has liftedTarget (.field 1) (.value .bits origin) :=
  .field rfl (Derivation.weaken_append [⟨.bits, origin⟩] targetRead)

/-- Fresh target level one maps to source level two, with its literal mapped declaration. -/
theorem typed_append_lift_uses_source_fresh_level :
    liftedSource.length = 3 ∧ liftedTarget.length = 2 ∧
      (lifted.data.lookup (⟨0, by decide⟩ : Fin liftedTarget.length)).raw = .ordinalLast .root ∧
      (lifted.data.lookup (⟨1, by decide⟩ : Fin liftedTarget.length)).raw = .field 2 ∧
      liftedSource[0]? = source[0]? ∧ liftedSource[1]? = source[1]? ∧
      liftedSource[2]? = some ⟨.bits, mappedOrigin⟩ ∧
      (lifted.applyHas targetFresh).toScoped.raw = .field 2 ∧
      Nonempty (Has liftedSource (.field 2) (.value .bits mappedOrigin)) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨lifted.applyHas targetFresh⟩⟩

private theorem wrong_fresh_not_typed :
    ¬ Nonempty (Has liftedSource (.field 1) (.value .bits mappedOrigin)) := by
  intro ⟨typing⟩
  cases typing with
  | field lookup origin =>
    change some (⟨.bits, TypedSubstitutionExamples.origin⟩ : FieldDecl) =
      some (⟨.bits, mappedOrigin⟩ : FieldDecl) at lookup
    have same := congrArg FieldDecl.origin (Option.some.inj lookup)
    cases same

private def wrongFreshData : ScopedSubst liftedSource.length liftedTarget.length where
  root := ⟨.root, rfl⟩
  images := [⟨.ordinalLast .root, rfl⟩, ⟨.field 1, rfl⟩]
  length := rfl

/-- A scoped old field has the right family but the wrong required dependent origin. -/
theorem scoped_wrong_fresh_origin_refused :
    (Expr.field 1).Scoped liftedSource.length ∧
      source[1]? = some ⟨.bits, origin⟩ ∧ origin ≠ mappedOrigin ∧
      (wrongFreshData.lookup (⟨1, by decide⟩ : Fin liftedTarget.length)).raw = .field 1 ∧
      ¬ Nonempty (Has liftedSource (.field 1) (.value .bits mappedOrigin)) ∧
      ¬ (∃ σ : TypedSubst liftedSource liftedTarget, σ.data = wrongFreshData) := by
  refine ⟨rfl, rfl, ?_, rfl, wrong_fresh_not_typed, ?_⟩
  · intro same
    cases same
  · intro ⟨σ, same⟩
    have typing := σ.fieldTyping 1 .bits origin
      (rfl : liftedTarget[1]? = some ⟨.bits, origin⟩)
    rw [same] at typing
    change Has liftedSource (.field 1) (.value .bits mappedOrigin) at typing
    exact wrong_fresh_not_typed ⟨typing⟩

private abbrev forwardOrigin : Expr := .pack .ordinal .root (.field 1)
private abbrev unformed : Context := [⟨.bits, forwardOrigin⟩, ⟨.ordinal, .root⟩]
private theorem unformed_refused : ¬ Nonempty (CtxOK unformed) := by
  intro ⟨formed⟩
  have bounded := CtxOK.origin_scoped formed
    (rfl : unformed[0]? = some ⟨.bits, forwardOrigin⟩)
  change false = true at bounded
  cases bounded

/-- Lifted prefixes stay formed; whole-context reads alone cannot admit an unformed context. -/
theorem lifted_prefixes_and_origin_are_formed :
    Nonempty (CtxOK source) ∧ Nonempty (CtxOK target) ∧
      Nonempty (CtxOK liftedSource) ∧ Nonempty (CtxOK liftedTarget) ∧
      Nonempty (Has source mappedOrigin (.read (.packet .ordinal))) ∧
      Nonempty (Has liftedSource mappedOrigin (.read (.packet .ordinal))) ∧
      (CtxOK.originRead lifted.sourceFormed
        (rfl : liftedSource[2]? = some ⟨.bits, mappedOrigin⟩)).toScoped.raw = mappedOrigin ∧
      mappedOrigin.Scoped 2 ∧
      Nonempty (Has unformed forwardOrigin (.read (.packet .ordinal))) ∧
      ¬ Nonempty (TypedSubst unformed target) ∧
      ¬ Nonempty (TypedSubst source unformed) := by
  exact ⟨⟨computed.sourceFormed⟩, ⟨computed.targetFormed⟩,
    ⟨lifted.sourceFormed⟩, ⟨lifted.targetFormed⟩, ⟨computed.applyHas targetRead⟩,
    ⟨Derivation.weaken_append [⟨.bits, mappedOrigin⟩] (computed.applyHas targetRead)⟩,
    rfl, CtxOK.origin_scoped lifted.sourceFormed
      (rfl : liftedSource[2]? = some ⟨.bits, mappedOrigin⟩),
    ⟨.pack .root (.field rfl .root)⟩,
    fun ⟨σ⟩ => unformed_refused ⟨σ.sourceFormed⟩,
    fun ⟨σ⟩ => unformed_refused ⟨σ.targetFormed⟩⟩

end Minerva.Affect.DependentCode.TypedSubstitutionExamples

/-- info: 'Minerva.Affect.DependentCode.TypedSubstitutionExamples.scoped_mistyped_tables_refused' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedSubstitutionExamples.scoped_mistyped_tables_refused

/-- info: 'Minerva.Affect.DependentCode.TypedSubstitutionExamples.computed_image_retains_dependent_metadata' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedSubstitutionExamples.computed_image_retains_dependent_metadata

/-- info: 'Minerva.Affect.DependentCode.TypedSubstitutionExamples.converted_endpoints_and_plans_remain_typed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedSubstitutionExamples.converted_endpoints_and_plans_remain_typed

/-- info: 'Minerva.Affect.DependentCode.TypedSubstitutionExamples.unequal_width_composition_and_identity' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedSubstitutionExamples.unequal_width_composition_and_identity

/-- info: 'Minerva.Affect.DependentCode.TypedSubstitutionExamples.typed_append_lift_uses_source_fresh_level' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedSubstitutionExamples.typed_append_lift_uses_source_fresh_level

/-- info: 'Minerva.Affect.DependentCode.TypedSubstitutionExamples.scoped_wrong_fresh_origin_refused' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedSubstitutionExamples.scoped_wrong_fresh_origin_refused

/-- info: 'Minerva.Affect.DependentCode.TypedSubstitutionExamples.lifted_prefixes_and_origin_are_formed' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedSubstitutionExamples.lifted_prefixes_and_origin_are_formed
