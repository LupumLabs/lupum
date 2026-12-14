import Minerva.Affect.DependentCode.Interpretation

/-! Logical fixed-signature controls for prefix formation and whole-packet evaluation. -/

namespace Minerva.Affect.DependentCode

private abbrev firstOrigin : Expr := .root
private abbrev firstField : Expr := .field 0
private abbrev secondOrigin : Expr := .pack .ordinal firstOrigin firstField
private abbrev firstContext : Context := [⟨.ordinal, firstOrigin⟩]
private abbrev fullContext : Context := firstContext ++ [⟨.bits, secondOrigin⟩]

private def firstHas : Has fullContext firstField (.value .ordinal firstOrigin) :=
  .field rfl .root

private def secondRead : Has fullContext secondOrigin (.read (.packet .ordinal)) :=
  .pack .root firstHas

private def secondHas : Has fullContext (.field 1) (.value .bits secondOrigin) :=
  .field rfl secondRead

private def formedContext : CtxOK fullContext :=
  .append (.append .nil .root) (.pack .root (.field rfl .root))

private abbrev forwardOrigin : Expr := .pack .ordinal .root (.field 1)
private abbrev forwardContext : Context := [⟨.bits, forwardOrigin⟩, ⟨.ordinal, .root⟩]

/-- A whole-context read cannot admit a declaration that references its future prefix. -/
theorem two_field_prefix_formation :
    Nonempty (CtxOK fullContext) ∧
      Nonempty (Has forwardContext forwardOrigin (.read (.packet .ordinal))) ∧
      ¬ Nonempty (CtxOK forwardContext) := by
  refine ⟨⟨formedContext⟩, ⟨.pack .root (.field rfl .root)⟩, ?_⟩
  intro ⟨formed⟩
  have bounded := CtxOK.origin_scoped formed
    (rfl : forwardContext[0]? = some (⟨.bits, forwardOrigin⟩ : FieldDecl))
  change false = true at bounded
  cases bounded

private abbrev Telescope := Σ d : Fin 3, Σ v : V d, W ⟨d, v⟩

private def actualEnv : BareEnv fullContext Telescope where
  root := Sigma.fst
  packet f j r lookup state := by
    cases j with
    | zero =>
      cases f with
      | ordinal => exact ⟨state.1, state.2.1⟩
      | bits => simp [fullContext, firstContext] at lookup
    | succ j =>
      cases j with
      | zero =>
        cases f with
        | ordinal => simp [fullContext, firstContext] at lookup
        | bits => exact ⟨⟨state.1, state.2.1⟩, state.2.2⟩
      | succ j => simp [fullContext, firstContext] at lookup

private theorem lookup_cases (f : Family) (j : Nat) (r : Expr)
    (lookup : fullContext[j]? = some ⟨f, r⟩) :
    (f = .ordinal ∧ j = 0 ∧ r = firstOrigin) ∨
      (f = .bits ∧ j = 1 ∧ r = secondOrigin) := by
  cases j with
  | zero =>
    change some (⟨.ordinal, firstOrigin⟩ : FieldDecl) = some (⟨f, r⟩ : FieldDecl) at lookup
    have same := Option.some.inj lookup
    exact Or.inl ⟨(congrArg FieldDecl.family same).symm, rfl,
      (congrArg FieldDecl.origin same).symm⟩
  | succ j =>
    cases j with
    | zero =>
      change some (⟨.bits, secondOrigin⟩ : FieldDecl) = some (⟨f, r⟩ : FieldDecl) at lookup
      have same := Option.some.inj lookup
      exact Or.inr ⟨(congrArg FieldDecl.family same).symm, rfl,
        (congrArg FieldDecl.origin same).symm⟩
    | succ j => simp [fullContext, firstContext] at lookup

private theorem actualEnv_laws : EnvLaws actualEnv := by
  constructor
  intro f j r lookup origin state
  rcases lookup_cases f j r lookup with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · cases origin
    rfl
  · cases origin with
    | pack origin value =>
      cases origin
      cases value with
      | field lookup origin => rfl

/-- Both field packets retain actual parents and children under established field laws. -/
theorem fields_retain_actual_payloads (state : Telescope) :
    EnvLaws actualEnv ∧
      evalOperation firstHas actualEnv state = ⟨state.1, state.2.1⟩ ∧
      evalOperation secondHas actualEnv state = ⟨⟨state.1, state.2.1⟩, state.2.2⟩ ∧
      (⟨cast (domain_interpret .bits)
          (evalOperation (Has.originRead secondHas) actualEnv state),
        valueInFibre secondHas actualEnv actualEnv_laws state⟩ : Packet .bits) =
        evalOperation secondHas actualEnv state := by
  exact ⟨actualEnv_laws, rfl, rfl, packet_reconstruct secondHas actualEnv actualEnv_laws state⟩

private def narrowState : Telescope := ⟨(1 : Fin 3), ⟨⟨0, by decide⟩, fun _ => true⟩⟩
private def wideState : Telescope :=
  ⟨(1 : Fin 3), ⟨⟨2, by decide⟩, fun i => if i.val = 1 then false else true⟩⟩

/-- These are logical inhabitants, not native returned completions. -/
theorem different_second_widths_and_ordered_bits :
    (evalOperation firstHas actualEnv narrowState).1 =
      (evalOperation firstHas actualEnv wideState).1 ∧
      (evalOperation firstHas actualEnv narrowState).2.val = 0 ∧
      (evalOperation firstHas actualEnv wideState).2.val = 2 ∧
      (evalOperation secondHas actualEnv narrowState).1.2.val + 1 = 1 ∧
      (evalOperation secondHas actualEnv wideState).1.2.val + 1 = 3 ∧
      (evalOperation secondHas actualEnv narrowState).2 (0 : Fin 1) = true ∧
      (evalOperation secondHas actualEnv wideState).2 (0 : Fin 3) = true ∧
      (evalOperation secondHas actualEnv wideState).2 (1 : Fin 3) = false ∧
      (evalOperation secondHas actualEnv wideState).2 (2 : Fin 3) = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private abbrev pairedOrigin : Expr :=
  .fst .tri .bool (.pair .tri .bool .root (.bit false))
private def pairedRead : Has fullContext pairedOrigin (.read .tri) :=
  .fst (.pair .root (.bit false))
private def betaPlan : EqDeriv fullContext .tri pairedOrigin .root
    (.fstPair .tri .bool .root (.bit false)) := .fstPair .root (.bit false)
private def betaAlternative : EqDeriv fullContext .tri pairedOrigin .root
    (.symm (.symm (.fstPair .tri .bool .root (.bit false)))) := .symm (.symm betaPlan)

private def convertedField : Has fullContext
    (.convert .ordinal .root pairedOrigin (.symm (.fstPair .tri .bool .root (.bit false)))
      firstField) (.value .ordinal pairedOrigin) := .convert firstHas (.symm betaPlan)

/-- Different read syntax and plan presentations preserve the original whole packet. -/
theorem projection_conversion_preserves_packet (state : Telescope) :
    pairedOrigin ≠ (.root : Expr) ∧
      evalOperation convertedField actualEnv state = evalOperation firstHas actualEnv state ∧
      (evalOperation convertedField actualEnv state).1 =
        evalOperation pairedRead actualEnv state ∧
      evalOperation (.convert firstHas (.symm betaPlan)) actualEnv state =
        evalOperation (.convert firstHas (.symm betaAlternative)) actualEnv state := by
  have different : pairedOrigin ≠ (.root : Expr) := by
    intro impossible
    cases impossible
  refine ⟨different, rfl, ?_, ?_⟩
  · exact (origin_sound convertedField actualEnv actualEnv_laws state).trans
      (eval_coherent (Has.originRead convertedField) pairedRead actualEnv state)
  · exact convert_plan_irrel firstHas (.symm betaPlan) (.symm betaAlternative) actualEnv state

private def constructedZero : Has fullContext (.ordinalZero pairedOrigin)
    (.value .ordinal pairedOrigin) := .ordinalZero pairedRead
private def constructedLast : Has fullContext (.ordinalLast pairedOrigin)
    (.value .ordinal pairedOrigin) := .ordinalLast pairedRead
private def constructedBits : Has fullContext
    (.bitsPattern (.pack .ordinal pairedOrigin (.ordinalLast pairedOrigin))
      (.bit true) (.bit false))
    (.value .bits (.pack .ordinal pairedOrigin (.ordinalLast pairedOrigin))) :=
  .bitsPattern (.pack pairedRead constructedLast) (.bit true) (.bit false)
private def filledBits : Has fullContext
    (.bitsFill (.pack .ordinal pairedOrigin (.ordinalLast pairedOrigin)) (.bit true))
    (.value .bits (.pack .ordinal pairedOrigin (.ordinalLast pairedOrigin))) :=
  .bitsFill (.pack pairedRead constructedLast) (.bit true)

/-- Total constructors form exact packet origins and preserve ordered coordinates. -/
theorem total_construction_observed :
    (evalOperation constructedZero actualEnv wideState).2.val = 0 ∧
      (evalOperation constructedLast actualEnv wideState).1 = (1 : Fin 3) ∧
      (evalOperation constructedLast actualEnv wideState).2.val = 2 ∧
      (evalOperation constructedBits actualEnv wideState).1 =
        evalOperation (.pack pairedRead constructedLast) actualEnv wideState ∧
      (evalOperation constructedBits actualEnv wideState).2 (0 : Fin 3) = true ∧
      (evalOperation constructedBits actualEnv wideState).2 (1 : Fin 3) = false ∧
      (evalOperation constructedBits actualEnv wideState).2 (2 : Fin 3) = false ∧
      (evalOperation filledBits actualEnv wideState).2 (2 : Fin 3) = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def prefixFirstHas : Has firstContext firstField (.value .ordinal firstOrigin) :=
  .field rfl .root
private def prefixSecondRead : Has firstContext secondOrigin (.read (.packet .ordinal)) :=
  .pack .root prefixFirstHas
private abbrev prefixProjection : Expr :=
  .fst (.packet .ordinal) .bool (.pair (.packet .ordinal) .bool secondOrigin (.bit false))
private abbrev prefixPlan : EqPlan :=
  .fstPair (.packet .ordinal) .bool secondOrigin (.bit false)
private def prefixEquality : EqDeriv firstContext (.packet .ordinal)
    prefixProjection secondOrigin prefixPlan := .fstPair prefixSecondRead (.bit false)
private def weakenedField : Has fullContext firstField (.value .ordinal firstOrigin) :=
  Derivation.weaken_append [⟨.bits, secondOrigin⟩] prefixFirstHas
private def weakenedEquality : EqDeriv fullContext (.packet .ordinal)
    prefixProjection secondOrigin prefixPlan :=
  Derivation.weaken_append [⟨.bits, secondOrigin⟩] prefixEquality
private def recoveredOrigin : Has fullContext secondOrigin (.read (.packet .ordinal)) :=
  CtxOK.originRead formedContext (rfl : fullContext[1]? = some ⟨.bits, secondOrigin⟩)

/-- Checked adapters and append weakening preserve original absolute-level lookups. -/
theorem scope_adapters_and_append_weakening (state : Telescope) :
    firstContext[0]? = fullContext[0]? ∧
      weakenedField.toScoped.raw = firstField ∧
      weakenedField.toScoped.raw.Scoped fullContext.length ∧
      weakenedEquality.toScoped.raw = prefixPlan ∧
      weakenedEquality.toScoped.raw.Scoped fullContext.length ∧
      prefixProjection.Scoped fullContext.length ∧
      secondOrigin.Scoped fullContext.length ∧
      evalOperation weakenedField actualEnv state = evalOperation firstHas actualEnv state ∧
      evalOperation recoveredOrigin actualEnv state = evalOperation secondRead actualEnv state := by
  exact ⟨rfl, weakenedField.toScoped_raw, weakenedField.scoped,
    weakenedEquality.toScoped_raw, weakenedEquality.scoped,
    weakenedEquality.endpoints_scoped.1, weakenedEquality.endpoints_scoped.2,
    eval_coherent weakenedField firstHas actualEnv state,
    eval_coherent recoveredOrigin secondRead actualEnv state⟩

private abbrev wrongPair : Expr := .pair .tri .bool (.bit true) (.tri .one)
private abbrev wrongPlan : EqPlan := .refl .bool (.bit false)

/-- Raw scope checks references, not the correctness of read-sort annotations. -/
theorem scoped_annotations_do_not_imply_typing :
    wrongPair.Scoped 0 ∧
      ¬ Nonempty (Has fullContext wrongPair (.read (.pair .tri .bool))) ∧
      wrongPlan.Scoped 0 ∧
      ¬ Nonempty (EqDeriv fullContext .tri (.bit false) (.bit false) wrongPlan) := by
  refine ⟨rfl, ?_, rfl, ?_⟩
  · intro ⟨has⟩
    cases has with
    | pair left right => cases left
  · intro ⟨plan⟩
    cases plan

/-- A valid origin cannot change the family stored at an existing numeric declaration. -/
theorem field_family_declaration_mismatch_refused :
    (Expr.field 0).Scoped fullContext.length ∧
      Nonempty (Has fullContext secondOrigin (.read (.packet .ordinal))) ∧
      Nonempty (Has fullContext (.field 1) (.value .bits secondOrigin)) ∧
      ¬ Nonempty (Has fullContext (.field 0) (.value .bits secondOrigin)) := by
  refine ⟨rfl, ⟨secondRead⟩, ⟨secondHas⟩, ?_⟩
  intro ⟨has⟩
  cases has with
  | field lookup origin => simp [fullContext, firstContext] at lookup

end Minerva.Affect.DependentCode

/-- info: 'Minerva.Affect.DependentCode.two_field_prefix_formation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.two_field_prefix_formation

/-- info: 'Minerva.Affect.DependentCode.fields_retain_actual_payloads' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.fields_retain_actual_payloads

/-- info: 'Minerva.Affect.DependentCode.different_second_widths_and_ordered_bits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.different_second_widths_and_ordered_bits

/-- info: 'Minerva.Affect.DependentCode.projection_conversion_preserves_packet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.projection_conversion_preserves_packet

/-- info: 'Minerva.Affect.DependentCode.total_construction_observed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.total_construction_observed

/-- info: 'Minerva.Affect.DependentCode.scope_adapters_and_append_weakening' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.scope_adapters_and_append_weakening

/-- info: 'Minerva.Affect.DependentCode.scoped_annotations_do_not_imply_typing' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.scoped_annotations_do_not_imply_typing

/-- info: 'Minerva.Affect.DependentCode.field_family_declaration_mismatch_refused' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.field_family_declaration_mismatch_refused
