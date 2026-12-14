import Minerva.Integration.DependentCodeDcbpvMinusComposition

/-! Concrete controls for C2 and C3 on the computed unequal-width table of
`DependentCodeDcbpvMinusExamples`. The fixtures repeat that file's private definitions. -/

namespace Minerva.Integration.DependentCodeDcbpvMinusCompositionExamples

open CategoryTheory MinervaOrder FunctorToTypesSlice RestrictedEvidence
open FutureEvidence Refinement DependentExtension
open Minerva.Affect Minerva.Affect.DependentCode
open DependentCodeDcbpvMinus
open scoped Classical

private abbrev ordinalContext : Context := [⟨.ordinal, .root⟩]
private abbrev ordinal : Expr := .pack .ordinal .root (.field 0)
private abbrev bitsContext : Context := ordinalContext ++ [⟨.bits, ordinal⟩]
private def ordinalFormed : CtxOK ordinalContext := .append .nil .root
private def ordinalRead : Has ordinalContext ordinal (.read (.packet .ordinal)) :=
  .pack .root (.field rfl .root)
private def bitsFormed : CtxOK bitsContext := .append ordinalFormed ordinalRead
private def retainedRead : Has bitsContext ordinal (.read (.packet .ordinal)) :=
  ordinalRead.weaken_append [⟨.bits, ordinal⟩]

private def table : TypedSubst bitsContext ordinalContext where
  data := { root := ⟨.root, rfl⟩, images := [⟨.ordinalLast .root, rfl⟩], length := rfl }
  sourceFormed := bitsFormed
  targetFormed := ordinalFormed
  rootTyping := .root
  fieldTyping level family origin found := by
    cases level with
    | zero =>
        change some (FieldDecl.mk .ordinal .root) = some (FieldDecl.mk family origin) at found
        cases Option.some.inj found
        exact .ordinalLast .root
    | succ level => cases level <;> cases found

private def producer : Scheduled.Formed ordinalContext .bits ordinal
    (.choice (.emit 5 (.bitsFill ordinal (.bit true))) (.emit 3 (.bitsFill ordinal (.bit true)))) :=
  .choice (.emit (.bitsFill ordinalRead (.bit true))) (.emit (.bitsFill ordinalRead (.bit true)))
private def suffix : Nested.Formed bitsContext (.call .bits ordinal (.emit 4 (.field 1)) .done) :=
  .call retainedRead (.emit (.field rfl retainedRead)) .done
private def program : Nested.Program ordinalContext where
  raw := .call .bits ordinal
    (.choice (.emit 5 (.bitsFill ordinal (.bit true))) (.emit 3 (.bitsFill ordinal (.bit true))))
    (.call .bits ordinal (.emit 4 (.field 1)) .done)
  context := ordinalFormed
  formed := .call ordinalRead producer suffix

private def oldOrdinal : Packet .ordinal := ⟨(1 : Fin 3), (0 : Fin 3)⟩
private def oldBits : Packet .bits := ⟨oldOrdinal, fun _ => false⟩
private def snapshot : LawfulPackets bitsContext :=
  ((LawfulPackets.nil 1).snoc (.root : Has [] .root (.read .tri)) oldOrdinal rfl).snoc
    ordinalRead oldBits rfl
private abbrev rootValues : Nat ⥤ Type := (Functor.const Nat).obj Bool
private abbrev outer : Formation.Tail rootValues := .assignment

/-- C2 on the computed table followed by the identity table. -/
theorem computed_composition :
    term (program.formed.subst (table.comp (TypedSubst.id ordinalFormed))) (𝟭 Nat) outer ≫
        resultComparison program.formed (table.comp (TypedSubst.id ordinalFormed)) outer ≫
          (compositionCertificate table (TypedSubst.id ordinalFormed) outer (target program.formed outer)).hom =
      term ((program.formed.subst (TypedSubst.id ordinalFormed)).subst table) (𝟭 Nat) outer ≫
        resultComparison (program.formed.subst (TypedSubst.id ordinalFormed)) table outer ≫
          ((dcbpvMinus Nat).computations.reindex (contextMap table outer)).map
            (resultComparison program.formed (TypedSubst.id ordinalFormed) outer) :=
  term_substitution_comp program.formed table (TypedSubst.id ordinalFormed) (𝟭 Nat) outer

/-- C3 on the program context: the identity table returns the original model term. -/
theorem computed_identity :
    term (program.formed.subst (TypedSubst.id ordinalFormed)) (𝟭 Nat) outer ≫
        resultComparison program.formed (TypedSubst.id ordinalFormed) outer ≫
          (identityCertificate ordinalFormed outer (target program.formed outer)).hom =
      term program.formed (𝟭 Nat) outer :=
  term_substitution_id program.formed ordinalFormed (𝟭 Nat) outer

/-- Both bracketings of identity, the computed table, and identity agree. -/
theorem computed_bracketing :
    term (program.formed.subst (((TypedSubst.id bitsFormed).comp table).comp
        (TypedSubst.id ordinalFormed))) (𝟭 Nat) outer ≫
        resultComparison program.formed (((TypedSubst.id bitsFormed).comp table).comp
          (TypedSubst.id ordinalFormed)) outer ≫
          (compositionCertificate ((TypedSubst.id bitsFormed).comp table) (TypedSubst.id ordinalFormed) outer
            (target program.formed outer)).hom ≫
            (compositionCertificate (TypedSubst.id bitsFormed) table outer
              (((dcbpvMinus Nat).computations.reindex
                (contextMap (TypedSubst.id ordinalFormed) outer)).obj
                  (target program.formed outer))).hom =
      term (program.formed.subst ((TypedSubst.id bitsFormed).comp
        (table.comp (TypedSubst.id ordinalFormed)))) (𝟭 Nat) outer ≫
        resultComparison program.formed ((TypedSubst.id bitsFormed).comp
          (table.comp (TypedSubst.id ordinalFormed))) outer ≫
          (compositionCertificate (TypedSubst.id bitsFormed) (table.comp (TypedSubst.id ordinalFormed)) outer
            (target program.formed outer)).hom ≫
            ((dcbpvMinus Nat).computations.reindex
              (contextMap (TypedSubst.id bitsFormed) outer)).map
                (compositionCertificate table (TypedSubst.id ordinalFormed) outer
                  (target program.formed outer)).hom :=
  bracketing_pin program.formed (TypedSubst.id bitsFormed) table (TypedSubst.id ordinalFormed)
    (𝟭 Nat) outer

/-- The identity table fixes the snapshot at every formation certificate. -/
theorem identity_fixes_snapshot (contextFormed : CtxOK bitsContext) :
    Nested.pullSnapshot (TypedSubst.id contextFormed) snapshot = snapshot :=
  (Nested.pullSnapshot_identity_iff contextFormed snapshot).mpr
    (snapshot_aligned contextFormed snapshot)

/-- The identity table is the identity of the actual comprehension at the bits context. -/
theorem bits_identity_context :
    contextMap (TypedSubst.id bitsFormed) outer = 𝟙 (inputContext bitsContext outer) :=
  contextMap_id bitsFormed outer

end Minerva.Integration.DependentCodeDcbpvMinusCompositionExamples

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinusCompositionExamples.computed_composition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinusCompositionExamples.computed_composition

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinusCompositionExamples.computed_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinusCompositionExamples.computed_identity

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinusCompositionExamples.computed_bracketing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinusCompositionExamples.computed_bracketing

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinusCompositionExamples.identity_fixes_snapshot' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinusCompositionExamples.identity_fixes_snapshot

/-- info: 'Minerva.Integration.DependentCodeDcbpvMinusCompositionExamples.bits_identity_context' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeDcbpvMinusCompositionExamples.bits_identity_context
