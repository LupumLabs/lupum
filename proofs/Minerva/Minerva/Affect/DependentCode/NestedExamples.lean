import Minerva.Affect.DependentCode.NestedSubstitution

/-! Opt-in finite lexical admission and whole-packet substitution controls. -/

namespace Minerva.Affect.DependentCode.NestedExamples

open Nested

private abbrev ordinalContext : Context := [⟨.ordinal, .root⟩]
private abbrev ordinal : Expr := .pack .ordinal .root (.field 0)
private abbrev pattern : Expr := .bitsPattern ordinal (.bit true) (.bit false)
private abbrev bitsContext : Context := ordinalContext ++ [⟨.bits, ordinal⟩]

private def ordinalFormed : CtxOK ordinalContext := .append .nil .root
private def ordinalRead : Has ordinalContext ordinal (.read (.packet .ordinal)) :=
  .pack .root (.field rfl .root)
private def bitsFormed : CtxOK bitsContext := .append ordinalFormed ordinalRead
private def retainedOrdinal : Has bitsContext ordinal (.read (.packet .ordinal)) :=
  ordinalRead.weaken_append [⟨.bits, ordinal⟩]

private abbrev threeCalls : Code :=
  .call .ordinal .root (.emit 1 (.ordinalLast .root))
    (.call .bits ordinal (.choice (.emit 2 pattern) (.emit 4 pattern))
      (.call .bits ordinal (.emit 3 (.field 1)) .done))

private def reference : Program [] where
  raw := threeCalls
  context := .nil
  formed := .call .root (.emit (.ordinalLast .root))
    (.call ordinalRead (.choice (.emit (.bitsPattern ordinalRead (.bit true) (.bit false)))
      (.emit (.bitsPattern ordinalRead (.bit true) (.bit false))))
      (.call retainedOrdinal (.emit (.field rfl retainedOrdinal)) .done))

private theorem accepted : (Nested.Admission.admit [] threeCalls).isOk = true := by rfl'

private def checked : {program : Program [] // program.raw = threeCalls} :=
  match result : Nested.Admission.admit [] threeCalls with
  | .ok program => program
  | .error _ => False.elim (by
      have success := accepted
      simp [result, Except.isOk, Except.toBool] at success)

/-- The actual checker retains a three-call tree with newly available absolute field levels. -/
theorem depth_three_admission_retains_tree :
    Nested.Admission.admit [] threeCalls = .ok checked ∧
      checked.val.raw = threeCalls ∧ threeCalls.depth = 3 ∧
      threeCalls.finalContext [] = bitsContext ++ [⟨.bits, ordinal⟩] := by
  exact ⟨by rfl', checked.property, rfl, rfl⟩

private abbrev badTail : Code := .call .bits .root .empty .done

/-- Neither an empty producer nor a far-future gate can mask an ill-formed lexical body. -/
theorem malformed_continuations_checked :
    Nested.Admission.admit [] (.call .ordinal .root .empty badTail) =
      .error (.producer 1 (.origin
        ⟨[], .hasMismatch (.read (.packet .ordinal)) (.read .tri)⟩)) ∧
    Nested.Admission.admit []
      (.call .ordinal .root (.gate 1000 (.emit 1000 (.ordinalLast .root))) badTail) =
      .error (.producer 1 (.origin
        ⟨[], .hasMismatch (.read (.packet .ordinal)) (.read .tri)⟩)) := by
  constructor <;> rfl'

/-- A declaration cannot use a future packet even when its own producer is empty. -/
theorem forward_origin_refused :
    Nested.Admission.admit [] (.call .bits ordinal .empty .done) =
      .error (.producer 0 (.origin ⟨[.packValue], .missingField 0 0⟩)) := by rfl'

private def computedData : ScopedSubst bitsContext.length bitsContext.length where
  root := ⟨.root, rfl⟩
  images := [⟨.field 0, by rfl⟩, ⟨.bitsFill ordinal (.bit false), by rfl⟩]
  length := rfl

private def computed : TypedSubst bitsContext bitsContext where
  data := computedData
  sourceFormed := bitsFormed
  targetFormed := bitsFormed
  rootTyping := .root
  fieldTyping level family origin found := by
    cases level with
    | zero =>
        change some (⟨.ordinal, .root⟩ : FieldDecl) = some ⟨family, origin⟩ at found
        cases Option.some.inj found
        exact .field rfl .root
    | succ level =>
        cases level with
        | zero =>
            change some (⟨.bits, ordinal⟩ : FieldDecl) = some ⟨family, origin⟩ at found
            cases Option.some.inj found
            exact .bitsFill retainedOrdinal (.bit false)
        | succ level => simp [bitsContext, ordinalContext] at found

private def afterCaptures : Program bitsContext where
  raw := .call .bits ordinal (.emit 3 (.field 1))
    (.call .bits ordinal (.emit 4 (.field 2)) .done)
  context := bitsFormed
  formed := .call retainedOrdinal (.emit (.field rfl retainedOrdinal))
    (.call (retainedOrdinal.weaken_append [⟨.bits, ordinal⟩])
      (.emit (.field rfl (retainedOrdinal.weaken_append [⟨.bits, ordinal⟩]))) .done)

/-- An older whole bits packet is recomputed; the next fresh packet remains the fresh field. -/
theorem lifted_nonidentity_whole_packet :
    (afterCaptures.subst computed).raw =
      .call .bits ordinal (.emit 3 (.bitsFill ordinal (.bit false)))
        (.call .bits ordinal (.emit 4 (.field 2)) .done) ∧
      computed.data.image 1 ≠ (.field 1 : Expr) ∧
      (computed.lift .bits ordinal retainedOrdinal).data.image 2 = .field 2 ∧
      (∃ admitted, Nested.Admission.admit bitsContext
        (afterCaptures.raw.subst computed.data) = .ok admitted) := by
  refine ⟨by rfl', ?_, by rfl', afterCaptures.admit_subst computed⟩
  intro same
  cases same

/-- Both complete raw trees and their recursively lifted binders satisfy the admitted laws. -/
theorem lifted_identity_composition :
    afterCaptures.raw.subst (TypedSubst.id bitsFormed).data = afterCaptures.raw ∧
      (afterCaptures.raw.subst computed.data).subst computed.data =
        afterCaptures.raw.subst (computed.comp computed).data :=
  ⟨afterCaptures.formed.subst_id_raw bitsFormed,
    afterCaptures.formed.subst_comp_raw computed computed⟩

private def widerData : ScopedSubst bitsContext.length ordinalContext.length where
  root := ⟨.root, rfl⟩
  images := [⟨.field 0, rfl⟩]
  length := rfl

private def wider : TypedSubst bitsContext ordinalContext where
  data := widerData
  sourceFormed := bitsFormed
  targetFormed := ordinalFormed
  rootTyping := .root
  fieldTyping level family origin found := by
    cases level with
    | zero =>
        change some (⟨.ordinal, .root⟩ : FieldDecl) = some ⟨family, origin⟩ at found
        cases Option.some.inj found
        exact .field rfl .root
    | succ level => simp [ordinalContext] at found

private def oneCapture : Program ordinalContext where
  raw := .call .bits ordinal (.emit 1 pattern)
    (.call .bits ordinal (.emit 2 (.field 1)) .done)
  context := ordinalFormed
  formed := .call ordinalRead (.emit (.bitsPattern ordinalRead (.bit true) (.bit false)))
    (.call retainedOrdinal (.emit (.field rfl retainedOrdinal)) .done)

/-- The fresh target level 1 becomes source level 2, past an unrelated captured bits packet. -/
theorem unequal_width_fresh_packet_not_captured :
    bitsContext.length = 2 ∧ ordinalContext.length = 1 ∧
      (wider.lift .bits ordinal ordinalRead).data.image 0 = .field 0 ∧
      (wider.lift .bits ordinal ordinalRead).data.image 1 = .field 2 ∧
      (oneCapture.subst wider).raw =
        .call .bits ordinal (.emit 1 pattern)
          (.call .bits ordinal (.emit 2 (.field 2)) .done) ∧
      (∃ admitted, Nested.Admission.admit bitsContext
        (oneCapture.raw.subst wider.data) = .ok admitted) := by
  exact ⟨rfl, rfl, by rfl', by rfl', by rfl', oneCapture.admit_subst wider⟩

end Minerva.Affect.DependentCode.NestedExamples

/-- info: 'Minerva.Affect.DependentCode.NestedExamples.depth_three_admission_retains_tree' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.NestedExamples.depth_three_admission_retains_tree

/-- info: 'Minerva.Affect.DependentCode.NestedExamples.malformed_continuations_checked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.NestedExamples.malformed_continuations_checked

/-- info: 'Minerva.Affect.DependentCode.NestedExamples.forward_origin_refused' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.NestedExamples.forward_origin_refused

/-- info: 'Minerva.Affect.DependentCode.NestedExamples.lifted_nonidentity_whole_packet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.NestedExamples.lifted_nonidentity_whole_packet

/-- info: 'Minerva.Affect.DependentCode.NestedExamples.lifted_identity_composition' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.NestedExamples.lifted_identity_composition

/-- info: 'Minerva.Affect.DependentCode.NestedExamples.unequal_width_fresh_packet_not_captured' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.NestedExamples.unequal_width_fresh_packet_not_captured
