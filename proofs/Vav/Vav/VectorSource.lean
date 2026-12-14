import Vav.VectorView

/-! Complete source agreement across admitted capture representations. -/

namespace Vav.VectorView

open Aeneas Aeneas.Std Result vav_core

structure SameSource (first second : vector.CapturedView) : Prop where
  program : first.program = second.program
  context : first.environment.context = second.environment.context
  field : first.field = second.field
  fields : ∀ position, telescope.substitution.View.get first.environment position =
    telescope.substitution.View.get second.environment position

theorem SameSource.refl (source : vector.CapturedView) : SameSource source source :=
  ⟨rfl, rfl, rfl, fun _ => rfl⟩

theorem SameSource.symm {first second : vector.CapturedView} (same : SameSource first second) :
    SameSource second first :=
  ⟨same.program.symm, same.context.symm, same.field.symm, fun index => (same.fields index).symm⟩

theorem SameSource.trans {first second third : vector.CapturedView}
    (left : SameSource first second) (right : SameSource second third) : SameSource first third :=
  ⟨left.program.trans right.program, left.context.trans right.context,
    left.field.trans right.field, fun index => (left.fields index).trans (right.fields index)⟩

theorem SameSource.values {first second : vector.CapturedView} (same : SameSource first second)
    (firstValid : TelescopeView.Valid first.environment)
    (secondValid : TelescopeView.Valid second.environment) :
    TelescopeView.values first.environment firstValid =
      TelescopeView.values second.environment secondValid := by
  have firstFits := (TelescopeView.reconstruction first.environment firstValid).2
  have secondFits := (TelescopeView.reconstruction second.environment secondValid).2
  have count : (TelescopeView.values first.environment firstValid).val.length =
      (TelescopeView.values second.environment secondValid).val.length := by
    have := firstFits.1
    have := secondFits.1
    rw [same.context] at *
    omega
  apply Subtype.ext
  apply List.ext_getElem count
  intro index inside other
  have small : index < 2 ^ UScalarTy.Usize.numBits := by
    have := (TelescopeView.values first.environment firstValid).property
    scalar_tac
  let position := Usize.ofNatCore index small
  have actual := same.fields position
  rw [TelescopeView.get_spec first.environment firstValid,
    TelescopeView.get_spec second.environment secondValid] at actual
  have leftBound : position.val < (TelescopeView.values first.environment firstValid).val.length := inside
  have rightBound : position.val < (TelescopeView.values second.environment secondValid).val.length := other
  rw [List.getElem?_eq_getElem leftBound, List.getElem?_eq_getElem rightBound] at actual
  exact Option.some.inj (Result.ok.inj actual)

theorem SameSource.decode {first second : vector.CapturedView} (same : SameSource first second)
    (firstValid : TelescopeView.Valid first.environment)
    (secondValid : TelescopeView.Valid second.environment) :
    (TelescopeView.decode first.environment firstValid).val =
      (TelescopeView.decode second.environment secondValid).val := by
  simp only [TelescopeView.decode, Telescope.decode, same.values firstValid secondValid]

theorem capture_same_source (program : vector.Program) (code : Indexed.Term 1)
    (programRealized : Vector.Realizes program code)
    (first second : telescope.substitution.View)
    (firstValid : TelescopeView.Valid first) (secondValid : TelescopeView.Valid second)
    (context : first.context = second.context)
    (fields : ∀ position, telescope.substitution.View.get first position =
      telescope.substitution.View.get second position)
    (field : Usize) (left right : vector.CapturedView)
    (leftCall : vector.Program.capture_view program first field = ok (some left))
    (rightCall : vector.Program.capture_view program second field = ok (some right)) :
    SameSource left right ∧ Realizes left code ∧ Realizes right code := by
  obtain ⟨leftRealized, leftProgram, leftEnvironment, leftField⟩ :=
    admitted program code programRealized first firstValid field left leftCall
  obtain ⟨rightRealized, rightProgram, rightEnvironment, rightField⟩ :=
    admitted program code programRealized second secondValid field right rightCall
  exact ⟨⟨leftProgram.trans rightProgram.symm,
    by simpa only [leftEnvironment, rightEnvironment] using context,
    leftField.trans rightField.symm,
    by simpa only [leftEnvironment, rightEnvironment] using fields⟩,
    leftRealized, rightRealized⟩

theorem capture_composition (program : vector.Program) (code : Indexed.Term 1)
    (programRealized : Vector.Realizes program code)
    (after before composed : telescope.substitution.Substitution)
    (afterAdmitted : TelescopeSubstitution.Model.Admitted after)
    (beforeAdmitted : TelescopeSubstitution.Model.Admitted before)
    (sameContext : after.source = before.target) (input middle : telescope.Environment)
    (sourceContext : before.source = input.context) (inputFits : Telescope.Fits input.context input.values)
    (composeAllowance firstAllowance : Usize)
    (composeCall : compose_telescope_substitution after before composeAllowance = ok (.Ok composed))
    (firstCall : apply_telescope_substitution before input firstAllowance = ok (.Ok middle))
    (direct sequential : telescope.substitution.View)
    (directCall : telescope.substitution.Substitution.view composed input = ok (some direct))
    (sequentialCall : telescope.substitution.Substitution.view after middle = ok (some sequential))
    (field : Usize) (left right : vector.CapturedView)
    (leftCall : vector.Program.capture_view program direct field = ok (some left))
    (rightCall : vector.Program.capture_view program sequential field = ok (some right)) :
    SameSource left right ∧ Realizes left code ∧ Realizes right code := by
  obtain ⟨_, target, _, composedAdmitted, _⟩ :=
    TelescopeSubstitution.composition_success after before composed afterAdmitted beforeAdmitted
      sameContext composeAllowance composeCall
  obtain ⟨_, _, middleFits, _⟩ := TelescopeSubstitution.application_success before beforeAdmitted
    input middle sourceContext inputFits firstAllowance firstCall
  obtain ⟨_, directShape, directValid⟩ :=
    TelescopeView.admitted composed composedAdmitted input inputFits direct directCall
  obtain ⟨_, sequentialShape, sequentialValid⟩ :=
    TelescopeView.admitted after afterAdmitted middle middleFits sequential sequentialCall
  apply capture_same_source program code programRealized direct sequential directValid sequentialValid
    (by simpa only [directShape, sequentialShape] using target)
    (TelescopeView.composition after before composed afterAdmitted beforeAdmitted sameContext
      input middle sourceContext inputFits composeAllowance firstAllowance composeCall firstCall
      direct sequential directCall sequentialCall) field left right leftCall rightCall

end Vav.VectorView

/-- info: 'Vav.VectorView.SameSource.refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.VectorView.SameSource.refl

/-- info: 'Vav.VectorView.SameSource.symm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.VectorView.SameSource.symm

/-- info: 'Vav.VectorView.SameSource.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.VectorView.SameSource.trans

/-- info: 'Vav.VectorView.SameSource.values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.VectorView.SameSource.values

/-- info: 'Vav.VectorView.SameSource.decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.VectorView.SameSource.decode

/-- info: 'Vav.VectorView.capture_same_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.VectorView.capture_same_source

/-- info: 'Vav.VectorView.capture_composition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.VectorView.capture_composition
