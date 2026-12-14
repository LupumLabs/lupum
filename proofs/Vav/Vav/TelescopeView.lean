import Vav.TelescopeExpansion

/-! Borrowed field maps reconstruct complete dependent values without materialization. -/

namespace Vav.TelescopeView

open Aeneas Aeneas.Std Result vav_core Telescope TelescopeSubstitution

attribute [local instance] Classical.propDecidable

def Valid (view : telescope.substitution.View) : Prop :=
  ∃ source, Formed source ∧ Formed view.context ∧
    Model.Fits source view.context view.terms ∧ Telescope.Fits source view.input

theorem view_spec (substitution : telescope.substitution.Substitution)
    (input : telescope.Environment) :
    telescope.substitution.Substitution.view substitution input =
      if substitution.source = input.context then
        ok (some ⟨substitution.target, alloc.vec.Vec.deref substitution.terms,
          alloc.vec.Vec.deref input.values⟩)
      else ok none := by
  simp [telescope.substitution.Substitution.view, same_context_spec]

theorem admitted (substitution : telescope.substitution.Substitution)
    (mapAdmitted : Model.Admitted substitution) (input : telescope.Environment)
    (inputFits : Telescope.Fits input.context input.values)
    (view : telescope.substitution.View)
    (call : telescope.substitution.Substitution.view substitution input = ok (some view)) :
    substitution.source = input.context ∧
      view = ⟨substitution.target, alloc.vec.Vec.deref substitution.terms,
        alloc.vec.Vec.deref input.values⟩ ∧ Valid view := by
  rw [view_spec] at call
  split at call
  · have same := Option.some.inj (Result.ok.inj call)
    subst view
    refine ⟨‹_›, rfl, substitution.source, mapAdmitted.1, mapAdmitted.2.1,
      mapAdmitted.2.2, ?_⟩
    simpa only [‹substitution.source = input.context›, Telescope.Fits, alloc.vec.Vec.deref] using inputFits
  · cases call

theorem context_spec (view : telescope.substitution.View) :
    telescope.substitution.View.impl.context view = ok view.context := rfl

theorem field_present (view : telescope.substitution.View) (valid : Valid view)
    (index : Fin view.terms.val.length) :
    (Model.evaluate view.input.val view.terms.val[index.val]).isSome := by
  obtain ⟨source, _, _, mapFits, inputFits⟩ := valid
  have targetBound : index.val < view.context.fields.val.length := by have := mapFits.count; omega
  let position : Usize := Usize.ofNatCore index.val (by have := view.terms.property; scalar_tac)
  obtain ⟨type, inferred, _⟩ := mapFits.field position targetBound
  obtain ⟨value, evaluation, _⟩ := inferred_evaluates source view.input inputFits
    view.terms.val[index.val] type inferred
  simp [evaluation]

def values (view : telescope.substitution.View) (valid : Valid view) : alloc.vec.Vec telescope.Value :=
  ⟨List.ofFn (fun index : Fin view.terms.val.length =>
    (Model.evaluate view.input.val view.terms.val[index.val]).get (field_present view valid index)),
    by simp; exact view.terms.property⟩

theorem evaluation (view : telescope.substitution.View) (valid : Valid view) :
    Model.Evaluates view.terms view.input (values view valid) := by
  refine ⟨by simp [values], ?_⟩
  intro index inside
  simp only [values, List.getElem_ofFn]
  exact (Option.some_get _).symm

theorem reconstruction (view : telescope.substitution.View) (valid : Valid view) :
    Formed view.context ∧ Telescope.Fits view.context (values view valid) := by
  have evaluated := evaluation view valid
  obtain ⟨source, _, targetFormed, mapFits, inputFits⟩ := valid
  exact ⟨targetFormed, reconstruct source view.context targetFormed view.terms mapFits
    view.input _ inputFits evaluated⟩

def decode (view : telescope.substitution.View) (valid : Valid view) : Interpretation view.context :=
  Telescope.decode ⟨view.context, values view valid⟩
    (reconstruction view valid).1 (reconstruction view valid).2

theorem decode_evaluation (view : telescope.substitution.View) (valid : Valid view)
    (output : alloc.vec.Vec telescope.Value) (evaluated : Model.Evaluates view.terms view.input output) :
    (decode view valid).val = output.val.map decodeValue := by
  have same := evaluations_unique view.terms view.input (values view valid) output (evaluation view valid) evaluated
  simp only [decode, Telescope.decode, same]

theorem get_outside (view : telescope.substitution.View) (position : Usize)
    (outside : view.terms.val.length ≤ position.val) :
    telescope.substitution.View.get view position = ok none := by
  have past : position ≥ Slice.len view.terms := outside
  simp only [telescope.substitution.View.get, if_pos past]

theorem get_inside (view : telescope.substitution.View) (position : Usize)
    (inside : position.val < view.terms.val.length) (value : telescope.Value)
    (evaluated : Model.evaluate view.input.val view.terms.val[position.val] = some value) :
    telescope.substitution.View.get view position = ok (some value) := by
  have before : ¬ position ≥ Slice.len view.terms := Nat.not_le.mpr inside
  rw [telescope.substitution.View.get, if_neg before,
    index_slice view.terms position inside]
  cases term : view.terms.val[position.val] with
  | Parameter index =>
    simp only [term, Model.evaluate] at evaluated
    obtain ⟨bound, same⟩ := List.getElem?_eq_some_iff.mp evaluated
    simp [bind_tc_ok, index_slice view.input index bound, same]
  | Literal literal =>
    simp only [term, Model.evaluate, Option.some.injEq] at evaluated
    simp [evaluated]

theorem get_spec (view : telescope.substitution.View) (valid : Valid view) (position : Usize) :
    telescope.substitution.View.get view position = ok ((values view valid).val[position.val]?) := by
  by_cases inside : position.val < view.terms.val.length
  · rw [List.getElem?_eq_getElem (by simpa [values] using inside)]
    exact get_inside view position inside _ ((evaluation view valid).field position inside)
  · rw [get_outside view position (Nat.le_of_not_lt inside)]
    simp [List.getElem?_eq_none (show (values view valid).val.length ≤ position.val by simpa [values] using Nat.le_of_not_lt inside)]

theorem evaluation_of_call (substitution : telescope.substitution.Substitution)
    (input : telescope.Environment) (view : telescope.substitution.View) (valid : Valid view)
    (call : telescope.substitution.Substitution.view substitution input = ok (some view)) :
    Model.Evaluates substitution.terms input.values (values view valid) := by
  rw [view_spec] at call
  split at call
  · have same := Option.some.inj (Result.ok.inj call)
    subst view
    exact ⟨(evaluation _ valid).count, (evaluation _ valid).field⟩
  · cases call

theorem agrees_with_owned (substitution : telescope.substitution.Substitution)
    (mapAdmitted : Model.Admitted substitution) (input output : telescope.Environment)
    (inputFits : Telescope.Fits input.context input.values)
    (view : telescope.substitution.View)
    (viewCall : telescope.substitution.Substitution.view substitution input = ok (some view))
    (allowance : Usize)
    (ownedCall : apply_telescope_substitution substitution input allowance = ok (.Ok output)) :
    output.context = view.context ∧ ∀ position : Usize,
      telescope.substitution.View.get view position = ok (output.values.val[position.val]?) := by
  obtain ⟨sameContext, retained, valid⟩ := admitted substitution mapAdmitted input inputFits view viewCall
  obtain ⟨context, evaluated, _, _⟩ := application_success substitution mapAdmitted input output
    sameContext inputFits allowance ownedCall
  have valuesSame : values view valid = output.values := by
    apply evaluations_unique view.terms view.input _ _ (evaluation view valid)
    subst view
    exact ⟨evaluated.count, evaluated.field⟩
  refine ⟨by simpa [retained] using context, ?_⟩
  intro position
  simpa only [valuesSame] using get_spec view valid position

theorem dependent_header (view : telescope.substitution.View) (valid : Valid view)
    (position length : Usize) (inside : position.val < view.context.fields.val.length)
    (field : view.context.fields.val[position.val] = .Vector length)
    (entries : alloc.vec.Vec Bool)
    (fetched : telescope.substitution.View.get view position = ok (some (.Vector entries))) :
    ∃ n, telescope.substitution.View.get view length = ok (some (.Length n)) ∧
      entries.val.length = n.val := by
  have fits := (reconstruction view valid).2
  have typed := fits.2 position inside
  rw [get_spec view valid] at fetched
  have actual := Result.ok.inj fetched
  simp only [ValueValid, field, actual] at typed
  obtain ⟨n, header, size⟩ := typed
  exact ⟨n, by rw [get_spec view valid, header], size⟩

theorem diagonal (view : telescope.substitution.View) (valid : Valid view)
    (first second : Usize) (firstBound : first.val < view.terms.val.length)
    (secondBound : second.val < view.terms.val.length)
    (same : view.terms.val[first.val] = view.terms.val[second.val]) :
    telescope.substitution.View.get view first = telescope.substitution.View.get view second := by
  have firstEvaluation := (evaluation view valid).field first firstBound
  have secondEvaluation := firstEvaluation
  rw [same] at secondEvaluation
  rw [get_inside view first firstBound _ firstEvaluation,
    get_inside view second secondBound _ secondEvaluation]

theorem identity (context : telescope.Context) (formed : Formed context)
    (substitution : telescope.substitution.Substitution)
    (identityCall : identity_telescope_substitution context = ok substitution)
    (input : telescope.Environment) (inputContext : input.context = context)
    (inputFits : Telescope.Fits input.context input.values)
    (view : telescope.substitution.View)
    (viewCall : telescope.substitution.Substitution.view substitution input = ok (some view)) :
    ∀ position : Usize, telescope.substitution.View.get view position = ok (input.values.val[position.val]?) := by
  obtain ⟨selected, run, _, target, mapAdmitted, parameters⟩ := identity_spec context formed
  have same := Result.ok.inj (run.symm.trans identityCall)
  subst selected
  have valid := (admitted substitution mapAdmitted input inputFits view viewCall).2.2
  have actual := evaluation_of_call substitution input view valid viewCall
  have count : substitution.terms.val.length = input.values.val.length := by
    have := mapAdmitted.2.2.count
    have := inputFits.1
    rw [target] at *
    rw [inputContext] at *
    omega
  have sameValues := evaluations_unique substitution.terms input.values (values view valid) input.values
    actual (identity_evaluates substitution.terms input.values count parameters)
  intro position
  simpa only [sameValues] using get_spec view valid position

theorem composition (after before composed : telescope.substitution.Substitution)
    (afterAdmitted : Model.Admitted after) (beforeAdmitted : Model.Admitted before)
    (sameContext : after.source = before.target) (input middle : telescope.Environment)
    (sourceContext : before.source = input.context) (inputFits : Telescope.Fits input.context input.values)
    (composeAllowance firstAllowance : Usize)
    (composeCall : compose_telescope_substitution after before composeAllowance = ok (.Ok composed))
    (firstCall : apply_telescope_substitution before input firstAllowance = ok (.Ok middle))
    (direct sequential : telescope.substitution.View)
    (directCall : telescope.substitution.Substitution.view composed input = ok (some direct))
    (sequentialCall : telescope.substitution.Substitution.view after middle = ok (some sequential)) :
    ∀ position : Usize,
      telescope.substitution.View.get direct position = telescope.substitution.View.get sequential position := by
  obtain ⟨_, _, composedTerms, composedAdmitted, _⟩ :=
    composition_success after before composed afterAdmitted beforeAdmitted sameContext composeAllowance composeCall
  obtain ⟨_, firstEvaluation, middleFits, _⟩ :=
    application_success before beforeAdmitted input middle sourceContext inputFits firstAllowance firstCall
  have directValid := (admitted composed composedAdmitted input inputFits direct directCall).2.2
  have sequentialValid := (admitted after afterAdmitted middle middleFits sequential sequentialCall).2.2
  have directEvaluation := evaluation_of_call composed input direct directValid directCall
  have sequentialEvaluation := evaluation_of_call after middle sequential sequentialValid sequentialCall
  have fused := composition_evaluates before.terms after.terms composed.terms input.values middle.values
    (values sequential sequentialValid) composedTerms firstEvaluation sequentialEvaluation
  have sameValues := evaluations_unique composed.terms input.values (values direct directValid)
    (values sequential sequentialValid) directEvaluation fused
  intro position
  rw [get_spec direct directValid, get_spec sequential sequentialValid, sameValues]

end Vav.TelescopeView

/-- info: 'Vav.TelescopeView.Valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeView.Valid

/-- info: 'Vav.TelescopeView.view_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeView.view_spec

/-- info: 'Vav.TelescopeView.admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeView.admitted

/-- info: 'Vav.TelescopeView.context_spec' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.TelescopeView.context_spec

/-- info: 'Vav.TelescopeView.field_present' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeView.field_present

/-- info: 'Vav.TelescopeView.values' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeView.values

/-- info: 'Vav.TelescopeView.evaluation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeView.evaluation

/-- info: 'Vav.TelescopeView.reconstruction' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeView.reconstruction

/-- info: 'Vav.TelescopeView.decode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeView.decode

/-- info: 'Vav.TelescopeView.decode_evaluation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeView.decode_evaluation

/-- info: 'Vav.TelescopeView.get_outside' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeView.get_outside

/-- info: 'Vav.TelescopeView.get_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeView.get_inside

/-- info: 'Vav.TelescopeView.get_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeView.get_spec

/-- info: 'Vav.TelescopeView.evaluation_of_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeView.evaluation_of_call

/-- info: 'Vav.TelescopeView.agrees_with_owned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeView.agrees_with_owned

/-- info: 'Vav.TelescopeView.dependent_header' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeView.dependent_header

/-- info: 'Vav.TelescopeView.diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeView.diagonal

/-- info: 'Vav.TelescopeView.identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeView.identity

/-- info: 'Vav.TelescopeView.composition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeView.composition
