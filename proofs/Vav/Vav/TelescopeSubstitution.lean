import Vav.Telescope

/-! Complete source-indexed field maps and dependent interpretation. -/

namespace Vav.TelescopeSubstitution

open Aeneas Aeneas.Std Result vav_core Telescope

attribute [local instance] Classical.propDecidable

namespace Model

def fieldType : telescope.Field → telescope.substitution.Type
  | .Boolean => .Boolean
  | .Length => .Length
  | .Vector length => .Vector (.Parameter length)

def literalType : telescope.Value → telescope.substitution.Type
  | .Boolean _ => .Boolean
  | .Length _ => .Length
  | .Vector entries => .Vector (.Literal (alloc.vec.Vec.len entries))

def infer (source : List telescope.Field) : telescope.substitution.Term → Option telescope.substitution.Type
  | .Parameter index => source[index.val]?.map fieldType
  | .Literal value => some (literalType value)

def lengthTerm : telescope.substitution.Term → Option telescope.substitution.Length
  | .Parameter index => some (.Parameter index)
  | .Literal (.Length length) => some (.Literal length)
  | _ => none

def expected (terms : List telescope.substitution.Term) : telescope.Field → Option telescope.substitution.Type
  | .Boolean => some .Boolean
  | .Length => some .Length
  | .Vector index => (terms[index.val]? >>= lengthTerm).map .Vector

def FieldFits (source : List telescope.Field) (terms : List telescope.substitution.Term)
    (field : telescope.Field) (term : telescope.substitution.Term) : Prop :=
  ∃ type, infer source term = some type ∧ expected terms field = some type

structure Fits (source target : telescope.Context) (terms : alloc.vec.Vec telescope.substitution.Term) : Prop where
  count : terms.val.length = target.fields.val.length
  field : ∀ index : Usize, (bound : index.val < target.fields.val.length) →
    FieldFits source.fields.val terms.val target.fields.val[index.val] (terms.val[index.val]'(by omega))

def Admitted (substitution : telescope.substitution.Substitution) : Prop :=
  Formed substitution.source ∧ Formed substitution.target ∧
    Fits substitution.source substitution.target substitution.terms

def evaluate (input : List telescope.Value) : telescope.substitution.Term → Option telescope.Value
  | .Parameter index => input[index.val]?
  | .Literal value => some value

structure Evaluates (terms : alloc.vec.Vec telescope.substitution.Term)
    (input output : alloc.vec.Vec telescope.Value) : Prop where
  count : output.val.length = terms.val.length
  field : ∀ index : Usize, (bound : index.val < terms.val.length) →
    evaluate input.val terms.val[index.val] = some (output.val[index.val]'(by omega))

def TypedValue (input : List telescope.Value) : telescope.substitution.Type → telescope.Value → Prop
  | .Boolean, .Boolean _ | .Length, .Length _ => True
  | .Vector (.Parameter index), .Vector entries =>
    ∃ length, input[index.val]? = some (.Length length) ∧ entries.val.length = length.val
  | .Vector (.Literal length), .Vector entries => entries.val.length = length.val
  | _, _ => False

end Model

theorem same_length_spec (left right : telescope.substitution.Length) :
    telescope.substitution.same_length left right = ok (decide (left = right)) := by
  classical
  cases left <;> cases right <;>
    simp [telescope.substitution.same_length, lift, core.cmp.impls.PartialEqUsize.eq]

theorem length_term_spec (term : telescope.substitution.Term) :
    telescope.substitution.length_term term = ok (Model.lengthTerm term) := by
  cases term with
  | Parameter index => rfl
  | Literal value => cases value <;> rfl

theorem infer_spec (source : Slice telescope.Field) (term : telescope.substitution.Term) :
    telescope.substitution.infer source term = ok (Model.infer source.val term) := by
  cases term with
  | Parameter index =>
    rw [telescope.substitution.infer]
    by_cases inside : index.val < source.val.length
    · have notPast : ¬ index ≥ Slice.len source := Nat.not_le.mpr inside
      rw [if_neg notPast, index_slice source index inside]
      cases field : source.val[index.val] <;>
        simp [Model.infer, Model.fieldType, List.getElem?_eq_getElem inside, field]
    · have past : index ≥ Slice.len source := Nat.le_of_not_lt inside
      rw [if_pos past]
      simp [Model.infer, List.getElem?_eq_none (Nat.le_of_not_lt inside)]
  | Literal value => cases value <;> rfl

theorem check_term_spec (source target : Slice telescope.Field)
    (terms : Slice telescope.substitution.Term) (position : Usize)
    (targetBound : position.val < target.val.length)
    (termBound : position.val < terms.val.length)
    (dependencies : ∀ length, target.val[position.val] = .Vector length → length.val < terms.val.length) :
    ∃ checked, telescope.substitution.check_term source target terms position = ok checked ∧
      (checked = .Ok () ↔ Model.FieldFits source.val terms.val target.val[position.val] terms.val[position.val]) := by
  classical
  rw [telescope.substitution.check_term, index_slice terms position termBound]
  simp only [bind_tc_ok, infer_spec]
  cases inferred : Model.infer source.val terms.val[position.val] with
  | none =>
    cases selected : terms.val[position.val] <;>
      simp_all [Model.FieldFits]
  | some type =>
    simp only [bind_tc_ok, index_slice target position targetBound]
    cases field : target.val[position.val] with
    | Boolean => cases type <;> simp [Model.FieldFits, Model.expected, inferred]
    | Length => cases type <;> simp [Model.FieldFits, Model.expected, inferred]
    | Vector length =>
      have bound := dependencies length field
      cases type with
      | Boolean =>
        cases expected : Model.lengthTerm terms.val[length.val] <;>
          simp [Model.FieldFits, Model.expected, inferred, List.getElem?_eq_getElem bound, expected]
      | Length =>
        cases expected : Model.lengthTerm terms.val[length.val] <;>
          simp [Model.FieldFits, Model.expected, inferred, List.getElem?_eq_getElem bound, expected]
      | Vector actual =>
        simp only [bind_tc_ok, index_slice terms length bound, length_term_spec]
        cases expected : Model.lengthTerm terms.val[length.val] with
        | none => simp [Model.FieldFits, Model.expected, inferred,
            List.getElem?_eq_getElem bound, expected]
        | some lengthTerm =>
          simp only [bind_tc_ok, same_length_spec]
          by_cases same : lengthTerm = actual <;>
            simp [same, Model.FieldFits, Model.expected, inferred,
              List.getElem?_eq_getElem bound, expected]

theorem admission_spec (source target : telescope.Context) (targetFormed : Formed target)
    (terms : alloc.vec.Vec telescope.substitution.Term) :
    ∃ result, admit_telescope_substitution source target terms = ok result ∧
      (result = .Ok ⟨source, target, terms⟩ ↔ Model.Fits source target terms) ∧
      (∀ substitution, result = .Ok substitution → substitution = ⟨source, target, terms⟩) := by
  by_cases count : terms.val.length = target.fields.val.length
  · obtain ⟨checked, run, agrees⟩ := scan_spec (alloc.vec.Vec.len terms)
      (telescope.substitution.check_term (alloc.vec.Vec.deref source.fields)
        (alloc.vec.Vec.deref target.fields) (alloc.vec.Vec.deref terms))
      (fun position => ∃ ht : position < target.fields.val.length, ∃ hs : position < terms.val.length,
        Model.FieldFits source.fields.val terms.val target.fields.val[position] terms.val[position])
      (by
        intro index bound
        change index.val < terms.val.length at bound
        have targetBound : index.val < target.fields.val.length := by omega
        obtain ⟨checked, run, iff⟩ := check_term_spec _ _ _ index targetBound bound
          (by
            intro length field
            have valid := targetFormed index targetBound
            simp only [FieldValid, List.getElem?_eq_getElem targetBound, field] at valid
            exact Nat.lt_of_lt_of_le valid.1 (by omega))
        exact ⟨checked, run, ⟨fun yes => ⟨targetBound, bound, iff.mp yes⟩, fun ⟨_, _, valid⟩ => iff.mpr valid⟩⟩)
    have actual : telescope.substitution.check_terms_loop (alloc.vec.Vec.deref source.fields)
        (alloc.vec.Vec.deref target.fields) (alloc.vec.Vec.deref terms) 0#usize (.Ok ()) = ok checked := run
    have sameLen : alloc.vec.Vec.len terms = alloc.vec.Vec.len target.fields := UScalar.eq_of_val_eq count
    cases checked with
    | Ok value =>
      cases value
      refine ⟨.Ok ⟨source, target, terms⟩, ?_, ?_, ?_⟩
      · simp [admit_telescope_substitution, telescope.substitution.Substitution.new,
          sameLen, telescope.substitution.check_terms, actual]
        rfl
      · constructor
        · intro _
          refine ⟨count, ?_⟩
          intro index bound
          exact (agrees.mp rfl index (by change index.val < terms.val.length; omega)).choose_spec.choose_spec
        · intro _; rfl
      · intro substitution same; cases same; rfl
    | Err error =>
      refine ⟨.Err error, ?_, ?_, ?_⟩
      · simp [admit_telescope_substitution, telescope.substitution.Substitution.new,
          sameLen, telescope.substitution.check_terms, actual]
        rfl
      · constructor
        · intro impossible; cases impossible
        · intro fits
          have impossible := agrees.mpr (by
            intro index bound
            change index.val < terms.val.length at bound
            exact ⟨by omega, bound, fits.field index (by omega)⟩)
          cases impossible
      · intro substitution impossible; cases impossible
  · have different : alloc.vec.Vec.len terms ≠ alloc.vec.Vec.len target.fields :=
      fun same => count (congrArg UScalar.val same)
    refine ⟨.Err (.Count (alloc.vec.Vec.len target.fields) (alloc.vec.Vec.len terms)), ?_, ?_, ?_⟩
    · simp [admit_telescope_substitution, telescope.substitution.Substitution.new, different]
    · constructor
      · intro impossible; cases impossible
      · intro fits; exact False.elim (count fits.count)
    · intro substitution impossible; cases impossible


theorem admission_iff (source target : telescope.Context) (targetFormed : Formed target)
    (terms : alloc.vec.Vec telescope.substitution.Term) (substitution : telescope.substitution.Substitution) :
    admit_telescope_substitution source target terms = ok (.Ok substitution) ↔
      substitution = ⟨source, target, terms⟩ ∧ Model.Fits source target terms := by
  obtain ⟨result, run, accepted, retained⟩ := admission_spec source target targetFormed terms
  constructor
  · intro call
    have same := Result.ok.inj (run.symm.trans call)
    have identity := retained substitution same
    subst substitution
    exact ⟨rfl, accepted.mp same⟩
  · rintro ⟨rfl, fits⟩
    exact run.trans (congrArg ok (accepted.mpr fits))

theorem admitted (source target : telescope.Context) (sourceFormed : Formed source)
    (targetFormed : Formed target) (terms : alloc.vec.Vec telescope.substitution.Term)
    (substitution : telescope.substitution.Substitution)
    (call : admit_telescope_substitution source target terms = ok (.Ok substitution)) :
    substitution = ⟨source, target, terms⟩ ∧ Model.Admitted substitution := by
  obtain ⟨rfl, fits⟩ := (admission_iff source target targetFormed terms substitution).mp call
  exact ⟨rfl, sourceFormed, targetFormed, fits⟩

theorem inferred_parameter_bound (source : List telescope.Field) (index : Usize)
    (type : telescope.substitution.Type) (inferred : Model.infer source (.Parameter index) = some type) :
    index.val < source.length := by
  by_contra outside
  simp [Model.infer, List.getElem?_eq_none (Nat.le_of_not_lt outside)] at inferred

theorem typed_field (field : telescope.Field) (input : List telescope.Value) (position : Nat)
    (bound : position < input.length) :
    Model.TypedValue input (Model.fieldType field) input[position] ↔ ValueValid field input position := by
  cases field <;> cases value : input[position] <;>
    simp [Model.TypedValue, Model.fieldType, ValueValid, List.getElem?_eq_getElem bound, value]

theorem inferred_evaluates (source : telescope.Context) (input : alloc.vec.Vec telescope.Value)
    (fits : Telescope.Fits source input) (term : telescope.substitution.Term)
    (type : telescope.substitution.Type) (inferred : Model.infer source.fields.val term = some type) :
    ∃ value, Model.evaluate input.val term = some value ∧ Model.TypedValue input.val type value := by
  cases term with
  | Parameter index =>
    have inside := inferred_parameter_bound source.fields.val index type inferred
    have inputBound : index.val < input.val.length := by have := fits.1; omega
    have typed := (typed_field source.fields.val[index.val] input.val index.val inputBound).mpr
      (fits.2 index inside)
    have typeEq : Model.fieldType source.fields.val[index.val] = type := by
      simpa [Model.infer, List.getElem?_eq_getElem inside] using inferred
    exact ⟨input.val[index.val], by simp [Model.evaluate, List.getElem?_eq_getElem inputBound], typeEq ▸ typed⟩
  | Literal value =>
    have typeEq : Model.literalType value = type := Option.some.inj inferred
    subst type
    exact ⟨value, rfl, by cases value <;> simp [Model.TypedValue, Model.literalType]⟩

theorem length_reconstruct (input : List telescope.Value) (term : telescope.substitution.Term)
    (length : telescope.substitution.Length) (prefixValue : telescope.Value) (entries : alloc.vec.Vec Bool)
    (indexed : Model.lengthTerm term = some length)
    (evaluated : Model.evaluate input term = some prefixValue)
    (typed : Model.TypedValue input (.Vector length) (.Vector entries)) :
    ∃ n, prefixValue = .Length n ∧ entries.val.length = n.val := by
  cases term with
  | Parameter index =>
    have same : telescope.substitution.Length.Parameter index = length := Option.some.inj indexed
    subst length
    obtain ⟨n, lookup, count⟩ := typed
    exact ⟨n, Option.some.inj (evaluated.symm.trans lookup), count⟩
  | Literal value =>
    cases value with
    | Boolean bit => cases indexed
    | Vector values => cases indexed
    | Length n =>
      have same : telescope.substitution.Length.Literal n = length := Option.some.inj indexed
      subst length
      exact ⟨n, (Option.some.inj evaluated).symm, typed⟩

theorem expected_reconstruct (terms : alloc.vec.Vec telescope.substitution.Term)
    (input output : alloc.vec.Vec telescope.Value) (evaluation : Model.Evaluates terms input output)
    (field : telescope.Field) (position : Usize) (inside : position.val < output.val.length)
    (dependencies : ∀ length, field = .Vector length → length.val < terms.val.length)
    (type : telescope.substitution.Type) (expected : Model.expected terms.val field = some type)
    (typed : Model.TypedValue input.val type output.val[position.val]) :
    ValueValid field output.val position.val := by
  cases field with
  | Boolean =>
    have same : telescope.substitution.Type.Boolean = type := Option.some.inj expected
    subst type
    cases value : output.val[position.val] <;>
      simp_all [ValueValid, Model.TypedValue]
  | Length =>
    have same : telescope.substitution.Type.Length = type := Option.some.inj expected
    subst type
    cases value : output.val[position.val] <;>
      simp_all [ValueValid, Model.TypedValue]
  | Vector index =>
    have bound := dependencies index rfl
    have outputBound : index.val < output.val.length := by have := evaluation.count; omega
    simp only [Model.expected, List.getElem?_eq_getElem bound] at expected
    cases indexType : Model.lengthTerm terms.val[index.val] with
    | none => simp [indexType] at expected
    | some length =>
      have same : telescope.substitution.Type.Vector length = type := by simpa [indexType] using expected
      subst type
      cases value : output.val[position.val] with
      | Boolean bit => simp [value, Model.TypedValue] at typed
      | Length n => simp [value, Model.TypedValue] at typed
      | Vector entries =>
        obtain ⟨n, actualPrefix, count⟩ := length_reconstruct input.val terms.val[index.val] length
          output.val[index.val] entries indexType (evaluation.field index bound) (by simpa [value] using typed)
        simp only [ValueValid, List.getElem?_eq_getElem inside, value]
        exact ⟨n, by simpa only [List.getElem?_eq_getElem outputBound] using congrArg some actualPrefix, count⟩

theorem reconstruct (source target : telescope.Context) (targetFormed : Formed target)
    (terms : alloc.vec.Vec telescope.substitution.Term) (mapFits : Model.Fits source target terms)
    (input output : alloc.vec.Vec telescope.Value) (inputFits : Telescope.Fits source input)
    (evaluation : Model.Evaluates terms input output) : Telescope.Fits target output := by
  have count : output.val.length = target.fields.val.length := evaluation.count.trans mapFits.count
  refine ⟨count, ?_⟩
  intro index inside
  have termBound : index.val < terms.val.length := by have := mapFits.count; omega
  have outputBound : index.val < output.val.length := by omega
  obtain ⟨type, inferred, expected⟩ := mapFits.field index inside
  obtain ⟨value, evaluated, typed⟩ := inferred_evaluates source input inputFits terms.val[index.val] type inferred
  have same : value = output.val[index.val] := Option.some.inj (evaluated.symm.trans (evaluation.field index termBound))
  subst value
  exact expected_reconstruct terms input output evaluation target.fields.val[index.val] index outputBound
    (by
      intro length field
      have valid := targetFormed index inside
      simp only [FieldValid, List.getElem?_eq_getElem inside, field] at valid
      exact Nat.lt_trans valid.1 termBound)
    type expected typed

namespace Model

def replace (before : List telescope.substitution.Term) : telescope.substitution.Term → Option telescope.substitution.Term
  | .Parameter index => before[index.val]?
  | .Literal value => some (.Literal value)

def mapLength (before : List telescope.substitution.Term) : telescope.substitution.Length → Option telescope.substitution.Length
  | .Parameter index => before[index.val]? >>= lengthTerm
  | .Literal length => some (.Literal length)

def mapType (before : List telescope.substitution.Term) : telescope.substitution.Type → Option telescope.substitution.Type
  | .Boolean => some .Boolean
  | .Length => some .Length
  | .Vector length => (mapLength before length).map .Vector

structure Composes (after before output : alloc.vec.Vec telescope.substitution.Term) : Prop where
  count : output.val.length = after.val.length
  field : ∀ index : Usize, (bound : index.val < after.val.length) →
    replace before.val after.val[index.val] = some (output.val[index.val]'(by omega))

end Model

theorem length_replaced (before : List telescope.substitution.Term)
    (term replacement : telescope.substitution.Term)
    (replaced : Model.replace before term = some replacement) :
    Model.lengthTerm replacement = (Model.lengthTerm term >>= Model.mapLength before) := by
  cases term with
  | Parameter index =>
    simp only [Model.replace] at replaced
    simp [Model.lengthTerm, Model.mapLength, replaced]
  | Literal value =>
    have same : telescope.substitution.Term.Literal value = replacement := Option.some.inj replaced
    subst replacement
    cases value <;> rfl

theorem infer_replaced (source middle : telescope.Context)
    (before : alloc.vec.Vec telescope.substitution.Term) (fits : Model.Fits source middle before)
    (term replacement : telescope.substitution.Term) (type : telescope.substitution.Type)
    (inferred : Model.infer middle.fields.val term = some type)
    (replaced : Model.replace before.val term = some replacement) :
    ∃ resultType, Model.infer source.fields.val replacement = some resultType ∧
      Model.mapType before.val type = some resultType := by
  cases term with
  | Parameter index =>
    have inside := inferred_parameter_bound middle.fields.val index type inferred
    have termBound : index.val < before.val.length := by have := fits.count; omega
    have sameType : Model.fieldType middle.fields.val[index.val] = type := by
      simpa [Model.infer, List.getElem?_eq_getElem inside] using inferred
    have sameTerm : before.val[index.val] = replacement := by
      simpa [Model.replace, List.getElem?_eq_getElem termBound] using replaced
    obtain ⟨resultType, valid, expected⟩ := fits.field index inside
    refine ⟨resultType, sameTerm ▸ valid, ?_⟩
    rw [← sameType]
    cases field : middle.fields.val[index.val] <;>
      simpa [Model.fieldType, Model.mapType, Model.mapLength, Model.expected, field] using expected
  | Literal value =>
    have sameType : Model.literalType value = type := Option.some.inj inferred
    have sameTerm : telescope.substitution.Term.Literal value = replacement := Option.some.inj replaced
    subst replacement
    subst type
    exact ⟨Model.literalType value, rfl, by cases value <;> rfl⟩

theorem expected_replaced (after before output : alloc.vec.Vec telescope.substitution.Term)
    (composition : Model.Composes after before output) (field : telescope.Field)
    (dependencies : ∀ length, field = .Vector length → length.val < after.val.length) :
    Model.expected output.val field = (Model.expected after.val field >>= Model.mapType before.val) := by
  cases field with
  | Boolean => rfl
  | Length => rfl
  | Vector index =>
    have inside := dependencies index rfl
    have outputBound : index.val < output.val.length := by have := composition.count; omega
    have lengthLaw := length_replaced before.val after.val[index.val] output.val[index.val]
      (composition.field index inside)
    simp only [Model.expected, List.getElem?_eq_getElem inside, List.getElem?_eq_getElem outputBound,
      ]
    change (Model.lengthTerm output.val[index.val]).map _ = _
    rw [lengthLaw]
    cases h : Model.lengthTerm after.val[index.val] <;> simp [h, Model.mapType]

theorem composition_fits (source middle target : telescope.Context) (targetFormed : Formed target)
    (before after output : alloc.vec.Vec telescope.substitution.Term)
    (beforeFits : Model.Fits source middle before) (afterFits : Model.Fits middle target after)
    (composition : Model.Composes after before output) : Model.Fits source target output := by
  refine ⟨composition.count.trans afterFits.count, ?_⟩
  intro index inside
  have termBound : index.val < after.val.length := by have := afterFits.count; omega
  have outputBound : index.val < output.val.length := by have := composition.count; omega
  obtain ⟨type, inferred, expected⟩ := afterFits.field index inside
  obtain ⟨resultType, actual, transported⟩ := infer_replaced source middle before beforeFits
    after.val[index.val] output.val[index.val] type inferred (composition.field index termBound)
  refine ⟨resultType, actual, ?_⟩
  rw [expected_replaced after before output composition target.fields.val[index.val] (by
    intro length field
    have valid := targetFormed index inside
    simp only [FieldValid, List.getElem?_eq_getElem inside, field] at valid
    exact Nat.lt_trans valid.1 termBound), expected]
  exact transported

theorem replacement_evaluates (before : alloc.vec.Vec telescope.substitution.Term)
    (input middle : alloc.vec.Vec telescope.Value) (evaluation : Model.Evaluates before input middle)
    (term replacement : telescope.substitution.Term)
    (replaced : Model.replace before.val term = some replacement) :
    Model.evaluate input.val replacement = Model.evaluate middle.val term := by
  cases term with
  | Parameter index =>
    obtain ⟨inside, same⟩ := List.getElem?_eq_some_iff.mp replaced
    have middleBound : index.val < middle.val.length := by have := evaluation.count; omega
    simpa [← same, Model.evaluate, List.getElem?_eq_getElem middleBound] using evaluation.field index inside
  | Literal value =>
    have same : telescope.substitution.Term.Literal value = replacement := Option.some.inj replaced
    subst replacement
    rfl

theorem composition_evaluates (before after composed : alloc.vec.Vec telescope.substitution.Term)
    (input middle output : alloc.vec.Vec telescope.Value)
    (composition : Model.Composes after before composed)
    (first : Model.Evaluates before input middle) (second : Model.Evaluates after middle output) :
    Model.Evaluates composed input output := by
  refine ⟨second.count.trans composition.count.symm, ?_⟩
  intro index inside
  have bound : index.val < after.val.length := by have := composition.count; omega
  exact (replacement_evaluates before input middle first after.val[index.val] composed.val[index.val]
    (composition.field index bound)).trans (second.field index bound)

end Vav.TelescopeSubstitution

/-- info: 'Vav.TelescopeSubstitution.Model.fieldType' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.Model.fieldType

/-- info: 'Vav.TelescopeSubstitution.Model.literalType' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.Model.literalType

/-- info: 'Vav.TelescopeSubstitution.Model.infer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.Model.infer

/-- info: 'Vav.TelescopeSubstitution.Model.lengthTerm' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.Model.lengthTerm

/-- info: 'Vav.TelescopeSubstitution.Model.expected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.Model.expected

/-- info: 'Vav.TelescopeSubstitution.Model.FieldFits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.Model.FieldFits

/-- info: 'Vav.TelescopeSubstitution.Model.Fits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.Model.Fits

/-- info: 'Vav.TelescopeSubstitution.Model.Admitted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.Model.Admitted

/-- info: 'Vav.TelescopeSubstitution.Model.evaluate' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.Model.evaluate

/-- info: 'Vav.TelescopeSubstitution.Model.Evaluates' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.Model.Evaluates

/-- info: 'Vav.TelescopeSubstitution.Model.TypedValue' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.Model.TypedValue

/-- info: 'Vav.TelescopeSubstitution.same_length_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.same_length_spec

/-- info: 'Vav.TelescopeSubstitution.length_term_spec' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.length_term_spec

/-- info: 'Vav.TelescopeSubstitution.infer_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.infer_spec

/-- info: 'Vav.TelescopeSubstitution.check_term_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.check_term_spec

/-- info: 'Vav.TelescopeSubstitution.admission_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.admission_spec

/-- info: 'Vav.TelescopeSubstitution.admission_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.admission_iff

/-- info: 'Vav.TelescopeSubstitution.admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.admitted

/-- info: 'Vav.TelescopeSubstitution.inferred_parameter_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.inferred_parameter_bound

/-- info: 'Vav.TelescopeSubstitution.typed_field' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.typed_field

/-- info: 'Vav.TelescopeSubstitution.inferred_evaluates' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.inferred_evaluates

/-- info: 'Vav.TelescopeSubstitution.length_reconstruct' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.length_reconstruct

/-- info: 'Vav.TelescopeSubstitution.expected_reconstruct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.expected_reconstruct

/-- info: 'Vav.TelescopeSubstitution.reconstruct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.reconstruct

/-- info: 'Vav.TelescopeSubstitution.Model.replace' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.Model.replace

/-- info: 'Vav.TelescopeSubstitution.Model.mapLength' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.Model.mapLength

/-- info: 'Vav.TelescopeSubstitution.Model.mapType' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.Model.mapType

/-- info: 'Vav.TelescopeSubstitution.Model.Composes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.Model.Composes

/-- info: 'Vav.TelescopeSubstitution.length_replaced' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.length_replaced

/-- info: 'Vav.TelescopeSubstitution.infer_replaced' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.infer_replaced

/-- info: 'Vav.TelescopeSubstitution.expected_replaced' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.expected_replaced

/-- info: 'Vav.TelescopeSubstitution.composition_fits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.composition_fits

/-- info: 'Vav.TelescopeSubstitution.replacement_evaluates' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.replacement_evaluates

/-- info: 'Vav.TelescopeSubstitution.composition_evaluates' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.TelescopeSubstitution.composition_evaluates
