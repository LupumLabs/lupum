import Vav.Funs

/-! Formation and complete-value admission for ordered dependent source fields. -/

namespace Vav.Telescope

open Aeneas Aeneas.Std Result vav_core

private def scanStep {E : Type} (limit : Usize)
    (check : Usize → Result (core.result.Result Unit E))
    (state : Usize × core.result.Result Unit E) :
    Result (ControlFlow (Usize × core.result.Result Unit E) (core.result.Result Unit E)) := do
  if state.1 < limit then
    let running ← core.result.Result.is_ok state.2
    if running then
      let checked ← check state.1
      let next ← state.1 + 1#usize
      ok (.cont (next, checked))
    else ok (.done state.2)
  else ok (.done state.2)

theorem scan_spec {E : Type} (limit : Usize)
    (check : Usize → Result (core.result.Result Unit E)) (valid : Nat → Prop)
    (step : ∀ index : Usize, index.val < limit.val →
      ∃ checked, check index = ok checked ∧ (checked = .Ok () ↔ valid index.val)) :
    ∃ checked, loop (scanStep limit check) (0#usize, .Ok ()) = ok checked ∧
      (checked = .Ok () ↔ ∀ index : Usize, index.val < limit.val → valid index.val) := by
  apply WP.spec_imp_exists
  apply loop.spec_decr_nat
    (inv := fun (position, checked) => position.val ≤ limit.val ∧
      (checked = .Ok () ↔ ∀ index : Usize, index.val < position.val → valid index.val))
    (measure := fun (position, _) => limit.val - position.val)
  · intro ⟨position, checked⟩ ⟨bound, prior⟩
    dsimp only
    rw [scanStep]
    by_cases more : position.val < limit.val
    · have running : position < limit := more
      rw [if_pos running]
      cases checked with
      | Ok value =>
        cases value
        have previous := prior.mp rfl
        obtain ⟨result, checkedAt, agrees⟩ := step position more
        obtain ⟨next, advanced, nextValue⟩ := WP.spec_imp_exists
          (Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac))
        simp only [core.result.Result.is_ok, bind_tc_ok, if_true, checkedAt, advanced]
        refine ⟨⟨by scalar_tac, ?_⟩, by scalar_tac⟩
        constructor
        · intro accepted index inside
          by_cases old : index.val < position.val
          · exact previous index old
          · have same : index = position := UScalar.eq_of_val_eq (by scalar_tac)
            subst index
            exact agrees.mp accepted
        · intro all
          exact agrees.mpr (all position (by scalar_tac))
      | Err error =>
        simp only [core.result.Result.is_ok, bind_tc_ok, Bool.false_eq_true, if_false, WP.spec_ok]
        constructor
        · intro impossible; cases impossible
        · intro all
          exact prior.mpr (fun index before => all index (by omega))
    · have stopped : ¬ position < limit := more
      simp only [if_neg stopped, WP.spec_ok]
      have same : position.val = limit.val := by omega
      simpa only [same] using prior
  · refine ⟨by scalar_tac, ?_⟩
    simp

theorem index_slice {T : Type} (values : Slice T) (index : Usize)
    (bound : index.val < values.val.length) :
    Slice.index_usize values index = ok values.val[index.val] := by
  obtain ⟨value, fetched, same⟩ := WP.spec_imp_exists (Slice.index_usize_spec values index bound)
  simpa only [same] using fetched

def FieldValid (fields : List telescope.Field) (position : Nat) : Prop :=
  match fields[position]? with
  | some (.Vector length) => length.val < position ∧ fields[length.val]? = some .Length
  | some .Boolean | some .Length => True
  | none => False

def Formed (context : telescope.Context) : Prop :=
  ∀ index : Usize, index.val < context.fields.val.length → FieldValid context.fields.val index.val

theorem check_type_spec (fields : Slice telescope.Field) (position : Usize)
    (bound : position.val < fields.val.length) :
    ∃ checked, telescope.check_type fields position = ok checked ∧
      (checked = .Ok () ↔ FieldValid fields.val position.val) := by
  rw [telescope.check_type, index_slice fields position bound]
  simp only [bind_tc_ok]
  cases field : fields.val[position.val] with
  | Boolean =>
    exact ⟨.Ok (), rfl, by simp [FieldValid, List.getElem?_eq_getElem bound, field]⟩
  | Length =>
    exact ⟨.Ok (), rfl, by simp [FieldValid, List.getElem?_eq_getElem bound, field]⟩
  | Vector length =>
    dsimp only
    by_cases earlier : length.val < position.val
    · have before : ¬ length ≥ position := Nat.not_le.mpr earlier
      have inside : length.val < fields.val.length := by omega
      rw [if_neg before, index_slice fields length inside]
      simp only [bind_tc_ok]
      cases selected : fields.val[length.val] <;>
        simp [FieldValid, List.getElem?_eq_getElem bound, List.getElem?_eq_getElem inside,
          field, earlier, selected]
    · have later : length ≥ position := Nat.le_of_not_lt earlier
      rw [if_pos later]
      exact ⟨.Err ⟨position, length⟩, rfl, by
        simp [FieldValid, List.getElem?_eq_getElem bound, field, earlier]⟩

theorem admit_spec (fields : alloc.vec.Vec telescope.Field) :
    ∃ result, admit_telescope fields = ok result ∧
      (result = .Ok ⟨fields⟩ ↔ Formed ⟨fields⟩) ∧
      (∀ context, result = .Ok context → context.fields = fields) := by
  obtain ⟨checked, run, agrees⟩ := scan_spec (alloc.vec.Vec.len fields)
    (telescope.check_type (alloc.vec.Vec.deref fields)) (FieldValid fields.val)
    (fun index bound => check_type_spec _ index bound)
  have actual : telescope.Context.new_loop fields 0#usize (.Ok ()) = ok checked := run
  cases checked with
  | Ok value =>
    cases value
    refine ⟨.Ok ⟨fields⟩, ?_, ?_, ?_⟩
    · simp only [admit_telescope, telescope.Context.new, actual, bind_tc_ok]
      rfl
    · exact ⟨fun _ => agrees.mp rfl, fun _ => rfl⟩
    · intro context same; cases same; rfl
  | Err error =>
    refine ⟨.Err error, ?_, ?_, ?_⟩
    · simp only [admit_telescope, telescope.Context.new, actual, bind_tc_ok]
      rfl
    · simpa [Formed] using agrees
    · intro context impossible; cases impossible

theorem admit_iff (fields : alloc.vec.Vec telescope.Field) (context : telescope.Context) :
    admit_telescope fields = ok (.Ok context) ↔ context.fields = fields ∧ Formed context := by
  obtain ⟨result, run, accepted, retained⟩ := admit_spec fields
  constructor
  · intro called
    have same : result = .Ok context := Result.ok.inj (run.symm.trans called)
    have fieldsSame := retained context same
    cases context with
    | mk original =>
      simp only at fieldsSame
      subst original
      exact ⟨rfl, accepted.mp same⟩
  · rintro ⟨same, formed⟩
    cases context with
    | mk original =>
      simp only at same
      subst original
      rw [accepted.mpr formed] at run
      exact run

def ValueValid (field : telescope.Field) (values : List telescope.Value) (position : Nat) : Prop :=
  match field, values[position]? with
  | .Boolean, some (.Boolean _) | .Length, some (.Length _) => True
  | .Vector length, some (.Vector entries) =>
    ∃ expected, values[length.val]? = some (.Length expected) ∧ entries.val.length = expected.val
  | _, _ => False

def Fits (context : telescope.Context) (values : alloc.vec.Vec telescope.Value) : Prop :=
  values.val.length = context.fields.val.length ∧
    ∀ index : Usize, (bound : index.val < context.fields.val.length) →
      ValueValid context.fields.val[index.val] values.val index.val

theorem check_value_spec (field : telescope.Field) (values : Slice telescope.Value) (position : Usize)
    (bound : position.val < values.val.length)
    (dependencies : ∀ length, field = .Vector length → length.val < values.val.length) :
    ∃ checked, telescope.check_value field values position = ok checked ∧
      (checked = .Ok () ↔ ValueValid field values.val position.val) := by
  rw [telescope.check_value, index_slice values position bound]
  simp only [bind_tc_ok]
  cases field with
  | Boolean =>
    cases selected : values.val[position.val] <;>
      simp [ValueValid, List.getElem?_eq_getElem bound, selected]
  | Length =>
    cases selected : values.val[position.val] <;>
      simp [ValueValid, List.getElem?_eq_getElem bound, selected]
  | Vector length =>
    cases selected : values.val[position.val] with
    | Boolean bit =>
      exact ⟨.Err (.Kind position), rfl, by
        simp [ValueValid, List.getElem?_eq_getElem bound, selected]⟩
    | Length number =>
      exact ⟨.Err (.Kind position), rfl, by
        simp [ValueValid, List.getElem?_eq_getElem bound, selected]⟩
    | Vector entries =>
      dsimp only
      have inside := dependencies length rfl
      rw [index_slice values length inside]
      simp only [bind_tc_ok]
      cases precedingValue : values.val[length.val] with
      | Boolean bit =>
        exact ⟨.Err (.Kind length), rfl, by
          simp [ValueValid, List.getElem?_eq_getElem bound, selected,
            List.getElem?_eq_getElem inside, precedingValue]⟩
      | Vector other =>
        exact ⟨.Err (.Kind length), rfl, by
          simp [ValueValid, List.getElem?_eq_getElem bound, selected,
            List.getElem?_eq_getElem inside, precedingValue]⟩
      | Length expected =>
        dsimp only
        by_cases same : alloc.vec.Vec.len entries = expected
        · rw [if_pos same]
          exact ⟨.Ok (), rfl, by
            simp only [ValueValid, List.getElem?_eq_getElem bound, selected,
              List.getElem?_eq_getElem inside, precedingValue, Option.some.injEq,
              telescope.Value.Length.injEq, true_iff]
            exact ⟨expected, rfl, congrArg UScalar.val same⟩⟩
        · rw [if_neg same]
          refine ⟨.Err (.Length position expected (alloc.vec.Vec.len entries)), rfl, ?_⟩
          simp only [ValueValid, List.getElem?_eq_getElem bound, selected,
            List.getElem?_eq_getElem inside, precedingValue, Option.some.injEq,
            telescope.Value.Length.injEq, reduceCtorEq, false_iff]
          rintro ⟨value, rfl, equal⟩
          exact same (UScalar.eq_of_val_eq equal)

private theorem values_scan (context : telescope.Context) (formed : Formed context)
    (values : alloc.vec.Vec telescope.Value) (count : values.val.length = context.fields.val.length) :
    ∃ checked, telescope.Environment.new_loop context.fields values 0#usize (.Ok ()) = ok checked ∧
      (checked = .Ok () ↔ Fits context values) := by
  let check := fun index => do
    let field ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice telescope.Field)
      context.fields index
    telescope.check_value field (alloc.vec.Vec.deref values) index
  let valid := fun index => ∀ bound : index < context.fields.val.length,
    ValueValid context.fields.val[index] values.val index
  obtain ⟨checked, run, agrees⟩ := scan_spec (alloc.vec.Vec.len values) check valid (by
    intro index bound
    have inFields : index.val < context.fields.val.length := by simpa [count] using bound
    obtain ⟨field, fetched, same⟩ := WP.spec_imp_exists
      (alloc.vec.Vec.index_usize_spec context.fields index inFields)
    have dependencies : ∀ length, field = .Vector length → length.val < values.val.length := by
      intro length equal
      have good := formed index inFields
      have selected : context.fields.val[index.val] = .Vector length := same.symm.trans equal
      have preceding : length.val < index.val := by
        exact (show length.val < index.val ∧ _ from by
          simpa only [FieldValid, List.getElem?_eq_getElem inFields, selected] using good).1
      omega
    obtain ⟨result, checkedField, fieldAgrees⟩ := check_value_spec field
      (alloc.vec.Vec.deref values) index bound dependencies
    refine ⟨result, ?_, ?_⟩
    · simp only [check, alloc.vec.Vec.index_slice_index, fetched, bind_tc_ok, checkedField]
    · constructor
      · intro accepted _
        simpa only [same, alloc.vec.Vec.deref] using fieldAgrees.mp accepted
      · intro all
        apply fieldAgrees.mpr
        simpa only [same, alloc.vec.Vec.deref] using all inFields)
  refine ⟨checked, ?_, ?_⟩
  · have bodies : (fun state : Usize × core.result.Result Unit telescope.Error =>
        telescope.Environment.new_loop.body context.fields values state.1 state.2) =
        scanStep (alloc.vec.Vec.len values) check := by
      funext state
      rcases state with ⟨position, result⟩
      simp only [telescope.Environment.new_loop.body, scanStep, check, bind_assoc_eq]
    simpa only [telescope.Environment.new_loop, bodies] using run
  constructor
  · intro accepted
    exact ⟨count, fun index bound => agrees.mp accepted index (by simpa [count] using bound) bound⟩
  · rintro ⟨_, good⟩
    exact agrees.mpr (fun index _ bound => good index bound)

theorem capture_spec (context : telescope.Context) (formed : Formed context)
    (values : alloc.vec.Vec telescope.Value) :
    ∃ result, capture_telescope context values = ok result ∧
      (result = .Ok ⟨context, values⟩ ↔ Fits context values) ∧
      (∀ environment, result = .Ok environment → environment = ⟨context, values⟩) := by
  by_cases count : alloc.vec.Vec.len values = alloc.vec.Vec.len context.fields
  · have sizes : values.val.length = context.fields.val.length := congrArg UScalar.val count
    obtain ⟨checked, run, agrees⟩ := values_scan context formed values sizes
    cases checked with
    | Ok value =>
      cases value
      refine ⟨.Ok ⟨context, values⟩, ?_, ?_, ?_⟩
      · simp only [capture_telescope, telescope.Environment.new, count, bne_self_eq_false,
          Bool.false_eq_true, if_false, run, bind_tc_ok]
        rfl
      · exact ⟨fun _ => agrees.mp rfl, fun _ => rfl⟩
      · intro environment same; exact (core.result.Result.Ok.inj same).symm
    | Err error =>
      refine ⟨.Err error, ?_, ?_, ?_⟩
      · simp only [capture_telescope, telescope.Environment.new, count, bne_self_eq_false,
          Bool.false_eq_true, if_false, run, bind_tc_ok]
        rfl
      · simpa only [reduceCtorEq] using agrees
      · intro environment impossible; cases impossible
  · refine ⟨.Err (.Count (alloc.vec.Vec.len context.fields) (alloc.vec.Vec.len values)), ?_, ?_, ?_⟩
    · simp only [capture_telescope, telescope.Environment.new, bne_iff_ne, if_pos count]
    · simp only [reduceCtorEq, false_iff]
      intro valid
      exact count (UScalar.eq_of_val_eq valid.1)
    · intro environment impossible; cases impossible

theorem capture_iff (context : telescope.Context) (formed : Formed context)
    (values : alloc.vec.Vec telescope.Value) (environment : telescope.Environment) :
    capture_telescope context values = ok (.Ok environment) ↔
      environment = ⟨context, values⟩ ∧ Fits context values := by
  obtain ⟨result, run, accepted, retained⟩ := capture_spec context formed values
  constructor
  · intro called
    have same : result = .Ok environment := Result.ok.inj (run.symm.trans called)
    have exactOwner := retained environment same
    exact ⟨exactOwner, accepted.mp (by simpa only [exactOwner] using same)⟩
  · rintro ⟨rfl, fits⟩
    rw [accepted.mpr fits] at run
    exact run

inductive Datum where
  | boolean : Bool → Datum
  | length : Nat → Datum
  | vector : (Σ length : Nat, Fin length → Bool) → Datum

def decodeValue : telescope.Value → Datum
  | .Boolean value => .boolean value
  | .Length value => .length value.val
  | .Vector entries => .vector ⟨entries.val.length, fun index => entries.val[index.val]⟩

def DatumValid (field : telescope.Field) (values : List Datum) (position : Nat) : Prop :=
  match field, values[position]? with
  | .Boolean, some (.boolean _) | .Length, some (.length _) => True
  | .Vector length, some (.vector entries) => values[length.val]? = some (.length entries.1)
  | _, _ => False

def Interpretation (context : telescope.Context) :=
  { values : List Datum // Formed context ∧ values.length = context.fields.val.length ∧
      ∀ index : Usize, (bound : index.val < context.fields.val.length) →
        DatumValid context.fields.val[index.val] values index.val }

theorem decode_field (field : telescope.Field) (values : List telescope.Value) (position : Nat)
    (valid : ValueValid field values position) :
    DatumValid field (values.map decodeValue) position := by
  cases selected : values[position]? with
  | none => simp [ValueValid, selected] at valid
  | some value =>
    cases field <;> cases value <;>
      simp only [ValueValid, selected] at valid <;>
      try contradiction
    · simp [DatumValid, List.getElem?_map, selected, decodeValue]
    · simp [DatumValid, List.getElem?_map, selected, decodeValue]
    · obtain ⟨expected, precedingValue, length⟩ := valid
      simp [DatumValid, List.getElem?_map, selected, decodeValue, precedingValue, length]

def decode (environment : telescope.Environment) (formed : Formed environment.context)
    (fits : Fits environment.context environment.values) :
    Interpretation environment.context :=
  ⟨environment.values.val.map decodeValue, by
    refine ⟨formed, by simpa only [List.length_map] using fits.1, ?_⟩
    intro index bound
    exact decode_field _ _ _ (fits.2 index bound)⟩

theorem constructed (fields : alloc.vec.Vec telescope.Field) (formed : Formed ⟨fields⟩)
    (values : alloc.vec.Vec telescope.Value) (fits : Fits ⟨fields⟩ values) :
    ∃ context environment,
      admit_telescope fields = ok (.Ok context) ∧
      capture_telescope context values = ok (.Ok environment) ∧
      environment = ⟨context, values⟩ ∧ Formed context ∧ Fits context values := by
  exact ⟨⟨fields⟩, ⟨⟨fields⟩, values⟩, (admit_iff _ _).mpr ⟨rfl, formed⟩,
    (capture_iff _ formed _ _).mpr ⟨rfl, fits⟩, rfl, formed, fits⟩

theorem admitted (fields : alloc.vec.Vec telescope.Field) (context : telescope.Context)
    (values : alloc.vec.Vec telescope.Value) (environment : telescope.Environment)
    (source : admit_telescope fields = ok (.Ok context))
    (capture : capture_telescope context values = ok (.Ok environment)) :
    context.fields = fields ∧ Formed context ∧ environment.context = context ∧
      environment.values = values ∧ Fits environment.context environment.values := by
  obtain ⟨retained, formed⟩ := (admit_iff fields context).mp source
  obtain ⟨rfl, fits⟩ := (capture_iff context formed values environment).mp capture
  exact ⟨retained, formed, rfl, rfl, fits⟩

theorem inspect (context : telescope.Context) :
    inspect_telescope context = ok (alloc.vec.Vec.deref context.fields) := rfl

theorem inspect_environment (environment : telescope.Environment) :
    inspect_telescope_environment environment =
      ok (environment.context, alloc.vec.Vec.deref environment.values) := rfl

end Vav.Telescope

/-- info: 'Vav.Telescope.FieldValid' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Telescope.FieldValid

/-- info: 'Vav.Telescope.Formed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Telescope.Formed

/-- info: 'Vav.Telescope.Fits' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Telescope.Fits

/-- info: 'Vav.Telescope.Interpretation' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Telescope.Interpretation

/-- info: 'Vav.Telescope.decodeValue' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Telescope.decodeValue

/-- info: 'Vav.Telescope.check_type_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Telescope.check_type_spec

/-- info: 'Vav.Telescope.admit_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Telescope.admit_spec

/-- info: 'Vav.Telescope.admit_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Telescope.admit_iff

/-- info: 'Vav.Telescope.check_value_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Telescope.check_value_spec

/-- info: 'Vav.Telescope.capture_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Telescope.capture_spec

/-- info: 'Vav.Telescope.capture_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Telescope.capture_iff

/-- info: 'Vav.Telescope.decode_field' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Telescope.decode_field

/-- info: 'Vav.Telescope.decode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Telescope.decode

/-- info: 'Vav.Telescope.constructed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Telescope.constructed

/-- info: 'Vav.Telescope.admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Telescope.admitted

/-- info: 'Vav.Telescope.inspect' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Telescope.inspect

/-- info: 'Vav.Telescope.inspect_environment' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Telescope.inspect_environment

/-- info: 'Vav.Telescope.scan_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Telescope.scan_spec

/-- info: 'Vav.Telescope.index_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Telescope.index_slice
