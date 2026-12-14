import Vav.Vector
import Vav.TelescopeView

/-! Selected code and its cached vector remain bound to the complete dependent view. -/

namespace Vav.VectorView

open Aeneas Aeneas.Std Result vav_core

structure Realizes (captured : vector.CapturedView) (code : Indexed.Term 1) : Prop where
  program : Vector.Realizes captured.program code
  environment : TelescopeView.Valid captured.environment
  selected : telescope.substitution.View.get captured.environment captured.field =
    ok (some (.Vector captured.entries))

theorem capture_spec (program : vector.Program) (view : telescope.substitution.View)
    (valid : TelescopeView.Valid view) (field : Usize) :
    vector.Program.capture_view program view field = ok
      (match (TelescopeView.values view valid).val[field.val]? with
      | some (.Vector entries) => some ⟨program, view, field, alloc.vec.Vec.deref entries⟩
      | _ => none) := by
  rw [vector.Program.capture_view, TelescopeView.get_spec view valid]
  cases (TelescopeView.values view valid).val[field.val]? with
  | none => rfl
  | some value => cases value <;> rfl

theorem capture_iff (program : vector.Program) (view : telescope.substitution.View)
    (valid : TelescopeView.Valid view) (field : Usize) (captured : vector.CapturedView) :
    vector.Program.capture_view program view field = ok (some captured) ↔
      ∃ entries, telescope.substitution.View.get view field = ok (some (.Vector entries)) ∧
        captured = ⟨program, view, field, alloc.vec.Vec.deref entries⟩ := by
  rw [capture_spec program view valid, TelescopeView.get_spec view valid]
  cases retrieved : (TelescopeView.values view valid).val[field.val]? with
  | none => simp
  | some value =>
    cases value <;> simp [eq_comm]

theorem admitted (program : vector.Program) (code : Indexed.Term 1)
    (programRealized : Vector.Realizes program code) (view : telescope.substitution.View)
    (valid : TelescopeView.Valid view) (field : Usize) (captured : vector.CapturedView)
    (call : vector.Program.capture_view program view field = ok (some captured)) :
    Realizes captured code ∧ captured.program = program ∧ captured.environment = view ∧
      captured.field = field := by
  obtain ⟨entries, fetched, rfl⟩ := (capture_iff program view valid field captured).mp call
  exact ⟨⟨programRealized, valid, fetched⟩, rfl, rfl, rfl⟩

theorem inspect (captured : vector.CapturedView) :
    vector.CapturedView.source captured = ok captured.program ∧
      vector.CapturedView.impl.environment captured = ok captured.environment ∧
      vector.CapturedView.impl.field captured = ok captured.field := ⟨rfl, rfl, rfl⟩

theorem inspect_application (application : vector.ViewApplication) :
    vector.ViewApplication.impl.captured application = ok application.captured ∧
      vector.ViewApplication.impl.index application = ok application.index ∧
      vector.ViewApplication.impl.value application = ok application.value := ⟨rfl, rfl, rfl⟩

theorem selected_field (captured : vector.CapturedView) (code : Indexed.Term 1)
    (realized : Realizes captured code) :
    (TelescopeView.decode captured.environment realized.environment).val[captured.field.val]? =
      some (Telescope.decodeValue (.Vector captured.entries)) := by
  have fetched := realized.selected
  rw [TelescopeView.get_spec captured.environment realized.environment] at fetched
  simp only [TelescopeView.decode, Telescope.decode, List.getElem?_map, Result.ok.inj fetched]
  rfl

theorem dependent_prefix (captured : vector.CapturedView) (code : Indexed.Term 1)
    (realized : Realizes captured code) :
    ∃ length n, length.val < captured.field.val ∧
      captured.environment.context.fields.val[captured.field.val]? = some (.Vector length) ∧
      telescope.substitution.View.get captured.environment length = ok (some (.Length n)) ∧
      captured.entries.val.length = n.val := by
  have fits := (TelescopeView.reconstruction captured.environment realized.environment).2
  have fetched := realized.selected
  rw [TelescopeView.get_spec captured.environment realized.environment] at fetched
  have actual := Result.ok.inj fetched
  obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp actual
  have inside : captured.field.val < captured.environment.context.fields.val.length := by
    have := fits.1
    omega
  have typed := fits.2 captured.field inside
  cases declaration : captured.environment.context.fields.val[captured.field.val] with
  | Boolean => simp [Telescope.ValueValid, declaration, actual] at typed
  | Length => simp [Telescope.ValueValid, declaration, actual] at typed
  | Vector length =>
    have formed := (TelescopeView.reconstruction captured.environment realized.environment).1
      captured.field inside
    simp only [Telescope.FieldValid, List.getElem?_eq_getElem inside, declaration] at formed
    obtain ⟨n, header, size⟩ := TelescopeView.dependent_header captured.environment realized.environment
      captured.field length inside declaration captured.entries realized.selected
    exact ⟨length, n, formed.1, by simp [List.getElem?_eq_getElem inside, declaration], header, size⟩

theorem apply_outside (captured : vector.CapturedView) (index : Usize)
    (outside : captured.entries.val.length ≤ index.val) :
    vector.CapturedView.apply captured index = ok none := by
  rw [vector.CapturedView.apply, if_pos (show index ≥ Slice.len captured.entries from outside)]

theorem apply_inside (captured : vector.CapturedView) (code : Indexed.Term 1)
    (realized : Realizes captured code) (index : Usize)
    (inside : index.val < captured.entries.val.length) :
    vector.CapturedView.apply captured index = ok (some ⟨captured, index,
      Indexed.eval code (captured.entries.val[index.val], ())⟩) := by
  have captures : Evaluation.Captures (arity := 0) ()
      (Array.to_slice (Std.Array.empty Bool)) := by
    refine ⟨rfl, ?_⟩
    intro slot
    exact Fin.elim0 slot
  have evaluated := Evaluation.evaluate realized.program.encoding () _ captures captured.entries.val[index.val]
  have bound : ¬ index ≥ Slice.len captured.entries := Nat.not_le.mpr inside
  simp only [vector.CapturedView.apply, if_neg bound, Telescope.index_slice captured.entries index inside,
    encoding.Quotation.checked_bytes, encoding.CheckedBytes.impl.term,
    term.Term.evaluate, lift, bind_tc_ok, evaluated]

theorem apply_eq (captured : vector.CapturedView) (code : Indexed.Term 1)
    (realized : Realizes captured code) (index : Usize) :
    vector.CapturedView.apply captured index =
      if inside : index.val < captured.entries.val.length then
        ok (some ⟨captured, index, Indexed.eval code (captured.entries.val[index.val], ())⟩)
      else ok none := by
  split
  · exact apply_inside captured code realized index _
  · exact apply_outside captured index (Nat.le_of_not_lt ‹_›)

theorem apply_source (captured : vector.CapturedView) (code : Indexed.Term 1)
    (realized : Realizes captured code) (index : Usize) :
    vector.CapturedView.apply captured index =
      if inside : index.val < captured.entries.val.length then
        ok (some ⟨captured, index, sourceMeaning captured.program.body.source.body
          (fun _ => captured.entries.val[index.val])⟩)
      else ok none := by
  rw [apply_eq captured code realized index]
  split
  · rw [Vector.source_meaning captured.program code realized.program]
  · rfl

theorem returned (captured : vector.CapturedView) (code : Indexed.Term 1)
    (realized : Realizes captured code) (index : Usize) (result : vector.ViewApplication)
    (run : vector.CapturedView.apply captured index = ok (some result)) :
    result.captured = captured ∧ result.index = index ∧
      ∃ inside : index.val < captured.entries.val.length,
        result.value = sourceMeaning captured.program.body.source.body
          (fun _ => captured.entries.val[index.val]) := by
  rw [apply_source captured code realized index] at run
  split at run
  · have same := Option.some.inj (Result.ok.inj run)
    subst result
    exact ⟨rfl, rfl, ‹_›, rfl⟩
  · cases run

/-- The readout agrees with owned vector execution; the borrowed result retains its larger site. -/
theorem agrees_with_owned (captured : vector.CapturedView) (code : Indexed.Term 1)
    (realized : Realizes captured code) (index : Usize) :
    (do let result ← vector.CapturedView.apply captured index
        ok (result.map fun (application : vector.ViewApplication) => (application.index, application.value))) =
      (do let result ← apply_vector_site ⟨captured.program, ⟨captured.entries⟩⟩ index
          ok (result.map fun (application : vector.Application) => (application.index, application.value))) := by
  rw [apply_eq captured code realized index,
    Vector.apply_eq ⟨captured.program, ⟨captured.entries⟩⟩ code realized.program index]
  simp only [Vector.decode]
  split <;> rfl

/-- Equal complete field actions preserve the readout of the same selected code and coordinate. -/
theorem preserves_readout (first second : vector.CapturedView) (code : Indexed.Term 1)
    (firstRealized : Realizes first code) (secondRealized : Realizes second code)
    (sameField : first.field = second.field)
    (fields : ∀ position, telescope.substitution.View.get first.environment position =
      telescope.substitution.View.get second.environment position) (index : Usize) :
    (do let result ← vector.CapturedView.apply first index
        ok (result.map fun (application : vector.ViewApplication) => (application.index, application.value))) =
      (do let result ← vector.CapturedView.apply second index
          ok (result.map fun (application : vector.ViewApplication) => (application.index, application.value))) := by
  have selected := secondRealized.selected
  rw [← sameField] at selected
  have actual := fields first.field
  rw [firstRealized.selected, selected] at actual
  have entries := telescope.Value.Vector.inj (Option.some.inj (Result.ok.inj actual))
  rw [apply_eq first code firstRealized index, apply_eq second code secondRealized index]
  simp only [entries]
  split <;> rfl

end Vav.VectorView

/-- info: 'Vav.VectorView.Realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.VectorView.Realizes

/-- info: 'Vav.VectorView.capture_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.VectorView.capture_spec

/-- info: 'Vav.VectorView.capture_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.VectorView.capture_iff

/-- info: 'Vav.VectorView.admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.VectorView.admitted

/-- info: 'Vav.VectorView.inspect' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.VectorView.inspect

/-- info: 'Vav.VectorView.inspect_application' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.VectorView.inspect_application

/-- info: 'Vav.VectorView.selected_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.VectorView.selected_field

/-- info: 'Vav.VectorView.dependent_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.VectorView.dependent_prefix

/-- info: 'Vav.VectorView.apply_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.VectorView.apply_outside

/-- info: 'Vav.VectorView.apply_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.VectorView.apply_inside

/-- info: 'Vav.VectorView.apply_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.VectorView.apply_eq

/-- info: 'Vav.VectorView.apply_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.VectorView.apply_source

/-- info: 'Vav.VectorView.returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.VectorView.returned

/-- info: 'Vav.VectorView.agrees_with_owned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.VectorView.agrees_with_owned

/-- info: 'Vav.VectorView.preserves_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.VectorView.preserves_readout
