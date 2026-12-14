import Desc.Vave.Funs
import Vav.VectorView

/-! Receipts describe actual checked applications; they carry no execution authority. -/

namespace Petri.Client

open Aeneas Aeneas.Std Result
open minerva.metis.petri

def choose (choice : vave.petri.Choice) (value : Bool) : fusion.Request :=
  if value then choice.when_true else choice.when_false

theorem choose_eq (choice : vave.petri.Choice) (value : Bool) :
    vave.petri.Choice.select choice value = ok (choose choice value) := by
  cases value <;> rfl

def continuationIndex (retired : affine.AffineContent) : Usize :=
  if retired.fraction.numerator = retired.fraction.denominator then 1#usize else 0#usize

theorem continuation_index_eq (retired : affine.AffineContent) :
    vave.petri.continuation_index retired = ok (continuationIndex retired) := by
  simp only [vave.petri.continuation_index, continuationIndex, affine.AffineContent.numerator,
    affine.AffineContent.denominator, affine.rational.Positive.get, bind_tc_ok]
  split <;> rfl

theorem select_eq (source : vav.vector.CapturedView) (code : Vav.Indexed.Term 1)
    (realized : Vav.VectorView.Realizes source code) (index : Usize) :
    vave.petri.select source index =
      if inside : index.val < source.entries.val.length then
        ok (some ⟨index, Vav.Indexed.eval code (source.entries.val[index.val], ())⟩)
      else ok none := by
  rw [vave.petri.select, vav.vector.CapturedView.apply,
    Vav.VectorView.apply_eq source code realized index]
  split <;> rfl

theorem select_source (source : vav.vector.CapturedView) (code : Vav.Indexed.Term 1)
    (realized : Vav.VectorView.Realizes source code) (index : Usize) :
    vave.petri.select source index =
      if inside : index.val < source.entries.val.length then
        ok (some ⟨index, Vav.sourceMeaning source.program.body.source.body
          (fun _ => source.entries.val[index.val])⟩)
      else ok none := by
  rw [vave.petri.select, vav.vector.CapturedView.apply,
    Vav.VectorView.apply_source source code realized index]
  split <;> rfl

theorem select_returned (source : vav.vector.CapturedView) (code : Vav.Indexed.Term 1)
    (realized : Vav.VectorView.Realizes source code) (index : Usize)
    (selection : vave.petri.Selection)
    (returned : vave.petri.select source index = ok (some selection)) :
    selection.index = index ∧ ∃ inside : index.val < source.entries.val.length,
      selection.value = Vav.sourceMeaning source.program.body.source.body
        (fun _ => source.entries.val[index.val]) := by
  rw [select_source source code realized index] at returned
  split at returned
  · cases Option.some.inj (Result.ok.inj returned)
    exact ⟨rfl, ‹_›, rfl⟩
  · cases returned

theorem select_supported (source : vav.vector.CapturedView) (code : Vav.Indexed.Term 1)
    (realized : Vav.VectorView.Realizes source code) (index : Usize) :
    ∃ selection, vave.petri.select source index = ok selection := by
  rw [select_eq source code realized index]
  split <;> exact ⟨_, rfl⟩

/-- Equal complete field actions preserve selection, without equating retained captures. -/
theorem select_preserves_readout (first second : vav.vector.CapturedView)
    (code : Vav.Indexed.Term 1) (firstRealized : Vav.VectorView.Realizes first code)
    (secondRealized : Vav.VectorView.Realizes second code) (sameField : first.field = second.field)
    (fields : ∀ position, vav_core.telescope.substitution.View.get first.environment position =
      vav_core.telescope.substitution.View.get second.environment position) (index : Usize) :
    vave.petri.select first index = vave.petri.select second index := by
  have selected := secondRealized.selected
  rw [← sameField] at selected
  have actual := fields first.field
  rw [firstRealized.selected, selected] at actual
  have entries := vav_core.telescope.Value.Vector.inj (Option.some.inj (Result.ok.inj actual))
  rw [select_eq first code firstRealized index, select_eq second code secondRealized index]
  simp only [entries]

end Petri.Client

/-- info: 'Petri.Client.choose_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Petri.Client.choose_eq

/-- info: 'Petri.Client.continuation_index_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Client.continuation_index_eq

/-- info: 'Petri.Client.select_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Client.select_eq

/-- info: 'Petri.Client.select_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Client.select_source

/-- info: 'Petri.Client.select_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Client.select_returned

/-- info: 'Petri.Client.select_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Client.select_supported

/-- info: 'Petri.Client.select_preserves_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Client.select_preserves_readout
