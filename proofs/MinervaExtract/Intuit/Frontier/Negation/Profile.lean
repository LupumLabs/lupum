import Intuit.Frontier.RuntimeRup
import Intuit.Frontier.Scan
import Intuit.Frontier.Classical

/-! Exact observed rows bind source-local assumptions without copying or rescanning. -/

namespace Intuit.Frontier.Negation

open Aeneas Aeneas.Std Result WP intuit

theorem source_values (P : presentation.Presentation)
    (shape : P.values.val.length = P.reachability.frame.worlds.val * P.atoms.val)
    (source : Std.Usize) (inside : source.val < P.reachability.frame.worlds.val) :
    ∃ start stop values,
      source * P.atoms = ok start ∧ start + P.atoms = ok stop ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Bool)
        P.values { start, «end» := stop } = ok values ∧
      Rup.SourceAssumptions P ⟨source.val, inside⟩ values := by
  have bounded : source.val * P.atoms.val + P.atoms.val ≤ P.values.val.length := by
    rw [shape]
    nlinarith
  have lengthBound := Slice.length_ineq P.values
  obtain ⟨start, multiplied, startValue⟩ := spec_imp_exists
    (Std.Usize.mul_spec (x := source) (y := P.atoms) (by scalar_tac))
  obtain ⟨stop, added, stopValue⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := start) (y := P.atoms) (by scalar_tac))
  obtain ⟨values, sliced, contents, length⟩ := spec_imp_exists
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
      { start, «end» := stop } P.values (by scalar_tac) (by scalar_tac))
  refine ⟨start, stop, values, multiplied, added, ?_, ?_, ?_⟩
  · simpa only [Slice.index_SliceIndexRangeUsizeSliceInst] using sliced
  · change values.val.length = stop.val - start.val at length
    omega
  · intro atom
    rw [contents]
    have cell := List.getElem?_slice start.val stop.val atom.val P.values.val (by scalar_tac)
    simpa only [List.getD, Encoding.known, Intuit.Model.value, Presentation.rawModel, startValue]
      using congrArg (fun cell => cell.getD false) cell

theorem sealed_iff (P : presentation.Presentation) (root source : Encoding.World P) :
    Encoding.Sealed P root source ↔
      Intuit.Frame.access P.reachability.frame root.val source.val = true ∧
      Scan.Sealed P source.val := by
  constructor
  · rintro ⟨reached, reciprocal, exhausted⟩
    refine ⟨reached, ?_⟩
    intro future inside accessible
    exact ⟨reciprocal ⟨future, inside⟩ accessible, exhausted ⟨future, inside⟩ accessible⟩
  · rintro ⟨reached, closed⟩
    exact ⟨reached, fun next accessible => (closed next.val next.isLt accessible).1,
      fun next accessible => (closed next.val next.isLt accessible).2⟩

theorem sealed_exhausted (P : presentation.Presentation) (valid : Presentation.Valid P)
    (root source : Encoding.World P) (sealed : Encoding.Sealed P root source) :
    (Intuit.Rows.header P.reachability.rows source.val).exhausted = true :=
  sealed.2.2 source (valid.model.1.2 source.val source.isLt).1

theorem profile_input {P : presentation.Presentation} {F : formula.Formula} {world : Std.Usize}
    (subject : Intuit.Query.Subject (Presentation.rawModel P) F world)
    {source : Encoding.World P} {values : Slice Bool} (bound : Rup.SourceAssumptions P source values) :
    Classical.Input F values :=
  ⟨by rw [subject.vocabulary]; exact subject.nodes, subject.nonempty,
    by rw [subject.vocabulary]; exact bound.length⟩

theorem profile_value {P : presentation.Presentation} {F : formula.Formula} {world : Std.Usize}
    (subject : Intuit.Query.Subject (Presentation.rawModel P) F world)
    {source : Encoding.World P} {values : Slice Bool} (bound : Rup.SourceAssumptions P source values) :
    Classical.value F values (profile_input subject bound) =
      (Evaluation.rootFormula subject).classicalValue (Encoding.known P source) := by
  rcases P with ⟨reach, atoms, known⟩
  rcases F with ⟨vocabulary, nodes⟩
  have same : vocabulary = atoms := subject.vocabulary
  subst vocabulary
  change (Evaluation.rootFormula subject).classicalValue (fun atom => values.val.getD atom.val false) = _
  congr 1
  funext atom
  exact bound.cells atom

end Intuit.Frontier.Negation

/-- info: 'Intuit.Frontier.Negation.source_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Negation.source_values

/-- info: 'Intuit.Frontier.Negation.sealed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Negation.sealed_iff

/-- info: 'Intuit.Frontier.Negation.sealed_exhausted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Negation.sealed_exhausted

/-- info: 'Intuit.Frontier.Negation.profile_input' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Negation.profile_input

/-- info: 'Intuit.Frontier.Negation.profile_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Negation.profile_value
