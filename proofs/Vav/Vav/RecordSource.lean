import Vav.Evaluation
import Vav.ObservationContinuation
import Vav.IndexedGrowth

/-! Owned entry bodies retain each Boolean source and its actual lowering. -/

namespace Vav.RecordSource

open Aeneas Aeneas.Std Result vav_core Indexed Observation

inductive Encodes (arity : Nat) : record.Expression → Entry arity → Prop where
  | value (source : program.Program) (lowered : term.Term) (indexed : Indexed.Term arity)
      (run : program.Program.lower source = ok lowered)
      (scope : sourceScoped arity source.body)
      (context : lowered.arity.val = arity)
      (encoding : Indexed.Encodes lowered.body indexed) :
      Encodes arity (.Value source lowered) (.value indexed)
  | first : Encodes arity .First .first
  | last : Encodes arity .Last .last
  | branch {condition yes no : record.Expression} {c y n : Entry arity} :
      Encodes arity condition c → Encodes arity yes y → Encodes arity no n →
      Encodes arity (.Branch condition yes no) (.branch c y n)

def measure {arity : Nat} : Entry arity → Indexed.Size
  | .value term => term.measure
  | .first | .last => .leaf
  | .branch condition yes no => .branch (measure condition) (measure yes) (measure no)

structure Checked {arity : Nat} (body : record.Body) (entry : Entry arity) : Prop where
  context : body.arity.val = arity
  encoding : Encodes arity body.expression entry
  nodes : body.nodes.val = (measure entry).nodes
  depth : body.depth.val = (measure entry).depth
  arity_bound : arity ≤ 8
  nodes_bound : (measure entry).nodes ≤ 193
  depth_bound : (measure entry).depth ≤ 32

theorem evaluate {arity : Nat} {expression : record.Expression} {entry : Entry (arity + 1)}
    (encoding : Encodes (arity + 1) expression entry)
    (values : Env arity) (captures : Slice Bool) (agree : Evaluation.Captures values captures)
    (label : Bool) (position : record.Position)
    (inBounds : position.index.val < position.length.val) :
    record.evaluate expression label captures position =
      ok (entry.eval (label, values) ⟨position.index.val, inBounds⟩) := by
  induction encoding with
  | value source lowered indexed run scope context encoded =>
      simp only [record.evaluate, term.Term.evaluate, Entry.eval]
      exact Evaluation.evaluate encoded values captures agree label
  | first =>
      simp only [record.evaluate, Entry.eval]
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.decide_iff, beq_iff_eq]
      constructor
      · intro h; exact congrArg UScalar.val h
      · intro h; exact UScalar.eq_of_val_eq h
  | last =>
      obtain ⟨next, added, nextValue⟩ := WP.spec_imp_exists
        (Usize.add_spec (x := position.index) (y := 1#usize) (by scalar_tac))
      simp only [record.evaluate, added, bind_tc_ok, Entry.eval]
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.decide_iff, beq_iff_eq]
      constructor
      · intro h; have same := congrArg UScalar.val h; scalar_tac
      · intro h; apply UScalar.eq_of_val_eq; scalar_tac
  | branch _ _ _ ihc ihy ihn =>
      simp only [record.evaluate, ihc, bind_tc_ok, Entry.eval]
      split <;> assumption

theorem get {arity : Nat} {W : Type} (result : record.Record W)
    {entry : Entry (arity + 1)} (checked : Checked result.body entry)
    (values : Env arity) (agree : Evaluation.Captures values result.captures)
    (index : Usize) (inBounds : index.val < result.length.val) :
    record.Record.get result index =
      ok (some (entry.eval (result.label, values) ⟨index.val, inBounds⟩)) := by
  have beforeEnd : ¬ index ≥ result.length := by scalar_tac
  simp only [record.Record.get, if_neg beforeEnd,
    evaluate checked.encoding values result.captures agree result.label
      ⟨index, result.length⟩ inBounds, bind_tc_ok]

theorem get_outside {W : Type} (result : record.Record W) (index : Usize)
    (outside : result.length.val ≤ index.val) : record.Record.get result index = ok none := by
  simp only [record.Record.get, show index ≥ result.length by scalar_tac, if_true]

end Vav.RecordSource

/-- info: 'Vav.RecordSource.Encodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSource.Encodes

/-- info: 'Vav.RecordSource.measure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSource.measure

/-- info: 'Vav.RecordSource.Checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSource.Checked

/-- info: 'Vav.RecordSource.evaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSource.evaluate

/-- info: 'Vav.RecordSource.get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSource.get

/-- info: 'Vav.RecordSource.get_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSource.get_outside
