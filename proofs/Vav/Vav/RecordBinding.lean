import Vav.RecordSource
import Vav.ObservationSource

/-! Actual binding retains the witness and interprets the complete dependent vector. -/

namespace Vav.RecordBinding

open Aeneas Aeneas.Std Result vav_core Indexed Observation SupportedAssignment
open MinervaExtract.ResultModel

/-- The source operation derives its readout from the retained Boolean witness. -/
theorem bind_boolean_eq (program : record.Program) (witness : Bool) (captures : Slice Bool) :
    bind_boolean_record program witness captures = bind_record program witness witness captures := rfl

theorem quotation_eq (condition : encoding.Quotation) (lengths : assignment.Lengths) :
    quote_assignment condition lengths =
      Dependent.chain (admit_assignment ⟨condition.term, alloc.vec.Vec.deref condition.bytes⟩ lengths)
        (fun declaration => ok (.Ok ⟨condition, declaration.«parameters», lengths⟩)) := by
  simp only [quote_assignment, assignment.Quotation.new, encoding.Quotation.checked_bytes,
    admit_assignment, bind_tc_ok]
  cases returned : assignment.Declaration.new
      ⟨condition.term, alloc.vec.Vec.deref condition.bytes⟩ lengths with
  | ok result => cases result <;> rfl
  | fail | div => rfl

theorem quotation_return (condition : encoding.Quotation) (lengths : assignment.Lengths)
    (declaration : assignment.Declaration)
    (admitted : admit_assignment ⟨condition.term, alloc.vec.Vec.deref condition.bytes⟩ lengths =
      ok (.Ok declaration)) :
    quote_assignment condition lengths = ok (.Ok ⟨condition, declaration.«parameters», lengths⟩) ∧
      declaration_quoted_assignment ⟨condition, declaration.«parameters», lengths⟩ = ok declaration := by
  have retained := AssignmentAdmission.admit_sound _ _ _ admitted
  constructor
  · rw [quotation_eq, admitted]; rfl
  · cases declaration
    simp_all [declaration_quoted_assignment, assignment.Quotation.declaration,
      encoding.Quotation.checked_bytes]

theorem quotation_realizes (lowered : term.Term) (bytes : alloc.vec.Vec U8)
    (condition : encoding.Quotation) (scope : Fin 9) (sameScope : lowered.arity.val = scope.val)
    (inScope : targetScoped scope.val lowered.body)
    (quoted : quote_encoding lowered bytes = ok (.Ok condition))
    (lengths : assignment.Lengths) (witnessScope : 1 ≤ lowered.arity.val) :
    ∃ packet declaration,
      quote_assignment condition lengths = ok (.Ok packet) ∧
      declaration_quoted_assignment packet = ok declaration ∧
      packet.condition = condition ∧
      AssignmentRealization.Realizes condition.source.body scope declaration := by
  have retained := (Quotation.construct_iff lowered bytes condition).mp quoted
  have conditionTerm : condition.term = lowered := by rw [retained.2]
  obtain ⟨declaration, admitted, _⟩ := AssignmentAdmission.admit_return
    ⟨condition.term, alloc.vec.Vec.deref condition.bytes⟩ lengths
    (by simpa only [conditionTerm] using And.intro witnessScope (by omega : lowered.arity.val ≤ 8))
  obtain ⟨returned, view⟩ := quotation_return condition lengths declaration admitted
  exact ⟨_, declaration, returned, view, rfl,
    Quotation.realizes lowered bytes condition scope sameScope inScope quoted _ rfl lengths
      declaration admitted⟩

theorem admit_iff (quotation : assignment.Quotation) (body : record.Body) (program : record.Program) :
    admit_record quotation body = ok (.Ok program) ↔
      body.arity = quotation.condition.term.arity ∧ program = ⟨quotation, body⟩ := by
  simp only [admit_record, record.Program.new, assignment.Quotation.declaration,
    encoding.Quotation.checked_bytes, assignment.Declaration.impl.condition,
    encoding.CheckedBytes.impl.term, term.Term.impl.arity, bind_tc_ok, bne_iff_ne]
  split <;> simp_all [eq_comm]
  intro _
  apply UScalar.eq_of_val_eq
  assumption

theorem bind_return {W : Type} (program : record.Program)
    (declaration : assignment.Declaration)
    (view : declaration_quoted_assignment program.assignment = ok declaration)
    {expression : core.Expression} {scope : Fin 9}
    (realized : AssignmentRealization.Realizes expression scope declaration)
    (witness : W) (readout : Bool) (values : Env declaration.«parameters».val)
    (captures : Slice Bool) (agree : Evaluation.Captures values captures) :
    bind_record program witness readout captures =
      let label := Indexed.eval realized.checked.code.condition (readout, values)
      ok (.Ok ⟨witness, program.body, captures, label,
        if label then declaration.lengths.when_true else declaration.lengths.when_false⟩) := by
  have declarationRun : assignment.Quotation.declaration program.assignment = ok declaration := view
  have sameCount : Slice.len captures = declaration.«parameters» :=
    UScalar.eq_of_val_eq agree.count
  have evaluated := Evaluation.evaluate
    (SubstitutionExecution.checked_code_encodes realized.checked) values captures agree readout
  simp only [bind_record, record.Program.bind, record.Program.bind_captures, declarationRun,
    assignment.Declaration.impl.parameters, sameCount, bne_self_eq_false, Bool.false_eq_true,
    if_false, assignment.Declaration.impl.condition, encoding.CheckedBytes.impl.term,
    term.Term.evaluate, evaluated, assignment.Declaration.impl.lengths, bind_tc_ok]
  split <;> simp_all

theorem bind_captures {W : Type} (program : record.Program) (witness : W) (readout : Bool)
    (captures : Slice Bool) (mismatch : captures.val.length ≠ program.assignment.«parameters».val) :
    bind_record program witness readout captures = ok (.Err .Captures) := by
  have unequal : Slice.len captures ≠ program.assignment.«parameters» := by
    intro equal
    exact mismatch (congrArg UScalar.val equal)
  simp only [bind_record, record.Program.bind, assignment.Quotation.declaration,
    encoding.Quotation.checked_bytes, assignment.Declaration.impl.parameters, bind_tc_ok,
    bne_iff_ne, if_pos unequal]

theorem bind_get {W : Type} (program : record.Program)
    (declaration : assignment.Declaration)
    (view : declaration_quoted_assignment program.assignment = ok declaration)
    {expression : core.Expression} {scope : Fin 9}
    (realized : AssignmentRealization.Realizes expression scope declaration)
    (entry : Entry (declaration.«parameters».val + 1))
    (checked : RecordSource.Checked program.body entry)
    (witness : W) (readout : Bool) (values : Env declaration.«parameters».val)
    (captures : Slice Bool) (agree : Evaluation.Captures values captures)
    (result : record.Record W) (returned : bind_record program witness readout captures = ok (.Ok result)) :
    let expected := (realized.checked.code.recordCode entry).eval values readout
    result.witness = witness ∧ result.length.val = expected.1 ∧
      ∀ index : Usize, get_record result index =
        if h : index.val < expected.1 then ok (some (expected.2 ⟨index.val, h⟩)) else ok none := by
  have bound := bind_return program declaration view realized witness readout values captures agree
  rw [returned] at bound
  have resultEq := core.result.Result.Ok.inj (Result.ok.inj bound)
  subst result
  rw [Code.recordCode_eval]
  cases label : Indexed.eval realized.checked.code.condition (readout, values) <;> dsimp only
  all_goals
    simp only [Bool.false_eq_true, if_false, if_true]
    refine ⟨by trivial, by trivial, ?_⟩
    intro index
    split
    · next inside =>
        apply RecordSource.get
        · exact checked
        · exact agree
    · next outside =>
        apply RecordSource.get_outside
        exact Nat.le_of_not_lt outside

open CategoryTheory MinervaOrder.FutureEvidence

theorem bind_native {C : Type} [Category.{0} C] {A : C ⥤ Type}
    (program : record.Program) (declaration : assignment.Declaration)
    (view : declaration_quoted_assignment program.assignment = ok declaration)
    {expression : core.Expression} {scope : Fin 9}
    (realized : AssignmentRealization.Realizes expression scope declaration)
    (entry : Entry (declaration.«parameters».val + 1))
    (checked : RecordSource.Checked program.body entry)
    (readout : A ⟶ (Functor.const C).obj (ULift Bool))
    (values : Env declaration.«parameters».val) {c : C} (R : Behavior A c)
    (witness : (Assignment.support A).obj ⟨c, R⟩)
    (captures : Slice Bool) (agree : Evaluation.Captures values captures)
    (result : record.Record ((Assignment.support A).obj ⟨c, R⟩))
    (returned : bind_record program witness (readout.app c witness.val).down captures = ok (.Ok result)) :
    let code := realized.checked.code.recordCode entry
    let native := code.record readout values R witness
    let length := Assignment.lookup ((code.descriptor.uniform readout).app R ⟨values⟩) witness
    result.witness = native.1 ∧ result.length.val = length ∧
      ∀ index : Usize, get_record result index =
        if h : index.val < length then ok (some (native.2 ⟨index.val, h⟩).down) else ok none := by
  exact bind_get program declaration view realized entry checked witness (readout.app c witness.val).down
    values captures agree result returned

end Vav.RecordBinding

/-- info: 'Vav.RecordBinding.bind_boolean_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordBinding.bind_boolean_eq

/-- info: 'Vav.RecordBinding.quotation_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordBinding.quotation_eq

/-- info: 'Vav.RecordBinding.quotation_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordBinding.quotation_return

/-- info: 'Vav.RecordBinding.quotation_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordBinding.quotation_realizes

/-- info: 'Vav.RecordBinding.admit_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordBinding.admit_iff

/-- info: 'Vav.RecordBinding.bind_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordBinding.bind_return

/-- info: 'Vav.RecordBinding.bind_captures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordBinding.bind_captures

/-- info: 'Vav.RecordBinding.bind_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordBinding.bind_get

/-- info: 'Vav.RecordBinding.bind_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordBinding.bind_native
