import Vav.RecordConstruction
import Vav.RecordBinding
import Vav.SubstitutionConstruction

/-! Complete record substitution retains one capture map through every dependent field. -/

namespace Vav.RecordSubstitution

open Aeneas Aeneas.Std Result vav_core Indexed Observation RecordSource
open SubstitutionExecution SubstitutionPreflight

def LeafBudgets {arity : Nat} : Entry arity → Prop
  | .value term => SubstitutionPreflight.WithinBudget term
  | .first | .last => True
  | .branch condition yes no => LeafBudgets condition ∧ LeafBudgets yes ∧ LeafBudgets no

def WithinBudget {arity : Nat} (entry : Entry arity) : Prop :=
  (measure entry).nodes ≤ 193 ∧ (measure entry).depth ≤ 32 ∧ LeafBudgets entry

private theorem branch_budgets {arity : Nat} {c y n : Entry arity}
    (budget : WithinBudget (.branch c y n)) :
    WithinBudget c ∧ WithinBudget y ∧ WithinBudget n := by
  obtain ⟨nodes, depth, lc, ly, ln⟩ := budget
  change 1 + (measure c).nodes + (measure y).nodes + (measure n).nodes ≤ 193 at nodes
  change 1 + max (measure c).depth (max (measure y).depth (measure n).depth) ≤ 32 at depth
  exact ⟨⟨by omega, by omega, lc⟩, ⟨by omega, by omega, ly⟩, ⟨by omega, by omega, ln⟩⟩

theorem leaf_construct {source : Nat} (lowered : term.Term)
    (indexed : Indexed.Term (source + 1)) (encoding : Indexed.Encodes lowered.body indexed)
    (context : lowered.arity.val = source + 1) (sourceBound : source ≤ 7)
    (parameters : Usize) (targetBound : parameters.val ≤ 7)
    (σ : Substitution source parameters.val) (replacements : Slice term.Term)
    (entries : Replacements σ replacements)
    (budgets : ∀ slot, SubstitutionPreflight.WithinBudget
      ((σ slot).substitute (fun index => .param index.succ)))
    (budget : SubstitutionPreflight.WithinBudget (indexed.substitute σ.lift)) :
    ∃ packet body,
      substitution.substitute lowered parameters replacements = ok (.Ok packet) ∧
      record.Body.value packet.source = ok (.Ok body) ∧
      Checked body (.value (indexed.substitute σ.lift)) := by
  obtain ⟨packet, returned, arity, encoded, _, quoted, _⟩ :=
    SubstitutionConstruction.substitute lowered indexed encoding context sourceBound parameters
      targetBound σ replacements entries budgets budget
  have run : program.Program.lower packet.source = ok packet.term := by
    rw [quoted]
    simp only [program.Program.lower, term.Term.lower, lower_quoteTarget, bind_tc_ok]
  have scope : sourceScoped (parameters.val + 1) packet.source.body := by
    rw [quoted]
    exact (quoteTarget_scoped _ _).mpr encoded.inScope
  have sourceContext : packet.source.arity.val = parameters.val + 1 := by
    rw [quoted]; exact arity
  obtain ⟨body, constructed, checked⟩ := RecordConstruction.value packet.source packet.term
    (indexed.substitute σ.lift) run scope sourceContext arity encoded (by omega)
    budget.1 budget.2.1
  exact ⟨packet, body, returned, constructed, checked⟩

theorem body_construct {source : Nat} {expression : record.Expression}
    {entry : Entry (source + 1)} (encoding : RecordSource.Encodes (source + 1) expression entry)
    (sourceBound : source ≤ 7) (parameters : Usize) (targetBound : parameters.val ≤ 7)
    (σ : Substitution source parameters.val) (replacements : Slice term.Term)
    (entries : Replacements σ replacements)
    (budgets : ∀ slot, SubstitutionPreflight.WithinBudget
      ((σ slot).substitute (fun index => .param index.succ)))
    (budget : WithinBudget (entry.reindex σ.lift)) :
    ∃ body, record.substitute_expression expression parameters replacements = ok (.Ok body) ∧
      Checked body (entry.reindex σ.lift) := by
  induction encoding with
  | value sourceCode lowered indexed run scope context encoded =>
      obtain ⟨packet, body, substituted, constructed, checked⟩ :=
        leaf_construct lowered indexed encoded context sourceBound parameters targetBound σ
          replacements entries budgets budget.2.2
      refine ⟨body, ?_, checked⟩
      simp only [record.substitute_expression, substituted, encoding.Quotation.into_source,
        constructed, bind_tc_ok]
  | first =>
      obtain ⟨arity, added, arityValue⟩ := WP.spec_imp_exists
        (Usize.add_spec (x := parameters) (y := 1#usize) (by scalar_tac))
      obtain ⟨body, constructed, checked⟩ := RecordConstruction.first arity (by scalar_tac)
      have same : arity.val = parameters.val + 1 := by scalar_tac
      refine ⟨body, ?_, Eq.mp (congrArg (fun n => Checked body (@Entry.first n)) same) checked⟩
      simp only [first_record] at constructed
      simp only [record.substitute_expression, added, constructed, bind_tc_ok]
  | last =>
      obtain ⟨arity, added, arityValue⟩ := WP.spec_imp_exists
        (Usize.add_spec (x := parameters) (y := 1#usize) (by scalar_tac))
      obtain ⟨body, constructed, checked⟩ := RecordConstruction.last arity (by scalar_tac)
      have same : arity.val = parameters.val + 1 := by scalar_tac
      refine ⟨body, ?_, Eq.mp (congrArg (fun n => Checked body (@Entry.last n)) same) checked⟩
      simp only [last_record] at constructed
      simp only [record.substitute_expression, added, constructed, bind_tc_ok]
  | @branch condition yes no c y n ec ey en ihc ihy ihn =>
      obtain ⟨bc, byes, bn⟩ := branch_budgets budget
      obtain ⟨condition, conditionRun, conditionChecked⟩ := ihc bc
      obtain ⟨yes, yesRun, yesChecked⟩ := ihy byes
      obtain ⟨no, noRun, noChecked⟩ := ihn bn
      obtain ⟨body, constructed, checked⟩ := RecordConstruction.branch condition yes no
        (c.reindex σ.lift) (y.reindex σ.lift) (n.reindex σ.lift)
        conditionChecked yesChecked noChecked budget.1 budget.2.1
      refine ⟨body, ?_, checked⟩
      simp only [branch_record] at constructed
      simp only [record.substitute_expression, conditionRun, yesRun, noRun, constructed,
        bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]

theorem output_size {source : Nat} (lowered : term.Term)
    (indexed : Indexed.Term (source + 1)) (encoding : Indexed.Encodes lowered.body indexed)
    (context : lowered.arity.val = source + 1) (sourceBound : source ≤ 7)
    (parameters : Usize) (targetBound : parameters.val ≤ 7)
    (σ : Substitution source parameters.val) (replacements : Slice term.Term)
    (entries : Replacements σ replacements)
    (budgets : ∀ slot, SubstitutionPreflight.WithinBudget
      ((σ slot).substitute (fun index => .param index.succ)))
    (budget : SubstitutionPreflight.WithinBudget (indexed.substitute σ.lift)) :
    ∃ nodes depth,
      substitution.output_size lowered parameters replacements = ok (.Ok (nodes, depth)) ∧
      nodes.val = (indexed.substitute σ.lift).measure.nodes ∧
      depth.val = (indexed.substitute σ.lift).measure.depth := by
  have checked := SubstitutionConstruction.check_context lowered context sourceBound parameters
    targetBound σ replacements entries
  obtain ⟨sizes, size, measured, output, exactSize⟩ :=
    SubstitutionPreflight.preflight encoding σ replacements entries budgets budget
  refine ⟨size.nodes, size.depth, ?_, exactSize.nodes, exactSize.depth⟩
  simp only [substitution.output_size, checked, measured, output, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch]

private theorem add (left right : Usize) (bound : left.val + right.val ≤ Usize.max) :
    ∃ sum, record.add_substitution left right = ok (.Ok sum) ∧
      sum.val = left.val + right.val := by
  have exactAdd := Usize.checked_add_bv_spec left right
  cases computed : Usize.checked_add left right with
  | none => simp only [computed] at exactAdd; omega
  | some sum =>
      simp only [computed] at exactAdd
      exact ⟨sum, by simp only [record.add_substitution, record.add, computed, lift,
        bind_tc_ok], exactAdd.2.1⟩

private theorem deeper (left right : Usize) :
    ∃ result, record.deeper left right = ok result ∧ result.val = max left.val right.val := by
  unfold record.deeper
  split
  · exact ⟨left, rfl, by scalar_tac⟩
  · exact ⟨right, rfl, by scalar_tac⟩

theorem measure_complete {source : Nat} {expression : record.Expression}
    {entry : Entry (source + 1)} (encoding : RecordSource.Encodes (source + 1) expression entry)
    (sourceBound : source ≤ 7) (parameters : Usize) (targetBound : parameters.val ≤ 7)
    (σ : Substitution source parameters.val) (replacements : Slice term.Term)
    (entries : Replacements σ replacements)
    (budgets : ∀ slot, SubstitutionPreflight.WithinBudget
      ((σ slot).substitute (fun index => .param index.succ)))
    (budget : WithinBudget (entry.reindex σ.lift)) :
    ∃ nodes depth,
      record.measure_substitution expression parameters replacements = ok (.Ok (nodes, depth)) ∧
      nodes.val = (measure (entry.reindex σ.lift)).nodes ∧
      depth.val = (measure (entry.reindex σ.lift)).depth := by
  obtain ⟨arity, added, arityValue⟩ := add parameters 1#usize (by scalar_tac)
  have context : arity.val = parameters.val + 1 := by scalar_tac
  induction encoding with
  | value sourceCode lowered indexed run scope oldContext encoded =>
      obtain ⟨nodes, depth, sized, nodeCount, depthCount⟩ :=
        output_size lowered indexed encoded oldContext sourceBound parameters targetBound σ
          replacements entries budgets budget.2.2
      have checked := (RecordConstruction.check_iff arity nodes depth).mpr
        ⟨by omega, nodeCount ▸ budget.1, depthCount ▸ budget.2.1⟩
      refine ⟨nodes, depth, ?_, nodeCount, depthCount⟩
      simp only [record.measure_substitution, sized, added, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTry.branch]
      conv_lhs => whnf
      simp only [checked]
  | first =>
      have checked := (RecordConstruction.check_iff arity 1#usize 1#usize).mpr
        ⟨by omega, by scalar_tac, by scalar_tac⟩
      refine ⟨1#usize, 1#usize, ?_, rfl, rfl⟩
      simp only [record.measure_substitution, added, checked, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTry.branch]
  | last =>
      have checked := (RecordConstruction.check_iff arity 1#usize 1#usize).mpr
        ⟨by omega, by scalar_tac, by scalar_tac⟩
      refine ⟨1#usize, 1#usize, ?_, rfl, rfl⟩
      simp only [record.measure_substitution, added, checked, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTry.branch]
  | @branch condition yes no c y n ec ey en ihc ihy ihn =>
      obtain ⟨bc, byes, bn⟩ := branch_budgets budget
      obtain ⟨cn, cd, crun, cNodes, cDepth⟩ := ihc bc
      obtain ⟨yn, yd, yrun, yNodes, yDepth⟩ := ihy byes
      obtain ⟨nn, nd, nrun, nNodes, nDepth⟩ := ihn bn
      have sumBound : 1 + cn.val + yn.val + nn.val ≤ 193 := by
        rw [cNodes, yNodes, nNodes]; exact budget.1
      have maxBound : 1 + max cd.val (max yd.val nd.val) ≤ 32 := by
        rw [cDepth, yDepth, nDepth]; exact budget.2.1
      obtain ⟨cy, acy, vcy⟩ := add cn yn (by scalar_tac)
      obtain ⟨cyn, acyn, vcyn⟩ := add cy nn (by scalar_tac)
      obtain ⟨nodes, anodes, vnodes⟩ := add cyn 1#usize (by scalar_tac)
      obtain ⟨dcy, adcy, vdcy⟩ := deeper cd yd
      obtain ⟨deepest, adeepest, vdeepest⟩ := deeper dcy nd
      obtain ⟨depth, adepth, vdepth⟩ := add deepest 1#usize (by scalar_tac)
      have nodeCount : nodes.val = (measure ((Entry.branch c y n).reindex σ.lift)).nodes := by
        change nodes.val = 1 + (measure (c.reindex σ.lift)).nodes +
          (measure (y.reindex σ.lift)).nodes + (measure (n.reindex σ.lift)).nodes
        rw [← cNodes, ← yNodes, ← nNodes]; scalar_tac
      have depthCount : depth.val = (measure ((Entry.branch c y n).reindex σ.lift)).depth := by
        change depth.val = 1 + max (measure (c.reindex σ.lift)).depth
          (max (measure (y.reindex σ.lift)).depth (measure (n.reindex σ.lift)).depth)
        rw [← cDepth, ← yDepth, ← nDepth]; scalar_tac
      have checked := (RecordConstruction.check_iff arity nodes depth).mpr
        ⟨by omega, nodeCount ▸ budget.1, depthCount ▸ budget.2.1⟩
      refine ⟨nodes, depth, ?_, nodeCount, depthCount⟩
      simp only [record.measure_substitution, crun, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTry.branch]
      conv_lhs => whnf
      simp only [yrun, bind_tc_ok]
      conv_lhs => whnf
      simp only [nrun, bind_tc_ok]
      conv_lhs => whnf
      simp only [acy, acyn, anodes, adcy, adeepest, adepth, added, checked, bind_tc_ok]

theorem construct (program : record.Program) (original : assignment.Declaration)
    (view : declaration_quoted_assignment program.assignment = ok original)
    {expression : core.Expression} {scope : Fin 9}
    (realized : AssignmentRealization.Realizes expression scope original)
    (entry : Entry (original.«parameters».val + 1)) (checked : Checked program.body entry)
    (parameters : Usize) (targetBound : parameters.val ≤ 7)
    (σ : Substitution original.«parameters».val parameters.val) (replacements : Slice term.Term)
    (entries : Replacements σ replacements)
    (budgets : ∀ slot, SubstitutionPreflight.WithinBudget
      ((σ slot).substitute (fun index => .param index.succ)))
    (conditionBudget : SubstitutionPreflight.WithinBudget
      (realized.checked.code.condition.substitute σ.lift))
    (bodyBudget : WithinBudget (entry.reindex σ.lift)) :
    ∃ output outputScope declaration,
      substitute_record program parameters replacements = ok (.Ok output) ∧
      declaration_quoted_assignment output.assignment = ok declaration ∧
      AssignmentRealization.Realizes output.assignment.condition.source.body outputScope declaration ∧
      declaration.«parameters» = parameters ∧ declaration.lengths = original.lengths ∧
      Checked output.body (entry.reindex σ.lift) ∧
      substitute_assignment original parameters replacements = ok (.Ok output.assignment) := by
  obtain ⟨packet, outputScope, declaration, substituted, _, outputView, outputRealized,
    outputParameters, lengths, _⟩ := SubstitutionConstruction.realized_assignment original realized
      parameters targetBound σ replacements entries budgets conditionBudget
  have sourceBound : original.«parameters».val ≤ 7 := by
    have bound := realized.checked.parameters_bound
    omega
  obtain ⟨nodes, depth, measured, _, _⟩ := measure_complete checked.encoding sourceBound
    parameters targetBound σ replacements entries budgets bodyBudget
  obtain ⟨body, expanded, bodyChecked⟩ := body_construct checked.encoding sourceBound
    parameters targetBound σ replacements entries budgets bodyBudget
  obtain ⟨conditionRun, _, _⟩ := assignment_success original parameters replacements packet substituted
  obtain ⟨_, arity, _, _, _⟩ := substitute_encodes original.condition.term
    realized.checked.code.condition (checked_code_encodes realized.checked) parameters σ
    replacements entries packet.condition conditionRun
  have admitted := (RecordBinding.admit_iff packet body ⟨packet, body⟩).mpr
    ⟨UScalar.eq_of_val_eq (bodyChecked.context.trans arity.symm), rfl⟩
  refine ⟨⟨packet, body⟩, outputScope, declaration, ?_, outputView, outputRealized,
    outputParameters, lengths, bodyChecked, substituted⟩
  have assignmentView : assignment.Quotation.declaration program.assignment = ok original := view
  simp only [substitute_assignment] at substituted
  simp only [admit_record] at admitted
  simp only [substitute_record, record.Program.substitute, assignmentView, substituted,
    measured, expanded, admitted, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]

theorem construct_interprets (program : record.Program) (original : assignment.Declaration)
    (view : declaration_quoted_assignment program.assignment = ok original)
    {expression : core.Expression} {scope : Fin 9}
    (realized : AssignmentRealization.Realizes expression scope original)
    (entry : Entry (original.«parameters».val + 1)) (checked : Checked program.body entry)
    (parameters : Usize) (targetBound : parameters.val ≤ 7)
    (σ : Substitution original.«parameters».val parameters.val) (replacements : Slice term.Term)
    (entries : Replacements σ replacements)
    (budgets : ∀ slot, SubstitutionPreflight.WithinBudget
      ((σ slot).substitute (fun index => .param index.succ)))
    (conditionBudget : SubstitutionPreflight.WithinBudget
      (realized.checked.code.condition.substitute σ.lift))
    (bodyBudget : WithinBudget (entry.reindex σ.lift)) :
    ∃ output, substitute_record program parameters replacements = ok (.Ok output) ∧
      ∀ (W : Type) (witness : W) (readout : Bool) (values : Env parameters.val)
        (captures : Slice Bool), Evaluation.Captures values captures →
        ∃ result, bind_record output witness readout captures = ok (.Ok result) ∧
          let expected := (realized.checked.code.recordCode entry).eval (σ.inputs values) readout
          result.witness = witness ∧ result.length.val = expected.1 ∧
            ∀ index : Usize, get_record result index =
              if h : index.val < expected.1 then ok (some (expected.2 ⟨index.val, h⟩)) else ok none := by
  obtain ⟨output, outputScope, declaration, substituted, outputView, outputRealized,
    outputParameters, _, bodyChecked, conditionRun⟩ := construct program original view realized
      entry checked parameters targetBound σ replacements entries budgets conditionBudget bodyBudget
  subst parameters
  have sameCode := SubstitutionExecution.assignment_recordCode original declaration
    realized.checked.code.condition (checked_code_encodes realized.checked) entry σ replacements
    entries output.assignment conditionRun outputView outputRealized
  have originalCode := realized_code realized realized.checked.code.condition
    (checked_code_encodes realized.checked)
  rw [← originalCode] at sameCode
  refine ⟨output, substituted, ?_⟩
  intro W witness readout values captures agree
  obtain ⟨result, returned⟩ : ∃ result,
      bind_record output witness readout captures = ok (.Ok result) :=
    ⟨_, RecordBinding.bind_return output declaration outputView outputRealized witness readout
      values captures agree⟩
  have interpreted := RecordBinding.bind_get output declaration outputView outputRealized
    (entry.reindex σ.lift) bodyChecked witness readout values captures agree result returned
  have evaluation := congrArg (fun code : RecordCode declaration.«parameters».val =>
    code.eval values readout) sameCode
  rw [RecordCode.eval_reindex] at evaluation
  have preserved := congrArg (fun expected : Σ length, Fin length → Bool =>
    result.witness = witness ∧ result.length.val = expected.1 ∧
      ∀ index : Usize, get_record result index =
        if h : index.val < expected.1 then ok (some (expected.2 ⟨index.val, h⟩)) else ok none)
    evaluation
  exact ⟨result, returned, preserved.mp interpreted⟩

open CategoryTheory MinervaOrder.FutureEvidence

theorem construct_native {C : Type} [Category.{0} C] {A : C ⥤ Type}
    (program : record.Program) (original : assignment.Declaration)
    (view : declaration_quoted_assignment program.assignment = ok original)
    {expression : core.Expression} {scope : Fin 9}
    (realized : AssignmentRealization.Realizes expression scope original)
    (entry : Entry (original.«parameters».val + 1)) (checked : Checked program.body entry)
    (parameters : Usize) (targetBound : parameters.val ≤ 7)
    (σ : Substitution original.«parameters».val parameters.val) (replacements : Slice term.Term)
    (entries : Replacements σ replacements)
    (budgets : ∀ slot, SubstitutionPreflight.WithinBudget
      ((σ slot).substitute (fun index => .param index.succ)))
    (conditionBudget : SubstitutionPreflight.WithinBudget
      (realized.checked.code.condition.substitute σ.lift))
    (bodyBudget : WithinBudget (entry.reindex σ.lift))
    (readout : A ⟶ (Functor.const C).obj (ULift Bool)) :
    ∃ output, substitute_record program parameters replacements = ok (.Ok output) ∧
      ∀ (c : C) (R : Behavior A c) (witness : (Assignment.support A).obj ⟨c, R⟩)
        (values : Env parameters.val) (captures : Slice Bool), Evaluation.Captures values captures →
        ∃ result,
          bind_record output witness (readout.app c witness.val).down captures = ok (.Ok result) ∧
          let code := realized.checked.code.recordCode entry
          let native := code.record readout (σ.inputs values) R witness
          let length := Assignment.lookup
            ((code.descriptor.uniform readout).app R ⟨σ.inputs values⟩) witness
          result.witness = native.1 ∧ result.length.val = length ∧
            ∀ index : Usize, get_record result index =
              if h : index.val < length then ok (some (native.2 ⟨index.val, h⟩).down) else ok none := by
  obtain ⟨output, returned, interpreted⟩ := construct_interprets program original view realized entry
    checked parameters targetBound σ replacements entries budgets conditionBudget bodyBudget
  refine ⟨output, returned, ?_⟩
  intro c R witness values captures agree
  exact interpreted _ witness (readout.app c witness.val).down values captures agree

end Vav.RecordSubstitution

/-- info: 'Vav.RecordSubstitution.leaf_construct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSubstitution.leaf_construct

/-- info: 'Vav.RecordSubstitution.body_construct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSubstitution.body_construct

/-- info: 'Vav.RecordSubstitution.output_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSubstitution.output_size

/-- info: 'Vav.RecordSubstitution.measure_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSubstitution.measure_complete

/-- info: 'Vav.RecordSubstitution.construct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSubstitution.construct

/-- info: 'Vav.RecordSubstitution.construct_interprets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSubstitution.construct_interprets

/-- info: 'Vav.RecordSubstitution.construct_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSubstitution.construct_native
