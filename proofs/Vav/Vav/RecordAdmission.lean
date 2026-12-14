import Vav.RecordConstruction
import Vav.RecordBinding
import Vav.SubstitutionExecution

/-! Successful record constructors recover their intrinsic checking evidence. -/

namespace Vav.RecordAdmission

open Aeneas Aeneas.Std Result vav_core Indexed Observation RecordSource

private theorem bind_success {A B : Type} (result : Result A) (next : A → Result B) (output : B) :
    (do let value ← result; next value) = ok output ↔
      ∃ value, result = ok value ∧ next value = ok output := by
  cases result <;> simp

private theorem bind_success_no_error {A B E F : Type} (result : Result (core.result.Result A E))
    (next : core.result.Result A E → Result (core.result.Result B F)) (output : B)
    (refused : ∀ error, next (.Err error) ≠ ok (.Ok output))
    (returned : (do let value ← result; next value) = ok (.Ok output)) :
    ∃ value, result = ok (.Ok value) ∧ next (.Ok value) = ok (.Ok output) := by
  obtain ⟨value, run, returned⟩ := (bind_success result next _).mp returned
  cases value with
  | Err error => exact False.elim (refused error returned)
  | Ok value => exact ⟨value, run, returned⟩

private theorem add_size_value (left right sum : Usize)
    (returned : core.add_size left right = ok (.Ok sum)) : sum.val = left.val + right.val := by
  have law := Usize.checked_add_bv_spec left right
  cases computed : Usize.checked_add left right with
  | none => simp [core.add_size, computed, lift] at returned
  | some value =>
    simp only [computed] at law
    simp only [core.add_size, computed, lift, bind_tc_ok, Result.ok.injEq,
      core.result.Result.Ok.injEq] at returned
    subst value
    exact law.2.1

private theorem deeper_value (left right : Usize) :
    ∃ value, core.deeper left right = ok value ∧ value.val = max left.val right.val := by
  unfold core.deeper
  split
  · exact ⟨left, rfl, by scalar_tac⟩
  · exact ⟨right, rfl, by scalar_tac⟩

theorem size_sound {arity : Nat} {term : core.Term} {indexed : Indexed.Term arity}
    (encoding : Indexed.Encodes term indexed) (nodes depth : Usize)
    (returned : core.size term = ok (.Ok (nodes, depth))) :
    nodes.val = indexed.measure.nodes ∧ depth.val = indexed.measure.depth := by
  induction encoding generalizing nodes depth with
  | literal value =>
    simp only [core.size, Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at returned
    obtain ⟨rfl, rfl⟩ := returned
    exact ⟨rfl, rfl⟩
  | parameter index scope =>
    simp only [core.size, Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at returned
    obtain ⟨rfl, rfl⟩ := returned
    exact ⟨rfl, rfl⟩
  | @conditional condition yes no c y n ec ey en ihc ihy ihn =>
    rw [core.size] at returned
    obtain ⟨⟨cn, cd⟩, crun, returned⟩ := bind_success_no_error _ _ _ (by
      intro error
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]) returned
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at returned
    obtain ⟨⟨yn, yd⟩, yrun, returned⟩ := bind_success_no_error _ _ _ (by
      intro error
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]) returned
    simp only [bind_tc_ok] at returned
    obtain ⟨⟨nn, nd⟩, nrun, returned⟩ := bind_success_no_error _ _ _ (by
      intro error
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]) returned
    simp only [bind_tc_ok] at returned
    obtain ⟨cy, acy, returned⟩ := bind_success_no_error _ _ _ (by
      intro error
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]) returned
    simp only [bind_tc_ok] at returned
    obtain ⟨cyn, acyn, returned⟩ := bind_success_no_error _ _ _ (by
      intro error
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]) returned
    simp only [bind_tc_ok] at returned
    obtain ⟨total, atotal, returned⟩ := bind_success_no_error _ _ _ (by
      intro error
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]) returned
    simp only [bind_tc_ok] at returned
    obtain ⟨dcy, dcyrun, dcyval⟩ := deeper_value cd yd
    obtain ⟨deepest, deeprun, deepval⟩ := deeper_value dcy nd
    simp only [dcyrun, deeprun, bind_tc_ok] at returned
    obtain ⟨height, aheight, returned⟩ := bind_success_no_error _ _ _ (by
      intro error
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]) returned
    simp only [bind_tc_ok] at returned
    cases returned
    obtain ⟨cNodes, cDepth⟩ := ihc _ _ crun
    obtain ⟨yNodes, yDepth⟩ := ihy _ _ yrun
    obtain ⟨nNodes, nDepth⟩ := ihn _ _ nrun
    have vcy := add_size_value _ _ _ acy
    have vcyn := add_size_value _ _ _ acyn
    have vtotal := add_size_value _ _ _ atotal
    have vheight := add_size_value _ _ _ aheight
    change nodes.val = 1 + c.measure.nodes + y.measure.nodes + n.measure.nodes ∧
      depth.val = 1 + max c.measure.depth (max y.measure.depth n.measure.depth)
    constructor <;> scalar_tac

theorem bounded_checked {arity : Nat} (scope nodes depth : Usize)
    (expression : record.Expression) (entry : Entry arity)
    (context : scope.val = arity) (encoding : RecordSource.Encodes arity expression entry)
    (nodeCount : nodes.val = (measure entry).nodes)
    (depthCount : depth.val = (measure entry).depth)
    (body : record.Body)
    (returned : record.Body.bounded scope expression nodes depth = ok (.Ok body)) :
    Checked body entry := by
  rw [record.Body.bounded] at returned
  obtain ⟨checkedUnit, checked, returned⟩ := bind_success_no_error _ _ _ (by
    intro error
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]) returned
  cases checkedUnit
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Result.ok.injEq,
    core.result.Result.Ok.injEq] at returned
  subst body
  obtain ⟨arityBound, nodeBound, depthBound⟩ := (RecordConstruction.check_iff _ _ _).mp checked
  exact ⟨context, encoding, nodeCount, depthCount, context ▸ arityBound,
    nodeCount ▸ nodeBound, depthCount ▸ depthBound⟩

theorem first_checked (arity : Usize) (body : record.Body)
    (returned : first_record arity = ok (.Ok body)) :
    Checked body (.first : Entry arity.val) :=
  bounded_checked arity 1#usize 1#usize .First .first rfl .first rfl rfl body returned

theorem last_checked (arity : Usize) (body : record.Body)
    (returned : last_record arity = ok (.Ok body)) :
    Checked body (.last : Entry arity.val) :=
  bounded_checked arity 1#usize 1#usize .Last .last rfl .last rfl rfl body returned

theorem value_checked {arity : Nat} (source : program.Program) (lowered : term.Term)
    (indexed : Indexed.Term arity) (run : program.Program.lower source = ok lowered)
    (scope : sourceScoped arity source.body) (sourceContext : source.arity.val = arity)
    (context : lowered.arity.val = arity) (encoding : Indexed.Encodes lowered.body indexed)
    (body : record.Body) (returned : value_record source = ok (.Ok body)) :
    Checked body (.value indexed) := by
  simp only [value_record, record.Body.value, run, term.Term.size, bind_tc_ok] at returned
  rw [bind_success] at returned
  obtain ⟨result, measured, returned⟩ := returned
  cases result with
  | Err error => cases returned
  | Ok size =>
    rcases size with ⟨nodes, depth⟩
    simp only [program.Program.impl.arity, bind_tc_ok] at returned
    obtain ⟨nodeCount, depthCount⟩ := size_sound encoding nodes depth measured
    exact bounded_checked source.arity nodes depth (.Value source lowered) (.value indexed)
      sourceContext (.value source lowered indexed run scope context encoding)
      nodeCount depthCount body returned

private theorem add_value (left right sum : Usize)
    (returned : record.add left right = ok (.Ok sum)) : sum.val = left.val + right.val := by
  have law := Usize.checked_add_bv_spec left right
  cases computed : Usize.checked_add left right with
  | none => simp [record.add, computed, lift] at returned
  | some value =>
    simp only [computed] at law
    simp only [record.add, computed, lift, bind_tc_ok, Result.ok.injEq,
      core.result.Result.Ok.injEq] at returned
    subst value
    exact law.2.1

theorem branch_checked {arity : Nat} (condition yes no : record.Body) (c y n : Entry arity)
    (hc : Checked condition c) (hy : Checked yes y) (hn : Checked no n)
    (body : record.Body) (returned : branch_record condition yes no = ok (.Ok body)) :
    Checked body (.branch c y n) := by
  have sameYes : condition.arity = yes.arity := UScalar.eq_of_val_eq (hc.context.trans hy.context.symm)
  have sameNo : condition.arity = no.arity := UScalar.eq_of_val_eq (hc.context.trans hn.context.symm)
  simp only [branch_record, record.Body.branch, ← sameYes, ← sameNo, bne_self_eq_false,
    Bool.false_eq_true, if_false] at returned
  obtain ⟨cy, acy, returned⟩ := bind_success_no_error _ _ _ (by
    intro error
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]) returned
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at returned
  obtain ⟨cyn, acyn, returned⟩ := bind_success_no_error _ _ _ (by
    intro error
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]) returned
  simp only [bind_tc_ok] at returned
  obtain ⟨nodes, anodes, returned⟩ := bind_success_no_error _ _ _ (by
    intro error
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]) returned
  simp only [bind_tc_ok] at returned
  let first := if condition.depth > yes.depth then condition.depth else yes.depth
  let deepest := if first > no.depth then first else no.depth
  have firstValue : first.val = max condition.depth.val yes.depth.val := by
    dsimp [first]; split <;> scalar_tac
  have deepestValue : deepest.val = max condition.depth.val (max yes.depth.val no.depth.val) := by
    dsimp [deepest]; split <;> scalar_tac
  have firstRun : (if condition.depth > yes.depth then ok condition.depth else ok yes.depth) =
      (ok first : Result Usize) := by
    dsimp only [first]
    split <;> rfl
  have deepestRun : (if first > no.depth then ok first else ok no.depth) =
      (ok deepest : Result Usize) := by
    dsimp only [deepest]
    split <;> rfl
  simp only [firstRun, deepestRun, bind_tc_ok] at returned
  obtain ⟨depth, adepth, returned⟩ := bind_success_no_error _ _ _ (by
    intro error
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]) returned
  simp only [bind_tc_ok] at returned
  obtain ⟨checkedUnit, checked, returned⟩ := bind_success_no_error _ _ _ (by
    intro error
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]) returned
  cases checkedUnit
  simp only [bind_tc_ok, Result.ok.injEq, core.result.Result.Ok.injEq] at returned
  subst body
  have vcy := add_value _ _ _ acy
  have vcyn := add_value _ _ _ acyn
  have vnodes := add_value _ _ _ anodes
  have vdepth := add_value _ _ _ adepth
  have nodeCount : nodes.val = (measure (.branch c y n)).nodes := by
    change nodes.val = 1 + (measure c).nodes + (measure y).nodes + (measure n).nodes
    rw [← hc.nodes, ← hy.nodes, ← hn.nodes]
    scalar_tac
  have depthCount : depth.val = (measure (.branch c y n)).depth := by
    change depth.val = 1 + max (measure c).depth (max (measure y).depth (measure n).depth)
    rw [← hc.depth, ← hy.depth, ← hn.depth]
    scalar_tac
  obtain ⟨_, nodeBound, depthBound⟩ := (RecordConstruction.check_iff _ _ _).mp checked
  exact ⟨hc.context, .branch hc.encoding hy.encoding hn.encoding, nodeCount, depthCount,
    hc.arity_bound, nodeCount ▸ nodeBound, depthCount ▸ depthBound⟩

open SubstitutionExecution

theorem expression_checked {source : Nat} {expression : record.Expression}
    {entry : Entry (source + 1)} (encoding : RecordSource.Encodes (source + 1) expression entry)
    (parameters : Usize) (σ : Substitution source parameters.val)
    (replacements : Slice term.Term) (entries : Replacements σ replacements)
    (body : record.Body)
    (returned : record.substitute_expression expression parameters replacements = ok (.Ok body)) :
    Checked body (entry.reindex σ.lift) := by
  induction encoding generalizing body with
  | value sourceCode lowered indexed run scope context encoded =>
    rw [record.substitute_expression] at returned
    obtain ⟨packet, substituted, returned⟩ := bind_success_no_error _ _ _ (by
      intro error; simp) returned
    simp only [encoding.Quotation.into_source, bind_tc_ok] at returned
    obtain ⟨output, constructed, returned⟩ := bind_success_no_error _ _ _ (by
      intro error; simp) returned
    cases returned
    obtain ⟨_, arity, outputEncoding, quoted, _⟩ :=
      substitute_encodes lowered indexed encoded parameters σ replacements entries packet substituted
    have outputRun : program.Program.lower packet.source = ok packet.term := by
      rw [quoted]
      simp only [program.Program.lower, term.Term.lower, lower_quoteTarget, bind_tc_ok]
    have outputScope : sourceScoped (parameters.val + 1) packet.source.body := by
      rw [quoted]
      exact (quoteTarget_scoped _ _).mpr outputEncoding.inScope
    have sourceArity : packet.source.arity.val = parameters.val + 1 := by
      rw [quoted]; exact arity
    exact value_checked packet.source packet.term (indexed.substitute σ.lift)
      outputRun outputScope sourceArity arity outputEncoding body constructed
  | first =>
    rw [record.substitute_expression, bind_success] at returned
    obtain ⟨arity, added, returned⟩ := returned
    obtain ⟨output, constructed, returned⟩ := bind_success_no_error _ _ _ (by
      intro error; simp) returned
    cases returned
    have sum := UScalar.add_equiv parameters 1#usize
    rw [added] at sum
    have context : arity.val = parameters.val + 1 := by simpa using sum.2.1
    exact Eq.mp (congrArg (fun n => Checked body (@Entry.first n)) context)
      (first_checked arity body constructed)
  | last =>
    rw [record.substitute_expression, bind_success] at returned
    obtain ⟨arity, added, returned⟩ := returned
    obtain ⟨output, constructed, returned⟩ := bind_success_no_error _ _ _ (by
      intro error; simp) returned
    cases returned
    have sum := UScalar.add_equiv parameters 1#usize
    rw [added] at sum
    have context : arity.val = parameters.val + 1 := by simpa using sum.2.1
    exact Eq.mp (congrArg (fun n => Checked body (@Entry.last n)) context)
      (last_checked arity body constructed)
  | @branch condition yes no c y n ec ey en ihc ihy ihn =>
    rw [record.substitute_expression] at returned
    obtain ⟨cb, crun, returned⟩ := bind_success_no_error _ _ _ (by
      intro error
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]) returned
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at returned
    obtain ⟨yb, yrun, returned⟩ := bind_success_no_error _ _ _ (by
      intro error
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]) returned
    simp only [bind_tc_ok] at returned
    obtain ⟨nb, nrun, returned⟩ := bind_success_no_error _ _ _ (by
      intro error
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]) returned
    simp only [bind_tc_ok] at returned
    obtain ⟨output, constructed, returned⟩ := bind_success_no_error _ _ _ (by
      intro error; simp) returned
    cases returned
    exact branch_checked cb yb nb _ _ _ (ihc cb crun) (ihy yb yrun) (ihn nb nrun) body constructed

theorem substitute_steps_iff (program : record.Program) (original : assignment.Declaration)
    (view : declaration_quoted_assignment program.assignment = ok original)
    (parameters : Usize) (replacements : Slice term.Term) (output : record.Program) :
    substitute_record program parameters replacements = ok (.Ok output) ↔
      ∃ assignment size body,
        substitute_assignment original parameters replacements = ok (.Ok assignment) ∧
        record.measure_substitution program.body.expression parameters replacements = ok (.Ok size) ∧
        record.substitute_expression program.body.expression parameters replacements = ok (.Ok body) ∧
        admit_record assignment body = ok (.Ok output) := by
  have declaration : assignment.Quotation.declaration program.assignment = ok original := view
  constructor
  · intro returned
    simp only [substitute_record, record.Program.substitute, declaration, bind_tc_ok] at returned
    obtain ⟨assignment, substituted, returned⟩ := bind_success_no_error _ _ _ (by
      intro error; simp) returned
    obtain ⟨size, measured, returned⟩ := bind_success_no_error _ _ _ (by
      intro error
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]) returned
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at returned
    obtain ⟨body, constructed, returned⟩ := bind_success_no_error _ _ _ (by
      intro error
      simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]) returned
    simp only [bind_tc_ok] at returned
    obtain ⟨result, admitted, returned⟩ := bind_success_no_error _ _ _ (by
      intro error; simp) returned
    cases returned
    exact ⟨assignment, size, body, substituted, measured, constructed, admitted⟩
  · rintro ⟨assignment, size, body, substituted, measured, constructed, admitted⟩
    change vav_core.assignment.Declaration.substitute original parameters replacements = _ at substituted
    change record.Program.new assignment body = _ at admitted
    simp only [substitute_record, record.Program.substitute, declaration, substituted,
      measured, constructed, admitted, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]

theorem substitute_checked (program : record.Program) (original : assignment.Declaration)
    (view : declaration_quoted_assignment program.assignment = ok original)
    (condition : Indexed.Term (original.«parameters».val + 1))
    (conditionEncoding : Indexed.Encodes original.condition.term.body condition)
    (entry : Entry (original.«parameters».val + 1))
    (bodyEncoding : RecordSource.Encodes _ program.body.expression entry)
    (parameters : Usize) (σ : Substitution original.«parameters».val parameters.val)
    (replacements : Slice term.Term) (entries : Replacements σ replacements)
    (output : record.Program)
    (returned : substitute_record program parameters replacements = ok (.Ok output)) :
    ∃ scope declaration,
      declaration_quoted_assignment output.assignment = ok declaration ∧
      AssignmentRealization.Realizes output.assignment.condition.source.body scope declaration ∧
      declaration.«parameters» = parameters ∧ declaration.lengths = original.lengths ∧
      Checked output.body (entry.reindex σ.lift) ∧
      substitute_assignment original parameters replacements = ok (.Ok output.assignment) := by
  obtain ⟨assignment, size, body, substituted, _, constructed, admitted⟩ :=
    (substitute_steps_iff program original view parameters replacements output).mp returned
  obtain ⟨_, rfl⟩ := (RecordBinding.admit_iff assignment body output).mp admitted
  obtain ⟨scope, declaration, outputView, realized, parameterCount, lengths, _⟩ :=
    assignment_realizes original condition conditionEncoding parameters σ replacements entries
      assignment substituted
  exact ⟨scope, declaration, outputView, realized, parameterCount, lengths,
    expression_checked bodyEncoding parameters σ replacements entries body constructed, substituted⟩

end Vav.RecordAdmission

/-- info: 'Vav.RecordAdmission.size_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordAdmission.size_sound

/-- info: 'Vav.RecordAdmission.bounded_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordAdmission.bounded_checked

/-- info: 'Vav.RecordAdmission.first_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordAdmission.first_checked

/-- info: 'Vav.RecordAdmission.last_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordAdmission.last_checked

/-- info: 'Vav.RecordAdmission.value_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordAdmission.value_checked

/-- info: 'Vav.RecordAdmission.branch_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordAdmission.branch_checked

/-- info: 'Vav.RecordAdmission.expression_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordAdmission.expression_checked

/-- info: 'Vav.RecordAdmission.substitute_steps_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordAdmission.substitute_steps_iff

/-- info: 'Vav.RecordAdmission.substitute_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordAdmission.substitute_checked
