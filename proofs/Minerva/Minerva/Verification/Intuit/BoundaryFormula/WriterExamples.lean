import Minerva.Verification.Intuit.BoundaryFormula.Writer
import Minerva.Verification.Intuit.BoundaryFormula.Sources

/-! Concrete public-root controls retain stored implications, disabled pairs and caller tails. -/

namespace Minerva.Verification.Intuit.BoundaryFormula.WriterExamples

open Aeneas Aeneas.Std Result intuit
open MinervaOrder.Intuitionistic.Finite

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

private def empty {α : Type} : Slice α := ⟨[], by simp⟩

private def nodes : Slice formula.Node :=
  ⟨[.Bottom, .Imp 0#usize 0#usize, .Imp 0#usize 0#usize, .Top], by scalar_tac⟩

private def frame : frame.Frame :=
  ⟨2#usize, ⟨[true, false, false, true], by scalar_tac⟩⟩

private def rows : rows.Rows :=
  ⟨⟨[⟨1#usize, false⟩, ⟨2#usize, false⟩], by scalar_tac⟩,
    ⟨[some 0#usize, some 1#usize], by scalar_tac⟩⟩

private def subject : frontier.FrontierQuery :=
  ⟨⟨⟨rows, frame⟩, 0#usize, empty⟩,
    ⟨⟨frame, 0#usize, empty⟩, ⟨0#usize, nodes⟩, 0#usize, 8#usize⟩⟩

private theorem rows_valid : Intuit.Rows.Valid rows := by
  refine ⟨?_, rfl, ?_⟩
  · intro index inside
    change index < 2 at inside
    interval_cases index <;> simp [Intuit.Rows.PrefixAt, Intuit.Rows.boundary, Intuit.Rows.header, rows]
  · intro index inside
    change index < 2 at inside
    interval_cases index <;> simp [Intuit.Rows.TargetAt, rows]

private theorem frame_valid : Intuit.Frame.Valid frame := by
  refine ⟨rfl, ?_⟩
  intro source inside
  change source < 2 at inside
  interval_cases source
  all_goals refine ⟨rfl, ?_⟩
  all_goals
    intro via viaInside target targetInside
    change via < 2 at viaInside
    change target < 2 at targetInside
    interval_cases via <;> interval_cases target <;> simp [Intuit.Frame.TransitiveAt, Intuit.Frame.access, frame]

private theorem observation_valid : Intuit.Presentation.Valid subject.observation := by
  refine ⟨rows_valid, ⟨rfl, rfl, rfl, rfl, ?_⟩, frame_valid, rfl, ?_⟩
  · intro source target
    fin_cases source <;> fin_cases target <;> decide
  · intro source sourceInside target targetInside atom atomInside
    change atom < 0 at atomInside
    omega

private theorem checked : Intuit.Frontier.Query.Valid subject := by
  refine ⟨observation_valid, ⟨⟨rfl, ?_, by decide, by decide⟩, rfl⟩, rfl⟩
  intro index
  fin_cases index <;> simp [Intuit.Formula.NodeValid, subject, nodes]

private def limits (work : Std.Usize) : error.Limits :=
  ⟨2#usize, 4#usize, 122#usize, 122#usize, work⟩

private def layout : dense.boundary.BoundaryLayout :=
  ⟨4#usize, 2#usize, 2#usize, 0#usize, 122#usize, 128#usize⟩

private def storage : Slice formula.Node :=
  ⟨List.replicate 122 .Top ++ [.Atom 7#usize, .Bottom], by simp; scalar_tac⟩

private def shortStorage : Slice formula.Node :=
  ⟨List.replicate 121 (.Atom 7#usize), by simp; scalar_tac⟩

private theorem ready (work : Std.Usize) (enough : 6 ≤ work.val) :
    Admission.Ready subject none (limits work) := by
  simp [Admission.Ready, Intuit.Dense.Reconstruct.inputFailure, subject, rows, frame, nodes,
    empty, limits, nodeCount, writerWork, recordValues, presentIndices,
    Intuit.Dense.assignmentBits, Intuit.Dense.implications, Intuit.Dense.pendingWorlds,
    Intuit.Dense.isImplication, Intuit.Dense.isPending, Dimensions.Fits, Dimensions.plan]
  scalar_tac

private theorem layout_run (work : Std.Usize) (enough : 6 ≤ work.val) :
    dense.boundary.layout subject none (limits work) = ok (.Ok layout) := by
  obtain ⟨actual, run⟩ := (Admission.layout_accept_iff subject none (limits work)).mpr (ready work enough)
  obtain ⟨atomsEq, implicationsEq, pendingEq, recordsEq, nodesEq, workEq, _⟩ :=
    Admission.returned subject none (limits work) actual run
  have a : actual.atoms = layout.atoms := UScalar.eq_of_val_eq atomsEq
  have i : actual.implications = layout.implications := UScalar.eq_of_val_eq implicationsEq
  have p : actual.pending_worlds = layout.pending_worlds := UScalar.eq_of_val_eq pendingEq
  have r : actual.records = layout.records := UScalar.eq_of_val_eq recordsEq
  have n : actual.nodes = layout.nodes := UScalar.eq_of_val_eq nodesEq
  have w : actual.work = layout.work := UScalar.eq_of_val_eq workEq
  have same : actual = layout := by cases actual; cases a; cases i; cases p; cases r; cases n; cases w; rfl
  exact same ▸ run

/-- Sizing succeeds at its exact allowance while retaining both unused, shared implications. -/
theorem shared_unused_layout :
    intuit_boundary_layout_extraction_root subject (limits 6#usize) = ok (.Ok layout) ∧
      layout.atoms.val = 4 ∧ layout.implications.val = 2 ∧ layout.pending_worlds.val = 2 ∧
      layout.records.val = 0 ∧ layout.nodes.val = 122 ∧ layout.work.val = 128 := by
  exact ⟨layout_run 6#usize (by decide), rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Capacity is checked before full writer work, and refusal retains every caller cell. -/
theorem short_storage_before_work (claim : dense.universal.DenseClaim) :
    intuit_boundary_formula_extraction_root subject claim shortStorage (limits 6#usize) =
      ok (.Err (.Storage 122#usize 121#usize), shortStorage) := by
  change dense.boundary.write_formula subject none claim shortStorage (limits 6#usize) = _
  rw [dense.boundary.write_formula, layout_run 6#usize (by decide)]
  simp [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, layout, shortStorage]
  rfl

/-- With enough storage, one unit below reported work refuses before writing. -/
theorem short_work_retains_storage (claim : dense.universal.DenseClaim) :
    intuit_boundary_formula_extraction_root subject claim storage (limits 127#usize) =
      ok (.Err (.Budget .Work), storage) := by
  change dense.boundary.write_formula subject none claim storage (limits 127#usize) = _
  rw [dense.boundary.write_formula, layout_run 127#usize (by decide)]
  simp [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from, layout, storage, limits, error.bound]

private def dims : dense.boundary.Dims :=
  ⟨2#usize, 0#usize, 4#usize, 2#usize, 0#usize, 0#usize,
    9#usize, 74#usize, 90#usize, 114#usize, 6#usize, 114#usize⟩

private theorem dimensions_run :
    dense.boundary.dimensions 2#usize 0#usize 4#usize 2#usize 0#usize 0#usize = ok (.Ok dims) := by
  obtain ⟨result, run, outcome⟩ := Dimensions.dimensions 2#usize 0#usize 4#usize 2#usize 0#usize 0#usize
  cases result with
  | Err refusal =>
    exfalso
    apply outcome.2
    simp [Dimensions.Fits, Dimensions.plan]
    scalar_tac
  | Ok actual =>
    have same : actual = dims := by
      rcases actual with ⟨w, a, n, i, s, r, c, nonlocal, edge, member, slot, final⟩
      rcases outcome.1 with ⟨hw, ha, hn, hi, hs, hr, hc, hnonlocal, hedge, hmember, hslot, hfinal⟩
      cases hw; cases ha; cases hn; cases hi; cases hs; cases hr
      have cEq : c = 9#usize := UScalar.eq_of_val_eq hc
      have nonlocalEq : nonlocal = 74#usize := UScalar.eq_of_val_eq hnonlocal
      have edgeEq : edge = 90#usize := UScalar.eq_of_val_eq hedge
      have memberEq : member = 114#usize := UScalar.eq_of_val_eq hmember
      have slotEq : slot = 6#usize := UScalar.eq_of_val_eq hslot
      have finalEq : final = 114#usize := UScalar.eq_of_val_eq hfinal
      cases cEq; cases nonlocalEq; cases edgeEq; cases memberEq; cases slotEq; cases finalEq
      rfl
    exact same ▸ run

private theorem plain_result (claim : dense.universal.DenseClaim) :
    ∃ result after,
      intuit_boundary_formula_extraction_root subject claim storage (limits 128#usize) = ok (.Ok result, after) ∧
      Written subject checked claim none [] storage after result ∧ result.layout = layout := by
  have shape : Shape subject checked [] dims := by constructor <;> rfl
  obtain ⟨after, writeRun, filled⟩ := Writer.write_plain checked claim storage dims shape
    (by change 122 ≤ storage.val.length; simp [storage]) (by change 122 ≤ Usize.max; scalar_tac)
  obtain ⟨outNodes, prefixRun, _⟩ := Intuit.Dense.Access.slice_prefix after layout.nodes
    (by rw [filled.length]; change 122 ≤ storage.val.length; simp [storage])
  let result : dense.boundary.BoundaryFormula := ⟨subject, claim, layout, ⟨layout.atoms, outNodes⟩⟩
  have run : intuit_boundary_formula_extraction_root subject claim storage (limits 128#usize) =
      ok (.Ok result, after) := by
    change dense.boundary.write_formula subject none claim storage (limits 128#usize) = _
    rw [dense.boundary.write_formula, layout_run 128#usize (by decide)]
    have room : ¬Slice.len storage < layout.nodes := by decide
    have work : ¬layout.work > (limits 128#usize).work := by decide
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, room, ite_false,
      error.bound, work, frontier.FrontierQuery.impl.query, query.Query.impl.formula,
      frontier.FrontierQuery.impl.observation, presentation.Presentation.impl.reachability,
      reachability.Reachability.impl.rows, rows.Rows.worlds, formula.Formula.impl.atoms,
      formula.Formula.impl.nodes, dense.boundary.slots]
    have worldEq : Slice.len subject.observation.reachability.rows.prefixes = 2#usize := UScalar.eq_of_val_eq rfl
    have nodesEq : Slice.len subject.query.formula.nodes = 4#usize := UScalar.eq_of_val_eq rfl
    rw [worldEq, nodesEq]
    change (do
      let r3 ← dense.boundary.dimensions 2#usize 0#usize 4#usize 2#usize 0#usize 0#usize
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf2 with
      | .Continue val1 => do
        let storage1 ← dense.boundary.write subject claim none storage val1
        let selected ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice formula.Node) storage1 { «end» := layout.nodes }
        ok (core.result.Result.Ok (⟨subject, claim, layout, ⟨layout.atoms, selected⟩⟩ : dense.boundary.BoundaryFormula), storage1)
      | .Break residual => do
        let refusal ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual dense.boundary.BoundaryFormula (core.convert.FromSame error.Refusal) residual
        ok (refusal, storage)) = _
    rw [dimensions_run]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, writeRun, prefixRun]
    rfl
  exact ⟨result, after, run, (Writer.plain_returned checked claim storage after (limits 128#usize) result run).2, rfl⟩

private theorem decode_injective : Function.Injective decode := by
  intro left right same
  cases left <;> cases right <;> simp only [decode, Gate.atom.injEq, Gate.and.injEq,
    Gate.or.injEq, Gate.imp.injEq] at same
  all_goals try contradiction
  all_goals try rfl
  all_goals first
    | exact congrArg formula.Node.Atom (UScalar.eq_of_val_eq same)
    | exact congrArg₂ formula.Node.And (UScalar.eq_of_val_eq same.1) (UScalar.eq_of_val_eq same.2)
    | exact congrArg₂ formula.Node.Or (UScalar.eq_of_val_eq same.1) (UScalar.eq_of_val_eq same.2)
    | exact congrArg₂ formula.Node.Imp (UScalar.eq_of_val_eq same.1) (UScalar.eq_of_val_eq same.2)

private theorem native_cell {Q : frontier.FrontierQuery} {validQ : Intuit.Frontier.Query.Valid Q}
    {claim : dense.universal.DenseClaim} {records : Records} {listed : List (Profile Q validQ)}
    {before after : Slice formula.Node} {result : dense.boundary.BoundaryFormula}
    (written : Written Q validQ claim records listed before after result)
    (index : Nat) (expected : formula.Node)
    (cell : (circuit Q validQ claim listed).getD index .bot = decode expected) :
    result.formula.nodes.val.getD index .Bottom = expected := by
  apply decode_injective
  have mapped := congrArg (fun values => values.getD index .bot) written.circuitEq
  have lifted : decode (result.formula.nodes.val.getD index .Bottom) =
      (result.formula.nodes.val.map decode).getD index .bot := by
    simpa only [decode] using (List.getD_map result.formula.nodes.val .Bottom (n := index) decode).symm
  exact lifted.trans (mapped.trans cell)

private theorem nonlocal_cell (claim : dense.universal.DenseClaim) (ordinal : Fin 2) :
    (circuit subject checked claim []).getD (74 + ordinal.val * 8) .bot =
      .and (28 + ordinal.val * 18) 10 := by
  let node : Fin subject.query.formula.nodes.val.length := ⟨ordinal.val + 1, by change ordinal.val + 1 < 4; omega⟩
  have raw : subject.query.formula.nodes.val.getD node.val .Bottom = .Imp 0#usize 0#usize := by
    fin_cases ordinal <;> rfl
  obtain ⟨i, position, antecedent, _, numbered⟩ := raw_implication checked node 0#usize 0#usize raw
  have ordinalEq : ((Code subject checked).impEquiv i).val = ordinal.val := by
    fin_cases ordinal <;> simpa [subject, nodes, node, Intuit.Dense.isImplication] using numbered
  let w : Fin subject.observation.reachability.frame.worlds.val := ⟨0, by decide⟩
  let u := finProdFinEquiv ((Code subject checked).impEquiv i, w)
  have number : u.val = ordinal.val * 2 := by
    change 0 + 2 * ((Code subject checked).impEquiv i).val = _
    rw [ordinalEq]
    omega
  have gateAt := circuit_at checked claim [] (.inr (.inr (.inl (u, (0 : Fin 4)))))
  have address : BoundaryCircuit.nonlocalBase subject.observation.reachability.frame.worlds.val
      subject.query.formula.nodes.val.length (Code subject checked).impCount u = 74 + ordinal.val * 8 := by
    simp only [BoundaryCircuit.nonlocalBase, number]
    change 74 + ordinal.val * 2 * 4 = _
    omega
  rw [BoundaryCircuit.pos_nonlocal, address] at gateAt
  simp only [Fin.val_zero, Nat.add_zero] at gateAt
  rw [gateAt]
  simp only [BoundaryCircuit.gate, BoundaryCircuit.nonlocalGate, u, Equiv.symm_apply_apply,
    position, BoundaryCircuit.valuePos, BoundaryCircuit.reconBase, node, w, antecedent,
    Fin.val_zero, ite_true]
  congr 1
  change 2 + (ordinal.val + 1) * 2 * 9 + 8 = 28 + ordinal.val * 18
  omega

private theorem disabled_cell (claim : dense.universal.DenseClaim) (ordinal : Fin 2) (slot : Fin 3) :
    (circuit subject checked claim []).getD (96 + ordinal.val * 3 + slot.val) .bot =
      if slot.val = 0 then .bot else if slot.val = 1 then .bot
      else .or (95 + ordinal.val * 3) (97 + ordinal.val * 3) := by
  let node : Fin subject.query.formula.nodes.val.length := ⟨ordinal.val + 1, by change ordinal.val + 1 < 4; omega⟩
  have raw : subject.query.formula.nodes.val.getD node.val .Bottom = .Imp 0#usize 0#usize := by
    fin_cases ordinal <;> rfl
  obtain ⟨i, position, _, _, numbered⟩ := raw_implication checked node 0#usize 0#usize raw
  have ordinalEq : ((Code subject checked).impEquiv i).val = ordinal.val := by
    fin_cases ordinal <;> simpa [subject, nodes, node, Intuit.Dense.isImplication] using numbered
  let w : Fin subject.observation.reachability.frame.worlds.val := ⟨0, by decide⟩
  let f : Fin subject.observation.reachability.frame.worlds.val := ⟨1, by decide⟩
  let e := finProdFinEquiv (finProdFinEquiv (w, f), (Code subject checked).impEquiv i)
  have number : e.val = 2 + ordinal.val := by
    change ((Code subject checked).impEquiv i).val + 2 * (1 + 2 * 0) = _
    rw [ordinalEq]
    omega
  have access : (Intuit.Frame.semantic subject.observation.reachability.frame checked.observation.model.1).access w f = false := rfl
  have gateAt := circuit_at checked claim [] (.inr (.inr (.inr (.inl (e, slot)))))
  have address : BoundaryCircuit.edgeBase subject.observation.reachability.frame.worlds.val
      subject.query.formula.nodes.val.length (Code subject checked).impCount e = 96 + ordinal.val * 3 := by
    simp only [BoundaryCircuit.edgeBase, number]
    change 90 + (2 + ordinal.val) * 3 = _
    omega
  have previous : BoundaryCircuit.prevEdge subject.observation.reachability.frame.worlds.val
      subject.query.formula.nodes.val.length (Code subject checked).impCount e.val = 95 + ordinal.val * 3 := by
    rw [BoundaryCircuit.prevEdge, number]
    have positive : ¬2 + ordinal.val = 0 := by omega
    rw [if_neg positive]
    change 90 + (2 + ordinal.val - 1) * 3 + 2 = _
    omega
  rw [BoundaryCircuit.pos_edge, address] at gateAt
  rw [gateAt]
  simp only [BoundaryCircuit.gate, BoundaryCircuit.edgeGate, e, Equiv.symm_apply_apply,
    access, Bool.false_eq_true, ite_false]
  rw [previous, address]
  have next : 96 + ordinal.val * 3 + 1 = 97 + ordinal.val * 3 := by omega
  rw [next]

private def selector : dense.universal.DenseClaim → formula.Node
  | .Forced => .And 114#usize 116#usize
  | .NotForced => .And 115#usize 116#usize

private theorem final_cell (claim : dense.universal.DenseClaim) (slot : Fin 8) :
    (circuit subject checked claim []).getD (114 + slot.val) .bot =
      decode ([.Imp 64#usize 0#usize, .Imp 114#usize 0#usize, .Imp 89#usize 0#usize,
        .Imp 113#usize 0#usize, .Imp 0#usize 0#usize, selector claim,
        .And 117#usize 118#usize, .And 119#usize 120#usize].getD slot.val .Bottom) := by
  have gateAt := circuit_at checked claim [] (.inr (.inr (.inr (.inr (.inr slot)))))
  simp only [BoundaryCircuit.pos_final, BoundaryCircuit.finalBase] at gateAt
  change (circuit subject checked claim []).getD (114 + slot.val) .bot = _ at gateAt
  rw [gateAt]
  fin_cases slot <;> cases claim <;> rfl

/-- Both stored implications reach the output; disabled pairs still emit their disjunction links. -/
theorem shared_unused_output (claim : dense.universal.DenseClaim) :
    ∃ result after,
      intuit_boundary_formula_extraction_root subject claim storage (limits 128#usize) = ok (.Ok result, after) ∧
      result.subject = subject ∧ result.claim = claim ∧ result.layout = layout ∧
      result.formula.nodes.val = after.val.take 122 ∧
      result.formula.nodes.val.getD 74 .Bottom = .And 28#usize 10#usize ∧
      result.formula.nodes.val.getD 82 .Bottom = .And 46#usize 10#usize ∧
      result.formula.nodes.val.getD 96 .Bottom = .Bottom ∧
      result.formula.nodes.val.getD 97 .Bottom = .Bottom ∧
      result.formula.nodes.val.getD 98 .Bottom = .Or 95#usize 97#usize ∧
      result.formula.nodes.val.getD 99 .Bottom = .Bottom ∧
      result.formula.nodes.val.getD 100 .Bottom = .Bottom ∧
      result.formula.nodes.val.getD 101 .Bottom = .Or 98#usize 100#usize ∧
      result.formula.nodes.val.getD 119 .Bottom = selector claim ∧
      result.formula.nodes.val.getD 121 .Bottom = .And 119#usize 120#usize ∧
      after.val.getD 122 .Bottom = .Atom 7#usize ∧ after.val.getD 123 .Bottom = .Bottom := by
  obtain ⟨result, after, run, written, layoutEq⟩ := plain_result claim
  have countEq : result.layout.nodes.val = 122 := written.countEq
  refine ⟨result, after, run, written.subjectEq, written.claimEq, layoutEq, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [countEq] using written.prefixEq
  · exact native_cell written 74 _ (nonlocal_cell claim 0)
  · exact native_cell written 82 _ (nonlocal_cell claim 1)
  · exact native_cell written 96 _ (disabled_cell claim 0 0)
  · exact native_cell written 97 _ (disabled_cell claim 0 1)
  · exact native_cell written 98 _ (disabled_cell claim 0 2)
  · exact native_cell written 99 _ (disabled_cell claim 1 0)
  · exact native_cell written 100 _ (disabled_cell claim 1 1)
  · exact native_cell written 101 _ (disabled_cell claim 1 2)
  · exact native_cell written 119 _ (final_cell claim 5)
  · exact native_cell written 121 _ (final_cell claim 7)
  · exact (written.tailEq 122 (by rw [countEq])).trans rfl
  · exact (written.tailEq 123 (by rw [countEq]; decide)).trans rfl

private def wideNodes : Slice formula.Node :=
  ⟨[.Bottom] ++ List.replicate 32 (.Imp 0#usize 0#usize) ++ [.Top], by simp; scalar_tac⟩

private def wideSubject : frontier.FrontierQuery :=
  { subject with query := { subject.query with formula := ⟨0#usize, wideNodes⟩, cells := 68#usize } }

private def wideLimits : error.Limits := ⟨2#usize, 64#usize, 1262#usize, 1262#usize, 36#usize⟩

private def wideLayout : dense.boundary.BoundaryLayout :=
  ⟨64#usize, 32#usize, 2#usize, 0#usize, 1262#usize, 1298#usize⟩

private theorem wide_ready (work : Std.Usize) (enough : 36 ≤ work.val) :
    Admission.Ready wideSubject none { wideLimits with work } := by
  simp [Admission.Ready, Intuit.Dense.Reconstruct.inputFailure, wideSubject, wideNodes,
    subject, rows, frame, nodes, empty, wideLimits, nodeCount, writerWork, recordValues,
    presentIndices, Intuit.Dense.assignmentBits, Intuit.Dense.implications,
    Intuit.Dense.pendingWorlds, Intuit.Dense.isImplication, Intuit.Dense.isPending,
    Dimensions.Fits, Dimensions.plan]
  scalar_tac

/-- Plain layout requires the width, although its assignment count cannot fit either supported usize. -/
theorem plain_layout_without_assignment_count :
    intuit_boundary_layout_extraction_root wideSubject wideLimits = ok (.Ok wideLayout) ∧
      Intuit.Dense.assignmentBits wideSubject = 64 ∧
      Usize.max < 2 ^ Intuit.Dense.assignmentBits wideSubject := by
  obtain ⟨actual, run⟩ := (Admission.layout_accept_iff wideSubject none wideLimits).mpr (wide_ready 36#usize (by decide))
  obtain ⟨atomsEq, implicationsEq, pendingEq, recordsEq, nodesEq, workEq, _⟩ :=
    Admission.returned wideSubject none wideLimits actual run
  have a : actual.atoms = wideLayout.atoms := UScalar.eq_of_val_eq atomsEq
  have i : actual.implications = wideLayout.implications := UScalar.eq_of_val_eq implicationsEq
  have p : actual.pending_worlds = wideLayout.pending_worlds := UScalar.eq_of_val_eq pendingEq
  have r : actual.records = wideLayout.records := UScalar.eq_of_val_eq recordsEq
  have n : actual.nodes = wideLayout.nodes := UScalar.eq_of_val_eq nodesEq
  have w : actual.work = wideLayout.work := UScalar.eq_of_val_eq workEq
  have same : actual = wideLayout := by cases actual; cases a; cases i; cases p; cases r; cases n; cases w; rfl
  refine ⟨same ▸ run, rfl, ?_⟩
  change Usize.max < 2 ^ 64
  rcases Usize.bounds_eq with narrow | wide
  · rw [narrow]
    simp only [U32.max, U32.numBits]
    decide
  · rw [wide]
    simp only [U64.max, U64.numBits]
    decide

private theorem wide_checked : Intuit.Frontier.Query.Valid wideSubject := by
  refine ⟨observation_valid, ⟨⟨rfl, ?_, by decide, by decide⟩, rfl⟩, rfl⟩
  intro index
  fin_cases index <;> simp [Intuit.Formula.NodeValid, wideSubject, wideNodes]

private def wideStorage : Slice formula.Node :=
  ⟨List.replicate 1262 .Top ++ [.Atom 7#usize, .Bottom], by simp; scalar_tac⟩

/-- The plain formula writer also returns normally when the dense assignment count is unrepresentable. -/
theorem plain_formula_without_assignment_count (claim : dense.universal.DenseClaim) :
    ∃ result after,
      intuit_boundary_formula_extraction_root wideSubject claim wideStorage
        { wideLimits with work := 1298#usize } = ok (.Ok result, after) ∧
      result.subject = wideSubject ∧ result.claim = claim ∧ result.formula.atoms.val = 64 ∧
      result.layout.nodes.val = 1262 ∧ result.layout.work.val = 1298 ∧
      Usize.max < 2 ^ result.formula.atoms.val ∧
      after.val.getD 1262 .Bottom = .Atom 7#usize ∧ after.val.getD 1263 .Bottom = .Bottom := by
  have admitted : Writer.Ready wideSubject none wideStorage { wideLimits with work := 1298#usize } := by
    refine ⟨wide_ready 1298#usize (by decide), ?_, ?_⟩
    · change 1262 ≤ wideStorage.val.length
      simp [wideStorage]
    · change 1298 ≤ 1298
      rfl
  obtain ⟨result, after, run⟩ := (Writer.plain_accept_iff wide_checked claim wideStorage
    { wideLimits with work := 1298#usize }).mpr admitted
  obtain ⟨_, written⟩ := Writer.plain_returned wide_checked claim wideStorage after
    { wideLimits with work := 1298#usize } result run
  have atomsEq : result.formula.atoms.val = 64 := written.atomsEq
  have countEq : result.layout.nodes.val = 1262 := written.countEq
  have workEq : result.layout.work.val = 1298 := written.workEq
  refine ⟨result, after, run, written.subjectEq, written.claimEq, atomsEq, countEq, workEq, ?_, ?_, ?_⟩
  · rw [atomsEq]
    exact plain_layout_without_assignment_count.2.2
  · exact (written.tailEq 1262 (by rw [countEq])).trans rfl
  · exact (written.tailEq 1263 (by rw [countEq]; decide)).trans rfl

private def sourceRows : rows.Rows :=
  ⟨⟨[⟨0#usize, false⟩], by scalar_tac⟩, empty⟩

private def sourceFrame : frame.Frame :=
  ⟨1#usize, ⟨[true], by scalar_tac⟩⟩

private def sourceSubject : frontier.FrontierQuery :=
  ⟨⟨⟨sourceRows, sourceFrame⟩, 0#usize, empty⟩,
    ⟨⟨sourceFrame, 0#usize, empty⟩,
      ⟨0#usize, ⟨[.Top, .Imp 0#usize 0#usize], by scalar_tac⟩⟩, 0#usize, 2#usize⟩⟩

private def sourceLayout : dense.DenseLayout :=
  ⟨sourceSubject, 1#usize, 1#usize, 1#usize, 1#usize, 2#usize, 2#usize, 5#usize⟩

private theorem source_checked : Intuit.Frontier.Query.Valid sourceSubject := by
  have recorded : Intuit.Rows.Valid sourceRows := by
    refine ⟨?_, rfl, ?_⟩
    · intro i inside
      change i < 1 at inside
      have same : i = 0 := by omega
      subst i
      simp [Intuit.Rows.PrefixAt, Intuit.Rows.boundary, Intuit.Rows.header, sourceRows, empty]
    · intro i inside
      change i < 0 at inside
      omega
  have reflexive : Intuit.Frame.Valid sourceFrame := by
    refine ⟨rfl, ?_⟩
    intro source inside
    change source < 1 at inside
    have same : source = 0 := by omega
    subst source
    refine ⟨rfl, ?_⟩
    intro via viaInside target targetInside
    change via < 1 at viaInside
    change target < 1 at targetInside
    have v : via = 0 := by omega
    have t : target = 0 := by omega
    subst via target
    simp [Intuit.Frame.TransitiveAt, Intuit.Frame.access, sourceFrame]
  have observation : Intuit.Presentation.Valid sourceSubject.observation := by
    refine ⟨recorded, ⟨rfl, rfl, rfl, rfl, ?_⟩, reflexive, rfl, ?_⟩
    · intro source target
      fin_cases source; fin_cases target
      rw [Reachability.stage_refl]
      rfl
    · intro source sourceInside target targetInside atom impossible
      change atom < 0 at impossible
      omega
  refine ⟨observation, ⟨⟨rfl, ?_, by decide, by decide⟩, rfl⟩, rfl⟩
  intro i
  fin_cases i <;> simp [Intuit.Formula.NodeValid, sourceSubject]

private def sourceBasis : Intuit.Dense.Exclusions.Basis sourceLayout :=
  ⟨source_checked, by constructor <;> rfl⟩

private def sourceInput : Slice (Option dense.certificate.DenseExclusion) :=
  ⟨[none, none, none], by scalar_tac⟩

private def sourceScratch : Slice Bool := ⟨[false, true, false], by scalar_tac⟩

private def sourceLimits : error.Limits := ⟨1#usize, 0#usize, 2#usize, 8#usize, 256#usize⟩

private theorem source_lawful : Signature.Local sourceBasis.code (sourceBasis.key ⟨0, by decide⟩) := by
  apply (Signature.local_iff_implications _ _).mpr
  intro reason _ holds
  cases reason with
  | inl earlier =>
    cases earlier with
    | inl absent => nomatch absent
    | inr absent => nomatch absent
  | inr last => exact holds

private theorem source_false :
    Signature.values sourceBasis.code (sourceBasis.key ⟨0, by decide⟩) ⟨1, by decide⟩ = false := by
  change Intuit.Dense.Decode.programValues 0 sourceBasis.code ⟨1, by decide⟩ = false
  rfl

-- This finite producer control uses settled realization to rule out the impossible zero bit.
private theorem source_present (receipt : dense.saturation.DenseSaturation)
    (meaning : Intuit.Dense.Saturation.ReceiptMeaning sourceBasis receipt) :
    ∃ entry, receipt.exclusions.val.getD 0 none = some entry := by
  have absent := Intuit.Dense.Saturation.receipt_realizable sourceBasis receipt meaning ⟨0, by decide⟩ source_lawful
  have notAbsent : receipt.exclusions.val.getD 0 none ≠ none := by
    intro missing
    obtain ⟨n, _, F, M, w, same⟩ := absent.mp missing
    have forced : Signature.values sourceBasis.code (Signature.actual sourceBasis.code M.semantic ⟨w⟩)
        ⟨1, by decide⟩ = true := by
      apply (Signature.actual_values_iff _ _ _ _).mpr
      change M.semantic.Forces ⟨w⟩ (.imp .top .top)
      intro future extension antecedent
      trivial
    rw [same, source_false] at forced
    cases forced
  cases found : receipt.exclusions.val.getD 0 none with
  | none => exact False.elim (notAbsent found)
  | some entry => exact ⟨entry, rfl⟩

private theorem source_run :
    ∃ receipt after values,
      intuit_dense_saturate_extraction_root sourceLayout sourceInput sourceScratch sourceLimits =
        ok (.Ok receipt, after, values) ∧ receipt.layout = sourceLayout ∧
      ∃ entry, receipt.exclusions.val.getD 0 none = some entry := by
  obtain ⟨receipt, after, values, run⟩ := Intuit.Dense.Saturation.sufficient sourceBasis
    sourceInput sourceScratch sourceLimits rfl (by change 113 ≤ 256; decide)
  have meaning := (Intuit.Dense.Saturation.returned sourceBasis sourceInput after sourceScratch values sourceLimits receipt run).1
  exact ⟨receipt, after, values, run, meaning.1, source_present receipt meaning⟩

private def sourceStorage : Slice formula.Node :=
  ⟨List.replicate 35 .Top ++ [.Atom 7#usize, .Bottom], by simp; scalar_tac⟩

private def sourceWriterLimits : error.Limits := ⟨1#usize, 1#usize, 35#usize, 35#usize, 42#usize⟩

private theorem source_ready (table : Slice (Option dense.certificate.DenseExclusion))
    (length : table.val.length = 2) :
    Writer.Ready sourceSubject (some table) sourceStorage sourceWriterLimits := by
  have presentBound : (presentIndices (some table)).length ≤ 2 := by
    have bound := List.length_filter_le (fun i => (table.val.getD i none).isSome) (List.range table.val.length)
    simpa only [presentIndices, recordValues, List.length_range, length] using bound
  unfold Writer.Ready
  simp [Admission.Ready, Intuit.Dense.Reconstruct.inputFailure, sourceSubject, sourceRows,
    sourceFrame, empty, sourceWriterLimits, sourceStorage, nodeCount, writerWork, recordValues,
    length, Intuit.Dense.assignmentBits, Intuit.Dense.implications, Intuit.Dense.pendingWorlds,
    Intuit.Dense.isImplication, Intuit.Dense.isPending, Dimensions.Fits, Dimensions.plan]
  scalar_tac

private theorem source_member_seed (claim : dense.universal.DenseClaim)
    (listed : List (Profile sourceSubject source_checked)) (positive : 0 < listed.length) :
    (circuit sourceSubject source_checked claim listed).getD 19 .bot = .top := by
  let u : Fin (sourceSubject.observation.reachability.frame.worlds.val * listed.length) :=
    ⟨0, by change 0 < 1 * listed.length; omega⟩
  have gateAt := circuit_at source_checked claim listed
    (.inr (.inr (.inr (.inr (.inl (u, .inl (.inl (0 : Fin 1))))))))
  rw [BoundaryCircuit.pos_member] at gateAt
  change (circuit sourceSubject source_checked claim listed).getD 19 .bot = _ at gateAt
  rw [gateAt]
  simp only [BoundaryCircuit.gate, BoundaryCircuit.memberGate]
  split
  · rfl
  · rename_i different
    apply False.elim
    apply different
    funext atom
    change Fin 0 at atom
    exact Fin.elim0 atom

/-- An actual saturation excludes slot zero, and its settled writer emits a member block while preserving the excess tail. -/
theorem saturated_source_output (claim : dense.universal.DenseClaim) :
    ∃ receipt saturated values entry result after,
      intuit_dense_saturate_extraction_root sourceLayout sourceInput sourceScratch sourceLimits =
        ok (.Ok receipt, saturated, values) ∧ receipt.layout = sourceLayout ∧
      receipt.exclusions.val.getD 0 none = some entry ∧
      intuit_boundary_settled_formula_extraction_root receipt claim sourceStorage sourceWriterLimits =
        ok (.Ok result, after) ∧ result.subject = sourceSubject ∧ result.claim = claim ∧
      0 < result.layout.records.val ∧ result.layout.nodes.val ≤ 35 ∧
      result.formula.nodes.val = after.val.take result.layout.nodes.val ∧
      result.formula.nodes.val.getD 19 .Bottom = .Top ∧
      after.val.getD 35 .Bottom = .Atom 7#usize ∧ after.val.getD 36 .Bottom = .Bottom := by
  obtain ⟨receipt, saturated, values, run, retained, entry, present⟩ := source_run
  obtain ⟨_, meaning, _, _⟩ := Sources.saturated sourceBasis sourceInput saturated sourceScratch values
    sourceLimits receipt run
  have length : receipt.exclusions.val.length = 2 := meaning.length
  let range := Sources.table_range sourceBasis receipt.exclusions meaning.length
  let listed := Sources.compile source_checked (some receipt.exclusions) range
  have indices : profileIndices source_checked listed = presentIndices (some receipt.exclusions) :=
    Sources.compile_indices ..
  have width : Intuit.Dense.signatureBits sourceSubject < Usize.numBits :=
    Intuit.Dense.Access.signature_width_bound sourceBasis.sized
  obtain ⟨result, after, actual⟩ := (Writer.some_accept_iff source_checked claim listed receipt.exclusions
    indices width sourceStorage sourceWriterLimits).mpr (source_ready receipt.exclusions length)
  have rootRun : intuit_boundary_settled_formula_extraction_root receipt claim sourceStorage sourceWriterLimits =
      ok (.Ok result, after) := by
    simpa only [intuit_boundary_settled_formula_extraction_root,
      dense.boundary.DenseSaturation.boundary_formula, dense.saturation.DenseSaturation.impl.layout,
      dense.DenseLayout.impl.subject, dense.saturation.DenseSaturation.impl.exclusions,
      bind_tc_ok, retained, sourceLayout] using actual
  have written := (Writer.some_returned source_checked claim listed receipt.exclusions indices width
    sourceStorage after sourceWriterLimits result actual).2
  have physical : 0 ∈ presentIndices (some receipt.exclusions) := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr ?_, ?_⟩
    · change 0 < receipt.exclusions.val.length
      rw [length]
      decide
    · change (receipt.exclusions.val.getD 0 none).isSome = true
      rw [present]
      rfl
  have positive : 0 < result.layout.records.val := by
    rw [written.recordsEq]
    change 0 < (Sources.compile source_checked (some receipt.exclusions) range).length
    rw [Sources.compile_length]
    cases entries : presentIndices (some receipt.exclusions) with
    | nil => rw [entries] at physical; cases physical
    | cons head tail => simp only [List.length_cons]; omega
  have count : result.layout.nodes.val ≤ 35 := by
    rw [written.countEq]
    change nodeCount sourceSubject (Sources.compile source_checked (some receipt.exclusions) range).length ≤ 35
    rw [Sources.compile_length]
    exact (source_ready receipt.exclusions length).1.2.2.2.2.2.2.2.1
  refine ⟨receipt, saturated, values, entry, result, after, run, retained, present, rootRun,
    written.subjectEq, written.claimEq, positive, count, written.prefixEq, ?_, ?_, ?_⟩
  · exact native_cell written 19 .Top (source_member_seed claim listed (by simpa only [written.recordsEq] using positive))
  · exact (written.tailEq 35 count).trans rfl
  · exact (written.tailEq 36 (by omega)).trans rfl

end Minerva.Verification.Intuit.BoundaryFormula.WriterExamples

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.WriterExamples.shared_unused_layout' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.WriterExamples.shared_unused_layout

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.WriterExamples.short_storage_before_work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.WriterExamples.short_storage_before_work

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.WriterExamples.short_work_retains_storage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.WriterExamples.short_work_retains_storage

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.WriterExamples.shared_unused_output' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.WriterExamples.shared_unused_output

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.WriterExamples.plain_layout_without_assignment_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.WriterExamples.plain_layout_without_assignment_count

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.WriterExamples.plain_formula_without_assignment_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.WriterExamples.plain_formula_without_assignment_count

/--
info: 'Minerva.Verification.Intuit.BoundaryFormula.WriterExamples.saturated_source_output' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.WriterExamples.saturated_source_output
