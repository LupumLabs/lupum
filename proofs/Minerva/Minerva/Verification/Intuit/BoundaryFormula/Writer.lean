import Minerva.Verification.Intuit.BoundaryFormula.Admission
import Minerva.Verification.Intuit.BoundaryFormula.Reconstruction
import Minerva.Verification.Intuit.BoundaryFormula.Defects
import Minerva.Verification.Intuit.BoundaryFormula.Members
import Minerva.Verification.Intuit.BoundaryFormula.Semantics

/-! Actual boundary writes preserve their compiled circuit and ordered refusals. -/

namespace Minerva.Verification.Intuit.BoundaryFormula.Writer

open Aeneas Aeneas.Std Result WP intuit
open MinervaOrder.Intuitionistic.Finite

def Ready (subject : frontier.FrontierQuery) (records : Records)
    (storage : Slice formula.Node) (limits : error.Limits) : Prop :=
  Admission.Ready subject records limits ∧
    nodeCount subject (presentIndices records).length ≤ storage.val.length ∧
    writerWork subject records ≤ limits.work.val

/-- The independent failure order is layout, output capacity, then reported work. -/
noncomputable def Refused (subject : frontier.FrontierQuery) (records : Records)
    (storage : Slice formula.Node) (limits : error.Limits) (refusal : error.Refusal) : Prop :=
  match Admission.firstFailure subject records limits with
  | some first => refusal = first
  | none => if storage.val.length < nodeCount subject (presentIndices records).length then
      ∃ required : Std.Usize,
        required.val = nodeCount subject (presentIndices records).length ∧
        refusal = .Storage required (Slice.len storage)
    else limits.work.val < writerWork subject records ∧ refusal = .Budget .Work

noncomputable def Outcome (subject : frontier.FrontierQuery)
    (checked : Intuit.Frontier.Query.Valid subject) (claim : dense.universal.DenseClaim)
    (records : Records) (listed : List (Profile subject checked))
    (storage : Slice formula.Node) (limits : error.Limits)
    (pair : core.result.Result dense.boundary.BoundaryFormula error.Refusal × Slice formula.Node) : Prop :=
  match pair.1 with
  | .Err refusal => pair.2 = storage ∧ Refused subject records storage limits refusal
  | .Ok result => Ready subject records storage limits ∧
      Written subject checked claim records listed storage pair.2 result

theorem write_plain {subject : frontier.FrontierQuery} (checked : Intuit.Frontier.Query.Valid subject)
    (claim : dense.universal.DenseClaim) (storage : Slice formula.Node) (dims : dense.boundary.Dims)
    (shape : Shape subject checked [] dims)
    (room : dims.final_base.val + 8 ≤ storage.val.length)
    (bounded : dims.final_base.val + 8 ≤ Usize.max) :
    ∃ after, dense.boundary.write subject claim none storage dims = ok after ∧
      Filled (circuit subject checked claim []) storage after 0 (dims.final_base.val + 8) := by
  have nonlocalStart : 2 ≤ dims.nonlocal_base.val := by rw [shape.nonlocal]; omega
  have edgeStart : dims.nonlocal_base.val ≤ dims.edge_base.val := by rw [shape.nonlocal, shape.edge]; omega
  have memberStart : dims.edge_base.val ≤ dims.member_base.val := by rw [shape.edge, shape.member]; omega
  have memberEnd : dims.member_base.val = dims.final_base.val := by
    rw [shape.member, shape.final, shape.records]
    simp only [List.length_nil, BoundaryCircuit.finalBase, BoundaryCircuit.memberSize, Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
  have seedRoom : 2 ≤ storage.val.length := by have := shape.reconstruction_le; omega
  have bottomCell := circuit_at checked claim [] (.inl (0 : Fin 2))
  rw [BoundaryCircuit.pos_const] at bottomCell
  have bottomEq : (circuit subject checked claim []).getD 0 .bot = .bot := by
    simpa only [BoundaryCircuit.gate, Fin.val_zero, ite_true] using bottomCell
  have topCell := circuit_at checked claim [] (.inl (1 : Fin 2))
  rw [BoundaryCircuit.pos_const] at topCell
  have topEq : (circuit subject checked claim []).getD 1 .bot = .top := by
    simpa only [BoundaryCircuit.gate, Fin.val_one, Nat.one_ne_zero, ite_false] using topCell
  obtain ⟨bottom, bottomRun, bottomFilled⟩ := (Filled.empty (circuit subject checked claim []) storage 0).update
    (by omega) 0#usize (by simp) (by omega) .Bottom bottomEq.symm
  obtain ⟨seeded, seedRun, seedFilled⟩ := bottomFilled.update (by omega) 1#usize
    (by simp) (by rw [bottomFilled.length]; omega) .Top topEq.symm
  obtain ⟨reconstructed, reconstructionRun, reconstructionFilled⟩ := Reconstruction.write checked claim []
    seeded dims shape (by rw [seedFilled.length]; exact room) bounded
  obtain ⟨nonlocalDone, nonlocalRun, nonlocalFilled⟩ := Defects.write_nonlocal subject checked claim []
    reconstructed dims shape (by rw [reconstructionFilled.length, seedFilled.length]; exact room) bounded
  obtain ⟨edgesDone, edgeRun, edgeFilled⟩ := Defects.write_edges subject checked claim [] nonlocalDone dims shape
    (by rw [nonlocalFilled.length, reconstructionFilled.length, seedFilled.length]; exact room) bounded
  obtain ⟨after, finalRun, finalFilled⟩ := Defects.write_final subject checked claim [] edgesDone dims shape
    (by rw [edgeFilled.length, nonlocalFilled.length, reconstructionFilled.length, seedFilled.length]; exact room) bounded
  refine ⟨after, ?_, ?_⟩
  · simp only [dense.boundary.write, bottomRun, seedRun, reconstructionRun, nonlocalRun,
      edgeRun, finalRun, bind_tc_ok]
  · have first := seedFilled.trans reconstructionFilled (by omega) nonlocalStart
    have second := first.trans nonlocalFilled (by omega) edgeStart
    have third := second.trans edgeFilled (by omega) memberStart
    rw [memberEnd] at third
    exact third.trans finalFilled (by omega) (by omega)


theorem write_some {subject : frontier.FrontierQuery} (checked : Intuit.Frontier.Query.Valid subject)
    (claim : dense.universal.DenseClaim) (listed : List (Profile subject checked))
    (table : Slice (Option dense.certificate.DenseExclusion)) (storage : Slice formula.Node) (dims : dense.boundary.Dims)
    (shape : Shape subject checked listed dims)
    (slots : dims.slots.val = table.val.length)
    (source : profileIndices checked listed = presentIndices (some table))
    (width : Intuit.Dense.signatureBits subject < Usize.numBits)
    (room : dims.final_base.val + 8 ≤ storage.val.length)
    (bounded : dims.final_base.val + 8 ≤ Usize.max) :
    ∃ after, dense.boundary.write subject claim (some table) storage dims = ok after ∧
      Filled (circuit subject checked claim listed) storage after 0 (dims.final_base.val + 8) := by
  have nonlocalStart : 2 ≤ dims.nonlocal_base.val := by rw [shape.nonlocal]; omega
  have edgeStart : dims.nonlocal_base.val ≤ dims.edge_base.val := by rw [shape.nonlocal, shape.edge]; omega
  have memberStart : dims.edge_base.val ≤ dims.member_base.val := by rw [shape.edge, shape.member]; omega
  have seedRoom : 2 ≤ storage.val.length := by have := shape.reconstruction_le; omega
  have bottomCell := circuit_at checked claim listed (.inl (0 : Fin 2))
  rw [BoundaryCircuit.pos_const] at bottomCell
  have bottomEq : (circuit subject checked claim listed).getD 0 .bot = .bot := by
    simpa only [BoundaryCircuit.gate, Fin.val_zero, ite_true] using bottomCell
  have topCell := circuit_at checked claim listed (.inl (1 : Fin 2))
  rw [BoundaryCircuit.pos_const] at topCell
  have topEq : (circuit subject checked claim listed).getD 1 .bot = .top := by
    simpa only [BoundaryCircuit.gate, Fin.val_one, Nat.one_ne_zero, ite_false] using topCell
  obtain ⟨bottom, bottomRun, bottomFilled⟩ := (Filled.empty (circuit subject checked claim listed) storage 0).update
    (by omega) 0#usize (by simp) (by omega) .Bottom bottomEq.symm
  obtain ⟨seeded, seedRun, seedFilled⟩ := bottomFilled.update (by omega) 1#usize
    (by simp) (by rw [bottomFilled.length]; omega) .Top topEq.symm
  obtain ⟨reconstructed, reconstructionRun, reconstructionFilled⟩ := Reconstruction.write checked claim listed
    seeded dims shape (by rw [seedFilled.length]; exact room) bounded
  obtain ⟨nonlocalDone, nonlocalRun, nonlocalFilled⟩ := Defects.write_nonlocal subject checked claim listed
    reconstructed dims shape (by rw [reconstructionFilled.length, seedFilled.length]; exact room) bounded
  obtain ⟨edgesDone, edgeRun, edgeFilled⟩ := Defects.write_edges subject checked claim listed nonlocalDone dims shape
    (by rw [nonlocalFilled.length, reconstructionFilled.length, seedFilled.length]; exact room) bounded
  obtain ⟨membersDone, membersRun, membersFilled⟩ := Members.write_members checked claim listed table edgesDone dims
    shape slots source width
    (by rw [edgeFilled.length, nonlocalFilled.length, reconstructionFilled.length, seedFilled.length]; exact room) bounded
  obtain ⟨after, finalRun, finalFilled⟩ := Defects.write_final subject checked claim listed membersDone dims shape
    (by rw [membersFilled.length, edgeFilled.length, nonlocalFilled.length, reconstructionFilled.length, seedFilled.length]; exact room) bounded
  refine ⟨after, ?_, ?_⟩
  · simp only [dense.boundary.write, bottomRun, seedRun, reconstructionRun, nonlocalRun,
      edgeRun, membersRun, finalRun, bind_tc_ok]
  · have first := seedFilled.trans reconstructionFilled (by omega) nonlocalStart
    have second := first.trans nonlocalFilled (by omega) edgeStart
    have third := second.trans edgeFilled (by omega) memberStart
    have memberStop : dims.member_base.val ≤ dims.final_base.val := by
      rw [shape.member, shape.final]
      unfold BoundaryCircuit.finalBase BoundaryCircuit.memberSize
      omega
    have fourth := third.trans membersFilled (by omega) memberStop
    exact fourth.trans finalFilled (by omega) (by omega)


set_option maxHeartbeats 500000 in
set_option linter.unusedSimpArgs false in
theorem formula_plain {subject : frontier.FrontierQuery} (checked : Intuit.Frontier.Query.Valid subject)
    (claim : dense.universal.DenseClaim) (storage : Slice formula.Node) (limits : error.Limits) :
    ∃ pair, dense.boundary.write_formula subject none claim storage limits = ok pair ∧
      Outcome subject checked claim none [] storage limits pair := by
  obtain ⟨result, layoutRun, layoutOutcome⟩ := Admission.layout subject none limits
  rw [dense.boundary.write_formula, layoutRun]
  simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
  cases result with
  | Err refusal =>
    simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
    change Admission.firstFailure subject none limits = some refusal at layoutOutcome
    exact ⟨(.Err refusal, storage), rfl, rfl, by simp only [Refused, layoutOutcome]⟩
  | Ok layout =>
    simp only [bind_tc_ok]
    obtain ⟨first, metadata⟩ := layoutOutcome
    have admitted := (Admission.firstFailure_none_iff subject none limits).mp first
    by_cases short : storage.val.length < layout.nodes.val
    · have capacity : Slice.len storage < layout.nodes := short
      simp only [capacity, ite_true]
      refine ⟨(.Err (.Storage layout.nodes (Slice.len storage)), storage), rfl, rfl, ?_⟩
      simp only [Refused, first]
      rw [if_pos (by rw [←metadata.nodesEq]; exact short)]
      exact ⟨layout.nodes, metadata.nodesEq, rfl⟩
    · have capacity : ¬Slice.len storage < layout.nodes := short
      simp only [capacity, ite_false]
      by_cases costly : limits.work.val < layout.work.val
      · have workLarge : layout.work > limits.work := costly
        simp only [error.bound, workLarge, ite_true, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from]
        refine ⟨(.Err (.Budget .Work), storage), rfl, rfl, ?_⟩
        simp only [Refused, first]
        rw [if_neg (by rw [←metadata.nodesEq]; exact short)]
        exact ⟨by rw [←metadata.workEq]; exact costly, True.intro⟩
      · have workSmall : ¬layout.work > limits.work := costly
        simp only [error.bound, workSmall, ite_false, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTry.branch,
          frontier.FrontierQuery.impl.query, query.Query.impl.formula,
          frontier.FrontierQuery.impl.observation, presentation.Presentation.impl.reachability,
          reachability.Reachability.impl.rows, rows.Rows.worlds, formula.Formula.impl.atoms,
          formula.Formula.impl.nodes, dense.boundary.slots]
        obtain ⟨dims, dimensionsRun, dimensionsMeaning, totalRun⟩ := metadata.trace
        have shape : Shape subject checked [] dims := Shape.of_meaning checked [] layout.implications
          (Admission.slotCount none) layout.records dims dimensionsMeaning metadata.implicationsEq
          (by simpa only [presentIndices_none, List.length_nil] using metadata.recordsEq)
        obtain ⟨totalResult, totalActual, totalOutcome⟩ := Admission.total dims
        rw [totalRun] at totalActual
        cases totalActual
        have count : layout.nodes.val = dims.final_base.val + 8 := totalOutcome
        change dense.boundary.dimensions (Slice.len subject.observation.reachability.rows.prefixes)
          subject.query.formula.atoms (Slice.len subject.query.formula.nodes) layout.implications
          0#usize layout.records = ok (.Ok dims) at dimensionsRun
        rw [dimensionsRun]
        simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
        obtain ⟨after, writeRun, written⟩ := write_plain checked claim storage dims shape
          (by rw [←count]; omega) (by rw [←count]; have := layout.nodes.hBounds; scalar_tac)
        rw [writeRun]
        simp only [bind_tc_ok]
        obtain ⟨nodesOut, prefixRun, prefixEq⟩ := Intuit.Dense.Access.slice_prefix after layout.nodes
          (by rw [written.length]; omega)
        rw [prefixRun]
        simp only [bind_tc_ok]
        have length : nodesOut.val.length = layout.nodes.val := by
          rw [prefixEq, List.length_take, written.length]
          omega
        have decoded : nodesOut.val.map decode = circuit subject checked claim [] := by
          rw [prefixEq, count, ←shape.length claim]
          have filledCircuit : Filled (circuit subject checked claim []) storage after 0
              (circuit subject checked claim []).length := by rw [shape.length claim]; exact written
          apply filledCircuit.prefix
          rw [shape.length claim, ←count]
          omega
        have ready : Ready subject none storage limits :=
          ⟨admitted, by rw [←metadata.nodesEq]; omega, by rw [←metadata.workEq]; omega⟩
        refine ⟨_, rfl, ready, rfl, rfl, rfl, rfl, metadata.atomsEq, ?_, ?_, metadata.workEq,
          prefixEq, decoded, Semantics.circuit_valid subject checked claim [] layout.atoms.val nodesOut
            metadata.atomsEq decoded, ?_, written.length, ?_⟩
        · simpa only [presentIndices_none, List.length_nil] using metadata.recordsEq
        · simpa only [presentIndices_none, List.length_nil] using metadata.nodesEq
        · change nodesOut.val.length ≠ 0
          rw [length, count]
          omega
        · intro i later
          exact written.frame i (Or.inr (by rw [←count]; exact later))

set_option maxHeartbeats 500000 in
set_option linter.unusedSimpArgs false in
theorem formula_some {subject : frontier.FrontierQuery} (checked : Intuit.Frontier.Query.Valid subject)
    (claim : dense.universal.DenseClaim) (listed : List (Profile subject checked))
    (table : Slice (Option dense.certificate.DenseExclusion))
    (source : profileIndices checked listed = presentIndices (some table))
    (width : Intuit.Dense.signatureBits subject < Usize.numBits) (storage : Slice formula.Node) (limits : error.Limits) :
    ∃ pair, dense.boundary.write_formula subject (some table) claim storage limits = ok pair ∧
      Outcome subject checked claim (some table) listed storage limits pair := by
  obtain ⟨result, layoutRun, layoutOutcome⟩ := Admission.layout subject (some table) limits
  rw [dense.boundary.write_formula, layoutRun]
  simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
  cases result with
  | Err refusal =>
    simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
    change Admission.firstFailure subject (some table) limits = some refusal at layoutOutcome
    exact ⟨(.Err refusal, storage), rfl, rfl, by simp only [Refused, layoutOutcome]⟩
  | Ok layout =>
    simp only [bind_tc_ok]
    obtain ⟨first, metadata⟩ := layoutOutcome
    have admitted := (Admission.firstFailure_none_iff subject (some table) limits).mp first
    by_cases short : storage.val.length < layout.nodes.val
    · have capacity : Slice.len storage < layout.nodes := short
      simp only [capacity, ite_true]
      refine ⟨(.Err (.Storage layout.nodes (Slice.len storage)), storage), rfl, rfl, ?_⟩
      simp only [Refused, first]
      rw [if_pos (by rw [←metadata.nodesEq]; exact short)]
      exact ⟨layout.nodes, metadata.nodesEq, rfl⟩
    · have capacity : ¬Slice.len storage < layout.nodes := short
      simp only [capacity, ite_false]
      by_cases costly : limits.work.val < layout.work.val
      · have workLarge : layout.work > limits.work := costly
        simp only [error.bound, workLarge, ite_true, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from]
        refine ⟨(.Err (.Budget .Work), storage), rfl, rfl, ?_⟩
        simp only [Refused, first]
        rw [if_neg (by rw [←metadata.nodesEq]; exact short)]
        exact ⟨by rw [←metadata.workEq]; exact costly, True.intro⟩
      · have workSmall : ¬layout.work > limits.work := costly
        simp only [error.bound, workSmall, ite_false, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTry.branch,
          frontier.FrontierQuery.impl.query, query.Query.impl.formula,
          frontier.FrontierQuery.impl.observation, presentation.Presentation.impl.reachability,
          reachability.Reachability.impl.rows, rows.Rows.worlds, formula.Formula.impl.atoms,
          formula.Formula.impl.nodes, dense.boundary.slots]
        obtain ⟨dims, dimensionsRun, dimensionsMeaning, totalRun⟩ := metadata.trace
        have shape : Shape subject checked listed dims := Shape.of_meaning checked listed layout.implications
          (Admission.slotCount (some table)) layout.records dims dimensionsMeaning metadata.implicationsEq
          (by rw [metadata.recordsEq, ←source]; simp only [profileIndices, List.length_map])
        obtain ⟨totalResult, totalActual, totalOutcome⟩ := Admission.total dims
        rw [totalRun] at totalActual
        cases totalActual
        have count : layout.nodes.val = dims.final_base.val + 8 := totalOutcome
        change dense.boundary.dimensions (Slice.len subject.observation.reachability.rows.prefixes)
          subject.query.formula.atoms (Slice.len subject.query.formula.nodes) layout.implications
          (Slice.len table) layout.records = ok (.Ok dims) at dimensionsRun
        rw [dimensionsRun]
        simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
        obtain ⟨after, writeRun, written⟩ := write_some checked claim listed table storage dims shape
          (by rw [dimensionsMeaning.slotsEq]; exact Admission.slotCount_value (some table)) source width
          (by rw [←count]; omega) (by rw [←count]; have := layout.nodes.hBounds; scalar_tac)
        rw [writeRun]
        simp only [bind_tc_ok]
        obtain ⟨nodesOut, prefixRun, prefixEq⟩ := Intuit.Dense.Access.slice_prefix after layout.nodes
          (by rw [written.length]; omega)
        rw [prefixRun]
        simp only [bind_tc_ok]
        have length : nodesOut.val.length = layout.nodes.val := by
          rw [prefixEq, List.length_take, written.length]
          omega
        have decoded : nodesOut.val.map decode = circuit subject checked claim listed := by
          rw [prefixEq, count, ←shape.length claim]
          have filledCircuit : Filled (circuit subject checked claim listed) storage after 0
              (circuit subject checked claim listed).length := by rw [shape.length claim]; exact written
          apply filledCircuit.prefix
          rw [shape.length claim, ←count]
          omega
        have ready : Ready subject (some table) storage limits :=
          ⟨admitted, by rw [←metadata.nodesEq]; omega, by rw [←metadata.workEq]; omega⟩
        refine ⟨_, rfl, ready, rfl, rfl, source, rfl, metadata.atomsEq, ?_, ?_, metadata.workEq,
          prefixEq, decoded, Semantics.circuit_valid subject checked claim listed layout.atoms.val nodesOut
            metadata.atomsEq decoded, ?_, written.length, ?_⟩
        · rw [metadata.recordsEq, ←source]
          simp only [profileIndices, List.length_map]
        · rw [metadata.nodesEq, ←source]
          simp only [profileIndices, List.length_map]
        · change nodesOut.val.length ≠ 0
          rw [length, count]
          omega
        · intro i later
          exact written.frame i (Or.inr (by rw [←count]; exact later))

theorem plain {subject : frontier.FrontierQuery} (checked : Intuit.Frontier.Query.Valid subject)
    (claim : dense.universal.DenseClaim) (storage : Slice formula.Node) (limits : error.Limits) :
    ∃ pair, intuit_boundary_formula_extraction_root subject claim storage limits = ok pair ∧
      Outcome subject checked claim none [] storage limits pair :=
  formula_plain checked claim storage limits


theorem refused_not_ready (subject : frontier.FrontierQuery) (records : Records)
    (storage : Slice formula.Node) (limits : error.Limits) (refusal : error.Refusal)
    (failed : Refused subject records storage limits refusal) :
    ¬Ready subject records storage limits := by
  rintro ⟨admitted, capacity, work⟩
  have first := (Admission.firstFailure_none_iff subject records limits).mpr admitted
  simp only [Refused, first] at failed
  rw [if_neg (by omega)] at failed
  omega

theorem plain_returned {subject : frontier.FrontierQuery} (checked : Intuit.Frontier.Query.Valid subject)
    (claim : dense.universal.DenseClaim) (storage after : Slice formula.Node) (limits : error.Limits)
    (result : dense.boundary.BoundaryFormula)
    (run : intuit_boundary_formula_extraction_root subject claim storage limits = ok (.Ok result, after)) :
    Ready subject none storage limits ∧ Written subject checked claim none [] storage after result := by
  obtain ⟨pair, actual, outcome⟩ := plain checked claim storage limits
  rw [run] at actual
  cases Result.ok.inj actual
  exact outcome

theorem plain_accept_iff {subject : frontier.FrontierQuery} (checked : Intuit.Frontier.Query.Valid subject)
    (claim : dense.universal.DenseClaim) (storage : Slice formula.Node) (limits : error.Limits) :
    (∃ result after, intuit_boundary_formula_extraction_root subject claim storage limits = ok (.Ok result, after)) ↔
      Ready subject none storage limits := by
  obtain ⟨⟨result, after⟩, actual, outcome⟩ := plain checked claim storage limits
  cases result with
  | Err refusal =>
    constructor
    · rintro ⟨_, _, impossible⟩
      rw [actual] at impossible
      cases impossible
    · intro ready
      exact False.elim (refused_not_ready subject none storage limits refusal outcome.2 ready)
  | Ok result =>
    exact iff_of_true ⟨result, after, actual⟩ outcome.1

theorem plain_layout (subject : frontier.FrontierQuery) (limits : error.Limits) :
    ∃ result, intuit_boundary_layout_extraction_root subject limits = ok result ∧
      Admission.Outcome subject none limits result :=
  Admission.layout subject none limits

theorem settled_layout (self : dense.saturation.DenseSaturation) (limits : error.Limits) :
    ∃ result, intuit_boundary_settled_layout_extraction_root self limits = ok result ∧
      Admission.Outcome self.layout.subject (some self.exclusions) limits result :=
  Admission.layout self.layout.subject (some self.exclusions) limits

theorem settled (self : dense.saturation.DenseSaturation)
    (checked : Intuit.Frontier.Query.Valid self.layout.subject)
    (claim : dense.universal.DenseClaim) (listed : List (Profile self.layout.subject checked))
    (source : profileIndices checked listed = presentIndices (some self.exclusions))
    (width : Intuit.Dense.signatureBits self.layout.subject < Usize.numBits)
    (storage : Slice formula.Node) (limits : error.Limits) :
    ∃ pair, intuit_boundary_settled_formula_extraction_root self claim storage limits = ok pair ∧
      Outcome self.layout.subject checked claim (some self.exclusions) listed storage limits pair :=
  formula_some checked claim listed self.exclusions source width storage limits

theorem validated (self : dense.exclusions.DenseExclusions)
    (checked : Intuit.Frontier.Query.Valid self.certificate.layout.subject)
    (claim : dense.universal.DenseClaim) (listed : List (Profile self.certificate.layout.subject checked))
    (source : profileIndices checked listed = presentIndices (some self.certificate.exclusions))
    (width : Intuit.Dense.signatureBits self.certificate.layout.subject < Usize.numBits)
    (storage : Slice formula.Node) (limits : error.Limits) :
    ∃ pair, intuit_boundary_validated_formula_extraction_root self claim storage limits = ok pair ∧
      Outcome self.certificate.layout.subject checked claim (some self.certificate.exclusions) listed storage limits pair :=
  formula_some checked claim listed self.certificate.exclusions source width storage limits

theorem some_returned {subject : frontier.FrontierQuery} (checked : Intuit.Frontier.Query.Valid subject)
    (claim : dense.universal.DenseClaim) (listed : List (Profile subject checked))
    (table : Slice (Option dense.certificate.DenseExclusion))
    (source : profileIndices checked listed = presentIndices (some table))
    (width : Intuit.Dense.signatureBits subject < Usize.numBits)
    (storage after : Slice formula.Node) (limits : error.Limits) (result : dense.boundary.BoundaryFormula)
    (run : dense.boundary.write_formula subject (some table) claim storage limits = ok (.Ok result, after)) :
    Ready subject (some table) storage limits ∧
      Written subject checked claim (some table) listed storage after result := by
  obtain ⟨pair, actual, outcome⟩ := formula_some checked claim listed table source width storage limits
  rw [run] at actual
  cases Result.ok.inj actual
  exact outcome

theorem some_accept_iff {subject : frontier.FrontierQuery} (checked : Intuit.Frontier.Query.Valid subject)
    (claim : dense.universal.DenseClaim) (listed : List (Profile subject checked))
    (table : Slice (Option dense.certificate.DenseExclusion))
    (source : profileIndices checked listed = presentIndices (some table))
    (width : Intuit.Dense.signatureBits subject < Usize.numBits)
    (storage : Slice formula.Node) (limits : error.Limits) :
    (∃ result after, dense.boundary.write_formula subject (some table) claim storage limits = ok (.Ok result, after)) ↔
      Ready subject (some table) storage limits := by
  obtain ⟨⟨result, after⟩, actual, outcome⟩ := formula_some checked claim listed table source width storage limits
  cases result with
  | Err refusal =>
    constructor
    · rintro ⟨_, _, impossible⟩
      rw [actual] at impossible
      cases impossible
    · intro ready
      exact False.elim (refused_not_ready subject (some table) storage limits refusal outcome.2 ready)
  | Ok result => exact iff_of_true ⟨result, after, actual⟩ outcome.1

theorem formula_getters (self : dense.boundary.BoundaryFormula) :
    intuit_boundary_formula_nodes_extraction_root self = ok self.formula ∧
      intuit_boundary_formula_layout_extraction_root self = ok self.layout := ⟨rfl, rfl⟩

theorem conclusion_claim (self : dense.boundary.BoundaryConclusion) :
    intuit_boundary_conclusion_claim_extraction_root self = ok self.claim := rfl

end Minerva.Verification.Intuit.BoundaryFormula.Writer


/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Writer.Ready' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Writer.Ready

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Writer.Refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Writer.Refused

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Writer.Outcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Writer.Outcome

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Writer.write_plain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Writer.write_plain

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Writer.write_some' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Writer.write_some

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Writer.formula_plain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Writer.formula_plain

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Writer.formula_some' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Writer.formula_some

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Writer.plain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Writer.plain

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Writer.refused_not_ready' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Writer.refused_not_ready

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Writer.plain_returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Writer.plain_returned

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Writer.plain_accept_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Writer.plain_accept_iff

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Writer.plain_layout' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Writer.plain_layout

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Writer.settled_layout' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Writer.settled_layout

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Writer.settled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Writer.settled

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Writer.validated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Writer.validated

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Writer.some_returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Writer.some_returned

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Writer.some_accept_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Writer.some_accept_iff

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Writer.formula_getters' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Writer.formula_getters

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Writer.conclusion_claim' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Writer.conclusion_claim
