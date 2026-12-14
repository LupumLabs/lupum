import Intuit.Cnf.Admission
import Intuit.Cnf.Write

/-! Successful encoding retains its exact subject; every refusal preserves both buffers. -/

namespace Intuit.Cnf

open Aeneas Aeneas.Std Result intuit

structure Encoded (F : formula.Formula) (ends : Slice Std.Usize) (literals : Slice cnf.Literal)
    (table : cnf.Cnf) (afterEnds : Slice Std.Usize) (afterLiterals : Slice cnf.Literal) : Prop where
  formula : table.formula = F
  «variables» : table.«variables».val = F.atoms.val + F.nodes.val.length
  work : table.work.val = Cnf.work F.nodes.val
  endPrefix : table.ends.val = afterEnds.val.take (asserted F).length
  literalPrefix : table.literals.val = afterLiterals.val.take (asserted F).flatten.length
  emitted : ∃ cursor, Emitted origin ends literals (asserted F) cursor afterEnds afterLiterals

def Outcome (F : formula.Formula) (ends : Slice Std.Usize) (literals : Slice cnf.Literal)
    (limits : error.Limits)
    (output : core.result.Result cnf.Cnf cnf.EncodingError × Slice Std.Usize × Slice cnf.Literal) : Prop :=
  match output.1 with
  | .Err _ => output.2.1 = ends ∧ output.2.2 = literals ∧ ¬Ready F ends literals limits
  | .Ok table => Encoded F ends literals table output.2.1 output.2.2 ∧ Ready F ends literals limits

theorem encode (F : formula.Formula) (ends : Slice Std.Usize) (literals : Slice cnf.Literal)
    (limits : error.Limits) (valid : Formula.Valid F.atoms.val F.nodes) (nonempty : 0 < F.nodes.val.length) :
    ∃ output, cnf.Formula.encode_cnf F ends literals limits = ok output ∧ Outcome F ends literals limits output := by
  rw [cnf.Formula.encode_cnf]
  obtain ⟨layoutResult, layoutRun, layoutOutcome⟩ := layout F limits
  rw [layoutRun]
  simp only [bind_tc_ok]
  cases layoutResult with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      cnf.EncodingError.Insts.CoreConvertFromRefusal.from, bind_tc_ok]
    exact ⟨_, rfl, rfl, rfl, fun ready => layoutOutcome ready.layout⟩
  | Ok dimensions =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    obtain ⟨admissionResult, admissionRun, admissionOutcome⟩ :=
      admit dimensions (Slice.len ends) (Slice.len literals) limits.work
    rw [admissionRun]
    simp only [bind_tc_ok]
    cases admissionResult with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
      exact ⟨_, rfl, rfl, rfl, fun ready => admissionOutcome
        ((admitted_iff F dimensions ends literals limits layoutOutcome.1 layoutOutcome.2).mpr ready)⟩
    | Ok done =>
      cases done
      simp only [bind_tc_ok]
      have ready := (admitted_iff F dimensions ends literals limits layoutOutcome.1 layoutOutcome.2).mp admissionOutcome
      have variableCapacity : F.atoms.val + F.nodes.val.length ≤ Usize.max := by
        have := ready.layout.«variables»
        have := limits.cells.hBounds
        scalar_tac
      obtain ⟨afterEnds, afterLiterals, cursor, writeRun, written⟩ :=
        write F ends literals valid nonempty variableCapacity ready.ends ready.literals
      have lengths := written.lengths
      obtain ⟨endPrefix, endRun, endContents, _⟩ := output_prefix afterEnds dimensions.clauses (by
        have := layoutOutcome.1.clauses; have := ready.ends; omega)
      obtain ⟨literalPrefix, literalRun, literalContents, _⟩ := output_prefix afterLiterals dimensions.literals (by
        have := layoutOutcome.1.literals; have := ready.literals; omega)
      rw [writeRun]
      simp only [bind_tc_ok]
      change ∃ output, (do
        let e ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.Usize)
          afterEnds { «end» := dimensions.clauses }
        let l ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice cnf.Literal)
          afterLiterals { «end» := dimensions.literals }
        ok (core.result.Result.Ok (cnf.Cnf.mk F e l dimensions.«variables» dimensions.work), (afterEnds, afterLiterals))) = ok output ∧ _
      rw [endRun]
      simp only [bind_tc_ok, literalRun]
      refine ⟨_, rfl, ?_, ready⟩
      refine ⟨rfl, layoutOutcome.1.«variables», layoutOutcome.1.work, ?_, ?_, cursor, written⟩
      · rw [endContents, (asserted_size F).1, ←layoutOutcome.1.clauses]
      · rw [literalContents, (asserted_size F).2, ←layoutOutcome.1.literals]

theorem returned (F : formula.Formula) (ends : Slice Std.Usize) (literals : Slice cnf.Literal)
    (limits : error.Limits) (valid : Formula.Valid F.atoms.val F.nodes) (nonempty : 0 < F.nodes.val.length)
    (table : cnf.Cnf) (afterEnds : Slice Std.Usize) (afterLiterals : Slice cnf.Literal)
    (run : intuit_cnf_encode_extraction_root F ends literals limits = ok (.Ok table, (afterEnds, afterLiterals))) :
    Encoded F ends literals table afterEnds afterLiterals ∧ Ready F ends literals limits := by
  obtain ⟨output, actual, outcome⟩ := encode F ends literals limits valid nonempty
  change cnf.Formula.encode_cnf F ends literals limits = _ at run
  rw [run] at actual
  cases Result.ok.inj actual
  exact outcome

theorem encode_accept_iff (F : formula.Formula) (ends : Slice Std.Usize) (literals : Slice cnf.Literal)
    (limits : error.Limits) (valid : Formula.Valid F.atoms.val F.nodes) (nonempty : 0 < F.nodes.val.length) :
    (∃ table afterEnds afterLiterals,
      intuit_cnf_encode_extraction_root F ends literals limits = ok (.Ok table, (afterEnds, afterLiterals))) ↔
        Ready F ends literals limits := by
  obtain ⟨⟨result, afterEnds, afterLiterals⟩, actual, outcome⟩ := encode F ends literals limits valid nonempty
  change (∃ table e l, cnf.Formula.encode_cnf F ends literals limits = ok (.Ok table, (e, l))) ↔ _
  rw [actual]
  cases result with
  | Err e =>
    constructor
    · rintro ⟨_, _, _, impossible⟩; cases impossible
    · intro ready
      exact False.elim (outcome.2.2 ready)
  | Ok table =>
    exact ⟨fun _ => outcome.2, fun _ => ⟨table, afterEnds, afterLiterals, rfl⟩⟩

theorem constructed_formula (atoms : Std.Usize) (nodes : Slice formula.Node) (formulaLimits : error.Limits)
    (F : formula.Formula) (constructed : formula.Formula.new atoms nodes formulaLimits = ok (.Ok F))
    (ends : Slice Std.Usize) (literals : Slice cnf.Literal) (limits : error.Limits) :
    ∃ output, intuit_cnf_encode_extraction_root F ends literals limits = ok output ∧
      Outcome F ends literals limits output := by
  obtain ⟨rfl, ready⟩ := (Formula.new_eq_ok_iff atoms nodes formulaLimits F).mp constructed
  apply encode _ ends literals limits ready.2.2.2.1
  change 0 < nodes.val.length
  exact Nat.pos_of_ne_zero ready.2.2.1

theorem Encoded.tables {F : formula.Formula} {ends afterEnds : Slice Std.Usize}
    {literals afterLiterals : Slice cnf.Literal} {table : cnf.Cnf} {limits : error.Limits}
    (encoded : Encoded F ends literals table afterEnds afterLiterals) (ready : Ready F ends literals limits) :
    table.ends.val.map (fun cell => cell.val) = positions 0 (asserted F) ∧
      table.literals.val.map decode = (asserted F).flatten := by
  obtain ⟨cursor, written⟩ := encoded.emitted
  rw [encoded.endPrefix, encoded.literalPrefix]
  exact written.prefixes rfl rfl (by rw [(asserted_size F).1]; exact ready.ends)
    (by rw [(asserted_size F).2]; exact ready.literals)

theorem Encoded.storage {F : formula.Formula} {ends afterEnds : Slice Std.Usize}
    {literals afterLiterals : Slice cnf.Literal} {table : cnf.Cnf} {limits : error.Limits}
    (encoded : Encoded F ends literals table afterEnds afterLiterals) (ready : Ready F ends literals limits) :
    afterEnds.val.length = ends.val.length ∧ afterLiterals.val.length = literals.val.length ∧
      (∀ i, table.ends.val.length ≤ i → afterEnds.val.getD i 0#usize = ends.val.getD i 0#usize) ∧
      ∀ i, table.literals.val.length ≤ i → afterLiterals.val.getD i (.Positive 0#usize) =
        literals.val.getD i (.Positive 0#usize) := by
  obtain ⟨cursor, written⟩ := encoded.emitted
  have capacityE : (asserted F).length ≤ ends.val.length := by rw [(asserted_size F).1]; exact ready.ends
  have capacityL : (asserted F).flatten.length ≤ literals.val.length := by rw [(asserted_size F).2]; exact ready.literals
  have lengths := written.lengths
  have tails := written.tails rfl rfl capacityE capacityL
  refine ⟨lengths.1, lengths.2, ?_⟩
  simpa only [encoded.endPrefix, encoded.literalPrefix, List.length_take, lengths.1, lengths.2,
    Nat.min_eq_left capacityE, Nat.min_eq_left capacityL] using tails

end Intuit.Cnf

/-- info: 'Intuit.Cnf.encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Cnf.encode

/-- info: 'Intuit.Cnf.returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Cnf.returned

/-- info: 'Intuit.Cnf.encode_accept_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Cnf.encode_accept_iff

/-- info: 'Intuit.Cnf.constructed_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Cnf.constructed_formula

/-- info: 'Intuit.Cnf.Encoded.tables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Cnf.Encoded.tables

/-- info: 'Intuit.Cnf.Encoded.storage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Cnf.Encoded.storage
