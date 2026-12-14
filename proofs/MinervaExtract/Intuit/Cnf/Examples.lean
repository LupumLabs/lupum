import Intuit.Cnf.Shape

/-! Acceptance controls bind the generated call to its source, limits, and buffers. -/

namespace Intuit.Cnf.Examples

open Aeneas Aeneas.Std Result intuit

private def top : formula.Formula := ⟨0#usize, ⟨[.Top], by scalar_tac⟩⟩
private def ends : Slice Std.Usize := ⟨[19#usize, 23#usize], by scalar_tac⟩
private def literals : Slice cnf.Literal := ⟨[.Negative 7#usize, .Negative 11#usize], by scalar_tac⟩
private def limits : error.Limits := ⟨0#usize, 0#usize, 1#usize, 2#usize, 6#usize⟩

private theorem top_valid : Formula.Valid top.atoms.val top.nodes := by
  intro i
  fin_cases i
  trivial

theorem empty_vocabulary_top_fits_exact_capacity :
    ∃ table afterEnds afterLiterals,
      intuit_cnf_encode_extraction_root top ends literals limits = ok (.Ok table, (afterEnds, afterLiterals)) := by
  apply (encode_accept_iff top ends literals limits top_valid (by change (0 : ℕ) < 1; decide)).mpr
  constructor
  · constructor <;> simp [top, limits, nodeSize, total, Cnf.work]
    scalar_tac
  · simp [top, limits, nodeSize, total, Cnf.work]
  · simp [top, ends, nodeSize, total]
  · simp [top, literals, nodeSize, total]

theorem short_work_has_no_success :
    ¬∃ table afterEnds afterLiterals,
      intuit_cnf_encode_extraction_root top ends literals { limits with work := 5#usize } =
        ok (.Ok table, (afterEnds, afterLiterals)) := by
  rw [encode_accept_iff top ends literals _ top_valid (by change (0 : ℕ) < 1; decide)]
  intro ready
  have used := ready.work
  change 6 ≤ 5 at used
  omega

example (F other : formula.Formula) (ends _otherEnds afterEnds : Slice Std.Usize)
    (literals _otherLiterals afterLiterals : Slice cnf.Literal) (limits _otherLimits : error.Limits)
    (valid : Formula.Valid F.atoms.val F.nodes) (nonempty : 0 < F.nodes.val.length)
    (_otherValid : Formula.Valid other.atoms.val other.nodes) (_otherNonempty : 0 < other.nodes.val.length)
    (table _otherTable : cnf.Cnf)
    (run : intuit_cnf_encode_extraction_root F ends literals limits = ok (.Ok table, (afterEnds, afterLiterals))) : True := by
  have _correct := returned F ends literals limits valid nonempty table afterEnds afterLiterals run
  fail_if_success
    have wrong := returned other ends literals limits _otherValid _otherNonempty table afterEnds afterLiterals run
  fail_if_success
    have wrong := returned F _otherEnds literals limits valid nonempty table afterEnds afterLiterals run
  fail_if_success
    have wrong := returned F ends _otherLiterals limits valid nonempty table afterEnds afterLiterals run
  fail_if_success
    have wrong := returned F ends literals _otherLimits valid nonempty table afterEnds afterLiterals run
  fail_if_success
    have wrong := returned F ends literals limits valid nonempty _otherTable afterEnds afterLiterals run
  trivial

end Intuit.Cnf.Examples

/-- info: 'Intuit.Cnf.Examples.empty_vocabulary_top_fits_exact_capacity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Cnf.Examples.empty_vocabulary_top_fits_exact_capacity

/-- info: 'Intuit.Cnf.Examples.short_work_has_no_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Cnf.Examples.short_work_has_no_success
