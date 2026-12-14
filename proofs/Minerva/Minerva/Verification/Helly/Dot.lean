import Minerva.Verification.Helly.Checker
import EpochBasis.Funs

set_option warningAsError true

/-! Assignment certificates keyed by the canonical extracted event identity. -/

namespace Minerva.Verification.Helly
open Aeneas Aeneas.Std Result
open minerva

/-- Equality preserves the station and the counter's nonzero representation. -/
theorem dot_equality_laws [DecidableEq metis.dot.Dot] :
    EqualityLaws metis.dot.Dot.Insts.CoreCmpEq := by
  have eq_spec (a b : metis.dot.Dot) :
      metis.dot.Dot.Insts.CoreCmpPartialEqDot.eq a b = ok (decide (a = b)) := by
    cases a with
    | mk sa ca =>
      cases b with
      | mk sb cb =>
        simp only [metis.dot.Dot.Insts.CoreCmpPartialEqDot.eq,
          core.num.nonzero.NonZero.Insts.CoreCmpPartialEqNonZero.eq,
          MinervaExtract.NonZeroModel.beq]
        by_cases hs : sa = sb <;> by_cases hc : ca = cb <;>
          simp_all
        intro h
        exact hc (Subtype.ext (UScalar.eq_of_val_eq h))
  constructor
  · exact eq_spec
  · intro a b
    change core.cmp.PartialEq.ne.default
      metis.dot.Dot.Insts.CoreCmpPartialEqDot.eq a b = _
    simp [core.cmp.PartialEq.ne.default, eq_spec]

/-- The generated checker accepts structured identities without scalar encoding. -/
theorem check_dot_sound {V : Type} [DecidableEq metis.dot.Dot] [DecidableEq V]
    (valueEq : core.cmp.Eq V) (valueLaws : EqualityLaws valueEq)
    (xs : Bindings metis.dot.Dot V) (budget : Std.Usize) :
    ∃ report,
      helly_core.assignment.check metis.dot.Dot.Insts.CoreCmpEq valueEq xs budget = ok report ∧
      report.remaining.val ≤ budget.val ∧ ReportSound xs report :=
  check_generic_sound metis.dot.Dot.Insts.CoreCmpEq valueEq
    dot_equality_laws valueLaws xs budget

end Minerva.Verification.Helly

/-- info: 'Minerva.Verification.Helly.dot_equality_laws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.dot_equality_laws
/-- info: 'Minerva.Verification.Helly.check_dot_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.check_dot_sound
