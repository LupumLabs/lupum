import Petri.Funs

/-! Total arithmetic at the production consumption boundary. -/

namespace Petri

open Aeneas Aeneas.Std Result
open minerva.metis.petri.tokens

theorem check_spec (tokens required : Std.U64) :
    ∃ result, Consumed.check tokens required = ok result ∧
      match result with
      | none => tokens.val < required.val
      | some remaining => required.val ≤ tokens.val ∧
          remaining.val = tokens.val - required.val := by
  have specification := U64.checked_sub_bv_spec tokens required
  cases resultEq : U64.checked_sub tokens required with
  | none =>
    simp only [resultEq] at specification
    exact ⟨none, by simp [Consumed.check, resultEq, lift, bind_tc_ok], by omega⟩
  | some remaining =>
    simp only [resultEq] at specification
    exact ⟨some remaining, by simp [Consumed.check, resultEq, lift, bind_tc_ok],
      by omega, specification.2.1⟩

theorem produce_spec (remaining : Consumed) (produced : Std.U64) :
    ∃ result, Consumed.produce remaining produced = ok result ∧
      match result with
      | none => U64.max < remaining.val + produced.val
      | some tokens => tokens.val = remaining.val + produced.val := by
  have specification := U64.checked_add_bv_spec remaining produced
  cases resultEq : U64.checked_add remaining produced with
  | none =>
    simp only [resultEq] at specification
    exact ⟨none, by simp [Consumed.produce, resultEq], by scalar_tac⟩
  | some tokens =>
    simp only [resultEq] at specification
    exact ⟨some tokens, by simp [Consumed.produce, resultEq], specification.2.1⟩

theorem check_some_iff (tokens required remaining : Std.U64) :
    Consumed.check tokens required = ok (some remaining) ↔
      required.val ≤ tokens.val ∧ remaining.val = tokens.val - required.val := by
  obtain ⟨result, resultEq, specification⟩ := check_spec tokens required
  rw [resultEq]
  cases result with
  | none => simp only [ok.injEq, reduceCtorEq, false_iff]; omega
  | some value =>
    simp only [ok.injEq, Option.some.injEq]
    constructor
    · rintro rfl; exact specification
    · intro h; apply UScalar.eq_of_val_eq; omega

theorem check_none_iff (tokens required : Std.U64) :
    Consumed.check tokens required = ok none ↔ tokens.val < required.val := by
  obtain ⟨result, resultEq, specification⟩ := check_spec tokens required
  rw [resultEq]
  cases result <;> simp_all

theorem produce_some_iff (remaining : Consumed) (produced tokens : Std.U64) :
    Consumed.produce remaining produced = ok (some tokens) ↔
      tokens.val = remaining.val + produced.val := by
  obtain ⟨result, resultEq, specification⟩ := produce_spec remaining produced
  rw [resultEq]
  cases result with
  | none =>
    simp only [ok.injEq, reduceCtorEq, false_iff]
    have bound := tokens.hBounds
    scalar_tac
  | some value =>
    simp only [ok.injEq, Option.some.injEq]
    constructor
    · rintro rfl; exact specification
    · intro h; apply UScalar.eq_of_val_eq; omega

theorem produce_none_iff (remaining : Consumed) (produced : Std.U64) :
    Consumed.produce remaining produced = ok none ↔
      U64.max < remaining.val + produced.val := by
  obtain ⟨result, resultEq, specification⟩ := produce_spec remaining produced
  rw [resultEq]
  cases result with
  | none => simp [specification]
  | some tokens =>
    simp only [ok.injEq, reduceCtorEq, false_iff]
    have bound := tokens.hBounds
    scalar_tac

end Petri

/-- info: 'Petri.check_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.check_spec
/-- info: 'Petri.produce_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.produce_spec
/-- info: 'Petri.check_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.check_some_iff
/-- info: 'Petri.check_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.check_none_iff
/-- info: 'Petri.produce_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.produce_some_iff
/-- info: 'Petri.produce_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.produce_none_iff
