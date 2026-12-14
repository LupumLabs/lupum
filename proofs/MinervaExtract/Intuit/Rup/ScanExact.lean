import Intuit.Rup.ScanSpec

/-! Exact classification connects the directional scan to the independent list semantics. -/

namespace Intuit.Rup

open Aeneas Aeneas.Std Result intuit MinervaOrder.Intuitionistic.Finite

theorem accumulate_scan (state : CNF.Rup.Partial) (clause : List CNF.Rup.Lit) (literal : CNF.Rup.Lit) :
    accumulate state (CNF.Rup.scan state clause) literal = CNF.Rup.scan state (clause ++ [literal]) := by
  induction clause with
  | nil =>
    cases known : CNF.Rup.partialValue state literal with
    | none => simp [CNF.Rup.scan, accumulate, known]
    | some value => cases value <;> simp [CNF.Rup.scan, accumulate, known]
  | cons first rest ih =>
    cases firstValue : CNF.Rup.partialValue state first with
    | some value =>
      cases value with
      | false => simpa only [List.cons_append, CNF.Rup.scan, firstValue] using ih
      | true =>
        cases lastValue : CNF.Rup.partialValue state literal with
        | none => simp [CNF.Rup.scan, accumulate, firstValue, lastValue]
        | some bit => cases bit <;> simp [CNF.Rup.scan, accumulate, firstValue, lastValue]
    | none =>
      simp only [List.cons_append, CNF.Rup.scan, firstValue, ←ih]
      clear ih
      cases scanned : CNF.Rup.scan state rest <;>
        cases lastValue : CNF.Rup.partialValue state literal with
        | none =>
          simp only [accumulate, lastValue] <;> split_ifs <;> grind
        | some value =>
          cases value <;> simp only [accumulate, lastValue]

theorem scan_satisfied (state : CNF.Rup.Partial) (clause : List CNF.Rup.Lit) :
    CNF.Rup.scan state clause = .satisfied ↔ ∃ literal ∈ clause, CNF.Rup.partialValue state literal = some true := by
  induction clause with
  | nil => simp [CNF.Rup.scan]
  | cons first rest ih =>
    cases known : CNF.Rup.partialValue state first with
    | none =>
      cases scanned : CNF.Rup.scan state rest <;>
        simp_all [CNF.Rup.scan, List.mem_cons]
      split_ifs <;> simp_all
    | some value =>
      cases value <;> simp_all [CNF.Rup.scan, List.mem_cons]

end Intuit.Rup

/-- info: 'Intuit.Rup.accumulate_scan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.accumulate_scan

/-- info: 'Intuit.Rup.scan_satisfied' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.scan_satisfied
