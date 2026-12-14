import Minerva.Verification.Belle.Source

/-! Literal P/Q occurrences resolve to the observer's ordered two columns. -/

namespace Minerva.Verification.Belle.NamedFormula

open Aeneas Aeneas.Std Result

def columns (p q : Str) : Slice Str := ⟨[p, q], by scalar_tac⟩

def columnName (position : Fin 2) : String :=
  if position.val = 0 then "P" else "Q"

def namedColumns (formula : Minerva.Issy.Formula (Fin 2)) : Minerva.Issy.Formula String :=
  formula.substitute (fun position => .atom (columnName position))

def columnWork : Minerva.Issy.Formula (Fin 2) → Nat
  | .atom position => position.val + 2
  | .imp premise consequent => 1 + columnWork premise + columnWork consequent

theorem columns_unique (p q : Str) (distinct : p ≠ q) : (columns p q).val.Nodup := by
  simp [columns, distinct]

/-- Conversion equations are used at each actual leaf; repeated leaves charge
and resolve separately, according to the same ordered vocabulary. -/
theorem columns_resolved [primitives : _root_.Belle.NamedFormula.Primitives]
    (p q : Str) (pOccurrence : primitives.deref "P" = ok p)
    (qOccurrence : primitives.deref "Q" = ok q) (formula : Minerva.Issy.Formula (Fin 2)) :
    Resolved primitives.deref (columns p q) (namedColumns formula) formula (columnWork formula) := by
  induction formula with
  | atom position =>
    have fidelity : primitives.deref (columnName position) = ok (columns p q).val[position.val] := by
      by_cases first : position.val = 0
      · simpa only [columnName, first, ite_true, columns, List.getElem_cons_zero] using pOccurrence
      · have second : position.val = 1 := by omega
        simpa only [columnName, columns, second, Nat.one_ne_zero, ite_false,
          List.getElem_cons_succ, List.getElem_cons_zero] using qOccurrence
    exact Resolved.atom (deref := primitives.deref) (names := columns p q) (columnName position) position fidelity
  | imp premise consequent left right =>
    exact Resolved.implication left right

end Minerva.Verification.Belle.NamedFormula

/-- info: 'Minerva.Verification.Belle.NamedFormula.columns_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.columns_unique
/-- info: 'Minerva.Verification.Belle.NamedFormula.columns_resolved' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.columns_resolved
