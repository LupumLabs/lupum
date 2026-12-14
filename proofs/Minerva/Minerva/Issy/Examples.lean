import Minerva.Issy.Interpretation

namespace Minerva.Issy.Examples

private abbrev p : Formula Unit := .atom ()
private abbrev atoms (_ : Unit) := Nat
private def first : Derivation [p, p] p := .hypothesis .here
private def second : Derivation [p, p] p := .hypothesis (.there .here)
private def outer : Environment atoms [p] :=
  Environment.extend (p := p) (Environment.empty atoms) (9 : Nat)
private def environment : Environment atoms [p, p] := Environment.extend (p := p) outer (7 : Nat)

theorem repeated_formulas_retain_distinct_witnesses :
    first.interpret atoms environment = (7 : Nat) ∧ second.interpret atoms environment = (9 : Nat) := ⟨rfl, rfl⟩

/-- Introducing an equal-typed binder does not capture the earlier hypothesis. -/
theorem introduction_preserves_outer_witness :
    (Derivation.introduce second).interpret atoms outer (7 : Nat) = (9 : Nat) := rfl

theorem substitution_preserves_outer_witness :
    (second.instantiate (.hypothesis .here)).interpret atoms outer = (9 : Nat) := rfl

end Minerva.Issy.Examples

/-- info: 'Minerva.Issy.Examples.repeated_formulas_retain_distinct_witnesses' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Issy.Examples.repeated_formulas_retain_distinct_witnesses

/-- info: 'Minerva.Issy.Examples.introduction_preserves_outer_witness' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Issy.Examples.introduction_preserves_outer_witness

/-- info: 'Minerva.Issy.Examples.substitution_preserves_outer_witness' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Issy.Examples.substitution_preserves_outer_witness
