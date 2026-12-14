import Minerva.Verification.Belle.Interpretation
import Minerva.Verification.Belle.Columns
import Minerva.Verification.Issy.SharedBoundsNativeObservation

/-! The production named compiler discharges the observer's formula premise. -/

namespace Minerva.Verification.Belle.NamedFormula

open Aeneas Aeneas.Std Result
open belle_named_formula
open Minerva.Verification.Issy.SharedBoundsNativeObservation

def columnVocabulary (p q : Str) (work : Usize) : belle.interpretation.Vocabulary :=
  ⟨columns p q, work⟩

theorem columns_interpret_returned [primitives : _root_.Belle.NamedFormula.Primitives]
    (source : belle.formula.Formula) (p q : Str) (vocabularyWork : Usize)
    (before after : Slice intuit.formula.Node) (limits : intuit.error.Limits)
    (formula : Minerva.Issy.Formula (Fin 2)) (owner : belle.interpretation.Interpretation)
    (distinct : p ≠ q) (admitted : Admitted source)
    (sourceNames : decoded source = namedColumns formula)
    (pOccurrence : primitives.deref "P" = ok p) (qOccurrence : primitives.deref "Q" = ok q)
    (returned : belle.interpretation.Subject.interpret (.Formula source)
      (columnVocabulary p q vocabularyWork) before limits = ok (.Ok owner, after)) :
    FormulaInterpretation source (columnVocabulary p q vocabularyWork) before after formula
      (columnWork formula) owner := by
  have resolved := columns_resolved p q pOccurrence qOccurrence formula
  rw [← sourceNames] at resolved
  exact interpret_formula_returned source (columnVocabulary p q vocabularyWork) before after limits
    formula (columnWork formula) owner (columns_unique p q distinct) admitted resolved returned

/-- The quantified validity/nonempty proof arguments cannot add semantics.
They select the root whose meaning the actual compiler already established. -/
theorem columns_formula_contact [primitives : _root_.Belle.NamedFormula.Primitives]
    (source : belle.formula.Formula) (p q : Str) (vocabularyWork : Usize)
    (before after : Slice intuit.formula.Node) (limits : intuit.error.Limits)
    (formula : Minerva.Issy.Formula (Fin 2)) (owner : belle.interpretation.Interpretation)
    (distinct : p ≠ q) (admitted : Admitted source)
    (sourceNames : decoded source = namedColumns formula)
    (pOccurrence : primitives.deref "P" = ok p) (qOccurrence : primitives.deref "Q" = ok q)
    (returned : belle.interpretation.Subject.interpret (.Formula source)
      (columnVocabulary p q vocabularyWork) before limits = ok (.Ok owner, after)) :
    CanonicalFormulaContact owner.formula.nodes (Minerva.Integration.IssyIntuit.embed formula) := by
  have compiled := columns_interpret_returned source p q vocabularyWork before after limits formula owner
    distinct admitted sourceNames pOccurrence qOccurrence returned
  intro valid nonempty
  exact compiled.rootMeaning

/-- Successful production work consists of two node traversals plus precisely
one comparison for each vocabulary entry reached at each atom occurrence. -/
theorem interpret_work_exact [primitives : _root_.Belle.NamedFormula.Primitives]
    (source : belle.formula.Formula) (vocabulary : belle.interpretation.Vocabulary)
    (before after : Slice intuit.formula.Node) (limits : intuit.error.Limits)
    (target : Minerva.Issy.Formula (Fin vocabulary.names.val.length)) (work : Nat)
    (owner : belle.interpretation.Interpretation)
    (unique : vocabulary.names.val.Nodup) (admitted : Admitted source)
    (resolved : Resolved primitives.deref vocabulary.names (decoded source) target work)
    (returned : belle.interpretation.Subject.interpret (.Formula source) vocabulary before limits =
      ok (.Ok owner, after)) :
    owner.work.val = 2 * source.nodes.val + comparisonWork target := by
  have compiled := interpret_formula_returned source vocabulary before after limits target work owner
    unique admitted resolved returned
  have := resolved_work_exact resolved
  have := (admitted_measures source admitted).1
  have := compiled.charged
  omega

end Minerva.Verification.Belle.NamedFormula

/-- info: 'Minerva.Verification.Belle.NamedFormula.columns_interpret_returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.columns_interpret_returned
/-- info: 'Minerva.Verification.Belle.NamedFormula.columns_formula_contact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.columns_formula_contact
/-- info: 'Minerva.Verification.Belle.NamedFormula.interpret_work_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.interpret_work_exact
