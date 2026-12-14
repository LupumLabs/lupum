import Minerva.Integration.DependentCodeOrderedReturn
import Minerva.Affect.DependentCode.NestedRowIsomorphism

/-! Fixed-outer row certificates transport actual selected occurrences and the
complete ordered displayed return. Neither source Programs nor replay
certificates are identified by their common observations. -/

namespace Minerva.Integration.DependentCodeOrderedReturn

open Minerva.Affect.DependentCode Minerva.Affect.DependentCode.Nested
open Minerva.Affect.ScheduleBank
open scoped Classical

set_option backward.isDefEq.respectTransparency false

variable {ctx : Context} {outerFamily innerFamily : Family} {outerOrigin innerOrigin : Expr}
  {outerCode innerCode : Scheduled.Code}
  {outerAnnotation : Has ctx outerOrigin (.read outerFamily.domain)}
  {outerProducer : Scheduled.Formed ctx outerFamily outerOrigin outerCode}
  {innerAnnotation : Has (ctx ++ [⟨outerFamily, outerOrigin⟩]) innerOrigin (.read innerFamily.domain)}
  {prescribed : Scheduled.Formed (ctx ++ [⟨outerFamily, outerOrigin⟩]) innerFamily innerOrigin innerCode}
  {snapshot : LawfulPackets ctx}
  {table other : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot}

theorem rowIso_parentBank (_iso : table.RowIso other) : parentBank other = parentBank table := rfl

theorem rowIso_value (iso : table.RowIso other) (trace : table.Trace) :
    value other (iso.traceEquiv trace) = value table trace := by
  change (parentValue table trace.1,
    Scheduled.evalSite (other.source trace.1).formed (parentPrefix table trace.1).env ()
      (iso.child trace.1 trace.2)) = value table trace
  exact congrArg (Prod.mk (parentValue table trace.1)) (iso.packet trace.1 trace.2)

theorem rowIso_survives (_iso : table.RowIso other) (trace : table.Trace) :
    Survives other (_iso.traceEquiv trace) ↔ Survives table trace := Iff.rfl

theorem rowIso_selected_query (iso : table.RowIso other) (endpoint : Nat) :
    ((selected table).query endpoint).map iso.traceEquiv = (selected other).query endpoint := by
  exact OrderedReturnKernel.SourceView.selected_query_map (parentBank table) table.bank other.bank
    (value table) (value other) Prod.fst Prod.fst iso.traceEquiv
    (fun trace => congrArg Prod.fst (rowIso_value iso trace)) endpoint (iso.query endpoint)

theorem rowIso_selected_values (iso : table.RowIso other) (endpoint : Nat) :
    ((selected other).query endpoint).map (value other) =
      ((selected table).query endpoint).map (value table) := by
  rw [← rowIso_selected_query iso, List.map_map]
  apply List.map_congr_left
  intro trace _
  exact rowIso_value iso trace

private theorem displayed_values
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot) (endpoint : Nat) :
    (displayedQuery table endpoint).map Subtype.val =
      ((selected table).query endpoint).map (value table) := by
  unfold displayedQuery display
  exact OrderedReturnKernel.SourceView.displayedQuery_values _ _ _ _ _ _

theorem rowIso_displayedQuery (iso : table.RowIso other) (endpoint : Nat) :
    displayedQuery other endpoint = displayedQuery table endpoint := by
  apply List.map_injective_iff.mpr Subtype.val_injective
  exact (displayed_values other endpoint).trans
    ((rowIso_selected_values iso endpoint).trans (displayed_values table endpoint).symm)

theorem reassociate_returns
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot) (endpoint : Nat) :
    ((selected table).query endpoint).map table.reassociateIso.traceEquiv =
        (selected table.reassociate).query endpoint ∧
      displayedQuery table.reassociate endpoint = displayedQuery table endpoint :=
  ⟨rowIso_selected_query table.reassociateIso endpoint, rowIso_displayedQuery table.reassociateIso endpoint⟩

end Minerva.Integration.DependentCodeOrderedReturn

/- Exact public axiom guards. -/

/-- info: 'Minerva.Integration.DependentCodeOrderedReturn.rowIso_parentBank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturn.rowIso_parentBank

/-- info: 'Minerva.Integration.DependentCodeOrderedReturn.rowIso_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturn.rowIso_value

/-- info: 'Minerva.Integration.DependentCodeOrderedReturn.rowIso_survives' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturn.rowIso_survives

/-- info: 'Minerva.Integration.DependentCodeOrderedReturn.rowIso_selected_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturn.rowIso_selected_query

/-- info: 'Minerva.Integration.DependentCodeOrderedReturn.rowIso_selected_values' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturn.rowIso_selected_values

/-- info: 'Minerva.Integration.DependentCodeOrderedReturn.rowIso_displayedQuery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturn.rowIso_displayedQuery

/-- info: 'Minerva.Integration.DependentCodeOrderedReturn.reassociate_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturn.reassociate_returns
