import Minerva.Affect.DependentCode.NestedRowIsomorphismSubstitution
import Minerva.Integration.DependentCodeOrderedReturnRewrites

/-! Selected and displayed returns compare the two actual transformed source
routes at one common snapshot. No arbitrary selected re-evaluation is used. -/

namespace Minerva.Integration.DependentCodeOrderedReturn

open Minerva.Affect.DependentCode Minerva.Affect.DependentCode.Nested

variable {source target : Context} {outerFamily innerFamily : Family}
  {outerOrigin innerOrigin : Expr} {outerCode innerCode : Scheduled.Code}
  {outerAnnotation : Has target outerOrigin (.read outerFamily.domain)}
  {outerProducer : Scheduled.Formed target outerFamily outerOrigin outerCode}
  {innerAnnotation : Has (target ++ [⟨outerFamily, outerOrigin⟩]) innerOrigin (.read innerFamily.domain)}
  {prescribed : Scheduled.Formed (target ++ [⟨outerFamily, outerOrigin⟩]) innerFamily innerOrigin innerCode}

theorem reassociateSubst_selected (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed (pullSnapshot σ snapshot))
    (endpoint : Nat) :
    ((selected (InnerTable.substThenReassociate σ snapshot table)).query endpoint).map
        (InnerTable.reassociateSubstIso σ snapshot table).traceEquiv =
      (selected (InnerTable.reassociateThenSubst σ snapshot table)).query endpoint :=
  rowIso_selected_query (InnerTable.reassociateSubstIso σ snapshot table) endpoint

theorem reassociateSubst_displayed (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed (pullSnapshot σ snapshot))
    (endpoint : Nat) :
    displayedQuery (InnerTable.reassociateThenSubst σ snapshot table) endpoint =
      displayedQuery (InnerTable.substThenReassociate σ snapshot table) endpoint :=
  rowIso_displayedQuery (InnerTable.reassociateSubstIso σ snapshot table) endpoint

end Minerva.Integration.DependentCodeOrderedReturn

/- Exact public axiom guards. -/

/-- info: 'Minerva.Integration.DependentCodeOrderedReturn.reassociateSubst_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturn.reassociateSubst_selected

/-- info: 'Minerva.Integration.DependentCodeOrderedReturn.reassociateSubst_displayed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturn.reassociateSubst_displayed
