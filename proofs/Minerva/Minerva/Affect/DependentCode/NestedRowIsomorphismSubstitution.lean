import Minerva.Affect.DependentCode.NestedRowIsomorphism
import Minerva.Affect.DependentCode.NestedSuppliedOccurrenceSubstitution

/-! The two actual reassociation and typed-substitution routes retain their
source Programs. Raw-code casts compare positions, not formation records. -/

namespace Minerva.Affect.DependentCode.Scheduled

open Minerva.Affect.ScheduleBank Nested

set_option backward.isDefEq.respectTransparency false

theorem Code.reassociate_substitution (code : Code) (rootImage : Expr) (image : Nat → Expr) :
    code.reassociate.subst rootImage image = (code.subst rootImage image).reassociate := by
  cases code with
  | choice first third =>
      cases first <;> simp only [Code.reassociate, Code.subst_empty, Code.subst_emit,
        Code.subst_choice, Code.subst_gate, Code.subst_joinCaptured]
  | empty => simp only [Code.reassociate, Code.subst_empty]
  | emit release expression => simp only [Code.reassociate, Code.subst_emit]
  | gate release child => simp only [Code.reassociate, Code.subst_gate]
  | joinCaptured children => simp only [Code.reassociate, Code.subst_joinCaptured]

private theorem reassociate_sites (code : Code) :
    (sites code).map code.reassociateSites = sites code.reassociate := by
  have bank := congrArg (List.map Event.value) code.reassociate_bank
  simp only [siteBank, Bank.map, List.map_map, Function.comp_def] at bank
  exact bank.trans (List.map_id _)

private theorem sites_cast {first second : Code} (same : first = second) :
    (sites first).map (Equiv.cast (congrArg Site same)) = sites second := by
  cases same
  exact List.map_id _

theorem Code.reassociateSites_substitution (code : Code) (rootImage : Expr) (image : Nat → Expr)
    (site : Site code) :
    (Equiv.cast (congrArg Site (code.reassociate_substitution rootImage image)))
        (Site.substEquiv code.reassociate rootImage image (code.reassociateSites site)) =
      (code.subst rootImage image).reassociateSites (Site.substEquiv code rootImage image site) := by
  have first := congrArg (List.map (Equiv.cast (congrArg Site
    (code.reassociate_substitution rootImage image))))
    (sites_substitution code.reassociate rootImage image)
  rw [sites_cast (code.reassociate_substitution rootImage image)] at first
  rw [← reassociate_sites code, List.map_map, List.map_map] at first
  have second := congrArg (List.map (code.subst rootImage image).reassociateSites)
    (sites_substitution code rootImage image)
  rw [reassociate_sites, List.map_map] at second
  exact List.map_inj_left.mp (first.trans second.symm) site (mem_sites site)

theorem Code.reassociateSites_substitution_inverse (code : Code) (rootImage : Expr) (image : Nat → Expr)
    (site : Site (code.subst rootImage image).reassociate) :
    (Site.substEquiv code.reassociate rootImage image).symm
        ((Equiv.cast (congrArg Site (code.reassociate_substitution rootImage image))).symm site) =
      code.reassociateSites ((Site.substEquiv code rootImage image).symm
        ((code.subst rootImage image).reassociateSites.symm site)) := by
  apply (Site.substEquiv code.reassociate rootImage image).injective
  apply (Equiv.cast (congrArg Site (code.reassociate_substitution rootImage image))).injective
  simp only [Equiv.apply_symm_apply, Code.reassociateSites_substitution]

end Minerva.Affect.DependentCode.Scheduled

namespace Minerva.Affect.DependentCode.Nested

open Minerva.Affect.ScheduleBank
open scoped Classical

set_option backward.isDefEq.respectTransparency false

variable {source target : Context} {outerFamily innerFamily : Family}
  {outerOrigin innerOrigin : Expr} {outerCode innerCode : Scheduled.Code}
  {outerAnnotation : Has target outerOrigin (.read outerFamily.domain)}
  {outerProducer : Scheduled.Formed target outerFamily outerOrigin outerCode}
  {innerAnnotation : Has (target ++ [⟨outerFamily, outerOrigin⟩]) innerOrigin (.read innerFamily.domain)}
  {prescribed : Scheduled.Formed (target ++ [⟨outerFamily, outerOrigin⟩]) innerFamily innerOrigin innerCode}

def InnerTable.reassociateThenSubst (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed (pullSnapshot σ snapshot)) :=
  InnerTable.subst outerAnnotation outerProducer innerAnnotation prescribed σ snapshot table.reassociate

def InnerTable.substThenReassociate (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed (pullSnapshot σ snapshot)) :=
  (InnerTable.subst outerAnnotation outerProducer innerAnnotation prescribed σ snapshot table).reassociate

private theorem siteBank_cast {first second : Scheduled.Code} (same : first = second) :
    Bank.map (Equiv.cast (congrArg Scheduled.Site same)) (siteBank first) = siteBank second := by
  cases same
  exact Bank.map_id _

private theorem evalSite_cast {ctx : Context} {family : Family} {origin : Expr}
    {firstCode secondCode : Scheduled.Code} (same : firstCode = secondCode)
    (first : Scheduled.Formed ctx family origin firstCode)
    (second : Scheduled.Formed ctx family origin secondCode) (env : BareEnv ctx Unit)
    (site : Scheduled.Site secondCode) :
    Scheduled.evalSite first env () ((Equiv.cast (congrArg Scheduled.Site same)).symm site) =
      Scheduled.evalSite second env () site := by
  cases same
  exact Scheduled.evalSite_coherent first second env () site

def InnerTable.reassociateSubstIso (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed (pullSnapshot σ snapshot)) :
    (InnerTable.substThenReassociate σ snapshot table).RowIso
      (InnerTable.reassociateThenSubst σ snapshot table) where
  child parent :=
    let original := (Scheduled.Site.substEquiv outerCode σ.data.root.raw σ.data.image).symm parent
    let lifted := σ.lift outerFamily outerOrigin outerAnnotation
    (Equiv.cast (congrArg Scheduled.Site
      ((table.source original).raw.reassociate_substitution lifted.data.root.raw lifted.data.image))).symm
  row_query parent endpoint := by
    let original := (Scheduled.Site.substEquiv outerCode σ.data.root.raw σ.data.image).symm parent
    let lifted := σ.lift outerFamily outerOrigin outerAnnotation
    exact (Bank.query_map _ _ endpoint).symm.trans
      (congrArg (fun bank => bank.query endpoint) (siteBank_cast
        ((table.source original).raw.reassociate_substitution lifted.data.root.raw lifted.data.image).symm))
  packet parent site := by
    let original := (Scheduled.Site.substEquiv outerCode σ.data.root.raw σ.data.image).symm parent
    let lifted := σ.lift outerFamily outerOrigin outerAnnotation
    exact evalSite_cast
      ((table.source original).raw.reassociate_substitution lifted.data.root.raw lifted.data.image)
      _ _ _ site

theorem InnerTable.reassociateSubst_trace (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed (pullSnapshot σ snapshot))
    (trace : (InnerTable.subst outerAnnotation outerProducer innerAnnotation prescribed σ snapshot table).Trace) :
    InnerTable.tracePullEquiv σ snapshot table.reassociate
        ((InnerTable.reassociateSubstIso σ snapshot table).traceEquiv
          ((InnerTable.subst outerAnnotation outerProducer innerAnnotation prescribed σ snapshot table).reassociateIso.traceEquiv trace)) =
      table.reassociateIso.traceEquiv (InnerTable.tracePullEquiv σ snapshot table trace) := by
  rcases trace with ⟨parent, site⟩
  let original := (Scheduled.Site.substEquiv outerCode σ.data.root.raw σ.data.image).symm parent
  let lifted := σ.lift outerFamily outerOrigin outerAnnotation
  change (⟨original, _⟩ : table.reassociate.Trace) = ⟨original, _⟩
  apply congrArg (Sigma.mk original)
  exact ((table.source original).raw.reassociateSites_substitution_inverse
    lifted.data.root.raw lifted.data.image
    (((table.source original).raw.subst lifted.data.root.raw lifted.data.image).reassociateSites site)).trans
      (congrArg (fun child => (table.source original).raw.reassociateSites
        ((Scheduled.Site.substEquiv (table.source original).raw lifted.data.root.raw lifted.data.image).symm child))
          (((table.source original).raw.subst lifted.data.root.raw lifted.data.image).reassociateSites.symm_apply_apply site))

theorem InnerTable.reassociateSubst_trace_inverse
    (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed (pullSnapshot σ snapshot))
    (trace : table.Trace) :
    (InnerTable.reassociateSubstIso σ snapshot table).traceEquiv.symm
        ((InnerTable.tracePullEquiv σ snapshot table.reassociate).symm (table.reassociateIso.traceEquiv trace)) =
      (InnerTable.subst outerAnnotation outerProducer innerAnnotation prescribed σ snapshot table).reassociateIso.traceEquiv
        ((InnerTable.tracePullEquiv σ snapshot table).symm trace) := by
  apply (InnerTable.reassociateSubstIso σ snapshot table).traceEquiv.injective
  apply (InnerTable.tracePullEquiv σ snapshot table.reassociate).injective
  simp only [Equiv.apply_symm_apply, InnerTable.reassociateSubst_trace]

theorem InnerTable.reassociateSubst_final (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed (pullSnapshot σ snapshot))
    (trace : (InnerTable.subst outerAnnotation outerProducer innerAnnotation prescribed σ snapshot table).Trace) :
    pullSnapshot ((σ.lift outerFamily outerOrigin outerAnnotation).lift innerFamily innerOrigin innerAnnotation)
      ((InnerTable.reassociateThenSubst σ snapshot table).final
        ((InnerTable.reassociateSubstIso σ snapshot table).traceEquiv
          ((InnerTable.subst outerAnnotation outerProducer innerAnnotation prescribed σ snapshot table).reassociateIso.traceEquiv trace))) =
      table.reassociate.final (table.reassociateIso.traceEquiv
        (InnerTable.tracePullEquiv σ snapshot table trace)) := by
  exact (InnerTable.final_substitution σ snapshot table.reassociate _).trans
    (congrArg table.reassociate.final (InnerTable.reassociateSubst_trace σ snapshot table trace))

/-- The exact all-depth assertion retains the actual recursive substitution and
its inverse token transport. -/
def InnerTable.ReassociateSubstPrefix
    (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed (pullSnapshot σ snapshot)) : Prop :=
  ∀ (trace : (InnerTable.subst outerAnnotation outerProducer innerAnnotation prescribed σ snapshot table).Trace)
    (depth : Nat),
    let supplied := Supplied.ofInnerTable table.reassociate
    let original := Supplied.innerTableEquiv table.reassociate
      (InnerTable.tracePullEquiv σ snapshot table.reassociate
        ((InnerTable.reassociateSubstIso σ snapshot table).traceEquiv
          ((InnerTable.subst outerAnnotation outerProducer innerAnnotation prescribed σ snapshot table).reassociateIso.traceEquiv trace)))
    pullSnapshot (Supplied.prefixTable (.call outerAnnotation outerProducer (.call innerAnnotation prescribed .done)) σ depth)
        ((supplied.subst σ snapshot).prefixSnapshot
          ((supplied.tokenPullEquiv σ snapshot).symm original) depth) =
      supplied.prefixSnapshot (Supplied.innerTableEquiv table.reassociate
        (table.reassociateIso.traceEquiv (InnerTable.tracePullEquiv σ snapshot table trace))) depth

/-- Existing recursive transport follows the original occurrence reached by the
comparison square without identifying formation records. -/
theorem InnerTable.reassociateSubst_supplied_prefix
    (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed (pullSnapshot σ snapshot)) :
    InnerTable.ReassociateSubstPrefix σ snapshot table := by
  intro trace depth
  dsimp only
  rw [Supplied.prefix_substitution, Equiv.apply_symm_apply, InnerTable.reassociateSubst_trace]

end Minerva.Affect.DependentCode.Nested

/- Exact public axiom guards. -/

/-- info: 'Minerva.Affect.DependentCode.Scheduled.Code.reassociate_substitution' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.Code.reassociate_substitution

/-- info: 'Minerva.Affect.DependentCode.Scheduled.Code.reassociateSites_substitution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.Code.reassociateSites_substitution

/-- info: 'Minerva.Affect.DependentCode.Scheduled.Code.reassociateSites_substitution_inverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.Code.reassociateSites_substitution_inverse

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.reassociateThenSubst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.reassociateThenSubst

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.substThenReassociate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.substThenReassociate

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.reassociateSubstIso' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.reassociateSubstIso

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.reassociateSubst_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.reassociateSubst_trace

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.reassociateSubst_trace_inverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.reassociateSubst_trace_inverse

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.reassociateSubst_final' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.reassociateSubst_final

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.ReassociateSubstPrefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.ReassociateSubstPrefix

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.reassociateSubst_supplied_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.reassociateSubst_supplied_prefix
