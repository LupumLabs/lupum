import Minerva.Affect.DependentCode.NestedSuppliedOccurrences

/-! Fixed-outer row rewrites retain both source Programs. Ordered row queries
and whole packets suffice at the same actual parent prefix and annotation.
The certificate is finer than observations after an outer maximum release. -/

namespace Minerva.Affect.DependentCode.Nested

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

structure InnerTable.RowIso
    (table other : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot) where
  child : ∀ parent, Scheduled.Site (table.source parent).raw ≃ Scheduled.Site (other.source parent).raw
  row_query : ∀ parent endpoint,
    ((siteBank (table.source parent).raw).query endpoint).map (child parent) =
      (siteBank (other.source parent).raw).query endpoint
  packet : ∀ parent site,
    Scheduled.evalSite (other.source parent).formed
        (extendAt outerAnnotation outerProducer snapshot parent).env () (child parent site) =
      Scheduled.evalSite (table.source parent).formed
        (extendAt outerAnnotation outerProducer snapshot parent).env () site

variable {table other : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot}

def InnerTable.RowIso.traceEquiv (iso : table.RowIso other) : table.Trace ≃ other.Trace where
  toFun trace := ⟨trace.1, iso.child trace.1 trace.2⟩
  invFun trace := ⟨trace.1, (iso.child trace.1).symm trace.2⟩
  left_inv trace := by cases trace; simp only [Equiv.symm_apply_apply]
  right_inv trace := by cases trace; simp only [Equiv.apply_symm_apply]

theorem InnerTable.RowIso.parent (iso : table.RowIso other) (trace : table.Trace) :
    other.parent (iso.traceEquiv trace) = table.parent trace := rfl

theorem InnerTable.RowIso.query (iso : table.RowIso other) (endpoint : Nat) :
    (table.bank.query endpoint).map iso.traceEquiv = other.bank.query endpoint := by
  change ((Bank.bindSigma (siteBank outerCode) (fun parent => siteBank (table.source parent).raw)).query
    endpoint).map iso.traceEquiv =
      (Bank.bindSigma (siteBank outerCode) (fun parent => siteBank (other.source parent).raw)).query endpoint
  rw [Bank.query_bindSigma, Bank.query_bindSigma, List.map_flatMap]
  apply List.flatMap_congr
  intro parent _
  rw [← iso.row_query parent endpoint, List.map_map, List.map_map]
  rfl

private theorem site_active {code : Scheduled.Code} (site : Scheduled.Site code) (endpoint : Nat) :
    site ∈ (siteBank code).query endpoint ↔ site.release ≤ endpoint := by
  constructor
  · intro member
    obtain ⟨event, retained, released, same⟩ := Bank.mem_query.mp member
    obtain ⟨original, _, rfl⟩ := List.mem_map.mp retained
    change original = site at same
    cases same
    exact released
  · intro released
    exact Bank.mem_query.mpr ⟨⟨site.release, site⟩,
      List.mem_map.mpr ⟨site, Scheduled.mem_sites site, rfl⟩, released, rfl⟩

theorem InnerTable.RowIso.active (iso : table.RowIso other)
    (parent : Scheduled.Site outerCode) (site : Scheduled.Site (table.source parent).raw) (endpoint : Nat) :
    (iso.child parent site).release ≤ endpoint ↔ site.release ≤ endpoint := by
  rw [← site_active, ← iso.row_query, ← site_active]
  simp only [List.mem_map, Equiv.apply_eq_iff_eq]
  constructor
  · rintro ⟨original, member, rfl⟩
    exact member
  · intro member
    exact ⟨site, member, rfl⟩

theorem InnerTable.RowIso.child_release (iso : table.RowIso other)
    (parent : Scheduled.Site outerCode) (site : Scheduled.Site (table.source parent).raw) :
    (iso.child parent site).release = site.release :=
  Nat.le_antisymm ((iso.active parent site _).mpr (Nat.le_refl _))
    ((iso.active parent site _).mp (Nat.le_refl _))

theorem InnerTable.RowIso.release (iso : table.RowIso other) (trace : table.Trace) :
    other.release (iso.traceEquiv trace) = table.release trace :=
  congrArg (max trace.1.release) (iso.child_release trace.1 trace.2)

private theorem extension_eq {context : Context} {family : Family} {origin : Expr}
    {firstCode secondCode : Scheduled.Code} (annotation : Has context origin (.read family.domain))
    (first : Scheduled.Formed context family origin firstCode)
    (second : Scheduled.Formed context family origin secondCode) (current : LawfulPackets context)
    (left : Scheduled.Site firstCode) (right : Scheduled.Site secondCode)
    (same : Scheduled.evalSite first current.env () left = Scheduled.evalSite second current.env () right) :
    extendAt annotation first current left = extendAt annotation second current right := by
  have complete := (whole_childAt annotation first current left).trans
    (same.trans (whole_childAt annotation second current right).symm)
  exact congrArg (extend annotation current) (eq_of_heq (Sigma.mk.inj complete).2)

theorem InnerTable.RowIso.final (iso : table.RowIso other) (trace : table.Trace) :
    other.final (iso.traceEquiv trace) = table.final trace :=
  extension_eq innerAnnotation (other.source trace.1).formed (table.source trace.1).formed
    (extendAt outerAnnotation outerProducer snapshot trace.1) _ _ (iso.packet trace.1 trace.2)

def InnerTable.RowIso.suppliedEquiv (iso : table.RowIso other) :
    (Supplied.ofInnerTable table).Token ≃ (Supplied.ofInnerTable other).Token :=
  (Supplied.innerTableEquiv table).symm.trans
    (iso.traceEquiv.trans (Supplied.innerTableEquiv other))

theorem InnerTable.RowIso.supplied_query (iso : table.RowIso other) (endpoint : Nat) :
    (((Supplied.ofInnerTable table).bank).query endpoint).map iso.suppliedEquiv =
      ((Supplied.ofInnerTable other).bank).query endpoint := by
  rw [← Supplied.innerTable_query, List.map_map, ← Supplied.innerTable_query, ← iso.query,
    List.map_map]
  rfl

theorem InnerTable.RowIso.supplied_prefix (iso : table.RowIso other) (trace : table.Trace) (depth : Nat) :
    (Supplied.ofInnerTable other).prefixSnapshot
        (Supplied.innerTableEquiv other (iso.traceEquiv trace)) depth =
      (Supplied.ofInnerTable table).prefixSnapshot (Supplied.innerTableEquiv table trace) depth := by
  cases depth with
  | zero => rfl
  | succ depth =>
      cases depth with
      | zero => rfl
      | succ depth => exact iso.final trace

end Minerva.Affect.DependentCode.Nested

namespace Minerva.Affect.DependentCode.Scheduled

open Minerva.Affect.ScheduleBank Nested

set_option backward.isDefEq.respectTransparency false

def Code.reassociate : Code → Code
  | .choice (.choice first second) third => .choice first (.choice second third)
  | code => code

def Code.reassociateSites (code : Code) : Site code ≃ Site code.reassociate :=
  match code with
  | .choice (.choice _ _) _ =>
      { toFun := fun site => match site with
          | .left (.left inner) => .left inner
          | .left (.right inner) => .right (.left inner)
          | .right inner => .right (.right inner)
        invFun := fun site => match site with
          | .left inner => .left (.left inner)
          | .right (.left inner) => .left (.right inner)
          | .right (.right inner) => .right inner
        left_inv := by intro site; cases site with
                      | left inner => cases inner <;> rfl
                      | right inner => rfl
        right_inv := by intro site; cases site with
                       | left inner => rfl
                       | right inner => cases inner <;> rfl }
  | .empty | .emit _ _ | .gate _ _ | .joinCaptured _ => Equiv.refl _
  | .choice .empty _ | .choice (.emit _ _) _ | .choice (.gate _ _) _ |
      .choice (.joinCaptured _) _ => Equiv.refl _

def Formed.reassociate {ctx : Context} {family : Family} {origin : Expr} {code : Code}
    (formed : Formed ctx family origin code) : Formed ctx family origin code.reassociate :=
  match formed with
  | .choice (.choice first second) third => .choice first (.choice second third)
  | .empty => .empty
  | .emit value => .emit value
  | .gate child => .gate child
  | .joinCaptured children => .joinCaptured children
  | .choice .empty second => .choice .empty second
  | .choice (.emit value) second => .choice (.emit value) second
  | .choice (.gate child) second => .choice (.gate child) second
  | .choice (.joinCaptured children) second => .choice (.joinCaptured children) second

def Program.reassociate {ctx : Context} {family : Family} {origin : Expr}
    (program : Program ctx family origin) : Program ctx family origin :=
  ⟨program.raw.reassociate, program.context, program.originTyping, program.formed.reassociate⟩

theorem Code.reassociate_bank (code : Code) :
    Bank.map code.reassociateSites (siteBank code) = siteBank code.reassociate := by
  cases code with
  | choice first third =>
      cases first <;> simp [Code.reassociate, Code.reassociateSites, siteBank, sites,
        Bank.map, List.map_append, List.map_map, Function.comp_def, List.append_assoc, Site.release,
        Equiv.coe_fn_mk]
  | empty => exact Bank.map_id _
  | emit release expression => exact Bank.map_id _
  | gate release child => exact Bank.map_id _
  | joinCaptured children => exact Bank.map_id _

theorem Formed.reassociate_packet {ctx : Context} {family : Family} {origin : Expr} {code : Code}
    {carrier : Type} (formed : Formed ctx family origin code) (env : BareEnv ctx carrier)
    (state : carrier) (site : Site code) :
    evalSite formed.reassociate env state (code.reassociateSites site) = evalSite formed env state site := by
  cases formed with
  | choice first third =>
      cases first <;> cases site with
      | left inner => cases inner <;> rfl
      | right inner => rfl
  | empty => cases site
  | emit value => rfl
  | gate child => rfl
  | joinCaptured children => rfl

end Minerva.Affect.DependentCode.Scheduled

namespace Minerva.Affect.DependentCode.Nested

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

private theorem reassociate_query {context : Context} {family : Family} {origin : Expr}
    (annotation : Has context origin (.read family.domain)) (program : Scheduled.Program context family origin)
    (current : LawfulPackets context) (endpoint : Nat) :
    queryDen (.call annotation program.reassociate.formed .done) current endpoint =
      queryDen (.call annotation program.formed .done) current endpoint := by
  rw [← query_one_call, ← query_one_call]
  change ((siteBank program.raw.reassociate).query endpoint).map
      (extendAt annotation program.formed.reassociate current) =
    ((siteBank program.raw).query endpoint).map (extendAt annotation program.formed current)
  rw [← program.raw.reassociate_bank, Bank.query_map, List.map_map]
  apply List.map_congr_left
  intro site _
  exact extension_eq annotation program.reassociate.formed program.formed current _ _
    (program.formed.reassociate_packet current.env () site)

def InnerTable.reassociate
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot) :
    InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot where
  source parent := (table.source parent).reassociate
  compatible parent endpoint :=
    (congrArg List.toFinset (reassociate_query innerAnnotation (table.source parent)
      (extendAt outerAnnotation outerProducer snapshot parent) endpoint)).trans
      (table.compatible parent endpoint)

def InnerTable.reassociateIso
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot) :
    table.RowIso table.reassociate where
  child parent := (table.source parent).raw.reassociateSites
  row_query parent endpoint := by
    exact (Bank.query_map _ _ endpoint).symm.trans
      (congrArg (fun bank => bank.query endpoint) (table.source parent).raw.reassociate_bank)
  packet parent site := (table.source parent).formed.reassociate_packet _ () site

end Minerva.Affect.DependentCode.Nested

/- Exact public axiom guards. -/

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.RowIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.RowIso

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.RowIso.traceEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.RowIso.traceEquiv

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.RowIso.parent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.RowIso.parent

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.RowIso.query' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.RowIso.query

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.RowIso.active' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.RowIso.active

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.RowIso.child_release' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.RowIso.child_release

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.RowIso.release' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.RowIso.release

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.RowIso.final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.RowIso.final

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.RowIso.suppliedEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.RowIso.suppliedEquiv

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.RowIso.supplied_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.RowIso.supplied_query

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.RowIso.supplied_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.RowIso.supplied_prefix

/-- info: 'Minerva.Affect.DependentCode.Scheduled.Code.reassociate' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.Code.reassociate

/-- info: 'Minerva.Affect.DependentCode.Scheduled.Code.reassociateSites' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.Code.reassociateSites

/-- info: 'Minerva.Affect.DependentCode.Scheduled.Formed.reassociate' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.Formed.reassociate

/-- info: 'Minerva.Affect.DependentCode.Scheduled.Program.reassociate' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.Program.reassociate

/-- info: 'Minerva.Affect.DependentCode.Scheduled.Code.reassociate_bank' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.Code.reassociate_bank

/-- info: 'Minerva.Affect.DependentCode.Scheduled.Formed.reassociate_packet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.Formed.reassociate_packet

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.reassociate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.reassociate

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.reassociateIso' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.reassociateIso
