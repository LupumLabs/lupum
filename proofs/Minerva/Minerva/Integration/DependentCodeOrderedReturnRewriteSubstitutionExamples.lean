import Minerva.Integration.DependentCodeOrderedReturnRewriteSubstitution

/-! A computed typed image retains source positions and actual whole prefixes.
The separate re-evaluation control keeps support while losing ordered equality. -/

namespace Minerva.Integration.DependentCodeOrderedReturnRewriteSubstitutionExamples

open Minerva.Affect.DependentCode Minerva.Affect.DependentCode.Nested
open Minerva.Affect.ScheduleBank DependentCodeOrderedReturn
open scoped Classical

set_option backward.isDefEq.respectTransparency false

private abbrev ctx : Context := [⟨.ordinal, .root⟩]
private abbrev afterParent : Context := ctx ++ [⟨.ordinal, .root⟩]
private def contextFormed : CtxOK ctx := .append .nil .root
private def afterParentFormed : CtxOK afterParent := .append contextFormed .root
private def annotation : Has ctx .root (.read .tri) := .root
private def innerAnnotation : Has afterParent .root (.read .tri) := .root
private def input : LawfulPackets ctx :=
  (LawfulPackets.nil 1).snoc (f := .ordinal) (r := .root) .root ⟨(1 : Fin 3), (0 : Fin 3)⟩ rfl
private def lastInput : LawfulPackets ctx :=
  (LawfulPackets.nil 1).snoc (f := .ordinal) (r := .root) .root ⟨(1 : Fin 3), (2 : Fin 3)⟩ rfl
private abbrev zero : Expr := .ordinalZero .root
private abbrev last : Expr := .ordinalLast .root
private def data : ScopedSubst ctx.length ctx.length where
  root := ⟨.root, rfl⟩
  images := [⟨last, rfl⟩]
  length := rfl
private def computed : TypedSubst ctx ctx where
  data := data
  sourceFormed := contextFormed
  targetFormed := contextFormed
  rootTyping := .root
  fieldTyping level family origin found := by
    cases level with
    | zero =>
        change some (⟨.ordinal, .root⟩ : FieldDecl) = some ⟨family, origin⟩ at found
        cases Option.some.inj found
        exact .ordinalLast .root
    | succ level => simp [ctx] at found

private abbrev outerCode : Scheduled.Code := .emit 0 zero
private def outerFormed : Scheduled.Formed ctx .ordinal .root outerCode := .emit (.ordinalZero .root)
private def oldField : Has afterParent (.field 0) (.value .ordinal .root) := .field rfl .root
private def parentField : Has afterParent (.field 1) (.value .ordinal .root) := .field rfl .root
private abbrev rowCode : Scheduled.Code :=
  .choice (.choice (.emit 3 (.field 0)) (.emit 1 (.field 1))) (.emit 3 (.field 0))
private def rowFormed : Scheduled.Formed afterParent .ordinal .root rowCode :=
  .choice (.choice (.emit oldField) (.emit parentField)) (.emit oldField)
private def table := InnerTable.canonical (innerFamily := .ordinal)
  annotation outerFormed innerAnnotation rowFormed (pullSnapshot computed input)
private def transported := InnerTable.subst annotation outerFormed innerAnnotation rowFormed computed input table
private def routeA := InnerTable.reassociateThenSubst computed input table
private def routeB := InnerTable.substThenReassociate computed input table
private def comparison := InnerTable.reassociateSubstIso computed input table
private def originalFirst : table.Trace := ⟨.emit, .left (.left .emit)⟩
private def originalThird : table.Trace := ⟨.emit, .right .emit⟩
private def changedFirst : transported.Trace := (InnerTable.tracePullEquiv computed input table).symm originalFirst
private def rewrittenFirst : routeB.Trace := transported.reassociateIso.traceEquiv changedFirst
private def lifted := computed.lift .ordinal .root annotation
private def changedParent := Scheduled.Site.substEquiv outerCode computed.data.root.raw computed.data.image .emit

theorem computed_image_and_retained_lookup :
    (computed.data.lookup (0 : Fin ctx.length)).raw = last ∧
    (computed.data.lookup (0 : Fin ctx.length)).raw ≠ (.field 0 : Expr) ∧
    rowCode.subst lifted.data.root.raw lifted.data.image =
      .choice (.choice (.emit 3 last) (.emit 1 (.field 1))) (.emit 3 last) ∧
    List.map Event.release (siteBank (transported.source changedParent).raw) = [3, 1, 3] ∧
    (routeB.bank.query 3).map (fun trace => (value routeB trace).2.2.val) = [2, 0, 2] ∧
    (routeA.final (comparison.traceEquiv rewrittenFirst)).lookup .ordinal 0 .root rfl =
      input.lookup .ordinal 0 .root rfl ∧
    (routeA.final (comparison.traceEquiv rewrittenFirst)).lookup .ordinal 1 .root rfl =
      ⟨(1 : Fin 3), (0 : Fin 3)⟩ := by
  refine ⟨rfl, ?_, by rfl', by rfl', by rfl', by rfl', by rfl'⟩
  intro same
  cases same

theorem explicit_forward_inverse_paths :
    originalFirst ≠ originalThird ∧
    (InnerTable.tracePullEquiv computed input table.reassociate)
        (comparison.traceEquiv rewrittenFirst) = table.reassociateIso.traceEquiv originalFirst ∧
    comparison.traceEquiv.symm
        ((InnerTable.tracePullEquiv computed input table.reassociate).symm
          (table.reassociateIso.traceEquiv originalFirst)) = rewrittenFirst ∧
    (table.reassociateIso.traceEquiv originalFirst).2 = .left .emit ∧
    (table.reassociateIso.traceEquiv originalThird).2 = .right (.right .emit) := by
  refine ⟨?_, ?_, InnerTable.reassociateSubst_trace_inverse computed input table originalFirst, rfl, rfl⟩
  · intro same
    have children := eq_of_heq (Sigma.mk.inj same).2
    cases children
  · exact (InnerTable.reassociateSubst_trace computed input table changedFirst).trans
      (congrArg table.reassociateIso.traceEquiv
        ((InnerTable.tracePullEquiv computed input table).apply_symm_apply originalFirst))

theorem same_transformed_whole_prefixes (trace : transported.Trace) (depth : Nat) :
    (Supplied.ofInnerTable routeA).prefixSnapshot
        (Supplied.innerTableEquiv routeA
          (comparison.traceEquiv (transported.reassociateIso.traceEquiv trace))) depth =
      (Supplied.ofInnerTable routeB).prefixSnapshot
        (Supplied.innerTableEquiv routeB (transported.reassociateIso.traceEquiv trace)) depth ∧
    routeA.release (comparison.traceEquiv (transported.reassociateIso.traceEquiv trace)) =
      routeB.release (transported.reassociateIso.traceEquiv trace) ∧
    pullSnapshot (lifted.lift .ordinal .root innerAnnotation)
        (routeA.final (comparison.traceEquiv (transported.reassociateIso.traceEquiv trace))) =
      table.reassociate.final (table.reassociateIso.traceEquiv
        (InnerTable.tracePullEquiv computed input table trace)) :=
  ⟨comparison.supplied_prefix _ depth, comparison.release _,
    InnerTable.reassociateSubst_final computed input table trace⟩

/-- This is the cross-context recursive pullback, separate from equality of the
two transformed tables' prefixes above. -/
theorem cross_context_supplied_prefixes : InnerTable.ReassociateSubstPrefix computed input table :=
  InnerTable.reassociateSubst_supplied_prefix computed input table

theorem all_nat_selected_and_displayed (endpoint : Nat) :
    ((selected routeB).query endpoint).map comparison.traceEquiv = (selected routeA).query endpoint ∧
    displayedQuery routeA endpoint = displayedQuery routeB endpoint :=
  ⟨reassociateSubst_selected computed input table endpoint, reassociateSubst_displayed computed input table endpoint⟩

theorem gated_top_level_fallback :
    (.gate 4 rowCode : Scheduled.Code).reassociate = .gate 4 rowCode ∧
    ((.gate 4 rowCode : Scheduled.Code).reassociate).subst lifted.data.root.raw lifted.data.image =
      ((.gate 4 rowCode : Scheduled.Code).subst lifted.data.root.raw lifted.data.image).reassociate ∧
    ∀ site : Scheduled.Site (.gate 4 rowCode),
      (Equiv.cast (congrArg Scheduled.Site
        ((.gate 4 rowCode : Scheduled.Code).reassociate_substitution lifted.data.root.raw lifted.data.image)))
          (Scheduled.Site.substEquiv (Scheduled.Code.gate 4 rowCode).reassociate lifted.data.root.raw lifted.data.image
            ((.gate 4 rowCode : Scheduled.Code).reassociateSites site)) =
        ((.gate 4 rowCode : Scheduled.Code).subst lifted.data.root.raw lifted.data.image).reassociateSites
          (Scheduled.Site.substEquiv (Scheduled.Code.gate 4 rowCode) lifted.data.root.raw lifted.data.image site) :=
  ⟨rfl, Scheduled.Code.reassociate_substitution _ _ _, Scheduled.Code.reassociateSites_substitution _ _ _⟩

private abbrev limitCode : Scheduled.Code := .choice (.emit 0 (.field 0)) (.emit 0 zero)
private abbrev reverseCode : Scheduled.Code := .choice (.emit 0 zero) (.emit 0 (.field 0))
private def limitFormed : Scheduled.Formed afterParent .ordinal .root limitCode :=
  .choice (.emit oldField) (.emit (.ordinalZero .root))
private def reverseFormed : Scheduled.Formed afterParent .ordinal .root reverseCode :=
  .choice (.emit (.ordinalZero .root)) (.emit oldField)
private def reverseProgram : Scheduled.Program afterParent .ordinal .root :=
  ⟨reverseCode, afterParentFormed, innerAnnotation, reverseFormed⟩

private theorem extension_eq {firstCode secondCode : Scheduled.Code}
    (first : Scheduled.Formed afterParent .ordinal .root firstCode)
    (second : Scheduled.Formed afterParent .ordinal .root secondCode) (current : LawfulPackets afterParent)
    (left : Scheduled.Site firstCode) (right : Scheduled.Site secondCode)
    (same : Scheduled.evalSite first current.env () left = Scheduled.evalSite second current.env () right) :
    extendAt innerAnnotation first current left = extendAt innerAnnotation second current right := by
  have complete := (whole_childAt innerAnnotation first current left).trans
    (same.trans (whole_childAt innerAnnotation second current right).symm)
  exact congrArg (extend (family := .ordinal) innerAnnotation current) (eq_of_heq (Sigma.mk.inj complete).2)

private theorem extension_left {firstCode secondCode : Scheduled.Code}
    (first : Scheduled.Formed afterParent .ordinal .root firstCode)
    (second : Scheduled.Formed afterParent .ordinal .root secondCode)
    (current : LawfulPackets afterParent) (site : Scheduled.Site firstCode) :
    extendAt innerAnnotation (.choice first second) current (.left site) =
      extendAt innerAnnotation first current site :=
  extension_eq (.choice first second) first current (.left site) site rfl

private theorem extension_right {firstCode secondCode : Scheduled.Code}
    (first : Scheduled.Formed afterParent .ordinal .root firstCode)
    (second : Scheduled.Formed afterParent .ordinal .root secondCode)
    (current : LawfulPackets afterParent) (site : Scheduled.Site secondCode) :
    extendAt innerAnnotation (.choice first second) current (.right site) =
      extendAt innerAnnotation second current site :=
  extension_eq (.choice first second) second current (.right site) site rfl

private theorem reverse_support (current : LawfulPackets afterParent) (endpoint : Nat) :
    (queryDen (.call (family := .ordinal) innerAnnotation reverseFormed .done) current endpoint).toFinset =
      (queryDen (.call (family := .ordinal) innerAnnotation limitFormed .done) current endpoint).toFinset := by
  rw [← query_one_call, ← query_one_call]
  simp [reverseFormed, limitFormed, reverseCode, limitCode, siteBank, Scheduled.sites,
    Scheduled.Site.release, extension_left, extension_right]
  exact Finset.pair_comm _ _

private def limitForward (current : LawfulPackets ctx) :=
  InnerTable.canonical (innerFamily := .ordinal) annotation outerFormed innerAnnotation limitFormed current
private def limitReverse (current : LawfulPackets ctx) :
    InnerTable (innerFamily := .ordinal) annotation outerFormed innerAnnotation limitFormed current where
  source _ := reverseProgram
  compatible _ endpoint := reverse_support _ endpoint

private def positional : Scheduled.Site limitCode ≃ Scheduled.Site reverseCode where
  toFun site := match site with
    | .left .emit => .left .emit
    | .right .emit => .right .emit
  invFun site := match site with
    | .left .emit => .left .emit
    | .right .emit => .right .emit
  left_inv site := by cases site with | left child => cases child; rfl | right child => cases child; rfl
  right_inv site := by cases site with | left child => cases child; rfl | right child => cases child; rfl

private def pointwise : (limitForward input).RowIso (limitReverse input) where
  child _ := positional
  row_query _ endpoint := by
    change ((siteBank limitCode).query endpoint).map positional = (siteBank reverseCode).query endpoint
    simp [limitCode, reverseCode, siteBank, Scheduled.sites, Scheduled.Site.release, positional]
  packet parent site := by
    cases parent
    cases site with
    | left child => cases child; rfl'
    | right child => cases child; rfl'

theorem limit_support_at_both_snapshots (high : Bool) (endpoint : Nat) :
    let current := if high then lastInput else input
    (queryDen (.call (family := .ordinal) innerAnnotation ((limitReverse current).source .emit).formed .done)
        (parentPrefix (limitReverse current) .emit) endpoint).toFinset =
      (queryDen (.call (family := .ordinal) innerAnnotation ((limitForward current).source .emit).formed .done)
        (parentPrefix (limitForward current) .emit) endpoint).toFinset :=
  (limitReverse _).compatible .emit endpoint

theorem limit_has_positional_certificate :
    Nonempty ((limitForward input).RowIso (limitReverse input)) ∧
    pointwise.child .emit (.left .emit) = .left .emit ∧
    pointwise.child .emit (.right .emit) = .right .emit :=
  ⟨⟨pointwise⟩, rfl, rfl⟩

theorem arbitrary_re_evaluation_rejects_certificate :
    ((limitForward lastInput).bank.query 0).map (fun trace => (value (limitForward lastInput) trace).2.2.val) = [2, 0] ∧
    ((limitReverse lastInput).bank.query 0).map (fun trace => (value (limitReverse lastInput) trace).2.2.val) = [0, 2] ∧
    ¬ Nonempty ((limitForward lastInput).RowIso (limitReverse lastInput)) := by
  refine ⟨by rfl', by rfl', ?_⟩
  rintro ⟨iso⟩
  have queries := iso.row_query .emit 0
  have first : (siteBank ((limitForward lastInput).source .emit).raw).query 0 =
    [.left .emit, .right .emit] := by rfl'
  have second : (siteBank ((limitReverse lastInput).source .emit).raw).query 0 =
    [.left .emit, .right .emit] := by rfl'
  rw [first, second, List.map_cons, List.map_cons, List.map_nil] at queries
  have forced := (List.cons.inj queries).1
  have packet := iso.packet .emit (.left .emit)
  rw [forced] at packet
  have coordinate := congrArg (fun item : Packet .ordinal => item.2.val) packet
  change 0 = 2 at coordinate
  omega

end Minerva.Integration.DependentCodeOrderedReturnRewriteSubstitutionExamples

/- Exact public axiom guards. -/

/-- info: 'Minerva.Integration.DependentCodeOrderedReturnRewriteSubstitutionExamples.computed_image_and_retained_lookup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturnRewriteSubstitutionExamples.computed_image_and_retained_lookup

/-- info: 'Minerva.Integration.DependentCodeOrderedReturnRewriteSubstitutionExamples.explicit_forward_inverse_paths' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturnRewriteSubstitutionExamples.explicit_forward_inverse_paths

/-- info: 'Minerva.Integration.DependentCodeOrderedReturnRewriteSubstitutionExamples.same_transformed_whole_prefixes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturnRewriteSubstitutionExamples.same_transformed_whole_prefixes

/-- info: 'Minerva.Integration.DependentCodeOrderedReturnRewriteSubstitutionExamples.cross_context_supplied_prefixes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturnRewriteSubstitutionExamples.cross_context_supplied_prefixes

/-- info: 'Minerva.Integration.DependentCodeOrderedReturnRewriteSubstitutionExamples.all_nat_selected_and_displayed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturnRewriteSubstitutionExamples.all_nat_selected_and_displayed

/-- info: 'Minerva.Integration.DependentCodeOrderedReturnRewriteSubstitutionExamples.gated_top_level_fallback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturnRewriteSubstitutionExamples.gated_top_level_fallback

/-- info: 'Minerva.Integration.DependentCodeOrderedReturnRewriteSubstitutionExamples.limit_support_at_both_snapshots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturnRewriteSubstitutionExamples.limit_support_at_both_snapshots

/-- info: 'Minerva.Integration.DependentCodeOrderedReturnRewriteSubstitutionExamples.limit_has_positional_certificate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturnRewriteSubstitutionExamples.limit_has_positional_certificate

/-- info: 'Minerva.Integration.DependentCodeOrderedReturnRewriteSubstitutionExamples.arbitrary_re_evaluation_rejects_certificate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturnRewriteSubstitutionExamples.arbitrary_re_evaluation_rejects_certificate
