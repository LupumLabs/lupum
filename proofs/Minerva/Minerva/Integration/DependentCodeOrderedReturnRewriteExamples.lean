import Minerva.Integration.DependentCodeOrderedReturnRewrites

/-! Ordered duplicate rows, parent incidence and maximum masking delimit the
fixed-outer certificate. Source reassociation does not identify raw replay. -/

namespace Minerva.Integration.DependentCodeOrderedReturnRewriteExamples

open Minerva.Affect.DependentCode Minerva.Affect.DependentCode.Nested
open Minerva.Affect.ScheduleBank DependentCodeOrderedReturn
open scoped Classical

set_option backward.isDefEq.respectTransparency false

private def initial : LawfulPackets [] := .nil 1
private abbrev afterParent : Context := [⟨.ordinal, .root⟩]
private def contextFormed : CtxOK afterParent := .append .nil .root
private def outerAnnotation : Has [] .root (.read .tri) := .root
private def annotation : Has afterParent .root (.read .tri) := .root
private abbrev zero : Expr := .ordinalZero .root
private abbrev last : Expr := .ordinalLast .root
private abbrev parents (release : Nat) : Scheduled.Code :=
  .choice (.emit release zero) (.emit release zero)
private def parentsFormed (release : Nat) : Scheduled.Formed [] .ordinal .root (parents release) :=
  .choice (.emit (.ordinalZero .root)) (.emit (.ordinalZero .root))
private def emission (release : Nat) (high : Bool) : Scheduled.Program afterParent .ordinal .root :=
  if high then ⟨.emit release last, contextFormed, annotation, .emit (.ordinalLast .root)⟩
  else ⟨.emit release zero, contextFormed, annotation, .emit (.ordinalZero .root)⟩
private def choice (first second : Scheduled.Program afterParent .ordinal .root) :
    Scheduled.Program afterParent .ordinal .root :=
  ⟨.choice first.raw second.raw, first.context, first.originTyping, .choice first.formed second.formed⟩
private abbrev single := emission 2 false
private abbrev double := choice single single
private abbrev pair := choice (emission 2 false) (emission 2 true)
private abbrev reversed := choice (emission 2 true) (emission 2 false)
private abbrev triple := choice (choice (emission 3 false) (emission 1 true)) (emission 3 false)
private abbrev masked (swapped : Bool) :=
  if swapped then choice (emission 3 false) (emission 2 false)
  else choice (emission 2 false) (emission 3 false)

private def canonical (release : Nat) (program : Scheduled.Program afterParent .ordinal .root) :=
  InnerTable.canonical (innerFamily := .ordinal) outerAnnotation (parentsFormed release) annotation program.formed initial

private theorem extension_eq {context : Context} {family : Family} {origin : Expr}
    {firstCode secondCode : Scheduled.Code} (typing : Has context origin (.read family.domain))
    (first : Scheduled.Formed context family origin firstCode)
    (second : Scheduled.Formed context family origin secondCode) (current : LawfulPackets context)
    (left : Scheduled.Site firstCode) (right : Scheduled.Site secondCode)
    (same : Scheduled.evalSite first current.env () left = Scheduled.evalSite second current.env () right) :
    extendAt typing first current left = extendAt typing second current right := by
  have complete := (whole_childAt typing first current left).trans
    (same.trans (whole_childAt typing second current right).symm)
  exact congrArg (extend typing current) (eq_of_heq (Sigma.mk.inj complete).2)

private theorem extension_left {firstCode secondCode : Scheduled.Code}
    (first : Scheduled.Formed afterParent .ordinal .root firstCode)
    (second : Scheduled.Formed afterParent .ordinal .root secondCode)
    (current : LawfulPackets afterParent) (site : Scheduled.Site firstCode) :
    extendAt annotation (.choice first second) current (.left site) = extendAt annotation first current site :=
  extension_eq annotation (.choice first second) first current (.left site) site rfl

private theorem extension_right {firstCode secondCode : Scheduled.Code}
    (first : Scheduled.Formed afterParent .ordinal .root firstCode)
    (second : Scheduled.Formed afterParent .ordinal .root secondCode)
    (current : LawfulPackets afterParent) (site : Scheduled.Site secondCode) :
    extendAt annotation (.choice first second) current (.right site) = extendAt annotation second current site :=
  extension_eq annotation (.choice first second) second current (.right site) site rfl

private theorem extension_emit {expression : Expr}
    (value : Has afterParent expression (.value .ordinal .root))
    (current : LawfulPackets afterParent) (release : Nat) :
    extendAt annotation (.emit (release := release) value) current .emit =
      extendAt annotation (.emit (release := 0) value) current .emit :=
  extension_eq annotation (.emit (release := release) value) (.emit (release := 0) value)
    current .emit .emit rfl

attribute [local simp] extension_left extension_right extension_emit

private theorem same_parent {release : Nat} {code : Scheduled.Code}
    {formed : Scheduled.Formed afterParent .ordinal .root code}
    (table : InnerTable (innerFamily := .ordinal) outerAnnotation (parentsFormed release) annotation formed initial)
    (site : Scheduled.Site (parents release)) :
    parentValue table site = parentValue table (.left .emit) := by
  cases site with
  | left child => cases child; rfl'
  | right child => cases child; rfl'

private theorem selected_all {release : Nat} {code : Scheduled.Code}
    {formed : Scheduled.Formed afterParent .ordinal .root code}
    (table : InnerTable (innerFamily := .ordinal) outerAnnotation (parentsFormed release) annotation formed initial) :
    selected table = table.bank := by
  unfold selected
  apply List.filter_eq_self.mpr
  intro event _
  simp only [decide_eq_true_eq]
  intro parent member
  obtain ⟨original, _, same⟩ := List.mem_map.mp member
  exact (congrArg Event.value same).symm.trans
    ((same_parent table original.value).trans (same_parent table event.value.1).symm)

private theorem displayed_values {release : Nat} {code : Scheduled.Code}
    {formed : Scheduled.Formed afterParent .ordinal .root code}
    (table : InnerTable (innerFamily := .ordinal) outerAnnotation (parentsFormed release) annotation formed initial) (endpoint : Nat) :
    (displayedQuery table endpoint).map Subtype.val = (table.bank.query endpoint).map (value table) := by
  simp only [displayedQuery, display, List.map_map, Function.comp_def, List.attach_map_val, selected_all]

/-- The 3,1,3 row keeps order, duplicates, both source records and whole prefixes. -/
theorem reassociation_controls :
    let table := canonical 0 triple
    let iso := table.reassociateIso
    List.map Event.release (siteBank (table.source (.left .emit)).raw) = [3, 1, 3] ∧
    (table.bank.query 3).map (fun trace => (value table trace).2.2.val) = [0, 2, 0, 0, 2, 0] ∧
    (siteBank (table.source (.left .emit)).raw).query 3 =
      [.left (.left .emit), .left (.right .emit), .right .emit] ∧
    (siteBank (table.reassociate.source (.left .emit)).raw).query 3 =
      [.left .emit, .right (.left .emit), .right (.right .emit)] ∧
    (table.source (.left .emit)).raw ≠ (table.reassociate.source (.left .emit)).raw ∧
    ((table.source (.left .emit)).reassociate).context = (table.source (.left .emit)).context ∧
    ((table.source (.left .emit)).reassociate).originTyping = (table.source (.left .emit)).originTyping ∧
    (∀ trace, iso.traceEquiv.symm (iso.traceEquiv trace) = trace ∧
      table.reassociate.final (iso.traceEquiv trace) = table.final trace) ∧
    (∀ trace depth, (Supplied.ofInnerTable table.reassociate).prefixSnapshot
        (Supplied.innerTableEquiv table.reassociate (iso.traceEquiv trace)) depth =
      (Supplied.ofInnerTable table).prefixSnapshot (Supplied.innerTableEquiv table trace) depth) ∧
    (∀ endpoint, displayedQuery table.reassociate endpoint = displayedQuery table endpoint) := by
  dsimp only
  refine ⟨by rfl', by rfl', by rfl', by rfl', ?_, rfl, rfl, ?_, ?_, ?_⟩
  · intro same
    cases same
  · intro trace
    exact ⟨Equiv.symm_apply_apply (canonical 0 triple).reassociateIso.traceEquiv _,
      (canonical 0 triple).reassociateIso.final trace⟩
  · exact (canonical 0 triple).reassociateIso.supplied_prefix
  · exact rowIso_displayedQuery (canonical 0 triple).reassociateIso

theorem explicit_site_inverse :
    triple.raw.reassociateSites (.left (.left .emit)) = .left .emit ∧
    triple.raw.reassociateSites (.left (.right .emit)) = .right (.left .emit) ∧
    triple.raw.reassociateSites (.right .emit) = .right (.right .emit) ∧
    triple.raw.reassociateSites.symm (.left .emit) = .left (.left .emit) ∧
    triple.raw.reassociateSites.symm (.right (.left .emit)) = .left (.right .emit) ∧
    triple.raw.reassociateSites.symm (.right (.right .emit)) = .right .emit := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The rewrite is top-level only; a gate retains its unmodified child. -/
theorem identity_fallback :
    let program : Scheduled.Program afterParent .ordinal .root :=
      ⟨.gate 4 triple.raw, contextFormed, annotation, .gate triple.formed⟩
    program.reassociate = program ∧ single.reassociate = single := by
  exact ⟨rfl, rfl⟩

private theorem duplicate_support (current : LawfulPackets afterParent) (endpoint : Nat) :
    (queryDen (.call (family := .ordinal) annotation double.formed .done) current endpoint).toFinset =
      (queryDen (.call (family := .ordinal) annotation single.formed .done) current endpoint).toFinset := by
  rw [← query_one_call, ← query_one_call]
  by_cases released : 2 ≤ endpoint <;>
    simp [double, single, choice, emission, siteBank, Scheduled.sites, Bank.query_cons,
      Scheduled.Site.release, released]

private def duplicateTable : InnerTable (innerFamily := .ordinal) outerAnnotation (parentsFormed 0) annotation single.formed initial where
  source _ := double
  compatible _ endpoint := duplicate_support _ endpoint

theorem duplicate_support_without_bijection :
    (∀ parent endpoint,
      (queryDen (.call (family := .ordinal) annotation (duplicateTable.source parent).formed .done)
        (parentPrefix duplicateTable parent) endpoint).toFinset =
      (queryDen (.call (family := .ordinal) annotation single.formed .done)
        (parentPrefix duplicateTable parent) endpoint).toFinset) ∧
    ¬ Nonempty (Scheduled.Site single.raw ≃ Scheduled.Site double.raw) ∧
    ¬ Nonempty ((canonical 0 single).RowIso duplicateTable) := by
  refine ⟨duplicateTable.compatible, ?_, ?_⟩
  · rintro ⟨equiv⟩
    have same : equiv.symm (.left .emit) = equiv.symm (.right .emit) := by
      cases equiv.symm (.left .emit)
      cases equiv.symm (.right .emit)
      rfl
    have impossible := equiv.symm.injective same
    cases impossible
  · rintro ⟨iso⟩
    have same := congrArg List.length (iso.row_query (.left .emit) 2)
    have first : (siteBank ((canonical 0 single).source (.left .emit)).raw).query 2 = [.emit] := by rfl'
    have second : (siteBank (duplicateTable.source (.left .emit)).raw).query 2 =
      [.left .emit, .right .emit] := by rfl'
    rw [first, second, List.length_map] at same
    have impossible : (1 : Nat) = 2 := by simpa only [List.length_cons, List.length_nil] using same
    omega

private def policy (swapped : Bool) :
    InnerTable (innerFamily := .ordinal) outerAnnotation (parentsFormed 0) annotation single.formed initial where
  source site := match site with
    | .left _ => if swapped then double else single
    | .right _ => if swapped then single else double
  compatible site endpoint := by
    cases site with
    | left child => cases child; cases swapped <;> first | rfl | exact duplicate_support _ endpoint
    | right child => cases child; cases swapped <;> first | rfl | exact duplicate_support _ endpoint

private def parentFlag : Scheduled.Site (parents 0) → Bool
  | .left _ => false
  | .right _ => true

theorem parent_multiplicity_rejects_rewrite :
    ((policy false).bank.query 2).map (value (policy false)) =
        ((policy true).bank.query 2).map (value (policy true)) ∧
      ((policy false).bank.query 2).map (fun trace => parentFlag trace.1) = [false, true, true] ∧
      ((policy true).bank.query 2).map (fun trace => parentFlag trace.1) = [false, false, true] ∧
      ¬ Nonempty ((policy false).RowIso (policy true)) := by
  refine ⟨by rfl', by rfl', by rfl', ?_⟩
  rintro ⟨iso⟩
  have same := congrArg List.length (iso.row_query (.left .emit) 2)
  have first : (siteBank ((policy false).source (.left .emit)).raw).query 2 = [.emit] := by rfl'
  have second : (siteBank ((policy true).source (.left .emit)).raw).query 2 =
    [.left .emit, .right .emit] := by rfl'
  rw [first, second, List.length_map] at same
  have impossible : (1 : Nat) = 2 := by simpa only [List.length_cons, List.length_nil] using same
  omega

private theorem reverse_support (current : LawfulPackets afterParent) (endpoint : Nat) :
    (queryDen (.call (family := .ordinal) annotation reversed.formed .done) current endpoint).toFinset =
      (queryDen (.call (family := .ordinal) annotation pair.formed .done) current endpoint).toFinset := by
  rw [← query_one_call, ← query_one_call]
  by_cases released : 2 ≤ endpoint <;>
    simp [pair, reversed, choice, emission, siteBank, Scheduled.sites, Bank.query_cons,
      Scheduled.Site.release, released]
  exact Finset.pair_comm _ _

private def reverseTable : InnerTable (innerFamily := .ordinal) outerAnnotation (parentsFormed 0) annotation pair.formed initial where
  source _ := reversed
  compatible _ endpoint := reverse_support _ endpoint

theorem reversed_values_reject_ordered_congruence :
    (∀ parent endpoint,
      (queryDen (.call (family := .ordinal) annotation (reverseTable.source parent).formed .done)
        (parentPrefix reverseTable parent) endpoint).toFinset =
      (queryDen (.call (family := .ordinal) annotation pair.formed .done)
        (parentPrefix reverseTable parent) endpoint).toFinset) ∧
    ¬ Nonempty ((canonical 0 pair).RowIso reverseTable) := by
  refine ⟨reverseTable.compatible, ?_⟩
  rintro ⟨iso⟩
  have queries := iso.row_query (.left .emit) 2
  have first : (siteBank ((canonical 0 pair).source (.left .emit)).raw).query 2 =
    [.left .emit, .right .emit] := by rfl'
  have second : (siteBank (reverseTable.source (.left .emit)).raw).query 2 =
    [.left .emit, .right .emit] := by rfl'
  rw [first, second, List.map_cons, List.map_cons, List.map_nil] at queries
  have forced := (List.cons.inj queries).1
  have packet := iso.packet (.left .emit) (.left .emit)
  rw [forced] at packet
  have coordinate := congrArg (fun item : Packet .ordinal => item.2.val) packet
  change 2 = 0 at coordinate
  omega

private theorem masked_support (swapped : Bool) (current : LawfulPackets afterParent) (endpoint : Nat) :
    (queryDen (.call (family := .ordinal) annotation (masked swapped).formed .done) current endpoint).toFinset =
      (queryDen (.call (family := .ordinal) annotation single.formed .done) current endpoint).toFinset := by
  rw [← query_one_call, ← query_one_call]
  by_cases early : 2 ≤ endpoint <;> by_cases later : 3 ≤ endpoint <;> cases swapped <;>
    simp [masked, choice, emission, single, siteBank, Scheduled.sites, Bank.query_cons,
      Scheduled.Site.release, early, later]
  all_goals first | rfl' | omega

private def maskedTable (swapped : Bool) :
    InnerTable (innerFamily := .ordinal) outerAnnotation (parentsFormed 5) annotation single.formed initial where
  source _ := masked swapped
  compatible _ endpoint := masked_support swapped _ endpoint

theorem max_masking_is_not_row_isomorphism :
    (∀ parent endpoint,
      (queryDen (.call (family := .ordinal) annotation ((maskedTable false).source parent).formed .done)
        (parentPrefix (maskedTable false) parent) endpoint).toFinset =
      (queryDen (.call (family := .ordinal) annotation ((maskedTable true).source parent).formed .done)
        (parentPrefix (maskedTable true) parent) endpoint).toFinset) ∧
    (∀ endpoint,
      ((maskedTable false).bank.query endpoint).map (value (maskedTable false)) =
        ((maskedTable true).bank.query endpoint).map (value (maskedTable true)) ∧
      displayedQuery (maskedTable false) endpoint = displayedQuery (maskedTable true) endpoint) ∧
    ¬ Nonempty ((maskedTable false).RowIso (maskedTable true)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro parent endpoint
    exact ((maskedTable false).compatible parent endpoint).trans
      ((maskedTable true).compatible parent endpoint).symm
  · have banks : Bank.map (value (maskedTable false)) (maskedTable false).bank =
        Bank.map (value (maskedTable true)) (maskedTable true).bank := by rfl'
    intro endpoint
    have values := congrArg (fun bank => bank.query endpoint) banks
    rw [Bank.query_map, Bank.query_map] at values
    refine ⟨values, ?_⟩
    apply List.map_injective_iff.mpr Subtype.val_injective
    exact (displayed_values _ endpoint).trans (values.trans (displayed_values _ endpoint).symm)
  · rintro ⟨iso⟩
    have queries := iso.row_query (.left .emit) 3
    have first : (siteBank ((maskedTable false).source (.left .emit)).raw).query 3 =
      [.left .emit, .right .emit] := by rfl'
    have second : (siteBank ((maskedTable true).source (.left .emit)).raw).query 3 =
      [.left .emit, .right .emit] := by rfl'
    rw [first, second, List.map_cons, List.map_cons, List.map_nil] at queries
    have forced := (List.cons.inj queries).1
    have release := iso.child_release (.left .emit) (.left .emit)
    rw [forced] at release
    change 3 = 2 at release
    omega

end Minerva.Integration.DependentCodeOrderedReturnRewriteExamples

/- Exact public axiom guards. -/

/-- info: 'Minerva.Integration.DependentCodeOrderedReturnRewriteExamples.reassociation_controls' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturnRewriteExamples.reassociation_controls

/-- info: 'Minerva.Integration.DependentCodeOrderedReturnRewriteExamples.explicit_site_inverse' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturnRewriteExamples.explicit_site_inverse

/-- info: 'Minerva.Integration.DependentCodeOrderedReturnRewriteExamples.identity_fallback' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturnRewriteExamples.identity_fallback

/-- info: 'Minerva.Integration.DependentCodeOrderedReturnRewriteExamples.duplicate_support_without_bijection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturnRewriteExamples.duplicate_support_without_bijection

/-- info: 'Minerva.Integration.DependentCodeOrderedReturnRewriteExamples.parent_multiplicity_rejects_rewrite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturnRewriteExamples.parent_multiplicity_rejects_rewrite

/-- info: 'Minerva.Integration.DependentCodeOrderedReturnRewriteExamples.reversed_values_reject_ordered_congruence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturnRewriteExamples.reversed_values_reject_ordered_congruence

/-- info: 'Minerva.Integration.DependentCodeOrderedReturnRewriteExamples.max_masking_is_not_row_isomorphism' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.DependentCodeOrderedReturnRewriteExamples.max_masking_is_not_row_isomorphism
