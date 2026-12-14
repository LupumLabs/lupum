import Minerva.Affect.DependentCode.NestedSuppliedOrdinals
import Minerva.Affect.DependentCode.NestedSuppliedOwnerViews
import Minerva.Affect.DependentCode.NestedSuppliedHeadRewrites

/-! Unequal fibers keep actual captures, aliases and source order at every cut. -/

namespace Minerva.Affect.DependentCode.Nested.OrdinalsExamples

open Minerva.Affect.ScheduleBank
open OwnerView
open scoped Classical

set_option backward.isDefEq.respectTransparency false

private abbrev context : Context := [⟨.ordinal, .root⟩]
private def contextFormed : CtxOK context := .append .nil .root
private abbrev zero : Expr := .ordinalZero .root
private abbrev last : Expr := .ordinalLast .root
private def initial (child : Fin 3) : LawfulPackets context :=
  (LawfulPackets.nil 1).snoc .root (⟨(1 : Fin 3), child⟩ : Packet .ordinal) rfl

private abbrev leaf : Scheduled.Code := .emit 0 (.field 0)
private abbrev headA : Scheduled.Code := .joinCaptured [(7, leaf)]
private abbrev headB : Scheduled.Code := .joinCaptured [(0, leaf)]
private abbrev headC : Scheduled.Code := .joinCaptured [(0, .emit 0 zero)]
private abbrev head : Scheduled.Code := .choice (.choice headA headB) headC
private def capturedFormed (release : Nat) :
    Scheduled.Formed context .ordinal .root (.joinCaptured [(release, leaf)]) :=
  .joinCaptured (by
    intro child member
    have same : child = (release, leaf) := by simpa using member
    cases same
    exact .emit (.field rfl .root))
private def headCFormed : Scheduled.Formed context .ordinal .root headC := .joinCaptured (by
  intro child member
  have same : child = (0, Scheduled.Code.emit 0 zero) := by simpa using member
  cases same
  exact .emit (.ordinalZero .root))
private def headFormed : Scheduled.Formed context .ordinal .root head :=
  .choice (.choice (capturedFormed 7) (capturedFormed 0)) headCFormed

private abbrev extended : Context := context ++ [⟨.ordinal, .root⟩]
private abbrev firstCode : Scheduled.Code := .emit 0 (.field 1)
private abbrev lastCode : Scheduled.Code := .emit 0 last
private def firstFormed : Scheduled.Formed extended .ordinal .root firstCode := .emit (.field rfl .root)
private def lastFormed : Scheduled.Formed extended .ordinal .root lastCode := .emit (.ordinalLast .root)
private abbrev children : Bool → List (Nat × Scheduled.Code)
  | false => [(0, firstCode), (0, lastCode)]
  | true => [(0, lastCode), (0, firstCode), (0, lastCode)]
private abbrev row (reverse : Bool) : Scheduled.Code := .joinCaptured (children reverse)
private def rowFormed (reverse : Bool) : Scheduled.Formed extended .ordinal .root (row reverse) := by
  cases reverse <;> refine .joinCaptured ?_ <;> intro child member
  · simp only [children, List.mem_cons, List.not_mem_nil, or_false] at member
    by_cases same : child = (0, firstCode)
    · cases same; exact firstFormed
    · cases member.resolve_left same; exact lastFormed
  · simp only [children, List.mem_cons, List.not_mem_nil, or_false] at member
    by_cases same : child = (0, lastCode)
    · cases same; exact lastFormed
    · have chosen : child = (0, firstCode) := by tauto
      cases chosen; exact firstFormed
private def rowProgram (snapshot : LawfulPackets extended) (reverse : Bool) :
    Scheduled.Program extended .ordinal .root := ⟨row reverse, snapshot.formed, .root, rowFormed reverse⟩

private theorem extension_eq {ctx : Context} {family : Family} {origin : Expr}
    {firstCode secondCode : Scheduled.Code} (annotation : Has ctx origin (.read family.domain))
    (first : Scheduled.Formed ctx family origin firstCode) (second : Scheduled.Formed ctx family origin secondCode)
    (snapshot : LawfulPackets ctx) (left : Scheduled.Site firstCode) (right : Scheduled.Site secondCode)
    (same : Scheduled.evalSite first snapshot.env () left = Scheduled.evalSite second snapshot.env () right) :
    extendAt annotation first snapshot left = extendAt annotation second snapshot right := by
  have complete := (whole_childAt annotation first snapshot left).trans
    (same.trans (whole_childAt annotation second snapshot right).symm)
  exact congrArg (extend annotation snapshot) (eq_of_heq (Sigma.mk.inj complete).2)

private theorem row_compatible (snapshot : LawfulPackets extended) (reverse : Bool) :
    HeadCompatible .root (rowFormed false) snapshot (rowProgram snapshot reverse) := by
  cases reverse with
  | false => intro endpoint; rfl
  | true =>
      intro endpoint
      rw [← query_one_call, ← query_one_call, ← Bank.query_map, ← Bank.query_map]
      have range2 : List.finRange 2 = [0, 1] := by decide
      have range3 : List.finRange 3 = [0, 1, 2] := by decide
      have forwardValues : Bank.map (extendAt .root (rowFormed false) snapshot) (siteBank (row false)) =
          [⟨0, extendAt .root firstFormed snapshot .emit⟩,
            ⟨0, extendAt .root lastFormed snapshot .emit⟩] := by
        simp [row, children, siteBank, Scheduled.sites, Bank.map, range2, firstCode, lastCode,
          Scheduled.Site.release]
        erw [extension_eq .root (rowFormed false) firstFormed snapshot (.captured 0 .emit) .emit (by rfl'),
          extension_eq .root (rowFormed false) lastFormed snapshot (.captured 1 .emit) .emit (by rfl')]
        exact ⟨rfl, rfl⟩
      have reverseValues : Bank.map (extendAt .root (rowFormed true) snapshot) (siteBank (row true)) =
          [⟨0, extendAt .root lastFormed snapshot .emit⟩,
            ⟨0, extendAt .root firstFormed snapshot .emit⟩,
            ⟨0, extendAt .root lastFormed snapshot .emit⟩] := by
        simp [row, children, siteBank, Scheduled.sites, Bank.map, range3, firstCode, lastCode,
          Scheduled.Site.release]
        erw [extension_eq .root (rowFormed true) lastFormed snapshot (.captured 0 .emit) .emit (by rfl'),
          extension_eq .root (rowFormed true) firstFormed snapshot (.captured 1 .emit) .emit (by rfl')]
        exact ⟨rfl, rfl, rfl⟩
      change ((Bank.map (extendAt .root (rowFormed true) snapshot) (siteBank (row true))).query endpoint).toFinset = _
      rw [reverseValues, forwardValues]
      simp only [Bank.query_cons, Nat.zero_le, ite_true, Bank.query_nil,
        List.toFinset_cons, List.toFinset_nil]
      ext value
      simp only [Finset.mem_insert]
      tauto

private abbrev ending : Bool → Code
  | false => .done
  | true => .call .ordinal .root .empty .done
private abbrev endingFormed {ctx : Context} : (dead : Bool) → Formed ctx (ending dead)
  | false => .done
  | true => .call .root .empty .done
private abbrev body (dead : Bool) : Code := .call .ordinal .root (row false) (ending dead)
private def bodyFormed (dead : Bool) : Formed extended (body dead) :=
  .call .root (rowFormed false) (endingFormed dead)
private abbrev code (dead : Bool) : Code := .call .ordinal .root head (body dead)
private def formed (dead : Bool) : Formed context (code dead) := .call .root headFormed (bodyFormed dead)
private abbrev reversed : Scheduled.Site head → Bool
  | .left (.left _) => false
  | .left (.right _) => true
  | .right _ => false
private def witness (dead : Bool) (snapshot : LawfulPackets context) : Supplied (formed dead) snapshot := by
  unfold formed bodyFormed
  exact .call (family := .ordinal) .root headFormed (.call .root (rowFormed false) (endingFormed dead)) snapshot
    ⟨head, snapshot.formed, .root, headFormed⟩ (fun _ => rfl)
    (fun site =>
      let current := extendAt .root headFormed snapshot site
      .call (family := .ordinal) .root (rowFormed false) (endingFormed dead) current
        (rowProgram current (reversed site)) (row_compatible current (reversed site))
        (fun child => Supplied.canonical (endingFormed dead)
          (extendAt .root (rowFormed (reversed site)) current child)))

private def source (dead : Bool) := witness dead (initial 0)
private def a (dead : Bool) : ((source dead).take 1).Token := by
  cases dead <;> exact ⟨.left (.left (.captured 0 .emit)), ()⟩
private def b (dead : Bool) : ((source dead).take 1).Token := by
  cases dead <;> exact ⟨.left (.right (.captured 0 .emit)), ()⟩
private def c (dead : Bool) : ((source dead).take 1).Token := by
  cases dead <;> exact ⟨.right (.captured 0 .emit), ()⟩
private def a0 (dead : Bool) : ((source dead).take 2).Token := by
  cases dead <;> exact ⟨.left (.left (.captured 0 .emit)), .captured ⟨0, by decide⟩ .emit, by change Unit; exact ()⟩
private def b0 (dead : Bool) : ((source dead).take 2).Token := by
  cases dead <;> exact ⟨.left (.right (.captured 0 .emit)), .captured ⟨0, by decide⟩ .emit, by change Unit; exact ()⟩
private def b1 (dead : Bool) : ((source dead).take 2).Token := by
  cases dead <;> exact ⟨.left (.right (.captured 0 .emit)), .captured ⟨1, by decide⟩ .emit, by change Unit; exact ()⟩

private def a1 : ((source false).take 2).Token :=
  ⟨.left (.left (.captured 0 .emit)), .captured ⟨1, by decide⟩ .emit, by change Unit; exact ()⟩
private def b2 : ((source false).take 2).Token :=
  ⟨.left (.right (.captured 0 .emit)), .captured ⟨2, by decide⟩ .emit, by change Unit; exact ()⟩
private def c0 : ((source false).take 2).Token :=
  ⟨.right (.captured 0 .emit), .captured ⟨0, by decide⟩ .emit, by change Unit; exact ()⟩
private def c1 : ((source false).take 2).Token :=
  ⟨.right (.captured 0 .emit), .captured ⟨1, by decide⟩ .emit, by change Unit; exact ()⟩

private theorem cut2_tokens : (source false).cutTokens 2 =
    [a0 false, a1, b0 false, b1 false, b2, c0, c1] := by rfl'
private theorem tokens1 : ((source false).take 1).tokens = [a false, b false, c false] := by rfl'
private theorem tokens2 : ((source false).take 2).tokens =
    [a0 false, a1, b0 false, b1 false, b2, c0, c1] := cut2_tokens

private theorem restrict12 (token : ((source false).take 2).Token) :
    (source false).restrictCut 1 2 (by decide) token = ⟨token.1, ()⟩ := rfl

private theorem parent_eq (first second : ((source false).take 1).Token) :
    first = second ↔ first.1 = second.1 := by
  constructor
  · exact congrArg Sigma.fst
  · rcases first with ⟨first, firstTail⟩
    rcases second with ⟨second, secondTail⟩
    intro same
    cases same
    cases firstTail
    cases secondTail
    rfl

private theorem ab : (a false).1 ≠ (b false).1 := by intro same; cases same
private theorem ac : (a false).1 ≠ (c false).1 := by intro same; cases same
private theorem bc : (b false).1 ≠ (c false).1 := by intro same; cases same

local macro "compute_bank" : tactic => `(tactic|
  (first | rfl' | (set_option linter.unusedSimpArgs false in
    try simp only [Supplied.fiber, Supplied.filtered, tokens1, tokens2, restrict12]
    all_goals try simp [parent_eq, a, b, c, a0, a1, b0, b1, b2, c0, c1,
      ab, ac, bc, Ne.symm ab, Ne.symm ac, Ne.symm bc]
    all_goals try rfl')))

private theorem at_ordinal {ctx : Context} {raw : Code} {formed : Formed ctx raw}
    {snapshot : LawfulPackets ctx} (supplied : Supplied formed snapshot)
    (token : supplied.Token) (value : Nat) (bound : value < supplied.tokens.length)
    (at_index : supplied.tokens.get ⟨value, bound⟩ = token) :
    (supplied.ordinal token).val = value := by
  have same := congrArg supplied.ordinal at_index
  rw [supplied.ordinal_get] at same
  exact (congrArg Fin.val same).symm

theorem unequal_parent_fibers :
    ((source false).fiber 1 2 (by decide) (a false)).length = 2 ∧
    ((source false).fiber 1 2 (by decide) (b false)).length = 3 ∧
    ((source false).fiber 1 2 (by decide) (c false)).length = 2 := by
  compute_bank

theorem source_order_is_not_release_order :
    (source false).cutTokens 1 = [a false, b false, c false] ∧
    ((source false).take 1).release (a false) = 7 ∧
    ((source false).take 1).release (b false) = 0 ∧
    (((source false).take 1).bank.query 0) = [b false, c false] ∧
    ((source false).cutOrdinal 1 (a false)).val = 0 ∧
    ((source false).cutOrdinal 1 (b false)).val = 1 := by
  refine ⟨by compute_bank, rfl, rfl, by compute_bank, ?_, ?_⟩
  · exact at_ordinal _ _ 0 (by compute_bank) (by compute_bank)
  · exact at_ordinal _ _ 1 (by compute_bank) (by compute_bank)

theorem equal_descriptors_keep_opposite_captures :
    ((source false).take 1).final (a false) = ((source false).take 1).final (b false) ∧
    ((source false).take 2).final (a0 false) ≠ ((source false).take 2).final (b0 false) ∧
    (source false).restrictCut 1 2 (by decide) (a0 false) = a false ∧
    (source false).restrictCut 1 2 (by decide) (b0 false) = b false ∧
    (source false).restrictCut 1 2 (by decide) (b1 false) = b false := by
  refine ⟨?_, ?_, rfl, rfl, rfl⟩
  · exact extension_eq .root headFormed headFormed (initial 0) _ _ (by rfl')
  · intro same
    have packets := congrArg (fun snapshot =>
      (snapshot.eval (.field rfl .root : Has ((code false).prefix 2 |>.finalContext context)
        (.field 2) (.value .ordinal .root))).2.val) same
    have zeroVal : (((source false).take 2).final (a0 false)).eval
        (.field rfl .root : Has ((code false).prefix 2 |>.finalContext context)
          (.field 2) (.value .ordinal .root)) |>.2.val = 0 := by rfl'
    have lastVal : (((source false).take 2).final (b0 false)).eval
        (.field rfl .root : Has ((code false).prefix 2 |>.finalContext context)
          (.field 2) (.value .ordinal .root)) |>.2.val = 2 := by rfl'
    rw [zeroVal, lastVal] at packets
    contradiction

theorem full_ordinals_and_local_ordinals_differ :
    ((source false).cutOrdinal 2 (b0 false)).val = 2 ∧
    ((source false).fiberOrdinal 1 2 (by decide) (b false) ⟨b0 false, rfl⟩).val = 0 := by
  constructor
  · exact at_ordinal _ _ 2 (by compute_bank) (by compute_bank)
  · have at_zero : ((source false).fiberOrdinal 1 2 (by decide) (b false)).symm
        ⟨0, by compute_bank⟩ = ⟨b0 false, rfl⟩ := by
      apply Subtype.ext
      rw [(source false).fiberOrdinal_symm]
      simp only [List.get_eq_getElem]
      compute_bank
    have same := congrArg ((source false).fiberOrdinal 1 2 (by decide) (b false)) at_zero
    rw [Equiv.apply_symm_apply] at same
    exact (congrArg Fin.val same).symm

private def frame : InstantiationFrame (source := context) (formed false) :=
  ⟨TypedSubst.id contextFormed, initial 0,
    witness false (pullSnapshot (TypedSubst.id contextFormed) (initial 0))⟩
private def refA : Ref frame 1 := ⟨⟨.left (.left (.captured 0 .emit)), ()⟩⟩
private def refB : Ref frame 1 := ⟨⟨.left (.right (.captured 0 .emit)), ()⟩⟩
private def refB0 : Ref frame 2 :=
  ⟨⟨.left (.right (.captured 0 .emit)), .captured ⟨0, by decide⟩ .emit, by change Unit; exact ()⟩⟩
private def aliases : ParentVector frame 1 2 3 := ⟨refB0, ![refA, refB, refA]⟩

theorem repeated_public_aliases_do_not_repeat_tokens :
    aliases.parents 0 = aliases.parents 2 ∧
    aliases.parents 0 ≠ aliases.parents 1 ∧
    frame.original.cutOrdinal 1 (aliases.parents 0).original =
      frame.original.cutOrdinal 1 (aliases.parents 2).original ∧
    frame.original.cutOrdinal 1 (aliases.parents 0).original ≠
      frame.original.cutOrdinal 1 (aliases.parents 1).original ∧
    (frame.original.cutTokens 1).Nodup := by
  have distinct : refA.original ≠ refB.original := by
    intro same
    have sites := congrArg Sigma.fst same
    cases sites
  refine ⟨rfl, ?_, rfl, ?_, frame.original.cutTokens_nodup 1⟩
  · intro same
    exact distinct (congrArg Ref.original same)
  · intro same
    exact distinct ((frame.original.cutOrdinal 1).injective same)

theorem dead_next_call_keeps_live_early_cuts :
    (source true).tokens = [] ∧
    ((source true).cutTokens 0).length = 1 ∧
    ((source true).cutTokens 1).length = 3 ∧
    ((source true).cutTokens 2).length = 7 ∧
    (source true).fiber 1 3 (by decide) (a true) = [] ∧
    ((source true).fiber 0 1 (by decide) ()).length = 3 := by
  refine ⟨by rfl', by rfl', by rfl', by rfl', ?_, ?_⟩
  · have empty : ((source true).take 3).tokens = [] := by rfl'
    simp only [Supplied.fiber, Supplied.filtered, empty, List.filter_nil]
  · have zero_parent (token : ((source true).take 1).Token) :
        (source true).restrictCut 0 1 (by decide) token = () := rfl
    simp only [Supplied.fiber, Supplied.filtered, zero_parent, decide_true,
      List.filter_true]
    rfl'

theorem zero_and_saturated_cut_enumerations :
    ((source false).cutTokens 0).length = 1 ∧
    ((source false).cutTokens 2).length = 7 ∧
    ((source false).cutTokens 19).length = 7 ∧
    ((source true).cutTokens 19).length = 0 ∧
    (∀ depth, ((source false).cutTokens depth).Nodup) ∧
    (∀ depth, ((source true).cutTokens depth).Nodup) :=
  ⟨by rfl', by rfl', by rfl', by rfl',
    (source false).cutTokens_nodup, (source true).cutTokens_nodup⟩

theorem nonidentity_head_coordinates_preserve_ordinals :
    (((source false).reassociateHeadTransport.cutEquiv 1 (a false)).1 =
      (Scheduled.Site.left (.captured 0 .emit) : Scheduled.Site head.reassociate)) ∧
    (((source false).reassociateHeadTransport.cutEquiv 1 (b false)).1 =
      (Scheduled.Site.right (.left (.captured 0 .emit)) : Scheduled.Site head.reassociate)) ∧
    (((source false).reassociateHeadTransport.cutEquiv 1 (c false)).1 =
      (Scheduled.Site.right (.right (.captured 0 .emit)) : Scheduled.Site head.reassociate)) ∧
    ((source false).reassociateHead.cutOrdinal 1
      ((source false).reassociateHeadTransport.cutEquiv 1 (b false))).val = 1 ∧
    ((source false).reassociateHead.take 1).release
      ((source false).reassociateHeadTransport.cutEquiv 1 (a false)) = 7 := by
  refine ⟨by rfl', by rfl', by rfl', ?_, ?_⟩
  · have same := congrArg Fin.val ((source false).reassociateHeadTransport.cut_ordinal 1 (b false))
    exact same.symm.trans source_order_is_not_release_order.2.2.2.2.2
  · exact ((source false).reassociateHeadTransport.cut_release 1 (a false)).trans rfl

theorem rotated_unequal_fiber_keeps_local_ordinal_and_observations :
    let transport := (source false).reassociateHeadTransport
    let parent := b false
    let child : {token : ((source false).take 2).Token //
      (source false).restrictCut 1 2 (by decide) token = parent} := ⟨b0 false, rfl⟩
    let mapped := transport.fiberEquiv 1 2 (by decide) parent child
    ((source false).reassociateHead.fiber 1 2 (by decide) (transport.cutEquiv 1 parent)).length = 3 ∧
    (((source false).reassociateHead.fiberOrdinal 1 2 (by decide)
      (transport.cutEquiv 1 parent) mapped)).val = 0 ∧
    (source false).reassociateHead.restrictCut 1 2 (by decide) mapped.val = transport.cutEquiv 1 parent ∧
    ((source false).reassociateHead.take 2).final mapped.val = ((source false).take 2).final child.val ∧
    ((source false).reassociateHead.take 2).release mapped.val = 0 := by
  dsimp only
  let transport := (source false).reassociateHeadTransport
  let child : {token : ((source false).take 2).Token //
      (source false).restrictCut 1 2 (by decide) token = b false} := ⟨b0 false, rfl⟩
  refine ⟨?_, ?_, (transport.fiberEquiv 1 2 (by decide) (b false) child).property,
    transport.cut_final 2 child.val, ?_⟩
  · exact (transport.fiber_length 1 2 (by decide) (b false)).symm.trans unequal_parent_fibers.2.1
  · have same := congrArg Fin.val (transport.fiber_ordinal 1 2 (by decide) (b false) child)
    exact same.symm.trans full_ordinals_and_local_ordinals_differ.2
  · exact (transport.cut_release 2 child.val).trans rfl

theorem actual_capture_plans_stay_distinct :
    ((source false).next (a false).1).source.raw = row false ∧
    ((source false).next (b false).1).source.raw = row true ∧
    ((source false).next (a false).1).source.raw ≠ ((source false).next (b false).1).source.raw ∧
    (a false).1.captureIndices = [0] ∧ (b false).1.captureIndices = [0] ∧
    a false ≠ b false := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, ?_⟩
  · intro same
    change row false = row true at same
    have count := congrArg (fun raw => (Scheduled.sites raw).length) same
    have first : (Scheduled.sites (row false)).length = 2 := by rfl'
    have second : (Scheduled.sites (row true)).length = 3 := by rfl'
    rw [first, second] at count
    contradiction
  · intro same
    exact ab (congrArg Sigma.fst same)

end Minerva.Affect.DependentCode.Nested.OrdinalsExamples

/-- info: 'Minerva.Affect.DependentCode.Nested.OrdinalsExamples.unequal_parent_fibers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OrdinalsExamples.unequal_parent_fibers

/-- info: 'Minerva.Affect.DependentCode.Nested.OrdinalsExamples.source_order_is_not_release_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OrdinalsExamples.source_order_is_not_release_order

/-- info: 'Minerva.Affect.DependentCode.Nested.OrdinalsExamples.equal_descriptors_keep_opposite_captures' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OrdinalsExamples.equal_descriptors_keep_opposite_captures

/-- info: 'Minerva.Affect.DependentCode.Nested.OrdinalsExamples.full_ordinals_and_local_ordinals_differ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OrdinalsExamples.full_ordinals_and_local_ordinals_differ

/-- info: 'Minerva.Affect.DependentCode.Nested.OrdinalsExamples.repeated_public_aliases_do_not_repeat_tokens' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OrdinalsExamples.repeated_public_aliases_do_not_repeat_tokens

/-- info: 'Minerva.Affect.DependentCode.Nested.OrdinalsExamples.dead_next_call_keeps_live_early_cuts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OrdinalsExamples.dead_next_call_keeps_live_early_cuts

/-- info: 'Minerva.Affect.DependentCode.Nested.OrdinalsExamples.zero_and_saturated_cut_enumerations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OrdinalsExamples.zero_and_saturated_cut_enumerations

/-- info: 'Minerva.Affect.DependentCode.Nested.OrdinalsExamples.nonidentity_head_coordinates_preserve_ordinals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OrdinalsExamples.nonidentity_head_coordinates_preserve_ordinals

/-- info: 'Minerva.Affect.DependentCode.Nested.OrdinalsExamples.rotated_unequal_fiber_keeps_local_ordinal_and_observations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OrdinalsExamples.rotated_unequal_fiber_keeps_local_ordinal_and_observations

/-- info: 'Minerva.Affect.DependentCode.Nested.OrdinalsExamples.actual_capture_plans_stay_distinct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OrdinalsExamples.actual_capture_plans_stay_distinct
