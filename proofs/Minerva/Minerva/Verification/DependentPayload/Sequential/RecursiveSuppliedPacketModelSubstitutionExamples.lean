import Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitution
import Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews

/-! A noninjective table changes the selected head's field lookup while retaining
the actual initial Packet and its omitted whole ordinal. All supplied calls are
logical reevaluations; only the initial generated invocation has native evidence. -/

namespace Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples

open Aeneas Aeneas.Std Result CategoryTheory MinervaOrder FunctorToTypesSlice
open Minerva.Affect.DependentCode Minerva.Affect.ScheduleBank Nested
open FutureEvidence Refinement RecursiveSuppliedPacketModel
open scoped Classical

set_option backward.isDefEq.respectTransparency false

private def captures : Slice Bool := ⟨[], by simp⟩
private def guard : dependent_sequential.dispatcher.core.Term := .Parameter 0#usize
private def collected : dependent_payload.collection.Collection :=
  ⟨.One, _root_.DependentPayload.Collection.vector .One⟩
private def selected : dependent_payload.continuation.Selection := ⟨collected, .One false⟩
private def completed : dependent_payload.continuation.Completion :=
  ⟨collected, .One false, .One .One⟩
private def returned : ActualReturn.SuccessPrefix .One 5#usize guard 0#usize 1#usize
    true captures 8#usize completed 2#usize where
  collected := collected
  afterCollect := 3#usize
  decision := true
  selected := selected
  collectedReturned := by
    rw [dependent_payload.continuation.collect, _root_.DependentPayload.Collection.collect_exact]
    rfl
  guardReturned := by simp [guard, vav_core.core.evaluate]
  selectedReturned := rfl
  completedReturned := by
    rw [dependent_payload.continuation.Selection.finish, _root_.DependentPayload.Continuation.advance_exact]
    rfl

private def packet : ClosedContinuation.Packet := ClosedContinuation.Packet.ofPrefix returned
private abbrev actual := CompletedPacketContext.snapshot packet
private abbrev logical : Context := [⟨.ordinal, .root⟩, ⟨.ordinal, .root⟩]
private def logicalFormed : CtxOK logical := .append (.append .nil .root) .root
private abbrev zero : Expr := .ordinalZero .root
private abbrev last : Expr := .ordinalLast .root

private def collapseData : ScopedSubst 1 2 where
  root := ⟨.root, rfl⟩
  images := [⟨zero, rfl⟩, ⟨zero, rfl⟩]
  length := rfl

/-- The source index is the actual transformed context; logical fields are target images. -/
private def collapse : TypedSubst PacketContinuation.context logical where
  data := collapseData
  sourceFormed := PacketContinuation.contextFormed
  targetFormed := logicalFormed
  rootTyping := .root
  fieldTyping j family origin lookup := by
    cases j with
    | zero =>
      change some (⟨.ordinal, .root⟩ : FieldDecl) = some ⟨family, origin⟩ at lookup
      cases Option.some.inj lookup
      exact .ordinalZero .root
    | succ j =>
      cases j with
      | zero =>
        change some (⟨.ordinal, .root⟩ : FieldDecl) = some ⟨family, origin⟩ at lookup
        cases Option.some.inj lookup
        exact .ordinalZero .root
      | succ j => simp [logical] at lookup

private abbrev initial := pullSnapshot collapse actual
private abbrev head : Scheduled.Code :=
  .choice (.choice (.emit 3 (.field 1)) (.emit 1 (.field 1))) (.emit 3 (.field 1))
private def headFormed : Scheduled.Formed logical .ordinal .root head :=
  .choice (.choice (.emit (.field rfl .root)) (.emit (.field rfl .root))) (.emit (.field rfl .root))
private def headProgram (snapshot : LawfulPackets logical) : Scheduled.Program logical .ordinal .root :=
  ⟨head, snapshot.formed, .root, headFormed⟩
private abbrev forward : Scheduled.Code := .choice (.emit 2 zero) (.emit 2 last)
private abbrev reverse : Scheduled.Code := .choice (.emit 2 last) (.emit 2 zero)
private def forwardFormed {ctx : Context} : Scheduled.Formed ctx .ordinal .root forward :=
  .choice (.emit (.ordinalZero .root)) (.emit (.ordinalLast .root))
private def reverseFormed {ctx : Context} : Scheduled.Formed ctx .ordinal .root reverse :=
  .choice (.emit (.ordinalLast .root)) (.emit (.ordinalZero .root))
private def tailProgram {ctx : Context} (snapshot : LawfulPackets ctx) (reversed : Bool) :
    Scheduled.Program ctx .ordinal .root :=
  if reversed then ⟨reverse, snapshot.formed, .root, reverseFormed⟩
  else ⟨forward, snapshot.formed, .root, forwardFormed⟩

private theorem extension_eval_eq {ctx : Context} {family : Family} {origin : Expr}
    {firstCode secondCode : Scheduled.Code} (annotation : Has ctx origin (.read family.domain))
    (first : Scheduled.Formed ctx family origin firstCode) (second : Scheduled.Formed ctx family origin secondCode)
    (snapshot : LawfulPackets ctx) (left : Scheduled.Site firstCode) (right : Scheduled.Site secondCode)
    (same : Scheduled.evalSite first snapshot.env () left = Scheduled.evalSite second snapshot.env () right) :
    extendAt annotation first snapshot left = extendAt annotation second snapshot right := by
  have complete := (whole_childAt annotation first snapshot left).trans
    (same.trans (whole_childAt annotation second snapshot right).symm)
  exact congrArg (extend annotation snapshot) (eq_of_heq (Sigma.mk.inj complete).2)

private theorem tail_compatible {ctx : Context} (snapshot : LawfulPackets ctx) (reversed : Bool) :
    HeadCompatible (family := .ordinal) .root forwardFormed snapshot (tailProgram snapshot reversed) := by
  cases reversed with
  | false => intro endpoint; rfl
  | true =>
      intro endpoint
      rw [← query_one_call, ← query_one_call, ← Bank.query_map, ← Bank.query_map]
      have reversedValues : Bank.map (extendAt .root (tailProgram snapshot true).formed snapshot)
          (siteBank (tailProgram snapshot true).raw) =
          [⟨2, extendAt .root forwardFormed snapshot (.right .emit)⟩,
            ⟨2, extendAt .root forwardFormed snapshot (.left .emit)⟩] := by
        change Bank.map (extendAt .root reverseFormed snapshot) (siteBank reverse) = _
        simp only [siteBank, reverse, Scheduled.sites, Bank.map, List.map_cons, List.map_nil,
          List.cons_append, List.nil_append, Scheduled.Site.release]
        rw [extension_eval_eq .root reverseFormed forwardFormed snapshot (.left .emit) (.right .emit) rfl,
          extension_eval_eq .root reverseFormed forwardFormed snapshot (.right .emit) (.left .emit) rfl]
      have forwardValues : Bank.map (extendAt .root (forwardFormed (ctx := ctx)) snapshot) (siteBank forward) =
          [⟨2, extendAt .root forwardFormed snapshot (.left .emit)⟩,
            ⟨2, extendAt .root forwardFormed snapshot (.right .emit)⟩] := by rfl'
      rw [reversedValues, forwardValues]
      by_cases released : 2 ≤ endpoint
      · simp [released]
        exact Finset.pair_comm _ _
      · simp [released]

private abbrev tailCode : Code := .call .ordinal .root forward .done
private def tailFormed {ctx : Context} : Formed ctx tailCode := .call .root forwardFormed .done
private abbrev fullCode : Code := .call .ordinal .root head tailCode
private def fullFormed : Formed logical fullCode := .call .root headFormed tailFormed
private def tailWitness {ctx : Context} (snapshot : LawfulPackets ctx) (reversed : Bool) :
    Supplied (tailFormed (ctx := ctx)) snapshot := by
  unfold tailFormed
  exact .call (family := .ordinal) .root forwardFormed .done snapshot
    (tailProgram snapshot reversed) (tail_compatible snapshot reversed)
    (fun site => .done (extendAt .root (tailProgram snapshot reversed).formed snapshot site))
private def middle : Scheduled.Site head → Bool
  | .left (.right _) => true
  | _ => false
private def witness : Supplied fullFormed initial := by
  unfold fullFormed
  exact .call (family := .ordinal) .root headFormed tailFormed initial (headProgram initial) (fun _ => rfl)
    (fun site => tailWitness (extendAt .root headFormed initial site) (middle site))
private def byValue : Supplied fullFormed initial := by
  unfold fullFormed
  exact .call (family := .ordinal) .root headFormed tailFormed initial (headProgram initial) (fun _ => rfl)
    (fun site => tailWitness (extendAt .root headFormed initial site)
      ((Scheduled.evalSite headFormed initial.env () site).2.val == 1))
private abbrev transformed := witness.subst collapse actual
private abbrev valueTransformed := byValue.subst collapse actual
private def program : RecursivePacketContinuation.Program :=
  ⟨fullCode.subst collapse.data, PacketContinuation.contextFormed, fullFormed.subst collapse⟩
private def firstToken : witness.Token := ⟨.left (.left .emit), .left .emit, ()⟩
private def middleToken : witness.Token := ⟨.left (.right .emit), .left .emit, ()⟩
private def thirdToken : witness.Token := ⟨.right .emit, .right .emit, ()⟩
private abbrev transport := (witness.tokenPullEquiv collapse actual).symm
private def observe (supplied : Supplied program.formed actual) (token : supplied.Token) : Nat :=
  ((supplied.final token).lookup .ordinal 2 .root rfl).2.val
private abbrev routeA := witness.reassociateHeadThenSubst collapse actual
private abbrev routeB := witness.substThenReassociateHead collapse actual
private abbrev compare := witness.reassociateHeadSubstEquiv collapse actual
private abbrev rewritten := transformed.reassociateHeadEquiv
private abbrev compared := rewritten.trans compare
private abbrev shared := witness.reassociateHeadSubstTransport collapse actual
private abbrev composite : transformed.Transport routeA := transformed.reassociateHeadTransport.trans shared
private theorem composite_token_map : composite.tokenEquiv = compared := by
  rw [Supplied.Transport.trans_tokenEquiv, transformed.reassociateHeadTransport_tokenEquiv,
    witness.reassociateHeadSubstTransport_tokenEquiv collapse actual]

theorem image_zero : collapse.data.image 0 = zero := rfl

theorem image_one : collapse.data.image 1 = zero := rfl

/-- Both colliding levels are declared; the selected image is visibly nonidentity. -/
theorem valid_field_collision :
    logical[0]? = some ⟨.ordinal, .root⟩ ∧ logical[1]? = some ⟨.ordinal, .root⟩ ∧
      Expr.field 0 ≠ Expr.field 1 ∧ collapse.data.image 0 = collapse.data.image 1 ∧
      collapse.data.image 0 ≠ Expr.field 0 ∧ collapse.data.image 1 ≠ Expr.field 1 := by
  refine ⟨rfl, rfl, ?_, rfl, ?_, ?_⟩ <;> intro same <;> cases same

/-- The chosen head actually uses the affected field; the table is not an unused parameter. -/
theorem selected_head_changes :
    (Expr.field 1).subst collapse.data.root.raw collapse.data.image = zero ∧
      witness.source.raw = head ∧
      transformed.source.raw = .choice (.choice (.emit 3 zero) (.emit 1 zero)) (.emit 3 zero) ∧
      Scheduled.evalSite headFormed initial.env () (.left (.right .emit)) =
        Scheduled.evalSite (headFormed.subst collapse) actual.env ()
          (Scheduled.Site.substEquiv head collapse.data.root.raw collapse.data.image (.left (.right .emit))) := by
  exact ⟨rfl, rfl, by rfl', by rfl'⟩

/-- Equal whole parents retain distinct site keys and independently chosen tail sources. -/
theorem duplicate_parents_keep_different_plans :
    witness.prefixSnapshot firstToken 1 = witness.prefixSnapshot middleToken 1 ∧
      (witness.headEquiv firstToken).1 ≠ (witness.headEquiv middleToken).1 ∧
      witness.cut 1 firstToken ≠ witness.cut 1 middleToken ∧
      (witness.next (witness.headEquiv firstToken).1).source.raw = forward ∧
      (witness.next (witness.headEquiv middleToken).1).source.raw = reverse ∧
      observe transformed (transport firstToken) = 0 ∧ observe transformed (transport middleToken) = 2 := by
  refine ⟨by rfl', ?_, ?_, rfl, rfl, by rfl', by rfl'⟩
  · intro same
    cases same
  · intro same
    have parents := congrArg Sigma.fst same
    cases parents

theorem delayed_duplicate_orders :
    transformed.bank.query 1 = [] ∧
      (transformed.bank.query 2).map (observe transformed) = [2, 0] ∧
      (transformed.bank.query 3).map (observe transformed) = [0, 2, 2, 0, 0, 2] ∧
      transformed.release (transport firstToken) = 3 ∧
      transformed.release (transport middleToken) = 2 ∧
      transformed.release (transport thirdToken) = 3 := by
  exact ⟨by rfl', by rfl', by rfl', by rfl', by rfl', by rfl'⟩

/-- Both token directions and each lexical cut use the actual noninjective table. -/
theorem all_depth_substitution_controls (original : witness.Token) (current : transformed.Token)
    (depth : Nat) :
    (witness.tokenPullEquiv collapse actual) (transport original) = original ∧
      transport ((witness.tokenPullEquiv collapse actual) current) = current ∧
      witness.cutPullEquivAt collapse actual rfl depth (transformed.cut depth current) =
        witness.cut depth (witness.tokenPullEquiv collapse actual current) ∧
      pullSnapshot (Supplied.prefixTable fullFormed collapse depth)
          (transformed.prefixSnapshot current depth) =
        witness.prefixSnapshot (witness.tokenPullEquiv collapse actual current) depth :=
  ⟨(witness.tokenPullEquiv collapse actual).apply_symm_apply original,
    (witness.tokenPullEquiv collapse actual).symm_apply_apply current,
    witness.cut_substitutionAt collapse actual rfl current depth,
    witness.prefix_substitution collapse actual current depth⟩

theorem transport_keeps_distinct_parent_incidence :
    transport firstToken ≠ transport middleToken ∧
      transformed.cut 1 (transport firstToken) ≠ transformed.cut 1 (transport middleToken) := by
  constructor
  · intro same
    have original := transport.injective same
    cases original
  · intro same
    have parents := congrArg (witness.cutPullEquivAt collapse actual rfl 1) same
    rw [(all_depth_substitution_controls firstToken (transport firstToken) 1).2.2.1,
      (all_depth_substitution_controls middleToken (transport middleToken) 1).2.2.1] at parents
    simp only [transport, Equiv.apply_symm_apply] at parents
    exact duplicate_parents_keep_different_plans.2.2.1 parents

private def prefixInclusion (code : Code) (ctx : Context) (depth : Nat) :
    Context.Inclusion ctx (code.prefixContext ctx depth) := by
  induction code generalizing ctx depth with
  | done => exact Context.Inclusion.refl ctx
  | call family origin producer continuation ih =>
      cases depth with
      | zero => exact Context.Inclusion.refl ctx
      | succ depth =>
          exact (Context.inclusion_append ctx [⟨family, origin⟩]).trans
            (ih (ctx ++ [⟨family, origin⟩]) depth)

private theorem prefix_lookup_old {ctx : Context} {code : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Supplied formed snapshot)
    (token : supplied.Token) (depth : Nat) {family : Family} {level : Nat} {origin : Expr}
    (found : ctx[level]? = some ⟨family, origin⟩) :
    (supplied.prefixSnapshot token depth).lookup family level origin
        (prefixInclusion code ctx depth level ⟨family, origin⟩ found) =
      snapshot.lookup family level origin found := by
  induction supplied generalizing depth with
  | done => rfl
  | call annotation prescribed body snapshot actual compatible next ih =>
      cases depth with
      | zero => rfl
      | succ depth =>
          exact (ih token.1 token.2 depth
            (Context.inclusion_append _ _ level ⟨family, origin⟩ found)).trans
              (extend_lookup_old annotation snapshot (childAt annotation actual.formed snapshot token.1) found)

/-- The actual old field is read before any pullback, even though both images omit it. -/
theorem transformed_prefix_retains_forgotten_field (token : transformed.Token) (depth : Nat) :
    (transformed.prefixSnapshot token depth).lookup .ordinal 0 .root
        (prefixInclusion _ _ depth 0 ⟨.ordinal, .root⟩ rfl) = PacketContinuation.actualOrdinal packet ∧
      ((transformed.prefixSnapshot token depth).lookup .ordinal 0 .root
        (prefixInclusion _ _ depth 0 ⟨.ordinal, .root⟩ rfl)).2.val = 1 ∧
      (initial.lookup .ordinal 0 .root rfl).2.val = 0 ∧
      (initial.lookup .ordinal 1 .root rfl).2.val = 0 := by
  have retained := (prefix_lookup_old transformed token depth rfl).trans
    (CompletedPacketContext.snapshot_ordinal packet)
  refine ⟨retained, ?_, by rfl', by rfl'⟩
  rw [retained]
  rfl

/-- Choosing the tail by the equal parent value loses the stored middle incidence and order. -/
theorem value_choice_preserves_support_but_corrupts_order (endpoint : Nat) :
    ((transformed.bank.query endpoint).map transformed.final).toFinset =
        ((valueTransformed.bank.query endpoint).map valueTransformed.final).toFinset ∧
      (transformed.bank.query 3).map (observe transformed) ≠
        (valueTransformed.bank.query 3).map (observe valueTransformed) ∧
      observe transformed (transport middleToken) = 2 ∧
      observe valueTransformed ((byValue.tokenPullEquiv collapse actual).symm
        ⟨.left (.right .emit), .left .emit, ()⟩) = 0 := by
  refine ⟨(transformed.compatible_support endpoint).trans (valueTransformed.compatible_support endpoint).symm,
    ?_, by rfl', by rfl'⟩
  have original : (transformed.bank.query 3).map (observe transformed) = [0, 2, 2, 0, 0, 2] := by rfl'
  have replaced : (valueTransformed.bank.query 3).map (observe valueTransformed) = [0, 2, 0, 2, 0, 2] := by rfl'
  rw [original, replaced]
  decide

private def unrelated : LawfulPackets logical :=
  ((LawfulPackets.nil 1).snoc .root (⟨(1 : Fin 3), (0 : Fin 3)⟩ : Packet .ordinal) rfl).snoc
    .root (⟨(1 : Fin 3), (2 : Fin 3)⟩ : Packet .ordinal) rfl

/-- Substitution agrees at its pulled snapshot, not at an arbitrary logical reevaluation. -/
theorem arbitrary_reevaluation_can_change_head :
    (Scheduled.evalSite headFormed unrelated.env () (.left (.left .emit))).2.val = 2 ∧
      (Scheduled.evalSite (headFormed.subst collapse) actual.env ()
        (Scheduled.Site.substEquiv head collapse.data.root.raw collapse.data.image (.left (.left .emit)))).2.val = 0 := by
  exact ⟨by rfl', by rfl'⟩

/-- Logical transport keeps the original caller equation; it supplies no further native invocation. -/
theorem transformed_token_keeps_actual_return :
    (packet, transport firstToken) ∈ (run packet transformed).query 3 ∧
      dependent_sequential.Program.run packet.call.program packet.call.head packet.call.before =
        ok (.Ok completed, 2#usize) := by
  constructor
  · rw [ordered_query]
    apply List.mem_map.mpr
    refine ⟨transport firstToken, ?_, rfl⟩
    apply (transformed.mem_query_iff _ 3).mpr
    rw [delayed_duplicate_orders.2.2.2.1]
  · exact packet.program_return

private theorem routeB_observations (endpoint : Nat) :
    (routeB.bank.query endpoint).map (observe routeB) =
      (transformed.bank.query endpoint).map (observe transformed) := by
  erw [← transformed.reassociateHead_query endpoint, List.map_map]
  apply List.map_congr_left
  intro token _
  exact congrArg (fun snapshot : LawfulPackets (program.raw.finalContext PacketContinuation.context) =>
    (snapshot.lookup .ordinal 2 .root rfl).2.val) (transformed.reassociateHead_final token)

private theorem routeA_observations (endpoint : Nat) :
    (routeA.bank.query endpoint).map (observe routeA) =
      (transformed.bank.query endpoint).map (observe transformed) := by
  rw [← composite.query endpoint, List.map_map]
  apply List.map_congr_left
  intro token _
  exact congrArg (fun snapshot : LawfulPackets (program.raw.finalContext PacketContinuation.context) =>
    (snapshot.lookup .ordinal 2 .root rfl).2.val) (composite.final token)

/-- Both actual transformed banks and their Packet-tagged observations retain exact order. -/
theorem both_routes_ordered_queries (endpoint : Nat) :
    Bank.map compare routeB.bank = routeA.bank ∧
      (routeB.bank.query endpoint).map compare = routeA.bank.query endpoint ∧
      ((run packet routeB).query endpoint).map
          (RecursiveSuppliedPacketModelSubstitution.comparison collapse packet witness) =
        (run packet routeA).query endpoint ∧
      ((run packet routeA).query endpoint).map (erase routeA) =
        ((run packet routeB).query endpoint).map (erase routeB) :=
  ⟨witness.reassociateHeadSubst_bank collapse actual,
    witness.reassociateHeadSubst_query collapse actual endpoint,
    RecursiveSuppliedPacketModelSubstitution.ordered_query collapse packet witness endpoint,
    RecursiveSuppliedPacketModelSubstitution.observations collapse packet witness endpoint⟩

theorem both_routes_delayed_duplicate_orders :
    routeA.bank.query 1 = [] ∧ routeB.bank.query 1 = [] ∧
      (routeA.bank.query 2).map (observe routeA) = [2, 0] ∧
      (routeB.bank.query 2).map (observe routeB) = [2, 0] ∧
      (routeA.bank.query 3).map (observe routeA) = [0, 2, 2, 0, 0, 2] ∧
      (routeB.bank.query 3).map (observe routeB) = [0, 2, 2, 0, 0, 2] := by
  have emptyB : routeB.bank.query 1 = [] := by
    erw [← transformed.reassociateHead_query 1, delayed_duplicate_orders.1]
    rfl
  have emptyA : routeA.bank.query 1 = [] := by
    rw [← witness.reassociateHeadSubst_query collapse actual 1, emptyB]
    rfl
  exact ⟨emptyA, emptyB,
    (routeA_observations 2).trans delayed_duplicate_orders.2.1,
    (routeB_observations 2).trans delayed_duplicate_orders.2.1,
    (routeA_observations 3).trans delayed_duplicate_orders.2.2.1,
    (routeB_observations 3).trans delayed_duplicate_orders.2.2.1⟩

theorem both_routes_release_maxima :
    routeA.release (compared (transport firstToken)) = 3 ∧
      routeA.release (compared (transport middleToken)) = 2 ∧
      routeA.release (compared (transport thirdToken)) = 3 ∧
      routeB.release (rewritten (transport firstToken)) = 3 ∧
      routeB.release (rewritten (transport middleToken)) = 2 ∧
      routeB.release (rewritten (transport thirdToken)) = 3 := by
  have releaseA (token : transformed.Token) : routeA.release (compared token) = transformed.release token :=
    (congrArg (fun equivalence : transformed.Token ≃ routeA.Token => routeA.release (equivalence token))
      composite_token_map).symm.trans (composite.release token)
  exact ⟨(releaseA _).trans delayed_duplicate_orders.2.2.2.1,
    (releaseA _).trans delayed_duplicate_orders.2.2.2.2.1,
    (releaseA _).trans delayed_duplicate_orders.2.2.2.2.2,
    (transformed.reassociateHead_release _).trans delayed_duplicate_orders.2.2.2.1,
    (transformed.reassociateHead_release _).trans delayed_duplicate_orders.2.2.2.2.1,
    (transformed.reassociateHead_release _).trans delayed_duplicate_orders.2.2.2.2.2⟩

/-- The structural parent cast and both occurrence directions are visible in this collision fixture. -/
theorem both_route_inverse_and_square (current : transformed.Token) (original : witness.Token)
    (left : routeB.Token) (right : routeA.Token) :
    compare.symm (compare left) = left ∧ compare (compare.symm right) = right ∧
      (routeA.headEquiv (compare left)).1 =
        witness.reassociateHeadSubstSiteEquiv collapse actual (routeB.headEquiv left).1 ∧
      witness.reassociateHead.tokenPullEquiv collapse actual (compared current) =
        witness.reassociateHeadEquiv (witness.tokenPullEquiv collapse actual current) ∧
      compare.symm ((witness.reassociateHead.tokenPullEquiv collapse actual).symm
        (witness.reassociateHeadEquiv original)) = rewritten (transport original) :=
  ⟨compare.symm_apply_apply left, compare.apply_symm_apply right,
    witness.reassociateHeadSubst_parent collapse actual left,
    witness.reassociateHeadSubst_square collapse actual current,
    witness.reassociateHeadSubst_square_inverse collapse actual original⟩

/-- Cuts and full transformed snapshots are compared before any information-losing pullback. -/
theorem all_depth_route_controls (token : routeB.Token) (depth : Nat)
    (left : (routeB.take depth).Token) (right : (routeA.take depth).Token) :
    witness.reassociateHeadSubstCutEquiv collapse actual depth (routeB.cut depth token) =
        routeA.cut depth (compare token) ∧
      routeA.prefixSnapshot (compare token) depth = routeB.prefixSnapshot token depth ∧
      routeA.final (compare token) = routeB.final token ∧
      routeA.release (compare token) = routeB.release token ∧
      (routeA.take depth).release (witness.reassociateHeadSubstCutEquiv collapse actual depth left) =
        (routeB.take depth).release left ∧
      (witness.reassociateHeadSubstCutEquiv collapse actual depth).symm
          (witness.reassociateHeadSubstCutEquiv collapse actual depth left) = left ∧
      witness.reassociateHeadSubstCutEquiv collapse actual depth
          ((witness.reassociateHeadSubstCutEquiv collapse actual depth).symm right) = right :=
  ⟨witness.reassociateHeadSubst_cut collapse actual token depth,
    witness.reassociateHeadSubst_prefix collapse actual token depth,
    witness.reassociateHeadSubst_final collapse actual token,
    witness.reassociateHeadSubst_release collapse actual token,
    witness.reassociateHeadSubst_cut_release collapse actual depth left,
    (witness.reassociateHeadSubstCutEquiv collapse actual depth).symm_apply_apply left,
    (witness.reassociateHeadSubstCutEquiv collapse actual depth).apply_symm_apply right⟩

/-- The omitted actual whole field remains directly observable on each transformed route. -/
theorem both_route_prefixes_retain_forgotten_field (token : routeB.Token) (depth : Nat) :
    (routeA.prefixSnapshot (compare token) depth).lookup .ordinal 0 .root
        (prefixInclusion _ _ depth 0 ⟨.ordinal, .root⟩ rfl) = PacketContinuation.actualOrdinal packet ∧
      (routeB.prefixSnapshot token depth).lookup .ordinal 0 .root
        (prefixInclusion _ _ depth 0 ⟨.ordinal, .root⟩ rfl) = PacketContinuation.actualOrdinal packet ∧
      ((routeA.prefixSnapshot (compare token) depth).lookup .ordinal 0 .root
        (prefixInclusion _ _ depth 0 ⟨.ordinal, .root⟩ rfl)).2.val = 1 ∧
      ((routeB.prefixSnapshot token depth).lookup .ordinal 0 .root
        (prefixInclusion _ _ depth 0 ⟨.ordinal, .root⟩ rfl)).2.val = 1 := by
  have retainedA := (prefix_lookup_old routeA (compare token) depth rfl).trans
    (CompletedPacketContext.snapshot_ordinal packet)
  have retainedB := (prefix_lookup_old routeB token depth rfl).trans
    (CompletedPacketContext.snapshot_ordinal packet)
  refine ⟨retainedA, retainedB, ?_, ?_⟩
  · rw [retainedA]
    rfl
  · rw [retainedB]
    rfl

private theorem first_member : transport firstToken ∈ transformed.bank.query 3 := by
  apply (transformed.mem_query_iff _ 3).mpr
  rw [delayed_duplicate_orders.2.2.2.1]

theorem compared_given_token_keeps_actual_return :
    (packet, compared (transport firstToken)) ∈ (run packet routeA).query 3 ∧
      erase routeA (packet, compared (transport firstToken)) = (packet, transformed.final (transport firstToken)) ∧
      (∀ depth, routeA.prefixSnapshot (compared (transport firstToken)) depth =
        transformed.prefixSnapshot (transport firstToken) depth) ∧
      dependent_sequential.Program.run packet.call.program packet.call.head packet.call.before =
        ok (.Ok completed, 2#usize) := by
  have retained := RecursiveSuppliedPacketModelSubstitution.given_token collapse packet witness
    (transport firstToken) 3 first_member
  exact ⟨retained.1, retained.2.1, retained.2.2.1, retained.2.2.2.2.2⟩

private abbrev rootValues : Nat ⥤ Type := (Functor.const Nat).obj Bool
private abbrev outer : Minerva.Affect.Formation.Tail rootValues := .assignment
private noncomputable def point : (totalFunctor outer.context).Elements :=
  ⟨0, ⟨Behavior.pure false, { app _ _ _ := 11, coherent _ _ _ _ := rfl }⟩⟩
private noncomputable def futurePoint : (totalFunctor outer.context).Elements :=
  ⟨3, (totalFunctor outer.context).map (homOfLE (show 0 ≤ 3 by decide)) point.2⟩
private noncomputable def futureArrow : point ⟶ futurePoint :=
  CategoryOfElements.homMk _ _ (homOfLE (show 0 ≤ 3 by decide)) rfl

theorem compared_model_token_keeps_actual_return :
    (packet, routeA.final (compared (transport firstToken))) ∈
        (RecursivePacketModel.profile program outer point packet).app futureArrow ∧
      dependent_sequential.Program.run packet.call.program packet.call.head packet.call.before =
        ok (.Ok completed, 2#usize) :=
  RecursiveSuppliedPacketModelSubstitution.model_given_token collapse packet witness outer futureArrow
    (transport firstToken) first_member

/-- The common-transformed consumer uses the same shared Packet bank and observation laws. -/
theorem shared_route_tagged_transport (endpoint : Nat) :
    Bank.map (transportTaggedEquiv shared) (run packet routeB) = run packet routeA ∧
      ((run packet routeB).query endpoint).map (transportTaggedEquiv shared) =
        (run packet routeA).query endpoint ∧
      ((run packet routeA).query endpoint).map (erase routeA) =
        ((run packet routeB).query endpoint).map (erase routeB) ∧
      (routeA.bank.query 3).map (observe routeA) = [0, 2, 2, 0, 0, 2] :=
  ⟨transport_bank shared, transport_query shared endpoint, transport_observations shared endpoint,
    both_routes_delayed_duplicate_orders.2.2.2.2.1⟩

private theorem rewritten_member : rewritten (transport firstToken) ∈ routeB.bank.query 3 := by
  have retained := transport_given_token transformed.reassociateHeadTransport (transport firstToken) 3 first_member
  rw [transformed.reassociateHeadTransport_tokenEquiv] at retained
  exact retained.1

/-- Both exact-token transfers reach the existing model without choosing a replacement from support. -/
theorem shared_compared_token_reaches_model :
    shared.tokenEquiv (rewritten (transport firstToken)) ∈ routeA.bank.query 3 ∧
      (packet, shared.tokenEquiv (rewritten (transport firstToken))) ∈ (run packet routeA).query 3 ∧
      erase routeA (packet, shared.tokenEquiv (rewritten (transport firstToken))) =
        (packet, routeB.final (rewritten (transport firstToken))) ∧
      (packet, routeA.final (shared.tokenEquiv (rewritten (transport firstToken)))) ∈
        (RecursivePacketModel.profile program outer point packet).app futureArrow ∧
      dependent_sequential.Program.run packet.call.program packet.call.head packet.call.before =
        ok (.Ok completed, 2#usize) := by
  have retained := transport_given_token shared (rewritten (transport firstToken)) 3 rewritten_member
  have supported := transport_model_given_token program outer futureArrow shared
    (rewritten (transport firstToken)) rewritten_member
  exact ⟨retained.1, retained.2.1, retained.2.2.1, supported.1, supported.2⟩

theorem shared_route_all_cut_incidence (depth endpoint : Nat) {first last : Nat}
    (bounded : first ≤ last) (answer : ClosedContinuation.Packet × (routeB.take last).Token) :
    Bank.map (transportCutTaggedEquiv shared depth) (run packet (routeB.take depth)) =
        run packet (routeA.take depth) ∧
      ((run packet (routeB.take depth)).query endpoint).map (transportCutTaggedEquiv shared depth) =
        (run packet (routeA.take depth)).query endpoint ∧
      ((transportCutTaggedEquiv shared last answer).1,
          routeA.restrictCut first last bounded (transportCutTaggedEquiv shared last answer).2) =
        transportCutTaggedEquiv shared first
          (answer.1, routeB.restrictCut first last bounded answer.2) :=
  ⟨transport_cut_bank shared depth, transport_cut_query shared depth endpoint,
    transport_cut_naturality shared bounded answer⟩

private abbrev deadTail : Code := .call .ordinal .root .empty .done
private def deadTailFormed {ctx : Context} : Formed ctx deadTail := .call .root .empty .done
private abbrev deadMiddle : Code := .call .ordinal .root (.emit 2 zero) deadTail
private def deadMiddleFormed {ctx : Context} : Formed ctx deadMiddle :=
  .call .root (.emit (.ordinalZero .root)) deadTailFormed
private abbrev deadCode : Code := .call .ordinal .root head deadMiddle
private def deadFormed : Formed logical deadCode := .call .root headFormed deadMiddleFormed
private abbrev deadOriginal := Supplied.canonical deadFormed initial
private abbrev deadSubstituted := deadOriginal.subst collapse actual
private abbrev deadA := deadOriginal.reassociateHeadThenSubst collapse actual
private abbrev deadB := deadOriginal.substThenReassociateHead collapse actual
private abbrev deadShared := deadOriginal.reassociateHeadSubstTransport collapse actual
private def deadOriginalCut : (deadOriginal.take 2).Token := ⟨.left (.right .emit), .emit, ()⟩
private abbrev deadSubstitutedCut :=
  (deadOriginal.cutPullEquivAt collapse actual rfl 2).symm deadOriginalCut
private abbrev deadBCut := deadSubstituted.reassociateHeadTransport.cutEquiv 2 deadSubstitutedCut

/-- Empty complete routes still transport an observable cut containing the forgotten actual field. -/
theorem shared_empty_routes_keep_observable_cut (depth endpoint : Nat) {first last : Nat}
    (bounded : first ≤ last) (answer : ClosedContinuation.Packet × (deadB.take last).Token) :
    deadB.bank = [] ∧ deadA.bank = [] ∧
      ((run packet (deadB.take 2)).query 2).length = 1 ∧
      ((run packet (deadA.take 2)).query 2).length = 1 ∧
      ((deadB.take 2).final deadBCut).lookup .ordinal 0 .root rfl = PacketContinuation.actualOrdinal packet ∧
      ((deadA.take 2).final (deadShared.cutEquiv 2 deadBCut)).lookup .ordinal 0 .root rfl =
        PacketContinuation.actualOrdinal packet ∧
      ((run packet (deadB.take depth)).query endpoint).map (transportCutTaggedEquiv deadShared depth) =
        (run packet (deadA.take depth)).query endpoint ∧
      ((transportCutTaggedEquiv deadShared last answer).1,
          deadA.restrictCut first last bounded (transportCutTaggedEquiv deadShared last answer).2) =
        transportCutTaggedEquiv deadShared first
          (answer.1, deadB.restrictCut first last bounded answer.2) := by
  have empty : deadSubstituted.bank = [] := by rfl'
  have emptyB : deadB.bank = [] := by
    erw [← deadSubstituted.reassociateHeadTransport.bank, empty]
    rfl
  have emptyA : deadA.bank = [] := by
    rw [← deadShared.bank, emptyB]
    rfl
  have countB : ((run packet (deadB.take 2)).query 2).length = 1 := by rfl'
  have counts := congrArg List.length (transport_cut_query deadShared 2 2)
  have countA : ((run packet (deadA.take 2)).query 2).length = 1 := by
    have same : ((run packet (deadA.take 2)).query 2).length =
        ((run packet (deadB.take 2)).query 2).length := by
      simpa only [List.length_map] using counts.symm
    exact same.trans countB
  have original : ((deadSubstituted.take 2).final deadSubstitutedCut).lookup .ordinal 0 .root rfl =
      PacketContinuation.actualOrdinal packet := by rfl'
  have keptB : ((deadB.take 2).final deadBCut).lookup .ordinal 0 .root rfl =
      PacketContinuation.actualOrdinal packet := by
    erw [deadSubstituted.reassociateHeadTransport.cut_final 2 deadSubstitutedCut]
    exact original
  refine ⟨emptyB, emptyA, countB, countA, keptB, ?_, transport_cut_query deadShared depth endpoint,
    transport_cut_naturality deadShared bounded answer⟩
  rw [deadShared.cut_final 2 deadBCut]
  exact keptB

private theorem composite_tagged_value (answer : ClosedContinuation.Packet × transformed.Token) :
    transportTaggedEquiv composite answer =
      transportTaggedEquiv shared (transportTaggedEquiv transformed.reassociateHeadTransport answer) := by
  unfold transportTaggedEquiv
  rw [composite_token_map, transformed.reassociateHeadTransport_tokenEquiv,
    witness.reassociateHeadSubstTransport_tokenEquiv collapse actual]
  rfl

/-- Direct and stepwise composition retain the same actual Packet and exact ordered tokens. -/
theorem composed_exact_tagged_queries (endpoint : Nat) :
    Bank.map (transportTaggedEquiv composite) (run packet transformed) = run packet routeA ∧
      ((run packet transformed).query endpoint).map (transportTaggedEquiv composite) =
        (run packet routeA).query endpoint ∧
      ((run packet transformed).query endpoint).map (transportTaggedEquiv composite) =
        (((run packet transformed).query endpoint).map
          (transportTaggedEquiv transformed.reassociateHeadTransport)).map (transportTaggedEquiv shared) := by
  refine ⟨transport_bank composite, transport_query composite endpoint, ?_⟩
  rw [List.map_map]
  exact List.map_congr_left (fun answer _ => composite_tagged_value answer)

private def firstOtherToken : witness.Token := ⟨.left (.left .emit), .right .emit, ()⟩
private def middleOtherToken : witness.Token := ⟨.left (.right .emit), .right .emit, ()⟩
private def thirdOtherToken : witness.Token := ⟨.right .emit, .left .emit, ()⟩
private abbrev routeAToken (original : witness.Token) : routeA.Token :=
  (witness.reassociateHead.tokenPullEquiv collapse actual).symm (witness.reassociateHeadEquiv original)
private def routeAFirstZero : routeA.Token := routeAToken firstToken
private def routeAFirstLast : routeA.Token := routeAToken firstOtherToken
private def routeAMiddleLast : routeA.Token := routeAToken middleToken
private def routeAMiddleZero : routeA.Token := routeAToken middleOtherToken
private def routeAThirdZero : routeA.Token := routeAToken thirdOtherToken
private def routeAThirdLast : routeA.Token := routeAToken thirdToken
private theorem composite_original_image (original : witness.Token) :
    composite.tokenEquiv (transport original) = routeAToken original := by
  rw [composite_token_map]
  exact (congrArg compare (witness.reassociateHeadSubst_square_inverse collapse actual original)).symm.trans
    (compare.apply_symm_apply _)
private theorem routeA_named_release (original : witness.Token) :
    routeA.release (routeAToken original) = witness.release original := by
  have retained := witness.reassociateHead.release_substitution collapse actual (routeAToken original)
  rw [Equiv.apply_symm_apply] at retained
  exact retained.trans (witness.reassociateHead_release original)
private theorem transformed_query_original (endpoint : Nat) :
    transformed.bank.query endpoint = (witness.bank.query endpoint).map transport := by
  have retained := congrArg (List.map transport) (witness.query_substitution collapse actual endpoint)
  have cancel : transport ∘ (witness.tokenPullEquiv collapse actual) = id :=
    funext (witness.tokenPullEquiv collapse actual).symm_apply_apply
  rw [List.map_map, cancel, List.map_id] at retained
  exact retained
private def transformedSix : List transformed.Token :=
  [transport firstToken, transport firstOtherToken, transport middleToken,
    transport middleOtherToken, transport thirdOtherToken, transport thirdToken]
private def routeASix : List routeA.Token :=
  [routeAFirstZero, routeAFirstLast, routeAMiddleLast, routeAMiddleZero, routeAThirdZero, routeAThirdLast]
private theorem six_images : transformedSix.map composite.tokenEquiv = routeASix := by
  simp only [transformedSix, routeASix, List.map_cons, List.map_nil, composite_original_image,
    routeAFirstZero, routeAFirstLast, routeAMiddleLast, routeAMiddleZero, routeAThirdZero, routeAThirdLast]
private theorem routeA_query_two : (run packet routeA).query 2 =
    [(packet, routeAMiddleLast), (packet, routeAMiddleZero)] := by
  have source : transformed.bank.query 2 = [transport middleToken, transport middleOtherToken] := by
    rw [transformed_query_original]
    rfl'
  rw [ordered_query, ← composite.query 2, source]
  simp only [List.map_cons, List.map_nil, composite_original_image, routeAMiddleLast, routeAMiddleZero]
private theorem routeA_query_three : (run packet routeA).query 3 =
    routeASix.map (fun token => (packet, token)) := by
  have source : transformed.bank.query 3 = transformedSix := by
    rw [transformed_query_original]
    rfl'
  rw [ordered_query, ← composite.query 3, source, six_images]

/-- Six named images and inverses retain delayed releases and the middle child's reverse order. -/
theorem composed_six_images_and_timing :
    transformedSix.map composite.tokenEquiv = routeASix ∧
      routeASix.map composite.tokenEquiv.symm = transformedSix ∧
      routeASix.map routeA.release = [3, 3, 2, 2, 3, 3] ∧
      (run packet routeA).query 2 = [(packet, routeAMiddleLast), (packet, routeAMiddleZero)] ∧
      (run packet routeA).query 3 = routeASix.map (fun token => (packet, token)) ∧
      (routeA.bank.query 2).map (observe routeA) = [2, 0] ∧
      (routeA.bank.query 3).map (observe routeA) = [0, 2, 2, 0, 0, 2] := by
  have inverse := congrArg (List.map composite.tokenEquiv.symm) six_images
  have back : routeASix.map composite.tokenEquiv.symm = transformedSix := by
    have cancel : composite.tokenEquiv.symm ∘ composite.tokenEquiv = id :=
      funext composite.tokenEquiv.symm_apply_apply
    rw [List.map_map, cancel, List.map_id] at inverse
    exact inverse.symm
  have releases : routeASix.map routeA.release = [3, 3, 2, 2, 3, 3] := by
    simp only [routeASix, List.map_cons, List.map_nil, routeAFirstZero, routeAFirstLast, routeAMiddleLast,
      routeAMiddleZero, routeAThirdZero, routeAThirdLast, routeA_named_release]
    rfl'
  exact ⟨six_images, back, releases, routeA_query_two, routeA_query_three,
    both_routes_delayed_duplicate_orders.2.2.1, both_routes_delayed_duplicate_orders.2.2.2.2.1⟩

private def commonParent := RecursivePacketReturnViews.parentValue transformed 1 (packet, transport firstToken)
private theorem transformed_parent_bank : RecursivePacketReturnViews.parentBank transformed 1 =
    [⟨3, commonParent⟩, ⟨1, commonParent⟩, ⟨3, commonParent⟩] := by rfl'
private theorem transformed_parent_constant (answer : ClosedContinuation.Packet × transformed.Token) :
    RecursivePacketReturnViews.parentValue transformed 1 answer = commonParent := by
  rcases answer with ⟨tag, token⟩
  obtain ⟨original, rfl⟩ := transport.surjective token
  rcases original with ⟨site, tail⟩
  cases site with
  | left site => cases site <;> rename_i emitted <;> cases emitted <;> rfl'
  | right site => cases site; rfl'
private theorem transformed_survives (answer : ClosedContinuation.Packet × transformed.Token) :
    RecursivePacketReturnViews.Survives transformed 1 answer := by
  change ∀ event ∈ RecursivePacketReturnViews.parentBank transformed 1,
    event.value = RecursivePacketReturnViews.parentValue transformed 1 answer
  rw [transformed_parent_bank, transformed_parent_constant]
  intro event retained
  simp only [List.mem_cons, List.not_mem_nil, or_false] at retained
  rcases retained with rfl | rfl | rfl <;> rfl
private theorem transformed_selected_raw (endpoint : Nat) :
    (RecursivePacketReturnViews.selected transformed 1).query endpoint = (run packet transformed).query endpoint := by
  rw [RecursivePacketReturnViews.selected_query]
  simp [transformed_survives]
private theorem routeA_selected_raw (endpoint : Nat) :
    (RecursivePacketReturnViews.selected routeA 1).query endpoint = (run packet routeA).query endpoint := by
  rw [← RecursivePacketReturnViews.transport_selected_query composite 1 endpoint,
    transformed_selected_raw, transport_query composite endpoint]

/-- All actual parent events survive, and proof erasure retains the two and six exact displayed tokens. -/
theorem composed_selected_displayed (endpoint : Nat) :
    RecursivePacketReturnViews.parentBank transformed 1 =
        [⟨3, commonParent⟩, ⟨1, commonParent⟩, ⟨3, commonParent⟩] ∧
      (∀ answer : ClosedContinuation.Packet × transformed.Token,
        RecursivePacketReturnViews.Survives transformed 1 answer) ∧
      (RecursivePacketReturnViews.displayedQuery routeA 1 2).map Subtype.val =
        [(packet, routeAMiddleLast), (packet, routeAMiddleZero)] ∧
      (RecursivePacketReturnViews.displayedQuery routeA 1 3).map Subtype.val =
        routeASix.map (fun token => (packet, token)) ∧
      ((RecursivePacketReturnViews.displayedQuery transformed 1 endpoint).map Subtype.val).map
          (transportTaggedEquiv composite) =
        (((RecursivePacketReturnViews.displayedQuery transformed 1 endpoint).map Subtype.val).map
          (transportTaggedEquiv transformed.reassociateHeadTransport)).map (transportTaggedEquiv shared) ∧
      ((RecursivePacketReturnViews.displayedQuery transformed 1 endpoint).map Subtype.val).map
          (transportTaggedEquiv composite) =
        (RecursivePacketReturnViews.displayedQuery routeA 1 endpoint).map Subtype.val ∧
      (((RecursivePacketReturnViews.displayedQuery transformed 1 endpoint).map Subtype.val).map
          (transportTaggedEquiv transformed.reassociateHeadTransport)).map (transportTaggedEquiv shared) =
        (RecursivePacketReturnViews.displayedQuery routeA 1 endpoint).map Subtype.val := by
  have stepwise : ((RecursivePacketReturnViews.displayedQuery transformed 1 endpoint).map Subtype.val).map
      (transportTaggedEquiv composite) =
      (((RecursivePacketReturnViews.displayedQuery transformed 1 endpoint).map Subtype.val).map
        (transportTaggedEquiv transformed.reassociateHeadTransport)).map (transportTaggedEquiv shared) := by
    simp only [List.map_map, Function.comp_def]
    exact List.map_congr_left (fun answer _ => composite_tagged_value answer.val)
  have direct := RecursivePacketReturnViews.transport_displayedQuery_values composite 1 endpoint
  refine ⟨transformed_parent_bank, transformed_survives, ?_, ?_, stepwise, direct, stepwise.symm.trans direct⟩
  · rw [RecursivePacketReturnViews.displayedQuery_values, routeA_selected_raw, routeA_query_two]
  · rw [RecursivePacketReturnViews.displayedQuery_values, routeA_selected_raw, routeA_query_three]

/-- The selected logical answer retains the original caller and actual omitted ordinal. -/
theorem composed_selected_actual_return :
    (packet, routeAMiddleLast) ∈ (RecursivePacketReturnViews.selected routeA 1).query 2 ∧
      dependent_sequential.Program.run packet.call.program packet.call.head packet.call.before =
        ok (.Ok completed, 2#usize) ∧
      (∀ depth, (routeA.prefixSnapshot routeAMiddleLast depth).lookup .ordinal 0 .root
        (prefixInclusion _ _ depth 0 ⟨.ordinal, .root⟩ rfl) = PacketContinuation.actualOrdinal packet) ∧
      ((routeA.prefixSnapshot routeAMiddleLast 1).lookup .ordinal 0 .root rfl).2.val = 1 ∧
      (initial.lookup .ordinal 0 .root rfl).2.val = 0 ∧
      (initial.lookup .ordinal 1 .root rfl).2.val = 0 := by
  have member : (packet, routeAMiddleLast) ∈ (RecursivePacketReturnViews.selected routeA 1).query 2 := by
    rw [routeA_selected_raw, routeA_query_two]
    exact List.mem_cons_self
  have native := RecursivePacketReturnViews.selected_actual_return routeA 1 _ 2 member
  have retained (depth : Nat) : (routeA.prefixSnapshot routeAMiddleLast depth).lookup .ordinal 0 .root
      (prefixInclusion _ _ depth 0 ⟨.ordinal, .root⟩ rfl) = PacketContinuation.actualOrdinal packet :=
    (prefix_lookup_old routeA routeAMiddleLast depth rfl).trans
      (CompletedPacketContext.snapshot_ordinal packet)
  refine ⟨member, native.2, retained, ?_, by rfl', by rfl'⟩
  erw [retained 1]
  rfl

private abbrev deadComposite : deadSubstituted.Transport deadA :=
  deadSubstituted.reassociateHeadTransport.trans deadShared
private abbrev deadACut : (deadA.take 2).Token := deadShared.cutEquiv 2 deadBCut
private theorem dead_composite_image : deadComposite.cutEquiv 2 deadSubstitutedCut = deadACut := by
  exact congrArg (fun equivalence : (deadSubstituted.take 2).Token ≃ (deadA.take 2).Token =>
    equivalence deadSubstitutedCut) (Supplied.Transport.trans_cutEquiv _ _ 2)

/-- A live cut retains its Packet and forgotten field while zero, full and oversized cuts remain coherent. -/
theorem composed_dead_cut_controls (depth endpoint : Nat) {first last : Nat}
    (bounded : first ≤ last) (answer : ClosedContinuation.Packet × (deadSubstituted.take last).Token) :
    deadSubstituted.bank = [] ∧ deadB.bank = [] ∧ deadA.bank = [] ∧
      ((run packet (deadSubstituted.take 2)).query 2) = [(packet, deadSubstitutedCut)] ∧
      ((run packet (deadA.take 2)).query 2) = [(packet, deadACut)] ∧
      deadComposite.cutEquiv 2 deadSubstitutedCut = deadACut ∧
      (deadComposite.cutEquiv 2).symm deadACut = deadSubstitutedCut ∧
      (deadSubstituted.take 2).release deadSubstitutedCut = 2 ∧ (deadA.take 2).release deadACut = 2 ∧
      ((deadA.take 2).final deadACut).lookup .ordinal 0 .root rfl = PacketContinuation.actualOrdinal packet ∧
      (((deadA.take 2).final deadACut).lookup .ordinal 0 .root rfl).2.val = 1 ∧
      ((run packet (deadSubstituted.take 0)).query 2) = [(packet, ())] ∧
      ((run packet (deadA.take 0)).query 2) = [(packet, ())] ∧
      ((run packet (deadSubstituted.take 3)).query 2) = [] ∧ ((run packet (deadA.take 3)).query 2) = [] ∧
      ((run packet (deadSubstituted.take 7)).query 2) = [] ∧ ((run packet (deadA.take 7)).query 2) = [] ∧
      ((run packet (deadSubstituted.take depth)).query endpoint).map
          (transportCutTaggedEquiv deadComposite depth) =
        (((run packet (deadSubstituted.take depth)).query endpoint).map
          (transportCutTaggedEquiv deadSubstituted.reassociateHeadTransport depth)).map
            (transportCutTaggedEquiv deadShared depth) ∧
      ((run packet (deadSubstituted.take depth)).query endpoint).map
          (transportCutTaggedEquiv deadComposite depth) = (run packet (deadA.take depth)).query endpoint ∧
      deadA.restrictCut 0 2 (by decide) (deadComposite.cutEquiv 2 deadSubstitutedCut) =
        deadComposite.cutEquiv 0 (deadSubstituted.restrictCut 0 2 (by decide) deadSubstitutedCut) ∧
      ((transportCutTaggedEquiv deadComposite last answer).1,
        deadA.restrictCut first last bounded (transportCutTaggedEquiv deadComposite last answer).2) =
        transportCutTaggedEquiv deadComposite first
          (answer.1, deadSubstituted.restrictCut first last bounded answer.2) := by
  have empty : deadSubstituted.bank = [] := by rfl'
  have emptyB : deadB.bank = [] := by erw [← deadSubstituted.reassociateHeadTransport.bank, empty]; rfl
  have emptyA : deadA.bank = [] := by rw [← deadComposite.bank, empty]; rfl
  have inverse : (deadComposite.cutEquiv 2).symm deadACut = deadSubstitutedCut := by
    rw [← dead_composite_image]
    exact (deadComposite.cutEquiv 2).symm_apply_apply deadSubstitutedCut
  have sourceRow : (run packet (deadSubstituted.take 2)).query 2 = [(packet, deadSubstitutedCut)] := by rfl'
  have targetRow : (run packet (deadA.take 2)).query 2 = [(packet, deadACut)] := by
    rw [← transport_cut_query deadComposite 2 2, sourceRow]
    change [(packet, deadComposite.cutEquiv 2 deadSubstitutedCut)] = [(packet, deadACut)]
    rw [dead_composite_image]
  have targetRelease : (deadA.take 2).release deadACut = 2 := by
    rw [← dead_composite_image]
    exact (deadComposite.cut_release 2 deadSubstitutedCut).trans (by rfl')
  have kept : ((deadA.take 2).final deadACut).lookup .ordinal 0 .root rfl =
      PacketContinuation.actualOrdinal packet := by
    rw [← dead_composite_image]
    erw [deadComposite.cut_final]
    rfl'
  have keptValue : (((deadA.take 2).final deadACut).lookup .ordinal 0 .root rfl).2.val = 1 := by
    rw [kept]
    rfl
  have stepwise : ((run packet (deadSubstituted.take depth)).query endpoint).map
      (transportCutTaggedEquiv deadComposite depth) =
      (((run packet (deadSubstituted.take depth)).query endpoint).map
        (transportCutTaggedEquiv deadSubstituted.reassociateHeadTransport depth)).map
          (transportCutTaggedEquiv deadShared depth) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro row _
    apply Prod.ext rfl
    exact congrArg (fun equivalence : (deadSubstituted.take depth).Token ≃ (deadA.take depth).Token =>
      equivalence row.2) (Supplied.Transport.trans_cutEquiv _ _ depth)
  refine ⟨empty, emptyB, emptyA, sourceRow, targetRow, dead_composite_image, inverse, by rfl', targetRelease,
    kept, keptValue, by rfl', by rfl', by rfl', by rfl', by rfl', by rfl', stepwise,
    transport_cut_query deadComposite depth endpoint, deadComposite.naturality (by decide) deadSubstitutedCut,
    transport_cut_naturality deadComposite bounded answer⟩

end Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples.image_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples.image_zero

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples.image_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples.image_one

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples.valid_field_collision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples.valid_field_collision

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples.selected_head_changes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples.selected_head_changes

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples.duplicate_parents_keep_different_plans' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples.duplicate_parents_keep_different_plans

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples.delayed_duplicate_orders' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples.delayed_duplicate_orders

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples.all_depth_substitution_controls' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples.all_depth_substitution_controls

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples.transport_keeps_distinct_parent_incidence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples.transport_keeps_distinct_parent_incidence

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples.transformed_prefix_retains_forgotten_field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples.transformed_prefix_retains_forgotten_field

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples.value_choice_preserves_support_but_corrupts_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples.value_choice_preserves_support_but_corrupts_order

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples.arbitrary_reevaluation_can_change_head' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples.arbitrary_reevaluation_can_change_head

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples.transformed_token_keeps_actual_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples.transformed_token_keeps_actual_return

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples.both_routes_ordered_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples.both_routes_ordered_queries

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples.both_routes_delayed_duplicate_orders' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples.both_routes_delayed_duplicate_orders

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples.both_routes_release_maxima' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples.both_routes_release_maxima

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples.both_route_inverse_and_square' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples.both_route_inverse_and_square

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples.all_depth_route_controls' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples.all_depth_route_controls

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples.both_route_prefixes_retain_forgotten_field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples.both_route_prefixes_retain_forgotten_field

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples.compared_given_token_keeps_actual_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples.compared_given_token_keeps_actual_return

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples.compared_model_token_keeps_actual_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples.compared_model_token_keeps_actual_return

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples.shared_route_tagged_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples.shared_route_tagged_transport

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples.shared_compared_token_reaches_model' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples.shared_compared_token_reaches_model

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples.shared_route_all_cut_incidence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples.shared_route_all_cut_incidence

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples.shared_empty_routes_keep_observable_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples.shared_empty_routes_keep_observable_cut

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples.composed_exact_tagged_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples.composed_exact_tagged_queries

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples.composed_six_images_and_timing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples.composed_six_images_and_timing

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples.composed_selected_displayed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples.composed_selected_displayed

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples.composed_selected_actual_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples.composed_selected_actual_return

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples.composed_dead_cut_controls' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelSubstitutionExamples.composed_dead_cut_controls
