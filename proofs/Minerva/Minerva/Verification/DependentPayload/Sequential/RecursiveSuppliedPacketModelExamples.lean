import Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModel

/-! Equal whole parents retain different stored descendant orders.
The actual Packet witnesses only the original generated invocation. -/

namespace Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelExamples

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
private abbrev initial := CompletedPacketContext.snapshot packet
private abbrev zero : Expr := .ordinalZero .root
private abbrev last : Expr := .ordinalLast .root
private abbrev head : Scheduled.Code := .choice (.choice (.emit 3 zero) (.emit 1 zero)) (.emit 3 zero)
private def headFormed {ctx : Context} : Scheduled.Formed ctx .ordinal .root head :=
  .choice (.choice (.emit (.ordinalZero .root)) (.emit (.ordinalZero .root))) (.emit (.ordinalZero .root))
private def headProgram {ctx : Context} (snapshot : LawfulPackets ctx) : Scheduled.Program ctx .ordinal .root :=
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
private def fullFormed {ctx : Context} : Formed ctx fullCode := .call .root headFormed tailFormed
private def program : RecursivePacketContinuation.Program :=
  ⟨fullCode, PacketContinuation.contextFormed, fullFormed⟩
private def tailWitness {ctx : Context} (snapshot : LawfulPackets ctx) (reversed : Bool) :
    Supplied (tailFormed (ctx := ctx)) snapshot := by
  unfold tailFormed
  exact .call (family := .ordinal) .root forwardFormed .done snapshot
    (tailProgram snapshot reversed) (tail_compatible snapshot reversed)
    (fun site => .done (extendAt .root (tailProgram snapshot reversed).formed snapshot site))
private def middle : Scheduled.Site head → Bool
  | .left (.right _) => true
  | _ => false
private def witness : Supplied program.formed initial := by
  change Supplied fullFormed initial
  unfold fullFormed
  exact .call (family := .ordinal) .root headFormed tailFormed initial (headProgram initial) (fun _ => rfl)
    (fun site => tailWitness (extendAt .root headFormed initial site) (middle site))
private def byValue : Supplied program.formed initial := by
  change Supplied fullFormed initial
  unfold fullFormed
  exact .call (family := .ordinal) .root headFormed tailFormed initial (headProgram initial) (fun _ => rfl)
    (fun site => tailWitness (extendAt .root headFormed initial site)
      ((Scheduled.evalSite headFormed initial.env () site).2.val == 1))
private abbrev changed := witness.reassociateHead
private def firstToken : witness.Token := ⟨.left (.left .emit), .left .emit, ()⟩
private def middleToken : witness.Token := ⟨.left (.right .emit), .left .emit, ()⟩
private def thirdToken : witness.Token := ⟨.right .emit, .right .emit, ()⟩
private def observe (supplied : Supplied program.formed initial) (token : supplied.Token) : Nat :=
  ((supplied.final token).lookup .ordinal 2 .root rfl).2.val

/-- Equal complete first prefixes do not identify parents or their stored descendant sources. -/
theorem duplicate_parents_keep_different_plans :
    witness.prefixSnapshot firstToken 1 = witness.prefixSnapshot middleToken 1 ∧
      (witness.headEquiv firstToken).1 ≠ (witness.headEquiv middleToken).1 ∧
      witness.cut 1 firstToken ≠ witness.cut 1 middleToken ∧
      (witness.next (witness.headEquiv firstToken).1).source.raw = forward ∧
      (witness.next (witness.headEquiv middleToken).1).source.raw = reverse ∧
      observe witness firstToken = 0 ∧ observe witness middleToken = 2 := by
  refine ⟨by rfl', ?_, ?_, rfl, rfl, by rfl', by rfl'⟩
  · intro same
    cases same
  · intro same
    have parents := congrArg Sigma.fst same
    cases parents

/-- Both occurrence directions retain the original parents and exact inverse-site plans. -/
theorem explicit_site_and_token_inverse :
    (changed.headEquiv (witness.reassociateHeadEquiv firstToken)).1 = .left .emit ∧
      (changed.headEquiv (witness.reassociateHeadEquiv middleToken)).1 = .right (.left .emit) ∧
      (changed.headEquiv (witness.reassociateHeadEquiv thirdToken)).1 = .right (.right .emit) ∧
      (∀ token, witness.reassociateHeadEquiv.symm (witness.reassociateHeadEquiv token) = token) ∧
      (∀ token, witness.reassociateHeadEquiv (witness.reassociateHeadEquiv.symm token) = token) ∧
      changed.next (.right (.left .emit)) =
        cast (congrArg (Supplied tailFormed) (witness.reassociateHead_prefix_eq (.right (.left .emit))).symm)
          (witness.next (.left (.right .emit))) := by
  exact ⟨by rfl', by rfl', by rfl', witness.reassociateHeadEquiv.symm_apply_apply,
    witness.reassociateHead_inverse, witness.reassociateHead_next _⟩

theorem all_depth_cuts_and_whole_prefixes (token : witness.Token) (depth : Nat) :
    witness.reassociateHeadCutEquiv depth (witness.cut depth token) =
        changed.cut depth (witness.reassociateHeadEquiv token) ∧
      changed.prefixSnapshot (witness.reassociateHeadEquiv token) depth = witness.prefixSnapshot token depth ∧
      (changed.take depth).release (witness.reassociateHeadCutEquiv depth (witness.cut depth token)) =
        (witness.take depth).release (witness.cut depth token) ∧
      changed.final (witness.reassociateHeadEquiv token) = witness.final token ∧
      changed.release (witness.reassociateHeadEquiv token) = witness.release token :=
  ⟨witness.reassociateHead_cut token depth, witness.reassociateHead_prefix token depth,
    witness.reassociateHead_cut_release depth (witness.cut depth token),
    witness.reassociateHead_final token, witness.reassociateHead_release token⟩

theorem all_nat_ordered_queries (endpoint : Nat) :
    (witness.bank.query endpoint).map witness.reassociateHeadEquiv = changed.bank.query endpoint ∧
      ((run packet changed).query endpoint).map (erase changed) =
        ((run packet witness).query endpoint).map (erase witness) :=
  ⟨witness.reassociateHead_query endpoint, rewrite_observations witness endpoint⟩

/-- Release maxima and duplicate order survive the actual top-level rewrite. -/
theorem delayed_duplicate_orders :
    witness.bank.query 1 = [] ∧
      (witness.bank.query 2).map (observe witness) = [2, 0] ∧
      (witness.bank.query 3).map (observe witness) = [0, 2, 2, 0, 0, 2] ∧
      witness.release firstToken = 3 ∧ witness.release middleToken = 2 ∧
      witness.release thirdToken = 3 ∧
      (changed.bank.query 3).map (observe changed) = [0, 2, 2, 0, 0, 2] := by
  exact ⟨by rfl', by rfl', by rfl', by rfl', by rfl', by rfl', by rfl'⟩

/-- Selecting one descendant order from the equal parent value loses the stored branch decision. -/
theorem value_choice_preserves_support_but_corrupts_order (endpoint : Nat) :
    ((witness.bank.query endpoint).map witness.final).toFinset =
        ((byValue.bank.query endpoint).map byValue.final).toFinset ∧
      (witness.bank.query 3).map (observe witness) ≠ (byValue.bank.query 3).map (observe byValue) ∧
      (byValue.next (.left (.right .emit))).source.raw ≠ (witness.next (.left (.right .emit))).source.raw := by
  refine ⟨(witness.compatible_support endpoint).trans (byValue.compatible_support endpoint).symm, ?_, ?_⟩
  · have original : (witness.bank.query 3).map (observe witness) = [0, 2, 2, 0, 0, 2] := by rfl'
    have replaced : (byValue.bank.query 3).map (observe byValue) = [0, 2, 0, 2, 0, 2] := by rfl'
    rw [original, replaced]
    decide
  · change forward ≠ reverse
    intro same
    cases same

private abbrev rootValues : Nat ⥤ Type := (Functor.const Nat).obj Bool
private abbrev outer : Minerva.Affect.Formation.Tail rootValues := .assignment
private noncomputable def point : (totalFunctor outer.context).Elements :=
  ⟨0, ⟨Behavior.pure false, { app _ _ _ := 11, coherent _ _ _ _ := rfl }⟩⟩
private noncomputable def futurePoint : (totalFunctor outer.context).Elements :=
  ⟨3, (totalFunctor outer.context).map (homOfLE (show 0 ≤ 3 by decide)) point.2⟩
private noncomputable def futureArrow : point ⟶ futurePoint :=
  CategoryOfElements.homMk _ _ (homOfLE (show 0 ≤ 3 by decide)) rfl
private theorem first_member : firstToken ∈ witness.bank.query 3 := by
  apply (witness.mem_query_iff firstToken 3).mpr
  change 3 ≤ 3
  exact le_rfl

/-- The concrete model answer carries the given supplied token and the original native completion. -/
theorem actual_packet_model_token :
    (packet, witness.final firstToken) ∈
        (RecursivePacketModel.profile program outer point packet).app futureArrow ∧
      dependent_sequential.Program.run packet.call.program packet.call.head packet.call.before =
        ok (.Ok completed, 2#usize) :=
  token_model_support program outer futureArrow packet witness firstToken first_member

theorem model_support_has_supplied_token
    {answer : RecursivePacketModel.ResultValues program}
    (member : answer ∈ (RecursivePacketModel.profile program outer point packet).app futureArrow) :
    ∃ token ∈ witness.bank.query 3, answer = (packet, witness.final token) ∧
      dependent_sequential.Program.run packet.call.program packet.call.head packet.call.before =
        ok (.Ok packet.completion, packet.after) :=
  profile_actual_token program outer futureArrow packet witness member

/-- Rewriting the given logical answer retains the original generated caller equation. -/
theorem rewritten_token_keeps_actual_return :
    (packet, witness.reassociateHeadEquiv firstToken) ∈ (run packet changed).query 3 ∧
      erase changed (packet, witness.reassociateHeadEquiv firstToken) = (packet, witness.final firstToken) ∧
      dependent_sequential.Program.run packet.call.program packet.call.head packet.call.before =
        ok (.Ok completed, 2#usize) := by
  have retained := rewrite_given_token witness firstToken 3 first_member
  exact ⟨retained.1, retained.2.2.2.2.2.1, retained.2.2.2.2.2.2⟩

private abbrev shared := witness.reassociateHeadTransport

/-- Shared Packet transport retains the duplicate ordered bank before and after clock filtering. -/
theorem shared_tagged_ordered_transport (endpoint : Nat) :
    Bank.map (transportTaggedEquiv shared) (run packet witness) = run packet changed ∧
      ((run packet witness).query endpoint).map (transportTaggedEquiv shared) =
        (run packet changed).query endpoint ∧
      ((run packet changed).query endpoint).map (erase changed) =
        ((run packet witness).query endpoint).map (erase witness) ∧
      (changed.bank.query 3).map (observe changed) = [0, 2, 2, 0, 0, 2] :=
  ⟨transport_bank shared, transport_query shared endpoint, transport_observations shared endpoint,
    delayed_duplicate_orders.2.2.2.2.2.2⟩

/-- Model support is proved for the exact mapped token from this supplied occurrence. -/
theorem shared_given_token_reaches_model :
    shared.tokenEquiv firstToken ∈ changed.bank.query 3 ∧
      (packet, shared.tokenEquiv firstToken) ∈ (run packet changed).query 3 ∧
      erase changed (packet, shared.tokenEquiv firstToken) = (packet, witness.final firstToken) ∧
      (packet, changed.final (shared.tokenEquiv firstToken)) ∈
        (RecursivePacketModel.profile program outer point packet).app futureArrow ∧
      dependent_sequential.Program.run packet.call.program packet.call.head packet.call.before =
        ok (.Ok completed, 2#usize) := by
  have retained := transport_given_token shared firstToken 3 first_member
  have supported := transport_model_given_token program outer futureArrow shared firstToken first_member
  exact ⟨retained.1, retained.2.1, retained.2.2.1, supported.1, supported.2⟩

private abbrev deadTail : Code := .call .ordinal .root .empty .done
private def deadTailFormed {ctx : Context} : Formed ctx deadTail := .call .root .empty .done
private abbrev deadMiddle : Code := .call .ordinal .root (.emit 2 zero) deadTail
private def deadMiddleFormed {ctx : Context} : Formed ctx deadMiddle :=
  .call .root (.emit (.ordinalZero .root)) deadTailFormed
private abbrev deadCode : Code := .call .ordinal .root head deadMiddle
private def deadFormed : Formed PacketContinuation.context deadCode :=
  .call .root headFormed deadMiddleFormed
private abbrev dead := Supplied.canonical deadFormed initial
private abbrev deadChanged := dead.reassociateHead
private abbrev deadTransport := dead.reassociateHeadTransport
private def deadMiddleCut : (dead.take 2).Token := ⟨.left (.right .emit), .emit, ()⟩

/-- Empty complete banks do not erase the live cut or its retained actual ordinal. -/
theorem empty_completion_keeps_observable_prefix :
    dead.bank = [] ∧ deadChanged.bank = [] ∧
      (run packet (dead.take 2)).query 2 = [(packet, deadMiddleCut)] ∧
      ((dead.take 2).final deadMiddleCut).lookup .ordinal 0 .root rfl =
        PacketContinuation.actualOrdinal packet ∧
      ((deadChanged.take 2).final (deadTransport.cutEquiv 2 deadMiddleCut)).lookup .ordinal 0 .root rfl =
        PacketContinuation.actualOrdinal packet := by
  have empty : dead.bank = [] := by rfl'
  have otherEmpty : deadChanged.bank = [] := by
    rw [← deadTransport.bank, empty]
    rfl
  have original : ((dead.take 2).final deadMiddleCut).lookup .ordinal 0 .root rfl =
      PacketContinuation.actualOrdinal packet := by rfl'
  refine ⟨empty, otherEmpty, by rfl', original, ?_⟩
  rw [deadTransport.cut_final 2 deadMiddleCut]
  exact original

/-- Ordered cut banks and restriction commute for arbitrary cut rows, including dead parents. -/
theorem dead_cut_transport_is_natural (depth endpoint : Nat) {first last : Nat}
    (bounded : first ≤ last) (answer : ClosedContinuation.Packet × (dead.take last).Token) :
    Bank.map (transportCutTaggedEquiv deadTransport depth) (run packet (dead.take depth)) =
        run packet (deadChanged.take depth) ∧
      ((run packet (dead.take depth)).query endpoint).map (transportCutTaggedEquiv deadTransport depth) =
        (run packet (deadChanged.take depth)).query endpoint ∧
      ((transportCutTaggedEquiv deadTransport last answer).1,
          deadChanged.restrictCut first last bounded (transportCutTaggedEquiv deadTransport last answer).2) =
        transportCutTaggedEquiv deadTransport first
          (answer.1, dead.restrictCut first last bounded answer.2) :=
  ⟨transport_cut_bank deadTransport depth, transport_cut_query deadTransport depth endpoint,
    transport_cut_naturality deadTransport bounded answer⟩

end Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelExamples

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelExamples.duplicate_parents_keep_different_plans' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelExamples.duplicate_parents_keep_different_plans

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelExamples.explicit_site_and_token_inverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelExamples.explicit_site_and_token_inverse

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelExamples.all_depth_cuts_and_whole_prefixes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelExamples.all_depth_cuts_and_whole_prefixes

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelExamples.all_nat_ordered_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelExamples.all_nat_ordered_queries

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelExamples.delayed_duplicate_orders' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelExamples.delayed_duplicate_orders

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelExamples.value_choice_preserves_support_but_corrupts_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelExamples.value_choice_preserves_support_but_corrupts_order

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelExamples.actual_packet_model_token' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelExamples.actual_packet_model_token

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelExamples.model_support_has_supplied_token' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelExamples.model_support_has_supplied_token

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelExamples.rewritten_token_keeps_actual_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelExamples.rewritten_token_keeps_actual_return

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelExamples.shared_tagged_ordered_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelExamples.shared_tagged_ordered_transport

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelExamples.shared_given_token_reaches_model' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelExamples.shared_given_token_reaches_model

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelExamples.empty_completion_keeps_observable_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelExamples.empty_completion_keeps_observable_prefix

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelExamples.dead_cut_transport_is_natural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModelExamples.dead_cut_transport_is_natural
