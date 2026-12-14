import Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViews

/-! Exact displayed tokens keep duplicate parents and their different tail orders.
Actual cut banks also retain delayed parents when the complete source is empty. -/

namespace Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViewsExamples

open Aeneas Aeneas.Std Result CategoryTheory MinervaOrder FunctorToTypesSlice
open Minerva.Affect.DependentCode Minerva.Affect.ScheduleBank Nested
open FutureEvidence Refinement RecursivePacketReturnViews
open scoped Classical

set_option backward.isDefEq.respectTransparency false

private def captures : Slice Bool := ⟨[], by simp⟩
private def guard : dependent_sequential.dispatcher.core.Term := .Parameter 0#usize
private def collected : dependent_payload.collection.Collection :=
  ⟨.One, _root_.DependentPayload.Collection.vector .One⟩
private def selectedPacket : dependent_payload.continuation.Selection := ⟨collected, .One false⟩
private def completed : dependent_payload.continuation.Completion :=
  ⟨collected, .One false, .One .One⟩
private def returned : ActualReturn.SuccessPrefix .One 5#usize guard 0#usize 1#usize
    true captures 8#usize completed 2#usize where
  collected := collected
  afterCollect := 3#usize
  decision := true
  selected := selectedPacket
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

private theorem extension_eq {ctx : Context} {family : Family} {origin : Expr}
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
        rw [extension_eq .root reverseFormed forwardFormed snapshot (.left .emit) (.right .emit) rfl,
          extension_eq .root reverseFormed forwardFormed snapshot (.right .emit) (.left .emit) rfl]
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
private def supplied : Supplied program.formed initial := by
  change Supplied fullFormed initial
  unfold fullFormed
  exact .call (family := .ordinal) .root headFormed tailFormed initial (headProgram initial) (fun _ => rfl)
    (fun site => tailWitness (extendAt .root headFormed initial site) (middle site))
private def firstZero : supplied.Token := ⟨.left (.left .emit), .left .emit, ()⟩
private def firstLast : supplied.Token := ⟨.left (.left .emit), .right .emit, ()⟩
private def middleLast : supplied.Token := ⟨.left (.right .emit), .left .emit, ()⟩
private def middleZero : supplied.Token := ⟨.left (.right .emit), .right .emit, ()⟩
private def thirdZero : supplied.Token := ⟨.right .emit, .left .emit, ()⟩
private def thirdLast : supplied.Token := ⟨.right .emit, .right .emit, ()⟩
private def commonParent := snapshotData (extendAt .root headFormed initial (.left (.left .emit)))

private theorem parent_bank : parentBank supplied 1 =
    [⟨3, commonParent⟩, ⟨1, commonParent⟩, ⟨3, commonParent⟩] := by rfl'

private theorem parent_constant (answer : ClosedContinuation.Packet × supplied.Token) :
    parentValue supplied 1 answer = commonParent := by
  rcases answer with ⟨tag, site, tail⟩
  cases site with
  | left site => cases site <;> rename_i emitted <;> cases emitted <;> rfl
  | right site => cases site; rfl

private theorem all_survive (answer : ClosedContinuation.Packet × supplied.Token) :
    Survives supplied 1 answer := by
  change ∀ event ∈ parentBank supplied 1, event.value = parentValue supplied 1 answer
  rw [parent_bank, parent_constant]
  intro event retained
  simp only [List.mem_cons, List.not_mem_nil, or_false] at retained
  rcases retained with rfl | rfl | rfl <;> rfl

private theorem selected_is_raw (endpoint : Nat) :
    (selected supplied 1).query endpoint = (RecursiveSuppliedPacketModel.run packet supplied).query endpoint := by
  rw [selected_query]
  simp [all_survive]

/-- Equal whole parents retain separate source tokens and their different tail orders. -/
theorem duplicate_parents_keep_exact_order :
    parentValue supplied 1 (packet, firstZero) = parentValue supplied 1 (packet, middleLast) ∧
      supplied.cut 1 firstZero ≠ supplied.cut 1 middleLast ∧
      (selected supplied 1).query 2 = [(packet, middleLast), (packet, middleZero)] ∧
      (selected supplied 1).query 3 = [(packet, firstZero), (packet, firstLast),
        (packet, middleLast), (packet, middleZero), (packet, thirdZero), (packet, thirdLast)] ∧
      ((selected supplied 1).query 3).map
        (fun answer => ((supplied.final answer.2).lookup .ordinal 2 .root rfl).2.val) = [0, 2, 2, 0, 0, 2] := by
  refine ⟨by rfl', ?_, ?_, ?_, ?_⟩
  · intro same
    cases congrArg Sigma.fst same
  · rw [selected_is_raw]
    rfl'
  · rw [selected_is_raw]
    rfl'
  · rw [selected_is_raw]
    rfl'

/-- Display erasure preserves the exact ordered Packet/token row, before token erasure. -/
theorem display_and_token_erasure (endpoint : Nat) :
    (displayedQuery supplied 1 endpoint).map Subtype.val = (selected supplied 1).query endpoint ∧
      (displayedQuery supplied 1 endpoint).map
          (fun answer => RecursiveSuppliedPacketModel.erase supplied answer.val) =
        ((selected supplied 1).query endpoint).map (RecursiveSuppliedPacketModel.erase supplied) ∧
      ((selected supplied 1).query endpoint).Sublist
        ((RecursiveSuppliedPacketModel.run packet supplied).query endpoint) :=
  ⟨displayedQuery_values supplied 1 endpoint, displayedQuery_erase supplied 1 endpoint,
    selected_query_sublist supplied 1 endpoint⟩

private abbrev delayedHead : Scheduled.Code := .choice (.emit 0 zero) (.emit 5 last)
private def delayedHeadFormed {ctx : Context} : Scheduled.Formed ctx .ordinal .root delayedHead :=
  .choice (.emit (.ordinalZero .root)) (.emit (.ordinalLast .root))
private def delayedProgram : RecursivePacketContinuation.Program where
  raw := .call .ordinal .root delayedHead (.call .ordinal .root (.emit 0 zero) .done)
  context := PacketContinuation.contextFormed
  formed := .call .root delayedHeadFormed (.call .root (.emit (.ordinalZero .root)) .done)
private abbrev delayed := Supplied.canonical delayedProgram.formed initial
private def earlyWitness : RecursivePacketOccurrences.Witness delayedProgram packet := ⟨(.left .emit, (.emit, ()))⟩
private def earlyToken : delayed.Token :=
  RecursiveCanonicalSuppliedPacketModel.canonicalTokenEquiv delayedProgram packet earlyWitness
private def earlyParent := snapshotData (extendAt .root delayedHeadFormed initial (.left .emit))
private def lateParent := snapshotData (extendAt .root delayedHeadFormed initial (.right .emit))

private theorem delayed_parent_bank : parentBank delayed 1 = [⟨0, earlyParent⟩, ⟨5, lateParent⟩] := by rfl'
private theorem delayed_raw_query : (RecursiveSuppliedPacketModel.run packet delayed).query 0 =
    [(packet, earlyToken)] := by rfl'
private theorem different_parents : lateParent ≠ earlyParent := by
  intro same
  have different := congrArg
    (fun data => (data.2.lookup .ordinal 1 .root rfl).2.val) same
  change (2 : Nat) = 0 at different
  cases different
private theorem early_rejected : ¬ Survives delayed 1 (packet, earlyToken) := by
  intro survives
  have late : (⟨5, lateParent⟩ : Event _) ∈ parentBank delayed 1 := by
    rw [delayed_parent_bank]
    exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
  exact different_parents (survives _ late)

/-- Current singleton support cannot discard a distinct delayed parent. -/
theorem delayed_parent_rejects_available_child :
    (packet, earlyToken) ∈ (RecursiveSuppliedPacketModel.run packet delayed).query 0 ∧
      (parentBank delayed 1).query 0 = [earlyParent] ∧
      ((parentBank delayed 1).query 0).toFinset = {earlyParent} ∧
      ¬ Survives delayed 1 (packet, earlyToken) ∧
      (selected delayed 1).query 0 = [] := by
  refine ⟨?_, ?_, ?_, early_rejected, ?_⟩
  · rw [delayed_raw_query]
    exact List.mem_singleton_self _
  · rw [delayed_parent_bank]
    rfl'
  · rw [delayed_parent_bank]
    rfl'
  · rw [selected_query, delayed_raw_query]
    simp [early_rejected]

private abbrev rootValues : Nat ⥤ Type := (Functor.const Nat).obj Bool
private abbrev outer : Minerva.Affect.Formation.Tail rootValues := .assignment
private noncomputable def point : (totalFunctor outer.context).Elements :=
  ⟨0, ⟨Behavior.pure false, { app _ _ _ := 11, coherent _ _ _ _ := rfl }⟩⟩

/-- An existing supported answer need not survive selection at an observed cut. -/
theorem model_support_does_not_select :
    (packet, delayed.final earlyToken) ∈
        (RecursivePacketModel.profile delayedProgram outer point packet).app (𝟙 point) ∧
      (((selected delayed 1).query 0).map (RecursiveSuppliedPacketModel.erase delayed)).toFinset = ∅ := by
  have raw := delayed_parent_rejects_available_child.1
  have supported := RecursiveSuppliedPacketModel.token_model_support delayedProgram outer (𝟙 point) packet delayed
    earlyToken ((mem_raw_query delayed (packet, earlyToken) 0).mp raw).2
  refine ⟨supported.1, ?_⟩
  rw [delayed_parent_rejects_available_child.2.2.2.2]
  rfl

private def deadProgram : RecursivePacketContinuation.Program where
  raw := .call .ordinal .root delayedHead (.call .ordinal .root .empty .done)
  context := PacketContinuation.contextFormed
  formed := .call .root delayedHeadFormed (.call .root .empty .done)
private abbrev dead := Supplied.canonical deadProgram.formed initial
private def earlyDeadCut : (dead.take 1).Token := ⟨.left .emit, ()⟩

/-- An empty complete bank does not remove its observable earlier cut or its delayed parent. -/
theorem dead_complete_keeps_actual_cut :
    RecursiveSuppliedPacketModel.run packet dead = [] ∧
      (parentBank dead 1).query 0 = [earlyParent] ∧
      parentBank dead 1 = [⟨0, earlyParent⟩, ⟨5, lateParent⟩] ∧
      (parentBank dead 1).behavior 0 ≠ Behavior.pure earlyParent ∧
      (selected dead 1).query 0 = [] := by
  have parents : parentBank dead 1 = parentBank delayed 1 := by rfl'
  refine ⟨by rfl', ?_, parents.trans delayed_parent_bank, ?_, ?_⟩
  · rw [parents, delayed_parent_bank]
    rfl'
  · rw [parents]
    intro singleton
    have all := (Minerva.Integration.OrderedReturnKernel.behavior_eq_pure_iff
      (parentBank delayed 1) 0 earlyParent).mp singleton |>.2
    apply different_parents
    apply all ⟨5, lateParent⟩
    rw [delayed_parent_bank]
    exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
  · rw [selected_query,
      show RecursiveSuppliedPacketModel.run packet dead = [] from by rfl']
    rfl

/-- Selection on the available dead-prefix witness still checks its delayed parent. -/
theorem dead_prefix_selection_is_not_vacuous :
    RecursiveSuppliedPacketModel.run packet dead = [] ∧
      (RecursiveSuppliedPacketModel.run packet (dead.take 1)).query 0 = [(packet, earlyDeadCut)] ∧
      parentBank (dead.take 1) 1 = [⟨0, earlyParent⟩, ⟨5, lateParent⟩] ∧
      ¬ Survives (dead.take 1) 1 (packet, earlyDeadCut) ∧
      (selected (dead.take 1) 1).query 0 = [] := by
  have parents : parentBank (dead.take 1) 1 = [⟨0, earlyParent⟩, ⟨5, lateParent⟩] := by rfl'
  have rejected : ¬ Survives (dead.take 1) 1 (packet, earlyDeadCut) := by
    intro survives
    have late : (⟨5, lateParent⟩ : Event _) ∈ parentBank (dead.take 1) 1 := by
      rw [parents]
      exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
    exact different_parents (survives _ late)
  refine ⟨by rfl', by rfl', parents, rejected, ?_⟩
  rw [selected_query,
    show (RecursiveSuppliedPacketModel.run packet (dead.take 1)).query 0 = [(packet, earlyDeadCut)] from by rfl']
  simp [rejected]

private theorem root_survives : Survives delayed 0 (packet, earlyToken) := by
  change ∀ event ∈ ([⟨0, snapshotData initial⟩] : Bank _), event.value = snapshotData initial
  intro event retained
  have same := List.mem_singleton.mp retained
  cases same
  rfl

/-- The given source occurrence stays attached to its original Packet, prefixes and caller. -/
theorem canonical_given_occurrence_keeps_actual_return :
    (packet, earlyToken) ∈ (selected delayed 0).query 0 ∧
      (RecursiveCanonicalSuppliedPacketModel.canonicalTokenEquiv delayedProgram packet).symm earlyToken = earlyWitness ∧
      RecursiveSuppliedPacketModel.erase delayed (packet, earlyToken) = (packet, earlyWitness.final) ∧
      (∀ depth, delayed.prefixSnapshot earlyToken depth = earlyWitness.prefix depth) ∧
      delayed.release earlyToken = earlyWitness.trace.release ∧
      dependent_sequential.Program.run packet.call.program packet.call.head packet.call.before =
        ok (.Ok completed, 2#usize) := by
  have member : (packet, earlyWitness) ∈ (RecursivePacketOccurrences.run delayedProgram packet).query 0 := by
    rw [show (RecursivePacketOccurrences.run delayedProgram packet).query 0 =
      [(packet, earlyWitness)] from by rfl']
    exact List.mem_singleton_self _
  exact canonical_given_occurrence delayedProgram packet earlyWitness 0 0 member root_survives

private abbrev changed := supplied.reassociateHead
private abbrev transport := supplied.reassociateHeadTransport

/-- The exact transport preserves selection and displayed values through actual parent banks. -/
theorem selection_and_display_transport (depth endpoint : Nat) :
    parentBank changed depth = parentBank supplied depth ∧
      Bank.map (RecursiveSuppliedPacketModel.transportTaggedEquiv transport) (selected supplied depth) =
        selected changed depth ∧
      ((displayedQuery supplied depth endpoint).map Subtype.val).map
          (RecursiveSuppliedPacketModel.transportTaggedEquiv transport) =
        (displayedQuery changed depth endpoint).map Subtype.val :=
  ⟨transport_parentBank transport depth, transport_selected transport depth,
    transport_displayedQuery_values transport depth endpoint⟩

private def doneProgram : RecursivePacketContinuation.Program :=
  ⟨.done, PacketContinuation.contextFormed, .done⟩
private def emptyProgram : RecursivePacketContinuation.Program :=
  ⟨.call .ordinal .root .empty .done, PacketContinuation.contextFormed, .call .root .empty .done⟩
private abbrev done := Supplied.canonical doneProgram.formed initial
private abbrev empty := Supplied.canonical emptyProgram.formed initial
private def doneToken : done.Token := ()

/-- Oversized cuts saturate; done's administrative answer remains distinct from an empty source. -/
theorem done_empty_and_oversized_cut (depth endpoint : Nat) :
    parentBank done depth = [⟨0, snapshotData initial⟩] ∧
      (selected done depth).query endpoint = [(packet, doneToken)] ∧
      RecursiveSuppliedPacketModel.run packet empty = [] ∧
      parentBank empty 0 = [⟨0, snapshotData initial⟩] ∧
      parentBank empty (depth + 1) = [] ∧
      (selected empty (depth + 1)).query endpoint = [] ∧
      (delayed.take (depth + 2)).release (delayed.cut (depth + 2) earlyToken) ≤ delayed.release earlyToken := by
  refine ⟨rfl, ?_, by rfl', rfl, by rfl', ?_, delayed.cut_release_le _ _⟩
  · rw [selected_query]
    have raw : (RecursiveSuppliedPacketModel.run packet done).query endpoint = [(packet, doneToken)] := by
      rw [RecursiveSuppliedPacketModel.ordered_query]
      rfl'
    rw [raw]
    have survives : Survives done depth (packet, doneToken) := by
      change ∀ event ∈ ([⟨0, snapshotData initial⟩] : Bank _), event.value = snapshotData initial
      intro event retained
      cases List.mem_singleton.mp retained
      rfl
    simp [survives]
  · rw [selected_query,
      show RecursiveSuppliedPacketModel.run packet empty = [] from by rfl']
    rfl

end Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViewsExamples

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViewsExamples.duplicate_parents_keep_exact_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViewsExamples.duplicate_parents_keep_exact_order

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViewsExamples.display_and_token_erasure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViewsExamples.display_and_token_erasure

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViewsExamples.delayed_parent_rejects_available_child' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViewsExamples.delayed_parent_rejects_available_child

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViewsExamples.model_support_does_not_select' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViewsExamples.model_support_does_not_select

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViewsExamples.dead_complete_keeps_actual_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViewsExamples.dead_complete_keeps_actual_cut

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViewsExamples.canonical_given_occurrence_keeps_actual_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViewsExamples.canonical_given_occurrence_keeps_actual_return

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViewsExamples.selection_and_display_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViewsExamples.selection_and_display_transport

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViewsExamples.done_empty_and_oversized_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViewsExamples.done_empty_and_oversized_cut

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViewsExamples.dead_prefix_selection_is_not_vacuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursivePacketReturnViewsExamples.dead_prefix_selection_is_not_vacuous
