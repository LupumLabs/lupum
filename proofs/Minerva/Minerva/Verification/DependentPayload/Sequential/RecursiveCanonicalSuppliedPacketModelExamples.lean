import Minerva.Verification.DependentPayload.Sequential.RecursiveCanonicalSuppliedPacketModel

/-! Equal captured paths retain distinct canonical tokens beside one original
actual return. Ordered duplicates erase to one existing model-supported value. -/

namespace Minerva.Verification.DependentPayload.Sequential.RecursiveCanonicalSuppliedPacketModelExamples

open Aeneas Aeneas.Std Result CategoryTheory MinervaOrder FunctorToTypesSlice
open Minerva.Affect.DependentCode Minerva.Affect.ScheduleBank
open FutureEvidence Refinement RecursiveCanonicalSuppliedPacketModel
open scoped Classical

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
private abbrev origin : Expr := PacketContinuation.originExpr
private abbrev fill : Expr := .bitsFill origin (.bit true)
private abbrev firstContext : Context := PacketContinuation.context ++ [⟨.bits, origin⟩]
private def source : Scheduled.Code := .joinCaptured [(5, .emit 2 fill), (5, .emit 2 fill)]
private def sourceFormed : Scheduled.Formed PacketContinuation.context .bits origin source :=
  .joinCaptured (by
    intro child member
    have same : child = (5, Scheduled.Code.emit 2 fill) := by simpa [source] using member
    cases same
    exact .emit (.bitsFill PacketContinuation.originTyping (.bit true)))
private def firstRead : Has firstContext origin (.read (.packet .ordinal)) :=
  PacketContinuation.originTyping.weaken_append [⟨.bits, origin⟩]
private def body : Nested.Formed firstContext (.call .bits origin (.emit 3 (.field 1)) .done) :=
  .call firstRead (.emit (.field rfl firstRead)) .done
private def program : RecursivePacketContinuation.Program where
  raw := .call .bits origin source (.call .bits origin (.emit 3 (.field 1)) .done)
  context := PacketContinuation.contextFormed
  formed := .call PacketContinuation.originTyping sourceFormed body
private def firstSite : Scheduled.Site source := .captured (0 : Fin 2) .emit
private def secondSite : Scheduled.Site source := .captured (1 : Fin 2) .emit
private def firstWitness : RecursivePacketOccurrences.Witness program packet := ⟨(firstSite, (.emit, ()))⟩
private def secondWitness : RecursivePacketOccurrences.Witness program packet := ⟨(secondSite, (.emit, ()))⟩
private abbrev supplied := Nested.Supplied.canonical program.formed initial
private abbrev tokenEquiv := canonicalTokenEquiv program packet
private abbrev taggedEquiv := canonicalTaggedEquiv program packet
private def firstToken : supplied.Token := tokenEquiv firstWitness
private def secondToken : supplied.Token := tokenEquiv secondWitness
private def bits : Packet .bits := ⟨PacketContinuation.actualOrdinal packet, fun _ => true⟩

private theorem different_sites : firstSite ≠ secondSite := by
  intro same
  cases same

private theorem different_witnesses : firstWitness ≠ secondWitness := by
  intro same
  exact different_sites (congrArg (fun witness => witness.trace.1) same)

private theorem source_bank : RecursivePacketOccurrences.run program packet =
    [⟨5, (packet, firstWitness)⟩, ⟨5, (packet, secondWitness)⟩] := by rfl'

private theorem supplied_bank : RecursiveSuppliedPacketModel.run packet supplied =
    [⟨5, (packet, firstToken)⟩, ⟨5, (packet, secondToken)⟩] := by
  rw [← canonical_bank program packet, source_bank]
  rfl

private theorem supplied_query : (RecursiveSuppliedPacketModel.run packet supplied).query 5 =
    [(packet, firstToken), (packet, secondToken)] := by
  rw [supplied_bank]
  rfl'

theorem canonical_duplicate_bank_and_queries :
    RecursivePacketOccurrences.run program packet =
        [⟨5, (packet, firstWitness)⟩, ⟨5, (packet, secondWitness)⟩] ∧
      Bank.map taggedEquiv (RecursivePacketOccurrences.run program packet) =
        RecursiveSuppliedPacketModel.run packet supplied ∧
      RecursiveSuppliedPacketModel.run packet supplied =
        [⟨5, (packet, firstToken)⟩, ⟨5, (packet, secondToken)⟩] ∧
      (RecursiveSuppliedPacketModel.run packet supplied).query 4 = [] ∧
      (RecursiveSuppliedPacketModel.run packet supplied).query 5 =
        [(packet, firstToken), (packet, secondToken)] ∧
      ∀ endpoint, ((RecursivePacketOccurrences.run program packet).query endpoint).map taggedEquiv =
          (RecursiveSuppliedPacketModel.run packet supplied).query endpoint ∧
        (RecursiveSuppliedPacketModel.run packet supplied).query endpoint =
          if 5 ≤ endpoint then [(packet, firstToken), (packet, secondToken)] else [] := by
  refine ⟨source_bank, canonical_bank program packet, supplied_bank, ?_, supplied_query, ?_⟩
  · rw [supplied_bank]
    rfl'
  · intro endpoint
    refine ⟨canonical_query program packet endpoint, ?_⟩
    rw [supplied_bank]
    by_cases released : 5 ≤ endpoint <;> simp [Bank.query, released]

/-- The equivalence keeps captured positions even when whole packet prefixes agree. -/
theorem canonical_inverse_and_incidence (witness : RecursivePacketOccurrences.Witness program packet)
    (token : supplied.Token) :
    tokenEquiv.symm (tokenEquiv witness) = witness ∧
      tokenEquiv (tokenEquiv.symm token) = token ∧ firstToken ≠ secondToken ∧
      (supplied.headEquiv firstToken).1 = firstSite ∧
      (supplied.headEquiv secondToken).1 = secondSite ∧
      (supplied.headEquiv firstToken).1 ≠ (supplied.headEquiv secondToken).1 ∧
      supplied.cut 1 firstToken ≠ supplied.cut 1 secondToken ∧
      supplied.prefixSnapshot firstToken 1 = supplied.prefixSnapshot secondToken 1 := by
  refine ⟨tokenEquiv.symm_apply_apply witness, tokenEquiv.apply_symm_apply token, ?_, rfl, rfl,
    different_sites, ?_, rfl⟩
  · intro same
    exact different_witnesses (tokenEquiv.injective same)
  · intro same
    exact different_sites (congrArg Sigma.fst same)

theorem canonical_whole_prefixes_and_release (witness : RecursivePacketOccurrences.Witness program packet)
    (depth : Nat) :
    supplied.prefixSnapshot (tokenEquiv witness) depth = witness.prefix depth ∧
      supplied.release (tokenEquiv witness) = witness.trace.release ∧
      supplied.final (tokenEquiv witness) = witness.final ∧
      supplied.prefixSnapshot firstToken 0 = initial ∧
      (supplied.prefixSnapshot firstToken 2).lookup .ordinal 0 .root rfl =
        (⟨(1 : Fin 3), (1 : Fin 3)⟩ : Packet .ordinal) ∧
      (supplied.prefixSnapshot firstToken 1).lookup .bits 1 origin rfl = bits ∧
      (supplied.prefixSnapshot firstToken 2).lookup .bits 1 origin rfl = bits ∧
      (supplied.prefixSnapshot firstToken 2).lookup .bits 2 origin rfl = bits ∧
      supplied.release firstToken = 5 ∧ supplied.release secondToken = 5 := by
  refine ⟨canonical_prefix program packet witness depth, canonical_release program packet witness,
    ?_, rfl, rfl, rfl, rfl, rfl, by rfl', by rfl'⟩
  exact congrArg Prod.snd (canonical_erase program packet (packet, witness))

private theorem erased_bank :
    Bank.map (RecursiveSuppliedPacketModel.erase supplied) (RecursiveSuppliedPacketModel.run packet supplied) =
      RecursivePacketContinuation.run program packet := by
  rw [← canonical_bank program packet, Bank.map_map]
  have same : RecursiveSuppliedPacketModel.erase supplied ∘ taggedEquiv = RecursivePacketOccurrences.erase :=
    funext (canonical_erase program packet)
  rw [same, RecursivePacketOccurrences.erase_run]

theorem canonical_erasure_and_actual_return (witness : RecursivePacketOccurrences.Witness program packet)
    (endpoint : Nat)
    (member : (packet, witness) ∈ (RecursivePacketOccurrences.run program packet).query endpoint) :
    Bank.map (RecursiveSuppliedPacketModel.erase supplied) (RecursiveSuppliedPacketModel.run packet supplied) =
        RecursivePacketContinuation.run program packet ∧
      (packet, tokenEquiv witness) ∈ (RecursiveSuppliedPacketModel.run packet supplied).query endpoint ∧
      RecursiveSuppliedPacketModel.erase supplied (packet, tokenEquiv witness) = (packet, witness.final) ∧
      dependent_sequential.Program.run packet.call.program packet.call.head packet.call.before =
        ok (.Ok completed, 2#usize) := by
  have retained := canonical_given_token program packet witness endpoint member
  exact ⟨erased_bank, retained.1, retained.2.1, retained.2.2.2.2⟩

private def doneProgram : RecursivePacketContinuation.Program :=
  ⟨.done, PacketContinuation.contextFormed, .done⟩
private def emptyProgram : RecursivePacketContinuation.Program :=
  ⟨.call .bits origin .empty .done, PacketContinuation.contextFormed,
    .call PacketContinuation.originTyping .empty .done⟩
private abbrev doneSupplied := Nested.Supplied.canonical doneProgram.formed initial
private abbrev emptySupplied := Nested.Supplied.canonical emptyProgram.formed initial
private def doneWitness : RecursivePacketOccurrences.Witness doneProgram packet := ⟨()⟩
private def doneToken : doneSupplied.Token := canonicalTokenEquiv doneProgram packet doneWitness

/-- Done's administrative answer and an empty producer have different indexed carriers. -/
theorem canonical_done_and_empty (endpoint : Nat) :
    RecursiveSuppliedPacketModel.run packet doneSupplied = [⟨0, (packet, doneToken)⟩] ∧
      (RecursiveSuppliedPacketModel.run packet doneSupplied).query endpoint = [(packet, doneToken)] ∧
      ¬Nonempty emptySupplied.Token ∧
      RecursivePacketOccurrences.run emptyProgram packet = [] ∧
      RecursiveSuppliedPacketModel.run packet emptySupplied = [] ∧
      (RecursiveSuppliedPacketModel.run packet emptySupplied).query endpoint = [] := by
  refine ⟨rfl, ?_, ?_, by rfl', by rfl', ?_⟩
  · rw [show RecursiveSuppliedPacketModel.run packet doneSupplied = [⟨0, (packet, doneToken)⟩] from rfl]
    simp only [Bank.query, _root_.List.filterMap, Nat.zero_le, ↓reduceIte]
  · rintro ⟨token⟩
    rcases token with ⟨site, _⟩
    cases site
  · rw [show RecursiveSuppliedPacketModel.run packet emptySupplied = [] from by rfl']
    rfl

private abbrev rootValues : Nat ⥤ Type := (Functor.const Nat).obj Bool
private abbrev outer : Minerva.Affect.Formation.Tail rootValues := .assignment
private noncomputable def point : (totalFunctor outer.context).Elements :=
  ⟨0, ⟨Behavior.pure false, { app _ _ _ := 11, coherent _ _ _ _ := rfl }⟩⟩
private noncomputable def futurePoint : (totalFunctor outer.context).Elements :=
  ⟨5, (totalFunctor outer.context).map (homOfLE (show 0 ≤ 5 by decide)) point.2⟩
private noncomputable def futureArrow : point ⟶ futurePoint :=
  CategoryOfElements.homMk _ _ (homOfLE (show 0 ≤ 5 by decide)) rfl

private theorem first_member : (packet, firstWitness) ∈ (RecursivePacketOccurrences.run program packet).query 5 := by
  rw [source_bank]
  simp only [Bank.query, _root_.List.filterMap, Nat.le_refl, ↓reduceIte, List.mem_cons,
    true_or]

private theorem second_member : (packet, secondWitness) ∈ (RecursivePacketOccurrences.run program packet).query 5 := by
  rw [source_bank]
  simp only [Bank.query, _root_.List.filterMap, Nat.le_refl, ↓reduceIte, List.mem_cons,
    List.not_mem_nil, or_false, or_true]

/-- Each named token reaches the same model value; finite support does not identify their positions. -/
theorem canonical_model_keeps_given_duplicates :
    firstToken ≠ secondToken ∧
      RecursiveSuppliedPacketModel.erase supplied (packet, firstToken) =
        RecursiveSuppliedPacketModel.erase supplied (packet, secondToken) ∧
      (RecursiveSuppliedPacketModel.run packet supplied).query 5 =
        [(packet, firstToken), (packet, secondToken)] ∧
      (RecursivePacketModel.profile program outer point packet).app futureArrow =
        {(packet, firstWitness.final)} ∧
      RecursiveSuppliedPacketModel.erase supplied (packet, firstToken) ∈
        (RecursivePacketModel.profile program outer point packet).app futureArrow ∧
      RecursiveSuppliedPacketModel.erase supplied (packet, secondToken) ∈
        (RecursivePacketModel.profile program outer point packet).app futureArrow ∧
      dependent_sequential.Program.run packet.call.program packet.call.head packet.call.before =
        ok (.Ok completed, 2#usize) := by
  have first := canonical_model_given_token program packet outer futureArrow firstWitness first_member
  have second := canonical_model_given_token program packet outer futureArrow secondWitness second_member
  refine ⟨?_, ?_, supplied_query, ?_, first.2.1, second.2.1, first.2.2⟩
  · intro same
    exact different_witnesses (tokenEquiv.injective same)
  · rfl
  · rw [RecursiveSuppliedPacketModel.profile_support program outer futureArrow packet supplied]
    change (((RecursiveSuppliedPacketModel.run packet supplied).query 5).map
      (RecursiveSuppliedPacketModel.erase supplied)).toFinset = _
    rw [supplied_query]
    have firstErase := canonical_erase program packet (packet, firstWitness)
    have secondErase := canonical_erase program packet (packet, secondWitness)
    change RecursiveSuppliedPacketModel.erase supplied (packet, firstToken) = (packet, firstWitness.final) at firstErase
    change RecursiveSuppliedPacketModel.erase supplied (packet, secondToken) = (packet, secondWitness.final) at secondErase
    simp only [List.map_cons, List.map_nil, firstErase, secondErase]
    have same : secondWitness.final = firstWitness.final := rfl
    simp only [same, List.toFinset_cons, List.toFinset_nil]
    exact (Finset.insert_idem _ _).trans Finset.insert_empty

end Minerva.Verification.DependentPayload.Sequential.RecursiveCanonicalSuppliedPacketModelExamples

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveCanonicalSuppliedPacketModelExamples.canonical_duplicate_bank_and_queries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveCanonicalSuppliedPacketModelExamples.canonical_duplicate_bank_and_queries

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveCanonicalSuppliedPacketModelExamples.canonical_inverse_and_incidence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveCanonicalSuppliedPacketModelExamples.canonical_inverse_and_incidence

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveCanonicalSuppliedPacketModelExamples.canonical_whole_prefixes_and_release' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveCanonicalSuppliedPacketModelExamples.canonical_whole_prefixes_and_release

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveCanonicalSuppliedPacketModelExamples.canonical_erasure_and_actual_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveCanonicalSuppliedPacketModelExamples.canonical_erasure_and_actual_return

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveCanonicalSuppliedPacketModelExamples.canonical_done_and_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveCanonicalSuppliedPacketModelExamples.canonical_done_and_empty

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveCanonicalSuppliedPacketModelExamples.canonical_model_keeps_given_duplicates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveCanonicalSuppliedPacketModelExamples.canonical_model_keeps_given_duplicates
