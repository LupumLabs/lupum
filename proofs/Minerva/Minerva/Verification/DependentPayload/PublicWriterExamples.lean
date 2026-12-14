import Minerva.Verification.DependentPayload.PublicWriterRounds

/-! Actual heterogeneous returns, a changing-family all-code source trace,
and negative controls for current acquisition and complete-grant association. -/

namespace Minerva.Verification.DependentPayload.PublicWriterExamples

open Aeneas Aeneas.Std Result
open dependent_writer.public_writer
open dependent_payload.continuation (Completion)
open Minerva.Process.Scoped MinervaOrder.Spine Minerva.Transition
open PublicWriterExecution PublicWriterStorage PublicWriterGrantedEntry PublicWriterRepresentation
open PublicWriterRounds

private def one : Completion :=
  ⟨⟨.One, _root_.DependentPayload.Collection.vector .One⟩, .One false, .One .One⟩

private def zero : Completion :=
  ⟨⟨.Zero, _root_.DependentPayload.Collection.vector .Zero⟩, .Zero, .Zero true⟩

private theorem oneRun : dependent_payload.continuation.run .One 5#usize 0#usize 8#usize =
    ok (.Ok one, 2#usize) := by
  rw [_root_.DependentPayload.Continuation.run_exact]
  rfl

private theorem zeroRun : dependent_payload.continuation.run .Zero 5#usize 0#usize 8#usize =
    ok (.Ok zero, 6#usize) := by
  rw [_root_.DependentPayload.Continuation.run_exact]
  rfl

private def oneReceipt (before : U32) : WriterHandoff.Receipt .One 5#usize 0#usize 8#usize before :=
  ⟨WriterCorrespondence.pending ⟨0#usize, one⟩ before,
    WriterCorrespondence.productionBack before, 2#usize,
    WriterCorrespondence.produce_exact before oneRun⟩

private def zeroReceipt : WriterHandoff.Receipt .Zero 5#usize 0#usize 8#usize 42#u32 :=
  ⟨WriterCorrespondence.pending ⟨0#usize, zero⟩ 42#u32,
    WriterCorrespondence.productionBack 42#u32, 6#usize,
    WriterCorrespondence.produce_exact 42#u32 zeroRun⟩

private def original {input : dependent_payload.collection.Input}
    {capacity index remaining : Usize} {before : U32}
    (receipt : WriterHandoff.Receipt input capacity index remaining before)
    (occurrence epoch : U32) (store : Store) : Original where
  input := input
  capacity := capacity
  index := index
  remaining := remaining
  before := before
  returned := ⟨receipt, ⟨⟨occurrence.val + 1⟩, ⟨occurrence.val⟩, by
    intro same
    have impossible := congrArg Origin.index same
    change occurrence.val + 1 = occurrence.val at impossible
    omega⟩, idle store⟩
  key := ⟨occurrence, epoch⟩
  named := rfl

private def start : World := ⟨⟨.Empty, some 0#u32, .Vacant, .Vacant⟩, fun _ => none, []⟩
private def a : Original := original (oneReceipt 91#u32) 0#u32 7#u32 start.store

private def keep (world : World) (value : Original) : World :=
  ⟨(installed world.store value.key.epoch value.key.occurrence value.returned.receipt.owner).store,
    updateOriginals world.originals (nextSlot world.store.control) (some value), world.history⟩

private def drop (world : World) (selected : Bool) : World :=
  ⟨(retired world.store).store, updateOriginals world.originals selected none, remember world selected⟩

private def use (world : World) (value : Original) (selected : Bool) : World :=
  ⟨(successor value selected world.store).store, world.originals, world.history⟩

private def w1 := keep start a
private def b : Original := original zeroReceipt 1#u32 7#u32 w1.store
private def w2 := keep w1 b
private def w3 := drop w2 false
private def c : Original := original (oneReceipt 99#u32) 2#u32 7#u32 w3.store
private def w4 := keep w3 c
private def w5 := use w4 b true
private def w6 := use w5 c false
private def w7 : World := ⟨(maintained w6.store true true).store, w6.originals, w6.history⟩
private def w8 := drop w7 true
private def w9 := drop w8 false

private def r0 : Round := ⟨.Returning .Empty, .install a, .Keep0⟩
private def r1 : Round := ⟨.Returning .Only0, .install b, .Keep1⟩
private def r2 : Round := ⟨.Retiring .Both01, .retire, .Drop0⟩
private def r3 : Round := ⟨.Returning .Only1, .install c, .Keep0⟩
private def r4 : Round := ⟨.Using (.Both10 true true .Slot1), .use b.key, .Enter1⟩
private def r5 : Round := ⟨.Using (.Both10 true false .Slot0), .use c.key, .Enter0⟩
private def r6 : Round := ⟨.Maintaining .Both10, .maintain true true, .Tick⟩
private def r7 : Round := ⟨.Using (.Both10 false false .Slot1), .use b.key, .Unavailable⟩
private def r8 : Round := ⟨.Retiring .Both10, .retire, .Drop1⟩
private def r9 : Round := ⟨.Retiring .Only0, .retire, .Drop0⟩

private theorem s0 : Step start r0 w1 :=
  .install start a _ (by constructor <;> intro impossible <;> cases impossible) rfl rfl ⟨.Empty, rfl, rfl⟩
private theorem s1 : Step w1 r1 w2 :=
  .install w1 b _ (by constructor <;> intro impossible <;> cases impossible) rfl rfl ⟨.Only0 true, rfl, rfl⟩
private theorem s2 : Step w2 r2 w3 :=
  .retire w2 false _ rfl ⟨.Both01 true true, rfl, rfl⟩
private theorem s3 : Step w3 r3 w4 :=
  .install w3 c _ (by constructor <;> intro impossible <;> cases impossible) rfl rfl ⟨.Only1 true, rfl, rfl⟩
private theorem s4 : Step w4 r4 w5 := .enter w4 b.key _ true b rfl rfl rfl
private theorem s5 : Step w5 r5 w6 := .enter w5 c.key _ false c rfl rfl rfl
private theorem s6 : Step w6 r6 w7 :=
  .maintain w6 true true _ ⟨.Both10 false false, rfl, rfl⟩
private theorem s7 : Step w7 r7 w7 := .unavailable w7 b.key _ rfl rfl
private theorem s8 : Step w7 r8 w8 :=
  .retire w7 true _ rfl ⟨.Both10 false false, rfl, rfl⟩
private theorem s9 : Step w8 r9 w9 :=
  .retire w8 false _ rfl ⟨.Only0 false, rfl, rfl⟩

private def installedPrefix : Execution PublicWriterRounds.system start w4 :=
  .cons r0 s0 (.cons r1 s1 (.cons r2 s2 (.cons r3 s3 (.nil _))))

private def complete : Execution PublicWriterRounds.system start w9 :=
  installedPrefix.append (.cons r4 s4 (.cons r5 s5 (.cons r6 s6 (.cons r7 s7
    (.cons r8 s8 (.cons r9 s9 (.nil _)))))))

private theorem initial : Valid start := ⟨empty_preserved _, by intro record member; cases member⟩

/-- Keep changes the original family, retirement removes its exact association,
Both10 selects the older slot1, and both completed grants become unavailable. -/
theorem all_eight_codes_changing_families :
    let reply := selector.run complete start.store.control ()
    reply.word = [.Keep0, .Keep1, .Drop0, .Keep0, .Enter1, .Enter0,
      .Tick, .Unavailable, .Drop1, .Drop0] ∧
      reply.state = .Empty ∧ Valid w9 ∧ w9.originals false = none ∧ w9.originals true = none ∧
      (sourceExecution complete initial).word = complete.word.map (fun round => round.action.call) ∧
      ∀ record ∈ w9.history, record.Valid := by
  have certified := PublicWriterRounds.run complete initial
  exact ⟨rfl, rfl, certified.2.1, rfl, rfl, sourceExecution_word complete initial,
    certified.2.1.2⟩

/-- Equal final numerals do not identify packets or receipts. The actual public
call consumes Zero's slot1 packet and restores only its original owner. -/
theorem equal_scalars_preserve_distinct_actual_packets :
    WriterModel.numeral b.returned.receipt.owner.packet.completion =
        WriterModel.numeral c.returned.receipt.owner.packet.completion ∧
      b.returned.receipt.owner.packet ≠ c.returned.receipt.owner.packet ∧
      w4.store.control = .Both10 ∧
      ∃ back, Store.use_query w4.store b.key =
        ok (completed w4.store true .Enter1 (originalGrant b true), back) ∧
        getCell (back (completed w4.store true .Enter1 (originalGrant b true))) false =
          getCell w4.store false ∧
        getCell (back (completed w4.store true .Enter1 (originalGrant b true))) true =
          .Ready b.key (.Active b.key.epoch) (some (eventFor b.key))
            (WriterCorrespondence.pending b.returned.receipt.owner.packet 1#u32) := by
  obtain ⟨back, called, restored⟩ := use_valid w4.store b.key r4.boundary true b.key
    b.returned.receipt.owner rfl b.returned.receipt.laws.1 rfl rfl
  change back (completed w4.store true .Enter1 (originalGrant b true)) = _ at restored
  refine ⟨?_, ?_, rfl, back, called, ?_, ?_⟩
  · apply UScalar.eq_of_val_eq
    rfl
  · intro same
    have impossible := congrArg (fun packet : dependent_writer.Packet => packet.completion.collected.input) same
    cases impossible
  · rw [restored]
    exact (restored_frame w4.store true b.key b.returned.receipt.owner).2
  · rw [restored]
    exact (restored_frame w4.store true b.key b.returned.receipt.owner).1

/-- The old occurrence cannot redirect to the replacement owner in the same
slot, even with the same epoch, packet contents and final scalar. -/
theorem old_occurrence_cannot_redirect_after_reuse :
    a.key.epoch = c.key.epoch ∧ a.returned.receipt.owner.packet = c.returned.receipt.owner.packet ∧
      storedKey (getCell w4.store false) = some c.key ∧
      observe_use w4.store a.key = ok (some (.Using (.Both10 true true .Miss))) ∧
      ∃ back, Store.use_query w4.store a.key = ok (⟨w4.store, .Unavailable a.key, none⟩, back) ∧
        back ⟨w4.store, .Unavailable a.key, none⟩ = w4.store := by
  exact ⟨rfl, rfl, rfl, rfl, use_query_unavailable w4.store a.key _ rfl rfl⟩

theorem stale_epoch_and_consumed_query_are_unavailable :
    (∃ back, Store.use_query w4.store ⟨b.key.occurrence, 8#u32⟩ =
        ok (⟨w4.store, .Unavailable ⟨b.key.occurrence, 8#u32⟩, none⟩, back) ∧
      back ⟨w4.store, .Unavailable ⟨b.key.occurrence, 8#u32⟩, none⟩ = w4.store) ∧
      ∃ back, Store.use_query w5.store b.key = ok (⟨w5.store, .Unavailable b.key, none⟩, back) ∧
        back ⟨w5.store, .Unavailable b.key, none⟩ = w5.store := by
  exact ⟨use_query_unavailable w4.store ⟨b.key.occurrence, 8#u32⟩
      (.Using (.Both10 true true .Miss)) rfl rfl,
    use_query_unavailable w5.store b.key (.Using (.Both10 true false .Slot1)) rfl rfl⟩

private def revokedStore := (maintained w4.store false true).store

theorem revocation_reobserves_current_state :
    _root_.public_controller.choose r4.boundary = ok .Enter1 ∧
      observe_use revokedStore b.key = ok (some (.Using (.Both10 true false .Slot1))) ∧
      (∃ back, Store.use_query revokedStore b.key =
        ok (⟨revokedStore, .Unavailable b.key, none⟩, back) ∧
        back ⟨revokedStore, .Unavailable b.key, none⟩ = revokedStore) ∧
      ¬ Acquires (idle revokedStore)
        ⟨held revokedStore (originalGrant b true), originalGrant b true⟩ := by
  refine ⟨rfl, rfl, use_query_unavailable revokedStore b.key
    (.Using (.Both10 true false .Slot1)) rfl rfl, ?_⟩
  intro acquired
  obtain ⟨back, generated⟩ := acquired.generated
  have frame := acquire_success_frame _ _ _ back generated
  have impossible := frame.1
  change Cell.Ready b.key _ none b.returned.receipt.owner = .Ready _ _ (some _) _ at impossible
  cases impossible

private def substitute : HeldGrant :=
  { originalGrant b true with owner := withResource b.returned.receipt.owner 0#u32 }

/-- Native HeldGrant is opaque and affine. In the functional model, the actual
held local additionally prevents a same-key value from substituting its owner. -/
theorem whole_grant_substitution_is_rejected
    (result : WriterGrantedEntry.ConsumingResult Residual HeldGrant U32 substitute) :
    substitute.key = (originalGrant b true).key ∧
      substitute.event = (originalGrant b true).event ∧
      ¬ Consumes (held w4.store (originalGrant b true)) substitute result := by
  refine ⟨rfl, rfl, ?_⟩
  intro consumed
  have same := Option.some.inj consumed.heldLocal
  have scalar := congrArg (fun grant : HeldGrant => grant.owner.writer.resource.val) same
  change 42 = 0 at scalar
  omega

theorem issuer_exhaustion_preserves_pending_owner :
    let store : Store := ⟨.Empty, none, .Vacant, .Vacant⟩
    PublicController.EnvironmentalDomain (viewOf store.control false false) .Return ∧
      ∃ back, Store.install store b.key.epoch b.returned.receipt.owner =
          ok (⟨store, .NotAdmitted .Exhausted, some b.returned.receipt.owner⟩, back) ∧
        back ⟨store, .NotAdmitted .Exhausted, some b.returned.receipt.owner⟩ =
          (store, b.returned.receipt.owner) := by
  refine ⟨by change (0 : Nat) < 2; omega, ?_⟩
  exact install_not_admitted _ _ _ .Exhausted rfl

/-- This checks the adjacent actual producer/install/use callback path, rather
than applying the retained producer receipt directly to a proposed new owner. -/
theorem actual_producer_install_use_restores_scalar :
    let installed := PublicWriterStorage.installed start.store a.key.epoch a.key.occurrence
      a.returned.receipt.owner
    let output := completed installed.store false .Enter0 (originalGrant a false)
    ∃ producerBack useBack,
      produce_install start.store a.key.epoch a.input a.capacity a.index a.remaining a.before =
        ok (.Installed installed, producerBack, 2#usize) ∧
      Store.use_query installed.store a.key = ok (output, useBack) ∧
      producerBack (.Installed { installed with store := useBack output }) = (start.store, 1#u32) :=
  produce_use_restoration start.store a a.key (.Using (.Only0 true true))
    (by constructor <;> intro impossible <;> cases impossible) rfl rfl rfl rfl

theorem exceptional_retirement_returns_whole_obligation (key : Key)
    (written : dependent_writer.Written) (uncertain : dependent_writer.Uncertain) :
    (∃ back, Store.retire_oldest ⟨.Only0, none, .Written key written, .Vacant⟩ =
        ok (⟨⟨.Empty, none, .Vacant, .Vacant⟩, .Dropped .Drop0,
          some ⟨key, .Written written⟩⟩, back) ∧
      back ⟨⟨.Empty, none, .Vacant, .Vacant⟩, .Dropped .Drop0, some ⟨key, .Written written⟩⟩ =
        ⟨.Only0, none, .Written key written, .Vacant⟩) ∧
    (∃ back, Store.retire_oldest ⟨.Only0, none, .Uncertain key uncertain, .Vacant⟩ =
        ok (⟨⟨.Empty, none, .Vacant, .Vacant⟩, .Dropped .Drop0,
          some ⟨key, .Uncertain uncertain⟩⟩, back) ∧
      back ⟨⟨.Empty, none, .Vacant, .Vacant⟩, .Dropped .Drop0, some ⟨key, .Uncertain uncertain⟩⟩ =
        ⟨.Only0, none, .Uncertain key uncertain, .Vacant⟩) :=
  ⟨retire_exact ⟨.Only0, none, .Written key written, .Vacant⟩,
    retire_exact ⟨.Only0, none, .Uncertain key uncertain, .Vacant⟩⟩

end Minerva.Verification.DependentPayload.PublicWriterExamples

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExamples.all_eight_codes_changing_families' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExamples.all_eight_codes_changing_families

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExamples.equal_scalars_preserve_distinct_actual_packets' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExamples.equal_scalars_preserve_distinct_actual_packets

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExamples.old_occurrence_cannot_redirect_after_reuse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExamples.old_occurrence_cannot_redirect_after_reuse

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExamples.stale_epoch_and_consumed_query_are_unavailable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExamples.stale_epoch_and_consumed_query_are_unavailable

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExamples.revocation_reobserves_current_state' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExamples.revocation_reobserves_current_state

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExamples.whole_grant_substitution_is_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExamples.whole_grant_substitution_is_rejected

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExamples.issuer_exhaustion_preserves_pending_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExamples.issuer_exhaustion_preserves_pending_owner

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExamples.actual_producer_install_use_restores_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExamples.actual_producer_install_use_restores_scalar

/-- info: 'Minerva.Verification.DependentPayload.PublicWriterExamples.exceptional_retirement_returns_whole_obligation' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.PublicWriterExamples.exceptional_retirement_returns_whole_obligation
