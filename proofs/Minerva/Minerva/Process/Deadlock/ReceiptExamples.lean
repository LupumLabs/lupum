import Minerva.Process.Deadlock.ReceiptRelation

/-! Finite edge controls for ordered resident receipts and distinct cleanup owners. -/

namespace Minerva.Process.Deadlock.ReceiptExamples

open MinervaOrder.Spine
open Minerva.Process.Deadlock.ReceiptScripts
open Minerva.Process.Deadlock.ReceiptSuffix
open Minerva.Process.Deadlock.ReceiptRelation

private def outOfOrder : ReceiptSuffix.State 3 where
  received i := decide (i.val = 0 ∨ i.val = 2)
  reservationHeld := true
  bodyHeld := true

private def firstReceipt : ReceiptSuffix.State 2 where
  received := Function.update (ReceiptSuffix.entry 2).received 0 true
  reservationHeld := true
  bodyHeld := true

private def allReceivedHeld : ReceiptSuffix.State 2 where
  received := Function.update firstReceipt.received 1 true
  reservationHeld := true
  bodyHeld := true

private def allReceivedAfterReservation : ReceiptSuffix.State 2 :=
  { allReceivedHeld with reservationHeld := false }

private def emptyAfterReservation : ReceiptSuffix.State 0 :=
  { ReceiptSuffix.entry 0 with reservationHeld := false }

private def emptyFinal : ReceiptSuffix.State 0 :=
  { emptyAfterReservation with bodyHeld := false }

private def stalledReservationService (k : Nat) : LTS
    (ReceiptSuffix.State k) (ReceiptSuffix.Action k) :=
  ⟨fun s action t => (ReceiptSuffix.service k).step s action t ∧
    action ≠ .releaseReservation⟩

private def forgottenOwners (s : ReceiptSuffix.State 2) : ReceiptSuffix.State 2 :=
  { s with reservationHeld := false, bodyHeld := false }

private def forgetsOwners (s : ReceiptSuffix.State 2)
    (script : Join.State ReceiptScripts.Lock (ReceiptScripts.Thread 2)) : Prop :=
  script = ReceiptRelation.canonical (forgottenOwners s)

private theorem allReceivedHeld_complete : ReceiptSuffix.AllReceived allReceivedHeld := by
  intro i
  fin_cases i <;> rfl

private theorem allReceivedHeld_invariant : ReceiptSuffix.Invariant allReceivedHeld := by
  unfold ReceiptSuffix.Invariant ReceiptSuffix.AllReceived
  simp [allReceivedHeld]

private theorem forgottenOwners_invariant :
    ReceiptSuffix.Invariant (forgottenOwners allReceivedHeld) := by
  refine ⟨?_, ?_⟩
  · intro _ i
    simpa [forgottenOwners] using allReceivedHeld_complete i
  · intro _
    exact ⟨fun i => by simpa [forgottenOwners] using allReceivedHeld_complete i, rfl⟩

private theorem stalled_all_received_reachable :
    (stalledReservationService 2).Reach (ReceiptSuffix.entry 2) allReceivedHeld := by
  have firstStep : (stalledReservationService 2).step
      (ReceiptSuffix.entry 2) (.commit (0 : Fin 2)) firstReceipt := by
    change ((ReceiptSuffix.Step (ReceiptSuffix.entry 2) (.commit 0) firstReceipt ∧
      ReceiptSuffix.Productive (.commit (0 : Fin 2))) ∧
      (ReceiptSuffix.Action.commit (0 : Fin 2) ≠
        ReceiptSuffix.Action.releaseReservation))
    exact ⟨⟨ReceiptSuffix.Step.commit _ _ (by simp [ReceiptSuffix.entry]), trivial⟩,
      by intro equal; cases equal⟩
  have secondStep : (stalledReservationService 2).step
      firstReceipt (.commit (1 : Fin 2)) allReceivedHeld := by
    change ((ReceiptSuffix.Step firstReceipt (.commit 1) allReceivedHeld ∧
      ReceiptSuffix.Productive (.commit (1 : Fin 2))) ∧
      (ReceiptSuffix.Action.commit (1 : Fin 2) ≠
        ReceiptSuffix.Action.releaseReservation))
    exact ⟨⟨ReceiptSuffix.Step.commit _ _ (by simp [firstReceipt, ReceiptSuffix.entry]), trivial⟩,
      by intro equal; cases equal⟩
  have firstMove : (stalledReservationService 2).Move
      (ReceiptSuffix.entry 2) firstReceipt := ⟨.commit 0, firstStep⟩
  have secondMove : (stalledReservationService 2).Move firstReceipt allReceivedHeld :=
    ⟨.commit 1, secondStep⟩
  exact Relation.ReflTransGen.tail
    (Relation.ReflTransGen.tail Relation.ReflTransGen.refl firstMove) secondMove

private theorem stalled_all_received_terminal :
    (stalledReservationService 2).Terminal allReceivedHeld := by
  intro action next moved
  rcases moved with ⟨⟨step, productive⟩, notReservation⟩
  cases step with
  | commit i missing =>
      rw [allReceivedHeld_complete i] at missing
      cases missing
  | duplicate => simp [ReceiptSuffix.Productive] at productive
  | releaseReservation => exact notReservation rfl
  | releaseBody _ released _ =>
      have held : allReceivedHeld.reservationHeld = true := rfl
      rw [held] at released
      cases released

private theorem canonical_held_not_terminal :
    ¬ Join.system.Terminal (ReceiptRelation.canonical allReceivedHeld) := by
  intro terminal
  let script := ReceiptRelation.canonical allReceivedHeld
  let afterRelease : Join.State ReceiptScripts.Lock (ReceiptScripts.Thread 2) :=
    ⟨Function.update script.program (ReceiptScripts.owner 2) [],
      Function.update script.holder ReceiptScripts.reservation none, script.joined⟩
  have owners := ReceiptRelation.canonical_owners allReceivedHeld
  have ownerProgram : script.program (ReceiptScripts.owner 2) =
      [.release ReceiptScripts.reservation] := by
    simpa [script, allReceivedHeld] using owners.2.2.1
  have reservationOwner : script.holder ReceiptScripts.reservation =
      some (ReceiptScripts.owner 2) := by
    simpa [script, allReceivedHeld] using owners.2.1
  have fired : Join.fire script (ReceiptScripts.owner 2) = some afterRelease := by
    simp [Join.fire, ownerProgram, reservationOwner, afterRelease]
  have released : Join.system.step script (ReceiptScripts.owner 2) afterRelease := by
    change Join.fire script (ReceiptScripts.owner 2) = some afterRelease
    exact fired
  exact terminal (ReceiptScripts.owner 2) afterRelease released

private theorem forgotten_canonical_final :
    Join.Final (ReceiptRelation.canonical (forgottenOwners allReceivedHeld)) := by
  have complete : ReceiptSuffix.AllReceived (forgottenOwners allReceivedHeld) := by
    intro i
    simpa [forgottenOwners] using allReceivedHeld_complete i
  intro thread
  rcases ReceiptScripts.thread_cases thread with aggregate | owner | ⟨i, commit⟩ | ⟨i, evidence⟩
  · subst thread
    have owners := ReceiptRelation.canonical_owners (forgottenOwners allReceivedHeld)
    simpa [ReceiptRelation.aggregateResidual, forgottenOwners] using owners.2.2.2
  · subst thread
    have owners := ReceiptRelation.canonical_owners (forgottenOwners allReceivedHeld)
    simpa [forgottenOwners] using owners.2.2.1
  · subst thread
    have receipt := ReceiptRelation.canonical_receipts (forgottenOwners allReceivedHeld) i
    simpa [complete i] using receipt.1
  · subst thread
    exact (ReceiptRelation.canonical_receipts (forgottenOwners allReceivedHeld) i).2.1

/-- Removing only reservation-release availability breaks blocking reflection at a reachable endpoint. -/
theorem stalled_reservation_breaks_blocking_reflection :
    (stalledReservationService 2).Reach (ReceiptSuffix.entry 2) allReceivedHeld ∧
      Join.system.Reach (Join.root (ReceiptScripts.program 2))
        (ReceiptRelation.canonical allReceivedHeld) ∧
      ReceiptRelation.Represents allReceivedHeld (ReceiptRelation.canonical allReceivedHeld) ∧
      (stalledReservationService 2).Terminal allReceivedHeld ∧
      ¬ Join.system.Terminal (ReceiptRelation.canonical allReceivedHeld) := by
  exact ⟨stalled_all_received_reachable,
    ReceiptRelation.canonical_reachable allReceivedHeld allReceivedHeld_invariant,
    rfl, stalled_all_received_terminal, canonical_held_not_terminal⟩

/-- An adapter that forgets held owners can make a reachable unfinished endpoint look final. -/
theorem forgotten_owner_adapter_breaks_finality_reflection :
    (stalledReservationService 2).Reach (ReceiptSuffix.entry 2) allReceivedHeld ∧
      Join.system.Reach (Join.root (ReceiptScripts.program 2))
        (ReceiptRelation.canonical (forgottenOwners allReceivedHeld)) ∧
      forgetsOwners allReceivedHeld
        (ReceiptRelation.canonical (forgottenOwners allReceivedHeld)) ∧
      (stalledReservationService 2).Terminal allReceivedHeld ∧
      Join.Final (ReceiptRelation.canonical (forgottenOwners allReceivedHeld)) ∧
      ¬ ReceiptSuffix.Final allReceivedHeld := by
  refine ⟨stalled_all_received_reachable,
    ReceiptRelation.canonical_reachable (forgottenOwners allReceivedHeld)
      forgottenOwners_invariant,
    rfl, stalled_all_received_terminal, forgotten_canonical_final, ?_⟩
  intro final
  have reservationReleased := final.2.1
  have stillHeld : allReceivedHeld.reservationHeld = true := rfl
  rw [stillHeld] at reservationReleased
  cases reservationReleased

/-- The empty roster still keeps the reservation and body with distinct owners. -/
theorem empty_roster_keeps_distinct_owners :
    (ReceiptRelation.canonical (ReceiptSuffix.entry 0)).holder ReceiptScripts.body =
        some (ReceiptScripts.aggregate 0) ∧
      (ReceiptRelation.canonical (ReceiptSuffix.entry 0)).holder ReceiptScripts.reservation =
        some (ReceiptScripts.owner 0) ∧
      ReceiptScripts.body ≠ ReceiptScripts.reservation ∧
      ReceiptScripts.aggregate 0 ≠ ReceiptScripts.owner 0 := by
  have owners := ReceiptRelation.canonical_owners (ReceiptSuffix.entry 0)
  exact ⟨by simpa [ReceiptSuffix.entry] using owners.1,
    by simpa [ReceiptSuffix.entry] using owners.2.1,
    ReceiptScripts.body_ne_reservation, ReceiptScripts.aggregate_ne_owner 0⟩

/-- Empty receipt obligations do not imply that either cleanup owner has released. -/
theorem empty_roster_is_received_but_unreleased :
    ReceiptSuffix.AllReceived (ReceiptSuffix.entry 0) ∧
      ¬ ReceiptSuffix.Final (ReceiptSuffix.entry 0) ∧
      ∃ next, (ReceiptSuffix.service 0).step (ReceiptSuffix.entry 0)
        .releaseReservation next := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact Fin.elim0 i
  · simp [ReceiptSuffix.Final, ReceiptSuffix.entry, ReceiptSuffix.AllReceived]
  · refine ⟨emptyAfterReservation, ?_⟩
    change ReceiptSuffix.Step (ReceiptSuffix.entry 0) .releaseReservation
        emptyAfterReservation ∧ ReceiptSuffix.Productive .releaseReservation
    exact ⟨ReceiptSuffix.Step.releaseReservation _ (fun i => Fin.elim0 i) rfl, trivial⟩

/-- For receipts at indices zero and two, the missing middle receipt stops the consumed prefix. -/
theorem out_of_order_receipts_stop_at_first_gap :
    ReceiptRelation.consumedPrefix outOfOrder = [0] ∧
      ReceiptRelation.pending outOfOrder = [1, 2] := by
  decide

/-- A later producer can be complete while its join remains beyond the first gap. -/
theorem later_receipt_is_finished_but_unconsumed :
    outOfOrder.received 2 = true ∧
      (ReceiptRelation.canonical outOfOrder).program (ReceiptScripts.commit 2) = [] ∧
      (ReceiptRelation.canonical outOfOrder).joined (ReceiptScripts.commit 2) = false ∧
      outOfOrder.received 1 = false := by
  decide

/-- A duplicate notification is an identity event and the useful service omits it. -/
theorem duplicate_does_not_forge_a_missing_receipt :
    ReceiptSuffix.Step outOfOrder (.duplicate (0 : Fin 3)) outOfOrder ∧
      outOfOrder.received 1 = false ∧
      ¬ (ReceiptSuffix.service 3).step outOfOrder (.duplicate 0) outOfOrder ∧
      ∀ next, ReceiptSuffix.Step outOfOrder (.duplicate 0) next →
        ReceiptRelation.Represents next (ReceiptRelation.canonical outOfOrder) := by
  refine ⟨?_, by decide, ?_, ?_⟩
  · apply ReceiptSuffix.Step.duplicate
    decide
  · change ¬ (ReceiptSuffix.Step outOfOrder (.duplicate 0) outOfOrder ∧
      ReceiptSuffix.Productive (.duplicate 0))
    simp [ReceiptSuffix.Productive]
  · intro next duplicate
    exact ReceiptRelation.duplicate_preserves rfl duplicate

/-- All receipts can be present while the reservation owner still has cleanup work. -/
theorem all_receipts_still_retain_reservation_owner :
    ReceiptSuffix.AllReceived allReceivedHeld ∧
      ¬ ReceiptSuffix.Final allReceivedHeld ∧
      (ReceiptRelation.canonical allReceivedHeld).holder ReceiptScripts.reservation =
        some (ReceiptScripts.owner 2) ∧
      (ReceiptRelation.canonical allReceivedHeld).program (ReceiptScripts.owner 2) =
        [.release ReceiptScripts.reservation] ∧
      ∃ next, (ReceiptSuffix.service 2).step allReceivedHeld .releaseReservation next := by
  refine ⟨allReceivedHeld_complete, ?_, ?_, ?_, ?_⟩
  · intro finished
    have released := finished.2.1
    simp [allReceivedHeld] at released
  · have owners := ReceiptRelation.canonical_owners allReceivedHeld
    simpa [allReceivedHeld] using owners.2.1
  · have owners := ReceiptRelation.canonical_owners allReceivedHeld
    simpa [allReceivedHeld] using owners.2.2.1
  · refine ⟨allReceivedAfterReservation, ?_⟩
    change ReceiptSuffix.Step allReceivedHeld .releaseReservation
        allReceivedAfterReservation ∧ ReceiptSuffix.Productive .releaseReservation
    exact ⟨ReceiptSuffix.Step.releaseReservation allReceivedHeld allReceivedHeld_complete rfl,
      trivial⟩

/-- The empty roster releases the reservation before the body and then becomes final. -/
theorem empty_roster_cleanup_reaches_final :
    (ReceiptSuffix.service 0).Path [.releaseReservation, .releaseBody]
      (ReceiptSuffix.entry 0) emptyFinal ∧ ReceiptSuffix.Final emptyFinal := by
  have complete : ReceiptSuffix.AllReceived (ReceiptSuffix.entry 0) :=
    fun i => Fin.elim0 i
  have reservationStep : (ReceiptSuffix.service 0).step
      (ReceiptSuffix.entry 0) .releaseReservation emptyAfterReservation := by
    change ReceiptSuffix.Step (ReceiptSuffix.entry 0) .releaseReservation
        emptyAfterReservation ∧ ReceiptSuffix.Productive .releaseReservation
    exact ⟨ReceiptSuffix.Step.releaseReservation _ complete rfl, trivial⟩
  have bodyStep : (ReceiptSuffix.service 0).step
      emptyAfterReservation .releaseBody emptyFinal := by
    change ReceiptSuffix.Step emptyAfterReservation .releaseBody emptyFinal ∧
      ReceiptSuffix.Productive .releaseBody
    exact ⟨ReceiptSuffix.Step.releaseBody emptyAfterReservation (fun i => Fin.elim0 i)
      rfl rfl, trivial⟩
  exact ⟨LTS.Path.cons reservationStep (LTS.Path.cons bodyStep (LTS.Path.nil _)), by
    simp [ReceiptSuffix.Final, ReceiptSuffix.AllReceived, emptyFinal, emptyAfterReservation,
      ReceiptSuffix.entry]⟩

end Minerva.Process.Deadlock.ReceiptExamples

/-- info: 'Minerva.Process.Deadlock.ReceiptExamples.stalled_reservation_breaks_blocking_reflection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptExamples.stalled_reservation_breaks_blocking_reflection

/-- info: 'Minerva.Process.Deadlock.ReceiptExamples.forgotten_owner_adapter_breaks_finality_reflection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptExamples.forgotten_owner_adapter_breaks_finality_reflection

/-- info: 'Minerva.Process.Deadlock.ReceiptExamples.empty_roster_keeps_distinct_owners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptExamples.empty_roster_keeps_distinct_owners

/-- info: 'Minerva.Process.Deadlock.ReceiptExamples.empty_roster_is_received_but_unreleased' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptExamples.empty_roster_is_received_but_unreleased

/-- info: 'Minerva.Process.Deadlock.ReceiptExamples.out_of_order_receipts_stop_at_first_gap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptExamples.out_of_order_receipts_stop_at_first_gap

/-- info: 'Minerva.Process.Deadlock.ReceiptExamples.later_receipt_is_finished_but_unconsumed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptExamples.later_receipt_is_finished_but_unconsumed

/-- info: 'Minerva.Process.Deadlock.ReceiptExamples.duplicate_does_not_forge_a_missing_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptExamples.duplicate_does_not_forge_a_missing_receipt

/-- info: 'Minerva.Process.Deadlock.ReceiptExamples.all_receipts_still_retain_reservation_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptExamples.all_receipts_still_retain_reservation_owner

/-- info: 'Minerva.Process.Deadlock.ReceiptExamples.empty_roster_cleanup_reaches_final' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ReceiptExamples.empty_roster_cleanup_reaches_final
