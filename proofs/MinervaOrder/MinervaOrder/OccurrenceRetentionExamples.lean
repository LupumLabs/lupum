import MinervaOrder.OccurrenceRetention
import MinervaOrder.OccurrenceHistoryExamples
import MinervaOrder.OccurrenceCoherenceExamples

/-!
# Retention contract regressions

D0 keeps retained loss/reoffer evidence but forgets unretained opportunities
and unanchored first-offer boundaries. Full-ledger equality remains separate.
-/

namespace MinervaOrder.OccurrenceHistory.Retention.Examples

open Spine OccurrenceHistory.Examples

def worker : Finset (Increment (repair false)) := {X false}

theorem retained_loss_and_reoffer :
    summarize worker (earlyLedger false) ⟨X false, by decide⟩ = ⟨.single true, false⟩ ∧
    summarize worker lateLedger ⟨X false, by decide⟩ = ⟨.multiple true, true⟩ := by decide

theorem retained_loss_separates :
    project worker earlyHistory ≠ project worker lateHistory := by decide

theorem unretained_loss_forgotten :
    project (∅ : Finset (Increment (repair false))) earlyHistory =
      project ∅ lateHistory := by decide

theorem seed_offer_is_idempotent :
    diagnostic (insert (.offer (X false) none) (initialLedger (repair false))) (X false) =
      ⟨.single true, false⟩ := by decide

theorem consumption_preserves_diagnostic :
    diagnostic earlyRelease.target.ledger (X false) =
      diagnostic (initialLedger (repair false)) (X false) := by decide

theorem unanchored_first_offer_forgotten :
    afterDrivers orGuard false ≠ afterDrivers orGuard true ∧
    (afterDrivers orGuard false).map (fun q => (q.1, summarize Finset.univ q.2)) =
      (afterDrivers orGuard true).map (fun q => (q.1, summarize Finset.univ q.2)) := by
  exact ⟨coexisting_or_separated.2.1, by decide⟩

theorem double_repair_summary_equal :
    (replay CoherenceExamples.doubleRepair CoherenceExamples.leftWord
      (OccurrenceHistory.initial _)).map (fun q => summarize Finset.univ q.2) =
    (replay CoherenceExamples.doubleRepair CoherenceExamples.rightWord
      (OccurrenceHistory.initial _)).map (fun q => summarize Finset.univ q.2) := by
  rw [CoherenceExamples.two_repair_orders.1, CoherenceExamples.two_repair_orders.2]

theorem duplicate_delta_requires_freshness :
    let s := seed (drivers orGuard)
    let t := bits orGuard 1 0 0
    let e := bitIncrement orGuard 0
    let L := update (drivers orGuard) (initialLedger (drivers orGuard)) s e t
    summarize Finset.univ (update (drivers orGuard) L s e t) ≠
      updateSummary Finset.univ (summarize Finset.univ L) s e t := by decide

theorem empty_summary_terminal :
    (system (∅ : Finset (Increment empty))).Terminal (initial ∅) :=
  (LTS.withMonitor_terminal_iff _ _ _).mpr empty_terminal

theorem empty_summary_unique :
    Fintype.card (Summary (∅ : Finset (Increment empty))) = 1 := by
  rw [summary_card]
  rfl

theorem capped_offers (seed : Bool) :
    Offers.ofCount 2 seed = Offers.ofCount 1000000 seed ∧
    Offers.record (.multiple seed) = .multiple seed := ⟨rfl, rfl⟩

#guard_msgs (drop info) in
#check_failure (summarize worker (initialLedger (repair true)))

#guard_msgs (drop info) in
#check_failure (⟨Y₁ false, by decide⟩ : {u : Increment (repair false) // u ∈ worker})

end MinervaOrder.OccurrenceHistory.Retention.Examples

/-- info: 'MinervaOrder.OccurrenceHistory.Retention.Examples.retained_loss_and_reoffer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Retention.Examples.retained_loss_and_reoffer

/-- info: 'MinervaOrder.OccurrenceHistory.Retention.Examples.retained_loss_separates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Retention.Examples.retained_loss_separates

/-- info: 'MinervaOrder.OccurrenceHistory.Retention.Examples.unretained_loss_forgotten' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Retention.Examples.unretained_loss_forgotten

/-- info: 'MinervaOrder.OccurrenceHistory.Retention.Examples.seed_offer_is_idempotent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Retention.Examples.seed_offer_is_idempotent

/-- info: 'MinervaOrder.OccurrenceHistory.Retention.Examples.consumption_preserves_diagnostic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Retention.Examples.consumption_preserves_diagnostic

/-- info: 'MinervaOrder.OccurrenceHistory.Retention.Examples.unanchored_first_offer_forgotten' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Retention.Examples.unanchored_first_offer_forgotten

/-- info: 'MinervaOrder.OccurrenceHistory.Retention.Examples.double_repair_summary_equal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Retention.Examples.double_repair_summary_equal

/-- info: 'MinervaOrder.OccurrenceHistory.Retention.Examples.duplicate_delta_requires_freshness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Retention.Examples.duplicate_delta_requires_freshness

/-- info: 'MinervaOrder.OccurrenceHistory.Retention.Examples.empty_summary_terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Retention.Examples.empty_summary_terminal

/-- info: 'MinervaOrder.OccurrenceHistory.Retention.Examples.empty_summary_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Retention.Examples.empty_summary_unique

/-- info: 'MinervaOrder.OccurrenceHistory.Retention.Examples.capped_offers' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Retention.Examples.capped_offers
