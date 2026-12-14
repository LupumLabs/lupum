import MinervaOrder.OccurrenceHistory
import MinervaOrder.RankedDemandExamples

/-!
# Opportunity-history separators

The repaired and eager fixtures use the existing imported ranked network.
Loss, first offers, and information inclusion each distinguish histories that
terminal coordinates alone cannot distinguish.
-/

namespace MinervaOrder.OccurrenceHistory.Examples

open SignedEnvelope Spine

def repair (eager : Bool) : Context ![1, 2, 1] :=
  ⟨0, RankedDemand.Examples.imported 2 1 eager, ⟨![0, 0, 1], by decide⟩⟩

def repairState (eager : Bool) (x : Fin 2) (y : Fin 3) : State (repair eager) :=
  ⟨⟨![x.val, y.val, 1], by
    intro i
    fin_cases i <;> simp <;> omega⟩, by
    intro i
    fin_cases i <;> simp [repair]⟩

def X (eager : Bool) : Increment (repair eager) := ⟨0, 1, by simp [repair]⟩
def Y₁ (eager : Bool) : Increment (repair eager) := ⟨1, 1, by simp [repair]⟩
def Y₂ (eager : Bool) : Increment (repair eager) := ⟨1, 2, by simp [repair]⟩

#guard_msgs (drop info) in
#check_failure (X false : Increment (repair true))
#guard_msgs (drop info) in
#check_failure (X false : Increment { repair false with invocation := 1 })
#guard_msgs (drop info) in
#check_failure (X false : Increment { repair false with seed := ⟨![0, 1, 1], by decide⟩ })

def earlyLedger (eager : Bool) : Ledger (repair eager) :=
  initialLedger (repair eager) ∪ {.offer (Y₂ eager) (some (Y₁ eager))}

def lateLedger : Ledger (repair false) :=
  earlyLedger false ∪ {.lost (X false) (Y₁ false), .offer (X false) (some (Y₂ false))}

theorem driver_identity : Y₁ false ≠ Y₂ false := by decide

theorem repaired_early :
    replay (repair false) [X false, Y₁ false, Y₂ false] (initial (repair false)) =
      some (repairState false 1 2, earlyLedger false) := by decide

theorem repaired_late :
    replay (repair false) [Y₁ false, Y₂ false, X false] (initial (repair false)) =
      some (repairState false 1 2, lateLedger) := by decide

theorem repaired_rejects_middle :
    replay (repair false) [Y₁ false, X false] (initial (repair false)) = none := by decide

theorem eager_three_orders :
    replay (repair true) [X true, Y₁ true, Y₂ true] (initial (repair true)) =
      some (repairState true 1 2, earlyLedger true) ∧
    replay (repair true) [Y₁ true, X true, Y₂ true] (initial (repair true)) =
      some (repairState true 1 2, earlyLedger true) ∧
    replay (repair true) [Y₁ true, Y₂ true, X true] (initial (repair true)) =
      some (repairState true 1 2, earlyLedger true) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

theorem loss_and_repair :
    .lost (X false) (Y₁ false) ∈ lateLedger ∧
    .offer (X false) (some (Y₂ false)) ∈ lateLedger ∧
    .lost (X false) (Y₁ false) ∉ earlyLedger false := by decide

def earlyHistory : History (repair false) :=
  ⟨(repairState false 1 2, earlyLedger false),
    ((replay_iff _ _ _).mp repaired_early).reach⟩

def lateHistory : History (repair false) :=
  ⟨(repairState false 1 2, lateLedger),
    ((replay_iff _ _ _).mp repaired_late).reach⟩

def earlyRelease : Realization (repair false) :=
  ⟨History.start _, X false, by
    dsimp [Available, History.state, History.start, initial]
    decide⟩

def lateRelease : Realization (repair false) :=
  ⟨⟨(repairState false 0 2, lateLedger),
      ((replay_iff [Y₁ false, Y₂ false] _ _).mp (by decide)).reach⟩,
    X false, by
      dsimp [Available, History.state]
      decide⟩

theorem same_increment_distinct_realizations :
    earlyRelease.increment = lateRelease.increment ∧ earlyRelease.source ≠ lateRelease.source := by
  refine ⟨rfl, ?_⟩
  intro heq
  have hy : 0 = 2 := congrArg (fun q : History (repair false) => q.state.1.1 1) heq
  omega

theorem same_state_distinct_histories :
    earlyHistory.state = lateHistory.state ∧ earlyHistory ≠ lateHistory := by
  refine ⟨rfl, ?_⟩
  intro heq
  have hL : earlyLedger false = lateLedger := congrArg History.ledger heq
  exact loss_and_repair.2.2 (hL ▸ loss_and_repair.1)

theorem terminal_information_order :
    clock (repair false) earlyHistory.1 < clock (repair false) lateHistory.1 := by
  refine lt_of_le_of_ne ⟨le_rfl, ?_⟩ ?_
  · decide
  · intro heq
    exact same_state_distinct_histories.2
      (Subtype.ext (clock_injective _ heq))

private theorem repair_endpoint_terminal :
    (system (repair false)).Terminal (repairState false 1 2) := by
  intro e t hs
  have h := hs.1.1
  rcases e with ⟨i, k, hk⟩
  fin_cases i <;> simp [Enabled, repair, repairState,
    RankedDemand.Examples.imported] at h

theorem terminal_histories_incomparable :
    ¬(History.transition (repair false)).Reach earlyHistory lateHistory ∧
    ¬(History.transition (repair false)).Reach lateHistory earlyHistory := by
  have ht (q : History (repair false)) (hq : q.state = repairState false 1 2) :
      (History.transition (repair false)).Terminal q :=
    q.terminal_iff.mpr (hq ▸ repair_endpoint_terminal)
  have stop {q r : History (repair false)}
      (hterm : (History.transition (repair false)).Terminal q)
      (hr : (History.transition (repair false)).Reach q r) : q = r := by
    obtain ⟨w, hw⟩ := (LTS.reach_iff_path _).mp hr
    cases hw with
    | nil => rfl
    | cons hs _ => exact False.elim (hterm _ _ hs)
  exact ⟨fun hr => same_state_distinct_histories.2 (stop (ht _ rfl) hr),
    fun hr => same_state_distinct_histories.2 (stop (ht _ rfl) hr).symm⟩

/-- Both drivers are free; the worker guard selects the observation contract. -/
def drivers (guard : Box (fun _ : Fin 3 => 1) → Bool) : Context (fun _ : Fin 3 => 1) :=
  ⟨0, fun s => ⟨![1, 1, if guard s then 1 else s.1 2], by
    intro i
    fin_cases i <;> simp
    split <;> simp_all [s.2 2]⟩, ⟨![0, 0, 0], by decide⟩⟩

def bits (guard : Box (fun _ : Fin 3 => 1) → Bool) (a b x : Fin 2) : State (drivers guard) :=
  ⟨⟨![a.val, b.val, x.val], by
    intro i
    fin_cases i <;> simp <;> omega⟩, by
    intro i
    fin_cases i <;> simp [drivers]⟩

def bitIncrement (guard : Box (fun _ : Fin 3 => 1) → Bool) (i : Fin 3) :
    Increment (drivers guard) :=
  ⟨i, 1, by fin_cases i <;> simp [drivers]⟩

def freeGuard (_s : Box (fun _ : Fin 3 => 1)) : Bool := true
def lossGuard (s : Box (fun _ : Fin 3 => 1)) : Bool := decide (s.1 0 = 0 ∨ s.1 1 = 1)
def orGuard (s : Box (fun _ : Fin 3 => 1)) : Bool := decide (s.1 0 = 1 ∨ s.1 1 = 1)

theorem independent_diamond :
    SafeSquare (drivers freeGuard) (bits freeGuard 0 0 0)
      (bits freeGuard 1 0 0) (bits freeGuard 0 1 0) (bits freeGuard 1 1 0)
      (bitIncrement freeGuard 0) (bitIncrement freeGuard 1) := by
  dsimp [SafeSquare, system, Available]
  decide

theorem diamond_readings_incomparable :
    ¬clock (drivers freeGuard) (bits freeGuard 1 0 0, initialLedger (drivers freeGuard)) ≤
      clock (drivers freeGuard) (bits freeGuard 0 1 0, initialLedger (drivers freeGuard)) ∧
    ¬clock (drivers freeGuard) (bits freeGuard 0 1 0, initialLedger (drivers freeGuard)) ≤
      clock (drivers freeGuard) (bits freeGuard 1 0 0, initialLedger (drivers freeGuard)) := by
  decide

def afterDrivers (guard : Box (fun _ : Fin 3 => 1) → Bool) (reverse : Bool) :
    Option (State (drivers guard) × Ledger (drivers guard)) :=
  replay (drivers guard)
    (if reverse then [bitIncrement guard 1, bitIncrement guard 0]
      else [bitIncrement guard 0, bitIncrement guard 1]) (initial (drivers guard))

theorem diamond_paths_identified : afterDrivers freeGuard false = afterDrivers freeGuard true := by
  decide

theorem loss_square_separated :
    (afterDrivers lossGuard false).map Prod.fst = (afterDrivers lossGuard true).map Prod.fst ∧
    afterDrivers lossGuard false ≠ afterDrivers lossGuard true := by decide

theorem loss_square_unsafe :
    ¬SafeSquare (drivers lossGuard) (bits lossGuard 0 0 0)
      (bits lossGuard 1 0 0) (bits lossGuard 0 1 0) (bits lossGuard 1 1 0)
      (bitIncrement lossGuard 0) (bitIncrement lossGuard 1) := by
  dsimp [SafeSquare, system, Available]
  decide

/-- First-offer attribution distinguishes this square without any inhibition. -/
theorem coexisting_or_separated :
    (afterDrivers orGuard false).map Prod.fst = (afterDrivers orGuard true).map Prod.fst ∧
    afterDrivers orGuard false ≠ afterDrivers orGuard true ∧
    (afterDrivers orGuard false).map Prod.snd = some
      (initialLedger (drivers orGuard) ∪ {.offer (bitIncrement orGuard 2) (some (bitIncrement orGuard 0))}) ∧
    (afterDrivers orGuard true).map Prod.snd = some
      (initialLedger (drivers orGuard) ∪ {.offer (bitIncrement orGuard 2) (some (bitIncrement orGuard 1))}) := by
  decide

def choiceUpdate {S : Type*} (q : Finset (Fin 3)) (_s : S) (a : Fin 3) (_t : S) :
    Finset (Fin 3) := insert a q

def delayedChoice : Formula (Fin 3) := .dia 0 (.and (.dia 1 .tt) (.dia 2 .tt))

/-- The nondeterministic same-label test uses the existing spine fixture. -/
theorem delayed_choice_preserved :
    Sat (Counter.branchLate.withMonitor choiceUpdate) (0, ∅) delayedChoice ∧
    ¬Sat (Counter.branchEarly.withMonitor choiceUpdate) (0, ∅) delayedChoice := by
  rw [LTS.withMonitor_sat_iff, LTS.withMonitor_sat_iff]
  simp [delayedChoice, Sat]

theorem early_choice_not_a_cover :
    ¬∃ R : (Fin 5 × Finset (Fin 3)) → (Fin 4 × Finset (Fin 3)) → Prop,
      R (0, ∅) (0, ∅) ∧ Bisimulation
        (Counter.branchEarly.withMonitor choiceUpdate)
        (Counter.branchLate.withMonitor choiceUpdate) R := by
  rintro ⟨R, hroot, hR⟩
  exact delayed_choice_preserved.2 ((hR.sat_iff hroot delayedChoice).mpr delayed_choice_preserved.1)

def saturated : Context ![0, 2] :=
  ⟨0, id, ⟨![0, 2], by decide⟩⟩

theorem saturated_no_opportunities : available saturated (seed saturated) = ∅ := by decide

theorem saturated_no_commitments : committed saturated (seed saturated) = ∅ := by decide

def empty : Context (fun _ : Fin 0 => 0) :=
  ⟨0, id, ⟨fun _ => 0, fun _ => le_rfl⟩⟩

theorem empty_terminal : (system empty).Terminal (seed empty) := by
  intro e _ _
  exact Fin.elim0 e.coordinate

theorem empty_replay : replay empty [] (initial empty) = some (initial empty) := rfl

end MinervaOrder.OccurrenceHistory.Examples

/-- info: 'MinervaOrder.OccurrenceHistory.Examples.driver_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Examples.driver_identity

/-- info: 'MinervaOrder.OccurrenceHistory.Examples.repaired_early' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Examples.repaired_early

/-- info: 'MinervaOrder.OccurrenceHistory.Examples.repaired_late' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Examples.repaired_late

/-- info: 'MinervaOrder.OccurrenceHistory.Examples.repaired_rejects_middle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Examples.repaired_rejects_middle

/-- info: 'MinervaOrder.OccurrenceHistory.Examples.eager_three_orders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Examples.eager_three_orders

/-- info: 'MinervaOrder.OccurrenceHistory.Examples.loss_and_repair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Examples.loss_and_repair

/-- info: 'MinervaOrder.OccurrenceHistory.Examples.same_increment_distinct_realizations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Examples.same_increment_distinct_realizations

/-- info: 'MinervaOrder.OccurrenceHistory.Examples.same_state_distinct_histories' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Examples.same_state_distinct_histories

/-- info: 'MinervaOrder.OccurrenceHistory.Examples.terminal_information_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Examples.terminal_information_order

/-- info: 'MinervaOrder.OccurrenceHistory.Examples.terminal_histories_incomparable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Examples.terminal_histories_incomparable

/-- info: 'MinervaOrder.OccurrenceHistory.Examples.independent_diamond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Examples.independent_diamond

/-- info: 'MinervaOrder.OccurrenceHistory.Examples.diamond_readings_incomparable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Examples.diamond_readings_incomparable

/-- info: 'MinervaOrder.OccurrenceHistory.Examples.diamond_paths_identified' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Examples.diamond_paths_identified

/-- info: 'MinervaOrder.OccurrenceHistory.Examples.loss_square_separated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Examples.loss_square_separated

/-- info: 'MinervaOrder.OccurrenceHistory.Examples.loss_square_unsafe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Examples.loss_square_unsafe

/-- info: 'MinervaOrder.OccurrenceHistory.Examples.coexisting_or_separated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Examples.coexisting_or_separated

/-- info: 'MinervaOrder.OccurrenceHistory.Examples.delayed_choice_preserved' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Examples.delayed_choice_preserved

/-- info: 'MinervaOrder.OccurrenceHistory.Examples.early_choice_not_a_cover' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Examples.early_choice_not_a_cover

/-- info: 'MinervaOrder.OccurrenceHistory.Examples.saturated_no_opportunities' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Examples.saturated_no_opportunities

/-- info: 'MinervaOrder.OccurrenceHistory.Examples.saturated_no_commitments' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Examples.saturated_no_commitments

/-- info: 'MinervaOrder.OccurrenceHistory.Examples.empty_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Examples.empty_terminal

/-- info: 'MinervaOrder.OccurrenceHistory.Examples.empty_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Examples.empty_replay
