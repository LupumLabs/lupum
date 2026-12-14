import MinervaOrder.CommunicationCSLLedger

/-!
# Separated and restoring communication lifetimes

The fixtures distinguish channel-local separation, atomic replacement, final
support loss, and restoration. All observations use the operational replay.
-/

namespace MinervaOrder.CommunicationHistory.LifetimeExamples

namespace Mixed

inductive Boundary
  | a | b | x | y | z
  deriving DecidableEq, Fintype

open Boundary

def assembly : Configuration Bool Bool Boundary Unit where
  outputSubject _ := ()
  inputSubject _ := ()
  outputBirth _ := some a
  inputBirth _ := some b
  selected
    | x => some (false, false)
    | y => some (true, true)
    | _ => none
  prerequisites _ := ∅
  complementary := by decide
  output_once := by decide
  input_once := by decide

def execution : CompleteRun assembly where
  word := [a, b, x, z, y]
  support := by decide
  legal := by decide

theorem separated : assembly.CSL := by
  intro e f same birth born death consumed
  apply Relation.TransGen.single
  revert e f birth death
  decide

theorem exact_lifetimes :
    execution.birthTime (.inl false) = 1 ∧ execution.birthTime (.inr true) = 2 ∧
    execution.deathTime (.inl false) = 3 ∧ execution.deathTime (.inr true) = 5 ∧
    execution.siteBirthTime (.inr true) (by decide) = 2 ∧
    execution.siteDeathTime (.inr true) (by decide) = 5 ∧
    .lost (.pair false true) x ∈ assembly.delta (execution.done 2) x := by decide

theorem complete_ledger : execution.ledger =
    {.offer (.pair false false) (some b), .offer (.pair false true) (some b),
      .offer (.pair true false) (some b), .offer (.pair true true) (some b),
      .offer (.site (.inl false)) (some b), .offer (.site (.inl true)) (some b),
      .offer (.site (.inr false)) (some b), .offer (.site (.inr true)) (some b),
      .lost (.pair false true) x, .lost (.pair true false) x} := by
  symm
  apply (execution.ledger_eq_iff_extremalFacts separated _).mpr
  intro fact
  cases fact with
  | offer u stamp => cases u <;> revert stamp <;> decide +revert
  | lost u boundary => cases u <;> revert boundary <;> decide +revert

end Mixed

namespace Draining

def assembly : Configuration Bool (Option Bool) (Fin 3) Unit where
  outputSubject _ := ()
  inputSubject _ := ()
  outputBirth _ := none
  inputBirth _ := none
  selected b := if b = 0 then some (false, some false)
    else if b = 1 then some (true, some true) else none
  prerequisites _ := ∅
  complementary := by decide
  output_once := by decide
  input_once := by decide

def execution : CompleteRun assembly where
  word := [0, 2, 1]
  support := by decide
  legal := by decide

theorem separated : assembly.CSL := by
  intro e f same birth born
  cases e <;> simp [Configuration.endpointBirth, assembly] at born

theorem persistent_site_last_loss :
    execution.birthTime (.inr none) = 0 ∧ execution.deathTime (.inr none) = ⊤ ∧
    execution.siteDeathTime (.inr none) (by decide) = 3 ∧
    assembly.Available (execution.done 2) (.site (.inr none)) ∧
    ¬assembly.Available (execution.done 3) (.site (.inr none)) ∧
    .lost (.site (.inr none)) 1 ∈ assembly.delta (execution.done 2) 1 := by decide

theorem losses_exact : ∀ u b, .lost u b ∈ execution.ledger ↔
    (b = 0 ∧ (u = .pair false (some true) ∨ u = .pair true (some false) ∨
      u = .pair false none)) ∨
    (b = 1 ∧ (u = .pair true none ∨ u = .site (.inr none))) := by decide

end Draining

namespace CrossChannel

def assembly : Configuration Bool Bool (Fin 3) Bool where
  outputSubject o := o
  inputSubject i := i
  outputBirth o := if o then some 1 else none
  inputBirth i := if i then some 1 else none
  selected b := if b = 0 then some (false, false)
    else if b = 2 then some (true, true) else none
  prerequisites _ := ∅
  complementary := by decide
  output_once := by decide
  input_once := by decide

def execution : CompleteRun assembly where
  word := [0, 1, 2]
  support := by decide
  legal := by decide

theorem separated_without_global_barrier :
    assembly.CSL ∧ execution.deathTime (.inl false) < execution.birthTime (.inl true) := by
  constructor
  · intro e f same birth born death consumed
    apply Relation.TransGen.single
    revert e f birth death
    decide
  · decide

end CrossChannel

namespace Restoration

def assembly : Configuration Bool Bool Bool Unit where
  outputSubject _ := ()
  inputSubject _ := ()
  outputBirth o := if o then some true else none
  inputBirth _ := none
  selected b := if b then none else some (false, false)
  prerequisites b := if b then {false} else ∅
  complementary := by decide
  output_once := by decide
  input_once := by decide

def execution : CompleteRun assembly where
  word := [false, true]
  support := by decide
  legal := by decide

theorem site_returns :
    assembly.Available (execution.done 0) (.site (.inr true)) ∧
    ¬assembly.Available (execution.done 1) (.site (.inr true)) ∧
    assembly.Available (execution.done 2) (.site (.inr true)) ∧
    .lost (.site (.inr true)) false ∈ assembly.delta (execution.done 0) false ∧
    .offer (.site (.inr true)) (some true) ∈ assembly.delta (execution.done 1) true := by decide

theorem repeated_offers_accumulate :
    .offer (.site (.inr true)) none ∈ execution.ledger ∧
    .lost (.site (.inr true)) false ∈ execution.ledger ∧
    .offer (.site (.inr true)) (some true) ∈ execution.ledger := by decide

theorem not_separated : ¬assembly.CSL := by
  intro separated
  have impossible := execution.before
    (separated (.inl true) (.inl false) rfl true rfl false (by decide))
  simp [execution] at impossible

end Restoration

namespace Replacement

def assembly : Configuration Bool Bool Unit Unit where
  outputSubject _ := ()
  inputSubject _ := ()
  outputBirth o := if o then some () else none
  inputBirth _ := none
  selected _ := some (false, false)
  prerequisites _ := ∅
  complementary := by decide
  output_once := by decide
  input_once := by decide

def execution : CompleteRun assembly where
  word := [()]
  support := by decide
  legal := by decide

theorem available_across_replacement :
    assembly.Available (execution.done 0) (.site (.inr true)) ∧
    assembly.Available (execution.done 1) (.site (.inr true)) := by decide

theorem not_separated : ¬assembly.CSL := by
  intro separated
  have impossible := execution.before
    (separated (.inl true) (.inl false) rfl () rfl () (by decide))
  exact Nat.lt_irrefl _ impossible

end Replacement

namespace UnsupportedSite

def assembly : Configuration Empty Unit Unit Unit where
  outputSubject := Empty.elim
  inputSubject _ := ()
  outputBirth := Empty.elim
  inputBirth _ := none
  selected _ := none
  prerequisites _ := ∅
  complementary := by decide
  output_once := by decide
  input_once := by decide

def execution : CompleteRun assembly where
  word := [()]
  support := by decide
  legal := by decide

theorem no_partner_facts :
    assembly.partners (.inr ()) = ∅ ∧
    assembly.replay [()] assembly.initial = some ({()}, ∅) ∧
    assembly.activeEndpoint (execution.done 4) (.inr ()) ∧
    ¬assembly.Available (execution.done 4) (.site (.inr ())) := by decide

theorem no_exact_facts : execution.ledger = ∅ := by decide

end UnsupportedSite

end MinervaOrder.CommunicationHistory.LifetimeExamples

/-- info: 'MinervaOrder.CommunicationHistory.LifetimeExamples.Mixed.separated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.LifetimeExamples.Mixed.separated

/-- info: 'MinervaOrder.CommunicationHistory.LifetimeExamples.Mixed.exact_lifetimes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.LifetimeExamples.Mixed.exact_lifetimes

/-- info: 'MinervaOrder.CommunicationHistory.LifetimeExamples.Draining.separated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.LifetimeExamples.Draining.separated

/-- info: 'MinervaOrder.CommunicationHistory.LifetimeExamples.Draining.persistent_site_last_loss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.LifetimeExamples.Draining.persistent_site_last_loss

/-- info: 'MinervaOrder.CommunicationHistory.LifetimeExamples.CrossChannel.separated_without_global_barrier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.LifetimeExamples.CrossChannel.separated_without_global_barrier

/-- info: 'MinervaOrder.CommunicationHistory.LifetimeExamples.Restoration.site_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.LifetimeExamples.Restoration.site_returns

/-- info: 'MinervaOrder.CommunicationHistory.LifetimeExamples.Restoration.not_separated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.LifetimeExamples.Restoration.not_separated

/-- info: 'MinervaOrder.CommunicationHistory.LifetimeExamples.Replacement.available_across_replacement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.LifetimeExamples.Replacement.available_across_replacement

/-- info: 'MinervaOrder.CommunicationHistory.LifetimeExamples.Replacement.not_separated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.LifetimeExamples.Replacement.not_separated

/-- info: 'MinervaOrder.CommunicationHistory.LifetimeExamples.UnsupportedSite.no_partner_facts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.LifetimeExamples.UnsupportedSite.no_partner_facts

/-- info: 'MinervaOrder.CommunicationHistory.LifetimeExamples.Mixed.complete_ledger' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.LifetimeExamples.Mixed.complete_ledger

/-- info: 'MinervaOrder.CommunicationHistory.LifetimeExamples.Draining.losses_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.LifetimeExamples.Draining.losses_exact

/-- info: 'MinervaOrder.CommunicationHistory.LifetimeExamples.Restoration.repeated_offers_accumulate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.LifetimeExamples.Restoration.repeated_offers_accumulate

/-- info: 'MinervaOrder.CommunicationHistory.LifetimeExamples.UnsupportedSite.no_exact_facts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.LifetimeExamples.UnsupportedSite.no_exact_facts
