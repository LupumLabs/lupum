import MinervaOrder.ThresholdBlocks
import MinervaOrder.ThresholdExamples

/-!
# Confluence evidence regressions

Exercise both certificate polarities, exact interior seeds, malformed block
counts, insufficient normalization fuel, and binary heights without expansion.
-/

namespace MinervaOrder.Threshold.CertificateExamples

open MinervaOrder.SignedEnvelope MinervaOrder.FairClosure
open MinervaOrder.Threshold.Examples

theorem race_label_rejected : race.checkCanonical [0, 1] = false := by decide

def positive : Program ![3, 1] where
  guard := ![.const true, .threshold 0 2]

theorem positive_label_accepted : positive.checkCanonical [0, 1] = true := by decide

theorem positive_all_confluent (s : Box ![3, 1]) : ConfluentFrom positive.net s :=
  (positive.checkCanonical_iff (by intro i; fin_cases i <;> simp)).mp positive_label_accepted s

theorem race_search :
    race.searchQuotient [race.project seed] [0, 1] =
      some (race.project seed, ⟨[0, 1], [1]⟩) := by decide

def quotientFork : NormalForm.ForkWords (Fin 2) := ⟨[0, 1], [1]⟩

theorem quotient_fork_checked :
    quotientFork.check (unit race.quotient.net) (race.project interior) = true := by decide

theorem interior_lift_counts :
    race.liftBlockFork interior quotientFork = ⟨[⟨0, 2⟩, ⟨1, 1⟩], [⟨1, 1⟩]⟩ := by decide

theorem interior_fork_checked :
    race.checkBlockFork interior (race.liftBlockFork interior quotientFork) = true :=
  race.check_liftBlockFork interior quotientFork quotient_fork_checked

theorem interior_fork_endpoints :
    race.runBlocks [⟨0, 2⟩, ⟨1, 1⟩] interior = some finalCap ∧
      race.runBlocks [⟨1, 1⟩] interior = some late := by decide

theorem zero_count_rejected : race.applyBlock interior ⟨0, 0⟩ = none := by decide

theorem wrong_count_rejected : race.applyBlock interior ⟨0, 1⟩ = none := by decide

theorem beyond_cap_rejected : race.applyBlock interior ⟨0, 4⟩ = none := by decide

theorem disabled_action_rejected : race.applyBlock late ⟨0, 2⟩ = none := by decide

theorem wrong_seed_rejected :
    race.checkBlockFork seed (race.liftBlockFork interior quotientFork) = false := by decide

theorem nonterminal_endpoint_rejected :
    race.checkBlockFork interior ⟨[⟨0, 2⟩], [⟨1, 1⟩]⟩ = false := by decide

theorem equal_endpoints_rejected :
    race.checkBlockFork interior ⟨[⟨1, 1⟩], [⟨1, 1⟩]⟩ = false := by decide

theorem insufficient_fuel_rejected :
    (NormalForm.forkAt (unit race.quotient.net) [0, 1] 0 (race.project seed) 0).check
      (unit race.quotient.net) (race.project seed) = false := by decide

/-- Search bounds concern cuts; the checker never expands this numeric height. -/
def hugeRace : Program ![18446744073709551615, 1] where
  guard := ![.neg (.threshold 1 1), .const true]

def hugeSeed : Box ![18446744073709551615, 1] := ⟨![0, 0], by decide⟩

theorem huge_fork_checked :
    hugeRace.checkBlockFork hugeSeed
      ⟨[⟨0, 18446744073709551615⟩, ⟨1, 1⟩], [⟨1, 1⟩]⟩ = true := by decide

theorem huge_label_rejected : hugeRace.checkCanonical [0, 1] = false := by decide

theorem zero_height_label : zero.checkCanonical [0] = true := by decide

theorem empty_action_label : empty.checkCanonical [] = true := by decide

theorem empty_carrier_search :
    NormalForm.search (fun _ : Unit => (id : Empty → Empty)) [] [()] 0 = none := rfl

end MinervaOrder.Threshold.CertificateExamples

/-- info: 'MinervaOrder.Threshold.CertificateExamples.race_label_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.CertificateExamples.race_label_rejected

/-- info: 'MinervaOrder.Threshold.CertificateExamples.positive_label_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.CertificateExamples.positive_label_accepted

/-- info: 'MinervaOrder.Threshold.CertificateExamples.positive_all_confluent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.CertificateExamples.positive_all_confluent

/-- info: 'MinervaOrder.Threshold.CertificateExamples.race_search' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.CertificateExamples.race_search

/-- info: 'MinervaOrder.Threshold.CertificateExamples.quotient_fork_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.CertificateExamples.quotient_fork_checked

/-- info: 'MinervaOrder.Threshold.CertificateExamples.interior_lift_counts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.CertificateExamples.interior_lift_counts

/-- info: 'MinervaOrder.Threshold.CertificateExamples.interior_fork_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.CertificateExamples.interior_fork_checked

/-- info: 'MinervaOrder.Threshold.CertificateExamples.interior_fork_endpoints' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.CertificateExamples.interior_fork_endpoints

/-- info: 'MinervaOrder.Threshold.CertificateExamples.zero_count_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.CertificateExamples.zero_count_rejected

/-- info: 'MinervaOrder.Threshold.CertificateExamples.wrong_count_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.CertificateExamples.wrong_count_rejected

/-- info: 'MinervaOrder.Threshold.CertificateExamples.beyond_cap_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.CertificateExamples.beyond_cap_rejected

/-- info: 'MinervaOrder.Threshold.CertificateExamples.disabled_action_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.CertificateExamples.disabled_action_rejected

/-- info: 'MinervaOrder.Threshold.CertificateExamples.wrong_seed_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.CertificateExamples.wrong_seed_rejected

/-- info: 'MinervaOrder.Threshold.CertificateExamples.nonterminal_endpoint_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.CertificateExamples.nonterminal_endpoint_rejected

/-- info: 'MinervaOrder.Threshold.CertificateExamples.equal_endpoints_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.CertificateExamples.equal_endpoints_rejected

/-- info: 'MinervaOrder.Threshold.CertificateExamples.insufficient_fuel_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.CertificateExamples.insufficient_fuel_rejected

/-- info: 'MinervaOrder.Threshold.CertificateExamples.huge_fork_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.CertificateExamples.huge_fork_checked

/-- info: 'MinervaOrder.Threshold.CertificateExamples.huge_label_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.CertificateExamples.huge_label_rejected

/-- info: 'MinervaOrder.Threshold.CertificateExamples.zero_height_label' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.CertificateExamples.zero_height_label

/-- info: 'MinervaOrder.Threshold.CertificateExamples.empty_action_label' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.CertificateExamples.empty_action_label

/-- info: 'MinervaOrder.Threshold.CertificateExamples.empty_carrier_search' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.CertificateExamples.empty_carrier_search
