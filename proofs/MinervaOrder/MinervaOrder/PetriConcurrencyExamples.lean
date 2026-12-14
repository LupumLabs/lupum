import MinervaOrder.PetriConcurrency
import MinervaOrder.PetriOr

/-!
# Persistence is neither a graph diamond nor history equality

A shared self-loop token preserves every word but prevents joint reservation.
The existing OR net has the converse separator: its independent inputs survive
each other while the first offer of the gate records their order.
-/

namespace MinervaOrder.PetriNet.ConcurrencyExamples

open Spine

def independent : Net Unit Bool where
  pre _ _ := 0
  post _ _ := 0
  initial _ := 0

def serialized : Net Unit Bool where
  pre _ _ := 1
  post _ _ := 1
  initial _ := 1

theorem same_reachable_graph :
    Bisimulation (system independent) (system serialized)
      (fun m n => m = independent.initial ∧ n = serialized.initial) := by
  constructor
  · rintro m n ⟨rfl, rfl⟩ a m' ⟨enabled, rfl⟩
    exact ⟨serialized.initial, ⟨by intro p; exact Nat.le_refl _, rfl⟩, rfl, rfl⟩
  · rintro n m ⟨rfl, rfl⟩ a n' ⟨enabled, rfl⟩
    exact ⟨independent.initial, ⟨by intro p; exact Nat.le_refl _, rfl⟩, rfl, rfl⟩

theorem independent_joint : JointlyEnabled independent independent.initial false true := by
  change ∀ p, independent.pre p false + independent.pre p true ≤ independent.initial p
  decide

theorem shared_token_not_joint : ¬JointlyEnabled serialized serialized.initial false true := by
  change ¬∀ p, serialized.pre p false + serialized.pre p true ≤ serialized.initial p
  decide

theorem shared_token_diamond :
    Runs serialized serialized.initial [false, true] serialized.initial ∧
      Runs serialized serialized.initial [true, false] serialized.initial := by
  constructor <;> exact .cons _ (by intro p; exact Nat.le_refl _)
    (.cons _ (by intro p; exact Nat.le_refl _) (.nil _))

theorem different_persistence :
    (∃ r, (successors independent).after
      ⟨true, by intro p; exact Nat.le_refl _⟩
      ⟨false, by intro p; exact Nat.le_refl _⟩ r) ∧
    ¬∃ r, (successors serialized).after
      ⟨true, by intro p; exact Nat.le_refl _⟩
      ⟨false, by intro p; exact Nat.le_refl _⟩ r := by
  constructor
  · apply (successor_exists_iff independent independent.initial _ _).mpr
    exact ⟨by decide, independent_joint⟩
  · intro h
    exact shared_token_not_joint
      ((successor_exists_iff serialized serialized.initial _ _).mp h).2

def twoTokens : Net Unit (Fin 3) where
  pre _ _ := 1
  post _ _ := 0
  initial _ := 2

theorem pairwise_is_not_a_step :
    (∀ a b, JointlyEnabled twoTokens twoTokens.initial a b) ∧
      ¬StepEnabled twoTokens twoTokens.initial [0, 1, 2] := by
  constructor
  · intro a b p
    exact Nat.le_refl _
  · intro h
    have hp := h ()
    change 3 ≤ 2 at hp
    omega

theorem multiplicity_is_reserved :
    StepEnabled twoTokens twoTokens.initial [0, 0] ∧
      ¬StepEnabled twoTokens twoTokens.initial [0, 0, 0] := by
  constructor
  · intro p
    exact Nat.le_refl _
  · intro h
    have hp := h ()
    change 3 ≤ 2 at hp
    omega

abbrev orNet := PetriOr.net Bool

theorem inputs_joint : JointlyEnabled orNet orNet.initial (some false) (some true) := by
  change ∀ p, orNet.pre p (some false) + orNet.pre p (some true) ≤ orNet.initial p
  decide

def firstInput : Firing orNet orNet.initial := ⟨some false, inputs_joint.left⟩
def secondInput : Firing orNet orNet.initial := ⟨some true, inputs_joint.right⟩

def afterFirst := fire orNet orNet.initial firstInput.1 firstInput.2
def afterSecond := fire orNet orNet.initial secondInput.1 secondInput.2

def secondResidual : Firing orNet afterFirst :=
  ⟨some true, inputs_joint.after_left firstInput.2⟩

def firstResidual : Firing orNet afterSecond :=
  ⟨some false, inputs_joint.symm.after_left secondInput.2⟩

#guard_msgs (drop info) in
#check_failure (firstInput : Firing orNet afterFirst)
#guard_msgs (drop info) in
#check_failure ((successors orNet).after secondInput firstInput secondInput)

def joined := fire orNet afterFirst secondResidual.1 secondResidual.2

theorem inputs_commute :
    joined = fire orNet afterSecond firstResidual.1 firstResidual.2 := inputs_joint.diamond

/-- Projection to the gate's Offer facts, retaining each enabling boundary. -/
def gateOffers (ledger : Finset (Option Bool)) (m : Option (Option Bool) → ℕ)
    (a : Option Bool) (m' : Option (Option Bool) → ℕ) : Finset (Option Bool) :=
  letI : Decidable (Enabled orNet m none) :=
    inferInstanceAs (Decidable (∀ p, orNet.pre p none ≤ m p))
  letI : Decidable (Enabled orNet m' none) :=
    inferInstanceAs (Decidable (∀ p, orNet.pre p none ≤ m' p))
  if ¬Enabled orNet m none ∧ Enabled orNet m' none then insert a ledger else ledger

def offersFirst := gateOffers (gateOffers ∅ orNet.initial firstInput.1 afterFirst)
  afterFirst secondResidual.1 joined

def offersSecond := gateOffers (gateOffers ∅ orNet.initial secondInput.1 afterSecond)
  afterSecond firstResidual.1 (fire orNet afterSecond firstResidual.1 firstResidual.2)

theorem first_offers_differ :
    offersFirst = {some false} ∧ offersSecond = {some true} ∧ offersFirst ≠ offersSecond := by
  decide

theorem observed_inputs_survive :
    ((successors orNet).withMonitor
      (fun m ledger e => gateOffers ledger m e.1 (fire orNet m e.1 e.2))).after
      (s := (orNet.initial, ∅)) secondInput firstInput secondResidual := by
  exact ⟨by decide, inputs_joint, rfl⟩

theorem first_observed_path :
    ((system orNet).withMonitor gateOffers).Path [some false, some true]
      (orNet.initial, ∅) (joined, offersFirst) := by
  exact .cons (q := (afterFirst, gateOffers ∅ orNet.initial firstInput.1 afterFirst))
    ⟨⟨firstInput.2, rfl⟩, rfl⟩
    (.cons (q := (joined, offersFirst)) ⟨⟨secondResidual.2, rfl⟩, rfl⟩ (.nil _))

theorem second_observed_path :
    ((system orNet).withMonitor gateOffers).Path [some true, some false]
      (orNet.initial, ∅) (joined, offersSecond) := by
  rw [inputs_commute]
  exact .cons (q := (afterSecond, gateOffers ∅ orNet.initial secondInput.1 afterSecond))
    ⟨⟨secondInput.2, rfl⟩, rfl⟩
    (.cons (q := (fire orNet afterSecond firstResidual.1 firstResidual.2, offersSecond))
      ⟨⟨firstResidual.2, rfl⟩, rfl⟩ (.nil _))

def sameLabel : OccurrenceSystem Unit Unit where
  Step _ := Bool
  target _ := ()
  label _ := ()

theorem label_erasure_loses_occurrence :
    sameLabel.label (s := ()) false = sameLabel.label (s := ()) true ∧
      sameLabel.target (s := ()) false = sameLabel.target (s := ()) true ∧
      (sameLabel.withMonitor (fun _ (_ : Bool) e => e)).target (s := ((), false)) false ≠
        (sameLabel.withMonitor (fun _ (_ : Bool) e => e)).target (s := ((), false)) true := by
  decide

end MinervaOrder.PetriNet.ConcurrencyExamples

/-- info: 'MinervaOrder.PetriNet.ConcurrencyExamples.same_reachable_graph' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.ConcurrencyExamples.same_reachable_graph

/-- info: 'MinervaOrder.PetriNet.ConcurrencyExamples.independent_joint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.ConcurrencyExamples.independent_joint

/-- info: 'MinervaOrder.PetriNet.ConcurrencyExamples.shared_token_not_joint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.ConcurrencyExamples.shared_token_not_joint

/-- info: 'MinervaOrder.PetriNet.ConcurrencyExamples.shared_token_diamond' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.ConcurrencyExamples.shared_token_diamond

/-- info: 'MinervaOrder.PetriNet.ConcurrencyExamples.different_persistence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.ConcurrencyExamples.different_persistence

/-- info: 'MinervaOrder.PetriNet.ConcurrencyExamples.pairwise_is_not_a_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.ConcurrencyExamples.pairwise_is_not_a_step

/-- info: 'MinervaOrder.PetriNet.ConcurrencyExamples.multiplicity_is_reserved' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.ConcurrencyExamples.multiplicity_is_reserved

/-- info: 'MinervaOrder.PetriNet.ConcurrencyExamples.inputs_joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.ConcurrencyExamples.inputs_joint

/-- info: 'MinervaOrder.PetriNet.ConcurrencyExamples.inputs_commute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.ConcurrencyExamples.inputs_commute

/-- info: 'MinervaOrder.PetriNet.ConcurrencyExamples.first_offers_differ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.ConcurrencyExamples.first_offers_differ

/-- info: 'MinervaOrder.PetriNet.ConcurrencyExamples.observed_inputs_survive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.ConcurrencyExamples.observed_inputs_survive

/-- info: 'MinervaOrder.PetriNet.ConcurrencyExamples.first_observed_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.ConcurrencyExamples.first_observed_path

/-- info: 'MinervaOrder.PetriNet.ConcurrencyExamples.second_observed_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.ConcurrencyExamples.second_observed_path

/-- info: 'MinervaOrder.PetriNet.ConcurrencyExamples.label_erasure_loses_occurrence' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.ConcurrencyExamples.label_erasure_loses_occurrence
