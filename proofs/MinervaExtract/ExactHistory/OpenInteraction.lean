import ExactHistory.CausalityExamples
import MinervaOrder.OpenInteractionExamples

/-!
The checked diagonal matching embeds into an independently composed open race.
Its event addresses select two of four physical partner occurrences.
-/

namespace ExactHistory.Physical.Examples.Open

open MinervaOrder
open OpenInteraction.Examples

abbrev Event := Fin (space tables).events.val

local instance : NeZero (space tables).events.val := ⟨by decide⟩

def state (done : Finset Event) : (Bool × Bool) × (Option Nat × Option Nat) :=
  ((decide (0 ∈ done), decide (1 ∈ done)),
    (if 0 ∈ done then some 7 else none, if 1 ∈ done then some 9 else none))

def occurrence {done : Finset Event} (b : model.occurrences.Step done) :
    Race.system.physical.Step (state done) :=
  if zero : b.val = 0 then
    .leftRight ⟨.inl ⟨(), by simp [state, ← zero, b.property.1]⟩,
      .inl ⟨(), by simp [state, ← zero, b.property.1]⟩, rfl, trivial⟩
  else
    have one : b.val = 1 := by
      apply Fin.ext
      change b.val.val = 1
      have bound : b.val.val < 2 := b.val.isLt
      have nonzero : b.val.val ≠ 0 := fun same => zero (Fin.ext same)
      omega
    .leftRight ⟨.inr ⟨(), by simp [state, ← one, b.property.1]⟩,
      .inr ⟨(), by simp [state, ← one, b.property.1]⟩, rfl, trivial⟩

theorem initial_state : state ∅ = Race.initial := rfl

theorem state_injective : Function.Injective state := by
  intro done other same
  have first : (0 : Event) ∈ done ↔ 0 ∈ other := by
    simpa [state] using congrArg (fun s => s.1.1) same
  have second : (1 : Event) ∈ done ↔ 1 ∈ other := by
    simpa [state] using congrArg (fun s => s.1.2) same
  ext b
  fin_cases b <;> assumption

theorem target {done : Finset Event} (b : model.occurrences.Step done) :
    Race.system.physical.target (occurrence b) = state (model.occurrences.target b) := by
  rcases b with ⟨b, enabled⟩
  have size : (space tables).events.val = 2 := rfl
  fin_cases b <;> simp [occurrence, CommunicationHistory.Configuration.occurrences, state,
    Race.system, Race.outputs, Race.inputs, OpenInteraction.System.parallel, sender, receiver,
    Fin.ext_iff, size]

theorem label {done : Finset Event} (b : model.occurrences.Step done) :
    Race.system.physical.label (occurrence b) = (b.val.val, b.val.val) := by
  rcases b with ⟨b, enabled⟩
  fin_cases b <;> rfl

theorem occurrence_injective (done : Finset Event) :
    Function.Injective (@occurrence done) := by
  intro b c same
  apply Subtype.ext
  apply Fin.ext
  have labels := congrArg Race.system.physical.label same
  rw [label, label] at labels
  exact congrArg Prod.fst labels

theorem chosen_partners (b : model.occurrences.Step ∅) :
    occurrence b = Race.occurrence (decide (b.val = 1), decide (b.val = 1)) := by
  rcases b with ⟨b, enabled⟩
  fin_cases b <;> rfl

theorem competing_partner_outside_selection :
    ¬∃ b : model.occurrences.Step ∅, occurrence b = Race.occurrence (false, true) := by
  rintro ⟨b, same⟩
  rw [chosen_partners] at same
  have both := Race.occurrence_injective same
  have incompatible := (congrArg Prod.fst both).symm.trans (congrArg Prod.snd both)
  exact Bool.noConfusion incompatible

end ExactHistory.Physical.Examples.Open

/-- info: 'ExactHistory.Physical.Examples.Open.occurrence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Physical.Examples.Open.occurrence

/-- info: 'ExactHistory.Physical.Examples.Open.initial_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Physical.Examples.Open.initial_state

/-- info: 'ExactHistory.Physical.Examples.Open.state_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Physical.Examples.Open.state_injective

/-- info: 'ExactHistory.Physical.Examples.Open.target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Physical.Examples.Open.target

/-- info: 'ExactHistory.Physical.Examples.Open.label' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Physical.Examples.Open.label

/-- info: 'ExactHistory.Physical.Examples.Open.occurrence_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Physical.Examples.Open.occurrence_injective

/-- info: 'ExactHistory.Physical.Examples.Open.chosen_partners' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Physical.Examples.Open.chosen_partners

/-- info: 'ExactHistory.Physical.Examples.Open.competing_partner_outside_selection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Physical.Examples.Open.competing_partner_outside_selection
