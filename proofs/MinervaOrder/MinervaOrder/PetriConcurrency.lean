import MinervaOrder.PetriSacrum
import MinervaOrder.PetriSteps
import MinervaOrder.SpineOccurrences

/-!
# Resource-enabled steps and their survivors

Joint enabling reserves both pre-demands before either firing. A self-loop's
returned tokens cannot discharge the other transition's reservation. This is
a collective-token step relation, not an individual-token unfolding.
-/

namespace MinervaOrder.PetriNet

variable {P A : Type*}

abbrev Firing (N : Net P A) (m : P → ℕ) := {a : A // Enabled N m a}

def occurrences (N : Net P A) : Spine.OccurrenceSystem (P → ℕ) A where
  Step := Firing N
  target e := fire N _ e.1 e.2
  label e := e.1

theorem occurrences_system (N : Net P A) : (occurrences N).system = system N := by
  apply congrArg Spine.LTS.mk
  funext m a m'
  apply propext
  constructor
  · rintro ⟨⟨b, enabled⟩, rfl, ht⟩
    exact ⟨enabled, ht.symm⟩
  · rintro ⟨enabled, rfl⟩
    exact ⟨⟨a, enabled⟩, rfl, rfl⟩

/-- Distinct transition kinds reserve their demands from the same marking. -/
def successors (N : Net P A) : (occurrences N).Successors where
  after := fun {m} pending executed residual =>
    pending.1 ≠ executed.1 ∧ JointlyEnabled N m executed.1 pending.1 ∧
      residual.1 = pending.1

theorem successor_exists_iff (N : Net P A) (m : P → ℕ) (pending executed : Firing N m) :
    (∃ residual, (successors N).after pending executed residual) ↔
      pending.1 ≠ executed.1 ∧ JointlyEnabled N m executed.1 pending.1 := by
  constructor
  · rintro ⟨residual, h⟩
    exact ⟨h.1, h.2.1⟩
  · rintro ⟨hne, hj⟩
    exact ⟨⟨pending.1, hj.after_left executed.2⟩, hne, hj, rfl⟩

theorem successor_unique (N : Net P A) {m : P → ℕ} (pending executed : Firing N m)
    {r r'} (h : (successors N).after pending executed r)
    (h' : (successors N).after pending executed r') : r = r' :=
  Subtype.ext (h.2.2.trans h'.2.2.symm)

end MinervaOrder.PetriNet

/-- info: 'MinervaOrder.PetriNet.occurrences_system' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.occurrences_system

/-- info: 'MinervaOrder.PetriNet.successor_exists_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.successor_exists_iff

/-- info: 'MinervaOrder.PetriNet.successor_unique' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.successor_unique
