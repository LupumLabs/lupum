import Desc.Discriminant

open Aeneas.Std

namespace Desc.DiscriminantTests

namespace First
@[desc_discriminant isize]
inductive Refusal where
  | Foreign | Stale
end First

namespace Second
@[desc_discriminant isize [3, 7]]
inductive Refusal where
  | Foreign | Stale
end Second

namespace Payload
@[desc_discriminant u8]
inductive Refusal (α : Type) where
  | Value : α → Refusal α
  | Empty : Refusal α
end Payload

example : Discriminant First.Refusal Isize := First.Refusal.instDiscriminantIsize
example : Discriminant Second.Refusal Isize := Second.Refusal.instDiscriminantIsize
example (α : Type) : Discriminant (Payload.Refusal α) U8 :=
  Payload.Refusal.instDiscriminantU8

theorem default_values :
    read_discriminant First.Refusal.Foreign = 0#isize ∧
    read_discriminant First.Refusal.Stale = 1#isize := ⟨rfl, rfl⟩

theorem explicit_values :
    read_discriminant Second.Refusal.Foreign = 3#isize ∧
    read_discriminant Second.Refusal.Stale = 7#isize := ⟨rfl, rfl⟩

theorem payload_independence {α : Type} (value : α) :
    read_discriminant (Payload.Refusal.Value value) = 0#u8 ∧
    read_discriminant (Payload.Refusal.Empty : Payload.Refusal α) = 1#u8 := ⟨rfl, rfl⟩

end Desc.DiscriminantTests

/-- info: 'Desc.DiscriminantTests.default_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.DiscriminantTests.default_values

/-- info: 'Desc.DiscriminantTests.explicit_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.DiscriminantTests.explicit_values

/-- info: 'Desc.DiscriminantTests.payload_independence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.DiscriminantTests.payload_independence
