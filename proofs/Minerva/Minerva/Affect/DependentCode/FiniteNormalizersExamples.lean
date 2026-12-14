import Minerva.Affect.DependentCode.FiniteNormalizers

/-! Opt-in computation, orientation, and empty-fibre controls. -/

namespace Minerva.Affect.DependentCode.FiniteNormalizers.Examples

theorem zero_product_still_counts_children :
    nodes (.product (.fin 0) (.sum (.fin 2) (.fin 3))) = 5 ∧
      depth (.product (.fin 0) (.sum (.fin 2) (.fin 3))) = 3 := by
  exact ⟨rfl, rfl⟩

theorem encode_2x3_01 :
    encode (.product (.fin 2) (.fin 3)) ((0 : Fin 2), (1 : Fin 3)) = (1 : Fin 6) := rfl

theorem encode_2x3_10 :
    encode (.product (.fin 2) (.fin 3)) ((1 : Fin 2), (0 : Fin 3)) = (3 : Fin 6) := rfl

theorem decode_2x3_1 :
    decode (.product (.fin 2) (.fin 3)) (1 : Fin 6) = ((0 : Fin 2), (1 : Fin 3)) := rfl

theorem decode_2x3_3 :
    decode (.product (.fin 2) (.fin 3)) (3 : Fin 6) = ((1 : Fin 2), (0 : Fin 3)) := rfl

theorem change_six_to_2x3_5 :
    change (source := .fin 6) (target := .product (.fin 2) (.fin 3)) rfl
      (5 : Fin 6) = ((1 : Fin 2), (2 : Fin 3)) := rfl

theorem zero_sum_right :
    encode (.sum (.fin 0) (.fin 3)) (Sum.inr (2 : Fin 3)) = (2 : Fin 3) := rfl

theorem zero_sum_left :
    encode (.sum (.fin 3) (.fin 0)) (Sum.inl (2 : Fin 3)) = (2 : Fin 3) := rfl

theorem singleton_change :
    change (source := .fin 1) (target := .product (.fin 1) (.fin 1)) rfl
      (0 : Fin 1) = ((0 : Fin 1), (0 : Fin 1)) := rfl
end Minerva.Affect.DependentCode.FiniteNormalizers.Examples

/-- info: 'Minerva.Affect.DependentCode.FiniteNormalizers.Examples.zero_product_still_counts_children' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.FiniteNormalizers.Examples.zero_product_still_counts_children

/-- info: 'Minerva.Affect.DependentCode.FiniteNormalizers.Examples.encode_2x3_01' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.FiniteNormalizers.Examples.encode_2x3_01

/-- info: 'Minerva.Affect.DependentCode.FiniteNormalizers.Examples.encode_2x3_10' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.FiniteNormalizers.Examples.encode_2x3_10

/-- info: 'Minerva.Affect.DependentCode.FiniteNormalizers.Examples.decode_2x3_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.FiniteNormalizers.Examples.decode_2x3_1

/-- info: 'Minerva.Affect.DependentCode.FiniteNormalizers.Examples.decode_2x3_3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.FiniteNormalizers.Examples.decode_2x3_3

/-- info: 'Minerva.Affect.DependentCode.FiniteNormalizers.Examples.change_six_to_2x3_5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.FiniteNormalizers.Examples.change_six_to_2x3_5

/-- info: 'Minerva.Affect.DependentCode.FiniteNormalizers.Examples.zero_sum_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.FiniteNormalizers.Examples.zero_sum_right

/-- info: 'Minerva.Affect.DependentCode.FiniteNormalizers.Examples.zero_sum_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.FiniteNormalizers.Examples.zero_sum_left

/-- info: 'Minerva.Affect.DependentCode.FiniteNormalizers.Examples.singleton_change' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.FiniteNormalizers.Examples.singleton_change
