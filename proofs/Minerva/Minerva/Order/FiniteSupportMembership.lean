import Minerva.Order.FiniteSupportConstructors

namespace Minerva.Order.FiniteSupportConstructors
set_option autoImplicit false

private theorem dedupMember {α : Type} [DecidableEq α] (value : α) (entries : List α) :
    value ∈ entries.dedup ↔ value ∈ entries := by
  induction entries with
  | nil => rfl
  | cons first rest ih =>
      change value ∈ (if ∀ held ∈ rest.dedup, first ≠ held then first :: rest.dedup else rest.dedup) ↔
        value ∈ first :: rest
      cases (inferInstance : Decidable (first ∈ rest.dedup)) with
      | isTrue firstMember =>
          have denied : ¬∀ held ∈ rest.dedup, first ≠ held :=
            fun condition => condition first firstMember rfl
          rw [if_neg denied]
          constructor
          · intro member
            exact List.mem_cons_of_mem first (ih.mp member)
          · intro member
            cases List.mem_cons.mp member with
            | inl same => exact same ▸ firstMember
            | inr held => exact ih.mpr held
      | isFalse firstAbsent =>
          have condition : ∀ held ∈ rest.dedup, first ≠ held := by
            intro held member same
            exact firstAbsent (same.symm ▸ member)
          rw [if_pos condition]
          rw [List.mem_cons, List.mem_cons]
          exact or_congr Iff.rfl ih

theorem mem_ofNatList (entries : List Nat) (value : Nat) :
    value ∈ ofNatList entries ↔ value ∈ entries := dedupMember value entries

theorem mem_interval (first last value : Nat) :
    value ∈ interval first last ↔ first ≤ value ∧ value ≤ last := by
  change value ∈ List.range' first (last + 1 - first) ↔ _
  rw [List.mem_range'_1]
  constructor
  · intro bounds
    exact ⟨bounds.1, by omega⟩
  · intro bounds
    exact ⟨bounds.1, by omega⟩

theorem mem_tag (station : Nat) (support : Finset Nat) (value : Nat × Nat) :
    value ∈ tag station support ↔ ∃ counter ∈ support, (station, counter) = value := by
  exact Finset.mem_map

theorem ofNatList_nil : ofNatList [] = ∅ := by rfl

theorem unionNat_empty (support : Finset Nat) : unionNat support ∅ = support := by
  apply Finset.ext
  intro value
  rw [mem_unionNat]
  simp only [Finset.notMem_empty, or_false]

theorem unionNat_empty_left (support : Finset Nat) : unionNat ∅ support = support := by
  apply Finset.ext
  intro value
  rw [mem_unionNat]
  simp only [Finset.notMem_empty, false_or]

theorem interval_one_zero : interval 1 0 = ∅ := by rfl

theorem ofNatList_singleton (value : Nat) : ofNatList [value] = {value} := by rfl

theorem unionPair_empty (support : Finset (Nat × Nat)) : unionPair support ∅ = support := by
  apply Finset.ext
  intro value
  rw [mem_unionPair]
  simp only [Finset.notMem_empty, or_false]

theorem unionPair_empty_left (support : Finset (Nat × Nat)) : unionPair ∅ support = support := by
  apply Finset.ext
  intro value
  rw [mem_unionPair]
  simp only [Finset.notMem_empty, false_or]

theorem tag_empty (station : Nat) : tag station ∅ = ∅ := by rfl

theorem tag_singleton (station counter : Nat) : tag station {counter} = {(station, counter)} := by rfl

end Minerva.Order.FiniteSupportConstructors

/-- info: 'Minerva.Order.FiniteSupportConstructors.mem_ofNatList' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.FiniteSupportConstructors.mem_ofNatList

/-- info: 'Minerva.Order.FiniteSupportConstructors.mem_interval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.FiniteSupportConstructors.mem_interval

/-- info: 'Minerva.Order.FiniteSupportConstructors.mem_tag' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.FiniteSupportConstructors.mem_tag

/-- info: 'Minerva.Order.FiniteSupportConstructors.ofNatList_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.FiniteSupportConstructors.ofNatList_nil

/-- info: 'Minerva.Order.FiniteSupportConstructors.unionNat_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.FiniteSupportConstructors.unionNat_empty

/-- info: 'Minerva.Order.FiniteSupportConstructors.unionNat_empty_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.FiniteSupportConstructors.unionNat_empty_left

/-- info: 'Minerva.Order.FiniteSupportConstructors.interval_one_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.FiniteSupportConstructors.interval_one_zero

/-- info: 'Minerva.Order.FiniteSupportConstructors.ofNatList_singleton' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.FiniteSupportConstructors.ofNatList_singleton

/-- info: 'Minerva.Order.FiniteSupportConstructors.unionPair_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.FiniteSupportConstructors.unionPair_empty

/-- info: 'Minerva.Order.FiniteSupportConstructors.unionPair_empty_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.FiniteSupportConstructors.unionPair_empty_left

/-- info: 'Minerva.Order.FiniteSupportConstructors.tag_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.FiniteSupportConstructors.tag_empty

/-- info: 'Minerva.Order.FiniteSupportConstructors.tag_singleton' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.FiniteSupportConstructors.tag_singleton
