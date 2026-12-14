import MinervaOrder.IntuitionisticSignatures

/-! Witness-closed sets supply positive evidence independently of exclusion tables. -/

namespace MinervaOrder.Intuitionistic.Finite.Signature

variable {a k n : ℕ} (code : Program (Fin a) k)

def Supported (members : Set (LocalType code)) : Prop :=
  ∀ source ∈ members, ∀ i : code.Implications, source.val.2 i = false →
    ∃ target ∈ members, Witness code source.val i target.val

def actualProfiles {W : Type*} [Preorder W] (M : Intuitionistic.Model W (Fin a)) :
    Set (LocalType code) := Set.range (actualType code M)

theorem actual_supported {W : Type*} [Preorder W] (M : Intuitionistic.Model W (Fin a)) :
    Supported code (actualProfiles code M) := by
  rintro source ⟨w, rfl⟩ i missing
  obtain ⟨v, _, witness⟩ := actual_witness code M w i missing
  exact ⟨actualType code M v, ⟨v, rfl⟩, witness⟩

def palette (keys : Fin n → LocalType code) : Palette a k n where
  atomValues atom w := (keys w).val.1 atom
  nodeValues i w := values code (keys w).val i

theorem palette_supported_iff (keys : Fin n → LocalType code) :
    (palette code keys).Supported code ↔ Supported code (Set.range keys) := by
  have localRules : code.Local (palette code keys).atomValues (palette code keys).nodeValues := by
    apply (code.local_iff_pointwise _ _).mpr
    exact fun w => (keys w).property
  simp only [Palette.Supported, localRules, true_and, Program.witnesses_iff]
  constructor
  · intro witnesses source member i missing
    obtain ⟨w, rfl⟩ := member
    obtain ⟨v, accessible, antecedent, consequent⟩ := witnesses i w
      ((implication_value code (keys w).val i).trans missing)
    exact ⟨keys v, ⟨v, rfl⟩,
      ((palette code keys).access_iff w v).mp accessible, antecedent, consequent⟩
  · intro supported i w missing
    obtain ⟨target, ⟨v, rfl⟩, included, antecedent, consequent⟩ :=
      supported (keys w) ⟨w, rfl⟩ i ((implication_value code (keys w).val i).symm.trans missing)
    exact ⟨v, ((palette code keys).access_iff w v).mpr included, antecedent, consequent⟩

theorem distinct_palette_bound (keys : Fin n → LocalType code) (distinct : Function.Injective keys) :
    n ≤ 2 ^ (a + code.impCount) := by
  calc n = Fintype.card (Fin n) := (Fintype.card_fin n).symm
       _ ≤ Fintype.card (LocalType code) := Fintype.card_le_of_injective keys distinct
       _ ≤ 2 ^ (a + code.impCount) := local_card_bound code

theorem supported_finite_palette (members : Set (LocalType code)) (supported : Supported code members) :
    ∃ n ≤ 2 ^ (a + code.impCount), ∃ keys : Fin n → LocalType code,
      Function.Injective keys ∧ Set.range keys = members ∧ (palette code keys).Supported code := by
  classical
  let indexed := (Fintype.equivFin {key // key ∈ members}).symm
  let keys := fun i => (indexed i).val
  have distinct : Function.Injective keys := Subtype.val_injective.comp indexed.injective
  have covers : Set.range keys = members := by
    ext key
    constructor
    · rintro ⟨i, rfl⟩
      exact (indexed i).property
    · intro member
      obtain ⟨i, same⟩ := indexed.surjective ⟨key, member⟩
      exact ⟨i, congrArg Subtype.val same⟩
  exact ⟨_, distinct_palette_bound code keys distinct, keys, distinct, covers,
    (palette_supported_iff code keys).mpr (covers.symm ▸ supported)⟩

theorem actual_finite_palette {W : Type*} [Preorder W] (M : Intuitionistic.Model W (Fin a)) :
    ∃ n ≤ 2 ^ (a + code.impCount), ∃ keys : Fin n → LocalType code,
      Function.Injective keys ∧ Set.range keys = actualProfiles code M ∧
        (palette code keys).Supported code :=
  supported_finite_palette code (actualProfiles code M) (actual_supported code M)

end MinervaOrder.Intuitionistic.Finite.Signature

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.actual_supported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.actual_supported

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.palette_supported_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.palette_supported_iff

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.distinct_palette_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.distinct_palette_bound

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.supported_finite_palette' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.supported_finite_palette

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.actual_finite_palette' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.actual_finite_palette
