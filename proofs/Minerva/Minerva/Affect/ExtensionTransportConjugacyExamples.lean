import Minerva.Affect.ExtensionTransportConjugacy
import Minerva.Affect.ExtensionTransportExamples

/-!
# Conjugacy of signed dictionaries: controls and a finite model

Examples for `Minerva.Affect.ExtensionTransportConjugacy`.

On one world, the report identifies a motive automorphism with one join-semilattice
automorphism for each profile (R:261-271, R:292-294). This identification is not mechanized
here. The finite part of this module states the criterion directly in that form, on the
two-profile poset `∅ < {a}`: a lawful family is a join map `t : L_∅ → L_{a}`, and `t`, `t'` are
conjugate if and only if `t' ∘ a₀ = a₁ ∘ t` for automorphisms `a₀`, `a₁` (`SignedConjugate`).

Pins on the controls: `twisted_conjugate` (S_1 is in the orbit of S_0, witness `swapIso`),
`twisted_ne_refl` (the witness is not the identity), `bottom_not_conjugate_orbit` (S_⊥ is not in
the orbit of S_0).

H3 fails (R:302-323). `middle` and `top` are join maps `C₂ → C₃`, both injective. A chain has
only the identity automorphism (`chain_automorphisms_two`, `chain_automorphisms_three`), so on
chains conjugacy is literal equality (`chain_conjugate_two_three`, `chain_conjugate_three_two`),
and `middle`, `top` are not conjugate. The reverse witness `low`, `high : C₃ → C₂` has two
noninjective maps that are not conjugate. These are the two pairs of least carrier sum 5 in the
audit recheck (`/recheck/a_out.json`). The algebraic class and the extension of every body
are the same for `middle` and `top` (`extension_blind`, R:325-335), so the extension behaviour is
not a complete invariant.
-/

namespace Minerva.Affect.ExtensionTransportExamples

open CategoryTheory MinervaOrder FutureEvidence Refinement ExtensionTransport

/-! ## The landed controls -/

/-- S_1 is in the orbit of S_0, with witness `swapIso`. -/
theorem twisted_conjugate : Conjugate inclusion twisted := ⟨swapIso, rfl⟩

/-- The witness matters: S_1 is not the conjugate of S_0 by the identity. -/
theorem twisted_ne_refl : twisted ≠ conjugate inclusion (Iso.refl Motive) := by
  intro same
  obtain ⟨k, moved⟩ := (conjugate_iff inclusion twisted (Iso.refl Motive)).mpr same
  exact identity_not_signed_map ⟨k, moved⟩

/-- S_⊥ is not in the orbit of S_0. -/
theorem bottom_not_conjugate_orbit : ¬ Conjugate inclusion bottom := by
  rintro ⟨h, same⟩
  obtain ⟨k, moved⟩ := (conjugate_iff inclusion bottom h).mpr same
  exact bottom_not_conjugate ⟨k, h.inv, by rw [moved, h.hom_inv_id]⟩

end Minerva.Affect.ExtensionTransportExamples

namespace Minerva.Affect.ExtensionTransportConjugacy

/-! ## The one-world criterion on two profiles

The chain `C_{n+1}` is `Fin (n + 1)` with join `max` and bottom `0`. -/

/-- A map of chains that keeps the bottom and binary joins. -/
def IsJoinMap {m n : Nat} (f : Fin (m + 1) → Fin (n + 1)) : Prop :=
  f 0 = 0 ∧ ∀ x y, f (max x y) = max (f x) (f y)

instance {m n : Nat} (f : Fin (m + 1) → Fin (n + 1)) : Decidable (IsJoinMap f) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- A bijective join map of a chain to itself. -/
def IsAutomorphism {n : Nat} (a : Fin (n + 1) → Fin (n + 1)) : Prop :=
  IsJoinMap a ∧ Function.Bijective a

instance {n : Nat} (a : Fin (n + 1) → Fin (n + 1)) : Decidable (IsAutomorphism a) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The signed square on the strict arrow `∅ < {a}`: automorphisms `lower` at `∅` and `upper` at
`{a}` with `g ∘ lower = upper ∘ f`. At the two identity arrows the square holds for every pair. -/
def SignedConjugate {m n : Nat} (f g : Fin (m + 1) → Fin (n + 1)) : Prop :=
  ∃ lower : Fin (m + 1) → Fin (m + 1), ∃ upper : Fin (n + 1) → Fin (n + 1),
    IsAutomorphism lower ∧ IsAutomorphism upper ∧ ∀ x, g (lower x) = upper (f x)

instance {m n : Nat} (f g : Fin (m + 1) → Fin (n + 1)) : Decidable (SignedConjugate f g) :=
  inferInstanceAs (Decidable (∃ _, _))

/-- The chain `C₂` has only the identity automorphism. -/
theorem chain_automorphisms_two : ∀ a : Fin 2 → Fin 2, IsAutomorphism a ↔ a = id := by decide

/-- The chain `C₃` has only the identity automorphism. -/
theorem chain_automorphisms_three : ∀ a : Fin 3 → Fin 3, IsAutomorphism a ↔ a = id := by decide

/-- On `C₂ → C₃` every orbit is a point: conjugacy is literal equality. -/
theorem chain_conjugate_two_three : ∀ f g : Fin 2 → Fin 3, SignedConjugate f g ↔ f = g := by
  decide

/-- On `C₃ → C₂` every orbit is a point: conjugacy is literal equality. -/
theorem chain_conjugate_three_two : ∀ f g : Fin 3 → Fin 2, SignedConjugate f g ↔ f = g := by
  decide

/-! ## H3 fails -/

/-- `C₂ → C₃`, `1 ↦ m`. -/
def middle : Fin 2 → Fin 3 := ![0, 1]

/-- `C₂ → C₃`, `1 ↦ ⊤`. -/
def top : Fin 2 → Fin 3 := ![0, 2]

/-- Both maps are lawful families on the two profiles, and both strict transports are
injective. -/
theorem middle_top_lawful_injective :
    IsJoinMap middle ∧ IsJoinMap top ∧ Function.Injective middle ∧ Function.Injective top := by
  decide

/-- H3 fails: equal injectivity, distinct orbits. -/
theorem middle_not_conjugate_top : ¬ SignedConjugate middle top := by decide

/-- `C₃ → C₂`, only `⊤ ↦ 1`. -/
def low : Fin 3 → Fin 2 := ![0, 0, 1]

/-- `C₃ → C₂`, `m ↦ 1`. -/
def high : Fin 3 → Fin 2 := ![0, 1, 1]

/-- The reverse witness: two lawful families, neither strict transport injective, distinct
orbits. -/
theorem low_high_witness :
    IsJoinMap low ∧ IsJoinMap high ∧ ¬ Function.Injective low ∧ ¬ Function.Injective high ∧
      ¬ SignedConjugate low high := by
  decide

/-! ## Extensions do not separate orbits -/

/-- The algebraic class of a two-profile family `t` on sections `(s₀, s₁)`. The second-order
profile `∅` forces `s₀ = 0` (empty join). The profiles `{∅}` and `{{a}}` hold by the identity
transports. The profile `{∅, {a}}` forces `s₁ = t s₀ ⊔ s₁`. -/
def Algebraic (t : Fin 2 → Fin 3) (s : Fin 2 × Fin 3) : Prop :=
  s.1 = 0 ∧ s.2 = max (t s.1) s.2

instance (t : Fin 2 → Fin 3) (s : Fin 2 × Fin 3) : Decidable (Algebraic t s) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The extension of a body `b` at `{a}`: the empty join at `∅`, and `b` at `{a}`. -/
def extend (b : Fin 3) : Fin 2 × Fin 3 := (0, b)

/-- `middle` and `top` have the same algebraic class `{(0,0), (0,1), (0,2)}`, and every
extension is algebraic for both. -/
theorem extension_blind :
    (∀ s, Algebraic middle s ↔ s.1 = 0) ∧ (∀ s, Algebraic top s ↔ s.1 = 0) ∧
      (∀ b, Algebraic middle (extend b) ∧ Algebraic top (extend b)) := by
  decide

end Minerva.Affect.ExtensionTransportConjugacy

/-- info: 'Minerva.Affect.ExtensionTransportExamples.twisted_conjugate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.twisted_conjugate

/-- info: 'Minerva.Affect.ExtensionTransportExamples.twisted_ne_refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.twisted_ne_refl

/-- info: 'Minerva.Affect.ExtensionTransportExamples.bottom_not_conjugate_orbit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportExamples.bottom_not_conjugate_orbit

/-- info: 'Minerva.Affect.ExtensionTransportConjugacy.IsJoinMap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportConjugacy.IsJoinMap

/-- info: 'Minerva.Affect.ExtensionTransportConjugacy.IsAutomorphism' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportConjugacy.IsAutomorphism

/-- info: 'Minerva.Affect.ExtensionTransportConjugacy.SignedConjugate' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportConjugacy.SignedConjugate

/-- info: 'Minerva.Affect.ExtensionTransportConjugacy.chain_automorphisms_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportConjugacy.chain_automorphisms_two

/-- info: 'Minerva.Affect.ExtensionTransportConjugacy.chain_automorphisms_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportConjugacy.chain_automorphisms_three

/-- info: 'Minerva.Affect.ExtensionTransportConjugacy.chain_conjugate_two_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportConjugacy.chain_conjugate_two_three

/-- info: 'Minerva.Affect.ExtensionTransportConjugacy.chain_conjugate_three_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportConjugacy.chain_conjugate_three_two

/-- info: 'Minerva.Affect.ExtensionTransportConjugacy.middle' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportConjugacy.middle

/-- info: 'Minerva.Affect.ExtensionTransportConjugacy.top' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportConjugacy.top

/-- info: 'Minerva.Affect.ExtensionTransportConjugacy.middle_top_lawful_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportConjugacy.middle_top_lawful_injective

/-- info: 'Minerva.Affect.ExtensionTransportConjugacy.middle_not_conjugate_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportConjugacy.middle_not_conjugate_top

/-- info: 'Minerva.Affect.ExtensionTransportConjugacy.low' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportConjugacy.low

/-- info: 'Minerva.Affect.ExtensionTransportConjugacy.high' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportConjugacy.high

/-- info: 'Minerva.Affect.ExtensionTransportConjugacy.low_high_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportConjugacy.low_high_witness

/-- info: 'Minerva.Affect.ExtensionTransportConjugacy.Algebraic' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportConjugacy.Algebraic

/-- info: 'Minerva.Affect.ExtensionTransportConjugacy.extend' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportConjugacy.extend

/-- info: 'Minerva.Affect.ExtensionTransportConjugacy.extension_blind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ExtensionTransportConjugacy.extension_blind
