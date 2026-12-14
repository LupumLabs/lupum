import Minerva.Experiments.AdditiveCapSixBSubstitution

set_option warningAsError true

/-! Iterating the substitution gives a named family with exact cap dimensions. -/

namespace Minerva.Experiments.AdditiveCapCertificates.SixB

/-- The side length at a given depth of the six-block substitution. -/
def familySide : Nat → Nat
  | 0 => 1
  | n + 1 => 6 * familySide n

theorem familySide_eq_pow (n : Nat) : familySide n = 6 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [familySide, ih, Nat.pow_succ, Nat.mul_comm]

private theorem familySide_pos (n : Nat) : 0 < familySide n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (by decide) ih

/-- Start from one refused cell and install the previous table at all six seeds. -/
def family : (n : Nat) → Table (familySide n) (familySide n) (familySide n)
  | 0 => fun _ => false
  | n + 1 => parentTable (family n)

theorem family_proper (n : Nat) : ∃ p, family n p = false := by
  induction n with
  | zero =>
    let zero : Fin 1 := 0
    exact ⟨(zero, zero, zero), rfl⟩
  | succ _ ih => exact parentTable_proper ih

/-- The named table at depth n has a cover of length 2^n and excludes shorter integer covers. -/
theorem family_exact (n : Nat) :
    (∃ caps : List (Cap (familySide n) (familySide n) (familySide n)),
      caps.length = 2 ^ n ∧ Realizes (family n) caps) ∧
    ∀ caps : List (Cap (familySide n) (familySide n) (familySide n)),
      Realizes (family n) caps → 2 ^ n ≤ caps.length := by
  induction n with
  | zero =>
    let cap : Cap 1 1 1 := ⟨fun _ => 0, fun _ => 0, fun _ => 0, -1⟩
    have checked : checkCover (family 0) [cap] = true := by decide
    refine ⟨⟨[cap], rfl, (checkCover_iff _ _).mp checked⟩, fun other realizes => ?_⟩
    obtain ⟨cell, refused⟩ := family_proper 0
    have first := (realizes.refusalIndex ⟨cell, refused⟩).isLt
    change 1 ≤ other.length
    omega
  | succ n ih =>
    obtain ⟨⟨caps, length, cover⟩, minimal⟩ := ih
    letI : NeZero (familySide n) := ⟨(familySide_pos n).ne'⟩
    have least (other : List (Cap (familySide n) (familySide n) (familySide n)))
        (realizes : Realizes (family n) other) : caps.length ≤ other.length := by
      rw [length]
      exact minimal other realizes
    simpa only [family, familySide, length, Nat.pow_succ, Nat.mul_comm] using
      parent_exact_twice cover (family_proper n) least

end Minerva.Experiments.AdditiveCapCertificates.SixB

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.SixB.familySide_eq_pow' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Minerva.Experiments.AdditiveCapCertificates.SixB.familySide_eq_pow
/--
info: 'Minerva.Experiments.AdditiveCapCertificates.SixB.family_proper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.AdditiveCapCertificates.SixB.family_proper
/--
info: 'Minerva.Experiments.AdditiveCapCertificates.SixB.family_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.AdditiveCapCertificates.SixB.family_exact
