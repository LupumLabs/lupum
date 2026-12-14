import MinervaOrder.PetriNet

/-!
# Synchronizing contributing token actions

Place maps and action selections first align component rows to a global place
and event domain. Synchronization then adds demands and productions separately.
The initial marking is supplied by compatible place bindings, not added.
This differs from a cover whose components repeat views of the same global row.
-/

namespace Minerva.Petri

open MinervaOrder.PetriNet

variable {P A : Type*}

/-- Compose aligned contributions with an independently agreed initial marking. -/
def synchronize (initial : P → ℕ) (left right : Net P A) : Net P A where
  pre p a := left.pre p a + right.pre p a
  post p a := left.post p a + right.post p a
  initial := initial

theorem synchronize_comm (initial : P → ℕ) (left right : Net P A) :
    synchronize initial left right = synchronize initial right left := by
  simp only [synchronize, Nat.add_comm]

theorem synchronize_assoc (initial : P → ℕ) (left middle right : Net P A) :
    synchronize initial (synchronize initial left middle) right =
      synchronize initial left (synchronize initial middle right) := by
  simp only [synchronize, Nat.add_assoc]

theorem enabled_components {initial m : P → ℕ} {left right : Net P A} {a : A}
    (enabled : Enabled (synchronize initial left right) m a) :
    Enabled left m a ∧ Enabled right m a := by
  constructor <;> intro p
  · have bound := enabled p
    simp only [synchronize] at bound
    omega
  · have bound := enabled p
    simp only [synchronize] at bound
    omega

/-- Each participant needs a reservation; their combined demand fits the source. -/
theorem enabled_iff_reservations (initial m : P → ℕ) (left right : Net P A) (a : A) :
    Enabled (synchronize initial left right) m a ↔
      ∃ l r : P → ℕ, Enabled left l a ∧ Enabled right r a ∧
        ∀ p, l p + r p ≤ m p := by
  constructor
  · intro enabled
    exact ⟨fun p => left.pre p a, fun p => right.pre p a,
      fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, enabled⟩
  · rintro ⟨l, r, hl, hr, bound⟩ p
    have hp := hl p
    have hq := hr p
    have hb := bound p
    change left.pre p a + right.pre p a ≤ m p
    omega

/-- Joint reservation makes the second action available after the first. -/
theorem serial_second_enabled {initial m : P → ℕ} {left right : Net P A} {a : A}
    (enabled : Enabled (synchronize initial left right) m a) :
    Enabled right (fire left m a (enabled_components enabled).1) a := by
  intro p
  have bound := enabled p
  change left.pre p a + right.pre p a ≤ m p at bound
  simp only [fire]
  omega

/-- Equality of final markings, not equivalence of one observable event and two. -/
theorem fire_serial {initial m : P → ℕ} {left right : Net P A} {a : A}
    (enabled : Enabled (synchronize initial left right) m a) :
    fire right (fire left m a (enabled_components enabled).1) a
        (serial_second_enabled enabled) =
      fire (synchronize initial left right) m a enabled := by
  funext p
  have bound := enabled p
  change left.pre p a + right.pre p a ≤ m p at bound
  simp only [fire, synchronize]
  omega

/-- A zero contribution adds neither a reservation nor a marking change. -/
theorem synchronize_zero (initial : P → ℕ) (left : Net P A)
    (right : Net P A) (pre : ∀ p a, right.pre p a = 0)
    (post : ∀ p a, right.post p a = 0) (same_initial : left.initial = initial) :
    synchronize initial left right = left := by
  cases left
  simp_all [synchronize]

end Minerva.Petri

/-- info: 'Minerva.Petri.synchronize_comm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Petri.synchronize_comm

/-- info: 'Minerva.Petri.synchronize_assoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Petri.synchronize_assoc

/-- info: 'Minerva.Petri.enabled_components' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Petri.enabled_components

/-- info: 'Minerva.Petri.enabled_iff_reservations' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Petri.enabled_iff_reservations

/-- info: 'Minerva.Petri.serial_second_enabled' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Petri.serial_second_enabled

/-- info: 'Minerva.Petri.fire_serial' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Petri.fire_serial

/-- info: 'Minerva.Petri.synchronize_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Petri.synchronize_zero
