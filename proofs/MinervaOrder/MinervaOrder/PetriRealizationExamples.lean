import MinervaOrder.PetriRealization

/-!
# Redundant copies with distinct resource markings

Both copies consume the sole permit. Their receipts differ, but both represent
the same terminal source state. Refinement does not require an injective decoder.
-/

namespace MinervaOrder.PetriNet.RealizationExamples

open Spine

def net : Net Bool Bool where
  pre p _ := if p then 0 else 1
  post p t := if p then (if t then 1 else 2) else 0
  initial p := if p then 0 else 1

def source : LTS Bool Unit := ⟨fun s _ s' => s = false ∧ s' = true⟩

def decode (m : ReachableMarking net) : Bool := decide (m.1 false = 0)

private theorem permit_bound (m : ReachableMarking net) : m.1 false ≤ 1 := by
  have preserve : ∀ {x y : Bool → ℕ} {w : List Bool}, Runs net x w y →
      x false ≤ 1 → y false ≤ 1 := by
    intro x y w run
    induction run with
    | nil x => exact id
    | @cons x w y t enabled tail ih =>
      intro hx
      apply ih
      change x false - 1 + 0 ≤ 1
      omega
  obtain ⟨w, run⟩ := m.2
  exact preserve run (by decide)

private theorem enabled_iff (m : ReachableMarking net) (t : Bool) :
    Enabled net m.1 t ↔ m.1 false = 1 := by
  constructor
  · intro h
    have h₁ := h false
    have h₂ := permit_bound m
    change 1 ≤ m.1 false at h₁
    omega
  · intro h p
    cases p <;> simp [net, h]

def certificate : ResourceCertificate net source false where
  label _ := ()
  decode := decode
  initial_eq := rfl
  sound m t h := by
    have hp := (enabled_iff m t).mp h
    change decode m = false ∧ decode (m.advance t h) = true
    simp [decode, hp, ReachableMarking.advance, fire, net]
  complete m a s step := by
    obtain ⟨hm, rfl⟩ := step
    have hn : m.1 false ≠ 0 := by simpa [decode] using hm
    have hp : m.1 false = 1 := by have := permit_bound m; omega
    have h := (enabled_iff m false).mpr hp
    refine ⟨false, h, ?_, ?_⟩
    · cases a; rfl
    · simp [decode, ReachableMarking.advance, fire, net, hp]

def finish (t : Bool) : ReachableMarking net :=
  (ReachableMarking.start net).advance t
    (by intro p; cases p <;> simp [net, ReachableMarking.start])

theorem copies_distinct : finish false ≠ finish true := by
  intro heq
  have h := congrArg (fun m : ReachableMarking net => m.1 true) heq
  change 2 = 1 at h
  omega

theorem copies_agree (t : Bool) : certificate.decode (finish t) = true := rfl

theorem copies_terminal (t : Bool) : certificate.system.Terminal (finish t) := by
  apply (certificate.bisimulation.terminal_iff rfl).mpr
  intro a s step
  exact Bool.noConfusion step.1

theorem both_copies_lift (t : Bool) :
    certificate.system.step (ReachableMarking.start net) () (finish t) :=
  ⟨t, ⟨by intro p; cases p <;> simp [net, ReachableMarking.start], rfl⟩, rfl⟩

/-- info: 'MinervaOrder.PetriNet.RealizationExamples.certificate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.RealizationExamples.certificate
/-- info: 'MinervaOrder.PetriNet.RealizationExamples.copies_distinct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.RealizationExamples.copies_distinct
/-- info: 'MinervaOrder.PetriNet.RealizationExamples.copies_agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.RealizationExamples.copies_agree
/-- info: 'MinervaOrder.PetriNet.RealizationExamples.copies_terminal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.RealizationExamples.copies_terminal
/-- info: 'MinervaOrder.PetriNet.RealizationExamples.both_copies_lift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.RealizationExamples.both_copies_lift

end MinervaOrder.PetriNet.RealizationExamples
