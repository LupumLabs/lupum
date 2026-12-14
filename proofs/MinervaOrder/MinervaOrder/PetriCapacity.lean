import MinervaOrder.PetriNet

/-!
# Capacity forced by alternative enabling

One disabled action, enabled after each singleton input, forces a common
blocking place to gain a token per input. A legal joint execution exposes the
capacity cost. The obstruction allows arbitrary weights, places and self-loops.
-/

namespace MinervaOrder.PetriCapacity

open PetriNet

variable {P A : Type*}

/-- A finite execution certificate; no global persistence assumption is needed. -/
structure Alternatives (N : Net P A) (inputs : List A) (gate : A) : Prop where
  blocked : ¬Legal N [gate]
  enables : ∀ a ∈ inputs, Legal N [a, gate]
  joint : Legal N inputs

/-- A single place witnesses the obstruction, independently of the place count. -/
theorem Alternatives.capacity_witness {N : Net P A} {inputs : List A} {gate : A}
    (h : Alternatives N inputs gate) :
    ∃ m, Runs N N.initial inputs m ∧ ∃ p, inputs.length ≤ m p := by
  classical
  have disabled : ¬Enabled N N.initial gate :=
    fun enabled => h.blocked ((legal_singleton_iff N gate).mpr enabled)
  obtain ⟨p, hp⟩ := not_forall.mp disabled
  have gain : ∀ a ∈ inputs, (1 : ℤ) ≤ effect N p a := by
    intro a ha
    obtain ⟨m, run⟩ := h.enables a ha
    cases run with
    | cons _ enabled tail =>
      cases tail with
      | cons _ gateEnabled _ =>
        have hg := gateEnabled p
        have he := fire_eq_add_effect N N.initial a enabled p
        omega
  obtain ⟨m, run⟩ := h.joint
  have sum_gain : (inputs.length : ℤ) ≤ (inputs.map (effect N p)).sum := by
    clear h run disabled hp
    induction inputs with
    | nil => simp
    | cons a rest ih =>
      have ha := gain a (by simp)
      have hr := ih (fun b hb => gain b (by simp [hb]))
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega
  have marking := run.marking p
  exact ⟨m, run, p, by omega⟩

theorem Alternatives.capacity_le {N : Net P A} {inputs : List A} {gate : A}
    (h : Alternatives N inputs gate) {b : ℕ} (bounded : Bounded N b) :
    inputs.length ≤ b := by
  obtain ⟨m, run, p, hp⟩ := h.capacity_witness
  exact Nat.le_trans hp (bounded m ⟨inputs, run⟩ p)

/-- Two independently enabling inputs already exclude ordinary-rule safeness. -/
theorem Alternatives.not_safe {N : Net P A} {inputs : List A} {gate : A}
    (h : Alternatives N inputs gate) (many : 2 ≤ inputs.length) : ¬Safe N := by
  intro safe
  have := h.capacity_le safe
  omega

/-- info: 'MinervaOrder.PetriCapacity.Alternatives.capacity_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriCapacity.Alternatives.capacity_witness
/-- info: 'MinervaOrder.PetriCapacity.Alternatives.capacity_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriCapacity.Alternatives.capacity_le
/-- info: 'MinervaOrder.PetriCapacity.Alternatives.not_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriCapacity.Alternatives.not_safe

end MinervaOrder.PetriCapacity
