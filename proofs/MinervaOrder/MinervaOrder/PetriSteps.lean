import MinervaOrder.PetriNet
import Mathlib.Data.List.Perm.Basic

/-!
# Weighted resource steps

All pre-demands are reserved before any post-tokens are returned. Multiplicity
is retained: two copies of one transition require two copies of its demand.
-/

namespace MinervaOrder.PetriNet

variable {P A : Type*}

def StepEnabled (N : Net P A) (m : P → ℕ) (w : List A) : Prop :=
  ∀ p, (w.map (N.pre p)).sum ≤ m p

theorem Runs.perm_marking {N : Net P A} {m m' m'' : P → ℕ} {w v : List A}
    (hw : Runs N m w m') (hv : Runs N m v m'') (perm : w.Perm v) : m' = m'' := by
  funext p
  have h := hw.marking p
  have h' := hv.marking p
  have hp := (perm.map (effect N p)).sum_eq
  omega

namespace StepEnabled

variable {N : Net P A} {m : P → ℕ} {w v : List A} {a : A}

theorem perm (h : StepEnabled N m w) (hv : w.Perm v) : StepEnabled N m v := by
  intro p
  rw [← (hv.map (N.pre p)).sum_eq]
  exact h p

theorem head (h : StepEnabled N m (a :: w)) : Enabled N m a := by
  intro p
  have hp := h p
  simp only [List.map_cons, List.sum_cons] at hp
  omega

theorem tail_after (h : StepEnabled N m (a :: w)) (enabled : Enabled N m a) :
    StepEnabled N (fire N m a enabled) w := by
  intro p
  have hp := h p
  simp only [List.map_cons, List.sum_cons] at hp
  simp only [fire]
  omega

theorem runs (h : StepEnabled N m w) : ∃ m', Runs N m w m' := by
  induction w generalizing m with
  | nil => exact ⟨m, .nil _⟩
  | cons a w ih =>
    obtain ⟨m', hw⟩ := ih (h.tail_after h.head)
    exact ⟨m', .cons a h.head hw⟩

/-- Every ordering consumes the reserved multiset and reaches the same marking. -/
theorem all_orders (h : StepEnabled N m w) :
    ∃ m', ∀ v, w.Perm v → Runs N m v m' := by
  obtain ⟨m', hw⟩ := h.runs
  refine ⟨m', fun v hv => ?_⟩
  obtain ⟨m'', run⟩ := (h.perm hv).runs
  exact (hw.perm_marking run hv).symm ▸ run

end StepEnabled

def JointlyEnabled (N : Net P A) (m : P → ℕ) (a b : A) : Prop :=
  ∀ p, N.pre p a + N.pre p b ≤ m p

theorem jointlyEnabled_iff_step (N : Net P A) (m : P → ℕ) (a b : A) :
    JointlyEnabled N m a b ↔ StepEnabled N m [a, b] := by
  simp only [JointlyEnabled, StepEnabled, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero]

/-- At a one-token marking, coenabled demands can be reserved exactly when disjoint. -/
theorem jointlyEnabled_iff_disjoint_pre (N : Net P A) (m : P → ℕ) (a b : A)
    (one_token : ∀ p, m p ≤ 1) (ha : Enabled N m a) (hb : Enabled N m b) :
    JointlyEnabled N m a b ↔ ∀ p, N.pre p a = 0 ∨ N.pre p b = 0 := by
  constructor
  · intro h p
    have := h p
    have := one_token p
    omega
  · intro disjoint p
    have := ha p
    have := hb p
    rcases disjoint p with h | h <;> omega

namespace JointlyEnabled

variable {N : Net P A} {m : P → ℕ} {a b : A}

theorem symm (h : JointlyEnabled N m a b) : JointlyEnabled N m b a := by
  intro p
  simpa only [Nat.add_comm] using h p

theorem left (h : JointlyEnabled N m a b) : Enabled N m a := by
  intro p
  have := h p
  omega

theorem right (h : JointlyEnabled N m a b) : Enabled N m b := h.symm.left

theorem after_left (h : JointlyEnabled N m a b) (enabled : Enabled N m a) :
    Enabled N (fire N m a enabled) b := by
  intro p
  have := h p
  simp only [fire]
  omega

theorem diamond (h : JointlyEnabled N m a b) :
    fire N (fire N m a h.left) b (h.after_left h.left) =
      fire N (fire N m b h.right) a (h.symm.after_left h.right) := by
  funext p
  have := h p
  simp only [fire]
  omega

theorem runs (h : JointlyEnabled N m a b) :
    ∃ m', Runs N m [a, b] m' ∧ Runs N m [b, a] m' := by
  refine ⟨_, .cons a h.left (.cons b (h.after_left h.left) (.nil _)), ?_⟩
  rw [h.diamond]
  exact .cons b h.right (.cons a (h.symm.after_left h.right) (.nil _))

end JointlyEnabled

end MinervaOrder.PetriNet

/-- info: 'MinervaOrder.PetriNet.Runs.perm_marking' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Runs.perm_marking

/-- info: 'MinervaOrder.PetriNet.StepEnabled.perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.StepEnabled.perm

/-- info: 'MinervaOrder.PetriNet.StepEnabled.head' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.StepEnabled.head

/-- info: 'MinervaOrder.PetriNet.StepEnabled.tail_after' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.StepEnabled.tail_after

/-- info: 'MinervaOrder.PetriNet.StepEnabled.runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.StepEnabled.runs

/-- info: 'MinervaOrder.PetriNet.StepEnabled.all_orders' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.StepEnabled.all_orders

/-- info: 'MinervaOrder.PetriNet.jointlyEnabled_iff_step' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.jointlyEnabled_iff_step

/-- info: 'MinervaOrder.PetriNet.jointlyEnabled_iff_disjoint_pre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.jointlyEnabled_iff_disjoint_pre

/-- info: 'MinervaOrder.PetriNet.JointlyEnabled.symm' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.JointlyEnabled.symm

/-- info: 'MinervaOrder.PetriNet.JointlyEnabled.left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.JointlyEnabled.left

/-- info: 'MinervaOrder.PetriNet.JointlyEnabled.right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.JointlyEnabled.right

/-- info: 'MinervaOrder.PetriNet.JointlyEnabled.after_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.JointlyEnabled.after_left

/-- info: 'MinervaOrder.PetriNet.JointlyEnabled.diamond' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.JointlyEnabled.diamond

/-- info: 'MinervaOrder.PetriNet.JointlyEnabled.runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.JointlyEnabled.runs
