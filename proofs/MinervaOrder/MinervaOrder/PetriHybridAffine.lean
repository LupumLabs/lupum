import MinervaOrder.PetriHybrid
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.NormNum

/-!
# Exact affine contact and reset

Content moves at unit velocity in `[0, 1]`. Arrival at one is allowed; further
flow is urgent-blocked until a token-enabled reset returns content to zero.
Rational checks below are mathematical reference code, not extracted Rust.
-/

namespace MinervaOrder.PetriNet.Hybrid.Affine

open scoped NNReal

def net : Net Unit Unit where
  pre _ _ := 1
  post _ _ := 1
  initial _ := 1

noncomputable def profile {P A : Type*} (tokens : Net P A) : Model P A ℝ where
  net := tokens
  valid _ x := x ∈ Set.Icc 0 1
  guard _ x _ := x = 1
  reset _ _ _ := some 0
  evolve _ time x := x + time
  evolve_zero _ _ := by simp
  evolve_add _ _ _ _ := by simp [add_assoc]
  canFlow _ x := x < 1

noncomputable def model : Model Unit Unit ℝ := profile net

theorem trajectory_derivative (x time : ℝ) :
    HasDerivAt (fun t : ℝ => x + t) 1 time :=
  (hasDerivAt_id time).const_add x

theorem profile_segment_iff {P A : Type*} (tokens : Net P A) (m : P → ℕ)
    (duration : ℝ≥0) (x y : ℝ) :
    (profile tokens).Segment m duration x y ↔ y = x + duration ∧ 0 ≤ x ∧ x + duration ≤ 1 := by
  constructor
  · intro segment
    exact ⟨segment.endpoint, (segment.source (profile tokens)).1, (segment.valid duration le_rfl).2⟩
  · rintro ⟨endpoint, lower, upper⟩
    refine ⟨endpoint, ?_, ?_⟩
    · intro time bound
      change 0 ≤ x + (time : ℝ) ∧ x + (time : ℝ) ≤ 1
      have bound' : (time : ℝ) ≤ duration := bound
      constructor <;> linarith [time.coe_nonneg]
    · intro time bound
      change x + (time : ℝ) < 1
      have bound' : (time : ℝ) < duration := bound
      linarith

theorem segment_iff (m : Unit → ℕ) (duration : ℝ≥0) (x y : ℝ) :
    model.Segment m duration x y ↔ y = x + duration ∧ 0 ≤ x ∧ x + duration ≤ 1 :=
  profile_segment_iff net m duration x y

theorem reset_step (m : Unit → ℕ) (enabled : 1 ≤ m ()) :
    model.Action ⟨(m, 1), by constructor <;> norm_num [model, profile]⟩ ()
      ⟨(m, 0), by constructor <;> norm_num [model, profile]⟩ := by
  refine ⟨⟨?_, ?_⟩, rfl, rfl⟩
  · intro p
    cases p
    exact enabled
  · funext p
    cases p
    change m () = m () - 1 + 1
    omega

theorem no_delay_at_contact (m : Unit → ℕ) (duration : PositiveDuration)
    (target : model.State) :
    ¬model.system.step ⟨(m, 1), by constructor <;> norm_num [model, profile]⟩ (.delay duration) target := by
  intro step
  have h := step.2.canFlow 0 duration.property
  norm_num [model, profile] at h

theorem contact_reset_cycle :
    let start : model.State := ⟨(net.initial, 0), by constructor <;> norm_num [model, profile]⟩
    model.system.Path [.delay ⟨1, by norm_num⟩, .action ()] start start := by
  intro start
  let contact : model.State := ⟨(net.initial, 1), by constructor <;> norm_num [model, profile]⟩
  have flow : model.system.step start (.delay ⟨1, by norm_num⟩) contact :=
    ⟨rfl, (segment_iff _ _ _ _).mpr (by norm_num [start, contact])⟩
  exact .cons flow (.cons (reset_step net.initial le_rfl) (.nil _))

theorem enabled_reset_can_be_guarded_out :
    Enabled net net.initial () ∧
      ∀ target, ¬model.Action ⟨(net.initial, 0), by constructor <;> norm_num [model, profile]⟩ () target := by
  refine ⟨fun _ => le_rfl, ?_⟩
  intro target step
  have h := step.2.1
  norm_num [model, profile] at h

theorem contact_without_token_is_terminal :
    model.system.Terminal ⟨((fun _ => 0), 1), by constructor <;> norm_num [model, profile]⟩ := by
  intro label target step
  cases label with
  | action a =>
    have h := step.1.choose ()
    norm_num [model, profile, net] at h
  | delay duration => exact no_delay_at_contact _ duration target step

theorem token_terminal_can_flow :
    (system net).Terminal (fun _ => 0) ∧
      ¬model.system.Terminal ⟨((fun _ => 0), 0), by constructor <;> norm_num [model, profile]⟩ := by
  constructor
  · intro a target step
    have h := step.choose ()
    norm_num [net] at h
  · intro terminal
    apply terminal (.delay ⟨1, by norm_num⟩) ⟨((fun _ => 0), 1), by constructor <;> norm_num [model, profile]⟩
    exact ⟨rfl, (segment_iff _ _ _ _).mpr (by norm_num)⟩

theorem invalid_reset_rejected :
    let bad := { model with reset := fun _ _ _ => some 2 }
    ∀ (source target : bad.State) a, ¬bad.Action source a target := by
  intro bad source target a step
  have reset : (2 : ℝ) = target.val.2 := Option.some.inj step.2.2
  have valid : target.val.2 ≤ (1 : ℝ) := target.property.2
  linarith

theorem undefined_reset_rejected :
    let undefined := { model with reset := fun _ _ _ => none }
    ∀ (source target : undefined.State) a, ¬undefined.Action source a target := by
  intro undefined source target a step
  have impossible : (none : Option ℝ) = some target.val.2 := step.2.2
  cases impossible

def check (content duration : ℚ) : Bool := decide (0 < duration ∧ 0 ≤ content ∧ content + duration ≤ 1)

theorem check_iff (content duration : ℚ) :
    check content duration = true ↔
      ∃ d : PositiveDuration, (d.val : ℝ) = (duration : ℝ) ∧
        model.Segment net.initial d.val (content : ℝ) ((content + duration : ℚ) : ℝ) := by
  simp only [check, decide_eq_true_eq]
  constructor
  · rintro ⟨positive, lower, upper⟩
    have positive' : (0 : ℝ) < duration := by exact_mod_cast positive
    let d : PositiveDuration := ⟨⟨duration, positive'.le⟩, positive'⟩
    refine ⟨d, rfl, (segment_iff _ _ _ _).mpr ⟨?_, ?_, ?_⟩⟩
    · change ((content + duration : ℚ) : ℝ) = (content : ℝ) + (duration : ℝ)
      push_cast
      rfl
    · exact_mod_cast lower
    · change (content : ℝ) + (duration : ℝ) ≤ 1
      exact_mod_cast upper
  · rintro ⟨d, durationEq, segment⟩
    obtain ⟨_, lower, upper⟩ := (segment_iff _ _ _ _).mp segment
    have positive : (0 : ℝ) < d.val := d.property
    rw [durationEq] at positive upper
    exact ⟨by exact_mod_cast positive, by exact_mod_cast lower, by exact_mod_cast upper⟩

theorem checked_contacts :
    check (1 / 4) (1 / 2) = true ∧ check (1 / 4) (3 / 4) = true ∧
    check (1 / 4) 1 = false ∧ check 1 (1 / 4) = false ∧ check 0 0 = false ∧
    check 0 (-1) = false := by norm_num [check]

end MinervaOrder.PetriNet.Hybrid.Affine

/-- info: 'MinervaOrder.PetriNet.Hybrid.Affine.trajectory_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Hybrid.Affine.trajectory_derivative
/-- info: 'MinervaOrder.PetriNet.Hybrid.Affine.segment_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Hybrid.Affine.segment_iff
/-- info: 'MinervaOrder.PetriNet.Hybrid.Affine.reset_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Hybrid.Affine.reset_step
/-- info: 'MinervaOrder.PetriNet.Hybrid.Affine.no_delay_at_contact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Hybrid.Affine.no_delay_at_contact
/-- info: 'MinervaOrder.PetriNet.Hybrid.Affine.contact_reset_cycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Hybrid.Affine.contact_reset_cycle
/-- info: 'MinervaOrder.PetriNet.Hybrid.Affine.enabled_reset_can_be_guarded_out' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Hybrid.Affine.enabled_reset_can_be_guarded_out
/-- info: 'MinervaOrder.PetriNet.Hybrid.Affine.contact_without_token_is_terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Hybrid.Affine.contact_without_token_is_terminal
/-- info: 'MinervaOrder.PetriNet.Hybrid.Affine.token_terminal_can_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Hybrid.Affine.token_terminal_can_flow
/-- info: 'MinervaOrder.PetriNet.Hybrid.Affine.invalid_reset_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Hybrid.Affine.invalid_reset_rejected
/-- info: 'MinervaOrder.PetriNet.Hybrid.Affine.undefined_reset_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Hybrid.Affine.undefined_reset_rejected
/-- info: 'MinervaOrder.PetriNet.Hybrid.Affine.check_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Hybrid.Affine.check_iff
/-- info: 'MinervaOrder.PetriNet.Hybrid.Affine.checked_contacts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Hybrid.Affine.checked_contacts
/-- info: 'MinervaOrder.PetriNet.Hybrid.Affine.model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Hybrid.Affine.model

/-- info: 'MinervaOrder.PetriNet.Hybrid.Affine.profile_segment_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Hybrid.Affine.profile_segment_iff
