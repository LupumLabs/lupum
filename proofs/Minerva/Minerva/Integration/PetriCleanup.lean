import MinervaOrder.PetriSteps

/-!
# Revocation and checked cleanup

One blocked child already exists. Admission authority, wait identity and cleanup
obligations are separate resources. Settlement records an admitted observation;
the net does not authenticate reports, model kernel effects or establish progress.
-/

namespace Minerva.Integration.PetriCleanup

open MinervaOrder.PetriNet

inductive Place (R : Type*)
  | starting | running | cleaning | retained | completed
  | live | revoked
  | unreaped | reaped | lost
  | pending (requirement : R) | settled (requirement : R)
  deriving DecidableEq

inductive Action (R : Type*)
  | release | cancel | stop | revoke | signal | reap | loseIdentity
  | settle (requirement : R)
  | fail | retry | complete
  deriving DecidableEq

variable {R : Type*} [DecidableEq R]

def net : Net (Place R) (Action R) where
  pre p a := match a, p with
    | .release, .starting | .release, .live | .cancel, .starting | .stop, .running
    | .revoke, .live | .signal, .cleaning | .signal, .unreaped
    | .reap, .cleaning | .reap, .unreaped | .loseIdentity, .unreaped
    | .fail, .cleaning | .retry, .retained
    | .complete, .cleaning | .complete, .reaped | .complete, .settled _ => 1
    | .settle r, .pending s => if r = s then 1 else 0
    | _, _ => 0
  post p a := match a, p with
    | .release, .running | .release, .live
    | .cancel, .cleaning | .cancel, .pending _ | .stop, .cleaning | .stop, .pending _
    | .revoke, .revoked | .signal, .cleaning | .signal, .unreaped
    | .reap, .cleaning | .reap, .reaped | .loseIdentity, .lost
    | .fail, .retained | .retry, .cleaning
    | .complete, .completed | .complete, .reaped | .complete, .settled _ => 1
    | .settle r, .settled s => if r = s then 1 else 0
    | _, _ => 0
  initial
    | .starting | .live | .unreaped => 1
    | _ => 0

structure Conserved (m : Place R → ℕ) : Prop where
  phase : m .starting + m .running + m .cleaning + m .retained + m .completed = 1
  authority : m .live + m .revoked = 1
  identity : m .unreaped + m .reaped + m .lost = 1
  obligations : ∀ r, m .starting + m .running + m (.pending r) + m (.settled r) = 1

theorem preset_nonempty (action : Action R) : ∃ p, 0 < net.pre p action := by
  cases action with
  | release | cancel => exact ⟨.starting, Nat.zero_lt_one⟩
  | stop => exact ⟨.running, Nat.zero_lt_one⟩
  | revoke => exact ⟨.live, Nat.zero_lt_one⟩
  | signal | reap | loseIdentity => exact ⟨.unreaped, Nat.zero_lt_one⟩
  | settle r => exact ⟨.pending r, by simp [net]⟩
  | fail | complete => exact ⟨.cleaning, Nat.zero_lt_one⟩
  | retry => exact ⟨.retained, Nat.zero_lt_one⟩

theorem initial_conserved : Conserved (net (R := R)).initial := by
  exact ⟨rfl, rfl, rfl, fun _ => rfl⟩

private theorem phase_conserved {m : Place R → ℕ} {a : Action R}
    (phase : m .starting + m .running + m .cleaning + m .retained + m .completed = 1)
    (enabled : Enabled net m a) :
    let n := fire net m a enabled
    n .starting + n .running + n .cleaning + n .retained + n .completed = 1 := by
  have starting := enabled .starting
  have running := enabled .running
  have cleaning := enabled .cleaning
  have retained := enabled .retained
  cases a <;>
    simp only [fire, net, Nat.sub_zero, Nat.add_zero]
      at starting running cleaning retained ⊢ <;> omega

private theorem authority_conserved {m : Place R → ℕ} {a : Action R}
    (authority : m .live + m .revoked = 1) (enabled : Enabled net m a) :
    fire net m a enabled .live + fire net m a enabled .revoked = 1 := by
  have live := enabled .live
  cases a <;> simp only [fire, net, Nat.sub_zero, Nat.add_zero] at live ⊢ <;> omega

private theorem identity_conserved {m : Place R → ℕ} {a : Action R}
    (identity : m .unreaped + m .reaped + m .lost = 1) (enabled : Enabled net m a) :
    fire net m a enabled .unreaped + fire net m a enabled .reaped +
      fire net m a enabled .lost = 1 := by
  have unreaped := enabled .unreaped
  have reaped := enabled .reaped
  cases a <;> simp only [fire, net, Nat.sub_zero, Nat.add_zero] at unreaped reaped ⊢ <;> omega

private theorem obligation_conserved {m : Place R → ℕ} {a : Action R} (r : R)
    (obligation : m .starting + m .running + m (.pending r) + m (.settled r) = 1)
    (enabled : Enabled net m a) :
    let n := fire net m a enabled
    n .starting + n .running + n (.pending r) + n (.settled r) = 1 := by
  have starting := enabled .starting
  have running := enabled .running
  have pending := enabled (.pending r)
  have settled := enabled (.settled r)
  cases a with
  | settle s =>
    by_cases same : s = r
    · subst s
      simp only [fire, net, Nat.sub_zero, Nat.add_zero] at pending ⊢
      omega
    · simpa [fire, net, same] using obligation
  | _ =>
    simp only [fire, net, Nat.sub_zero, Nat.add_zero] at starting running pending settled ⊢
    omega

theorem fire_conserved {m : Place R → ℕ} {a : Action R}
    (conserved : Conserved m) (enabled : Enabled net m a) :
    Conserved (fire net m a enabled) :=
  ⟨phase_conserved conserved.phase enabled, authority_conserved conserved.authority enabled,
    identity_conserved conserved.identity enabled,
    fun r => obligation_conserved r (conserved.obligations r) enabled⟩

theorem runs_conserved {m n : Place R → ℕ} {word : List (Action R)}
    (run : Runs net m word n) (conserved : Conserved m) : Conserved n := by
  induction run with
  | nil => exact conserved
  | cons _ enabled _ ih => exact ih (fire_conserved conserved enabled)

theorem reachable_conserved {m : Place R → ℕ} (reachable : Reachable net m) :
    Conserved m := by
  obtain ⟨_, run⟩ := reachable
  exact runs_conserved run initial_conserved

omit [DecidableEq R] in
theorem conserved_bound {m : Place R → ℕ} (conserved : Conserved m) (p : Place R) :
    m p ≤ 1 := by
  obtain ⟨phase, authority, identity, obligations⟩ := conserved
  cases p with
  | pending r => have := obligations r; omega
  | settled r => have := obligations r; omega
  | _ => omega

theorem safe : Safe (net (R := R)) :=
  fun _ reachable p => conserved_bound (reachable_conserved reachable) p

theorem release_enabled_iff (m : Place R → ℕ) :
    Enabled net m .release ↔ 1 ≤ m .starting ∧ 1 ≤ m .live := by
  constructor
  · intro enabled
    exact ⟨enabled .starting, enabled .live⟩
  · rintro ⟨starting, live⟩ p
    cases p <;> simp_all [net]

theorem complete_enabled_iff (m : Place R → ℕ) :
    Enabled net m .complete ↔
      1 ≤ m .cleaning ∧ 1 ≤ m .reaped ∧ ∀ r, 1 ≤ m (.settled r) := by
  constructor
  · intro enabled
    exact ⟨enabled .cleaning, enabled .reaped, fun r => enabled (.settled r)⟩
  · rintro ⟨cleaning, reaped, settled⟩ p
    cases p <;> simp_all [net]

theorem release_revoke_conflict {m : Place R → ℕ} (conserved : Conserved m) :
    ¬JointlyEnabled net m .release .revoke := by
  intro joint
  have := joint .live
  have := conserved.authority
  simp only [net] at *
  omega

theorem completion_failure_conflict {m : Place R → ℕ} (conserved : Conserved m) :
    ¬JointlyEnabled net m .complete .fail := by
  intro joint
  have demand := joint .cleaning
  have bound := conserved.phase
  simp only [net] at demand
  omega

theorem retained_blocks_completion {m : Place R → ℕ} (conserved : Conserved m)
    (retained : 1 ≤ m .retained) : ¬Enabled net m .complete := by
  intro enabled
  have cleaning : 1 ≤ m .cleaning := enabled .cleaning
  have bound := conserved.phase
  omega

theorem revoked_persistent {m n : Place R → ℕ} {word : List (Action R)}
    (run : Runs net m word n) (revoked : 1 ≤ m .revoked) : 1 ≤ n .revoked := by
  induction run with
  | nil => exact revoked
  | cons a enabled _ ih =>
    apply ih
    cases a <;> simp_all [fire, net]

theorem revoked_blocks_release {m : Place R → ℕ} (conserved : Conserved m)
    (revoked : 1 ≤ m .revoked) : ¬Enabled net m .release := by
  intro enabled
  have available : 1 ≤ m .live := enabled .live
  have := conserved.authority
  omega

theorem no_release_after_revocation {m n : Place R → ℕ} {word : List (Action R)}
    (run : Runs net m word n) (conserved : Conserved m) (revoked : 1 ≤ m .revoked) :
    ¬Enabled net n .release :=
  revoked_blocks_release (runs_conserved run conserved) (revoked_persistent run revoked)

theorem identity_consumed_persistent {m n : Place R → ℕ} {word : List (Action R)}
    (run : Runs net m word n) (consumed : m .unreaped = 0) : n .unreaped = 0 := by
  induction run with
  | nil => exact consumed
  | cons a enabled _ ih =>
    apply ih
    have available := enabled .unreaped
    cases a <;> simp_all [fire, net]

theorem consumed_blocks_signal {m : Place R → ℕ} (consumed : m .unreaped = 0) :
    ¬Enabled net m .signal := by
  intro enabled
  have := enabled .unreaped
  simp [net, consumed] at this

theorem no_signal_after_reap {m n : Place R → ℕ} {word : List (Action R)}
    (run : Runs net m word n) (conserved : Conserved m) (reaped : 1 ≤ m .reaped) :
    ¬Enabled net n .signal := by
  have consumed : m .unreaped = 0 := by have := conserved.identity; omega
  exact consumed_blocks_signal (identity_consumed_persistent run consumed)

theorem no_signal_after_identity_loss {m n : Place R → ℕ} {word : List (Action R)}
    (run : Runs net m word n) (conserved : Conserved m) (lost : 1 ≤ m .lost) :
    ¬Enabled net n .signal := by
  have consumed : m .unreaped = 0 := by have := conserved.identity; omega
  exact consumed_blocks_signal (identity_consumed_persistent run consumed)

theorem failure_retains {m : Place R → ℕ} (conserved : Conserved m)
    (enabled : Enabled net m .fail) :
    fire net m .fail enabled .retained = 1 ∧
      fire net m .fail enabled .completed = 0 ∧
      (∀ r, fire net m .fail enabled (.pending r) = m (.pending r) ∧
        fire net m .fail enabled (.settled r) = m (.settled r)) ∧
      fire net m .fail enabled .unreaped = m .unreaped := by
  have cleaning : 1 ≤ m .cleaning := enabled .cleaning
  have := conserved.phase
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [fire, net, Nat.sub_zero]
    omega
  · simp only [fire, net, Nat.sub_zero, Nat.add_zero]
    omega
  · intro r
    simp [fire, net]
  · simp [fire, net]

theorem retry_preserves_obligations {m : Place R → ℕ} (enabled : Enabled net m .retry) :
    (∀ r, fire net m .retry enabled (.pending r) = m (.pending r) ∧
      fire net m .retry enabled (.settled r) = m (.settled r)) ∧
      fire net m .retry enabled .unreaped = m .unreaped := by
  exact ⟨fun _ => ⟨by simp [fire, net], by simp [fire, net]⟩, by simp [fire, net]⟩

theorem pending_blocks_completion {m : Place R → ℕ} (conserved : Conserved m)
    (r : R) (pending : 1 ≤ m (.pending r)) : ¬Enabled net m .complete := by
  intro enabled
  have := enabled (.settled r)
  have := conserved.obligations r
  simp only [net] at *
  omega

private theorem reaped_mono {m : Place R → ℕ} {a : Action R}
    (enabled : Enabled net m a) : m .reaped ≤ fire net m a enabled .reaped := by
  cases a with
  | complete => simp only [fire, net]; omega
  | _ => simp [fire, net]

private theorem settled_mono {m : Place R → ℕ} {a : Action R}
    (enabled : Enabled net m a) (r : R) :
    m (.settled r) ≤ fire net m a enabled (.settled r) := by
  cases a with
  | settle s => by_cases same : s = r <;> simp [fire, net, same]
  | complete => simp only [fire, net]; omega
  | _ => simp [fire, net]

private def CompletedSound (m : Place R → ℕ) : Prop :=
  1 ≤ m .completed → 1 ≤ m .reaped ∧ ∀ r, 1 ≤ m (.settled r)

private theorem fire_completed_sound {m : Place R → ℕ} {a : Action R}
    (enabled : Enabled net m a) (sound : CompletedSound m) :
    CompletedSound (fire net m a enabled) := by
  intro completed
  have prerequisites : 1 ≤ m .reaped ∧ ∀ r, 1 ≤ m (.settled r) := by
    cases a with
    | complete => exact ⟨enabled .reaped, fun r => enabled (.settled r)⟩
    | _ => apply sound; simpa [fire, net] using completed
  exact ⟨Nat.le_trans prerequisites.1 (reaped_mono enabled),
    fun r => Nat.le_trans (prerequisites.2 r) (settled_mono enabled r)⟩

private theorem runs_completed_sound {m n : Place R → ℕ} {word : List (Action R)}
    (run : Runs net m word n) (sound : CompletedSound m) : CompletedSound n := by
  induction run with
  | nil => exact sound
  | cons _ enabled _ ih => exact ih (fire_completed_sound enabled sound)

theorem completed_requires {m : Place R → ℕ} (reachable : Reachable net m)
    (completed : 1 ≤ m .completed) :
    m .unreaped = 0 ∧ m .reaped = 1 ∧
      ∀ r, m (.pending r) = 0 ∧ m (.settled r) = 1 := by
  have sound : CompletedSound m := by
    obtain ⟨_, run⟩ := reachable
    exact runs_completed_sound run (by simp [CompletedSound, net])
  obtain ⟨reaped, settled⟩ := sound completed
  have conserved := reachable_conserved reachable
  have identity := conserved.identity
  refine ⟨by omega, by omega, ?_⟩
  intro r
  have := conserved.obligations r
  have := settled r
  omega

theorem identity_loss_blocks_completion {m n : Place R → ℕ} {word : List (Action R)}
    (run : Runs net m word n) (conserved : Conserved m) (lost : 1 ≤ m .lost) :
    ¬Enabled net n .complete := by
  have stillLost : 1 ≤ n .lost := by
    clear conserved
    induction run with
    | nil => exact lost
    | cons a enabled _ ih =>
      apply ih
      cases a <;> simp_all [fire, net]
  intro enabled
  have := enabled .reaped
  have := (runs_conserved run conserved).identity
  simp only [net] at *
  omega

theorem settlements_joint {m : Place R → ℕ} {r s : R} (distinct : r ≠ s)
    (first : Enabled net m (.settle r)) (second : Enabled net m (.settle s)) :
    JointlyEnabled net m (.settle r) (.settle s) := by
  intro p
  cases p with
  | pending t =>
    have left := first (.pending t)
    have right := second (.pending t)
    by_cases rt : r = t <;> by_cases st : s = t <;> simp_all [net]
  | _ => simp [net]

theorem settlements_commute {m : Place R → ℕ} {r s : R} (distinct : r ≠ s)
    (first : Enabled net m (.settle r)) (second : Enabled net m (.settle s)) :
    ∃ n, Runs net m [.settle r, .settle s] n ∧ Runs net m [.settle s, .settle r] n := by
  exact (settlements_joint distinct first second).runs

end Minerva.Integration.PetriCleanup

/-- info: 'Minerva.Integration.PetriCleanup.initial_conserved' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanup.initial_conserved

/-- info: 'Minerva.Integration.PetriCleanup.fire_conserved' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanup.fire_conserved

/-- info: 'Minerva.Integration.PetriCleanup.runs_conserved' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanup.runs_conserved

/-- info: 'Minerva.Integration.PetriCleanup.reachable_conserved' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanup.reachable_conserved

/-- info: 'Minerva.Integration.PetriCleanup.conserved_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanup.conserved_bound

/-- info: 'Minerva.Integration.PetriCleanup.safe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanup.safe

/-- info: 'Minerva.Integration.PetriCleanup.release_enabled_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanup.release_enabled_iff

/-- info: 'Minerva.Integration.PetriCleanup.complete_enabled_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanup.complete_enabled_iff

/-- info: 'Minerva.Integration.PetriCleanup.release_revoke_conflict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanup.release_revoke_conflict

/-- info: 'Minerva.Integration.PetriCleanup.completion_failure_conflict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanup.completion_failure_conflict

/-- info: 'Minerva.Integration.PetriCleanup.retained_blocks_completion' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanup.retained_blocks_completion

/-- info: 'Minerva.Integration.PetriCleanup.revoked_persistent' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanup.revoked_persistent

/-- info: 'Minerva.Integration.PetriCleanup.revoked_blocks_release' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanup.revoked_blocks_release

/-- info: 'Minerva.Integration.PetriCleanup.no_release_after_revocation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanup.no_release_after_revocation

/-- info: 'Minerva.Integration.PetriCleanup.identity_consumed_persistent' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanup.identity_consumed_persistent

/-- info: 'Minerva.Integration.PetriCleanup.consumed_blocks_signal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanup.consumed_blocks_signal

/-- info: 'Minerva.Integration.PetriCleanup.no_signal_after_reap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanup.no_signal_after_reap

/-- info: 'Minerva.Integration.PetriCleanup.no_signal_after_identity_loss' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanup.no_signal_after_identity_loss

/-- info: 'Minerva.Integration.PetriCleanup.failure_retains' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanup.failure_retains

/-- info: 'Minerva.Integration.PetriCleanup.retry_preserves_obligations' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanup.retry_preserves_obligations

/-- info: 'Minerva.Integration.PetriCleanup.pending_blocks_completion' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanup.pending_blocks_completion

/-- info: 'Minerva.Integration.PetriCleanup.completed_requires' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanup.completed_requires

/-- info: 'Minerva.Integration.PetriCleanup.identity_loss_blocks_completion' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanup.identity_loss_blocks_completion

/-- info: 'Minerva.Integration.PetriCleanup.settlements_joint' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanup.settlements_joint

/-- info: 'Minerva.Integration.PetriCleanup.settlements_commute' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanup.settlements_commute

/-- info: 'Minerva.Integration.PetriCleanup.preset_nonempty' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanup.preset_nonempty
