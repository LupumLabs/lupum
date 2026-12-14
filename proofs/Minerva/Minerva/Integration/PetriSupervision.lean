import Minerva.Integration.PetriAdmission
import Minerva.Integration.PetriCleanup

/-!
# Admission and cleanup of one blocked child

Release and pre-start cancellation advance both protocols atomically. Other
actions advance only their owning protocol. The disjoint places retain each
protocol's resources; they do not mint a second native execution authority.
Readiness is historical, while cleanup's live token can be revoked.
-/

namespace Minerva.Integration.PetriSupervision

open MinervaOrder.PetriNet

variable {A C : Type*} [DecidableEq A] [DecidableEq C]

abbrev Place (A C : Type*) := PetriAdmission.Place A ⊕ PetriCleanup.Place C

abbrev Action (A C : Type*) := A ⊕ PetriCleanup.Action C

def admissionAction : Action A C → Option (PetriAdmission.Action A)
  | .inl r => some (.acknowledge r)
  | .inr .release => some .release
  | .inr .cancel => some .cancel
  | .inr _ => none

def cleanupAction : Action A C → Option (PetriCleanup.Action C)
  | .inl _ => none
  | .inr a => some a

def admission (m : Place A C → ℕ) : PetriAdmission.Place A → ℕ := m ∘ Sum.inl

def cleanup (m : Place A C → ℕ) : PetriCleanup.Place C → ℕ := m ∘ Sum.inr

def net : Net (Place A C) (Action A C) where
  pre
    | .inl p, a => (admissionAction a).elim 0 (PetriAdmission.net.pre p)
    | .inr p, .inr a => PetriCleanup.net.pre p a
    | .inr _, .inl _ => 0
  post
    | .inl p, a => (admissionAction a).elim 0 (PetriAdmission.net.post p)
    | .inr p, .inr a => PetriCleanup.net.post p a
    | .inr _, .inl _ => 0
  initial := Sum.elim PetriAdmission.net.initial PetriCleanup.net.initial

theorem enabled_iff (m : Place A C → ℕ) (a : Action A C) :
    Enabled net m a ↔
      (∀ b ∈ admissionAction a, Enabled PetriAdmission.net (admission m) b) ∧
      (∀ b ∈ cleanupAction a, Enabled PetriCleanup.net (cleanup m) b) := by
  cases a with
  | inl r => simp [Enabled, net, admissionAction, cleanupAction, admission, Sum.forall]
  | inr a => cases a <;>
      simp [Enabled, net, admissionAction, cleanupAction, admission, cleanup, Sum.forall]

private theorem admission_fire {m : Place A C → ℕ} {a : Action A C}
    (enabled : Enabled net m a) :
    admission (fire net m a enabled) =
      match h : admissionAction a with
      | none => admission m
      | some b => fire PetriAdmission.net (admission m) b
          ((enabled_iff m a).mp enabled |>.1 b (by simp [h])) := by
  funext p
  cases a with
  | inl r => rfl
  | inr a => cases a <;> simp [admission, fire, net, admissionAction]

private theorem cleanup_fire {m : Place A C → ℕ} {a : Action A C}
    (enabled : Enabled net m a) :
    cleanup (fire net m a enabled) =
      match h : cleanupAction a with
      | none => cleanup m
      | some b => fire PetriCleanup.net (cleanup m) b
          ((enabled_iff m a).mp enabled |>.2 b (by simp [h])) := by
  funext p
  cases a <;> simp [cleanup, fire, net, cleanupAction]

theorem runs_admission {m n : Place A C → ℕ} {word : List (Action A C)}
    (run : Runs net m word n) :
    Runs PetriAdmission.net (admission m) (word.filterMap admissionAction) (admission n) := by
  induction run with
  | nil => exact .nil _
  | cons a enabled _ ih =>
    rw [List.filterMap_cons]
    rw [admission_fire enabled] at ih
    split at ih <;> rename_i h
    · simpa [h] using ih
    · simp only [h]
      exact .cons _ ((enabled_iff _ _).mp enabled |>.1 _ (by simp [h])) ih

theorem runs_cleanup {m n : Place A C → ℕ} {word : List (Action A C)}
    (run : Runs net m word n) :
    Runs PetriCleanup.net (cleanup m) (word.filterMap cleanupAction) (cleanup n) := by
  induction run with
  | nil => exact .nil _
  | cons a enabled _ ih =>
    rw [List.filterMap_cons]
    rw [cleanup_fire enabled] at ih
    split at ih <;> rename_i h
    · simpa [h] using ih
    · simp only [h]
      exact .cons _ ((enabled_iff _ _).mp enabled |>.2 _ (by simp [h])) ih

theorem reachable_admission {m : Place A C → ℕ} (reachable : Reachable net m) :
    Reachable PetriAdmission.net (admission m) := by
  obtain ⟨word, run⟩ := reachable
  exact ⟨word.filterMap admissionAction, runs_admission run⟩

theorem reachable_cleanup {m : Place A C → ℕ} (reachable : Reachable net m) :
    Reachable PetriCleanup.net (cleanup m) := by
  obtain ⟨word, run⟩ := reachable
  exact ⟨word.filterMap cleanupAction, runs_cleanup run⟩

def Conserved (m : Place A C → ℕ) : Prop :=
  PetriAdmission.Conserved (admission m) ∧ PetriCleanup.Conserved (cleanup m)

theorem initial_conserved : Conserved (net (A := A) (C := C)).initial :=
  ⟨PetriAdmission.initial_conserved, PetriCleanup.initial_conserved⟩

theorem fire_conserved {m : Place A C → ℕ} {a : Action A C}
    (conserved : Conserved m) (enabled : Enabled net m a) :
    Conserved (fire net m a enabled) := by
  constructor
  · rw [admission_fire enabled]
    split
    · exact conserved.1
    · exact PetriAdmission.fire_conserved conserved.1 _
  · rw [cleanup_fire enabled]
    split
    · exact conserved.2
    · exact PetriCleanup.fire_conserved conserved.2 _

theorem reachable_conserved {m : Place A C → ℕ} (reachable : Reachable net m) :
    Conserved m :=
  ⟨PetriAdmission.reachable_conserved (reachable_admission reachable),
    PetriCleanup.reachable_conserved (reachable_cleanup reachable)⟩

omit [DecidableEq A] [DecidableEq C] in
theorem conserved_bound {m : Place A C → ℕ} (conserved : Conserved m) (p : Place A C) :
    m p ≤ 1 := by
  cases p with
  | inl p => exact PetriAdmission.conserved_bound conserved.1 p
  | inr p => exact PetriCleanup.conserved_bound conserved.2 p

theorem safe : Safe (net (A := A) (C := C)) :=
  fun _ reachable p => conserved_bound (reachable_conserved reachable) p

/-- Neither protocol can decide while the other remains at startup. -/
theorem decisions_synchronized {m : Place A C → ℕ} (reachable : Reachable net m) :
    admission m .undecided = cleanup m .starting := by
  obtain ⟨word, run⟩ := reachable
  suffices ∀ {m n : Place A C → ℕ} {word}, Runs net m word n →
      admission m .undecided = cleanup m .starting →
      admission n .undecided = cleanup n .starting from this run rfl
  intro m n word run same
  induction run with
  | nil => exact same
  | cons a enabled _ ih =>
    apply ih
    cases a with
    | inl r => simp_all [admission, cleanup, fire, net, admissionAction, PetriAdmission.net, PetriCleanup.net]
    | inr a => cases a <;> simp_all [admission, cleanup, fire, net, admissionAction, PetriAdmission.net, PetriCleanup.net]

theorem release_enabled_iff (m : Place A C → ℕ) :
    Enabled net m (.inr .release) ↔
      1 ≤ admission m .undecided ∧ (∀ r, 1 ≤ admission m (.ready r)) ∧
      1 ≤ cleanup m .starting ∧ 1 ≤ cleanup m .live := by
  simp [enabled_iff, admissionAction, cleanupAction,
    PetriAdmission.release_enabled_iff, PetriCleanup.release_enabled_iff, and_assoc]

theorem no_release_after_decision {m n : Place A C → ℕ} {word : List (Action A C)}
    (run : Runs net m word n) (conserved : Conserved m)
    (decided : 1 ≤ admission m .released + admission m .cancelled) :
    ¬Enabled net n (.inr .release) ∧ ¬Enabled net n (.inr .cancel) := by
  have blocked := PetriAdmission.decided_blocks_future (runs_admission run) conserved.1 decided
  exact ⟨fun h => blocked.1 ((enabled_iff _ _).mp h |>.1 _ (by rfl)),
    fun h => blocked.2 ((enabled_iff _ _).mp h |>.1 _ (by rfl))⟩

theorem no_release_after_revocation {m n : Place A C → ℕ} {word : List (Action A C)}
    (run : Runs net m word n) (conserved : Conserved m) (revoked : 1 ≤ cleanup m .revoked) :
    ¬Enabled net n (.inr .release) := by
  intro enabled
  exact PetriCleanup.no_release_after_revocation (runs_cleanup run) conserved.2 revoked
    ((enabled_iff _ _).mp enabled |>.2 _ (by rfl))

theorem no_signal_after_reap {m n : Place A C → ℕ} {word : List (Action A C)}
    (run : Runs net m word n) (conserved : Conserved m) (reaped : 1 ≤ cleanup m .reaped) :
    ¬Enabled net n (.inr .signal) := by
  intro enabled
  exact PetriCleanup.no_signal_after_reap (runs_cleanup run) conserved.2 reaped
    ((enabled_iff _ _).mp enabled |>.2 _ (by rfl))

theorem no_signal_after_identity_loss {m n : Place A C → ℕ} {word : List (Action A C)}
    (run : Runs net m word n) (conserved : Conserved m) (lost : 1 ≤ cleanup m .lost) :
    ¬Enabled net n (.inr .signal) := by
  intro enabled
  exact PetriCleanup.no_signal_after_identity_loss (runs_cleanup run) conserved.2 lost
    ((enabled_iff _ _).mp enabled |>.2 _ (by rfl))

theorem retained_blocks_completion {m : Place A C → ℕ} (conserved : Conserved m)
    (retained : 1 ≤ cleanup m .retained) : ¬Enabled net m (.inr .complete) := by
  intro enabled
  exact PetriCleanup.retained_blocks_completion conserved.2 retained
    ((enabled_iff _ _).mp enabled |>.2 _ (by rfl))

theorem retry_preserves_obligations {m : Place A C → ℕ}
    (enabled : Enabled net m (.inr .retry)) :
    admission (fire net m (.inr .retry) enabled) = admission m ∧
      (∀ r, cleanup (fire net m (.inr .retry) enabled) (.pending r) = cleanup m (.pending r) ∧
        cleanup (fire net m (.inr .retry) enabled) (.settled r) = cleanup m (.settled r)) ∧
      cleanup (fire net m (.inr .retry) enabled) .unreaped = cleanup m .unreaped := by
  simp [admission, cleanup, Function.comp_def, fire, net, admissionAction, PetriCleanup.net]

theorem completed_requires {m : Place A C → ℕ} (reachable : Reachable net m)
    (completed : 1 ≤ cleanup m .completed) :
    cleanup m .unreaped = 0 ∧ cleanup m .reaped = 1 ∧
      ∀ r, cleanup m (.pending r) = 0 ∧ cleanup m (.settled r) = 1 :=
  PetriCleanup.completed_requires (reachable_cleanup reachable) completed

/-- A late setup report does not serialize independent cleanup work. -/
theorem acknowledgement_settlement_commute {m : Place A C → ℕ} (r : A) (s : C)
    (ack : Enabled net m (.inl r)) (settle : Enabled net m (.inr (.settle s))) :
    ∃ n, Runs net m [.inl r, .inr (.settle s)] n ∧
      Runs net m [.inr (.settle s), .inl r] n := by
  apply JointlyEnabled.runs
  intro p
  cases p with
  | inl p => simpa [net, admissionAction] using ack (.inl p)
  | inr p => simpa [net, admissionAction] using settle (.inr p)

end Minerva.Integration.PetriSupervision

/-- info: 'Minerva.Integration.PetriSupervision.enabled_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriSupervision.enabled_iff

/-- info: 'Minerva.Integration.PetriSupervision.runs_admission' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriSupervision.runs_admission

/-- info: 'Minerva.Integration.PetriSupervision.runs_cleanup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriSupervision.runs_cleanup

/-- info: 'Minerva.Integration.PetriSupervision.reachable_admission' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriSupervision.reachable_admission

/-- info: 'Minerva.Integration.PetriSupervision.reachable_cleanup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriSupervision.reachable_cleanup

/-- info: 'Minerva.Integration.PetriSupervision.initial_conserved' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriSupervision.initial_conserved

/-- info: 'Minerva.Integration.PetriSupervision.fire_conserved' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriSupervision.fire_conserved

/-- info: 'Minerva.Integration.PetriSupervision.reachable_conserved' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriSupervision.reachable_conserved

/-- info: 'Minerva.Integration.PetriSupervision.conserved_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriSupervision.conserved_bound

/-- info: 'Minerva.Integration.PetriSupervision.safe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriSupervision.safe

/-- info: 'Minerva.Integration.PetriSupervision.decisions_synchronized' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriSupervision.decisions_synchronized

/-- info: 'Minerva.Integration.PetriSupervision.release_enabled_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriSupervision.release_enabled_iff

/-- info: 'Minerva.Integration.PetriSupervision.no_release_after_decision' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriSupervision.no_release_after_decision

/-- info: 'Minerva.Integration.PetriSupervision.no_release_after_revocation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriSupervision.no_release_after_revocation

/-- info: 'Minerva.Integration.PetriSupervision.no_signal_after_reap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriSupervision.no_signal_after_reap

/-- info: 'Minerva.Integration.PetriSupervision.no_signal_after_identity_loss' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriSupervision.no_signal_after_identity_loss

/-- info: 'Minerva.Integration.PetriSupervision.retained_blocks_completion' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriSupervision.retained_blocks_completion

/-- info: 'Minerva.Integration.PetriSupervision.retry_preserves_obligations' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriSupervision.retry_preserves_obligations

/-- info: 'Minerva.Integration.PetriSupervision.completed_requires' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriSupervision.completed_requires

/-- info: 'Minerva.Integration.PetriSupervision.acknowledgement_settlement_commute' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriSupervision.acknowledgement_settlement_commute
