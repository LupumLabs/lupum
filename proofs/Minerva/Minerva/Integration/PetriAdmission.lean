import MinervaOrder.PetriSteps

/-!
# A one-shot admission join

Each prerequisite has one pending acknowledgement. Release consumes every ready
token and the same decision token that cancellation consumes. Acknowledgements
may still arrive after cancellation; they cannot restore decision authority.

This net specifies one attempt with monotone prerequisites. Authenticating an
acknowledgement, handling revocation, and refining native effects are separate
obligations. In particular, `released` does not certify completed execution.
-/

namespace Minerva.Integration.PetriAdmission

open MinervaOrder.PetriNet

inductive Place (R : Type*)
  | pending (requirement : R)
  | ready (requirement : R)
  | undecided
  | released
  | cancelled
  deriving DecidableEq

inductive Action (R : Type*)
  | acknowledge (requirement : R)
  | release
  | cancel
  deriving DecidableEq

variable {R : Type*} [DecidableEq R]

def net : Net (Place R) (Action R) where
  pre
    | .pending r, .acknowledge s => if r = s then 1 else 0
    | .ready _, .release => 1
    | .undecided, .release | .undecided, .cancel => 1
    | _, _ => 0
  post
    | .ready r, .acknowledge s => if r = s then 1 else 0
    | .released, .release | .cancelled, .cancel => 1
    | _, _ => 0
  initial
    | .pending _ | .undecided => 1
    | _ => 0

def Conserved (m : Place R → ℕ) : Prop :=
  m .undecided + m .released + m .cancelled = 1 ∧
    ∀ r, m (.pending r) + m (.ready r) + m .released = 1

theorem initial_conserved : Conserved (net (R := R)).initial := by
  exact ⟨rfl, fun _ => rfl⟩

theorem fire_conserved {m : Place R → ℕ} {a : Action R}
    (conserved : Conserved m) (enabled : Enabled net m a) :
    Conserved (fire net m a enabled) := by
  obtain ⟨decision, prerequisites⟩ := conserved
  constructor
  · cases a <;> simp only [fire, net, Nat.sub_zero, Nat.add_zero]
    · exact decision
    · have := enabled .undecided
      simp only [net] at this
      omega
    · have := enabled .undecided
      simp only [net] at this
      omega
  · intro r
    have current := prerequisites r
    cases a with
    | acknowledge s =>
      by_cases same : r = s
      · subst s
        have := enabled (.pending r)
        simp only [net] at this
        simp only [fire, net, Nat.sub_zero, Nat.add_zero]
        omega
      · simpa [fire, net, same] using current
    | release =>
      have := enabled (.ready r)
      simp only [net] at this
      simp only [fire, net, Nat.sub_zero, Nat.add_zero]
      omega
    | cancel => simpa [fire, net] using current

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
  obtain ⟨decision, prerequisites⟩ := conserved
  cases p with
  | pending r => have := prerequisites r; omega
  | ready r => have := prerequisites r; omega
  | undecided => omega
  | released => omega
  | cancelled => omega

theorem safe : Safe (net (R := R)) :=
  fun _ reachable p => conserved_bound (reachable_conserved reachable) p

theorem release_enabled_iff (m : Place R → ℕ) :
    Enabled net m .release ↔ 1 ≤ m .undecided ∧ ∀ r, 1 ≤ m (.ready r) := by
  constructor
  · intro enabled
    exact ⟨enabled .undecided, fun r => enabled (.ready r)⟩
  · rintro ⟨decision, ready⟩ p
    cases p <;> simp_all [net]

theorem cancel_enabled_iff (m : Place R → ℕ) :
    Enabled net m .cancel ↔ 1 ≤ m .undecided := by
  constructor
  · intro enabled
    exact enabled .undecided
  · intro decision p
    cases p <;> simp_all [net]

/-- Coenabled decisions are a conflict, not a concurrent resource step. -/
theorem decisions_not_joint {m : Place R → ℕ} (reachable : Reachable net m) :
    ¬JointlyEnabled net m .release .cancel := by
  intro joint
  have bound := safe m reachable .undecided
  have demand := joint .undecided
  simp only [net] at demand
  omega

theorem decided_blocks {m : Place R → ℕ} (conserved : Conserved m)
    (decided : 1 ≤ m .released + m .cancelled) :
    ¬Enabled net m .release ∧ ¬Enabled net m .cancel := by
  have empty : m .undecided = 0 := by have := conserved.1; omega
  simp [release_enabled_iff, cancel_enabled_iff, empty]

/-- Later acknowledgements cannot recreate a consumed decision token. -/
theorem decision_persistent {m n : Place R → ℕ} {word : List (Action R)}
    (run : Runs net m word n) :
    m .released + m .cancelled ≤ n .released + n .cancelled := by
  induction run with
  | nil => exact Nat.le_refl _
  | cons a enabled tail ih =>
    apply Nat.le_trans ?_ ih
    cases a <;> simp [fire, net]

theorem decided_blocks_future {m n : Place R → ℕ} {word : List (Action R)}
    (run : Runs net m word n) (conserved : Conserved m)
    (decided : 1 ≤ m .released + m .cancelled) :
    ¬Enabled net n .release ∧ ¬Enabled net n .cancel :=
  decided_blocks (runs_conserved run conserved)
    (Nat.le_trans decided (decision_persistent run))

theorem decision_excludes_later {m n : Place R → ℕ} {a : Action R}
    {word : List (Action R)} (conserved : Conserved m)
    (decision : a = .release ∨ a = .cancel) (enabled : Enabled net m a)
    (tail : Runs net (fire net m a enabled) word n) :
    ¬Enabled net n .release ∧ ¬Enabled net n .cancel := by
  apply decided_blocks_future tail (fire_conserved conserved enabled)
  rcases decision with rfl | rfl <;> simp only [fire, net, Nat.sub_zero, Nat.add_zero] <;> omega

theorem acknowledgements_joint {m : Place R → ℕ} {r s : R} (distinct : r ≠ s)
    (left : Enabled net m (.acknowledge r)) (right : Enabled net m (.acknowledge s)) :
    JointlyEnabled net m (.acknowledge r) (.acknowledge s) := by
  intro p
  cases p with
  | pending t =>
    have l := left (.pending t)
    have h := right (.pending t)
    by_cases tr : t = r <;> by_cases ts : t = s <;> simp_all [net]
  | ready | undecided | released | cancelled => simp [net]

/-- Readiness work may be reordered without imposing a global startup sequence. -/
theorem acknowledgements_commute {m : Place R → ℕ} {r s : R} (distinct : r ≠ s)
    (left : Enabled net m (.acknowledge r)) (right : Enabled net m (.acknowledge s)) :
    ∃ n, Runs net m [.acknowledge r, .acknowledge s] n ∧
      Runs net m [.acknowledge s, .acknowledge r] n :=
  (acknowledgements_joint distinct left right).runs

end Minerva.Integration.PetriAdmission

/-- info: 'Minerva.Integration.PetriAdmission.initial_conserved' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriAdmission.initial_conserved

/-- info: 'Minerva.Integration.PetriAdmission.fire_conserved' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriAdmission.fire_conserved

/-- info: 'Minerva.Integration.PetriAdmission.runs_conserved' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriAdmission.runs_conserved

/-- info: 'Minerva.Integration.PetriAdmission.reachable_conserved' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriAdmission.reachable_conserved

/-- info: 'Minerva.Integration.PetriAdmission.conserved_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriAdmission.conserved_bound

/-- info: 'Minerva.Integration.PetriAdmission.safe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriAdmission.safe

/-- info: 'Minerva.Integration.PetriAdmission.release_enabled_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriAdmission.release_enabled_iff

/-- info: 'Minerva.Integration.PetriAdmission.cancel_enabled_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriAdmission.cancel_enabled_iff

/-- info: 'Minerva.Integration.PetriAdmission.decisions_not_joint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriAdmission.decisions_not_joint

/-- info: 'Minerva.Integration.PetriAdmission.decided_blocks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriAdmission.decided_blocks

/-- info: 'Minerva.Integration.PetriAdmission.decision_persistent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriAdmission.decision_persistent

/-- info: 'Minerva.Integration.PetriAdmission.decided_blocks_future' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriAdmission.decided_blocks_future

/-- info: 'Minerva.Integration.PetriAdmission.decision_excludes_later' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriAdmission.decision_excludes_later

/-- info: 'Minerva.Integration.PetriAdmission.acknowledgements_joint' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriAdmission.acknowledgements_joint

/-- info: 'Minerva.Integration.PetriAdmission.acknowledgements_commute' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriAdmission.acknowledgements_commute
