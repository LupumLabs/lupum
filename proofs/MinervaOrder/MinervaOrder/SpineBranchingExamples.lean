import MinervaOrder.SpineEvaluation

/-!
# Ongoing hidden activity is a separate contract

Branching transfer alone erases a silent self-loop. Explicit divergence keeps
that behavior observable, while bounded evaluation excludes it altogether.
-/

namespace MinervaOrder.Spine.BranchingExamples

def active : LTS Unit (Option Unit) := ⟨fun _ a _ => a = none⟩

def stopped : LTS Unit (Option Unit) := ⟨fun _ _ _ => False⟩

def idleRun : (active.silent none).InfiniteRun () where
  state _ := ()
  start := rfl
  next _ := ⟨(), rfl⟩

theorem branching_erases_activity :
    BranchingBisimulation active stopped none (fun _ _ => True) := by
  constructor
  · intro p q _ a p' step
    exact ⟨q, q, .refl, trivial, Or.inl ⟨step, rfl⟩, trivial⟩
  · intro q p _ a q' step
    cases step

theorem divergence_retains_activity :
    ¬ExplicitDivergence active stopped none (fun _ _ => True) := by
  intro witness
  obtain ⟨run, _⟩ := witness (p := ()) (q := ()) trivial idleRun (fun _ => trivial)
  obtain ⟨_, impossible⟩ := run.next 0
  exact impossible

theorem matched_activity :
    DivergencePreservingBisimulation active active none (fun _ _ => True) where
  branching := by
    constructor <;> intro p q _ a p' step
    all_goals exact ⟨q, q, .refl, trivial, Or.inr step, trivial⟩
  forward := by
    intro p q _ _ _
    cases q
    exact ⟨idleRun, fun _ _ => trivial⟩
  backward := by
    intro p q _ _ _
    cases q
    exact ⟨idleRun, fun _ _ => trivial⟩

theorem activity_is_not_bounded_evaluation (source : LTS Unit Unit) :
    ¬Nonempty (Evaluation active source) := by
  rintro ⟨E⟩
  exact Nat.lt_irrefl _ (E.silent (z := ()) (z' := ()) rfl).2

end MinervaOrder.Spine.BranchingExamples

/-- info: 'MinervaOrder.Spine.BranchingExamples.branching_erases_activity' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.BranchingExamples.branching_erases_activity

/-- info: 'MinervaOrder.Spine.BranchingExamples.divergence_retains_activity' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.BranchingExamples.divergence_retains_activity

/-- info: 'MinervaOrder.Spine.BranchingExamples.matched_activity' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.BranchingExamples.matched_activity

/-- info: 'MinervaOrder.Spine.BranchingExamples.activity_is_not_bounded_evaluation' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.BranchingExamples.activity_is_not_bounded_evaluation

/-- info: 'MinervaOrder.Spine.BranchingExamples.idleRun' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.BranchingExamples.idleRun
