import MinervaOrder.SpineReplacementChecked
import MinervaOrder.SpinePassageProgress
import MinervaOrder.SpinePassageObservation

/-!
# Replacement and progress separators

The fixtures exercise actual continuations, terminal data, witness polarity,
and the difference between possible and inevitable completion.
-/

namespace MinervaOrder.Spine.ReplacementExamples

open ReplacementChecked

def fork : LTS (Fin 3) Unit := ⟨fun s _ t => s = 0 ∧ (t = 1 ∨ t = 2)⟩

def forkEdges : Checked.Enumerator fork where
  successors s := if s = 0 then {((), 1), ((), 2)} else ∅
  exact := by
    intro s a t
    cases a
    by_cases hs : s = 0 <;> simp [fork, hs]

def line : LTS (Fin 2) Unit := ⟨fun s _ t => s = 0 ∧ t = 1⟩

def lineEdges : Checked.Enumerator line where
  successors s := if s = 0 then {((), 1)} else ∅
  exact := by
    intro s a t
    cases a
    by_cases hs : s = 0 <;> simp [line, hs]

def constantObservation {S : Type*} (value : Bool) : Observation S Unit Bool :=
  ⟨fun _ => (), fun _ => value⟩

def merge : Candidate (Fin 3) (Fin 2) 2 := ⟨fun s => if s = 0 then 0 else 1, id⟩

theorem nontrivial_merge_accepted :
    (check forkEdges lineEdges (constantObservation false) (constantObservation false)
      merge 0 0 ⟨5, 3⟩).verdict = .accepted := by decide

theorem mismatched_terminal_value_rejected :
    (check forkEdges lineEdges ⟨fun _ => (), fun s => s == 2⟩ (constantObservation false)
      merge 0 0 ⟨5, 3⟩).verdict = .rejected := by decide

theorem mismatched_state_observation_rejected :
    (check forkEdges lineEdges ⟨fun s => s == 0, fun _ => false⟩
      ⟨fun _ => false, fun _ => false⟩ merge 0 0 ⟨5, 3⟩).verdict = .rejected := by decide

def missing : LTS (Fin 2) Unit := ⟨fun _ _ _ => False⟩

def missingEdges : Checked.Enumerator missing := ⟨fun _ => ∅, by simp [missing]⟩

theorem missing_continuation_rejected :
    (check forkEdges missingEdges (constantObservation false) (constantObservation false)
      merge 0 0 ⟨5, 2⟩).verdict = .rejected := by decide

theorem resource_refusal :
    (check forkEdges lineEdges (constantObservation false) (constantObservation false)
      merge 0 0 ⟨4, 3⟩).verdict = .unknown .nodes ∧
    (check forkEdges lineEdges (constantObservation false) (constantObservation false)
      merge 0 0 ⟨5, 2⟩).verdict = .unknown .edges := by
  constructor <;> decide

def separated : Candidate (Fin 2) (Fin 2) 4 :=
  ⟨fun s => ⟨s.val, by omega⟩, fun t => ⟨t.val + 2, by omega⟩⟩

theorem rejected_witness_can_compare_identical_systems :
    (check lineEdges lineEdges (constantObservation false) (constantObservation false)
      separated 0 0 ⟨4, 2⟩).verdict = .rejected ∧
      StrongReplacement line line (constantObservation false) (constantObservation false) Eq := by
  exact ⟨by decide, StrongReplacement.refl _ _⟩

def loopExit : LTS Bool Unit := ⟨fun s _ _ => s = false⟩

theorem loop_exit_futureMay : loopExit.FutureMay false := by
  intro t _
  cases t with
  | false => exact ⟨true, LTS.Reach.single (a := ()) rfl, by intro _ _ h; cases h⟩
  | true => exact ⟨true, LTS.Reach.refl _ _, by intro _ _ h; cases h⟩

theorem loop_exit_not_mustComplete : ¬loopExit.MustComplete false := by
  intro h
  apply (LTS.mustComplete_iff_no_infinite _ _).mp h
  exact ⟨⟨fun _ => false, rfl, fun _ => ⟨(), rfl⟩⟩⟩

theorem quiescence_does_not_handoff :
    ¬(Passage.system loopExit missing (fun _ => false) (fun _ => 0)).step
      (.upstream false) .handoff (.downstream false 0) := by
  intro h
  cases h with
  | handoff ht => exact ht () false rfl

def stopped : LTS Bool Unit := ⟨fun _ _ _ => False⟩

private theorem stopped_outcomes (s : Bool) : stopped.outcomes id s = {s} := by
  ext o
  constructor
  · rintro ⟨z, hz, _, rfl⟩
    have heq : s = z := by
      induction hz with
      | refl => rfl
      | tail _ hm _ => exact False.elim hm.choose_spec
    exact heq.symm
  · intro ho
    have heq : o = s := ho
    subst o
    exact ⟨s, LTS.Reach.refl _ _, by intro _ _ h; exact h, rfl⟩

theorem wrong_receiver_changes_outcomes :
    (Passage.system stopped stopped id id).outcomes (Passage.jointOutput id) (.upstream false) ≠
      (Passage.system stopped stopped id Bool.not).outcomes (Passage.jointOutput id)
        (.upstream false) := by
  intro h
  have hm : some (false, false) ∈
      (Passage.system stopped stopped id id).outcomes (Passage.jointOutput id)
        (.upstream false) := by
    rw [Passage.mem_joint_outcomes_iff, stopped_outcomes, stopped_outcomes]
    exact ⟨rfl, rfl⟩
  rw [h, Passage.mem_joint_outcomes_iff, stopped_outcomes] at hm
  have hb : false ∈ stopped.outcomes id true := hm.2
  rw [stopped_outcomes] at hb
  cases hb

def loop : LTS Unit Unit := ⟨fun _ _ _ => True⟩

private theorem loop_never_completes : ¬loop.HasCompletion () := by
  rintro ⟨z, _, ht⟩
  exact ht () () trivial

theorem noncompleting_receiver_masks_sender :
    stopped.outcomes id false ≠ stopped.outcomes id true ∧
    (Passage.system stopped loop id (fun _ => ())).outcomes
      (Passage.jointOutput (fun _ => ())) (.upstream false) =
    (Passage.system stopped loop id (fun _ => ())).outcomes
      (Passage.jointOutput (fun _ => ())) (.upstream true) := by
  constructor
  · rw [stopped_outcomes, stopped_outcomes]
    intro h
    have hm : false ∈ ({true} : Set Bool) := h ▸ Set.mem_singleton false
    cases hm
  · rw [Passage.joint_outcomes_eq_iff_completingInputs]
    ext o
    exact iff_of_false (fun h => loop_never_completes h.2)
      (fun h => loop_never_completes h.2)

theorem delayed_choice_cannot_be_replaced :
    ¬∃ R, StrongReplacement Counter.branchLate Counter.branchEarly
      (constantObservation false) (constantObservation false) R ∧ R 0 0 := by
  rintro ⟨R, h, hr⟩
  exact Counter.traces_not_branching.2.1.apart.not_bisimilar ⟨R, h.bisimulation, hr⟩

end MinervaOrder.Spine.ReplacementExamples

/-- info: 'MinervaOrder.Spine.ReplacementExamples.nontrivial_merge_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.ReplacementExamples.nontrivial_merge_accepted

/-- info: 'MinervaOrder.Spine.ReplacementExamples.mismatched_terminal_value_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.ReplacementExamples.mismatched_terminal_value_rejected

/-- info: 'MinervaOrder.Spine.ReplacementExamples.mismatched_state_observation_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.ReplacementExamples.mismatched_state_observation_rejected

/-- info: 'MinervaOrder.Spine.ReplacementExamples.missing_continuation_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.ReplacementExamples.missing_continuation_rejected

/-- info: 'MinervaOrder.Spine.ReplacementExamples.resource_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.ReplacementExamples.resource_refusal

/-- info: 'MinervaOrder.Spine.ReplacementExamples.rejected_witness_can_compare_identical_systems' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.ReplacementExamples.rejected_witness_can_compare_identical_systems

/-- info: 'MinervaOrder.Spine.ReplacementExamples.loop_exit_futureMay' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.ReplacementExamples.loop_exit_futureMay

/-- info: 'MinervaOrder.Spine.ReplacementExamples.loop_exit_not_mustComplete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.ReplacementExamples.loop_exit_not_mustComplete

/-- info: 'MinervaOrder.Spine.ReplacementExamples.quiescence_does_not_handoff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.ReplacementExamples.quiescence_does_not_handoff

/-- info: 'MinervaOrder.Spine.ReplacementExamples.wrong_receiver_changes_outcomes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.ReplacementExamples.wrong_receiver_changes_outcomes

/-- info: 'MinervaOrder.Spine.ReplacementExamples.noncompleting_receiver_masks_sender' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.ReplacementExamples.noncompleting_receiver_masks_sender

/-- info: 'MinervaOrder.Spine.ReplacementExamples.delayed_choice_cannot_be_replaced' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.ReplacementExamples.delayed_choice_cannot_be_replaced
