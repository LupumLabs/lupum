import DependentPayload.Sequential.Execution
import Vav.SequentialNormalization

/-! Each admitted reduction constructs a represented target; admission budgets remain separate. -/

namespace DependentPayload.Sequential

open Aeneas Aeneas.Std Result dependent_sequential Vav.Sequential

theorem step_realize {arity : Nat} {i j : RetainedSource.Stage}
    {p q : RetainedSource.Command arity i j} (step : Step p q)
    {source : Source} (rep : Represents source p) : ∃ target, Represents target q := by
  induction step generalizing source with
  | identity_left =>
      cases rep with
      | sequence hp hq => exact ⟨_, hq⟩
  | identity_right =>
      cases rep with
      | sequence hp hq => exact ⟨_, hp⟩
  | associate =>
      cases rep with
      | sequence hpq hr =>
          cases hpq with
          | sequence hp hq => exact ⟨_, .sequence hp (.sequence hq hr)⟩
  | yes | no | same =>
      cases rep with
      | branch encoded hp hq => first | exact ⟨_, hp⟩ | exact ⟨_, hq⟩
  | guard _ _ step =>
      cases rep with
      | branch encoded hp hq =>
          obtain ⟨raw, encoded⟩ := step.realize encoded
          exact ⟨_, .branch encoded hp hq⟩
  | branch_left _ _ _ ih =>
      cases rep with
      | branch encoded hp hq =>
          obtain ⟨raw, hp⟩ := ih hp
          exact ⟨_, .branch encoded hp hq⟩
  | branch_right _ _ _ ih =>
      cases rep with
      | branch encoded hp hq =>
          obtain ⟨raw, hq⟩ := ih hq
          exact ⟨_, .branch encoded hp hq⟩
  | seq_left _ _ ih =>
      cases rep with
      | sequence hp hq =>
          obtain ⟨raw, hp⟩ := ih hp
          exact ⟨_, .sequence hp hq⟩
  | seq_right _ _ ih =>
      cases rep with
      | sequence hp hq =>
          obtain ⟨raw, hq⟩ := ih hq
          exact ⟨_, .sequence hp hq⟩

theorem steps_realize {arity : Nat} {i j : RetainedSource.Stage}
    {p q : RetainedSource.Command arity i j} (steps : Steps p q)
    {source : Source} (rep : Represents source p) : ∃ target, Represents target q := by
  induction steps with
  | refl => exact ⟨source, rep⟩
  | tail _ step ih => obtain ⟨raw, rep⟩ := ih; exact step_realize step rep

theorem normalization_realized (captures : Slice Bool) {source : Source}
    {p : RetainedSource.Command (captures.val.length + 1) .start .advanced} (rep : Represents source p) :
    ∃ target, Represents target (normal p) ∧ ∀ head remaining,
      Program.run ⟨source, captures⟩ head remaining = Program.run ⟨target, captures⟩ head remaining := by
  obtain ⟨target, represented⟩ := steps_realize (normal_reachable p) rep
  exact ⟨target, represented, fun head remaining =>
    rewrite_execution captures rep represented (normal_reachable p) head remaining⟩

end DependentPayload.Sequential

/-- info: 'DependentPayload.Sequential.step_realize' does not depend on any axioms -/
#guard_msgs in
#print axioms DependentPayload.Sequential.step_realize

/-- info: 'DependentPayload.Sequential.steps_realize' does not depend on any axioms -/
#guard_msgs in
#print axioms DependentPayload.Sequential.steps_realize

/-- info: 'DependentPayload.Sequential.normalization_realized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.normalization_realized
