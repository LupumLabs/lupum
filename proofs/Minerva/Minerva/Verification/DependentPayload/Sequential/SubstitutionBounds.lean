import Minerva.Verification.DependentPayload.Sequential.Substitution

/-! Successful construction bounds the owned target and its subsequent admission. -/

namespace DependentPayload.Sequential.Substitution

open Aeneas Aeneas.Std Result dependent_sequential

theorem enter_bounds {depth remaining d after : Usize}
    (accepted : enterModel depth remaining = (.Ok d, after)) :
    d.val + 1 = depth.val ∧ after.val + 1 = remaining.val := by
  by_cases hd : depth.val = 0
  · simp [enterModel, Dispatcher.enterModel, hd] at accepted
  · by_cases hr : remaining.val = 0
    · simp [enterModel, Dispatcher.enterModel, hd, hr] at accepted
    · simp only [enterModel, Dispatcher.enterModel, hd, hr, ↓reduceIte,
        Prod.mk.injEq, core.result.Result.Ok.injEq] at accepted
      rcases accepted with ⟨rfl, rfl⟩
      simp only [Dispatcher.next_val]
      omega

theorem copy_bounds (g : vav_core.core.Term) (depth remaining after : Usize) (target : vav_core.core.Term)
    (accepted : copyModel g depth remaining = (.Ok target, after)) :
    Dispatcher.guardHeight target ≤ depth.val ∧ after.val + Vav.targetNodes target ≤ remaining.val := by
  induction g generalizing depth remaining after target with
  | Literal | Parameter =>
      obtain ⟨d, s, entered, accepted⟩ := (andThen_ok _ _ _ _).mp accepted
      have bounds := enter_bounds entered
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at accepted
      rcases accepted with ⟨rfl, rfl⟩
      simp only [Dispatcher.guardHeight, Vav.targetNodes]
      omega
  | Choose c y n ihc ihy ihn =>
      obtain ⟨d, s, entered, accepted⟩ := (andThen_ok _ _ _ _).mp accepted
      have bounds := enter_bounds entered
      obtain ⟨c', sc, hc, accepted⟩ := (andThen_ok _ _ _ _).mp accepted
      obtain ⟨y', sy, hy, accepted⟩ := (andThen_ok _ _ _ _).mp accepted
      obtain ⟨n', sn, hn, accepted⟩ := (andThen_ok _ _ _ _).mp accepted
      have hc := ihc d s sc c' hc
      have hy := ihy d sc sy y' hy
      have hn := ihn d sy sn n' hn
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at accepted
      rcases accepted with ⟨rfl, rfl⟩
      simp only [Dispatcher.guardHeight, Vav.targetNodes]
      omega

theorem term_bounds (g : vav_core.core.Term) (replacements : Slice vav_core.core.Term)
    (depth remaining after : Usize) (target : vav_core.core.Term)
    (accepted : termModel g replacements depth remaining = (.Ok target, after)) :
    Dispatcher.guardHeight target ≤ depth.val ∧ after.val + Vav.targetNodes target ≤ remaining.val := by
  induction g generalizing depth remaining after target with
  | Literal =>
      obtain ⟨d, s, entered, accepted⟩ := (andThen_ok _ _ _ _).mp accepted
      have bounds := enter_bounds entered
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at accepted
      rcases accepted with ⟨rfl, rfl⟩
      simp only [Dispatcher.guardHeight, Vav.targetNodes]
      omega
  | Parameter index =>
      obtain ⟨d, s, entered, accepted⟩ := (andThen_ok _ _ _ _).mp accepted
      have bounds := enter_bounds entered
      split at accepted
      · cases accepted
      · have hc := copy_bounds _ depth s after target accepted
        exact ⟨hc.1, by omega⟩
  | Choose c y n ihc ihy ihn =>
      obtain ⟨d, s, entered, accepted⟩ := (andThen_ok _ _ _ _).mp accepted
      have bounds := enter_bounds entered
      obtain ⟨c', sc, hc, accepted⟩ := (andThen_ok _ _ _ _).mp accepted
      obtain ⟨y', sy, hy, accepted⟩ := (andThen_ok _ _ _ _).mp accepted
      obtain ⟨n', sn, hn, accepted⟩ := (andThen_ok _ _ _ _).mp accepted
      have hc := ihc d s sc c' hc
      have hy := ihy d sc sy y' hy
      have hn := ihn d sy sn n' hn
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at accepted
      rcases accepted with ⟨rfl, rfl⟩
      simp only [Dispatcher.guardHeight, Vav.targetNodes]
      omega

theorem source_bounds (source : Source) (replacements : Slice vav_core.core.Term)
    (depth remaining after : Usize) (target : Source)
    (accepted : sourceModel source replacements depth remaining = (.Ok target, after)) :
    sourceHeight target ≤ depth.val ∧ after.val + sourceNodes target ≤ remaining.val := by
  induction source generalizing depth remaining after target with
  | Identity | Collect | Select | Advance =>
      obtain ⟨d, s, entered, accepted⟩ := (andThen_ok _ _ _ _).mp accepted
      have bounds := enter_bounds entered
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at accepted
      rcases accepted with ⟨rfl, rfl⟩
      simp only [sourceHeight, sourceNodes]
      omega
  | Sequence p q ihp ihq =>
      obtain ⟨d, s, entered, accepted⟩ := (andThen_ok _ _ _ _).mp accepted
      have bounds := enter_bounds entered
      obtain ⟨p', sp, hp, accepted⟩ := (andThen_ok _ _ _ _).mp accepted
      obtain ⟨q', sq, hq, accepted⟩ := (andThen_ok _ _ _ _).mp accepted
      have hp := ihp d s sp p' hp
      have hq := ihq d sp sq q' hq
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at accepted
      rcases accepted with ⟨rfl, rfl⟩
      simp only [sourceHeight, sourceNodes]
      omega
  | Branch g p q ihp ihq =>
      obtain ⟨d, s, entered, accepted⟩ := (andThen_ok _ _ _ _).mp accepted
      have bounds := enter_bounds entered
      obtain ⟨g', sg, hg, accepted⟩ := (andThen_ok _ _ _ _).mp accepted
      obtain ⟨p', sp, hp, accepted⟩ := (andThen_ok _ _ _ _).mp accepted
      obtain ⟨q', sq, hq, accepted⟩ := (andThen_ok _ _ _ _).mp accepted
      have hg := term_bounds g replacements d s sg g' hg
      have hp := ihp d sg sp p' hp
      have hq := ihq d sp sq q' hq
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at accepted
      rcases accepted with ⟨rfl, rfl⟩
      simp only [sourceHeight, sourceNodes]
      omega

theorem build_bounds {program : Program} {replacements : Slice vav_core.core.Term}
    {captures remaining after : Usize} {target : Source}
    (accepted : substitution.build program replacements captures remaining = ok (.Ok target, after)) :
    sourceHeight target ≤ 32 ∧ after.val + sourceNodes target ≤ remaining.val := by
  obtain ⟨middle, checked, built⟩ := build_stages accepted
  obtain ⟨r, rest, equation, bound, _⟩ := check_total replacements captures remaining
  rw [checked] at equation
  cases equation
  have bounds := source_bounds _ _ _ _ _ _ built
  exact ⟨bounds.1, by omega⟩

theorem build_admitted {a : Nat} {program : Program} {p : RetainedSource.Command a .start .advanced}
    (rep : Represents program.source p) (captures : Slice Bool)
    {replacements : Slice vav_core.core.Term} {σ : Vav.Indexed.Substitution a (captures.val.length + 1)}
    (reps : EncodesSubstitution replacements σ) {remaining after : Usize} {target : Source}
    (accepted : substitution.build program replacements captures.len remaining = ok (.Ok target, after))
    (validation : Usize) (work : sourceNodes target ≤ validation.val) :
    ∃ rest, Program.new target captures validation = ok (.Ok ⟨target, captures⟩, rest) ∧
      rest.val + sourceNodes target = validation.val := by
  obtain ⟨middle, built⟩ := build_source accepted
  exact new_complete captures (build_represents rep reps accepted) validation
    (source_bounds _ _ _ _ _ _ built).1 work

end DependentPayload.Sequential.Substitution

/-- info: 'DependentPayload.Sequential.Substitution.enter_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.Substitution.enter_bounds
/-- info: 'DependentPayload.Sequential.Substitution.copy_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.Substitution.copy_bounds
/-- info: 'DependentPayload.Sequential.Substitution.term_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.Substitution.term_bounds
/-- info: 'DependentPayload.Sequential.Substitution.source_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.Substitution.source_bounds
/-- info: 'DependentPayload.Sequential.Substitution.build_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.Substitution.build_bounds
/-- info: 'DependentPayload.Sequential.Substitution.build_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.Substitution.build_admitted
