import Intuit.Frontier.Map.Preflight
import Intuit.Frontier.Map.Traversal

/-! Successful public admission retains the exact subject and complete checked map. -/

namespace Intuit.Frontier.Map

open Aeneas Aeneas.Std Result intuit

def Ready (P : presentation.Presentation) (root : Std.Usize) (mapping : Table)
    (limits : error.Limits) : Prop :=
  ∃ capacity : Capacity P root mapping limits,
    Admitted P ⟨root.val, capacity.root⟩ mapping ∧
    work P root.val P.reachability.frame.worlds.val ≤ limits.work.val

def Returned (P : presentation.Presentation) (root : Std.Usize) (mapping : Table)
    (limits : error.Limits) (cover : frontier.cover.FrontierCover) : Prop :=
  cover.observation = P ∧ cover.world = root ∧ cover.mapping = mapping ∧
    Ready P root mapping limits ∧
    cover.work.val = work P root.val P.reachability.frame.worlds.val

theorem public_run (P : presentation.Presentation) (valid : Presentation.Valid P)
    (root : Std.Usize) (mapping : Table) (limits : error.Limits) :
    ∃ result, intuit_cover_extraction_root P root mapping limits = ok result ∧
      match result with
      | .Err _ => ¬Ready P root mapping limits
      | .Ok cover => Returned P root mapping limits cover := by
  obtain ⟨admission, admissionRun, admitted⟩ := preflight P root mapping limits
  rw [intuit_cover_extraction_root, frontier.cover.Presentation.check_cover, admissionRun]
  simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
  cases admission with
  | Err failure =>
    simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    rintro ⟨capacity, _⟩
    cases admitted.mpr capacity
  | Ok accepted =>
    cases accepted
    have capacity := admitted.mp rfl
    obtain ⟨result, run, post⟩ := mapping_run P valid root capacity.root mapping capacity.length limits
    rw [run]
    simp only [bind_tc_ok]
    cases result with
    | Err failure =>
      simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
      refine ⟨_, rfl, ?_⟩
      rintro ⟨_, checked, enough⟩
      exact post ⟨checked, enough⟩
    | Ok used =>
      exact ⟨_, rfl, rfl, rfl, rfl, ⟨capacity, post.1, by rw [← post.2.1]; exact post.2.2⟩, post.2.1⟩

theorem public_accepts (P : presentation.Presentation) (valid : Presentation.Valid P)
    (root : Std.Usize) (mapping : Table) (limits : error.Limits) :
    (∃ cover, intuit_cover_extraction_root P root mapping limits = ok (.Ok cover)) ↔
      Ready P root mapping limits := by
  obtain ⟨result, run, post⟩ := public_run P valid root mapping limits
  cases result with
  | Err failure =>
    constructor
    · rintro ⟨cover, returned⟩
      rw [run] at returned
      cases returned
    · intro ready
      exact False.elim (post ready)
  | Ok cover =>
    exact ⟨fun _ => post.2.2.2.1, fun _ => ⟨cover, run⟩⟩

theorem public_returned {P : presentation.Presentation} (valid : Presentation.Valid P)
    {root : Std.Usize} {mapping : Table} {limits : error.Limits}
    {cover : frontier.cover.FrontierCover}
    (returned : intuit_cover_extraction_root P root mapping limits = ok (.Ok cover)) :
    Returned P root mapping limits cover := by
  obtain ⟨result, run, post⟩ := public_run P valid root mapping limits
  rw [returned] at run
  cases Result.ok.inj run
  exact post

theorem returned_negation_iff {P : presentation.Presentation} (valid : Presentation.Valid P)
    {root : Std.Usize} {mapping : Table} {limits : error.Limits}
    {cover : frontier.cover.FrontierCover}
    (returned : intuit_cover_extraction_root P root mapping limits = ok (.Ok cover))
    {F : formula.Formula} (subject : Intuit.Query.Subject (Presentation.rawModel P) F root) :
    (exploration valid).Forces ⟨root.val, subject.world⟩ (Evaluation.rootFormula subject).neg ↔
      Cover.Obligations subject (representatives P mapping) := by
  obtain ⟨_, _, _, ⟨_, admitted, _⟩, _⟩ := public_returned valid returned
  exact Cover.negation_iff valid subject (checked admitted)

end Intuit.Frontier.Map

/-- info: 'Intuit.Frontier.Map.public_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Map.public_run

/-- info: 'Intuit.Frontier.Map.public_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Map.public_accepts

/-- info: 'Intuit.Frontier.Map.public_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Map.public_returned

/-- info: 'Intuit.Frontier.Map.returned_negation_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Map.returned_negation_iff
