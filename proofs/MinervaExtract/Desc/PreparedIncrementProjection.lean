import Desc.PreparedIncrement
import Desc.PreparedProjection

/-! Increment completion under an explicit bounded projection of execution.
The bridge must realize the entry locals, observations, and guard cut. Guard
and failure endpoints stop this segment; enclosing execution may continue. -/

open Aeneas Aeneas.Std Result
open affectio

namespace Desc.Prepared.Increment

structure Realization {H Reference : Type} (b : ObservedFill.Boundary H)
    (view : Projection.View H (Configuration Reference Observed.Snapshot)) : Prop where
  projection : Projection.Laws b.step Step view
  observe : ∀ h, view.valid h → b.observe h = (view.state h).state.observe
  guard : ∀ h state, view.valid h → view.state h = .guard state → b.phase h = .guard

def AtGuard {H Reference : Type} (b : ObservedFill.Boundary H)
    (view : Projection.View H (Configuration Reference Observed.Snapshot)) (before last : H) : Prop :=
  (∃ state, view.state last = .guard state) ∧ b.phase last = .guard ∧
    Observed.IncrementEffect (b.observe before) (b.observe last)

theorem projected_increment {platform : Backing.Platform} {H Reference : Type}
    {c : ObservedFill.Context platform} {b : ObservedFill.Boundary H}
    {view : Projection.View H (Configuration Reference Observed.Snapshot)}
    (law : Realization b view) {h : H} (ready : ObservedFill.Ready c b h)
    (phase : b.phase h = .increment) (valid : view.valid h)
    (entered : view.state h = .running program (entry (b.observe h).index (b.observe h).data)) :
    NativeFill.MustReturn (Projection.segmentStep b.step Step view) (AtGuard b view h)
      (Projection.fuel view 8 h) h := by
  obtain ⟨values, index, admin, running⟩ := ready
  have model := from_running (Reference := Reference) running phase
  rw [← entered] at model
  apply (Projection.transfer law.projection model valid).map
  rintro last ⟨kept, state, returned, effect⟩
  have observed : b.observe last = state.observe := by
    rw [law.observe last kept, returned]
    rfl
  exact ⟨⟨state, returned⟩, law.guard last state kept returned, observed ▸ effect⟩

theorem reach_increment {platform : Backing.Platform} {H Reference : Type}
    {c : ObservedFill.Context platform} {b : ObservedFill.Boundary H}
    {view : Projection.View H (Configuration Reference Observed.Snapshot)}
    (law : Realization b view) {h : H} (ready : ObservedFill.Ready c b h)
    (phase : b.phase h = .increment) (valid : view.valid h)
    (entered : view.state h = .running program (entry (b.observe h).index (b.observe h).data)) :
    NativeFill.MustReach b.step (AtGuard b view h) (Projection.fuel view 8 h) h :=
  Projection.reach (projected_increment law ready phase valid entered)

theorem projected_owned_prefix {platform : Backing.Platform} {H Reference : Type}
    {c : ObservedFill.Context platform} {b : ObservedFill.Boundary H}
    {view : Projection.View H (Configuration Reference Observed.Snapshot)}
    (law : Realization b view) {h last : H} {n : Nat} {values : alloc.vec.Vec desc.Event}
    (valid : view.valid h)
    (entered : view.state h = .running program (entry (b.observe h).index (b.observe h).data))
    (owned : ObservedFill.Realizes c (b.observe h).data c.input values)
    (path : NativeFill.Steps (Projection.segmentStep b.step Step view) n h last) :
    ObservedFill.Realizes c (b.observe last).data c.input values ∧
      ObservedFill.Framed c (b.observe last).data.memory := by
  obtain ⟨kept, count, _, projected⟩ := Projection.project_prefix law.projection path valid
  rw [entered] at projected
  have result := prefix_owned owned projected
  rw [law.observe last kept]
  exact result

/-- The cut edge retains its actual path and the derived transition bound. -/
def Handoff {H Reference : Type} (b : ObservedFill.Boundary H)
    (view : Projection.View H (Configuration Reference Observed.Snapshot)) (h last : H) : Prop :=
  ∃ n, n ≤ Projection.fuel view 8 h ∧
    NativeFill.Steps (Projection.segmentStep b.step Step view) n h last ∧
      ∃ state, view.state last = .guard state

theorem handoff_progress {platform : Backing.Platform} {H Reference : Type}
    {c : ObservedFill.Context platform} {b : ObservedFill.Boundary H}
    {view : Projection.View H (Configuration Reference Observed.Snapshot)}
    (law : Realization b view) {h : H} (ready : ObservedFill.Ready c b h)
    (phase : b.phase h = .increment) (valid : view.valid h)
    (entered : view.state h = .running program (entry (b.observe h).index (b.observe h).data)) :
    ∃ last, Handoff b view h last := by
  have run := projected_increment law ready phase valid entered
  obtain ⟨n, last, path, result, _⟩ := run.exists_return
  exact ⟨last, n, run.bound path, path, result.1⟩

theorem handoff_effect {platform : Backing.Platform} {H Reference : Type}
    {c : ObservedFill.Context platform} {b : ObservedFill.Boundary H}
    {view : Projection.View H (Configuration Reference Observed.Snapshot)}
    (law : Realization b view) {h last : H} (ready : ObservedFill.Ready c b h)
    (phase : b.phase h = .increment) (valid : view.valid h)
    (entered : view.state h = .running program (entry (b.observe h).index (b.observe h).data))
    (handoff : Handoff b view h last) :
    b.phase last = .guard ∧ Observed.IncrementEffect (b.observe h) (b.observe last) := by
  obtain ⟨n, _, path, state, returned⟩ := handoff
  have halt : ∀ next, ¬ Projection.segmentStep b.step Step view last next := by
    rintro next ⟨_, following, enabled⟩
    rw [returned] at enabled
    exact guard_stops state following enabled
  exact ((projected_increment law ready phase valid entered).terminal path halt).2

/-- Only the increment edge is replaced by its completed actual segment. -/
def cutBoundary {H Reference : Type} (b : ObservedFill.Boundary H)
    (view : Projection.View H (Configuration Reference Observed.Snapshot)) : ObservedFill.Boundary H where
  phase := b.phase
  observe := b.observe
  step h next := match b.phase h with
    | .increment => Handoff b view h next
    | _ => b.step h next

theorem cut_progress {platform : Backing.Platform} {H Reference : Type}
    {c : ObservedFill.Context platform} {b : ObservedFill.Boundary H}
    {view : Projection.View H (Configuration Reference Observed.Snapshot)}
    (law : Realization b view)
    (admitted : ∀ h, ObservedFill.Ready c b h → b.phase h = .increment →
      view.valid h ∧ view.state h = .running program (entry (b.observe h).index (b.observe h).data))
    {h : H} (ready : ObservedFill.Ready c (cutBoundary b view) h)
    (phase : (cutBoundary b view).phase h = .increment) :
    ∃ next, (cutBoundary b view).step h next := by
  change b.phase h = .increment at phase
  obtain ⟨valid, entered⟩ := admitted h ready phase
  obtain ⟨next, handoff⟩ := handoff_progress law ready phase valid entered
  exact ⟨next, by simpa [cutBoundary, phase] using handoff⟩

/-- This is the increment field consumed by `ObservedFill.Effects`. -/
theorem cut_effect {platform : Backing.Platform} {H Reference : Type}
    {c : ObservedFill.Context platform} {b : ObservedFill.Boundary H}
    {view : Projection.View H (Configuration Reference Observed.Snapshot)}
    (law : Realization b view)
    (admitted : ∀ h, ObservedFill.Ready c b h → b.phase h = .increment →
      view.valid h ∧ view.state h = .running program (entry (b.observe h).index (b.observe h).data))
    {h next : H} (ready : ObservedFill.Ready c (cutBoundary b view) h)
    (phase : (cutBoundary b view).phase h = .increment) (step : (cutBoundary b view).step h next) :
    (cutBoundary b view).phase next = .guard ∧
      Observed.IncrementEffect ((cutBoundary b view).observe h) ((cutBoundary b view).observe next) := by
  change b.phase h = .increment at phase
  obtain ⟨valid, entered⟩ := admitted h ready phase
  have handoff : Handoff b view h next := by simpa [cutBoundary, phase] using step
  exact handoff_effect law ready phase valid entered handoff

/-- A projected arithmetic failure retains the actual preceding cleanup world. -/
theorem projected_failure {H Reference Frame : Type} {actual : H → H → Prop}
    {view : Projection.View H (Configuration Reference Frame)}
    (law : Projection.Laws actual Step view) {h : H} (valid : view.valid h)
    (index : Usize) (frame : Frame) (error : Error)
    (entered : view.state h = .running program (entry index frame))
    (addition : index + 1#usize = fail error) :
    NativeFill.MustReturn (Projection.segmentStep actual Step view)
      (fun last => view.valid last ∧ view.state last = .failed (.arithmetic error) (cleaned index frame))
      (Projection.fuel view 5 h) h := by
  have model := overflows (Reference := Reference) index frame error addition
  rw [← entered] at model
  exact Projection.transfer law model valid

/-- Local cleanup changes no observed cursor, descriptor, or payload byte. -/
theorem observed_failure {platform : Backing.Platform} {H Reference : Type}
    {c : ObservedFill.Context platform} {b : ObservedFill.Boundary H}
    {view : Projection.View H (Configuration Reference Observed.Snapshot)}
    (law : Realization b view) {h : H} {values : alloc.vec.Vec desc.Event}
    (valid : view.valid h)
    (entered : view.state h = .running program (entry (b.observe h).index (b.observe h).data))
    (owned : ObservedFill.Realizes c (b.observe h).data c.input values) (error : Error)
    (addition : (b.observe h).index + 1#usize = fail error) :
    NativeFill.MustReturn (Projection.segmentStep b.step Step view)
      (fun last => view.state last = .failed (.arithmetic error)
          (cleaned (b.observe h).index (b.observe h).data) ∧
        b.observe last = b.observe h ∧
        ObservedFill.Realizes c (b.observe last).data c.input values ∧
        ObservedFill.Framed c (b.observe last).data.memory)
      (Projection.fuel view 5 h) h := by
  apply (projected_failure law.projection valid _ _ error entered addition).map
  rintro last ⟨kept, returned⟩
  have observed : b.observe last = b.observe h := by
    rw [law.observe last kept, returned]
    rfl
  exact ⟨returned, observed, observed ▸ owned, observed ▸ owned.framed⟩

end Desc.Prepared.Increment

/-- info: 'Desc.Prepared.Increment.Realization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Increment.Realization

/-- info: 'Desc.Prepared.Increment.AtGuard' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Increment.AtGuard

/-- info: 'Desc.Prepared.Increment.projected_increment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Increment.projected_increment

/-- info: 'Desc.Prepared.Increment.reach_increment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Increment.reach_increment

/-- info: 'Desc.Prepared.Increment.projected_owned_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Increment.projected_owned_prefix

/-- info: 'Desc.Prepared.Increment.Handoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Increment.Handoff

/-- info: 'Desc.Prepared.Increment.handoff_progress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Increment.handoff_progress

/-- info: 'Desc.Prepared.Increment.handoff_effect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Increment.handoff_effect

/-- info: 'Desc.Prepared.Increment.cutBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Increment.cutBoundary

/-- info: 'Desc.Prepared.Increment.cut_progress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Increment.cut_progress

/-- info: 'Desc.Prepared.Increment.cut_effect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Increment.cut_effect

/-- info: 'Desc.Prepared.Increment.projected_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Increment.projected_failure

/-- info: 'Desc.Prepared.Increment.observed_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Increment.observed_failure
