import Desc.PreparedNativeFill

/-! Bounded transfer from a returning model to a supplied execution.
Every actual successor before the model boundary is covered. Source execution
may continue after handoff; native projection and primitive fidelity are premises. -/

namespace Desc.Prepared.Projection

structure View (H M : Type) where
  state : H → M
  valid : H → Prop
  rank : H → Nat
  limit : Nat

/-- Rank bounds silent steps between model transitions, not primitive costs. -/
structure Laws {H M : Type} (actual : H → H → Prop) (model : M → M → Prop)
    (view : View H M) : Prop where
  bounded : ∀ h, view.valid h → view.rank h ≤ view.limit
  progress : ∀ h, view.valid h → (∃ next, model (view.state h) next) → ∃ next, actual h next
  step : ∀ h next, view.valid h → (∃ next, model (view.state h) next) → actual h next →
    view.valid next ∧
      ((view.state next = view.state h ∧ view.rank next < view.rank h) ∨
        model (view.state h) (view.state next))

/-- Only the predecessor is restricted, so unexpected successors remain visible. -/
def segmentStep {H M : Type} (actual : H → H → Prop) (model : M → M → Prop)
    (view : View H M) (h next : H) : Prop :=
  actual h next ∧ ∃ following, model (view.state h) following

def fuel {H M : Type} (view : View H M) (budget : Nat) (h : H) : Nat :=
  budget * (view.limit + 1) + view.rank h

theorem transfer_within {H M : Type} {actual : H → H → Prop} {model : M → M → Prop}
    {view : View H M} (law : Laws actual model view) {post : M → Prop} (budget : Nat) :
    ∀ count h, NativeFill.MustReturn model post count (view.state h) → view.valid h →
      fuel view count h ≤ budget →
      NativeFill.MustReturn (segmentStep actual model view)
        (fun last => view.valid last ∧ post (view.state last)) budget h := by
  induction budget with
  | zero =>
    intro count h run valid bound
    cases run with
    | done result halt =>
      exact .done ⟨valid, result⟩ (fun _ step => let ⟨next, enabled⟩ := step.2; halt next enabled)
    | next progress all =>
      simp only [fuel, Nat.add_mul, Nat.one_mul] at bound
      omega
  | succ budget ih =>
    intro count h run valid bound
    cases run with
    | done result halt =>
      exact .done ⟨valid, result⟩ (fun _ step => let ⟨next, enabled⟩ := step.2; halt next enabled)
    | @next count _ progress all =>
      obtain ⟨next, enabled⟩ := law.progress h valid progress
      apply NativeFill.MustReturn.next ⟨next, enabled, progress⟩
      intro following step
      obtain ⟨kept, silent | advancing⟩ := law.step h following valid progress step.1
      · apply ih (count + 1) following
        · rw [silent.1]
          exact .next progress all
        · exact kept
        · simp only [fuel] at bound ⊢
          omega
      · apply ih count following (all _ advancing) kept
        have bounded := law.bounded following kept
        simp only [fuel, Nat.add_mul, Nat.one_mul] at bound ⊢
        omega

theorem transfer {H M : Type} {actual : H → H → Prop} {model : M → M → Prop}
    {view : View H M} (law : Laws actual model view) {post : M → Prop} {count : Nat} {h : H}
    (run : NativeFill.MustReturn model post count (view.state h)) (valid : view.valid h) :
    NativeFill.MustReturn (segmentStep actual model view)
      (fun last => view.valid last ∧ post (view.state last)) (fuel view count h) h :=
  transfer_within law _ _ _ run valid (Nat.le_refl _)

theorem reach {H M : Type} {actual : H → H → Prop} {model : M → M → Prop}
    {view : View H M} {post : H → Prop} {budget : Nat} {h : H}
    (run : NativeFill.MustReturn (segmentStep actual model view) post budget h) :
    NativeFill.MustReach actual post budget h := by
  induction run with
  | done result _ => exact .done result
  | next progress all ih =>
    obtain ⟨next, enabled, active⟩ := progress
    exact .next ⟨next, enabled⟩ (fun following step => ih following ⟨step, active⟩)

/-- Each admitted source prefix projects to an actual model prefix. -/
theorem project_prefix {H M : Type} {actual : H → H → Prop} {model : M → M → Prop}
    {view : View H M} (law : Laws actual model view) {n : Nat} {h last : H}
    (path : NativeFill.Steps (segmentStep actual model view) n h last) (valid : view.valid h) :
    view.valid last ∧ ∃ count, count ≤ n ∧ NativeFill.Steps model count (view.state h) (view.state last) := by
  induction path with
  | nil => exact ⟨valid, 0, Nat.le_refl _, .nil _⟩
  | @cons n h middle last head tail ih =>
    obtain ⟨kept, silent | advancing⟩ := law.step h middle valid head.2 head.1
    · obtain ⟨final, count, bound, projected⟩ := ih kept
      exact ⟨final, count, by omega, silent.1 ▸ projected⟩
    · obtain ⟨final, count, bound, projected⟩ := ih kept
      exact ⟨final, count + 1, by omega, .cons advancing projected⟩

theorem stalled_rejected {H M : Type} {actual : H → H → Prop} {model : M → M → Prop}
    {view : View H M} {h : H} (valid : view.valid h)
    (active : ∃ next, model (view.state h) next) (stalled : ∀ next, ¬ actual h next) :
    ¬ Laws actual model view := by
  intro law
  obtain ⟨next, step⟩ := law.progress h valid active
  exact stalled next step

theorem stuttering_loop_rejected {H M : Type} {actual : H → H → Prop} {model : M → M → Prop}
    {view : View H M} {h : H} (valid : view.valid h)
    (active : ∃ next, model (view.state h) next) (loop : actual h h)
    (acyclic : ¬ model (view.state h) (view.state h)) : ¬ Laws actual model view := by
  intro law
  obtain ⟨_, silent | advancing⟩ := law.step h h valid active loop
  · exact Nat.lt_irrefl _ silent.2
  · exact acyclic advancing

theorem uncovered_successor_rejected {H M : Type} {actual : H → H → Prop} {model : M → M → Prop}
    {view : View H M} {h next : H} (valid : view.valid h)
    (active : ∃ next, model (view.state h) next) (step : actual h next)
    (different : view.state next ≠ view.state h) (unmatched : ¬ model (view.state h) (view.state next)) :
    ¬ Laws actual model view := by
  intro law
  obtain ⟨_, silent | advancing⟩ := law.step h next valid active step
  · exact different silent.1
  · exact unmatched advancing

end Desc.Prepared.Projection

/-- info: 'Desc.Prepared.Projection.View' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Projection.View

/-- info: 'Desc.Prepared.Projection.Laws' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Projection.Laws

/-- info: 'Desc.Prepared.Projection.segmentStep' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Projection.segmentStep

/-- info: 'Desc.Prepared.Projection.fuel' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Projection.fuel

/-- info: 'Desc.Prepared.Projection.transfer_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Projection.transfer_within

/-- info: 'Desc.Prepared.Projection.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Projection.transfer

/-- info: 'Desc.Prepared.Projection.reach' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Projection.reach

/-- info: 'Desc.Prepared.Projection.project_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Projection.project_prefix

/-- info: 'Desc.Prepared.Projection.stalled_rejected' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Projection.stalled_rejected

/-- info: 'Desc.Prepared.Projection.stuttering_loop_rejected' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Projection.stuttering_loop_rejected

/-- info: 'Desc.Prepared.Projection.uncovered_successor_rejected' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.Projection.uncovered_successor_rejected
