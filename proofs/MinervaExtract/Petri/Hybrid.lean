import Petri.Dense
import MinervaOrder.PetriHybrid

/-!
Generated dense preparation supplies the marking component of a hybrid action.
Physical validity, guard acceptance, and reset agreement remain explicit premises.
No generated ODE checker or borrowed commit refinement is asserted.
-/

namespace Petri

open Aeneas Aeneas.Std Result
open minerva.metis.petri
open MinervaOrder.PetriNet

theorem prepare_hybrid_iff (marking pre post scratch : Slice Std.U64) (remaining : Std.U64)
    (preWidth : pre.val.length = marking.val.length)
    (postWidth : post.val.length = marking.val.length)
    (scratchWidth : scratch.val.length = marking.val.length)
    {A X : Type*} (model : Hybrid.Model (Fin marking.val.length) A X) (action : A)
    (preEq : ∀ p, model.net.pre p action = count pre p.val)
    (postEq : ∀ p, model.net.post p action = count post p.val)
    (state : X) (valid : model.valid (fun p => count marking p.val) state)
    (target : model.State) :
    ((∃ next, firing.prepare marking pre post remaining scratch = ok (.Ok (), next) ∧
      ∀ p, count next p.val = target.val.1 p) ∧
      model.guard (fun p => count marking p.val) state action ∧
      model.reset (fun p => count marking p.val) state action = some target.val.2) ↔
      remaining ≠ 0#u64 ∧
      model.Action ⟨((fun p => count marking p.val), state), valid⟩ action target ∧
      ∀ p, target.val.1 p ≤ U64.max := by
  rw [prepare_firing_iff marking pre post scratch remaining preWidth postWidth scratchWidth
    model.net action preEq postEq target.val.1]
  constructor
  · rintro ⟨⟨budget, firing, fits⟩, guard, reset⟩
    exact ⟨budget, ⟨firing, guard, reset⟩, fits⟩
  · rintro ⟨budget, ⟨firing, guard, reset⟩, fits⟩
    exact ⟨⟨budget, firing, fits⟩, guard, reset⟩

theorem prepare_reachable_hybrid_iff (marking pre post scratch : Slice Std.U64)
    (remaining : Std.U64)
    (preWidth : pre.val.length = marking.val.length)
    (postWidth : post.val.length = marking.val.length)
    (scratchWidth : scratch.val.length = marking.val.length)
    {A X : Type*} (model : Hybrid.Model (Fin marking.val.length) A X) (action : A)
    (preEq : ∀ p, model.net.pre p action = count pre p.val)
    (postEq : ∀ p, model.net.post p action = count post p.val)
    (reachable : Reachable model.net (fun p => count marking p.val))
    (capacity : Bounded model.net U64.max)
    (state : X) (valid : model.valid (fun p => count marking p.val) state)
    (target : model.State) :
    ((∃ next, firing.prepare marking pre post remaining scratch = ok (.Ok (), next) ∧
      ∀ p, count next p.val = target.val.1 p) ∧
      model.guard (fun p => count marking p.val) state action ∧
      model.reset (fun p => count marking p.val) state action = some target.val.2) ↔
      remaining ≠ 0#u64 ∧
      model.Action ⟨((fun p => count marking p.val), state), valid⟩ action target := by
  rw [prepare_hybrid_iff marking pre post scratch remaining preWidth postWidth scratchWidth
    model action preEq postEq state valid target]
  constructor
  · rintro ⟨budget, step, _⟩
    exact ⟨budget, step⟩
  · rintro ⟨budget, step⟩
    refine ⟨budget, step, capacity target.val.1 ?_⟩
    obtain ⟨word, run⟩ := reachable
    obtain ⟨enabled, markingEq⟩ := step.1
    rw [markingEq]
    exact ⟨word ++ [action], run.append (.cons action enabled (.nil _))⟩

/-- The witness is indexed by this decoded source and this returned target. -/
def accepted_action (marking pre post scratch next : Slice Std.U64) (remaining : Std.U64)
    (preWidth : pre.val.length = marking.val.length)
    (postWidth : post.val.length = marking.val.length)
    (scratchWidth : scratch.val.length = marking.val.length)
    {A X : Type*} (model : Hybrid.Model (Fin marking.val.length) A X) (action : A)
    (preEq : ∀ p, model.net.pre p action = count pre p.val)
    (postEq : ∀ p, model.net.post p action = count post p.val)
    (state : X) (valid : model.valid (fun p => count marking p.val) state)
    (target : model.State)
    (returned : firing.prepare marking pre post remaining scratch = ok (.Ok (), next))
    (targetEq : ∀ p, count next p.val = target.val.1 p)
    (guard : model.guard (fun p => count marking p.val) state action)
    (reset : model.reset (fun p => count marking p.val) state action = some target.val.2) :
    Hybrid.Accepted model ⟨((fun p => count marking p.val), state), valid⟩ (.action action) where
  target := target
  step := ((prepare_hybrid_iff marking pre post scratch remaining preWidth postWidth scratchWidth
    model action preEq postEq state valid target).mp ⟨⟨next, returned, targetEq⟩, guard, reset⟩).2.1

end Petri

/-- info: 'Petri.prepare_hybrid_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.prepare_hybrid_iff
/-- info: 'Petri.accepted_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.accepted_action

/-- info: 'Petri.prepare_reachable_hybrid_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.prepare_reachable_hybrid_iff
