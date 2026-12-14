import Petri.Execution
import Petri.Hybrid

/-! Physical evidence refers to the execution returned by the complete caller. -/

namespace Petri.Execution

open Aeneas Aeneas.Std Result
open minerva.metis.petri
open MinervaOrder.PetriNet

def accepted_commit (source target : State) (shape : Shape source) (action : Std.Usize)
    (decision : handoff.Decision) (retired : affine.AffineContent)
    (returned : handoff.execute source action decision = ok (target, .Committed retired))
    (transition : PetriTransition)
    (selected : source.net.transitions.val[action.val]? = some transition)
    (places : ℕ) (width : source.state.marking.val.length = places)
    {A X : Type*} (model : Hybrid.Model (Fin places) A X) (label : A)
    (preEq : ∀ p, model.net.pre p label = count transition.pre p.val)
    (postEq : ∀ p, model.net.post p label = count transition.post p.val)
    (decode : affine.AffineContent → X)
    (sourceValid : model.valid (fun p => count (row source.state.marking) p.val)
      (decode source.state.«local»))
    (targetValid : model.valid (fun p => count (row target.state.marking) p.val)
      (decode target.state.«local»))
    (guard : model.guard (fun p => count (row source.state.marking) p.val)
      (decode source.state.«local») label)
    (reset : model.reset (fun p => count (row source.state.marking) p.val)
      (decode source.state.«local») label = some (decode target.state.«local»)) :
    { accepted : Hybrid.Accepted model
        ⟨((fun p => count (row source.state.marking) p.val), decode source.state.«local»), sourceValid⟩
        (.action label) //
      accepted.target =
        ⟨((fun p => count (row target.state.marking) p.val), decode target.state.«local»), targetValid⟩ } := by
  refine ⟨⟨⟨((fun p => count (row target.state.marking) p.val), decode target.state.«local»),
    targetValid⟩, ?_⟩, rfl⟩
  obtain ⟨_, _, _, _, _, actual, actualSelected, available, written⟩ :=
    execute_committed source target shape action decision retired returned
  have same : actual = transition := Option.some.inj (actualSelected.symm.trans selected)
  subst actual
  have enabled : Enabled model.net (fun p => count (row source.state.marking) p.val) label := by
    intro p
    rw [preEq]
    exact available p.val (show p.val < source.state.marking.val.length by omega)
  refine ⟨⟨enabled, ?_⟩, guard, reset⟩
  funext p
  change count (row target.state.marking) p.val = _
  rw [written.before p.val (by omega)]
  simp [balance, fire, preEq, postEq]

end Petri.Execution

/-- info: 'Petri.Execution.accepted_commit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Execution.accepted_commit
