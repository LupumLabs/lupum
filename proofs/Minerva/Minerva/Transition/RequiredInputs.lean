import Minerva.Transition.CalibrationEvidence
import MinervaOrder.SpineRelabel

/-! Required inputs reflect into actual steps at the invariant current source.
Reference-step coverage is separate from calibration and final designation. -/

namespace Minerva.Transition.RequiredInputs

open MinervaOrder.Spine

universe u v w x y

variable {C : Type u} {E : Type v} {Q : Type w} {B : Type x} {I : Type y}

def Reflects (concrete : LTS C E) (invariant : C → Prop) (project : C → Q)
    (input : E → I) (required : Q → I → Prop) : Prop :=
  ∀ source key, invariant source → required (project source) key →
    ∃ target, (concrete.relabel input).step source key target

def Covers (reference : LTS Q B) (invariant : C → Prop) (project : C → Q)
    (required : Q → I → Prop) : Prop :=
  ∀ source event target, invariant source → reference.step (project source) event target →
    ∃ key, required (project source) key

variable {concrete : LTS C E} {reference : LTS Q B} {invariant : C → Prop}
  {project : C → Q} {input : E → I} {observed : E → B} {required : Q → I → Prop}

/-- A required current input has a legal calibrated step, without selecting its branch. -/
theorem required_step
    (evidence : Calibration.Evidence concrete reference invariant project input observed)
    (reflects : Reflects concrete invariant project input required)
    {source : C} {key : I} (initial : invariant source) (needed : required (project source) key) :
    ∃ event target, concrete.step source event target ∧ input event = key ∧
      reference.step (project source) (observed event) (project target) ∧ invariant target := by
  obtain ⟨target, event, legal, sameKey⟩ := reflects source key initial needed
  exact ⟨event, target, legal, sameKey,
    Calibration.calibrated_step concrete reference invariant project input observed
      evidence.uniform evidence.samples initial legal, evidence.closed initial legal⟩

/-- Coverage of reference steps turns required-input reflection into blocking reflection. -/
theorem terminal_reflects (reflects : Reflects concrete invariant project input required)
    (covers : Covers reference invariant project required)
    {source : C} (initial : invariant source) (terminal : concrete.Terminal source) :
    reference.Terminal (project source) := by
  intro event target legal
  obtain ⟨key, needed⟩ := covers source event target initial legal
  obtain ⟨next, actual, step, _⟩ := reflects source key initial needed
  exact terminal actual next step

end Minerva.Transition.RequiredInputs

/-- info: 'Minerva.Transition.RequiredInputs.required_step' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.RequiredInputs.required_step

/-- info: 'Minerva.Transition.RequiredInputs.terminal_reflects' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.RequiredInputs.terminal_reflects
