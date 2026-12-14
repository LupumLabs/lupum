import Minerva.Transition.CalibrationEvidence
import Minerva.Verification.KripkeQuiver.Calibration
import Minerva.Verification.KripkeQuiver.CacheUniformity

/-! Exact constructor and sample returns construct semantic calibration evidence.
The resulting proof package does not retain presentation or native provenance. -/

namespace Minerva.Verification.KripkeQuiver.Calibration

open Aeneas Aeneas.Std Result
open minerva MinervaOrder.Spine
open Minerva.Transition.Calibration (Uniform Evidence)

variable {M S Action E Q I B : Type} {V A CAP : Std.Usize}

theorem evidence_of_returns (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (model : M) (states : Array S V) (arrows : Array potentia.quiver.Incidence A)
    (slots : Array Std.Usize A) (inspections : Std.Usize) (neSound : NeAcceptSound MI)
    (view : View M S Action E V A)
    (viewReturned : kripke_quiver.ClosedView.new MI AE model states arrows slots inspections =
      ok (.Ok view))
    (stateSound : Kripke.EqSound MI)
    (actionSound : ∀ x y, AE.partialEqInst.eq x y = ok true → x = y)
    (reference : LTS Q B) (invariant : S → Prop) (project : S → Q)
    (input : Action → I) (observed : Action → B)
    (uniform : Uniform (Kripke.enumerated MI view.model) invariant project input observed)
    (samples : ReturnedSamples (CAP := CAP) MI AE view reference invariant project input observed)
    (closed : ∀ {first last action}, invariant first →
      (Kripke.enumerated MI view.model).step first action last → invariant last) :
    Evidence (Kripke.enumerated MI view.model) reference invariant project input observed :=
  ⟨uniform, samples_of_returns MI AE model states arrows slots inspections neSound view viewReturned
    stateSound actionSound reference invariant project input observed samples, closed⟩

theorem evidence_of_checked_returns (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (model : M) (states : Array S V) (arrows : Array potentia.quiver.Incidence A)
    (slots : Array Std.Usize A) (inspections : Std.Usize) (neSound : NeAcceptSound MI)
    (view : View M S Action E V A)
    (viewReturned : kripke_quiver.ClosedView.new MI AE model states arrows slots inspections =
      ok (.Ok view))
    (stateSound : Kripke.EqSound MI)
    (actionSound : ∀ x y, AE.partialEqInst.eq x y = ok true → x = y)
    (reference : LTS Q B) (invariant : S → Prop) (project : S → Q)
    (input : Action → I) (observed : Action → B)
    [DecidablePred invariant] [DecidableEq Q] [DecidableEq I] [DecidableEq B]
    (represented : CacheUniformity.RepresentedSources view invariant)
    (checked : CacheUniformity.check view invariant project input observed = true)
    (samples : ReturnedSamples (CAP := CAP) MI AE view reference invariant project input observed)
    (closed : ∀ {first last action}, invariant first →
      (Kripke.enumerated MI view.model).step first action last → invariant last) :
    Evidence (Kripke.enumerated MI view.model) reference invariant project input observed :=
  evidence_of_returns MI AE model states arrows slots inspections neSound view viewReturned
    stateSound actionSound reference invariant project input observed
    (CacheUniformity.uniform_of_new_checked MI AE model states arrows slots inspections neSound
      view viewReturned invariant project input observed represented checked) samples closed

end Minerva.Verification.KripkeQuiver.Calibration

/-- info: 'Minerva.Verification.KripkeQuiver.Calibration.evidence_of_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.Calibration.evidence_of_returns

/-- info: 'Minerva.Verification.KripkeQuiver.Calibration.evidence_of_checked_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.Calibration.evidence_of_checked_returns
