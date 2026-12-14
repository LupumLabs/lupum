import Minerva.Verification.KripkeQuiver.Admission
import Minerva.Transition.Calibration

/-! Actual returned sample words calibrate the enumerated snapshot on the same
view and model. Native effects, availability and mutable callback stability
remain separate obligations. API refusals, outer failure and divergence do not
supply returned samples. Step labels may encode modeled refusal observations. -/

namespace Minerva.Verification.KripkeQuiver.Calibration

open Aeneas Aeneas.Std Result
open minerva MinervaOrder.Spine
open Minerva.Transition.Calibration (Uniform AdmittedPair Samples selector Related)

variable {M S Action E Q I B : Type} {V A CAP : Std.Usize}

/-- Each admitted key has an actual singleton sample on this returned receiver.
The passing reference row uses its actual action and represented endpoint. -/
def ReturnedSamples (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (view : View M S Action E V A) (reference : LTS Q B) (invariant : S → Prop)
    (project : S → Q) (input : Action → I) (observed : Action → B) : Prop :=
  ∀ state key, AdmittedPair (Kripke.enumerated MI view.model) invariant project input state key →
    ∃ (source : Std.Usize) (word : Slice Std.Usize)
      (execution : Execution M S Action E V A CAP) (first last : S) (action : Action),
      kripke_quiver.ClosedView.interpret_word CAP MI AE view source word = ok (.Ok execution) ∧
      execution.actions.val = [action] ∧
      view.quiver.vertices.val[source.val]? = some first ∧
      view.quiver.vertices.val[execution.path.target.val]? = some last ∧
      invariant first ∧ project first = state ∧ input action = key ∧
      reference.step state (observed action) (project last)

private theorem step_of_singleton_path (system : LTS S Action)
    {first last : S} {action : Action} (walk : system.Path [action] first last) :
    system.step first action last := by
  cases walk with
  | cons legal rest =>
    cases rest
    exact legal

/-- Constructor admission and actual sample returns derive legal passing samples. -/
theorem samples_of_returns (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (model : M) (states : Array S V) (arrows : Array potentia.quiver.Incidence A)
    (slots : Array Std.Usize A) (inspections : Std.Usize) (neSound : NeAcceptSound MI)
    (view : View M S Action E V A)
    (viewReturned : kripke_quiver.ClosedView.new MI AE model states arrows slots inspections =
      ok (.Ok view))
    (stateSound : Kripke.EqSound MI)
    (actionSound : ∀ x y, AE.partialEqInst.eq x y = ok true → x = y)
    (reference : LTS Q B) (invariant : S → Prop) (project : S → Q)
    (input : Action → I) (observed : Action → B)
    (samples : ReturnedSamples (CAP := CAP) MI AE view reference invariant project input observed) :
    Samples (Kripke.enumerated MI view.model) reference invariant project input observed := by
  have admitted := (view_new_success MI AE model states arrows slots inspections neSound view
    viewReturned).2.2.2.2
  intro state key applicable
  obtain ⟨source, word, execution, first, last, action, returned, oneAction, readFirst,
    readLast, initial, projected, sameInput, passing⟩ := samples state key applicable
  obtain ⟨start, finish, startRead, finishRead, walk⟩ :=
    admitted.enumerated_word MI AE view inspections source word stateSound actionSound
      execution returned
  have sameStart : start = first := Option.some.inj (startRead.symm.trans readFirst)
  have sameFinish : finish = last := Option.some.inj (finishRead.symm.trans readLast)
  subst start
  subst finish
  rw [oneAction] at walk
  exact ⟨first, action, last, initial, projected, sameInput,
    step_of_singleton_path _ walk, passing⟩

/-- The existing selector is correct over every declared enumerated step. -/
theorem correct (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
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
    (selector project observed).Correct (Kripke.enumerated MI view.model) reference
      (Related invariant project) (fun action => [observed action]) (fun label => [label]) :=
  Minerva.Transition.Calibration.correct _ _ _ _ _ _ uniform
    (samples_of_returns MI AE model states arrows slots inspections neSound view viewReturned
      stateSound actionSound reference invariant project input observed samples) closed

/-- Every finite model path from an invariant source transports its exact observations. -/
theorem path (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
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
      (Kripke.enumerated MI view.model).step first action last → invariant last)
    {first last : S} {actions : List Action}
    (walk : (Kripke.enumerated MI view.model).Path actions first last) (initial : invariant first) :
    reference.Path (actions.map observed) (project first) (project last) ∧ invariant last :=
  Minerva.Transition.Calibration.path _ _ _ _ _ _ uniform
    (samples_of_returns MI AE model states arrows slots inspections neSound view viewReturned
      stateSound actionSound reference invariant project input observed samples) closed walk initial

/-- Another actual word return on this receiver retains the calibrated endpoint and word. -/
theorem interpreted_word (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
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
      (Kripke.enumerated MI view.model).step first action last → invariant last)
    {CAP' : Std.Usize} (source : Std.Usize) (first : S)
    (sourceRead : view.quiver.vertices.val[source.val]? = some first) (initial : invariant first)
    (word : Slice Std.Usize) (execution : Execution M S Action E V A CAP')
    (wordReturned : kripke_quiver.ClosedView.interpret_word CAP' MI AE view source word =
      ok (.Ok execution)) :
    ∃ last, view.quiver.vertices.val[execution.path.target.val]? = some last ∧
      reference.Path (execution.actions.val.map observed) (project first) (project last) ∧
      invariant last := by
  have admitted := (view_new_success MI AE model states arrows slots inspections neSound view
    viewReturned).2.2.2.2
  obtain ⟨start, last, startRead, lastRead, walk⟩ :=
    admitted.enumerated_word MI AE view inspections source word stateSound actionSound
      execution wordReturned
  have sameStart : start = first := Option.some.inj (startRead.symm.trans sourceRead)
  subst start
  obtain ⟨referencePath, finalInvariant⟩ := path MI AE model states arrows slots inspections
    neSound view viewReturned stateSound actionSound reference invariant project input observed
    uniform samples closed walk initial
  exact ⟨last, lastRead, referencePath, finalInvariant⟩

end Minerva.Verification.KripkeQuiver.Calibration

/-- info: 'Minerva.Verification.KripkeQuiver.Calibration.samples_of_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.Calibration.samples_of_returns

/-- info: 'Minerva.Verification.KripkeQuiver.Calibration.correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.Calibration.correct

/-- info: 'Minerva.Verification.KripkeQuiver.Calibration.path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.Calibration.path

/-- info: 'Minerva.Verification.KripkeQuiver.Calibration.interpreted_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.Calibration.interpreted_word
