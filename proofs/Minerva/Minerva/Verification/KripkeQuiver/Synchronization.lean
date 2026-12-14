import Minerva.Verification.KripkeQuiver.CalibrationEvidence
import Minerva.Transition.Synchronization

/-! Two actual constructor/sample boundaries calibrate their declared snapshot
product. The product retains independent and communicating branches. This is
no generated product executor or native sharing, availability or hiding policy. -/

namespace Minerva.Verification.KripkeQuiver.Synchronization

open Aeneas Aeneas.Std Result
open minerva MinervaOrder.Spine
open Minerva.Transition.Calibration (Uniform Samples selector Related Evidence)
open Minerva.Transition.Synchronization (pairedInvariant pairedProject CommunicationCompatible)

variable {M₁ S₁ Err₁ M₂ S₂ Err₂ Action Q₁ Q₂ I₁ I₂ B : Type}
    {V₁ A₁ CAP₁ V₂ A₂ CAP₂ : Std.Usize}

section Returns

variable (MI₁ : kripke.Model M₁ S₁ Action Err₁) (AE₁ : core.cmp.Eq Action)
    (model₁ : M₁) (states₁ : Array S₁ V₁) (arrows₁ : Array potentia.quiver.Incidence A₁)
    (slots₁ : Array Std.Usize A₁) (inspections₁ : Std.Usize) (neSound₁ : NeAcceptSound MI₁)
    (view₁ : View M₁ S₁ Action Err₁ V₁ A₁)
    (viewReturned₁ : kripke_quiver.ClosedView.new MI₁ AE₁ model₁ states₁ arrows₁ slots₁
      inspections₁ = ok (.Ok view₁))
    (stateSound₁ : Kripke.EqSound MI₁)
    (actionSound₁ : ∀ x y, AE₁.partialEqInst.eq x y = ok true → x = y)
    (MI₂ : kripke.Model M₂ S₂ Action Err₂) (AE₂ : core.cmp.Eq Action)
    (model₂ : M₂) (states₂ : Array S₂ V₂) (arrows₂ : Array potentia.quiver.Incidence A₂)
    (slots₂ : Array Std.Usize A₂) (inspections₂ : Std.Usize) (neSound₂ : NeAcceptSound MI₂)
    (view₂ : View M₂ S₂ Action Err₂ V₂ A₂)
    (viewReturned₂ : kripke_quiver.ClosedView.new MI₂ AE₂ model₂ states₂ arrows₂ slots₂
      inspections₂ = ok (.Ok view₂))
    (stateSound₂ : Kripke.EqSound MI₂)
    (actionSound₂ : ∀ x y, AE₂.partialEqInst.eq x y = ok true → x = y)
    (reference₁ : LTS Q₁ B) (reference₂ : LTS Q₂ B)
    (invariant₁ : S₁ → Prop) (invariant₂ : S₂ → Prop)
    (project₁ : S₁ → Q₁) (project₂ : S₂ → Q₂)
    (input₁ : Action → I₁) (input₂ : Action → I₂) (observed : Action → B)
    (commConcrete : Action → Action → Option Action) (commReference : B → B → Option B)
    (uniform₁ : Uniform (Kripke.enumerated MI₁ view₁.model) invariant₁ project₁ input₁ observed)
    (uniform₂ : Uniform (Kripke.enumerated MI₂ view₂.model) invariant₂ project₂ input₂ observed)
    (samples₁ : Calibration.ReturnedSamples (CAP := CAP₁) MI₁ AE₁ view₁ reference₁
      invariant₁ project₁ input₁ observed)
    (samples₂ : Calibration.ReturnedSamples (CAP := CAP₂) MI₂ AE₂ view₂ reference₂
      invariant₂ project₂ input₂ observed)
    (compatible : CommunicationCompatible observed commConcrete commReference)
    (closed₁ : ∀ {first last action}, invariant₁ first →
      (Kripke.enumerated MI₁ view₁.model).step first action last → invariant₁ last)
    (closed₂ : ∀ {first last action}, invariant₂ first →
      (Kripke.enumerated MI₂ view₂.model).step first action last → invariant₂ last)

include model₁ states₁ arrows₁ slots₁ inspections₁ neSound₁ viewReturned₁ stateSound₁ actionSound₁
  model₂ states₂ arrows₂ slots₂ inspections₂ neSound₂ viewReturned₂ stateSound₂ actionSound₂
  input₁ input₂ uniform₁ uniform₂ samples₁ samples₂ compatible closed₁ closed₂

omit compatible in
private theorem component_evidence :
    Evidence (Kripke.enumerated MI₁ view₁.model) reference₁ invariant₁ project₁ input₁ observed ∧
      Evidence (Kripke.enumerated MI₂ view₂.model) reference₂ invariant₂ project₂ input₂ observed :=
  ⟨Calibration.evidence_of_returns MI₁ AE₁ model₁ states₁ arrows₁ slots₁ inspections₁ neSound₁
      view₁ viewReturned₁ stateSound₁ actionSound₁ reference₁ invariant₁ project₁ input₁ observed
      uniform₁ samples₁ closed₁,
    Calibration.evidence_of_returns MI₂ AE₂ model₂ states₂ arrows₂ slots₂ inspections₂ neSound₂
      view₂ viewReturned₂ stateSound₂ actionSound₂ reference₂ invariant₂ project₂ input₂ observed
      uniform₂ samples₂ closed₂⟩

/-- Actual component samples certify every branch of the paired selector. -/
theorem correct :
    (selector (pairedProject project₁ project₂) observed).Correct
      (sync (Kripke.enumerated MI₁ view₁.model) (Kripke.enumerated MI₂ view₂.model) commConcrete)
      (sync reference₁ reference₂ commReference)
      (Related (pairedInvariant invariant₁ invariant₂) (pairedProject project₁ project₂))
      (fun action => [observed action]) (fun label => [label]) := by
  obtain ⟨left, right⟩ := component_evidence MI₁ AE₁ model₁ states₁ arrows₁ slots₁ inspections₁
    neSound₁ view₁ viewReturned₁ stateSound₁ actionSound₁ MI₂ AE₂ model₂ states₂ arrows₂ slots₂
    inspections₂ neSound₂ view₂ viewReturned₂ stateSound₂ actionSound₂ reference₁ reference₂
    invariant₁ invariant₂ project₁ project₂ input₁ input₂ observed uniform₁ uniform₂ samples₁ samples₂
    closed₁ closed₂
  exact left.sync_correct right commConcrete commReference compatible

/-- Every declared finite product path retains its exact observed word and paired endpoint. -/
theorem path {first last : S₁ × S₂} {word : List Action}
    (walk : (sync (Kripke.enumerated MI₁ view₁.model)
      (Kripke.enumerated MI₂ view₂.model) commConcrete).Path word first last)
    (initial : pairedInvariant invariant₁ invariant₂ first) :
    (sync reference₁ reference₂ commReference).Path (word.map observed)
      (pairedProject project₁ project₂ first) (pairedProject project₁ project₂ last) ∧
      pairedInvariant invariant₁ invariant₂ last := by
  obtain ⟨left, right⟩ := component_evidence MI₁ AE₁ model₁ states₁ arrows₁ slots₁ inspections₁
    neSound₁ view₁ viewReturned₁ stateSound₁ actionSound₁ MI₂ AE₂ model₂ states₂ arrows₂ slots₂
    inspections₂ neSound₂ view₂ viewReturned₂ stateSound₂ actionSound₂ reference₁ reference₂
    invariant₁ invariant₂ project₁ project₂ input₁ input₂ observed uniform₁ uniform₂ samples₁ samples₂
    closed₁ closed₂
  exact left.sync_path right commConcrete commReference compatible walk initial

/-- The existing recorded-execution fold is calibrated without a product executor. -/
theorem run {first last : S₁ × S₂}
    (execution : Minerva.Transition.Execution (sync (Kripke.enumerated MI₁ view₁.model)
      (Kripke.enumerated MI₂ view₂.model) commConcrete) first last)
    (initial : pairedInvariant invariant₁ invariant₂ first) :
    (sync reference₁ reference₂ commReference).Path (execution.word.map observed)
      (pairedProject project₁ project₂ first) (pairedProject project₁ project₂ last) ∧
      pairedInvariant invariant₁ invariant₂ last := by
  obtain ⟨left, right⟩ := component_evidence MI₁ AE₁ model₁ states₁ arrows₁ slots₁ inspections₁
    neSound₁ view₁ viewReturned₁ stateSound₁ actionSound₁ MI₂ AE₂ model₂ states₂ arrows₂ slots₂
    inspections₂ neSound₂ view₂ viewReturned₂ stateSound₂ actionSound₂ reference₁ reference₂
    invariant₁ invariant₂ project₁ project₂ input₁ input₂ observed uniform₁ uniform₂ samples₁ samples₂
    closed₁ closed₂
  exact left.sync_run right commConcrete commReference compatible execution initial

end Returns

end Minerva.Verification.KripkeQuiver.Synchronization

/-- info: 'Minerva.Verification.KripkeQuiver.Synchronization.correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.Synchronization.correct

/-- info: 'Minerva.Verification.KripkeQuiver.Synchronization.path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.Synchronization.path

/-- info: 'Minerva.Verification.KripkeQuiver.Synchronization.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.Synchronization.run
