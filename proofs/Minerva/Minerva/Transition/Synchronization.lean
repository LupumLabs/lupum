import Minerva.Transition.Calibration

/-! Component calibration transports the three branches of the existing communicating product. -/

namespace Minerva.Transition.Synchronization

open MinervaOrder.Spine

universe u₁ u₂ v w₁ w₂ x y₁ y₂

variable {C₁ : Type u₁} {C₂ : Type u₂} {E : Type v}
  {Q₁ : Type w₁} {Q₂ : Type w₂} {B : Type x} {I₁ : Type y₁} {I₂ : Type y₂}

def pairedInvariant (invariant₁ : C₁ → Prop) (invariant₂ : C₂ → Prop)
    (state : C₁ × C₂) : Prop := invariant₁ state.1 ∧ invariant₂ state.2

def pairedProject (project₁ : C₁ → Q₁) (project₂ : C₂ → Q₂)
    (state : C₁ × C₂) : Q₁ × Q₂ := (project₁ state.1, project₂ state.2)

/-- Every concrete joint label has the corresponding observed communication result. -/
def CommunicationCompatible (observed : E → B) (commConcrete : E → E → Option E)
    (commReference : B → B → Option B) : Prop :=
  ∀ {left right joint}, commConcrete left right = some joint →
    commReference (observed left) (observed right) = some (observed joint)

theorem closed (concrete₁ : LTS C₁ E) (concrete₂ : LTS C₂ E)
    (invariant₁ : C₁ → Prop) (invariant₂ : C₂ → Prop) (commConcrete : E → E → Option E)
    (closed₁ : ∀ {first last event}, invariant₁ first → concrete₁.step first event last → invariant₁ last)
    (closed₂ : ∀ {first last event}, invariant₂ first → concrete₂.step first event last → invariant₂ last)
    {first last : C₁ × C₂} {event : E} (initial : pairedInvariant invariant₁ invariant₂ first)
    (legal : (sync concrete₁ concrete₂ commConcrete).step first event last) :
    pairedInvariant invariant₁ invariant₂ last := by
  rcases legal with ⟨left, unchanged⟩ | ⟨right, unchanged⟩ | ⟨a, b, _, left, right⟩
  · exact ⟨closed₁ initial.1 left, unchanged ▸ initial.2⟩
  · exact ⟨unchanged ▸ initial.1, closed₂ initial.2 right⟩
  · exact ⟨closed₁ initial.1 left, closed₂ initial.2 right⟩

theorem calibrated_step (concrete₁ : LTS C₁ E) (concrete₂ : LTS C₂ E)
    (reference₁ : LTS Q₁ B) (reference₂ : LTS Q₂ B)
    (invariant₁ : C₁ → Prop) (invariant₂ : C₂ → Prop)
    (project₁ : C₁ → Q₁) (project₂ : C₂ → Q₂)
    (input₁ : E → I₁) (input₂ : E → I₂) (observed : E → B)
    (commConcrete : E → E → Option E) (commReference : B → B → Option B)
    (uniform₁ : Calibration.Uniform concrete₁ invariant₁ project₁ input₁ observed)
    (uniform₂ : Calibration.Uniform concrete₂ invariant₂ project₂ input₂ observed)
    (samples₁ : Calibration.Samples concrete₁ reference₁ invariant₁ project₁ input₁ observed)
    (samples₂ : Calibration.Samples concrete₂ reference₂ invariant₂ project₂ input₂ observed)
    (compatible : CommunicationCompatible observed commConcrete commReference)
    {first last : C₁ × C₂} {event : E} (initial : pairedInvariant invariant₁ invariant₂ first)
    (legal : (sync concrete₁ concrete₂ commConcrete).step first event last) :
    (sync reference₁ reference₂ commReference).step
      (pairedProject project₁ project₂ first) (observed event) (pairedProject project₁ project₂ last) := by
  rcases legal with ⟨left, unchanged⟩ | ⟨right, unchanged⟩ | ⟨a, b, communicates, left, right⟩
  · exact Or.inl ⟨Calibration.calibrated_step concrete₁ reference₁ invariant₁ project₁ input₁ observed
      uniform₁ samples₁ initial.1 left, congrArg project₂ unchanged⟩
  · exact Or.inr (Or.inl ⟨Calibration.calibrated_step concrete₂ reference₂ invariant₂ project₂ input₂ observed
      uniform₂ samples₂ initial.2 right, congrArg project₁ unchanged⟩)
  · exact Or.inr (Or.inr ⟨observed a, observed b, compatible communicates,
      Calibration.calibrated_step concrete₁ reference₁ invariant₁ project₁ input₁ observed
        uniform₁ samples₁ initial.1 left,
      Calibration.calibrated_step concrete₂ reference₂ invariant₂ project₂ input₂ observed
        uniform₂ samples₂ initial.2 right⟩)

/-- The selector consumes recorded product steps without selecting their provenance. -/
theorem correct (concrete₁ : LTS C₁ E) (concrete₂ : LTS C₂ E)
    (reference₁ : LTS Q₁ B) (reference₂ : LTS Q₂ B)
    (invariant₁ : C₁ → Prop) (invariant₂ : C₂ → Prop)
    (project₁ : C₁ → Q₁) (project₂ : C₂ → Q₂)
    (input₁ : E → I₁) (input₂ : E → I₂) (observed : E → B)
    (commConcrete : E → E → Option E) (commReference : B → B → Option B)
    (uniform₁ : Calibration.Uniform concrete₁ invariant₁ project₁ input₁ observed)
    (uniform₂ : Calibration.Uniform concrete₂ invariant₂ project₂ input₂ observed)
    (samples₁ : Calibration.Samples concrete₁ reference₁ invariant₁ project₁ input₁ observed)
    (samples₂ : Calibration.Samples concrete₂ reference₂ invariant₂ project₂ input₂ observed)
    (compatible : CommunicationCompatible observed commConcrete commReference)
    (closed₁ : ∀ {first last event}, invariant₁ first → concrete₁.step first event last → invariant₁ last)
    (closed₂ : ∀ {first last event}, invariant₂ first → concrete₂.step first event last → invariant₂ last) :
    (Calibration.selector (pairedProject project₁ project₂) observed).Correct
      (sync concrete₁ concrete₂ commConcrete) (sync reference₁ reference₂ commReference)
      (Calibration.Related (pairedInvariant invariant₁ invariant₂) (pairedProject project₁ project₂))
      (fun event => [observed event]) (fun label => [label]) := by
  constructor
  intro first last state memory initial event legal
  obtain ⟨initialInvariant, rfl⟩ := initial
  exact ⟨.cons (calibrated_step concrete₁ concrete₂ reference₁ reference₂ invariant₁ invariant₂
    project₁ project₂ input₁ input₂ observed commConcrete commReference uniform₁ uniform₂ samples₁ samples₂
    compatible initialInvariant legal) (.nil _),
    ⟨closed concrete₁ concrete₂ invariant₁ invariant₂ commConcrete closed₁ closed₂ initialInvariant legal, rfl⟩,
    rfl⟩

/-- Prop-valued paths retain every recorded label and both projected endpoints. -/
theorem path (concrete₁ : LTS C₁ E) (concrete₂ : LTS C₂ E)
    (reference₁ : LTS Q₁ B) (reference₂ : LTS Q₂ B)
    (invariant₁ : C₁ → Prop) (invariant₂ : C₂ → Prop)
    (project₁ : C₁ → Q₁) (project₂ : C₂ → Q₂)
    (input₁ : E → I₁) (input₂ : E → I₂) (observed : E → B)
    (commConcrete : E → E → Option E) (commReference : B → B → Option B)
    (uniform₁ : Calibration.Uniform concrete₁ invariant₁ project₁ input₁ observed)
    (uniform₂ : Calibration.Uniform concrete₂ invariant₂ project₂ input₂ observed)
    (samples₁ : Calibration.Samples concrete₁ reference₁ invariant₁ project₁ input₁ observed)
    (samples₂ : Calibration.Samples concrete₂ reference₂ invariant₂ project₂ input₂ observed)
    (compatible : CommunicationCompatible observed commConcrete commReference)
    (closed₁ : ∀ {first last event}, invariant₁ first → concrete₁.step first event last → invariant₁ last)
    (closed₂ : ∀ {first last event}, invariant₂ first → concrete₂.step first event last → invariant₂ last)
    {first last : C₁ × C₂} {word : List E}
    (walk : (sync concrete₁ concrete₂ commConcrete).Path word first last)
    (initial : pairedInvariant invariant₁ invariant₂ first) :
    (sync reference₁ reference₂ commReference).Path (word.map observed)
      (pairedProject project₁ project₂ first) (pairedProject project₁ project₂ last) ∧
      pairedInvariant invariant₁ invariant₂ last := by
  induction walk with
  | nil => exact ⟨.nil _, initial⟩
  | cons legal tail ih =>
      obtain ⟨tailPath, finalInvariant⟩ := ih
        (closed concrete₁ concrete₂ invariant₁ invariant₂ commConcrete closed₁ closed₂ initial legal)
      exact ⟨.cons (calibrated_step concrete₁ concrete₂ reference₁ reference₂ invariant₁ invariant₂
        project₁ project₂ input₁ input₂ observed commConcrete commReference uniform₁ uniform₂ samples₁ samples₂
        compatible initial legal) tailPath, finalInvariant⟩

/-- The existing selector fold certifies the supplied execution, without an availability claim. -/
theorem run (concrete₁ : LTS C₁ E) (concrete₂ : LTS C₂ E)
    (reference₁ : LTS Q₁ B) (reference₂ : LTS Q₂ B)
    (invariant₁ : C₁ → Prop) (invariant₂ : C₂ → Prop)
    (project₁ : C₁ → Q₁) (project₂ : C₂ → Q₂)
    (input₁ : E → I₁) (input₂ : E → I₂) (observed : E → B)
    (commConcrete : E → E → Option E) (commReference : B → B → Option B)
    (uniform₁ : Calibration.Uniform concrete₁ invariant₁ project₁ input₁ observed)
    (uniform₂ : Calibration.Uniform concrete₂ invariant₂ project₂ input₂ observed)
    (samples₁ : Calibration.Samples concrete₁ reference₁ invariant₁ project₁ input₁ observed)
    (samples₂ : Calibration.Samples concrete₂ reference₂ invariant₂ project₂ input₂ observed)
    (compatible : CommunicationCompatible observed commConcrete commReference)
    (closed₁ : ∀ {first last event}, invariant₁ first → concrete₁.step first event last → invariant₁ last)
    (closed₂ : ∀ {first last event}, invariant₂ first → concrete₂.step first event last → invariant₂ last)
    {first last : C₁ × C₂} (execution : Execution (sync concrete₁ concrete₂ commConcrete) first last)
    (initial : pairedInvariant invariant₁ invariant₂ first) :
    (sync reference₁ reference₂ commReference).Path (execution.word.map observed)
      (pairedProject project₁ project₂ first) (pairedProject project₁ project₂ last) ∧
      pairedInvariant invariant₁ invariant₂ last := by
  have certified := (correct concrete₁ concrete₂ reference₁ reference₂ invariant₁ invariant₂
    project₁ project₂ input₁ input₂ observed commConcrete commReference uniform₁ uniform₂ samples₁ samples₂
    compatible closed₁ closed₂).run execution
      (state := pairedProject project₁ project₂ first) (memory := ()) ⟨initial, rfl⟩
  rw [Calibration.selector_run] at certified
  exact ⟨certified.1, certified.2.1.1⟩

end Minerva.Transition.Synchronization

/-- info: 'Minerva.Transition.Synchronization.closed' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Synchronization.closed

/-- info: 'Minerva.Transition.Synchronization.calibrated_step' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Synchronization.calibrated_step

/-- info: 'Minerva.Transition.Synchronization.correct' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Synchronization.correct

/-- info: 'Minerva.Transition.Synchronization.path' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Synchronization.path

/-- info: 'Minerva.Transition.Synchronization.run' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Synchronization.run
