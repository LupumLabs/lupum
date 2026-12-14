import MinervaOrder.SpinePassageFormula

/-!
# A completed-value test does not imply contextual closure

Both roots reject the isolated terminal atom. One preceding step exposes
different handoff values to the same receiver and separates the composites.
-/

namespace MinervaOrder.Spine.PassageFormulaExamples

open ObservationFormula Passage

def sender : LTS (Fin 4) Unit :=
  ⟨fun s _ t => (s = 0 ∧ t = 2) ∨ (s = 1 ∧ t = 3)⟩

def senderObservation : Observation (Fin 4) Unit Bool :=
  ⟨fun _ => (), fun s => s == 3⟩

def receiver : LTS Bool Unit := ⟨fun _ _ _ => False⟩

def receiverObservation : Observation Bool Unit Bool := ⟨fun _ => (), id⟩

def atom : ObservationFormula Unit Unit Bool := .completed (fun b => b = true)

def client : ObservationFormula (Label Unit Unit) (Unit ⊕ (Bool × Unit))
    (Option (Bool × Bool)) :=
  .dia (.upstream ()) (.dia .handoff (.completed (fun value => value = some (true, true))))

theorem isolated_atom_agrees :
    ObservationFormula.Sat sender senderObservation 0 atom ↔
      ObservationFormula.Sat sender senderObservation 1 atom := by
  apply iff_of_false
  · intro h
    exact h.1 () 2 (Or.inl ⟨rfl, rfl⟩)
  · intro h
    exact h.1 () 3 (Or.inr ⟨rfl, rfl⟩)

theorem context_distinguishes :
    ¬ObservationFormula.Sat (system sender receiver senderObservation.result id)
      (observation senderObservation receiverObservation) (.upstream 0) client ∧
    ObservationFormula.Sat (system sender receiver senderObservation.result id)
      (observation senderObservation receiverObservation) (.upstream 1) client := by
  constructor
  · rw [upstream_formula_sat]
    simp [client, upstreamFormula, downstreamFormula, ObservationFormula.Sat,
      sender, senderObservation, receiver, receiverObservation, LTS.Terminal]
  · rw [upstream_formula_sat]
    simp [client, upstreamFormula, downstreamFormula, ObservationFormula.Sat,
      sender, senderObservation, receiver, receiverObservation, LTS.Terminal]

theorem inverse_image_missing :
    upstreamFormula receiver receiverObservation id client ∉
      ({atom} : Set (ObservationFormula Unit Unit Bool)) := by
  intro member
  have agree : ∀ ψ ∈ ({atom} : Set (ObservationFormula Unit Unit Bool)),
      ObservationFormula.Sat sender senderObservation 0 ψ ↔
        ObservationFormula.Sat sender senderObservation 1 ψ := by
    intro ψ hψ
    have heq : ψ = atom := hψ
    subst ψ
    exact isolated_atom_agrees
  have h := fragment_preserves_context {atom} agree client member
  exact context_distinguishes.1 (h.mpr context_distinguishes.2)

theorem sender_terminal_is_not_composite_terminal :
    sender.Terminal 3 ∧
    ¬ObservationFormula.Sat (system sender receiver senderObservation.result id)
      (observation senderObservation receiverObservation) (.upstream 3) (.completed (fun _ => True)) := by
  constructor
  · intro _ t h
    rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  · intro h
    exact upstream_not_terminal 3 h.1

end MinervaOrder.Spine.PassageFormulaExamples

/-- info: 'MinervaOrder.Spine.PassageFormulaExamples.isolated_atom_agrees' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.PassageFormulaExamples.isolated_atom_agrees

/-- info: 'MinervaOrder.Spine.PassageFormulaExamples.context_distinguishes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.PassageFormulaExamples.context_distinguishes

/-- info: 'MinervaOrder.Spine.PassageFormulaExamples.inverse_image_missing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.PassageFormulaExamples.inverse_image_missing

/-- info: 'MinervaOrder.Spine.PassageFormulaExamples.sender_terminal_is_not_composite_terminal' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.PassageFormulaExamples.sender_terminal_is_not_composite_terminal
