import Minerva.Transition.OpenWeightedDerivation
import Mathlib.Data.Fintype.Sum

set_option autoImplicit false

namespace Minerva.Transition.OpenWeightedDerivation.Examples

open WeightedFiniteDerivation

/-- The listed alternatives are complete two-position rules. False selects
(3,3), true selects (0,4). Boundary entries have a tempting local halt that
the link must disable. A parameter retains terminal exposure at the root. -/
private def arrivals (allow : List Bool) (exposure : Nat) (repeated : Bool) : System (Unit ⊕ Bool) where
  Rule _ := Bool
  choices
    | .inl _ => allow
    | .inr _ => [false]
  arity {q} _ := q.elim (fun _ => 2) (fun _ => 0)
  target _ i := .inr (!repeated && i.val != 0)
  weight r i := if r then (if i.val = 0 then 0 else 4) else 3
  localCost {q} _ := q.elim (fun _ => exposure) (fun _ => 0)

/-- A finite suffix can halt at each typed entry at the corresponding price. -/
private def ending (first second : Nat) : System Bool where
  Rule _ := Unit
  choices _ := [()]
  arity _ := 0
  target _ i := i.elim0
  weight _ i := i.elim0
  localCost {q} _ := if q then second else first

private abbrev root : Unit ⊕ Bool := .inl ()

private theorem solve (allow : List Bool) (exposure : Nat) (repeated : Bool) (a b : Nat) :
    optimum (serial (arrivals allow exposure repeated) (ending a b)) root =
      layer (serial (arrivals allow exposure repeated) (ending a b)) 3 root :=
  (layer_eq_optimum _ (by decide) _).symm

/-- The locally preferred complete rule has cost seven under the new
continuation; preserving both whole alternatives gives the true minimum four. -/
theorem local_choice_reverses :
    optimum (serial (arrivals [false] 0 false) (ending 0 0)) root = 3 ∧
    optimum (serial (arrivals [true] 0 false) (ending 0 0)) root = 4 ∧
    optimum (serial (arrivals [false] 0 false) (ending 4 0)) root = 7 ∧
    optimum (serial (arrivals [false, true] 0 false) (ending 4 0)) root = 4 := by
  simp only [solve]
  decide

/-- The coordinatewise hybrid (0,3) is absent. At demands (3,0) it
predicts three, whereas the full linked grammar costs four. -/
theorem coordinatewise_mixing_fails :
    max (0 + 3) (3 + 0) = 3 ∧
    optimum (serial (arrivals [false, true] 0 false) (ending 3 0)) root = 4 := by
  rw [solve]
  decide

/-- All priced branches fit at four, but the earlier terminal exposure nine
remains chargeable at the root. -/
theorem terminal_exposure_survives :
    optimum (serial (arrivals [false, true] 9 false) (ending 4 0)) root = 9 := by
  rw [solve]
  decide

/-- Both positions hit the first entry with demand three. Keeping only its
position of weight zero would omit the required position of weight four. -/
theorem repeated_entry_keeps_both_positions :
    optimum (serial (arrivals [true] 0 true) (ending 3 0)) root = 7 := by
  rw [solve]
  decide

/-- A boundary that cannot finish has no legal shortcut through the
prefix's local halt. -/
private def blocked : System Bool := { ending 0 0 with choices := fun _ => [] }

theorem mandatory_handoff_blocks_halt :
    Nonempty (Tree (arrivals [true] 0 false) (.inr false)) ∧
    ¬ Nonempty (Tree (serial (arrivals [true] 0 false) blocked) root) := by
  refine ⟨⟨.step false (by change false ∈ [false]; decide) fun i => i.elim0⟩, ?_⟩
  apply (optimum_eq_top_iff _ _).1
  rw [← layer_eq_optimum _ (h := 3) (by decide)]
  decide

/-- Entry first transfers to the interior, which either returns at zero
weight or takes a finite halt of cost four. -/
private def feedbackLoop : System (Unit ⊕ Unit) where
  Rule _ := Bool
  choices
    | .inl _ => [true, false]
    | .inr _ => [true]
  arity r := if r then 1 else 0
  target {q} _ _ := q.elim (fun _ => .inr ()) (fun _ => .inl ())
  weight _ _ := 0
  localCost r := if r then 0 else 4

private theorem loop_open (d : Unit → Value) :
    optimum (priced feedbackLoop d) = layer (priced feedbackLoop d) 2 :=
  funext fun q => (layer_eq_optimum _ (by decide) q).symm

/-- A spurious zero fixed point survives a genuine open segment. The real
finite optimum and greatest fixed point is four. -/
theorem feedback_zero_is_spurious :
    feedback feedbackLoop (fun _ => 0) = (fun _ => 0) ∧
    feedback feedbackLoop (fun _ => 4) = (fun _ => 4) ∧
    optimum feedbackLoop (.inr ()) = 4 := by
  refine ⟨?_, ?_, ?_⟩
  · funext e
    rw [feedback, loop_open]
    cases e
    decide
  · funext e
    rw [feedback, loop_open]
    cases e
    decide
  · rw [← layer_eq_optimum _ (h := 2) (by decide)]
    decide

/-- Distinct types for published entries (Bool) and suffix controls (Fin 2).
The checked packet supplies the two actual suffix witnesses. -/
private def suffixControls : System (Fin 2) where
  Rule _ := Unit
  choices _ := [()]
  arity _ := 0
  target _ i := i.elim0
  weight _ i := i.elim0
  localCost {q} _ := if q = 0 then 4 else 0

private def binding (e : Bool) : Fin 2 := if e then 1 else 0
private def packet : Packet 2 := produce suffixControls (Equiv.refl _)
private def labels := packet.value (Equiv.refl (Fin 2))
private def verified : Certificate suffixControls labels :=
  certificateOfCheck suffixControls (produce_checked suffixControls (Equiv.refl _))

private def tariff (e : Bool) : Nat := if e then 0 else 4
private theorem tariff_exact (e : Bool) : (tariff e : Value) = (labels ∘ binding) e := by
  cases e <;> decide +kernel

private def plan : Tree (priced (arrivals [false, true] 0 false) (labels ∘ binding)) root :=
  Tree.step (S := priced _ _) (q := root) true (by change true ∈ [false, true]; decide) fun i =>
    quote _ _ (!false && i.val != 0) _ (tariff_exact _)

private def linkedPlan := wireChecked (arrivals [false, true] 0 false) binding suffixControls
  labels verified plan

theorem checked_plan_cost : linkedPlan.cost _ = 4 := by
  exact (wireChecked_cost _ _ _ _ verified plan).trans (by decide)

#guard (linkedPlan.cost _) == 4

end Minerva.Transition.OpenWeightedDerivation.Examples

/-- info: 'Minerva.Transition.OpenWeightedDerivation.Examples.checked_plan_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenWeightedDerivation.Examples.checked_plan_cost

/-- info: 'Minerva.Transition.OpenWeightedDerivation.Examples.coordinatewise_mixing_fails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenWeightedDerivation.Examples.coordinatewise_mixing_fails

/-- info: 'Minerva.Transition.OpenWeightedDerivation.Examples.feedback_zero_is_spurious' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenWeightedDerivation.Examples.feedback_zero_is_spurious

/-- info: 'Minerva.Transition.OpenWeightedDerivation.Examples.local_choice_reverses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenWeightedDerivation.Examples.local_choice_reverses

/-- info: 'Minerva.Transition.OpenWeightedDerivation.Examples.mandatory_handoff_blocks_halt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenWeightedDerivation.Examples.mandatory_handoff_blocks_halt

/-- info: 'Minerva.Transition.OpenWeightedDerivation.Examples.repeated_entry_keeps_both_positions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenWeightedDerivation.Examples.repeated_entry_keeps_both_positions

/-- info: 'Minerva.Transition.OpenWeightedDerivation.Examples.terminal_exposure_survives' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenWeightedDerivation.Examples.terminal_exposure_survives
