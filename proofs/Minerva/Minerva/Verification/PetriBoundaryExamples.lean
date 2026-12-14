import Minerva.Verification.PetriBoundary

/-! Omitted calls, shared resources, and the distinction from public event admission. -/

namespace Minerva.Verification.PetriBoundary.Examples
open Aeneas Aeneas.Std
open MinervaOrder.PetriNet MinervaOrder.Spine Minerva.Petri
open Minerva.Integration.PetriBoundary
open Minerva.Verification.PetriEvent Minerva.Verification.PetriAssembly

/-- The absent component has a deliberately unaffordable local action. -/
private def leftNet : Net (Unit ⊕ Unit) Unit :=
  ⟨fun _ _ => 9, fun _ _ => 0, fun _ => 1⟩
private def rightNet : Net (Unit ⊕ Unit) Unit :=
  ⟨fun p _ => Sum.elim (fun _ => 1) (fun _ => 0) p, fun _ _ => 0, fun _ => 1⟩
private def composed : Net (Unit ⊕ (Unit ⊕ Unit)) Unit :=
  plug (fun _ => 1)
    (align leftNet.initial (Function.Embedding.refl _) (fun _ => none) leftNet)
    (align rightNet.initial (Function.Embedding.refl _) (fun _ => some ()) rightNet)
private theorem enabled : Enabled composed (fun _ => 1) () := by
  intro p
  rcases p with b | (l | c) <;>
    simp [composed, plug, synchronize, align, extendRow, rightNet]

/-- No demand from the skipped component, even though its own action is disabled. -/
theorem skipped_action_does_not_block :
    ¬Enabled leftNet (fun _ => 1) () ∧ Enabled composed (fun _ => 1) () := by
  refine ⟨?_, enabled⟩
  intro h
  have impossible := h (.inl ())
  norm_num [leftNet] at impossible

/-- Another component can consume a shared token while the skipped private place stays fixed. -/
theorem omitted_component_shared_place_changes :
    fire composed (fun _ => 1) () enabled (.inl ()) = 0 ∧
    fire composed (fun _ => 1) () enabled (.inr (.inl ())) = 1 := by
  norm_num [fire, composed, plug, synchronize, align, extendRow, rightNet]

/-- Successful calls retain their real operands and are not preceded by a fake zero call. -/
theorem right_only_trace {width : ℕ} {X Y : Type*}
    (lp rp : Unit ↪ Fin width) (N : Net Unit X) (K : Net Unit Y) (a : Y)
    (event : Std.Usize) (before after : Rows)
    (call : RowCall width event (align (fun _ => 0) rp (fun _ => some a) K) before after) :
    RowTrace width event (selectedCalls lp N none ++ selectedCalls rp K (some a)) before after :=
  .cons call (.nil after)

/-- This empty accumulation trace says nothing about public event admission. -/
theorem all_none_has_no_calls {width : ℕ} {X Y : Type*}
    (lp rp : Unit ↪ Fin width) (N : Net Unit X) (K : Net Unit Y)
    (event : Std.Usize) (rows : Rows) :
    selectedCalls lp N none ++ selectedCalls rp K none = [] ∧
      RowTrace width event (selectedCalls lp N none ++ selectedCalls rp K none) rows rows :=
  ⟨rfl, .nil rows⟩

end Minerva.Verification.PetriBoundary.Examples
/-- info: 'Minerva.Verification.PetriBoundary.Examples.skipped_action_does_not_block' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriBoundary.Examples.skipped_action_does_not_block
/-- info: 'Minerva.Verification.PetriBoundary.Examples.omitted_component_shared_place_changes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriBoundary.Examples.omitted_component_shared_place_changes
/-- info: 'Minerva.Verification.PetriBoundary.Examples.right_only_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriBoundary.Examples.right_only_trace
/-- info: 'Minerva.Verification.PetriBoundary.Examples.all_none_has_no_calls' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriBoundary.Examples.all_none_has_no_calls
