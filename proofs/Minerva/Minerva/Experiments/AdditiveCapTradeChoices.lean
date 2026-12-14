import Minerva.Order.PartialAssignment
import Mathlib.Data.Finset.Defs

set_option warningAsError true

/-! A trade support is a disjunction of fixed opposite-color assignments. -/

namespace Minerva.Experiments.AdditiveCapCertificates

open Minerva.Order.PartialAssignment

/-- Split every supplied support exactly when opposite-color witnesses can be chosen jointly. -/
theorem tradeColoring_iff_compatibleChoices {I P : Type*} [DecidableEq P]
    (supports : I → Finset P) :
    (∃ color : P → Bool, ∀ i,
        (∃ p ∈ supports i, color p = false) ∧ (∃ p ∈ supports i, color p = true)) ↔
      ∃ zero one : I → P, (∀ i, zero i ∈ supports i ∧ one i ∈ supports i) ∧
        ∀ i j, zero i ≠ one j := by
  constructor
  · rintro ⟨color, split⟩
    let zero (i : I) := Classical.choose (split i).1
    let one (i : I) := Classical.choose (split i).2
    have hz (i : I) : zero i ∈ supports i ∧ color (zero i) = false :=
      Classical.choose_spec (split i).1
    have ho (i : I) : one i ∈ supports i ∧ color (one i) = true :=
      Classical.choose_spec (split i).2
    refine ⟨zero, one, fun i => ⟨(hz i).1, (ho i).1⟩, ?_⟩
    intro i j same
    have opposite := (hz i).2
    rw [same, (ho j).2] at opposite
    contradiction
  · rintro ⟨zero, one, selected, distinct⟩
    let bindings (i : I) (p : P) : Option Bool :=
      if p = zero i then some false else if p = one i then some true else none
    have readBinding (i : I) (p : P) (value : Bool) (binding : bindings i p = some value) :
        (p = zero i ∧ value = false) ∨ (p = one i ∧ value = true) := by
      by_cases first : p = zero i
      · exact Or.inl ⟨first, by simpa [bindings, first] using binding.symm⟩
      · by_cases second : p = one i
        · exact Or.inr ⟨second, by
            simpa only [bindings, if_neg first, if_pos second, Option.some.injEq] using binding.symm⟩
        · simp [bindings, first, second] at binding
    have compatible : Compatible bindings := by
      intro i j p v w hv hw
      rcases readBinding i p v hv with ⟨left, rfl⟩ | ⟨left, rfl⟩ <;>
        rcases readBinding j p w hw with ⟨right, rfl⟩ | ⟨right, rfl⟩
      · rfl
      · exact (distinct i j (left.symm.trans right)).elim
      · exact (distinct j i (right.symm.trans left)).elim
      · rfl
    obtain ⟨joint, retains⟩ := (compatible_iff_joint bindings).mp compatible
    refine ⟨fun p => (joint p).getD false, fun i => ?_⟩
    have left := retains i (zero i) false (by simp [bindings])
    have right := retains i (one i) true (by simp [bindings, Ne.symm (distinct i i)])
    exact ⟨⟨zero i, (selected i).1, by simp [left]⟩, ⟨one i, (selected i).2, by simp [right]⟩⟩

end Minerva.Experiments.AdditiveCapCertificates

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.tradeColoring_iff_compatibleChoices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.AdditiveCapCertificates.tradeColoring_iff_compatibleChoices
