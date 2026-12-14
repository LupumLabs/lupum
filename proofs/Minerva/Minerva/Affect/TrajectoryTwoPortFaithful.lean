import Minerva.Affect.TrajectoryTwoPort

/-!
# Faithful public families at the two-entry corner

This module proves that the public family of a view tree identifies the tree at the two-entry
corner of `Minerva.Affect.TrajectoryTwoPort`.

* `forget_injective`: two trees with the same `forget` family are equal. The proof reads the
  family at the two probe rows `probeF₁` and `probeF₂` only (`forget_probe_separates`).
  `forget_one_probe_insufficient`: no single row separates the 25 trees.
* `conj_injective`: two trees with the same `conj ∘ forget` family are equal. The proof reads
  the five probe rows `probeC₁` to `probeC₅` (`conj_probe_separates`).
* `order_forget_count`: `ijTree` and `jiTree` differ under `forget` on 224 of the 400
  interpretations, against 192 under `conj` (`order_count`). `order_play_count`: their plays
  differ on all 400.

Non-claims. Empty captures and empty residual packets only. The probe rows identify the 25
trees of this corner; this module gives no faithfulness result for captures, bundles or the
general interface. The minimality of five probe rows
under `conj` is a computed fact of the report and is not mechanized here.
-/

namespace Minerva.Affect.TrajectoryTwoPortFaithful

open Minerva.Affect.TrajectoryTwoPort

/-! ## Probe rows for the exact public answer -/

/-- Probe row 1 under `forget`: `i.F = true`, `i.D` normal, `j.F = false`, `j.D` normal. -/
def probeF₁ : Interp := ⟨.normal true, .normal, .normal false, .normal⟩

/-- Probe row 2 under `forget`: `i.F = false`, `i.D` refuses, `j.F = true`, `j.D` faults. -/
def probeF₂ : Interp := ⟨.normal false, .refuse, .normal true, .fault⟩

/-- The two probe rows separate the 25 trees under `forget`. -/
theorem forget_probe_separates : ∀ t ∈ allTrees, ∀ t' ∈ allTrees,
    forget (eval t probeF₁) = forget (eval t' probeF₁) →
      forget (eval t probeF₂) = forget (eval t' probeF₂) → t = t' := by
  decide

/-- D2 at the corner: the `forget` family identifies the tree. -/
theorem forget_injective (t t' : Tree)
    (h : ∀ Φ, forget (eval t Φ) = forget (eval t' Φ)) : t = t' :=
  forget_probe_separates t (mem_allTrees t) t' (mem_allTrees t') (h _) (h _)

/-- No single row separates the 25 trees under `forget`. -/
theorem forget_one_probe_insufficient : ∀ Φ ∈ allInterps, ∃ t ∈ allTrees, ∃ t' ∈ allTrees,
    t ≠ t' ∧ forget (eval t Φ) = forget (eval t' Φ) := by
  decide +kernel

/-! ## Probe rows for the client map -/

/-- Probe row 1 under `conj`: `(true, unit, false, refuse)`. -/
def probeC₁ : Interp := ⟨.normal true, .normal, .normal false, .refuse⟩

/-- Probe row 2 under `conj`: `(false, unit, refuse, unit)`. -/
def probeC₂ : Interp := ⟨.normal false, .normal, .refuse, .normal⟩

/-- Probe row 3 under `conj`: `(false, refuse, true, refuse)`. -/
def probeC₃ : Interp := ⟨.normal false, .refuse, .normal true, .refuse⟩

/-- Probe row 4 under `conj`: `(refuse, refuse, fault, unit)`. -/
def probeC₄ : Interp := ⟨.refuse, .refuse, .fault, .normal⟩

/-- Probe row 5 under `conj`: `(refuse, fault, false, diverge)`. -/
def probeC₅ : Interp := ⟨.refuse, .fault, .normal false, .diverge⟩

/-- The five probe rows separate the 25 trees under `conj ∘ forget`. -/
theorem conj_probe_separates : ∀ t ∈ allTrees, ∀ t' ∈ allTrees,
    conj (forget (eval t probeC₁)) = conj (forget (eval t' probeC₁)) →
      conj (forget (eval t probeC₂)) = conj (forget (eval t' probeC₂)) →
      conj (forget (eval t probeC₃)) = conj (forget (eval t' probeC₃)) →
      conj (forget (eval t probeC₄)) = conj (forget (eval t' probeC₄)) →
      conj (forget (eval t probeC₅)) = conj (forget (eval t' probeC₅)) → t = t' := by
  decide

/-- D2 at the corner: the `conj ∘ forget` family identifies the tree. The client map
keeps the normal and abnormal tags, so the abnormal probes still separate. -/
theorem conj_injective (t t' : Tree)
    (h : ∀ Φ, conj (forget (eval t Φ)) = conj (forget (eval t' Φ))) : t = t' :=
  conj_probe_separates t (mem_allTrees t) t' (mem_allTrees t') (h _) (h _) (h _) (h _) (h _)

/-! ## Order counts -/

/-- The two order families differ under `forget` on 224 of the 400 interpretations:
`(6 + 6 + 2) · 16`. -/
theorem order_forget_count :
    (allInterps.filter fun Φ => forget (eval ijTree Φ) ≠ forget (eval jiTree Φ)).length =
      224 := by
  decide +kernel

/-- The two order plays differ on all 400 interpretations: the first entry differs. -/
theorem order_play_count :
    (allInterps.filter fun Φ => eval ijTree Φ ≠ eval jiTree Φ).length = 400 := by
  decide +kernel

end Minerva.Affect.TrajectoryTwoPortFaithful

/-! ## Axiom footprint -/

/-- info: 'Minerva.Affect.TrajectoryTwoPortFaithful.probeF₁' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortFaithful.probeF₁

/-- info: 'Minerva.Affect.TrajectoryTwoPortFaithful.probeF₂' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortFaithful.probeF₂

/-- info: 'Minerva.Affect.TrajectoryTwoPortFaithful.forget_probe_separates' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortFaithful.forget_probe_separates

/-- info: 'Minerva.Affect.TrajectoryTwoPortFaithful.forget_injective' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortFaithful.forget_injective

/-- info: 'Minerva.Affect.TrajectoryTwoPortFaithful.forget_one_probe_insufficient' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortFaithful.forget_one_probe_insufficient

/-- info: 'Minerva.Affect.TrajectoryTwoPortFaithful.probeC₁' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortFaithful.probeC₁

/-- info: 'Minerva.Affect.TrajectoryTwoPortFaithful.probeC₂' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortFaithful.probeC₂

/-- info: 'Minerva.Affect.TrajectoryTwoPortFaithful.probeC₃' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortFaithful.probeC₃

/-- info: 'Minerva.Affect.TrajectoryTwoPortFaithful.probeC₄' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortFaithful.probeC₄

/-- info: 'Minerva.Affect.TrajectoryTwoPortFaithful.probeC₅' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortFaithful.probeC₅

/-- info: 'Minerva.Affect.TrajectoryTwoPortFaithful.conj_probe_separates' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortFaithful.conj_probe_separates

/-- info: 'Minerva.Affect.TrajectoryTwoPortFaithful.conj_injective' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortFaithful.conj_injective

/-- info: 'Minerva.Affect.TrajectoryTwoPortFaithful.order_forget_count' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortFaithful.order_forget_count

/-- info: 'Minerva.Affect.TrajectoryTwoPortFaithful.order_play_count' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryTwoPortFaithful.order_play_count
