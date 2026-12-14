import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.DeriveFintype
import Minerva.Experiments.CutLogic.Frames

/-!
# An image certificate for the eleven-point shared-fork frame

 §16 asks whether its eleven-point stress candidate can be obtained from a rectangle.
The rows of `label` give a ten-by-ten witness. The kernel checks both the Hasse diagram
of the target and the full future of each cell. The search that discovered the array
is outside the proof.
-/

namespace Minerva.Experiments.CutLogic.SharedFork

/-- The eleven points from the stress candidate, with the report's names. -/
inductive World
  | r | a | b | c | d | e | f | g | k | h | t
  deriving DecidableEq, Fintype

open World

/-- Principal up-sets of the frame. -/
def future : World → Finset World
  | r => Finset.univ
  | a => {a, c, d, e, f, g, k, h, t}
  | b => {b, c, d, e, f, g, k, h, t}
  | c => {c, e, f, k, h, t}
  | d => {d, e, f, g, k, h, t}
  | e => {e, t}
  | f => {f, k, h, t}
  | g => {g, e, t}
  | k => {k, h, t}
  | h => {h, t}
  | t => {t}

instance : PartialOrder World where
  le x y := y ∈ future x
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide

instance (p q : World) : Decidable (p ≤ q) := inferInstanceAs (Decidable (q ∈ future p))

/-- The listed edges of the stress candidate. -/
def covers : World → Finset World
  | r => {a, b}
  | a | b => {c, d}
  | c => {e, f}
  | d => {g, f}
  | e | h => {t}
  | f => {k}
  | g => {e}
  | k => {h}
  | t => ∅

/-- The order used by the certificate has exactly the fifteen stated cover edges. -/
theorem covBy_iff (x y : World) : x ⋖ y ↔ y ∈ covers x := by
  letI : DecidableRel (α := World) (· < ·) := decidableLTOfDecidableLE
  change (x < y ∧ ∀ ⦃z⦄, x < z → ¬z < y) ↔ y ∈ covers x
  revert x y
  decide

/-- Labels by row, starting with the row containing the least cell. -/
def label (p : Fin 10 × Fin 10) : World :=
  ![![r, b, b, b, b, b, c, c, c, e],
    ![a, d, d, d, d, d, f, f, f, t],
    ![a, d, d, d, d, d, f, f, k, t],
    ![a, d, d, d, d, d, f, k, h, t],
    ![a, d, d, d, g, g, t, t, t, t],
    ![a, d, d, d, g, e, t, t, t, t],
    ![c, f, f, f, t, t, t, t, t, t],
    ![c, f, f, k, t, t, t, t, t, t],
    ![c, f, k, h, t, t, t, t, t, t],
    ![e, t, t, t, t, t, t, t, t, t]] p.2 p.1

/-- A short list of cells for each label. Their downward closures describe exactly which
cells can see that label. -/
private def witnesses : World → List (Fin 10 × Fin 10)
  | r => [(0, 0)]
  | a => [(0, 5)]
  | b => [(5, 0)]
  | c => [(8, 0), (0, 8)]
  | d => [(5, 3), (3, 5)]
  | e => [(9, 0), (5, 5), (0, 9)]
  | f => [(8, 1), (7, 2), (6, 3), (3, 6), (2, 7), (1, 8)]
  | g => [(5, 4), (4, 5)]
  | k => [(8, 2), (7, 3), (3, 7), (2, 8)]
  | h => [(8, 3), (3, 8)]
  | t => [(9, 9)]

private theorem witnesses_label : ∀ q, (witnesses q).all (fun z => decide (label z = q)) = true := by decide

set_option maxRecDepth 4096 in
private theorem witnesses_cover : ∀ (p : Fin 10 × Fin 10) (q : World),
    label p ≤ q ↔ (witnesses q).any (fun z => decide (p ≤ z)) = true := by decide

/-- Every target world above a cell label occurs in the future of that cell, and conversely. -/
theorem future_iff (p : Fin 10 × Fin 10) (q : World) :
    label p ≤ q ↔ ∃ z, p ≤ z ∧ label z = q := by
  constructor
  · intro h
    obtain ⟨z, wz, pz⟩ := List.any_eq_true.mp ((witnesses_cover p q).1 h)
    exact ⟨z, of_decide_eq_true pz, of_decide_eq_true (List.all_eq_true.mp (witnesses_label q) z wz)⟩
  · rintro ⟨z, pz, rfl⟩
    obtain ⟨t, wt, zt⟩ := List.any_eq_true.mp ((witnesses_cover z (label z)).1 le_rfl)
    exact (witnesses_cover p (label z)).2 (List.any_eq_true.mpr ⟨t, wt, decide_eq_true (pz.trans (of_decide_eq_true zt))⟩)

/-- The stress candidate is a p-morphic image of two ten-point chains. -/
theorem isImage : IsImage (Fin 10 × Fin 10) World := by
  let f : (Fin 10 × Fin 10) →o World :=
    ⟨label, fun x y xy => (future_iff x (label y)).2 ⟨y, xy, rfl⟩⟩
  refine ⟨f, fun {p q} h => (future_iff p q).1 h, ?_⟩
  intro q
  have root : label (0, 0) ≤ q := Finset.mem_univ q
  obtain ⟨z, _, hz⟩ := (future_iff (0, 0) q).1 root
  exact ⟨z, hz⟩

end Minerva.Experiments.CutLogic.SharedFork

/-- info: 'Minerva.Experiments.CutLogic.SharedFork.covBy_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.SharedFork.covBy_iff

/-- info: 'Minerva.Experiments.CutLogic.SharedFork.future_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.SharedFork.future_iff

/-- info: 'Minerva.Experiments.CutLogic.SharedFork.isImage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.SharedFork.isImage
