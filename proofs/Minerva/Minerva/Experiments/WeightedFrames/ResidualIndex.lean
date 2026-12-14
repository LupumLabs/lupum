import Minerva.Experiments.WeightedFrames.ResidualRow

/-! The scalar index for the empty row. A false point sees the external
indices and strictly smaller spendable potentials. Their indices are closed
under the ladder order, so the existing classifier supplies the cone law. -/

namespace Minerva.Experiments.WeightedFrames.ResidualIndex

open Minerva.Intuit.WeightedObserver
open Minerva.Intuit.WeightedObserver.NeutralSpending (BudgetAccess)
open ResidualRow (Cone External)
open Classical

private def external (σ τ q : ℕ) : Finset ℕ :=
  {1} ∪ (if σ ≤ q then {2} else ∅) ∪ (if τ ≤ q then {4} else ∅)

private theorem mem_external {σ τ q i : ℕ} : i ∈ external σ τ q ↔ External σ τ q i := by
  by_cases two : σ ≤ q <;> by_cases four : τ ≤ q <;>
    simp [external, External, two, four]

/-- The ordinary index supplied by the external indices and strict row drains.
Classical spendability makes this mathematical recursion noncomputable. -/
noncomputable def index (menu : Menu) (M σ τ q : ℕ) : ℕ :=
  if q < M then 1
  else classify (external σ τ q ∪
    ((Finset.univ.filter (fun v : Fin q => Spendable menu (q - v))).image
      (fun v => index menu M σ τ v.val)))
termination_by q
decreasing_by exact v.isLt

private noncomputable def seen (menu : Menu) (M σ τ q : ℕ) : Finset ℕ :=
  external σ τ q ∪
    ((Finset.univ.filter (fun v : Fin q => Spendable menu (q - v))).image
      (fun v => index menu M σ τ v.val))

private theorem mem_seen {menu : Menu} {M σ τ q i : ℕ} :
    i ∈ seen menu M σ τ q ↔ External σ τ q i ∨
      ∃ v < q, Spendable menu (q - v) ∧ index menu M σ τ v = i := by
  unfold seen
  rw [Finset.mem_union, mem_external]
  apply or_congr_right
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v, spend, index⟩
    exact ⟨v.val, v.isLt, spend, index⟩
  · rintro ⟨v, strict, spend, index⟩
    exact ⟨⟨v, strict⟩, spend, index⟩

private theorem index_of_lt {menu : Menu} {M σ τ q : ℕ} (early : q < M) :
    index menu M σ τ q = 1 := by
  rw [index, if_pos early]

private theorem index_of_ge {menu : Menu} {M σ τ q : ℕ} (tail : M ≤ q) :
    index menu M σ τ q = classify (seen menu M σ τ q) := by
  rw [index, if_neg (Nat.not_lt_of_ge tail)]
  rfl

private theorem external_below {σ τ q j i : ℕ} (ordered : σ ≤ τ)
    (hit : External σ τ q j) (positive : 0 < i) (below : i + 2 ≤ j) : External σ τ q i := by
  unfold External at *
  omega

private theorem external_mono {σ τ v q i : ℕ} (le : v ≤ q) (hit : External σ τ v i) :
    External σ τ q i := by
  unfold External at *
  omega

private theorem spec (menu : Menu) (M : ℕ) {σ τ : ℕ} (ordered : σ ≤ τ) (q : ℕ) :
    0 < index menu M σ τ q ∧ (M ≤ q → 2 ≤ index menu M σ τ q ∧
      ∀ i, 0 < i → (BudgetAccess (index menu M σ τ q) i ↔
        i = index menu M σ τ q ∨ i ∈ seen menu M σ τ q)) := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    by_cases early : q < M
    · exact ⟨by rw [index_of_lt early]; decide, fun tail => False.elim (by omega)⟩
    have tail : M ≤ q := by omega
    have closed : Closed (seen menu M σ τ q) := by
      constructor
      · intro zero
        rcases mem_seen.mp zero with outside | ⟨v, strict, _, value⟩
        · unfold External at outside
          omega
        · have positive := (ih v strict).1
          omega
      · intro j seenJ i positive lower
        rcases mem_seen.mp seenJ with outside | ⟨v, strict, outerSpend, rfl⟩
        · exact mem_seen.mpr (Or.inl (external_below ordered outside positive lower))
        · have vTail : M ≤ v := by
            by_contra! earlyV
            have one : index menu M σ τ v = 1 := index_of_lt earlyV
            omega
          have access : BudgetAccess (index menu M σ τ v) i := Or.inr lower
          rcases (((ih v strict).2 vTail).2 i positive).mp access with same | hit
          · omega
          · rcases mem_seen.mp hit with outside | ⟨u, innerStrict, innerSpend, value⟩
            · exact mem_seen.mpr (Or.inl (external_mono strict.le outside))
            · refine mem_seen.mpr (Or.inr ⟨u, by omega, ?_, value⟩)
              rw [show q - u = (q - v) + (v - u) by omega]
              exact spendable_add menu outerSpend innerSpend
    have classified := classify_spec closed
    rw [← index_of_ge tail] at classified
    exact ⟨by have := classified.1; omega, fun _ => classified⟩

/-- The recursion realizes the abstract empty-row cone, with no hypotheses
about the growth or eventual behavior of its indices. -/
theorem cone (menu : Menu) (M : ℕ) {σ τ : ℕ} (ordered : σ ≤ τ) :
    Cone menu (index menu M σ τ) M σ τ where
  one_iff q := by
    refine ⟨fun one => ?_, index_of_lt⟩
    by_contra! tail
    have two := ((spec menu M ordered q).2 tail).1
    omega
  access_iff q tail i positive := by
    have access := ((spec menu M ordered q).2 tail).2 i positive
    rw [mem_seen] at access
    exact access

end Minerva.Experiments.WeightedFrames.ResidualIndex

/-- info: 'Minerva.Experiments.WeightedFrames.ResidualIndex.cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.ResidualIndex.cone
