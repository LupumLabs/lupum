import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Minerva.Experiments.ChainContraction.PrefixLag

/-!
The endpoint arrays of the duplicated barrier in the two-prefix grid,
and controls for the default boundaries in the zero-lag test.
-/

namespace Minerva.Experiments.ChainContraction.PrefixLag

abbrev BarrierOccurrence (p r : ℕ) :=
  (Fin p × Option (Fin r)) ⊕ (Fin p × (Fin r ⊕ Bool))

def barrierGrid (r : ℕ) : Grid := ⟨2 * r, 4 * r, by omega⟩

def barrierEnds {p r : ℕ} : BarrierOccurrence p r → Point
  | .inl (_, none) => (0, 3 * r)
  | .inl (_, some u) => (u.val + 1, 3 * r + u.val + 1)
  | .inr (_, .inl u) => (r + u.val + 1, 2 * r + u.val + 1)
  | .inr (_, .inr false) => (0, 2 * r)
  | .inr (_, .inr true) => (2 * r, 4 * r)

theorem barrierEnds_valid {p r : ℕ} (x : BarrierOccurrence p r) :
    (barrierGrid r).Valid (barrierEnds x) := by
  rcases x with ⟨_, _ | u⟩ | ⟨_, u | (_ | _)⟩
  all_goals simp only [barrierEnds, barrierGrid, Grid.Valid]
  all_goals try have := u.isLt
  all_goals omega

private def aEmbedding (p r : ℕ) : Fin p × Fin r ↪ BarrierOccurrence p r where
  toFun i := .inl (i.1, some i.2)
  inj' := by
    rintro ⟨i, u⟩ ⟨j, v⟩ h
    simp only [Sum.inl.injEq, Prod.mk.injEq, Option.some.injEq] at h
    exact Prod.ext h.1 h.2

private def bEmbedding (p r : ℕ) : Fin p × Fin r ↪ BarrierOccurrence p r where
  toFun i := .inr (i.1, .inl i.2)
  inj' := by
    rintro ⟨i, u⟩ ⟨j, v⟩ h
    simp only [Sum.inr.injEq, Prod.mk.injEq, Sum.inl.injEq] at h
    exact Prod.ext h.1 h.2

private def aGroup (p r : ℕ) : Finset (BarrierOccurrence p r) :=
  Finset.univ.map (aEmbedding p r)

private def bGroup (p r : ℕ) : Finset (BarrierOccurrence p r) :=
  Finset.univ.map (bEmbedding p r)

private theorem card_aGroup (p r : ℕ) : (aGroup p r).card = p * r := by
  simp [aGroup]

private theorem card_bGroup (p r : ℕ) : (bGroup p r).card = p * r := by
  simp [bGroup]

/-- At the first crossing, all positive A occurrences or all internal B occurrences lag. -/
theorem barrier_lower (p r : ℕ) :
    p * r ≤ bottleneck (barrierGrid r) (Finset.univ : Finset (BarrierOccurrence p r)) barrierEnds := by
  have path := bottleneck_feasible (barrierGrid r)
    (Finset.univ : Finset (BarrierOccurrence p r)) barrierEnds
  have h := first_crossing_lower_bound (A := aGroup p r) (B := bGroup p r)
    (a := r + 1) (b := 3 * r + 1) (Finset.subset_univ _) (Finset.subset_univ _)
    (by
      intro i hi
      obtain ⟨⟨j, u⟩, _, rfl⟩ := Finset.mem_map.mp hi
      have := u.isLt
      simp only [aEmbedding, Function.Embedding.coeFn_mk, barrierEnds]
      omega)
    (by
      intro i hi
      obtain ⟨⟨j, u⟩, _, rfl⟩ := Finset.mem_map.mp hi
      have := u.isLt
      simp only [bEmbedding, Function.Embedding.coeFn_mk, barrierEnds, barrierGrid]
      omega)
    (by simp only [Grid.start, barrierGrid]; omega)
    (Or.inl (by simp only [Grid.finish, barrierGrid]; omega)) path
  simpa [card_aGroup, card_bGroup] using h

private def BarrierRoute (r : ℕ) (x : Point) : Prop :=
  (x.1 = 0 ∧ x.2 ≤ 3 * r) ∨
    (x.1 ≤ r ∧ (x.2 = 3 * r + x.1 ∨ x.2 + 1 = 3 * r + x.1)) ∨
    (r ≤ x.1 ∧ x.2 = 4 * r)

private theorem lag_le_on_barrier_route {p r : ℕ} {x : Point} (hx : BarrierRoute r x) :
    lag (Finset.univ : Finset (BarrierOccurrence p r)) barrierEnds (barrierGrid r).cut x ≤ p * r := by
  rw [← card_bGroup p r]
  apply Finset.card_le_card
  intro i hi
  have hm := (Finset.mem_filter.mp hi).2
  rcases i with ⟨k, _ | u⟩ | ⟨k, u | (_ | _)⟩
  · simp only [barrierEnds, barrierGrid, Lags] at hm
    omega
  · simp only [barrierEnds, barrierGrid, Lags] at hm
    have := u.isLt
    simp only [BarrierRoute] at hx
    omega
  · exact Finset.mem_map.mpr ⟨(k, u), Finset.mem_univ _, rfl⟩
  · simp only [barrierEnds, barrierGrid, Lags] at hm
    omega
  · simp only [barrierEnds, barrierGrid, Lags] at hm
    simp only [BarrierRoute] at hx
    omega

private theorem barrier_staircase {r t : ℕ} (ht : t ≤ r) :
    UnitPath (BarrierRoute r) (0, 3 * r) (t, 3 * r + t) := by
  induction t with
  | zero => exact .nil (Or.inl ⟨rfl, le_rfl⟩)
  | succ t ih =>
    refine (ih (by omega)).trans (UnitPath.cons (y := (t + 1, 3 * r + t)) ?_ ?_ ?_)
    · exact Or.inr (Or.inl ⟨by omega, Or.inl rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · refine UnitPath.cons (y := (t + 1, 3 * r + (t + 1))) ?_
        (Or.inr ⟨rfl, rfl⟩) (.nil ?_)
      · exact Or.inr (Or.inl ⟨ht, Or.inr (by omega)⟩)
      · exact Or.inr (Or.inl ⟨ht, Or.inl rfl⟩)

private theorem barrier_path (r : ℕ) :
    UnitPath (BarrierRoute r) (barrierGrid r).start (barrierGrid r).finish := by
  have hfirst : UnitPath (BarrierRoute r) (barrierGrid r).start (0, 3 * r) := by
    refine UnitPath.of_rectangle ⟨le_rfl, by simp only [barrierGrid, Grid.start]; omega⟩ ?_
    intro v _ hv
    exact Or.inl ⟨Nat.eq_zero_of_le_zero hv.1, hv.2⟩
  have hdiag : UnitPath (BarrierRoute r) (0, 3 * r) (r, 4 * r) := by
    have h : 3 * r + r = 4 * r := by omega
    exact h ▸ barrier_staircase (r := r) le_rfl
  have hlast : UnitPath (BarrierRoute r) (r, 4 * r) (barrierGrid r).finish := by
    refine UnitPath.of_rectangle ⟨by simp only [barrierGrid, Grid.finish]; omega, le_rfl⟩ ?_
    intro v hv hv'
    exact Or.inr (Or.inr ⟨hv.1, Nat.le_antisymm hv'.2 hv.2⟩)
  exact hfirst.trans (hdiag.trans hlast)

/-- The duplicated report arrays have exactly `p*r` lag in the two-prefix grid. -/
theorem barrier_bottleneck (p r : ℕ) :
    bottleneck (barrierGrid r) (Finset.univ : Finset (BarrierOccurrence p r)) barrierEnds = p * r := by
  apply le_antisymm _ (barrier_lower p r)
  exact bottleneck_le_iff.mpr ((barrier_path r).mapBetween (fun _ _ _ h => lag_le_on_barrier_route h))

-- Outside the grid, an occurrence with an upper endpoint at the cut can lag.
#guard decide (Lags 2 (1, 2) (2, 1))

-- Alignment alone accepts this singleton even though it lags at the finish of the grid.
#guard zeroLag (Finset.univ : Finset (Fin 1)) (fun _ => (1, 4)) 2
#guard decide (Lags 2 (1, 4) (3, 3))

private def boundaryExample (p : Point) (i : Fin 2) : Point :=
  if i.val = 0 then p else (2, 3)

/- The first pair is inverted against the second in each true control. Both
   strict boundaries matter, and the third check has an essential inversion. -/
#guard zeroLag (Finset.univ : Finset (Fin 2)) (boundaryExample (0, 4)) 2
#guard zeroLag (Finset.univ : Finset (Fin 2)) (fun i => if i.val = 0 then (1, 4) else (2, 2)) 2
#guard !(zeroLag (Finset.univ : Finset (Fin 2)) (boundaryExample (1, 4)) 2)
#guard lag (Finset.univ : Finset (BarrierOccurrence 2 3)) barrierEnds 6 (4, 6) = 6

end Minerva.Experiments.ChainContraction.PrefixLag

/--
info: 'Minerva.Experiments.ChainContraction.PrefixLag.barrier_bottleneck' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.ChainContraction.PrefixLag.barrier_bottleneck
