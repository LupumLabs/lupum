import Minerva.Experiments.FutureEvidence.VectorRun

/-!
# The exact backward grid under a run bound

 (report lines 287-297, the restricted certificate theorem); `C_run(p)`;
audit G11. The model is the source of `VectorBoxInvariant` with `d` counters.

`RunBound S L` is the hypothesis: every winning marking lies above the requirement
`theta w s` of a path `w` of length at most `L` to a seed `s`. The geometric-dimension
theorem (report lines 255-261) supplies such an `L` on admitted sources:
`L = B*^(2^(g+1)-1)` with `B* = 2(n+m)d(M+T+1)`. We get it from Theorem 14 through guard
splitting; this transfer is ours. The original run length is at most the split run length,
so no factor 2 is necessary. The bound is not proved here; it stays this hypothesis, and only
completeness uses it.

Put `Rg S L = T + A L` (ours) with `T = maxSeed S` and `A = maxConsume S`. A minimal winner is
the requirement of its short path (`minWin_eq_theta`), so it is at most `Rg` in each
coordinate (`minWin_le_Rg`). Each suffix requirement of that path is at most `T + A j`
for a suffix of length `j` (`theta_suffix_le`), so the whole backward derivation stays in
`[0, Rg]^d`. The bound uses consumption only; forward markings are not bounded.

`Grid S R` holds the seeds and each exact predecessor `pred e t` of a member `t` whose
coordinates are at most `R`. An out-of-box predecessor is omitted, never clipped. Every
member wins, with no hypothesis (`grid_sound`). Under the run bound the upward closure of
`Grid S (Rg S L)` is the winning set on the whole orthant (`win_iff_grid`), and its
minimal members are the minimal winners (`min_grid_eq_basis`). No complexity claim is
made.
-/

namespace Minerva.Experiments.FutureEvidence.VectorBackwardGrid

open VectorBoxInvariant VectorWidthBound VectorClip VectorRun

variable {d : Nat}

variable (S : Source d) in
/-- Every winning marking lies above the requirement of a path of length at most `L` to a
seed. -/
def RunBound (L : Nat) : Prop :=
  ∀ v x, Win S v x → ∃ u w s, Path S v w u ∧ s ∈ S.seeds u ∧ w.length ≤ L ∧ theta w s ≤ x

variable (S : Source d) in
/-- The grid bound `T + A L`. -/
def Rg (L : Nat) : Nat := maxSeed S + maxConsume S * L

variable {S : Source d}

theorem maxSeed_le_Rg (L : Nat) : maxSeed S ≤ Rg S L := Nat.le_add_right _ _

/-- The requirement of a path to a seed is at most `T + A |w|`. -/
theorem theta_seed_le {v u : Fin S.n} {w : List (Edge S.n d)} (p : Path S v w u) {s : Vec d}
    (hs : s ∈ S.seeds u) (i : Fin d) : theta w s i ≤ maxSeed S + maxConsume S * w.length :=
  theta_le p (fun j => seed_le hs j) i

/-- The suffix bound: on a path along `w ++ w'` to a seed, the requirement of the suffix
`w'` is at most `T + A |w'|`. -/
theorem theta_suffix_le {v t : Fin S.n} {w w' : List (Edge S.n d)} (p : Path S v (w ++ w') t)
    {s : Vec d} (hs : s ∈ S.seeds t) (i : Fin d) :
    theta w' s i ≤ maxSeed S + maxConsume S * w'.length := by
  obtain ⟨_, _, q⟩ := path_split p
  exact theta_seed_le q hs i

/-! ## Minimal winners -/

/-- Under the run bound every minimal winner is the requirement of a short path. -/
theorem minWin_eq_theta {L : Nat} (hL : RunBound S L) {v : Fin S.n} {p : Vec d}
    (hp : MinWin S v p) :
    ∃ u w s, Path S v w u ∧ s ∈ S.seeds u ∧ w.length ≤ L ∧ theta w s = p := by
  obtain ⟨u, w, s, path, hs, len, le⟩ := hL v p hp.1
  exact ⟨u, w, s, path, hs, len, hp.2 _ (win_of_path path hs) le⟩

/-- Under the run bound every minimal winner is at most `Rg S L` in each coordinate. -/
theorem minWin_le_Rg {L : Nat} (hL : RunBound S L) {v : Fin S.n} {p : Vec d}
    (hp : MinWin S v p) (i : Fin d) : p i ≤ Rg S L := by
  obtain ⟨u, w, s, path, hs, len, rfl⟩ := minWin_eq_theta hL hp
  have h1 := theta_seed_le path hs i
  have h2 := Nat.mul_le_mul_left (maxConsume S) len
  unfold Rg
  omega

/-! ## The grid -/

variable (S) in
/-- The seeds, and each exact predecessor of a member when it is at most `R` in each
coordinate. -/
inductive Grid (R : Nat) : Fin S.n → Set (Vec d)
  | seed {v : Fin S.n} {s : Vec d} : s ∈ S.seeds v → Grid R v s
  | step {e : Edge S.n d} {t : Vec d} : e ∈ S.edges → Grid R e.dst t →
      (∀ i, VectorBoxInvariant.pred e t i ≤ R) → Grid R e.src (VectorBoxInvariant.pred e t)

/-- Every member of the grid wins. No hypothesis is used. -/
theorem grid_sound {R : Nat} {v : Fin S.n} {r : Vec d} (h : r ∈ Grid S R v) : Win S v r := by
  induction h with
  | seed mem => exact win_of_covers ⟨_, mem, le_rfl⟩
  | step mem _ _ ih => exact win_pred mem ih

/-- When `R` is at least `T`, every member of the grid is at most `R` in each coordinate. -/
theorem grid_le {R : Nat} (hR : maxSeed S ≤ R) {v : Fin S.n} {r : Vec d}
    (h : r ∈ Grid S R v) (i : Fin d) : r i ≤ R := by
  induction h with
  | seed mem => exact le_trans (seed_le mem i) hR
  | step _ _ box _ => exact box i

/-- The requirement of a path to a seed is in the grid when `T + A |w|` is at most `R`. -/
theorem theta_mem_grid {R : Nat} {v u : Fin S.n} {w : List (Edge S.n d)} (p : Path S v w u)
    {s : Vec d} (hs : s ∈ S.seeds u) (hR : maxSeed S + maxConsume S * w.length ≤ R) :
    theta w s ∈ Grid S R v := by
  induction p with
  | nil => exact Grid.seed hs
  | @cons v u e w mem src rest ih =>
    subst src
    have len : maxSeed S + maxConsume S * w.length ≤ R := by
      rw [List.length_cons, Nat.mul_succ] at hR
      omega
    exact Grid.step mem (ih hs len) fun i =>
      le_trans (theta_seed_le (.cons mem rfl rest) hs i) hR

/-- Under the run bound every minimal winner is in the grid. -/
theorem minWin_mem_grid {L : Nat} (hL : RunBound S L) {v : Fin S.n} {p : Vec d}
    (hp : MinWin S v p) : p ∈ Grid S (Rg S L) v := by
  obtain ⟨u, w, s, path, hs, len, rfl⟩ := minWin_eq_theta hL hp
  exact theta_mem_grid path hs (Nat.add_le_add_left (Nat.mul_le_mul_left _ len) _)

/-- Grid exactness: under the run bound the upward closure of the grid is the winning set
on the whole orthant. -/
theorem win_iff_grid {L : Nat} (hL : RunBound S L) (v : Fin S.n) (x : Vec d) :
    Win S v x ↔ ∃ r ∈ Grid S (Rg S L) v, r ≤ x := by
  refine ⟨fun h => ?_, fun ⟨r, hr, le⟩ => win_mono (grid_sound hr) le⟩
  obtain ⟨p, hp, le⟩ := exists_minWin_le h
  exact ⟨p, minWin_mem_grid hL hp, le⟩

/-- Under the run bound the minimal members of the grid are the minimal winners. -/
theorem min_grid_eq_basis {L : Nat} (hL : RunBound S L) (v : Fin S.n) (p : Vec d) :
    MinWin S v p ↔
      p ∈ Grid S (Rg S L) v ∧ ∀ r ∈ Grid S (Rg S L) v, r ≤ p → r = p := by
  constructor
  · intro hp
    exact ⟨minWin_mem_grid hL hp, fun r hr le => hp.2 r (grid_sound hr) le⟩
  · rintro ⟨hp, min⟩
    refine ⟨grid_sound hp, fun y wy le => ?_⟩
    obtain ⟨r, hr, le'⟩ := (win_iff_grid hL v y).1 wy
    have eq := min r hr (le_trans le' le)
    subst eq
    exact le_antisymm le le'

end Minerva.Experiments.FutureEvidence.VectorBackwardGrid

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBackwardGrid.RunBound' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBackwardGrid.RunBound

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBackwardGrid.Rg' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBackwardGrid.Rg

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBackwardGrid.maxSeed_le_Rg' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBackwardGrid.maxSeed_le_Rg

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBackwardGrid.theta_seed_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBackwardGrid.theta_seed_le

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBackwardGrid.theta_suffix_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBackwardGrid.theta_suffix_le

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBackwardGrid.minWin_eq_theta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBackwardGrid.minWin_eq_theta

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBackwardGrid.minWin_le_Rg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBackwardGrid.minWin_le_Rg

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBackwardGrid.Grid' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBackwardGrid.Grid

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBackwardGrid.grid_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBackwardGrid.grid_sound

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBackwardGrid.grid_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBackwardGrid.grid_le

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBackwardGrid.theta_mem_grid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBackwardGrid.theta_mem_grid

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBackwardGrid.minWin_mem_grid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBackwardGrid.minWin_mem_grid

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBackwardGrid.win_iff_grid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBackwardGrid.win_iff_grid

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBackwardGrid.min_grid_eq_basis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBackwardGrid.min_grid_eq_basis
