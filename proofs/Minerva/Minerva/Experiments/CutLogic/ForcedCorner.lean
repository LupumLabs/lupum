import Mathlib.Data.Fin.SuccPredOrder
import Minerva.Experiments.CutLogic.DirectionBudget

/-!
# A common corner for all forced exits at a fork

At a fork with covers `a` and `b`, a cover into their common future is forced if its
predecessor and a competing cover both belong exclusively to the same side. The first
mixed source corner lies below the lifts of *every* forced exit on either side. This proof
uses a join, two directions and well-founded ascent.

For a grid, each side outside the future of this same corner is a chain: its lifts lie
on one coordinate axis. On the existing eight-point crossing frame the two forced exits have no joint witness.
-/

namespace Minerva.Experiments.CutLogic

open MinervaOrder.Intuitionistic MinervaOrder.ResidualReindexing

universe u v

variable {Q : Type v} [PartialOrder Q]

/-- The part of `a`'s future outside `b`'s future. -/
def Exclusive (a b u : Q) : Prop := a ≤ u ∧ ¬b ≤ u

/-- A cover into the common future, competing at an exclusive world with an exclusive cover. -/
def ForcedExit (a b c : Q) : Prop :=
  (a ≤ c ∧ b ≤ c) ∧ ∃ u v, Exclusive a b u ∧ u ⋖ v ∧ Exclusive a b v ∧ u ⋖ c

/-- One common upper bound of the fork lies below every forced exit from either side. -/
def CornerWitness (a b w : Q) : Prop :=
  a ≤ w ∧ b ≤ w ∧ ∀ c, ForcedExit a b c ∨ ForcedExit b a c → w ≤ c

/-- The fork has one witness for its entire family of forced exits. -/
def HasCorner (a b : Q) : Prop := ∃ w, CornerWitness a b w

variable (Q) in
/-- The target-only corner condition at every pair of distinct covers of a point. -/
def Corner : Prop := ∀ q a b : Q, q ⋖ a → q ⋖ b → a ≠ b → HasCorner a b

section Mixed

variable {G : Type u} [SemilatticeSup G] [WellFoundedGT G]

/-- At a summit over the exclusive predecessor, the exit into the common future must use
the direction of the opposite side. The same initial join therefore bounds all such exits. -/
private theorem mixed_le_forcedExit (D : Directions 2 G) (f : G →o Q) (lifts : UpLift f)
    {s : G} {da db : Fin 2} {a b c : Q}
    (fa : f (D.step s da) = a) (fb : f (D.step s db) = b) (forced : ForcedExit a b c) :
    f (D.step s da ⊔ D.step s db) ≤ c := by
  obtain ⟨⟨_, bc⟩, u, v, hu, uv, hv, uc⟩ := forced
  obtain ⟨t, at_le, ft, last⟩ := exists_summit f lifts (D.step s da) (fa ▸ hu.1)
  obtain ⟨e, fe⟩ := exists_exit D f lifts ft last uv
  obtain ⟨k, fk⟩ := exists_exit D f lifts ft last uc
  have st := (D.le_step s da).trans at_le
  have opposite : b ≤ f (D.step t db) := fb ▸ f.monotone (D.mono st db)
  have differs : e ≠ db := by
    rintro rfl
    exact hv.2 (fe ▸ opposite)
  have split : e ≠ k := by
    rintro rfl
    exact hv.2 (fe ▸ fk.symm ▸ bc)
  have two : ∀ i j k : Fin 2, i ≠ j → i ≠ k → j = k := by decide
  have kdb := two e k db split differs
  rw [← fk, kdb]
  exact f.monotone (sup_le (at_le.trans (D.le_step t db)) (D.mono st db))

private theorem exists_fork_steps (D : Directions 2 G) (f : G →o Q) (lifts : UpLift f)
    (onto : Function.Surjective f) {q a b : Q} (qa : q ⋖ a) (qb : q ⋖ b) :
    ∃ s da db, f (D.step s da) = a ∧ f (D.step s db) = b := by
  obtain ⟨x, fx⟩ := onto q
  obtain ⟨s, _, fs, last⟩ := exists_summit f lifts x fx.le
  obtain ⟨da, fa⟩ := exists_exit D f lifts fs last qa
  obtain ⟨db, fb⟩ := exists_exit D f lifts fs last qb
  exact ⟨s, da, db, fa, fb⟩

private theorem mixed_witness (D : Directions 2 G) (f : G →o Q) (lifts : UpLift f)
    {s : G} {da db : Fin 2} {a b : Q} (fa : f (D.step s da) = a) (fb : f (D.step s db) = b) :
    CornerWitness a b (f (D.step s da ⊔ D.step s db)) := by
  refine ⟨fa ▸ f.monotone le_sup_left, fb ▸ f.monotone le_sup_right, ?_⟩
  intro c forced
  rcases forced with left | right
  · exact mixed_le_forcedExit D f lifts fa fb left
  · simpa only [sup_comm] using mixed_le_forcedExit D f lifts fb fa right

/-- Images of ascending-well-founded join-semilattices with two directions satisfy the
single-witness corner condition. The witness is the image of the join of the two first exits. -/
theorem corner_of_isImage (D : Directions 2 G) (image : IsImage G Q) : Corner Q := by
  obtain ⟨f, lifts, onto⟩ := image
  intro q a b qa qb _
  obtain ⟨s, da, db, fa, fb⟩ := exists_fork_steps D f lifts onto qa qb
  exact ⟨_, mixed_witness D f lifts fa fb⟩

end Mixed

/-- In the two-chain grid, directions 0 and 1 advance their respective coordinate, stopping
at its greatest value. Their join at `(i,j)` is `(Order.succ i, Order.succ j)`. -/
def pairDirections (m n : ℕ) : Directions 2 (Fin (m + 1) × Fin (n + 1)) where
  step x d := if d = 0 then (Order.succ x.1, x.2) else (x.1, Order.succ x.2)
  le_step x d := by
    split
    · exact ⟨Order.le_succ _, le_rfl⟩
    · exact ⟨le_rfl, Order.le_succ _⟩
  mono h d := by
    split
    · exact ⟨Order.succ_le_succ h.1, h.2⟩
    · exact ⟨h.1, Order.succ_le_succ h.2⟩
  exit {x y} h := by
    by_cases first : x.1 < y.1
    · refine ⟨0, ?_, Order.succ_le_of_lt first, h.le.2⟩
      have increased := Order.lt_succ_of_not_isMax (not_isMax_of_lt first)
      exact lt_of_le_not_ge ⟨increased.le, le_rfl⟩ (fun down => increased.not_ge down.1)
    · have second : x.2 < y.2 :=
        lt_of_le_not_ge h.le.2 (fun down => h.not_ge ⟨le_of_not_gt first, down⟩)
      refine ⟨1, ?_, h.le.1, Order.succ_le_of_lt second⟩
      have increased := Order.lt_succ_of_not_isMax (not_isMax_of_lt second)
      exact lt_of_le_not_ge ⟨le_rfl, increased.le⟩ (fun down => increased.not_ge down.2)

/-- Every p-morphic image of a pair of nonempty finite chains has a corner at each fork. -/
theorem corner_of_isImage_pair {m n : ℕ}
    (image : IsImage (Fin (m + 1) × Fin (n + 1)) Q) : Corner Q :=
  corner_of_isImage (pairDirections m n) image

private theorem fixed_coordinate {k : ℕ} {s x : Fin (k + 1)} (sx : s ≤ x)
    (below : ¬Order.succ s ≤ x) : x = s :=
  (le_of_not_gt (fun h => below (Order.succ_le_of_lt h))).antisymm sx

/-- Above a cell, avoiding one of its successors confines all lifts to a single coordinate
line, even when the source rectangle has unequal sides. -/
private theorem axis_comparable {m n : ℕ} (s x y : Fin (m + 1) × Fin (n + 1)) (d : Fin 2)
    (sx : s ≤ x) (sy : s ≤ y) (nx : ¬(pairDirections m n).step s d ≤ x)
    (ny : ¬(pairDirections m n).step s d ≤ y) : x ≤ y ∨ y ≤ x := by
  by_cases zero : d = 0
  · simp only [pairDirections, zero, Prod.le_def] at nx ny
    have ex := fixed_coordinate sx.1 (fun h => nx ⟨h, sx.2⟩)
    have ey := fixed_coordinate sy.1 (fun h => ny ⟨h, sy.2⟩)
    rcases le_total x.2 y.2 with h | h
    · exact .inl ⟨(ex.trans ey.symm).le, h⟩
    · exact .inr ⟨(ey.trans ex.symm).le, h⟩
  · simp only [pairDirections, if_neg zero, Prod.le_def] at nx ny
    have ex := fixed_coordinate sx.2 (fun h => nx ⟨sx.1, h⟩)
    have ey := fixed_coordinate sy.2 (fun h => ny ⟨sy.1, h⟩)
    rcases le_total x.1 y.1 with h | h
    · exact .inl ⟨h, (ex.trans ey.symm).le⟩
    · exact .inr ⟨h, (ey.trans ex.symm).le⟩

private theorem mixed_exclusive_chain {m n : ℕ} (f : (Fin (m + 1) × Fin (n + 1)) →o Q)
    (lifts : UpLift f) (s : Fin (m + 1) × Fin (n + 1)) (da db : Fin 2) :
    let D := pairDirections m n
    IsChain (· ≤ ·) {u | Exclusive (f (D.step s da)) (f (D.step s da ⊔ D.step s db)) u} := by
  intro D u hu v hv _
  obtain ⟨x, ax, fx⟩ := lifts hu.1
  obtain ⟨y, ay, fy⟩ := lifts hv.1
  have nx : ¬D.step s db ≤ x := fun bx => hu.2 (fx ▸ f.monotone (sup_le ax bx))
  have ny : ¬D.step s db ≤ y := fun by' => hv.2 (fy ▸ f.monotone (sup_le ay by'))
  rcases axis_comparable s x y db ((D.le_step s da).trans ax) ((D.le_step s da).trans ay) nx ny
      with h | h
  · exact .inl (fx ▸ fy ▸ f.monotone h)
  · exact .inr (fx ▸ fy ▸ f.monotone h)

/-- With the same joint witness, each side outside the witness's future is a chain. This
includes any common future of the two covers lying outside the witness's future. -/
theorem exists_corner_with_chain_sides {m n : ℕ}
    (image : IsImage (Fin (m + 1) × Fin (n + 1)) Q) {q a b : Q} (qa : q ⋖ a) (qb : q ⋖ b) :
    ∃ w, CornerWitness a b w ∧ IsChain (· ≤ ·) {u | Exclusive a w u} ∧
      IsChain (· ≤ ·) {u | Exclusive b w u} := by
  obtain ⟨f, lifts, onto⟩ := image
  let D := pairDirections m n
  obtain ⟨s, da, db, fa, fb⟩ := exists_fork_steps D f lifts onto qa qb
  refine ⟨_, mixed_witness D f lifts fa fb, ?_, ?_⟩
  · exact fa ▸ mixed_exclusive_chain f lifts s da db
  · rw [← fb, sup_comm]
    exact mixed_exclusive_chain f lifts s db da

/-- The root fork of the two-budgeted crossing frame forces incompatible exits on its two sides. -/
theorem not_corner_cross : ¬Corner (Feasible crossFrame) := by
  obtain ⟨ra, rb, aa', ad, bb', bc, _, _, nba', nab', missing⟩ := cross_shape
  have left : ForcedExit crossA crossB crossD :=
    ⟨⟨ad.le, by decide⟩, crossA, crossA', ⟨le_rfl, by decide⟩, aa', ⟨aa'.le, nba'⟩, ad⟩
  have right : ForcedExit crossB crossA crossC :=
    ⟨⟨bc.le, by decide⟩, crossB, crossB', ⟨le_rfl, by decide⟩, bb', ⟨bb'.le, nab'⟩, bc⟩
  intro corner
  obtain ⟨w, aw, bw, below⟩ := corner crossR crossA crossB ra rb (by decide)
  exact missing w aw bw (below crossC (.inr right)) (below crossD (.inl left))

/-- A finite bounded two-budgeted target can fail the single-witness corner condition. -/
theorem budgeted_cross_fails_corner :
    (∀ z : Feasible crossFrame, crossR ≤ z ∧ z ≤ crossT) ∧
      Budgeted 2 (Feasible crossFrame) ∧ ¬Corner (Feasible crossFrame) :=
  ⟨cross_bounded, budgeted_cross, not_corner_cross⟩

end Minerva.Experiments.CutLogic

/-- info: 'Minerva.Experiments.CutLogic.corner_of_isImage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.corner_of_isImage

/-- info: 'Minerva.Experiments.CutLogic.corner_of_isImage_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.corner_of_isImage_pair

/-- info: 'Minerva.Experiments.CutLogic.not_corner_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.not_corner_cross

/-- info: 'Minerva.Experiments.CutLogic.budgeted_cross_fails_corner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.budgeted_cross_fails_corner


/-- info: 'Minerva.Experiments.CutLogic.exists_corner_with_chain_sides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.exists_corner_with_chain_sides
