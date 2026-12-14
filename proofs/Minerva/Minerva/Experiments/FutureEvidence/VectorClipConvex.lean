import Minerva.Experiments.FutureEvidence.VectorClipLiteral

/-!
# Theorem C: no convex separator, a modular separator, and the split cap

 Theorem C (report lines 122-136), guard splitting (report line 263); H5
(report lines 1679-1689); audit G9. The source is `thmC` of `VectorIdealList`: one
control, seed `(2,2)`, two loops that consume `(2,1)` and produce `(4,0)` and `(0,4)`.

The query `(2,1)` steps to `(4,0)` and to `(0,4)` (`thmC_steps`), and
`(2,2) + (2,2) = (4,0) + (0,4)`. So a forward-closed set that holds `(2,1)` and is closed
under integer midpoints holds the seed (`midpoint_pin`); no such set separates
(`no_convex_separator`). The integer points of a convex set are closed under integer
midpoints, so Theorem C refutes convex and conjunctive linear separators only.

The two-atom modular set `modI`, `x 0 + x 1 ≤ 4` and `x 0 + 2 x 1 ≡ 0 (mod 4)`, is exactly
the five points `(0,0)`, `(0,2)`, `(0,4)`, `(2,1)`, `(4,0)` (`modI_points`). It is forward
closed, avoids the seed and holds `(2,1)`, so `lose_of_forward_closed` gives the loss
(`modI_lose`).

The exact basis is `{(2,2), (4,1)}` (`thmC_win`, `minWin_thmC`). The losing set is the
union of the ideals `(1,ω)`, `(3,1)` and `(ω,0)`, the records of `thmC_accept`
(`thmC_lose_iff`).

`thmCSplit` splits each loop through a private control (`n = 3`): the guard edge consumes
`(2,1)` and the transfer edge produces the output. At `k = 1` the cap
`maxSeed S + (n k - 1) maxConsume S` of `le_gap_widthK` goes from 2 to 6 (`split_cap`). The
winning set at the original control stays the same (`split_same`). At cap 2 the clipped
closure of `thmC` holds the losing point `(2,1)` (`clip_two`). At cap 6 the clipped closure
of `thmCSplit` is exact (`clip_six`) and its minimal points at the original control are the
two-point basis (`minWin_split`).

H5: on `h5` (seed `(1,1)`, a loop that produces `(2,0)`, a loop that consumes `(2,0)` and
produces `(0,1)`) the zero marking is the minimal winner, but the unclipped predecessor
chain inside the unit box (`Chain`) never reaches zero (`h5_pin`). No complexity claim is
made.
-/

namespace Minerva.Experiments.FutureEvidence.VectorClipConvex

open VectorBoxInvariant VectorWidthBound VectorClip VectorIdealList VectorClipLiteral

/-! ## The midpoint argument -/

theorem thmC_steps :
    Step thmC (0, vec2 2 1) (0, vec2 4 0) ∧ Step thmC (0, vec2 2 1) (0, vec2 0 4) :=
  ⟨⟨_, List.mem_cons_self, rfl, by decide, Prod.ext rfl (ext_two rfl rfl)⟩,
    ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl, by decide,
      Prod.ext rfl (ext_two rfl rfl)⟩⟩

/-- The set is closed under integer midpoints. -/
def MidClosed (T : Set (Vec 2)) : Prop := ∀ x ∈ T, ∀ y ∈ T, ∀ m, m + m = x + y → m ∈ T

/-- A forward-closed, midpoint-closed set that holds `(2,1)` holds the seed `(2,2)`. -/
theorem midpoint_pin {T : Set (Vec 2)} (hq : vec2 2 1 ∈ T)
    (closed : ∀ e ∈ thmC.edges, ∀ x ∈ T, e.a ≤ x → x - e.a + e.b ∈ T) (mid : MidClosed T) :
    vec2 2 2 ∈ T := by
  have h40 := closed _ List.mem_cons_self _ hq (by decide)
  have h04 := closed _ (List.mem_cons_of_mem _ List.mem_cons_self) _ hq (by decide)
  exact mid _ h40 _ h04 _ (ext_two rfl rfl)

theorem no_convex_separator :
    ¬ ∃ T : Set (Vec 2), vec2 2 1 ∈ T ∧
      (∀ e ∈ thmC.edges, ∀ x ∈ T, e.a ≤ x → x - e.a + e.b ∈ T) ∧ MidClosed T ∧
        ∀ x ∈ T, ¬ vec2 2 2 ≤ x :=
  fun ⟨_, hq, closed, mid, avoid⟩ => avoid _ (midpoint_pin hq closed mid) le_rfl

/-! ## The two-atom modular separator -/

/-- `x 0 + x 1 ≤ 4` and `x 0 + 2 x 1 ≡ 0 (mod 4)`. -/
def modI : Set (Vec 2) := {x | x 0 + x 1 ≤ 4 ∧ (x 0 + 2 * x 1) % 4 = 0}

theorem modI_points (x : Vec 2) :
    x ∈ modI ↔ x = vec2 0 0 ∨ x = vec2 0 2 ∨ x = vec2 0 4 ∨ x = vec2 2 1 ∨ x = vec2 4 0 := by
  constructor
  · intro ⟨h1, h2⟩
    have : (x 0 = 0 ∧ x 1 = 0) ∨ (x 0 = 0 ∧ x 1 = 2) ∨ (x 0 = 0 ∧ x 1 = 4) ∨
        (x 0 = 2 ∧ x 1 = 1) ∨ (x 0 = 4 ∧ x 1 = 0) := by omega
    rcases this with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl (ext_two a b)
    · exact Or.inr (Or.inl (ext_two a b))
    · exact Or.inr (Or.inr (Or.inl (ext_two a b)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (ext_two a b))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (ext_two a b))))
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> exact ⟨by decide, by decide⟩

/-- The modular set avoids the seed, is forward closed and holds `(2,1)`; so `(2,1)`
loses. -/
theorem modI_lose : ¬ Win thmC 0 (vec2 2 1) := by
  refine lose_of_forward_closed (S := thmC) (F := fun _ => modI)
    (fun v s mem x ⟨h1, h2⟩ le => ?_) (fun e mem x ⟨h1, h2⟩ guard => ?_) 0 ⟨by decide, by decide⟩
  · rw [List.mem_singleton] at mem
    subst mem
    have := le_two.1 le
    simp only [vec2_zero, vec2_one] at this
    omega
  · have g := le_two.1 guard
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;>
      simp only [vec2_zero, vec2_one] at g <;>
      refine ⟨?_, ?_⟩ <;>
      simp only [Pi.add_apply, Pi.sub_apply, vec2_zero, vec2_one] <;> omega

/-! ## The exact basis and the losing ideals -/

/-- The exact basis `{(2,2), (4,1)}`. -/
def thmCBasis : List (Vec 2) := [vec2 2 2, vec2 4 1]

private theorem antichain_thmC : ∀ c ∈ thmCBasis, ∀ c' ∈ thmCBasis, c ≤ c' → c = c' := by
  intro c hc c' hc' le
  simp only [thmCBasis, List.mem_cons, List.not_mem_nil, or_false] at hc hc'
  rcases hc with rfl | rfl <;> rcases hc' with rfl | rfl <;>
    first | rfl | exact absurd le (by decide)

/-- An edge into a winning marking gives a win. -/
private theorem win_of_edge {d : Nat} {S : Source d} {e : Edge S.n d} (mem : e ∈ S.edges)
    {x y : Vec d} (guard : e.a ≤ x) (w : Win S e.dst y) (le : y ≤ x - e.a + e.b) :
    Win S e.src x :=
  (win_iff _ _).2 (Or.inr ⟨e, mem, rfl, guard, win_mono w le⟩)

theorem thmC_win (x : Vec 2) : Win thmC 0 x ↔ ∃ c ∈ thmCBasis, c ≤ x := by
  have incl : UpperIncl thmC fun _ => thmCBasis := by unfold UpperIncl; decide
  refine ⟨win_mem_up incl, fun ⟨c, hc, le⟩ => win_mono ?_ le⟩
  have w22 : Win thmC 0 (vec2 2 2) := win_of_covers ⟨_, List.mem_singleton_self _, le_rfl⟩
  simp only [thmCBasis, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact w22
  · exact win_of_edge (e := ⟨0, 0, vec2 2 1, vec2 0 4⟩)
      (List.mem_cons_of_mem _ List.mem_cons_self) (by decide) w22 (by decide)

theorem minWin_thmC (p : Vec 2) : MinWin thmC 0 p ↔ p ∈ thmCBasis :=
  minWin_iff_of_basis thmC_win antichain_thmC p

/-- The losing set is the union of the ideals `(1,ω)`, `(3,1)` and `(ω,0)`. -/
theorem thmC_lose_iff (x : Vec 2) : ¬ Win thmC 0 x ↔ x ∈ fam thmC thmCRecords 0 := by
  rw [thmC_win]
  simp only [fam, thmCRecords, thmCBasis, Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil,
    or_false, Prod.mk.injEq, true_and, exists_eq_or_imp, exists_eq_left, le_two, vec2_zero,
    vec2_one, memI_ep2, okI, and_true]
  omega

/-! ## The split source and the cap -/

/-- Each loop of `thmC` split through a private control: a guard edge that consumes
`(2,1)` and a transfer edge that produces the output. -/
abbrev thmCSplit : Source 2 :=
  ⟨3, [⟨0, 1, vec2 2 1, 0⟩, ⟨1, 0, 0, vec2 4 0⟩, ⟨0, 2, vec2 2 1, 0⟩, ⟨2, 0, 0, vec2 0 4⟩],
    fun v => if v = 0 then [vec2 2 2] else []⟩

/-- The exact bases of the split source. -/
def splitBasis : Fin 3 → List (Vec 2) :=
  fun v => if v = 0 then thmCBasis else if v = 1 then [vec2 0 1] else [vec2 2 0]

/-- At `k = 1` the cap is 2 on `thmC` and 6 on `thmCSplit`. -/
theorem split_cap :
    maxSeed thmC + (thmC.n * 1 - 1) * maxConsume thmC = 2 ∧
      maxSeed thmCSplit + (thmCSplit.n * 1 - 1) * maxConsume thmCSplit = 6 := by decide

theorem split_win (v : Fin 3) (x : Vec 2) : Win thmCSplit v x ↔ ∃ c ∈ splitBasis v, c ≤ x := by
  have incl : UpperIncl thmCSplit splitBasis := by unfold UpperIncl; decide
  refine ⟨win_mem_up incl, fun ⟨c, hc, le⟩ => win_mono ?_ le⟩
  have w22 : Win thmCSplit 0 (vec2 2 2) :=
    win_of_covers ⟨_, List.mem_singleton_self _, le_rfl⟩
  have w20 : Win thmCSplit 2 (vec2 2 0) :=
    win_of_edge (e := ⟨2, 0, 0, vec2 0 4⟩) (by simp) (by decide) w22 (by decide)
  have w41 : Win thmCSplit 0 (vec2 4 1) :=
    win_of_edge (e := ⟨0, 2, vec2 2 1, 0⟩) (by simp) (by decide) w20 (by decide)
  have w01 : Win thmCSplit 1 (vec2 0 1) :=
    win_of_edge (e := ⟨1, 0, 0, vec2 4 0⟩) (by simp) (by decide) w41 (by decide)
  revert hc
  match v with
  | 0 =>
    intro hc
    simp only [splitBasis, thmCBasis, if_true, List.mem_cons, List.not_mem_nil,
      or_false] at hc
    rcases hc with rfl | rfl
    · exact w22
    · exact w41
  | 1 =>
    intro hc
    change c ∈ [vec2 0 1] at hc
    rw [List.mem_singleton] at hc
    subst hc
    exact w01
  | 2 =>
    intro hc
    change c ∈ [vec2 2 0] at hc
    rw [List.mem_singleton] at hc
    subst hc
    exact w20

/-- Splitting keeps the winning set at the original control. -/
theorem split_same (x : Vec 2) : Win thmCSplit 0 x ↔ Win thmC 0 x := by
  rw [split_win, thmC_win]
  exact Iff.rfl

/-- At cap 2 the clipped closure of `thmC` holds `(2,1)`, which loses. -/
theorem clip_two : vec2 2 1 ∈ Clip thmC 2 0 ∧ ¬ Win thmC 0 (vec2 2 1) := by
  have h := Clip.step (S := thmC) (c := 2) (e := ⟨0, 0, vec2 2 1, vec2 0 4⟩)
    (List.mem_cons_of_mem _ List.mem_cons_self)
    (Clip.seed (v := 0) (List.mem_singleton_self (vec2 2 2)))
  have eq : clip 2 (VectorBoxInvariant.pred (⟨0, 0, vec2 2 1, vec2 0 4⟩ : Edge 1 2)
      (vec2 2 2)) = vec2 2 1 := ext_two rfl rfl
  rw [eq] at h
  exact ⟨h, modI_lose⟩

private theorem split_cap_six : ∀ v p, MinWin thmCSplit v p → ∀ i, p i ≤ 6 := by
  intro v p ⟨w, min⟩
  obtain ⟨c, hc, le⟩ := (split_win v p).1 w
  have eq := min c ((split_win v c).2 ⟨c, hc, le_rfl⟩) le
  subst eq
  have all : ∀ v, ∀ c ∈ splitBasis v, ∀ i, c i ≤ 6 := by decide
  exact all v c hc

/-- At cap 6 the clipped closure of `thmCSplit` is exact. -/
theorem clip_six (v : Fin 3) (x : Vec 2) :
    Win thmCSplit v x ↔ ∃ r ∈ Clip thmCSplit 6 v, r ≤ x :=
  win_iff_clip split_cap_six v x

/-- The minimal winners of `thmCSplit` at the original control are the two-point
basis. -/
theorem minWin_split (p : Vec 2) : MinWin thmCSplit 0 p ↔ p ∈ thmCBasis :=
  minWin_iff_of_basis (split_win 0) antichain_thmC p

/-! ## H5: an unclipped chain inside the box -/

/-- H5: seed `(1,1)`, a loop that produces `(2,0)`, and a loop that consumes
`(2,0)` and produces `(0,1)`. -/
abbrev h5 : Source 2 :=
  ⟨1, [⟨0, 0, 0, vec2 2 0⟩, ⟨0, 0, vec2 2 0, vec2 0 1⟩], fun _ => [vec2 1 1]⟩

/-- Exact predecessor chains from the seeds that stay at most `c` in every coordinate. -/
inductive Chain {d : Nat} (S : Source d) (c : Nat) : Fin S.n → Vec d → Prop
  | seed {v : Fin S.n} {s : Vec d} : s ∈ S.seeds v → (∀ i, s i ≤ c) → Chain S c v s
  | step {e : Edge S.n d} {t : Vec d} : e ∈ S.edges → Chain S c e.dst t →
      (∀ i, VectorBoxInvariant.pred e t i ≤ c) → Chain S c e.src (VectorBoxInvariant.pred e t)

private theorem h5_chain {v : Fin h5.n} {x : Vec 2} (h : Chain h5 1 v x) :
    x = vec2 1 1 ∨ x = vec2 0 1 := by
  induction h with
  | seed mem _ =>
    rw [List.mem_singleton] at mem
    exact Or.inl mem
  | step mem _ box ih =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> rcases ih with rfl | rfl
    · exact Or.inr (ext_two rfl rfl)
    · exact Or.inr (ext_two rfl rfl)
    · exact absurd (box 0) (by decide)
    · exact absurd (box 0) (by decide)

/-- Zero is the minimal winner of `h5`, and the unclipped chain inside the unit box does
not reach it. -/
theorem h5_pin : MinWin h5 0 0 ∧ ¬ Chain h5 1 0 0 := by
  have w21 : Win h5 0 (vec2 2 1) := win_of_covers ⟨_, List.mem_singleton_self _, by decide⟩
  have w01 : Win h5 0 (vec2 0 1) :=
    win_of_edge (e := ⟨0, 0, 0, vec2 2 0⟩) List.mem_cons_self (by decide) w21 (by decide)
  have w20 : Win h5 0 (vec2 2 0) :=
    win_of_edge (e := ⟨0, 0, vec2 2 0, vec2 0 1⟩) (List.mem_cons_of_mem _ List.mem_cons_self)
      (by decide) w01 (by decide)
  have w0 : Win h5 0 0 :=
    win_of_edge (e := ⟨0, 0, 0, vec2 2 0⟩) List.mem_cons_self (by decide) w20 (by decide)
  refine ⟨⟨w0, fun y _ le => le_antisymm le fun _ => Nat.zero_le _⟩, fun h => ?_⟩
  rcases h5_chain h with h | h
  · exact absurd (congrFun h 0) (by decide)
  · exact absurd (congrFun h 1) (by decide)

end Minerva.Experiments.FutureEvidence.VectorClipConvex

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipConvex.thmC_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipConvex.thmC_steps

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipConvex.MidClosed' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipConvex.MidClosed

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipConvex.midpoint_pin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipConvex.midpoint_pin

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipConvex.no_convex_separator' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipConvex.no_convex_separator

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipConvex.modI' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipConvex.modI

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipConvex.modI_points' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipConvex.modI_points

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipConvex.modI_lose' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipConvex.modI_lose

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipConvex.thmCBasis' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipConvex.thmCBasis

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipConvex.thmC_win' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipConvex.thmC_win

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipConvex.minWin_thmC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipConvex.minWin_thmC

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipConvex.thmC_lose_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipConvex.thmC_lose_iff

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipConvex.thmCSplit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipConvex.thmCSplit

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipConvex.splitBasis' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipConvex.splitBasis

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipConvex.split_cap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipConvex.split_cap

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipConvex.split_win' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipConvex.split_win

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipConvex.split_same' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipConvex.split_same

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipConvex.clip_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipConvex.clip_two

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipConvex.clip_six' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipConvex.clip_six

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipConvex.minWin_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipConvex.minWin_split

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipConvex.h5' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipConvex.h5

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipConvex.Chain' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipConvex.Chain

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipConvex.h5_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipConvex.h5_pin
