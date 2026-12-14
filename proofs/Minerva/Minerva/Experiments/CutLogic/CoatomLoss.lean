import Minerva.Experiments.CutLogic.Antimatroids
import Mathlib.Order.Atoms

/-!
# Covers of punctured antimatroid frames lose at most one maximal future

The question. Is `Log(F3j)`, the logic of the punctured antimatroid frames, more
than `IPC`? The report's Lemma 2: in `A - {⋃ A}`, a cover `X ⋖ Y` adds one element `z`,
and the maximal futures of `X` that are not above `Y` all omit `z`; two of them would have a
proper union, so there is at most one. The bound passes to p-morphic images and to cones, so a
frame where some cover loses two maximal futures is not an image of a cone of such a frame.

What the module owns:

* `LosesAtMostOneMaximal W`: for every cover `u ⋖ v` (Mathlib's `CovBy`), the maximal worlds
  above `u` and not above `v` form a subsingleton;
* `exists_insert_mem`: in an antimatroid, a feasible `X` not containing a feasible `Y` grows by
  one element of `Y` to a feasible set; `feasiblePunctured_covBy`: a cover in `A - {⋃ A}`
  adds exactly one element;
* `losesAtMostOneMaximal_feasiblePunctured`: Lemma 2, for every antimatroid `A`;
* `LosesAtMostOneMaximal.restrict`: the bound passes to the subframe on any up-set of a
  preorder, such as a cone; `LosesAtMostOneMaximal.of_isImage`: for a finite poset `W`, it
  passes to every p-morphic image that is a partial order;
* `coatomFrame`: the auditor's seven-world frame `C`, `r < a, b, c`, `a, b < m₁`,
  `b, c < m₂`, `c < m₃`, as the principal down-sets of its worlds ordered by inclusion. The
  cover `r ⋖ a` loses `m₂` and `m₃` (`coatomFrame_cover_loses_two`, by `decide`), so `C` fails
  the bound (`not_losesAtMostOneMaximal_coatomFrame`) and is not a p-morphic image of any cone
  of the punctured frame of any antimatroid (`not_isImage_cone_coatomFrame`);
* `valid_chi3_of_losesAtMostOneMaximal`: on every finite poset with the bound, the three-atom
  formula `χ₃ = Δ → φ ∨ ψ ∨ χ` is valid, where `Δ` says that the negation of each of `φ`, `ψ`,
  `χ` implies the disjunction of the other two, and that no two of them hold together. So
  `χ₃` lies in `Log(F3j)` (`chi3_mem_puncturedAntimatroidLogic`), while it is
  refuted on the three-fork `o < a, b, c` (`threeFork_refutes_chi3`, by `decide`); for three
  pairwise distinct atoms both statements together are `chi3_separates_puncturedAntimatroidLogic`;
* the controls: the punctured frames of `A0`, of the full Boolean cube on three events
  (`cube3`) and four-event antimatroid `A4` satisfy the bound, each checked by
  `decide` (`a0_losesAtMostOneMaximal`, `cube_losesAtMostOneMaximal`,
  `a4_losesAtMostOneMaximal`).

Non-claims. `χ₃` is the formula of the three-fork, not of `C`: an exhaustive check outside
Lean finds `χ₃` true on `C` under all 10,648 valuations of its three atoms, so it does not
separate `C`. Since the three-fork refutes `χ₃`, `Log(F3j)` is not the logic of all finite
frames; that this logic is `IPC` is the finite model property of `IPC`, neither proved nor
cited here. No characteristic formula of `C` is built here.
-/

namespace Minerva.Experiments.CutLogic

open MinervaOrder.Intuitionistic MinervaOrder.ResidualReindexing MinervaOrder.FloorFamily

universe u v a

/-- Every cover loses at most one maximal future. -/
def LosesAtMostOneMaximal (W : Type u) [Preorder W] : Prop :=
  ∀ ⦃x y : W⦄, x ⋖ y → {m | IsMax m ∧ x ≤ m ∧ ¬y ≤ m}.Subsingleton

section Antimatroid

variable {α : Type u} [DecidableEq α]

/-- In an antimatroid, a feasible set not containing a feasible `Y` grows by one element of
`Y` to a feasible set. -/
theorem exists_insert_mem {A : Family α} (antimatroid : Antimatroid A) :
    ∀ (n : ℕ) {X Y : Finset α}, Y.card ≤ n → X ∈ A → Y ∈ A → ¬Y ⊆ X →
      ∃ y ∈ Y, y ∉ X ∧ insert y X ∈ A := by
  intro n
  induction n with
  | zero =>
    intro X Y small _ _ notSub
    have empty : Y = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp small)
    exact absurd (by rw [empty]; exact Finset.empty_subset X) notSub
  | succ n ih =>
    intro X Y small hX hY notSub
    have nonempty : Y ≠ ∅ := fun empty => notSub (empty ▸ Finset.empty_subset X)
    obtain ⟨e, member, erased⟩ := antimatroid.1 Y hY nonempty
    by_cases inside : Y.erase e ⊆ X
    · have notIn : e ∉ X := fun inX => notSub fun y hy =>
        if same : y = e then same ▸ inX else inside (Finset.mem_erase.mpr ⟨same, hy⟩)
      refine ⟨e, member, notIn, ?_⟩
      have union := antimatroid.2 X hX Y hY
      have equal : X ∪ Y = insert e X := by
        ext y
        simp only [Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro (inX | inY)
          · exact Or.inr inX
          · by_cases same : y = e
            · exact Or.inl same
            · exact Or.inr (inside (Finset.mem_erase.mpr ⟨same, inY⟩))
        · rintro (rfl | inX)
          · exact Or.inr member
          · exact Or.inl inX
      rwa [equal] at union
    · have smaller : (Y.erase e).card ≤ n := by
        rw [Finset.card_erase_of_mem member]
        omega
      obtain ⟨y, hy, notIn, grown⟩ := ih smaller hX erased inside
      exact ⟨y, Finset.mem_of_mem_erase hy, notIn, grown⟩

/-- A cover in `A - {⋃ A}` adds exactly one element. -/
theorem feasiblePunctured_covBy {A : Family α} (antimatroid : Antimatroid A)
    {X Y : FeasiblePunctured A} (cover : X ⋖ Y) : ∃ z, z ∉ X.1 ∧ Y.1 = insert z X.1 := by
  have strict : X.1 ⊂ Y.1 := cover.lt
  obtain ⟨z, member, notIn, grown⟩ := exists_insert_mem antimatroid _ le_rfl X.2.1 Y.2.1
    strict.not_subset
  have below : insert z X.1 ⊆ Y.1 := Finset.insert_subset member strict.subset
  have proper : insert z X.1 ≠ carrier A := fun equal =>
    Y.2.2 (le_antisymm (feasible_le_carrier ⟨Y.1, Y.2.1⟩)
      fun e member => below (by rw [equal]; exact member))
  let Z : FeasiblePunctured A := ⟨insert z X.1, grown, proper⟩
  have XZ : X < Z := show X.1 ⊂ insert z X.1 from Finset.ssubset_insert notIn
  refine ⟨z, notIn, ?_⟩
  by_contra different
  exact cover.2 XZ (show insert z X.1 ⊂ Y.1 from
    Finset.ssubset_iff_subset_ne.mpr ⟨below, fun equal => different equal.symm⟩)

/-- Lemma 2 report: in a punctured antimatroid frame, every cover loses at most
one maximal future. -/
theorem losesAtMostOneMaximal_feasiblePunctured {A : Family α} (antimatroid : Antimatroid A) :
    LosesAtMostOneMaximal (FeasiblePunctured A) := by
  intro X Y cover m ⟨maxM, Xm, notM⟩ m' ⟨maxM', Xm', notM'⟩
  obtain ⟨z, -, equal⟩ := feasiblePunctured_covBy antimatroid cover
  have omits : ∀ {n : FeasiblePunctured A}, X ≤ n → ¬Y ≤ n → z ∉ n.1 := by
    intro n Xn notN inN
    refine notN (show Y.1 ⊆ n.1 from ?_)
    rw [equal]
    exact Finset.insert_subset inN Xn
  have zIn : z ∈ carrier A :=
    feasible_le_carrier ⟨Y.1, Y.2.1⟩ (by rw [equal]; exact Finset.mem_insert_self z X.1)
  have proper : m.1 ∪ m'.1 ≠ carrier A := fun full => by
    rw [← full] at zIn
    exact (Finset.mem_union.mp zIn).elim (omits Xm notM) (omits Xm' notM')
  let joint : FeasiblePunctured A := ⟨m.1 ∪ m'.1, antimatroid.2 _ m.2.1 _ m'.2.1, proper⟩
  have toM : joint ≤ m := maxM (show m.1 ⊆ m.1 ∪ m'.1 from Finset.subset_union_left)
  have toM' : joint ≤ m' := maxM' (show m'.1 ⊆ m.1 ∪ m'.1 from Finset.subset_union_right)
  exact Subtype.ext (Finset.Subset.antisymm
    (fun e member => toM' (Finset.mem_union_left _ member))
    (fun e member => toM (Finset.mem_union_right _ member)))

end Antimatroid

section Transfer

/-- The bound passes to the subframe on an up-set, such as a cone. -/
theorem LosesAtMostOneMaximal.restrict {W : Type u} [Preorder W]
    (bound : LosesAtMostOneMaximal W) {U : Set W} (upper : IsUpperSet U) :
    LosesAtMostOneMaximal U := by
  intro x y cover m ⟨maxM, xm, notM⟩ m' ⟨maxM', xm', notM'⟩
  have coverW : x.1 ⋖ y.1 := ⟨cover.lt, fun c xc cy =>
    cover.2 (show x < ⟨c, upper xc.le x.2⟩ from xc) (show (⟨c, upper xc.le x.2⟩ : U) < y from cy)⟩
  have isMax : ∀ {n : U}, IsMax n → IsMax n.1 := fun {n} maximal b nb =>
    maximal (show n ≤ ⟨b, upper nb n.2⟩ from nb)
  exact Subtype.ext (bound coverW ⟨isMax maxM, xm, notM⟩ ⟨isMax maxM', xm', notM'⟩)

/-- For a finite poset `W` with the bound, every p-morphic image that is a partial order has
the bound. -/
theorem LosesAtMostOneMaximal.of_isImage {W : Type u} {V : Type v} [PartialOrder W] [Finite W]
    [PartialOrder V] (bound : LosesAtMostOneMaximal W) (image : IsImage W V) :
    LosesAtMostOneMaximal V := by
  obtain ⟨f, lifts, onto⟩ := image
  -- Maximal worlds of `V` above an image are images of maximal worlds above the source.
  have maxOf : ∀ {m : W}, IsMax m → IsMax (f m) := fun {m} maximal q above => by
    obtain ⟨z, mz, rfl⟩ := lifts above
    exact f.monotone (maximal mz)
  have lift : ∀ {x : W} {m : V}, IsMax m → f x ≤ m → ∃ m₀, IsMax m₀ ∧ x ≤ m₀ ∧ f m₀ = m := by
    intro x m maximal below
    obtain ⟨z, xz, rfl⟩ := lifts below
    obtain ⟨m₀, zm, top⟩ := Finite.exists_le_maximal (p := fun _ : W => True) (a := z) trivial
    refine ⟨m₀, fun b mb => top.2 trivial mb, xz.trans zm,
      le_antisymm (maximal (f.monotone zm)) (f.monotone zm)⟩
  intro u v cover m ⟨maxM, um, notM⟩ m' ⟨maxM', um', notM'⟩
  -- Lift the cover to a cover of `W` from the last world over `u` below a lift of `v`.
  obtain ⟨x, rfl⟩ := onto u
  obtain ⟨y, xy, fy⟩ := lifts cover.le
  obtain ⟨z, -, ⟨xz, zy, fz⟩, last⟩ := Finite.exists_le_maximal
    (p := fun z : W => x ≤ z ∧ z ≤ y ∧ f z = f x) (a := x) ⟨le_rfl, xy, rfl⟩
  have zLt : z < y := lt_of_le_of_ne zy fun same => cover.ne (fz.symm.trans (same ▸ fy))
  obtain ⟨w, zw, wy⟩ := exists_covBy_le_of_lt zLt
  have fw : f w = v := by
    have le : f w ≤ v := by rw [← fy]; exact f.monotone wy
    rcases (f.monotone zw.le).lt_or_eq with lt | eq
    · rw [fz] at lt
      exact le.eq_or_lt.resolve_right (cover.2 lt)
    · exfalso
      exact not_lt_of_ge (last ⟨xz.trans zw.le, wy, eq.symm.trans fz⟩ zw.le) zw.lt
  obtain ⟨m₀, max₀, zm₀, rfl⟩ := lift maxM (by rw [fz]; exact um)
  obtain ⟨m₀', max₀', zm₀', rfl⟩ := lift maxM' (by rw [fz]; exact um')
  have lost : ∀ {n : W}, ¬v ≤ f n → ¬w ≤ n := fun out below => out (fw ▸ f.monotone below)
  exact congrArg f (bound zw ⟨max₀, zm₀, lost notM⟩ ⟨max₀', zm₀', lost notM'⟩)

end Transfer

section Frames

variable {α : Type u} [DecidableEq α]

instance finite_feasiblePunctured (A : Family α) : Finite (FeasiblePunctured A) :=
  Finite.of_injective (fun X : FeasiblePunctured A => (⟨X.1, X.2.1⟩ : A))
    fun _ _ equal => Subtype.ext (Subtype.mk.inj equal)

/-- The bound is decidable on a finite frame with a decidable order. -/
instance decidableLosesAtMostOneMaximal {W : Type u} [PartialOrder W] [Fintype W]
    [DecidableEq W] [DecidableRel (α := W) (· ≤ ·)] : Decidable (LosesAtMostOneMaximal W) :=
  haveI : DecidableRel (α := W) (· < ·) := decidableLTOfDecidableLE
  decidable_of_iff (∀ x y : W, x < y → (∀ c : W, x < c → ¬c < y) → ∀ m m' : W,
      (∀ b, m ≤ b → b ≤ m) → x ≤ m → ¬y ≤ m → (∀ b, m' ≤ b → b ≤ m') → x ≤ m' → ¬y ≤ m' →
        m = m')
    ⟨fun h _ _ cover _ ⟨maxM, xm, ym⟩ _ ⟨maxM', xm', ym'⟩ =>
      h _ _ cover.1 (fun c => @cover.2 c) _ _ (fun b => @maxM b) xm ym (fun b => @maxM' b) xm' ym',
    fun h _ _ lt cover _ _ maxM xm ym maxM' xm' ym' =>
      h ⟨lt, fun c => cover c⟩ ⟨fun b => maxM b, xm, ym⟩ ⟨fun b => maxM' b, xm', ym'⟩⟩

/-- The auditor's seven-world frame `C`: each world as the set of worlds below it, with
`r, a, b, c, m₁, m₂, m₃` numbered `0, …, 6`. -/
def coatomFrame : Family (Fin 7) :=
  {{0}, {0, 1}, {0, 2}, {0, 3}, {0, 1, 2, 4}, {0, 2, 3, 5}, {0, 3, 6}}

/-- In `C` the cover `r ⋖ a` loses the two maximal futures `m₂` and `m₃`. -/
theorem coatomFrame_cover_loses_two :
    ∃ x y m m' : Feasible coatomFrame, x ⋖ y ∧ IsMax m ∧ x ≤ m ∧ ¬y ≤ m ∧
      IsMax m' ∧ x ≤ m' ∧ ¬y ≤ m' ∧ m ≠ m' :=
  ⟨⟨{0}, by decide⟩, ⟨{0, 1}, by decide⟩, ⟨{0, 2, 3, 5}, by decide⟩, ⟨{0, 3, 6}, by decide⟩,
    ⟨by decide, fun c => by revert c; decide⟩, fun b => by revert b; decide, by decide,
    by decide, fun b => by revert b; decide, by decide, by decide, by decide⟩

/-- `C` fails the bound. -/
theorem not_losesAtMostOneMaximal_coatomFrame :
    ¬LosesAtMostOneMaximal (Feasible coatomFrame) := fun bound => by
  obtain ⟨x, y, m, m', cover, maxM, xm, ym, maxM', xm', ym', different⟩ :=
    coatomFrame_cover_loses_two
  exact different (bound cover ⟨maxM, xm, ym⟩ ⟨maxM', xm', ym'⟩)

/-- `C` is not a p-morphic image of any cone of any punctured antimatroid frame. -/
theorem not_isImage_cone_coatomFrame {A : Family α} (antimatroid : Antimatroid A)
    (x : FeasiblePunctured A) : ¬IsImage (Set.Ici x) (Feasible coatomFrame) := fun image =>
  not_losesAtMostOneMaximal_coatomFrame
    (((losesAtMostOneMaximal_feasiblePunctured antimatroid).restrict
      (isUpperSet_Ici x)).of_isImage image)

/-- The three-fork `o < a, b, c`, each world as the set of worlds below it. -/
def threeFork : Family (Fin 4) := {{0}, {0, 1}, {0, 2}, {0, 3}}

/-- The full Boolean cube on three events: every set of events is feasible. -/
def cube3 : Family (Fin 3) := (Finset.univ : Finset (Fin 3)).powerset

/-- The four-event antimatroid on `x, y, u, v = 0, 1, 2, 3`: `u` needs `x` or `y`, and `v`
needs `x`, or `y` and `u`. -/
def A4 : Family (Fin 4) :=
  {∅, {0}, {1}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}, {0, 3}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3},
    {0, 1, 2, 3}}

theorem a4_antimatroid : Antimatroid A4 ∧ Rooted A4 := by decide

theorem cube3_antimatroid : Antimatroid cube3 ∧ Rooted cube3 := by decide

/-- Control: `A0 - {⋃ A0}` satisfies the bound, checked by `decide`. -/
theorem a0_losesAtMostOneMaximal : LosesAtMostOneMaximal (FeasiblePunctured A0) := by decide

/-- Control: the punctured frame of the Boolean cube on three events satisfies the bound. -/
theorem cube_losesAtMostOneMaximal : LosesAtMostOneMaximal (FeasiblePunctured cube3) := by
  decide

/-- Control: the punctured four-event antimatroid `A4` satisfies the bound. -/
theorem a4_losesAtMostOneMaximal : LosesAtMostOneMaximal (FeasiblePunctured A4) := by decide

end Frames

section Chi3

variable {Atom : Type a}

/-- `χ₃ = Δ → φ ∨ ψ ∨ χ`, where `Δ` is `¬φ → ψ ∨ χ`, `¬ψ → φ ∨ χ`, `¬χ → φ ∨ ψ`, `¬(φ ∧ ψ)`,
`¬(φ ∧ χ)` and `¬(ψ ∧ χ)`. -/
def chi3 (φ ψ χ : Formula Atom) : Formula Atom :=
  .imp (.and (.imp φ.neg (.or ψ χ)) (.and (.imp ψ.neg (.or φ χ)) (.and (.imp χ.neg (.or φ ψ))
    (.and (Formula.and φ ψ).neg (.and (Formula.and φ χ).neg (Formula.and ψ χ).neg)))))
    (.or φ (.or ψ χ))

/-- On a finite poset where every cover loses at most one maximal future, `χ₃` is valid: the
classes of maximal futures forcing `φ`, `ψ` and `χ` are all present at a refuting world and
cannot vanish two at a time along a cover. -/
theorem valid_chi3_of_losesAtMostOneMaximal {W : Type u} [PartialOrder W] [Finite W]
    (bound : LosesAtMostOneMaximal W) (φ ψ χ : Formula Atom) : Valid W (chi3 φ ψ χ) := by
  intro M _ w _ delta
  obtain ⟨d1, d2, d3, e12, e13, e23⟩ := delta
  by_contra none
  have seen : ∀ {z : W} {θ : Formula Atom},
      ¬(∃ m, IsMax m ∧ z ≤ m ∧ M.Forces m θ) → M.Forces z θ.neg := by
    intro z θ unseen v zv forced
    obtain ⟨m, vm, top⟩ := Finite.exists_le_maximal (p := fun _ : W => True) (a := v) trivial
    exact unseen ⟨m, fun b mb => top.2 trivial mb, zv.trans vm, M.forces_mono θ vm forced⟩
  have excl12 : ∀ {v}, w ≤ v → M.Forces v φ → M.Forces v ψ → False := fun wv a b =>
    e12 _ wv ⟨a, b⟩
  have excl13 : ∀ {v}, w ≤ v → M.Forces v φ → M.Forces v χ → False := fun wv a c =>
    e13 _ wv ⟨a, c⟩
  have excl23 : ∀ {v}, w ≤ v → M.Forces v ψ → M.Forces v χ → False := fun wv b c =>
    e23 _ wv ⟨b, c⟩
  have presentφ : ∃ m, IsMax m ∧ w ≤ m ∧ M.Forces m φ := by
    by_contra unseen
    rcases d1 w le_rfl (seen unseen) with b | c
    · exact none (Or.inr (Or.inl b))
    · exact none (Or.inr (Or.inr c))
  have presentψ : ∃ m, IsMax m ∧ w ≤ m ∧ M.Forces m ψ := by
    by_contra unseen
    rcases d2 w le_rfl (seen unseen) with a | c
    · exact none (Or.inl a)
    · exact none (Or.inr (Or.inr c))
  have presentχ : ∃ m, IsMax m ∧ w ≤ m ∧ M.Forces m χ := by
    by_contra unseen
    rcases d3 w le_rfl (seen unseen) with a | b
    · exact none (Or.inl a)
    · exact none (Or.inr (Or.inl b))
  obtain ⟨mφ, maxφ, wm, atφ⟩ := presentφ
  -- The last world below `mφ` that still sees a `ψ` and a `χ` maximal future.
  obtain ⟨z, -, ⟨wz, zm, ⟨mψ, maxψ, zψ, atψ⟩, ⟨mχ, maxχ, zχ, atχ⟩⟩, last⟩ :=
    Finite.exists_le_maximal (p := fun z : W => w ≤ z ∧ z ≤ mφ ∧
      (∃ m, IsMax m ∧ z ≤ m ∧ M.Forces m ψ) ∧ (∃ m, IsMax m ∧ z ≤ m ∧ M.Forces m χ))
      (a := w) ⟨le_rfl, wm, presentψ.imp fun _ h => ⟨h.1, h.2.1, h.2.2⟩,
        presentχ.imp fun _ h => ⟨h.1, h.2.1, h.2.2⟩⟩
  have zLt : z < mφ := by
    refine lt_of_le_of_ne zm fun same => ?_
    have back : mψ ≤ mφ := maxφ (by rw [← same]; exact zψ)
    exact excl12 wm atφ (M.forces_mono ψ back atψ)
  obtain ⟨z', cover, z'm⟩ := exists_covBy_le_of_lt zLt
  have wz' : w ≤ z' := wz.trans cover.le
  -- Above the cover, only `φ` maximal futures remain.
  have atZ' : M.Forces z' φ := by
    have notS : ¬((∃ m, IsMax m ∧ z' ≤ m ∧ M.Forces m ψ) ∧
        (∃ m, IsMax m ∧ z' ≤ m ∧ M.Forces m χ)) := fun ⟨hψ, hχ⟩ =>
      not_lt_of_ge (last ⟨wz', z'm, hψ, hχ⟩ cover.le) cover.lt
    rcases not_and_or.mp notS with unseen | unseen
    · rcases d2 z' wz' (seen unseen) with a | c
      · exact a
      · exact absurd (M.forces_mono χ z'm c) fun cm => excl13 (wz'.trans z'm) atφ cm
    · rcases d3 z' wz' (seen unseen) with a | b
      · exact a
      · exact absurd (M.forces_mono ψ z'm b) fun bm => excl12 (wz'.trans z'm) atφ bm
  have lostψ : ¬z' ≤ mψ := fun above =>
    excl12 (wz.trans zψ) (M.forces_mono φ above atZ') atψ
  have lostχ : ¬z' ≤ mχ := fun above =>
    excl13 (wz.trans zχ) (M.forces_mono φ above atZ') atχ
  have same := bound cover ⟨maxψ, zψ, lostψ⟩ ⟨maxχ, zχ, lostχ⟩
  subst same
  exact excl23 (wz.trans zψ) atψ atχ

end Chi3

section Separation

/-- `p`, `q`, `r` true at the three maximal worlds of the three-fork. -/
def threeForkTest : Fin 3 → Feasible threeFork → Bool
  | 0, X => X.1 == {0, 1}
  | 1, X => X.1 == {0, 2}
  | _, X => X.1 == {0, 3}

theorem threeForkTest_upper (x : Fin 3) : IsUpperSet {X | threeForkTest x X = true} := by
  have closed : ∀ x (X Y : Feasible threeFork), X ≤ Y → threeForkTest x X = true →
      threeForkTest x Y = true := by decide
  exact fun X Y below member => closed x X Y below member

/-- The countermodel to `χ₃` on the three-fork. -/
abbrev threeForkModel : Model (Feasible threeFork) (Fin 3) :=
  modelOf (fun x => {X | threeForkTest x X = true}) threeForkTest_upper

/-- The root of the three-fork refutes `χ₃`. -/
theorem threeFork_refutes_chi3 :
    ¬threeForkModel.Forces ⟨{0}, by decide⟩ (chi3 (.atom 0) (.atom 1) (.atom 2)) := by
  decide

variable (Atom : Type a)

/-- `χ₃` lies in `Log(F3j)` for all formulas. -/
theorem chi3_mem_puncturedAntimatroidLogic (φ ψ χ : Formula Atom) :
    chi3 φ ψ χ ∈ puncturedAntimatroidLogic Atom :=
  fun _ _ _ _ antimatroid _ =>
    valid_chi3_of_losesAtMostOneMaximal (losesAtMostOneMaximal_feasiblePunctured antimatroid) φ ψ χ

/-- For three pairwise distinct atoms, `χ₃` is in `Log(F3j)` and refuted on the three-fork, a
finite rooted poset. -/
theorem chi3_separates_puncturedAntimatroidLogic {p q r : Atom} (pq : p ≠ q) (pr : p ≠ r)
    (qr : q ≠ r) :
    chi3 (.atom p) (.atom q) (.atom r) ∈ puncturedAntimatroidLogic Atom ∧
      ¬Valid (Feasible threeFork) (chi3 (.atom p) (.atom q) (.atom r)) := by
  classical
  refine ⟨chi3_mem_puncturedAntimatroidLogic Atom _ _ _, fun valid => ?_⟩
  let σ : Atom → Formula (Fin 3) := fun x =>
    if x = p then .atom 0 else if x = q then .atom 1 else .atom 2
  have renamed := valid.subst σ threeForkModel ⟨{0}, by decide⟩
  simp only [chi3, substitute, Formula.neg, σ, if_neg pq.symm, if_neg pr.symm,
    if_neg qr.symm] at renamed
  exact threeFork_refutes_chi3 renamed

end Separation

end Minerva.Experiments.CutLogic

/-- info: 'Minerva.Experiments.CutLogic.exists_insert_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.exists_insert_mem

/-- info: 'Minerva.Experiments.CutLogic.feasiblePunctured_covBy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.feasiblePunctured_covBy

/-- info: 'Minerva.Experiments.CutLogic.losesAtMostOneMaximal_feasiblePunctured' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.losesAtMostOneMaximal_feasiblePunctured

/-- info: 'Minerva.Experiments.CutLogic.LosesAtMostOneMaximal.restrict' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.LosesAtMostOneMaximal.restrict

/-- info: 'Minerva.Experiments.CutLogic.LosesAtMostOneMaximal.of_isImage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.LosesAtMostOneMaximal.of_isImage

/-- info: 'Minerva.Experiments.CutLogic.coatomFrame_cover_loses_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.coatomFrame_cover_loses_two

/-- info: 'Minerva.Experiments.CutLogic.not_losesAtMostOneMaximal_coatomFrame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.not_losesAtMostOneMaximal_coatomFrame

/-- info: 'Minerva.Experiments.CutLogic.not_isImage_cone_coatomFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.not_isImage_cone_coatomFrame

/-- info: 'Minerva.Experiments.CutLogic.a4_antimatroid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.a4_antimatroid

/-- info: 'Minerva.Experiments.CutLogic.cube3_antimatroid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.cube3_antimatroid

/-- info: 'Minerva.Experiments.CutLogic.a0_losesAtMostOneMaximal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.a0_losesAtMostOneMaximal

/-- info: 'Minerva.Experiments.CutLogic.cube_losesAtMostOneMaximal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.cube_losesAtMostOneMaximal

/-- info: 'Minerva.Experiments.CutLogic.a4_losesAtMostOneMaximal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.a4_losesAtMostOneMaximal

/-- info: 'Minerva.Experiments.CutLogic.valid_chi3_of_losesAtMostOneMaximal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.valid_chi3_of_losesAtMostOneMaximal

/-- info: 'Minerva.Experiments.CutLogic.threeForkTest_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.threeForkTest_upper

/-- info: 'Minerva.Experiments.CutLogic.threeFork_refutes_chi3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.threeFork_refutes_chi3

/-- info: 'Minerva.Experiments.CutLogic.chi3_mem_puncturedAntimatroidLogic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.chi3_mem_puncturedAntimatroidLogic

/-- info: 'Minerva.Experiments.CutLogic.chi3_separates_puncturedAntimatroidLogic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.chi3_separates_puncturedAntimatroidLogic
