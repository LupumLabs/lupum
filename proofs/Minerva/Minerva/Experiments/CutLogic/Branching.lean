import Minerva.Experiments.CutLogic.Cuts
import Mathlib.Data.Sigma.Order

/-!
# Bounded branching of process cut frames

The question. Do the cut frames of histories with `N` processes validate the
Gabbay-de Jongh formula `bb N`, and does that keep the fork with a top, `r < a, b, c < t`, out
of their images at `N = 2`?

What the module owns:

* `bigOr` and `bigAnd`, finite disjunction and conjunction of a list of formulas
  (`forces_bigOr`, `forces_bigAnd`), and `bb N`, the Gabbay-de Jongh formula on the atoms of
  `Fin (N + 1)`: `(⋀ i, ((p_i → ⋁ j ≠ i, p_j) → ⋁ j ≠ i, p_j)) → ⋁ i, p_i`;
* `Branching N W`: every world `z` has at most `N` strict futures such that every strict future
  of `z` lies above one of them. `valid_bb`: on a preorder without infinite ascent
  (`WellFoundedGT`), `Branching N` makes `bb N` valid. A maximal world above a refuting world
  that forces no atom has, for each `i`, a strict future forcing `p_i` alone; two of these
  `N + 1` futures lie above one chosen future, which forces an atom by maximality;
* `Directions N G`: `N` monotone inflationary steps through which every strict future is
  reached; `Directions.branching` turns them into `Branching N`. `historyDirections`: for a
  finite poset `E` with a chain cover `chain : E → Fin N` (`ChainCover`: events with the same
  label are comparable), step `d` adds the next event of chain `d` once its causes have
  occurred. Any causal relations between chains are allowed;
* `valid_bb_lowerSet`: for such a history, `bb N` is valid on `J(E)` and on every cone of it
  (`valid_bb_cone`); `valid_bb_processes`: in particular on the cut frame of `N` independent
  processes `Σ i, Fin (k i)`, of any finite lengths;
* the control `forkTop`, the fork with a top as the principal down-sets of its worlds. With
  `p_i` true at the `i`-th middle world and at the top, its root refutes `bb 2`
  (`forkTop_refutes_bb2`, by `decide`), so it is not `Branching 2` (`not_branching_forkTop`)
  and not a p-morphic image of any cone of the cut frame of a finite poset with a chain cover by
  two chains (`not_isImage_cone_forkTop`).

Non-claims. The chain cover is a hypothesis: Mathlib at the pinned revision has no Dilworth
theorem, so width at most `N` is not turned into a chain cover here. `valid_bb` assumes no
infinite ascent. Nothing is proved for the finite cuts of an infinite history in which every
event has finitely many predecessors (the F4 class), where ascent can be infinite.
-/

namespace Minerva.Experiments.CutLogic

open MinervaOrder.Intuitionistic MinervaOrder.ResidualReindexing

universe u v a

section Connectives

variable {Atom : Type a}

/-- The disjunction of a list of formulas, `⊥` for the empty list. -/
def bigOr (l : List (Formula Atom)) : Formula Atom := l.foldr .or .bot

/-- The conjunction of a list of formulas, `⊤` for the empty list. -/
def bigAnd (l : List (Formula Atom)) : Formula Atom := l.foldr .and Formula.top

theorem forces_bigOr {W : Type u} [Preorder W] (M : Model W Atom) (w : W)
    (l : List (Formula Atom)) : M.Forces w (bigOr l) ↔ ∃ φ ∈ l, M.Forces w φ := by
  induction l with
  | nil => exact ⟨fun h => h.elim, fun ⟨_, member, _⟩ => absurd member List.not_mem_nil⟩
  | cons φ rest ih =>
    change M.Forces w φ ∨ M.Forces w (bigOr rest) ↔ _
    rw [ih]
    simp

theorem forces_bigAnd {W : Type u} [Preorder W] (M : Model W Atom) (w : W)
    (l : List (Formula Atom)) : M.Forces w (bigAnd l) ↔ ∀ φ ∈ l, M.Forces w φ := by
  induction l with
  | nil => exact ⟨fun _ _ member => absurd member List.not_mem_nil, fun _ => M.forces_top w⟩
  | cons φ rest ih =>
    change M.Forces w φ ∧ M.Forces w (bigAnd rest) ↔ _
    rw [ih]
    simp

end Connectives

/-- Some atom other than `p_i`. -/
def bbOthers (N : ℕ) (i : Fin (N + 1)) : Formula (Fin (N + 1)) :=
  bigOr (((List.finRange (N + 1)).filter (· ≠ i)).map .atom)

/-- The Gabbay-de Jongh formula `bb N`. -/
def bb (N : ℕ) : Formula (Fin (N + 1)) :=
  .imp (bigAnd ((List.finRange (N + 1)).map fun i =>
      .imp (.imp (.atom i) (bbOthers N i)) (bbOthers N i)))
    (bigOr ((List.finRange (N + 1)).map .atom))

section Branching

variable {W : Type u} [Preorder W] {N : ℕ}

theorem forces_bbOthers (M : Model W (Fin (N + 1))) (w : W) (i : Fin (N + 1)) :
    M.Forces w (bbOthers N i) ↔ ∃ j, j ≠ i ∧ M.Forces w (.atom j) := by
  simp [bbOthers, forces_bigOr]

/-- Every world has at most `N` strict futures below which every strict future passes. -/
def Branching (N : ℕ) (W : Type u) [Preorder W] : Prop :=
  ∀ z : W, ∃ covers : List W, covers.length ≤ N ∧ ∀ y, z < y → ∃ c ∈ covers, z < c ∧ c ≤ y

/-- On a preorder without infinite ascent, `Branching N` makes `bb N` valid. -/
theorem valid_bb [WellFoundedGT W] (branching : Branching N W) : Valid W (bb N) := by
  intro M _ v _ premises
  rw [forces_bigOr]
  by_contra none
  simp only [List.mem_map, List.mem_finRange, true_and, exists_exists_eq_and] at none
  obtain ⟨m, ⟨vm, silent⟩, maximal⟩ :=
    (wellFounded_gt (α := W)).has_min {z | v ≤ z ∧ ¬∃ j, M.Forces z (.atom j)}
      ⟨v, le_rfl, none⟩
  rw [forces_bigAnd] at premises
  have each : ∀ i : Fin (N + 1), ∃ o, m < o ∧ M.Forces o (.atom i) ∧
      ∀ j, j ≠ i → ¬M.Forces o (.atom j) := by
    intro i
    have premise : M.Forces v (.imp (.imp (.atom i) (bbOthers N i)) (bbOthers N i)) :=
      premises _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
    have quiet : ¬M.Forces m (bbOthers N i) := by
      rw [forces_bbOthers]
      rintro ⟨j, _, hj⟩
      exact silent ⟨j, hj⟩
    have opened : ¬M.Forces m (.imp (.atom i) (bbOthers N i)) := fun h => quiet (premise m vm h)
    change ¬∀ o, m ≤ o → M.Forces o (.atom i) → M.Forces o (bbOthers N i) at opened
    push Not at opened
    obtain ⟨o, mo, io, no⟩ := opened
    refine ⟨o, lt_of_le_not_ge mo fun om => silent ⟨i, M.forces_mono _ om io⟩, io,
      fun j ji hj => no ((forces_bbOthers M o i).mpr ⟨j, ji, hj⟩)⟩
  choose o above own only using each
  obtain ⟨covers, short, cover⟩ := branching m
  have pick : ∀ i, ∃ k : Fin covers.length, m < covers[k] ∧ covers[k] ≤ o i := by
    intro i
    obtain ⟨c, member, mc, co⟩ := cover (o i) (above i)
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem member
    exact ⟨⟨k, hk⟩, mc, co⟩
  choose f strict below using pick
  obtain ⟨i, j, distinct, same⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt f (by simpa using Nat.lt_succ_of_le short)
  have loud : ∃ k, M.Forces covers[f i] (.atom k) := by
    by_contra quiet
    exact maximal covers[f i] ⟨le_of_lt (lt_of_le_of_lt vm (strict i)), quiet⟩ (strict i)
  obtain ⟨k, hk⟩ := loud
  have ki : k = i := by
    by_contra ne
    exact only i k ne (M.forces_mono _ (below i) hk)
  have kj : k = j := by
    by_contra ne
    have shared : covers[f i] = covers[f j] :=
      congrArg (fun x : Fin covers.length => covers[x]) same
    exact only j k ne (M.forces_mono _ ((le_of_eq shared).trans (below j)) hk)
  exact distinct (ki.symm.trans kj)

end Branching

section Directions

/-- `N` directions on a frame: each step moves up, steps are monotone, and every strict future
is reached through a proper step. -/
structure Directions (N : ℕ) (G : Type u) [Preorder G] where
  step : G → Fin N → G
  le_step : ∀ x d, x ≤ step x d
  mono : ∀ {x y : G}, x ≤ y → ∀ d, step x d ≤ step y d
  exit : ∀ {x y : G}, x < y → ∃ d, x < step x d ∧ step x d ≤ y

/-- `N` directions bound the branching by `N`: the steps from a world are its candidates. -/
theorem Directions.branching {N : ℕ} {G : Type u} [Preorder G] (D : Directions N G) :
    Branching N G := by
  intro z
  refine ⟨List.ofFn (D.step z), by simp, fun y zy => ?_⟩
  obtain ⟨d, up, below⟩ := D.exit zy
  exact ⟨D.step z d, List.mem_ofFn.mpr ⟨d, rfl⟩, up, below⟩

variable {E : Type u} [PartialOrder E] {N : ℕ} (chain : E → Fin N)

/-- Events with the same label are comparable: `chain` covers `E` by `N` chains. -/
def ChainCover : Prop := ∀ a b, chain a = chain b → a ≤ b ∨ b ≤ a

/-- `e` is the next event of chain `d` at the cut `X`, and its causes have occurred. -/
def Enabled (X : LowerSet E) (d : Fin N) (e : E) : Prop :=
  e ∉ X ∧ chain e = d ∧ ∀ e', e' < e → e' ∈ X

variable {chain}

theorem Enabled.unique (cover : ChainCover chain) {X : LowerSet E} {d : Fin N} {e₁ e₂ : E}
    (h₁ : Enabled chain X d e₁) (h₂ : Enabled chain X d e₂) : e₁ = e₂ := by
  rcases cover e₁ e₂ (h₁.2.1.trans h₂.2.1.symm) with le | le
  · rcases eq_or_lt_of_le le with eq | lt
    · exact eq
    · exact absurd (h₂.2.2 e₁ lt) h₁.1
  · rcases eq_or_lt_of_le le with eq | lt
    · exact eq.symm
    · exact absurd (h₁.2.2 e₂ lt) h₂.1

variable (chain) in
open Classical in
/-- Let chain `d` take its next event when that event is enabled. -/
noncomputable def advance (X : LowerSet E) (d : Fin N) : LowerSet E :=
  if h : ∃ e, Enabled chain X d e then X ⊔ LowerSet.Iic h.choose else X

theorem advance_eq (cover : ChainCover chain) {X : LowerSet E} {d : Fin N} {e : E}
    (h : Enabled chain X d e) : advance chain X d = X ⊔ LowerSet.Iic e := by
  have ex : ∃ e, Enabled chain X d e := ⟨e, h⟩
  have same : ex.choose = e := Enabled.unique cover ex.choose_spec h
  unfold advance
  rw [dif_pos ex, same]

theorem le_advance (X : LowerSet E) (d : Fin N) : X ≤ advance chain X d := by
  unfold advance
  split
  · exact le_sup_left
  · exact le_refl X

theorem mem_sup_Iic (X : LowerSet E) (e : E) : e ∈ X ⊔ LowerSet.Iic e :=
  LowerSet.mem_sup_iff.mpr (Or.inr (LowerSet.mem_Iic_iff.mpr le_rfl))

theorem advance_mono (cover : ChainCover chain) {X Y : LowerSet E} (h : X ≤ Y) (d : Fin N) :
    advance chain X d ≤ advance chain Y d := by
  by_cases ex : ∃ e, Enabled chain X d e
  · obtain ⟨e, he⟩ := ex
    rw [advance_eq cover he]
    refine sup_le (le_trans h (le_advance Y d)) (LowerSet.Iic_le.mpr ?_)
    by_cases eY : e ∈ Y
    · exact le_advance Y d eY
    · have heY : Enabled chain Y d e := ⟨eY, he.2.1, fun e' lt => h (he.2.2 e' lt)⟩
      rw [advance_eq cover heY]
      exact mem_sup_Iic Y e
  · have stay : advance chain X d = X := by unfold advance; rw [dif_neg ex]
    rw [stay]
    exact le_trans h (le_advance Y d)

theorem advance_exit [Finite E] (cover : ChainCover chain) {X Y : LowerSet E} (h : X < Y) :
    ∃ d, X < advance chain X d ∧ advance chain X d ≤ Y := by
  obtain ⟨a, aY, aX⟩ : ∃ a, a ∈ Y ∧ a ∉ X := by
    by_contra none
    push Not at none
    exact (lt_iff_le_not_ge.mp h).2 fun a ha => none a ha
  obtain ⟨e, ⟨eY, eX⟩, least⟩ :=
    (wellFounded_lt (α := E)).has_min {a | a ∈ Y ∧ a ∉ X} ⟨a, aY, aX⟩
  have enabled : Enabled chain X (chain e) e := ⟨eX, rfl, fun e' lt => by
    by_contra out
    exact least e' ⟨Y.lower (le_of_lt lt) eY, out⟩ lt⟩
  refine ⟨chain e, ?_, ?_⟩
  · rw [advance_eq cover enabled]
    refine lt_of_le_of_ne le_sup_left fun same => eX ?_
    rw [same]
    exact mem_sup_Iic X e
  · rw [advance_eq cover enabled]
    exact sup_le (le_of_lt h) (LowerSet.Iic_le.mpr eY)

/-- The cuts of a finite poset covered by `N` chains have `N` directions. -/
noncomputable def historyDirections [Finite E] (cover : ChainCover chain) :
    Directions N (LowerSet E) where
  step := advance chain
  le_step := le_advance
  mono h d := advance_mono cover h d
  exit h := advance_exit cover h

end Directions

section Histories

variable {E : Type} [PartialOrder E] [Finite E] {N : ℕ} {chain : E → Fin N}

/-- For a finite poset covered by `N` chains, `bb N` is valid on its cut frame. -/
theorem valid_bb_lowerSet (cover : ChainCover chain) : Valid (LowerSet E) (bb N) :=
  valid_bb (historyDirections cover).branching

/-- And on every cone of it. -/
theorem valid_bb_cone (cover : ChainCover chain) (X : LowerSet E) : Valid (Set.Ici X) (bb N) :=
  (valid_bb_lowerSet cover).restrict (isUpperSet_Ici X)

/-- The cut frame of `N` independent processes of finite lengths `k i` validates `bb N`. -/
theorem valid_bb_processes (N : ℕ) (k : Fin N → ℕ) :
    Valid (LowerSet (Σ i : Fin N, Fin (k i))) (bb N) :=
  valid_bb_lowerSet (chain := Sigma.fst) fun a b same => by
    obtain ⟨i, x⟩ := a
    obtain ⟨j, y⟩ := b
    simp only at same
    subst same
    rcases le_total x y with le | le
    · exact Or.inl (Sigma.mk_le_mk_iff.mpr le)
    · exact Or.inr (Sigma.mk_le_mk_iff.mpr le)

end Histories

section ForkTop

/-- The fork with a top, `r < a, b, c < t`, each world as the set of worlds below it, with
`r, a, b, c, t` numbered `0, …, 4`. -/
def forkTop : MinervaOrder.FloorFamily.Family (Fin 5) := {{0}, {0, 1}, {0, 2}, {0, 3}, Finset.univ}

/-- `p_i` holds at the `i`-th middle world and at the top. -/
def forkTopTest : Fin 3 → Feasible forkTop → Bool
  | 0, X => X.1 == {0, 1} || X.1 == Finset.univ
  | 1, X => X.1 == {0, 2} || X.1 == Finset.univ
  | _, X => X.1 == {0, 3} || X.1 == Finset.univ

theorem forkTopTest_upper (i : Fin 3) : IsUpperSet {X | forkTopTest i X = true} := by
  have closed : ∀ i (X Y : Feasible forkTop), X ≤ Y → forkTopTest i X = true →
      forkTopTest i Y = true := by decide
  exact fun X Y below member => closed i X Y below member

/-- The countermodel to `bb 2` on the fork with a top. -/
abbrev forkTopModel : Model (Feasible forkTop) (Fin 3) :=
  modelOf (fun i => {X | forkTopTest i X = true}) forkTopTest_upper

/-- The root of the fork with a top refutes `bb 2`. -/
theorem forkTop_refutes_bb2 : ¬forkTopModel.Forces ⟨{0}, by decide⟩ (bb 2) := by
  decide

theorem not_valid_bb2_forkTop : ¬Valid (Feasible forkTop) (bb 2) := fun valid =>
  forkTop_refutes_bb2 (valid _ _)

/-- The fork with a top is not `Branching 2`. -/
theorem not_branching_forkTop : ¬Branching 2 (Feasible forkTop) := fun branching =>
  not_valid_bb2_forkTop (valid_bb branching)

/-- The fork with a top is not a p-morphic image of any cone of the cut frame of a finite poset
covered by two chains. -/
theorem not_isImage_cone_forkTop {E : Type} [PartialOrder E] [Finite E] {chain : E → Fin 2}
    (cover : ChainCover chain) (X : LowerSet E) : ¬IsImage (Set.Ici X) (Feasible forkTop) :=
  fun image => not_valid_bb2_forkTop ((valid_bb_cone cover X).of_isImage image)

end ForkTop

end Minerva.Experiments.CutLogic

/-- info: 'Minerva.Experiments.CutLogic.forces_bigOr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.forces_bigOr

/-- info: 'Minerva.Experiments.CutLogic.forces_bigAnd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.forces_bigAnd

/-- info: 'Minerva.Experiments.CutLogic.forces_bbOthers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.forces_bbOthers

/-- info: 'Minerva.Experiments.CutLogic.valid_bb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.valid_bb

/-- info: 'Minerva.Experiments.CutLogic.Directions.branching' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.Directions.branching

/-- info: 'Minerva.Experiments.CutLogic.Enabled.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.Enabled.unique

/-- info: 'Minerva.Experiments.CutLogic.advance_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.advance_eq

/-- info: 'Minerva.Experiments.CutLogic.le_advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.le_advance

/-- info: 'Minerva.Experiments.CutLogic.mem_sup_Iic' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.mem_sup_Iic

/-- info: 'Minerva.Experiments.CutLogic.advance_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.advance_mono

/-- info: 'Minerva.Experiments.CutLogic.advance_exit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.advance_exit

/-- info: 'Minerva.Experiments.CutLogic.valid_bb_lowerSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.valid_bb_lowerSet

/-- info: 'Minerva.Experiments.CutLogic.valid_bb_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.valid_bb_cone

/-- info: 'Minerva.Experiments.CutLogic.valid_bb_processes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.valid_bb_processes

/-- info: 'Minerva.Experiments.CutLogic.forkTopTest_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.forkTopTest_upper

/-- info: 'Minerva.Experiments.CutLogic.forkTop_refutes_bb2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.forkTop_refutes_bb2

/-- info: 'Minerva.Experiments.CutLogic.not_valid_bb2_forkTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.not_valid_bb2_forkTop

/-- info: 'Minerva.Experiments.CutLogic.not_branching_forkTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.not_branching_forkTop

/-- info: 'Minerva.Experiments.CutLogic.not_isImage_cone_forkTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.not_isImage_cone_forkTop
