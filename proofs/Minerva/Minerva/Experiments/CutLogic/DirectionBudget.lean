import Minerva.Experiments.CutLogic.Branching

/-!
# A direction budget for images of process cut frames

The question. Which finite frames are p-morphic images of cut frames of histories
with `N` processes? Cover counting bounds the covers of a world by `N`; the frame `Q₂` of the
 report (`r < a < c₁, c₂ < t`, `r < b < t`) has a greatest world and at most two covers
per world, yet is no image at `N = 2`. One invariant explains both: along a climb, an exit
taken at one level keeps its direction spent at every later level.

What the module owns:

* climbs: `Admissible levels below spent` for a list of levels `(q, P)`, worlds `q` in
  increasing order from `below`, each with a set `P` of covers of `q`, no cover of `P` lying above
  an exit spent earlier; `exits levels` counts the covers chosen;
* `budget`: for `N ≥ 1` (`NeZero N`) and a monotone map with the back condition from a frame
  with `Directions N` and no infinite ascent (`WellFoundedGT`), every climb from an image world
  has at most `N` exits. Each exit owns a direction (`exists_exit`, from a last world over its
  level, `exists_summit`), and a direction is never reused, because stepping that way from any
  later world lands above the old exit. `covers_le` is the one-level case, cover counting;
  `two_level` the two-level case;
* `Budgeted N Q`: every climb from every world of `Q` has at most `N` exits.
  `budgeted_of_isImage`: for `N ≥ 1` it holds for every p-morphic image that is a partial order
  of a frame with `Directions N` and no infinite ascent. `Directions.restrict` moves directions
  to the subframe on an up-set, so `budgeted_of_isImage_cone`: for `N ≥ 1`, every p-morphic
  image that is a partial order of a cone of the cut frame of a finite poset with a chain cover
  by `N` chains is `Budgeted N`;
* `budgeted_of_width`: a climb with `k` exits gives an antichain of `k` worlds
  (`antichain_exits`), so a partial order whose antichains have at most `N` elements is
  `Budgeted N`;
* `crossing`: in a join-semilattice with directions, if `s₁` lies above the step `d` from `s`
  and `s₂` above the step `d'`, the join of the two steps lies below the step `d'` from `s₁` and
  the step `d` from `s₂`; under a monotone map its image lies above both first images and below
  both crossed images;
* the control `q2Frame`, the frame `Q₂` as the principal down-sets of its worlds: it has a
  greatest world and at most two covers per world (`q2_top_and_two_covers`, by `decide`), is not
  `Budgeted 2` (`not_budgeted_q2`: the climb `(r, {b}), (a, {c₁, c₂})` has three exits), so it is
  not a p-morphic image of any cone of the cut frame of a finite poset covered by two chains
  (`not_isImage_cone_q2`);
* the counterexample `crossFrame`, `r < a, b`; `a < a', d`; `b < b', c`; `a' < c`; `b' < d`;
  `c, d < t`. It has a least and a greatest world (`cross_bounded`) and width two
  (`cross_three`, by `decide`), so it is `Budgeted 2` (`budgeted_cross`). It is not a p-morphic
  image of any join-semilattice with two directions and no infinite ascent
  (`not_isImage_cross`), hence of no cone of the cut frame of a finite poset covered by two
  chains (`not_isImage_cone_cross`). `budgeted_two_not_sufficient` records the failure of the
  converse at `N = 2` for the cut frame itself: a bounded `Budgeted 2` frame that is no image.

The invariant the budget misses is crossing. Over `r` the two directions reach `a` and `b`;
from the last world over `a` the step toward `b` must reach `d`, and from the last world over
`b` the step toward `a` must reach `c`; crossing then needs a world above `a` and `b` and below
`c` and `d`, and `crossFrame` has none (`cross_shape`, by `decide`).

Search, by a program outside Lean and outside the repository, which found `crossFrame`. It
compared all posets with a least and a greatest element on at most eight points, up to
isomorphism (407), with the cut frames of all partial orders on at most eight events covered by
two chains, every consistent set of cross-chain causes allowed (4440, counted with their chain
partitions). Of the 128 `Budgeted 2` posets, 127 are p-morphic images of one of these cut
frames; the exception is `crossFrame`. On at most seven points all 46 `Budgeted 2` posets are
images. The search agrees with the controls: `Q₂` and the fork with a top are not
`Budgeted 2`; the pentagon, the stacked crown `r < a, b < c, d < t`, and the seven-point frame
`r < a, b`; `a < a', d`; `b < u, d`; `a' < u`; `u, d < t` are images. Only the statements above
are kernel-checked; the search counts are not.

Non-claims. Necessity of the budget is proved, and its sufficiency at `N = 2` is refuted. No
characterization of the images is claimed: whether the budget and crossing together suffice is
not tested. The report's frames `Q_N` for `N > 2` are not formalized. Neither the budget nor
`not_isImage_cross` is proved for finite cuts of an infinite history, where last worlds over a
level need not exist.
-/

namespace Minerva.Experiments.CutLogic

open MinervaOrder.Intuitionistic MinervaOrder.ResidualReindexing

universe u v

section Budget

variable {N : ℕ} {G : Type u} [PartialOrder G] {Q : Type v} [PartialOrder Q]

/-- Above `x`, a last world mapped to `q`. -/
theorem exists_summit [WellFoundedGT G] (f : G →o Q) (lifts : UpLift f) (x : G) {q : Q}
    (below : f x ≤ q) : ∃ s, x ≤ s ∧ f s = q ∧ ∀ z, s < z → f z ≠ q := by
  obtain ⟨y, xy, fy⟩ := lifts below
  obtain ⟨s, ⟨xs, fs⟩, top⟩ :=
    (wellFounded_gt (α := G)).has_min {z | x ≤ z ∧ f z = q} ⟨y, xy, fy⟩
  exact ⟨s, xs, fs, fun z sz fz => top z ⟨le_trans xs (le_of_lt sz), fz⟩ sz⟩

/-- From a last world over `q`, each cover of `q` is reached by one step. -/
theorem exists_exit (D : Directions N G) (f : G →o Q) (lifts : UpLift f) {s : G} {q p : Q}
    (fs : f s = q) (top : ∀ z, s < z → f z ≠ q) (cover : q ⋖ p) : ∃ d, f (D.step s d) = p := by
  have start : f s ≤ p := by rw [fs]; exact cover.le
  obtain ⟨y, sy, fy⟩ := lifts start
  have apart : s ≠ y := by
    rintro rfl
    exact cover.lt.ne (fs.symm.trans fy)
  obtain ⟨d, up, under⟩ := D.exit (lt_of_le_of_ne sy apart)
  refine ⟨d, ?_⟩
  have low : q ≤ f (D.step s d) := by rw [← fs]; exact f.monotone (D.le_step s d)
  have moved : f (D.step s d) ≠ q := top _ up
  have high : f (D.step s d) ≤ p := by rw [← fy]; exact f.monotone under
  exact (cover.eq_or_eq low high).resolve_left moved

variable [DecidableEq Q]

/-- A climb from `below`, with `spent` the exits of earlier levels. -/
def Admissible : List (Q × Finset Q) → Q → Finset Q → Prop
  | [], _, _ => True
  | (q, P) :: rest, below, spent =>
      below ≤ q ∧ (∀ p ∈ P, q ⋖ p) ∧ (∀ p ∈ P, ∀ b ∈ spent, ¬b ≤ p) ∧
        Admissible rest q (spent ∪ P)

/-- The number of exits of a climb. -/
def exits (levels : List (Q × Finset Q)) : ℕ := (levels.map fun level => level.2.card).sum

/-- Each spent exit owns a direction, and stepping that way from the current world lands
above it. Directions are never reused. -/
theorem budget_aux [WellFoundedGT G] (D : Directions N G) (f : G →o Q) (lifts : UpLift f)
    (levels : List (Q × Finset Q)) :
    ∀ (x : G) (spent : Finset Q) (dir : Q → Fin N),
      Set.InjOn dir (spent : Set Q) → (∀ b ∈ spent, b ≤ f (D.step x (dir b))) →
      Admissible levels (f x) spent → spent.card + exits levels ≤ N := by
  induction levels with
  | nil =>
      intro x spent dir inj _ _
      have bound := Finset.card_le_card_of_injOn dir (fun b _ => Finset.mem_univ (dir b)) inj
      simpa [exits] using bound
  | cons level rest ih =>
      obtain ⟨q, P⟩ := level
      intro x spent dir inj reach admissible
      obtain ⟨below, covers, fresh, tail⟩ := admissible
      obtain ⟨s, xs, fs, top⟩ := exists_summit f lifts x below
      have exit : ∀ p, p ∈ P → ∃ d, f (D.step s d) = p := fun p hp =>
        exists_exit D f lifts fs top (covers p hp)
      classical
      obtain ⟨dir', taken, kept⟩ : ∃ dir' : Q → Fin N,
          (∀ b ∈ P, f (D.step s (dir' b)) = b) ∧ ∀ b, b ∉ P → dir' b = dir b :=
        ⟨fun b => if h : b ∈ P then (exit b h).choose else dir b,
          fun b h => by simp only [dif_pos h]; exact (exit b h).choose_spec,
          fun b h => by simp only [dif_neg h]⟩
      have carried : ∀ b ∈ spent, b ≤ f (D.step s (dir b)) := fun b hb =>
        le_trans (reach b hb) (f.monotone (D.mono xs _))
      have disjoint : Disjoint spent P :=
        Finset.disjoint_left.mpr fun b hb hp => fresh b hp b hb (le_refl b)
      have inj' : Set.InjOn dir' ((spent ∪ P : Finset Q) : Set Q) := by
        intro b hb c hc same
        have hb' := Finset.mem_union.mp (Finset.mem_coe.mp hb)
        have hc' := Finset.mem_union.mp (Finset.mem_coe.mp hc)
        by_cases bP : b ∈ P <;> by_cases cP : c ∈ P
        · calc b = f (D.step s (dir' b)) := (taken b bP).symm
            _ = f (D.step s (dir' c)) := by rw [same]
            _ = c := taken c cP
        · have cS := hc'.resolve_right cP
          have below_b := carried c cS
          rw [← kept c cP, ← same, taken b bP] at below_b
          exact absurd below_b (fresh b bP c cS)
        · have bS := hb'.resolve_right bP
          have below_c := carried b bS
          rw [← kept b bP, same, taken c cP] at below_c
          exact absurd below_c (fresh c cP b bS)
        · rw [kept b bP, kept c cP] at same
          exact inj (Finset.mem_coe.mpr (hb'.resolve_right bP))
            (Finset.mem_coe.mpr (hc'.resolve_right cP)) same
      have reach' : ∀ b ∈ spent ∪ P, b ≤ f (D.step s (dir' b)) := by
        intro b hb
        by_cases bP : b ∈ P
        · exact le_of_eq (taken b bP).symm
        · rw [kept b bP]
          exact carried b ((Finset.mem_union.mp hb).resolve_right bP)
      have tail' : Admissible rest (f s) (spent ∪ P) := by rw [fs]; exact tail
      have total := ih s (spent ∪ P) dir' inj' reach' tail'
      rw [Finset.card_union_of_disjoint disjoint] at total
      simp only [exits, List.map_cons, List.sum_cons] at total ⊢
      omega

/-- Along any climb from an image world, the exits number at most `N`. -/
theorem budget [WellFoundedGT G] [NeZero N] (D : Directions N G) (f : G →o Q) (lifts : UpLift f)
    (x : G) (levels : List (Q × Finset Q)) (admissible : Admissible levels (f x) ∅) :
    exits levels ≤ N := by
  have total := budget_aux D f lifts levels x ∅ (fun _ => 0) (by simp) (by simp) admissible
  simpa using total

/-- Cover counting: an image world has at most `N` covers. -/
theorem covers_le [WellFoundedGT G] [NeZero N] (D : Directions N G) (f : G →o Q)
    (lifts : UpLift f) (x : G) (C : Finset Q) (covers : ∀ c ∈ C, f x ⋖ c) : C.card ≤ N := by
  have total := budget D f lifts x [(f x, C)] ⟨le_refl _, covers, by simp, trivial⟩
  simpa [exits] using total

/-- An exit `p` at `f x`, then covers of a later world that avoid `p`: at most `N - 1`. -/
theorem two_level [WellFoundedGT G] [NeZero N] (D : Directions N G) (f : G →o Q)
    (lifts : UpLift f) (x : G) {p q' : Q} (exit : f x ⋖ p) (later : f x ≤ q') (C : Finset Q)
    (covers : ∀ c ∈ C, q' ⋖ c) (avoid : ∀ c ∈ C, ¬p ≤ c) : 1 + C.card ≤ N := by
  have total := budget D f lifts x [(f x, {p}), (q', C)]
    ⟨le_refl _, by simpa using exit, by simp, later, covers, by simpa using avoid, trivial⟩
  simpa [exits] using total

variable (N Q) in
/-- Every climb from every world has at most `N` exits. -/
def Budgeted : Prop :=
  ∀ (root : Q) (levels : List (Q × Finset Q)), Admissible levels root ∅ → exits levels ≤ N

/-- The budget is necessary for being a p-morphic image of a frame with `N` directions. -/
theorem budgeted_of_isImage [WellFoundedGT G] [NeZero N] (D : Directions N G)
    (image : IsImage G Q) : Budgeted N Q := by
  obtain ⟨f, lifts, onto⟩ := image
  intro root levels admissible
  obtain ⟨x, rfl⟩ := onto root
  exact budget D f lifts x levels admissible

/-- A climb gives an antichain with as many worlds as its spent and new exits together: they are
pairwise incomparable, since an exit above an earlier exit is excluded, and an exit below an
earlier exit `b` of `q₀` would lie strictly between `q₀` and `b`. -/
theorem antichain_exits (levels : List (Q × Finset Q)) :
    ∀ (below : Q) (spent : Finset Q), IsAntichain (· ≤ ·) (spent : Set Q) →
      (∀ b ∈ spent, ∃ q₀, q₀ ≤ below ∧ q₀ ⋖ b) → Admissible levels below spent →
      ∃ s : Finset Q, IsAntichain (· ≤ ·) (s : Set Q) ∧ s.card = spent.card + exits levels := by
  induction levels with
  | nil => exact fun _ spent anti _ _ => ⟨spent, anti, by simp [exits]⟩
  | cons level rest ih =>
      obtain ⟨q, P⟩ := level
      intro below spent anti owned admissible
      obtain ⟨le, covers, fresh, tail⟩ := admissible
      have disjoint : Disjoint spent P :=
        Finset.disjoint_left.mpr fun b hb hp => fresh b hp b hb (le_refl b)
      have under : ∀ p ∈ P, ∀ b ∈ spent, ¬p ≤ b := by
        intro p hp b hb pb
        obtain ⟨q₀, q₀le, q₀b⟩ := owned b hb
        have lt : q₀ < p := lt_of_le_of_lt (le_trans q₀le le) (covers p hp).lt
        rcases eq_or_lt_of_le pb with same | strict
        · exact fresh p hp b hb (le_of_eq same.symm)
        · exact q₀b.2 lt strict
      have anti' : IsAntichain (· ≤ ·) ((spent ∪ P : Finset Q) : Set Q) := by
        intro a ha c hc ne ac
        rcases Finset.mem_union.mp (Finset.mem_coe.mp ha) with aS | aP <;>
          rcases Finset.mem_union.mp (Finset.mem_coe.mp hc) with cS | cP
        · exact anti (Finset.mem_coe.mpr aS) (Finset.mem_coe.mpr cS) ne ac
        · exact fresh c cP a aS ac
        · exact under a aP c cS ac
        · exact (covers c cP).2 (covers a aP).lt (lt_of_le_of_ne ac ne)
      have owned' : ∀ b ∈ spent ∪ P, ∃ q₀, q₀ ≤ q ∧ q₀ ⋖ b := by
        intro b hb
        rcases Finset.mem_union.mp hb with bS | bP
        · obtain ⟨q₀, q₀le, q₀b⟩ := owned b bS
          exact ⟨q₀, le_trans q₀le le, q₀b⟩
        · exact ⟨q, le_refl q, covers b bP⟩
      obtain ⟨s, anti_s, card⟩ := ih q (spent ∪ P) anti' owned' tail
      refine ⟨s, anti_s, ?_⟩
      rw [card, Finset.card_union_of_disjoint disjoint]
      simp only [exits, List.map_cons, List.sum_cons]
      omega

/-- Width bounds the budget: if every antichain has at most `N` elements, then `Q` is
`Budgeted N`. -/
theorem budgeted_of_width
    (width : ∀ s : Finset Q, IsAntichain (· ≤ ·) (s : Set Q) → s.card ≤ N) : Budgeted N Q := by
  intro root levels admissible
  obtain ⟨s, anti, card⟩ :=
    antichain_exits levels root ∅ (by simp) (by simp) admissible
  have bound := width s anti
  simp only [Finset.card_empty, zero_add] at card
  omega

end Budget

/-- Crossing in a join-semilattice: if `s₁` lies above the step `d` from `s` and `s₂` above the
step `d'`, the join of the two steps lies below the step `d'` from `s₁` and the step `d` from
`s₂`. Its image is a world above both first images and below both crossed images. -/
theorem crossing {N : ℕ} {G : Type u} [SemilatticeSup G] {Q : Type v} [Preorder Q]
    (D : Directions N G) (f : G →o Q) {s s₁ s₂ : G} {d d' : Fin N} (h₁ : D.step s d ≤ s₁)
    (h₂ : D.step s d' ≤ s₂) :
    ∃ v, f (D.step s d) ≤ v ∧ f (D.step s d') ≤ v ∧ v ≤ f (D.step s₁ d') ∧
      v ≤ f (D.step s₂ d) := by
  have ss₁ : s ≤ s₁ := le_trans (D.le_step s d) h₁
  have ss₂ : s ≤ s₂ := le_trans (D.le_step s d') h₂
  refine ⟨f (D.step s d ⊔ D.step s d'), f.monotone le_sup_left, f.monotone le_sup_right,
    f.monotone (sup_le (le_trans h₁ (D.le_step s₁ d')) (D.mono ss₁ d')),
    f.monotone (sup_le (D.mono ss₂ d) (le_trans h₂ (D.le_step s₂ d)))⟩

/-- Directions restrict to the subframe on an up-set, such as a cone. -/
def Directions.restrict {N : ℕ} {G : Type u} [Preorder G] (D : Directions N G) {U : Set G}
    (upper : IsUpperSet U) : Directions N U where
  step x d := ⟨D.step x.1 d, upper (D.le_step x.1 d) x.2⟩
  le_step x d := D.le_step x.1 d
  mono h d := D.mono h d
  exit h := by
    obtain ⟨d, up, below⟩ := D.exit h
    exact ⟨d, up, below⟩

/-- Every p-morphic image of a cone of the cut frame of a finite poset with a chain cover by
`N` chains is `Budgeted N`. -/
theorem budgeted_of_isImage_cone {E : Type u} [PartialOrder E] [Finite E] {N : ℕ} [NeZero N]
    {chain : E → Fin N} (cover : ChainCover chain) (X : LowerSet E) {Q : Type v}
    [PartialOrder Q] [DecidableEq Q] (image : IsImage (Set.Ici X) Q) : Budgeted N Q :=
  budgeted_of_isImage ((historyDirections cover).restrict (isUpperSet_Ici X)) image

/-- Covers between feasible sets of a finite family are decided by search. -/
instance decidableCovBy_feasible {α : Type u} [DecidableEq α]
    (A : MinervaOrder.FloorFamily.Family α) (x y : Feasible A) : Decidable (x ⋖ y) :=
  haveI : DecidableRel (α := Feasible A) (· < ·) := decidableLTOfDecidableLE
  decidable_of_iff (x < y ∧ ∀ c, x < c → ¬c < y)
    ⟨fun h => ⟨h.1, fun c hc => h.2 c hc⟩, fun h => ⟨h.1, fun _ hc => h.2 hc⟩⟩

section Q2

/-- `Q₂`, `r < a < c₁, c₂ < t` and `r < b < t`, each world as the set of worlds below it, with
`r, a, b, c₁, c₂, t` numbered `0, …, 5`. -/
def q2Frame : MinervaOrder.FloorFamily.Family (Fin 6) :=
  {{0}, {0, 1}, {0, 2}, {0, 1, 3}, {0, 1, 4}, Finset.univ}

/-- `Q₂` has a greatest world and at most two covers per world. -/
theorem q2_top_and_two_covers :
    (∀ z : Feasible q2Frame, z ≤ ⟨Finset.univ, by decide⟩) ∧
      ∀ z : Feasible q2Frame, (Finset.univ.filter fun c => z ⋖ c).card ≤ 2 := by
  decide

/-- The worlds `r`, `a`, `b`, `c₁`, `c₂` of `Q₂`. -/
def q2r : Feasible q2Frame := ⟨{0}, by decide⟩
def q2a : Feasible q2Frame := ⟨{0, 1}, by decide⟩
def q2b : Feasible q2Frame := ⟨{0, 2}, by decide⟩
def q2c₁ : Feasible q2Frame := ⟨{0, 1, 3}, by decide⟩
def q2c₂ : Feasible q2Frame := ⟨{0, 1, 4}, by decide⟩

/-- The climb `(r, {b}), (a, {c₁, c₂})` of `Q₂` is admissible and has three exits. -/
theorem q2_climb :
    Admissible [(q2r, {q2b}), (q2a, {q2c₁, q2c₂})] q2r ∅ ∧
      exits [(q2r, ({q2b} : Finset (Feasible q2Frame))), (q2a, {q2c₁, q2c₂})] = 3 := by
  refine ⟨⟨le_refl _, by decide, by simp, by decide, by decide, by decide, trivial⟩, by decide⟩

/-- `Q₂` is not `Budgeted 2`. -/
theorem not_budgeted_q2 : ¬Budgeted 2 (Feasible q2Frame) := fun budgeted => by
  have total := budgeted q2r _ q2_climb.1
  rw [q2_climb.2] at total
  omega

/-- `Q₂` is not a p-morphic image of any cone of the cut frame of a finite poset covered by two
chains. -/
theorem not_isImage_cone_q2 {E : Type u} [PartialOrder E] [Finite E] {chain : E → Fin 2}
    (cover : ChainCover chain) (X : LowerSet E) : ¬IsImage (Set.Ici X) (Feasible q2Frame) :=
  fun image => not_budgeted_q2 (budgeted_of_isImage_cone cover X image)

end Q2

section Cross

/-- The crossing frame: `r < a, b`; `a < a', d`; `b < b', c`; `a' < c`; `b' < d`; `c, d < t`.
Each world is the set of worlds below it, with `r, a, b, a', b', c, d, t` numbered `0, …, 7`. -/
def crossFrame : MinervaOrder.FloorFamily.Family (Fin 8) :=
  {{0}, {0, 1}, {0, 2}, {0, 1, 3}, {0, 2, 4}, {0, 1, 2, 3, 5}, {0, 1, 2, 4, 6}, Finset.univ}

/-- The worlds `r`, `a`, `b`, `a'`, `b'`, `c`, `d`, `t` of the crossing frame. -/
def crossR : Feasible crossFrame := ⟨{0}, by decide⟩
def crossA : Feasible crossFrame := ⟨{0, 1}, by decide⟩
def crossB : Feasible crossFrame := ⟨{0, 2}, by decide⟩
def crossA' : Feasible crossFrame := ⟨{0, 1, 3}, by decide⟩
def crossB' : Feasible crossFrame := ⟨{0, 2, 4}, by decide⟩
def crossC : Feasible crossFrame := ⟨{0, 1, 2, 3, 5}, by decide⟩
def crossD : Feasible crossFrame := ⟨{0, 1, 2, 4, 6}, by decide⟩
def crossT : Feasible crossFrame := ⟨Finset.univ, by decide⟩

/-- The crossing frame has a least and a greatest world. -/
theorem cross_bounded : ∀ z : Feasible crossFrame, crossR ≤ z ∧ z ≤ crossT := by
  decide

/-- Among any three worlds of the crossing frame, two are comparable. -/
theorem cross_three (a b c : Feasible crossFrame) :
    a ≤ b ∨ b ≤ a ∨ a ≤ c ∨ c ≤ a ∨ b ≤ c ∨ c ≤ b := by
  revert a b c
  decide

/-- The crossing frame is `Budgeted 2`: its antichains have at most two worlds. -/
theorem budgeted_cross : Budgeted 2 (Feasible crossFrame) := by
  refine budgeted_of_width fun s anti => not_lt.mp fun big => ?_
  obtain ⟨a, ha, b, hb, c, hc, ab, ac, bc⟩ := Finset.two_lt_card.mp big
  have ha' := Finset.mem_coe.mpr ha
  have hb' := Finset.mem_coe.mpr hb
  have hc' := Finset.mem_coe.mpr hc
  rcases cross_three a b c with h | h | h | h | h | h
  · exact anti ha' hb' ab h
  · exact anti hb' ha' (Ne.symm ab) h
  · exact anti ha' hc' ac h
  · exact anti hc' ha' (Ne.symm ac) h
  · exact anti hb' hc' bc h
  · exact anti hc' hb' (Ne.symm bc) h

/-- The covers, separations and missing middle that the crossing argument uses: no world lies
above `a` and `b` and below `c` and `d`. -/
theorem cross_shape :
    crossR ⋖ crossA ∧ crossR ⋖ crossB ∧ crossA ⋖ crossA' ∧ crossA ⋖ crossD ∧
      crossB ⋖ crossB' ∧ crossB ⋖ crossC ∧ crossA' ≠ crossD ∧ crossB' ≠ crossC ∧
      ¬crossB ≤ crossA' ∧ ¬crossA ≤ crossB' ∧
      ∀ v : Feasible crossFrame, crossA ≤ v → crossB ≤ v → v ≤ crossC → v ≤ crossD → False := by
  decide

/-- The crossing frame is not a p-morphic image of any join-semilattice with two directions
and no infinite ascent. Over `r` the two directions reach `a` and `b`. From the last world over
`a`, the step toward `b` cannot reach `a'`, so it reaches `d`; symmetrically the step toward
`a` from the last world over `b` reaches `c`. Crossing then puts a world above `a` and `b` and
below `c` and `d`, and there is none. -/
theorem not_isImage_cross {G : Type u} [SemilatticeSup G] [WellFoundedGT G]
    (D : Directions 2 G) : ¬IsImage G (Feasible crossFrame) := by
  rintro ⟨f, lifts, onto⟩
  obtain ⟨rA, rB, aA', aD, bB', bC, A'D, B'C, nBA', nAB', missing⟩ := cross_shape
  have fin2 : ∀ a b c : Fin 2, a ≠ b → a ≠ c → b = c := by decide
  obtain ⟨x, fx⟩ := onto crossR
  obtain ⟨s, -, fs, top⟩ := exists_summit f lifts x (le_of_eq fx)
  obtain ⟨d, fd⟩ := exists_exit D f lifts fs top rA
  obtain ⟨d', fd'⟩ := exists_exit D f lifts fs top rB
  obtain ⟨s₁, h₁, fs₁, top₁⟩ := exists_summit f lifts (D.step s d) (le_of_eq fd)
  obtain ⟨s₂, h₂, fs₂, top₂⟩ := exists_summit f lifts (D.step s d') (le_of_eq fd')
  obtain ⟨e, fe⟩ := exists_exit D f lifts fs₁ top₁ aA'
  obtain ⟨e', fe'⟩ := exists_exit D f lifts fs₁ top₁ aD
  obtain ⟨g, fg⟩ := exists_exit D f lifts fs₂ top₂ bB'
  obtain ⟨g', fg'⟩ := exists_exit D f lifts fs₂ top₂ bC
  have ss₁ : s ≤ s₁ := le_trans (D.le_step s d) h₁
  have ss₂ : s ≤ s₂ := le_trans (D.le_step s d') h₂
  have ed' : e ≠ d' := fun same => nBA' (calc
    crossB = f (D.step s d') := fd'.symm
    _ ≤ f (D.step s₁ d') := f.monotone (D.mono ss₁ d')
    _ = crossA' := by rw [← same, fe])
  have ee' : e ≠ e' := fun same => A'D (by rw [← fe, ← fe', same])
  have gd : g ≠ d := fun same => nAB' (calc
    crossA = f (D.step s d) := fd.symm
    _ ≤ f (D.step s₂ d) := f.monotone (D.mono ss₂ d)
    _ = crossB' := by rw [← same, fg])
  have gg' : g ≠ g' := fun same => B'C (by rw [← fg, ← fg', same])
  obtain ⟨v, above_a, above_b, below_d, below_c⟩ := crossing D f h₁ h₂
  rw [fd] at above_a
  rw [fd'] at above_b
  rw [← fin2 e e' d' ee' ed', fe'] at below_d
  rw [← fin2 g g' d gg' gd, fg'] at below_c
  exact missing v above_a above_b below_c below_d

/-- The crossing frame is not a p-morphic image of any cone of the cut frame of a finite poset
covered by two chains. -/
theorem not_isImage_cone_cross {E : Type u} [PartialOrder E] [Finite E] {chain : E → Fin 2}
    (cover : ChainCover chain) (X : LowerSet E) : ¬IsImage (Set.Ici X) (Feasible crossFrame) :=
  not_isImage_cross ((historyDirections cover).restrict (isUpperSet_Ici X))

/-- `Budgeted 2` with a least and a greatest world does not make a finite frame an image of the
cut frame of a finite poset covered by two chains: the crossing frame is a counterexample. -/
theorem budgeted_two_not_sufficient :
    (∀ z : Feasible crossFrame, crossR ≤ z ∧ z ≤ crossT) ∧ Budgeted 2 (Feasible crossFrame) ∧
      ∀ {E : Type u} [PartialOrder E] [Finite E] {chain : E → Fin 2}, ChainCover chain →
        ¬IsImage (LowerSet E) (Feasible crossFrame) :=
  ⟨cross_bounded, budgeted_cross, fun cover => not_isImage_cross (historyDirections cover)⟩

end Cross

end Minerva.Experiments.CutLogic

/-- info: 'Minerva.Experiments.CutLogic.exists_summit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.exists_summit

/-- info: 'Minerva.Experiments.CutLogic.exists_exit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.exists_exit

/-- info: 'Minerva.Experiments.CutLogic.budget_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.budget_aux

/-- info: 'Minerva.Experiments.CutLogic.budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.budget

/-- info: 'Minerva.Experiments.CutLogic.covers_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.covers_le

/-- info: 'Minerva.Experiments.CutLogic.two_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.two_level

/-- info: 'Minerva.Experiments.CutLogic.budgeted_of_isImage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.budgeted_of_isImage

/-- info: 'Minerva.Experiments.CutLogic.antichain_exits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.antichain_exits

/-- info: 'Minerva.Experiments.CutLogic.budgeted_of_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.budgeted_of_width

/-- info: 'Minerva.Experiments.CutLogic.crossing' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.crossing

/-- info: 'Minerva.Experiments.CutLogic.budgeted_of_isImage_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.budgeted_of_isImage_cone

/-- info: 'Minerva.Experiments.CutLogic.q2_top_and_two_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.q2_top_and_two_covers

/-- info: 'Minerva.Experiments.CutLogic.q2_climb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.q2_climb

/-- info: 'Minerva.Experiments.CutLogic.not_budgeted_q2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.not_budgeted_q2

/-- info: 'Minerva.Experiments.CutLogic.not_isImage_cone_q2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.not_isImage_cone_q2

/-- info: 'Minerva.Experiments.CutLogic.cross_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.cross_bounded

/-- info: 'Minerva.Experiments.CutLogic.cross_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.cross_three

/-- info: 'Minerva.Experiments.CutLogic.budgeted_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.budgeted_cross

/-- info: 'Minerva.Experiments.CutLogic.cross_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.cross_shape

/-- info: 'Minerva.Experiments.CutLogic.not_isImage_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.not_isImage_cross

/-- info: 'Minerva.Experiments.CutLogic.not_isImage_cone_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.not_isImage_cone_cross

/-- info: 'Minerva.Experiments.CutLogic.budgeted_two_not_sufficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.budgeted_two_not_sufficient
