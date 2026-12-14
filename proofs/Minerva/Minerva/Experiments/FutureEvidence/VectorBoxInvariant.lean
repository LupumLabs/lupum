import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Logic.Relation
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Lattice

/-!
# Box exactness for width-two sources in every dimension

The model is the source with `d` counters: markings are `Vec d = Fin d → Nat`
with the pointwise order, join and meet. An edge `e : v → w` moves `(v, x)` to
`(w, x - a + b)` exactly when `a ≤ x`. A marking wins when some finite enabled path
reaches a marking that covers an actual seed of its control. `Deriv`, `Hit` and the
closed families (`Closed`: start, transfer and join) have the shape of the two-counter
kernel.

This file proves the theorem (report lines 120-208) on a source that is already
normalized. `NormW2At S v` says that the winning set at `v` is empty, everything, or
`Set.Ici p ∪ Set.Ici q` with `p ⊓ q = 0`. Under this promise on the graph-forward cone
of `r`, a box hit from `(r, z)` is a win (`win_iff_hit_of_normW2`, for `2 ≤ d`).

The invariant is semantic. `pairSet S i j v` is the set of markings whose `i` and `j`
coordinates no winning marking at `v` has; it uses no choice of generators. An enabled
edge maps it into the pair set of the target on the same coordinates, with no promise
(`pairSet_step`). The promise makes each pair set a box, an empty set or everything,
hence max-closed (`maxClosed_pairSet`), and it puts each losing marking in one pair set
(`lose_iff_exists_pairSet`). So each losing query has one closed family of losing sets
(`closed_pairFamily`), and `win_of_hit_of_closed` concludes.

Exactness is per query, not per control: the losing set at a control need not be
max-closed, and different queries can use different coordinate pairs. The result is
about Boolean seed hits only; it does not say that the reachable cover is directed or
that box closure computes it. The promise is width two on the whole cone. The two
promises, width two and max-closed losing sets, are never mixed per control without a
direction rule (see `win_iff_hit_of_compatible`): the examples give a false hit when the root is max-closed and the target is width two.

Normalization by coordinate minima, the activation, the chart checker, the path bound
and a producer are not part of this file.
-/

namespace Minerva.Experiments.FutureEvidence.VectorBoxInvariant

/-- Markings with `d` counters, with the pointwise order. -/
abbrev Vec (d : Nat) := Fin d → Nat

/-- An edge with guard-consume vector `a` and produce vector `b`. -/
structure Edge (n d : Nat) where
  src : Fin n
  dst : Fin n
  a : Vec d
  b : Vec d

/-- A finite source with `d` counters. Edge identities stay in list order. -/
structure Source (d : Nat) where
  n : Nat
  edges : List (Edge n d)
  seeds : Fin n → List (Vec d)

variable {d : Nat} (S : Source d)

/-- One enabled edge activation. -/
def Step (c c' : Fin S.n × Vec d) : Prop :=
  ∃ e ∈ S.edges, e.src = c.1 ∧ e.a ≤ c.2 ∧ c' = (e.dst, c.2 - e.a + e.b)

/-- The marking covers an actual seed of its control. -/
def Covers (v : Fin S.n) (x : Vec d) : Prop :=
  ∃ s ∈ S.seeds v, s ≤ x

/-- Some finite enabled path reaches a covering marking. -/
def Win (v : Fin S.n) (x : Vec d) : Prop :=
  ∃ c, Relation.ReflTransGen (Step S) (v, x) c ∧ Covers S c.1 c.2

def WinSet (v : Fin S.n) : Set (Vec d) := {x | Win S v x}

def Lose (v : Fin S.n) : Set (Vec d) := {x | ¬ Win S v x}

/-- The edge graph, without guards. -/
def EdgeRel (v w : Fin S.n) : Prop := ∃ e ∈ S.edges, e.src = v ∧ e.dst = w

def Reach (r v : Fin S.n) : Prop := Relation.ReflTransGen (EdgeRel S) r v

def MaxClosed (T : Set (Vec d)) : Prop := ∀ x ∈ T, ∀ y ∈ T, x ⊔ y ∈ T

/-- Normalized width two: no generator, the zero generator, or two generators with
disjoint supports. -/
def NormW2At (v : Fin S.n) : Prop :=
  WinSet S v = ∅ ∨ WinSet S v = Set.univ ∨
    ∃ p q, WinSet S v = Set.Ici p ∪ Set.Ici q ∧ p ⊓ q = 0

/-! ## Monotonicity -/

variable {S}

/-- A larger marking enables the same edge and stays larger after it. -/
theorem step_lift {c c' : Fin S.n × Vec d} (h : Step S c c') {x : Vec d} (le : c.2 ≤ x) :
    ∃ y, Step S (c.1, x) (c'.1, y) ∧ c'.2 ≤ y := by
  obtain ⟨e, mem, src, guard, rfl⟩ := h
  refine ⟨x - e.a + e.b, ⟨e, mem, src, le_trans guard le, rfl⟩, fun k => ?_⟩
  have h1 : c.2 k ≤ x k := le k
  have h2 : e.a k ≤ c.2 k := guard k
  change (c.2 - e.a + e.b) k ≤ (x - e.a + e.b) k
  simp only [Pi.add_apply, Pi.sub_apply]
  omega

theorem path_lift {c c' : Fin S.n × Vec d} (h : Relation.ReflTransGen (Step S) c c')
    {x : Vec d} (le : c.2 ≤ x) :
    ∃ y, Relation.ReflTransGen (Step S) (c.1, x) (c'.1, y) ∧ c'.2 ≤ y := by
  induction h with
  | refl => exact ⟨x, .refl, le⟩
  | tail _ step ih =>
    obtain ⟨y, path, below⟩ := ih
    obtain ⟨y', step', below'⟩ := step_lift step below
    exact ⟨y', path.tail step', below'⟩

theorem win_mono {v : Fin S.n} {x y : Vec d} (h : Win S v x) (le : x ≤ y) : Win S v y := by
  obtain ⟨c, path, s, mem, below⟩ := h
  obtain ⟨y', path', above⟩ := path_lift path (x := y) le
  exact ⟨(c.1, y'), path', s, mem, le_trans below above⟩

theorem win_of_covers {v : Fin S.n} {x : Vec d} (h : Covers S v x) : Win S v x :=
  ⟨(v, x), .refl, h⟩

theorem win_of_step {c c' : Fin S.n × Vec d} (h : Step S c c') (w : Win S c'.1 c'.2) :
    Win S c.1 c.2 := by
  obtain ⟨f, path, cover⟩ := w
  exact ⟨f, Relation.ReflTransGen.head h path, cover⟩

/-- A marking wins when it covers a seed or one enabled edge leads to a win. -/
theorem win_iff (v : Fin S.n) (x : Vec d) :
    Win S v x ↔ Covers S v x ∨
      ∃ e ∈ S.edges, e.src = v ∧ e.a ≤ x ∧ Win S e.dst (x - e.a + e.b) := by
  constructor
  · rintro ⟨c, path, cover⟩
    rcases path.cases_head with same | ⟨c', step, rest⟩
    · subst same
      exact Or.inl cover
    · obtain ⟨e, mem, src, guard, rfl⟩ := step
      exact Or.inr ⟨e, mem, src, guard, c, rest, cover⟩
  · rintro (cover | ⟨e, mem, src, guard, w⟩)
    · exact win_of_covers cover
    · exact win_of_step (c := (v, x)) (c' := (e.dst, x - e.a + e.b))
        ⟨e, mem, src, guard, rfl⟩ w

/-! ## The predecessor -/

/-- The least marking that enables `e` and whose successor is above `y`. -/
def pred {n : Nat} (e : Edge n d) (y : Vec d) : Vec d := e.a + (y - e.b)

/-- The predecessor preserves meets, coordinate by coordinate. -/
theorem pred_inf {n : Nat} (e : Edge n d) (s t : Vec d) :
    pred e (s ⊓ t) = pred e s ⊓ pred e t := by
  funext k
  simp only [pred, Pi.add_apply, Pi.sub_apply, Pi.inf_apply]
  omega

theorem le_pred {n : Nat} (e : Edge n d) (y : Vec d) : e.a ≤ pred e y := fun k => by
  simp only [pred, Pi.add_apply, Pi.sub_apply]
  omega

theorem le_succ_pred {n : Nat} (e : Edge n d) (y : Vec d) : y ≤ pred e y - e.a + e.b :=
  fun k => by
    simp only [pred, Pi.add_apply, Pi.sub_apply]
    omega

/-- A win after an edge gives a win at the predecessor. -/
theorem win_pred {e : Edge S.n d} (mem : e ∈ S.edges) {y : Vec d} (w : Win S e.dst y) :
    Win S e.src (pred e y) :=
  (win_iff _ _).2 (Or.inr ⟨e, mem, rfl, le_pred e y, win_mono w (le_succ_pred e y)⟩)

/-! ## Finite box derivations -/

variable (S)

/-- Finite box labels: start, enabled transfer at the label maximum, and join. -/
inductive Deriv (r : Fin S.n) (z : Vec d) : Fin S.n → Vec d → Prop
  | init : Deriv r z r z
  | transfer {v : Fin S.n} {u : Vec d} (e : Edge S.n d) :
      Deriv r z v u → e ∈ S.edges → e.src = v → e.a ≤ u →
        Deriv r z e.dst (u - e.a + e.b)
  | join {v : Fin S.n} {u u' : Vec d} :
      Deriv r z v u → Deriv r z v u' → Deriv r z v (u ⊔ u')

/-- Some derived label covers an actual seed of its control. -/
def Hit (r : Fin S.n) (z : Vec d) : Prop :=
  ∃ v u, Deriv S r z v u ∧ ∃ s ∈ S.seeds v, s ≤ u

/-- A family of label sets that contains the start and is closed under transfer and join. -/
def Closed (r : Fin S.n) (z : Vec d) (F : Fin S.n → Set (Vec d)) : Prop :=
  z ∈ F r ∧ (∀ e ∈ S.edges, ∀ u ∈ F e.src, e.a ≤ u → u - e.a + e.b ∈ F e.dst) ∧
    (∀ v, ∀ u ∈ F v, ∀ u' ∈ F v, u ⊔ u' ∈ F v)

theorem deriv_closed (r : Fin S.n) (z : Vec d) :
    Closed S r z (fun v => {u | Deriv S r z v u}) :=
  ⟨.init, fun e mem _ hu guard => .transfer e hu mem rfl guard,
    fun _ _ hu _ hu' => .join hu hu'⟩

variable {S}

theorem deriv_le_closed {r : Fin S.n} {z : Vec d} {F : Fin S.n → Set (Vec d)}
    (h : Closed S r z F) {v : Fin S.n} {u : Vec d} (d : Deriv S r z v u) : u ∈ F v := by
  induction d with
  | init => exact h.1
  | transfer e _ mem src guard ih =>
    subst src
    exact h.2.1 e mem _ ih guard
  | join _ _ ih ih' => exact h.2.2 _ _ ih _ ih'

theorem reach_of_deriv {r : Fin S.n} {z : Vec d} {v : Fin S.n} {u : Vec d}
    (d : Deriv S r z v u) : Reach S r v := by
  induction d with
  | init => exact .refl
  | transfer e _ mem src _ ih => exact ih.tail ⟨e, mem, src, rfl⟩
  | join _ _ ih _ => exact ih

/-- Completeness: a winning path is a transfer-only derivation. -/
theorem hit_of_win {r : Fin S.n} {z : Vec d} (h : Win S r z) : Hit S r z := by
  obtain ⟨c, path, cover⟩ := h
  have lift : ∀ {f}, Relation.ReflTransGen (Step S) (r, z) f → Deriv S r z f.1 f.2 := by
    intro f p
    induction p with
    | refl => exact .init
    | tail _ step ih =>
      obtain ⟨e, mem, src, guard, rfl⟩ := step
      exact .transfer e ih mem src guard
  exact ⟨c.1, c.2, lift path, cover⟩

/-- Soundness from one closed family of losing sets for each losing query. The family
may depend on the query. -/
theorem win_of_hit_of_closed {r : Fin S.n} {z : Vec d}
    (fam : ¬ Win S r z → ∃ F, Closed S r z F ∧ ∀ v, F v ⊆ Lose S v) (h : Hit S r z) :
    Win S r z := by
  by_contra lose
  obtain ⟨F, closed, sub⟩ := fam lose
  obtain ⟨v, u, der, cover⟩ := h
  exact sub v (deriv_le_closed closed der) (win_of_covers cover)

/-! ## The semantic pair sets -/

variable (S)

/-- Markings whose `i` and `j` coordinates no winning marking at `v` has. -/
def pairSet (i j : Fin d) (v : Fin S.n) : Set (Vec d) :=
  {x | ∀ y, y i = x i → y j = x j → ¬ Win S v y}

/-- The pair sets at `v` and the controls reachable from `r`. -/
def pairFamily (r : Fin S.n) (i j : Fin d) (v : Fin S.n) : Set (Vec d) :=
  {x | Reach S r v ∧ x ∈ pairSet S i j v}

variable {S}

theorem pairSet_subset_lose (i j : Fin d) (v : Fin S.n) : pairSet S i j v ⊆ Lose S v :=
  fun x hx => hx x rfl rfl

/-- An edge enabled inside a pair set maps it into the pair set of the target on the same
coordinates. No width promise is used. -/
theorem pairSet_step {e : Edge S.n d} (he : e ∈ S.edges) (i j : Fin d) {x : Vec d}
    (hx : x ∈ pairSet S i j e.src) (enabled : e.a ≤ x) :
    x - e.a + e.b ∈ pairSet S i j e.dst := by
  intro y yi yj w
  have ei : e.a i ≤ x i := enabled i
  have ej : e.a j ≤ x j := enabled j
  refine hx (pred e y) ?_ ?_ (win_pred he w)
  · change e.a i + (y i - e.b i) = x i
    rw [yi]
    simp only [Pi.add_apply, Pi.sub_apply]
    omega
  · change e.a j + (y j - e.b j) = x j
    rw [yj]
    simp only [Pi.add_apply, Pi.sub_apply]
    omega

private theorem win_iff_of_eq {v : Fin S.n} {p q : Vec d}
    (h : WinSet S v = Set.Ici p ∪ Set.Ici q) (y : Vec d) : Win S v y ↔ p ≤ y ∨ q ≤ y :=
  Set.ext_iff.mp h y

private theorem mem_pairSet_iff {v : Fin S.n} {p q : Vec d}
    (h : WinSet S v = Set.Ici p ∪ Set.Ici q) (i j : Fin d) (x : Vec d) :
    x ∈ pairSet S i j v ↔ ¬ (p i ≤ x i ∧ p j ≤ x j) ∧ ¬ (q i ≤ x i ∧ q j ≤ x j) := by
  constructor
  · intro hx
    refine ⟨fun ⟨hi, hj⟩ => hx (x ⊔ p) ?_ ?_ ((win_iff_of_eq h _).2 (Or.inl le_sup_right)),
      fun ⟨hi, hj⟩ => hx (x ⊔ q) ?_ ?_ ((win_iff_of_eq h _).2 (Or.inr le_sup_right))⟩ <;>
    · simp only [Pi.sup_apply]
      omega
  · rintro ⟨np, nq⟩ y yi yj w
    rcases (win_iff_of_eq h y).1 w with le | le
    · exact np ⟨yi ▸ le i, yj ▸ le j⟩
    · exact nq ⟨yi ▸ le i, yj ▸ le j⟩

private theorem meet_apply {p q : Vec d} (meet : p ⊓ q = 0) (i : Fin d) : min (p i) (q i) = 0 :=
  congrFun meet i

/-- Under the promise each pair set is a box, empty or everything, hence max-closed. -/
theorem maxClosed_pairSet {v : Fin S.n} (h : NormW2At S v) (i j : Fin d) :
    MaxClosed (pairSet S i j v) := by
  rcases h with empty | univ | ⟨p, q, hpq, meet⟩
  · intro _ _ _ _ y _ _ w
    have : y ∈ WinSet S v := w
    rw [empty] at this
    exact this
  · intro x hx
    have : x ∈ WinSet S v := by rw [univ]; trivial
    exact absurd this (hx x rfl rfl)
  · have mi := meet_apply meet i
    have mj := meet_apply meet j
    intro x hx y hy
    rw [mem_pairSet_iff hpq] at hx hy ⊢
    simp only [Pi.sup_apply]
    omega

/-- Under the promise each losing marking lies in one pair set. -/
theorem exists_pairSet_of_lose (hd : 2 ≤ d) {v : Fin S.n} (h : NormW2At S v) {x : Vec d}
    (lose : x ∈ Lose S v) : ∃ i j, x ∈ pairSet S i j v := by
  rcases h with empty | univ | ⟨p, q, hpq, meet⟩
  · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun y _ _ w => ?_⟩
    have : y ∈ WinSet S v := w
    rw [empty] at this
    exact this
  · have : x ∈ WinSet S v := by rw [univ]; trivial
    exact absurd this lose
  · have np : ¬ p ≤ x := fun le => lose ((win_iff_of_eq hpq x).2 (Or.inl le))
    have nq : ¬ q ≤ x := fun le => lose ((win_iff_of_eq hpq x).2 (Or.inr le))
    rw [Pi.le_def, not_forall] at np nq
    obtain ⟨i, hi⟩ := np
    obtain ⟨j, hj⟩ := nq
    have mi := meet_apply meet i
    have mj := meet_apply meet j
    refine ⟨i, j, (mem_pairSet_iff hpq i j x).2 ⟨?_, ?_⟩⟩ <;> omega

/-- The decomposition: under the promise the losing set is the union of the pair sets. -/
theorem lose_iff_exists_pairSet (hd : 2 ≤ d) {v : Fin S.n} (h : NormW2At S v) (x : Vec d) :
    x ∈ Lose S v ↔ ∃ i j, x ∈ pairSet S i j v :=
  ⟨exists_pairSet_of_lose hd h, fun ⟨i, j, hx⟩ => pairSet_subset_lose i j v hx⟩

theorem pairFamily_subset_lose (r : Fin S.n) (i j : Fin d) (v : Fin S.n) :
    pairFamily S r i j v ⊆ Lose S v :=
  fun _ hx => pairSet_subset_lose i j v hx.2

/-- Under the promise on the cone of `r`, the pair family is successor-closed and
max-closed: it is a closed family of losing sets. -/
theorem closed_pairFamily {r : Fin S.n} (cone : ∀ v, Reach S r v → NormW2At S v)
    {i j : Fin d} {z : Vec d} (hz : z ∈ pairSet S i j r) :
    Closed S r z (pairFamily S r i j) :=
  ⟨⟨.refl, hz⟩,
    fun e mem _ ⟨reach, hu⟩ guard =>
      ⟨reach.tail ⟨e, mem, rfl, rfl⟩, pairSet_step mem i j hu guard⟩,
    fun v _ ⟨reach, hu⟩ _ ⟨_, hu'⟩ =>
      ⟨reach, maxClosed_pairSet (cone v reach) i j _ hu _ hu'⟩⟩

/-- Box exactness for normalized width-two sources, for `2 ≤ d`. Exactness is per
query, not per control: each losing query uses its own pair family. The statement is
about Boolean seed hits only. The promise is width two on the whole graph-forward
cone; it is never mixed per control with the max-closed promise without a direction rule
(see `win_iff_hit_of_compatible`). -/
theorem win_iff_hit_of_normW2 (hd : 2 ≤ d) {r : Fin S.n}
    (cone : ∀ v, Reach S r v → NormW2At S v) (z : Vec d) : Win S r z ↔ Hit S r z := by
  refine ⟨hit_of_win, win_of_hit_of_closed fun lose => ?_⟩
  obtain ⟨i, j, hz⟩ := exists_pairSet_of_lose hd (cone r .refl) lose
  exact ⟨pairFamily S r i j, closed_pairFamily cone hz, pairFamily_subset_lose r i j⟩

end Minerva.Experiments.FutureEvidence.VectorBoxInvariant

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariant.Vec' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariant.Vec

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariant.Edge' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariant.Edge

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariant.Source' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariant.Source

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariant.Step' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariant.Step

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariant.Covers' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariant.Covers

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariant.Win' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariant.Win

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariant.WinSet' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariant.WinSet

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariant.Lose' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariant.Lose

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariant.EdgeRel' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariant.EdgeRel

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariant.Reach' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariant.Reach

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariant.MaxClosed' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariant.MaxClosed

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariant.NormW2At' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariant.NormW2At

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariant.step_lift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariant.step_lift

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariant.path_lift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariant.path_lift

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariant.win_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariant.win_mono

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariant.win_of_covers' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariant.win_of_covers

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariant.win_of_step' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariant.win_of_step

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariant.win_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariant.win_iff

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariant.pred' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariant.pred

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariant.pred_inf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariant.pred_inf

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariant.le_pred' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariant.le_pred

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariant.le_succ_pred' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariant.le_succ_pred

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariant.win_pred' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariant.win_pred

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariant.Deriv' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariant.Deriv

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariant.Hit' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariant.Hit

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariant.Closed' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariant.Closed

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariant.deriv_closed' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariant.deriv_closed

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariant.deriv_le_closed' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariant.deriv_le_closed

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariant.reach_of_deriv' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariant.reach_of_deriv

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariant.hit_of_win' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariant.hit_of_win

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariant.win_of_hit_of_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariant.win_of_hit_of_closed

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariant.pairSet' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariant.pairSet

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariant.pairFamily' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariant.pairFamily

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariant.pairSet_subset_lose' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariant.pairSet_subset_lose

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariant.pairSet_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariant.pairSet_step

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariant.maxClosed_pairSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariant.maxClosed_pairSet

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariant.exists_pairSet_of_lose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariant.exists_pairSet_of_lose

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariant.lose_iff_exists_pairSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariant.lose_iff_exists_pairSet

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariant.pairFamily_subset_lose' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariant.pairFamily_subset_lose

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariant.closed_pairFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariant.closed_pairFamily

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariant.win_iff_hit_of_normW2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariant.win_iff_hit_of_normW2

/-!
# Box exactness for compatible mixed sources

 N10 (report lines 527-549; audit O39 S2). Each control has a tag. A tagged
control (W) is normalized width two; an untagged control (M) has a max-closed losing
set. No edge goes from an untagged control to a tagged control. Under this rule on the
graph-forward cone of `r`, a box hit from `(r, z)` is a win
(`win_iff_hit_of_compatible`, for `2 ≤ d`).

The family is `Reach r v` and, at a tagged control, the pair set of the root on the
coordinates `i, j`; at an untagged control, the losing set. `pairSet_step` needs no
promise, so a W to W edge keeps the pair set and a W to M edge lands in the losing set
(`pairSet_subset_lose`). An M to M edge keeps the losing set (`lose_step`). Joins use
`maxClosed_pairSet` at W and the max-closed losing set at M. The rule forbids M to W,
because a losing set is not a pair set. The false hit of `VectorBoxInvariantExamples`
has its only edges in that direction.

The rule is sufficient, not necessary (report line 543). Exactness is per query and
concerns Boolean seed hits only.
-/

namespace Minerva.Experiments.FutureEvidence.VectorBoxInvariant

variable {d : Nat} {S : Source d}

/-- An enabled edge from a losing marking arrives at a losing marking. No promise is
used. -/
theorem lose_step {e : Edge S.n d} (he : e ∈ S.edges) {x : Vec d} (hx : x ∈ Lose S e.src)
    (enabled : e.a ≤ x) : x - e.a + e.b ∈ Lose S e.dst := fun w =>
  hx (win_of_step (c := (e.src, x)) (c' := (e.dst, x - e.a + e.b))
    ⟨e, he, rfl, enabled, rfl⟩ w)

/-- Box exactness under the one-way compatibility rule, for `2 ≤ d`. Tagged controls
on the cone of `r` are normalized width two, untagged controls have max-closed losing
sets, and no edge goes from an untagged to a tagged control. Exactness is per query;
the statement is about Boolean seed hits only. -/
theorem win_iff_hit_of_compatible (hd : 2 ≤ d) {r : Fin S.n} (tag : Fin S.n → Bool)
    (w : ∀ v, Reach S r v → tag v → NormW2At S v)
    (m : ∀ v, Reach S r v → ¬ tag v → MaxClosed (Lose S v))
    (dir : ∀ e ∈ S.edges, ¬ tag e.src → ¬ tag e.dst) (z : Vec d) :
    Win S r z ↔ Hit S r z := by
  refine ⟨hit_of_win, win_of_hit_of_closed fun lose => ?_⟩
  obtain ⟨i, j, hz⟩ : ∃ i j : Fin d, tag r → z ∈ pairSet S i j r := by
    by_cases tr : tag r
    · obtain ⟨i, j, h⟩ := exists_pairSet_of_lose hd (w r .refl tr) lose
      exact ⟨i, j, fun _ => h⟩
    · exact ⟨⟨0, by omega⟩, ⟨0, by omega⟩, fun h => absurd h tr⟩
  let F : Fin S.n → Set (Vec d) := fun v =>
    {x | Reach S r v ∧ (tag v → x ∈ pairSet S i j v) ∧ x ∈ Lose S v}
  have closed : Closed S r z F := by
    refine ⟨⟨.refl, hz, lose⟩, fun e mem u ⟨reach, hu, lu⟩ guard => ?_,
      fun v u ⟨reach, hu, lu⟩ u' ⟨_, hu', lu'⟩ => ?_⟩
    · have reach' : Reach S r e.dst := reach.tail ⟨e, mem, rfl, rfl⟩
      refine ⟨reach', fun td => ?_, lose_step mem lu guard⟩
      by_cases ts : tag e.src
      · exact pairSet_step mem i j (hu ts) guard
      · exact absurd td (dir e mem ts)
    · by_cases tv : tag v
      · have p := maxClosed_pairSet (w v reach tv) i j _ (hu tv) _ (hu' tv)
        exact ⟨reach, fun _ => p, pairSet_subset_lose i j v p⟩
      · exact ⟨reach, fun h => absurd h tv, m v reach tv _ lu _ lu'⟩
  exact ⟨F, closed, fun _ _ hx => hx.2.2⟩

end Minerva.Experiments.FutureEvidence.VectorBoxInvariant

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariant.lose_step' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariant.lose_step

/-- info: 'Minerva.Experiments.FutureEvidence.VectorBoxInvariant.win_iff_hit_of_compatible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorBoxInvariant.win_iff_hit_of_compatible
