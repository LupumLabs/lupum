import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Forall2

/-! # Feasibility of occurrence cuts with adjacent upper bounds

For a fixed occurrence word of length `n`, its cuts are `Fin (n + 1)`. A request
contains an inclusive domain for each cut and a monotone, inflationary horizon
for each adjacent pair. Whole-word callers use `r.anchored.solve` to intersect
both endpoint pins before solving.
A forward pass computes exact reachable intervals. A backward pass through the
saved upper endpoints returns the componentwise greatest joint tuple.

For a request with `r` edges, the pass saves at most `r` upper endpoints
and queries at most one supplied horizon per edge. Reconstruction takes one
minimum per preceding cut and reverses the list once. The costs of producing
domains and evaluating horizons are additional. The finite reference constructors
`Domain.pullback` and `Horizon.ofThreshold` enumerate up to `n + 1` source
positions per query, and `prefixWeight` traverses the chosen prefix. The proofs
also apply to separately supplied horizons with faster certified implementations.
Word provenance and whole-word admissions are premises of the caller.
-/

namespace Minerva.Transition.PathCutFeasibility

abbrev Cut (n : Nat) := Fin (n + 1)

variable {n : Nat}

/-- Endpoints of a nonempty inclusive interval on the given occurrence word. -/
structure Interval (n : Nat) where
  lower : Cut n
  upper : Cut n
  ordered : lower ≤ upper
  deriving DecidableEq

def Interval.Contains (i : Interval n) (x : Cut n) : Prop := i.lower ≤ x ∧ x ≤ i.upper

/-- `none` represents an empty unary domain, even on an empty word. -/
abbrev Domain (n : Nat) := Option (Interval n)

namespace Domain

def Contains (d : Domain n) (x : Cut n) : Prop :=
  match d with
  | none => False
  | some i => i.Contains x

instance (d : Domain n) (x : Cut n) : Decidable (Contains d x) := by
  cases d <;> simp only [Contains, Interval.Contains] <;> infer_instance

def between (lower upper : Cut n) : Domain n :=
  if h : lower ≤ upper then some ⟨lower, upper, h⟩ else none

def pin (x : Cut n) : Domain n := some ⟨x, x, le_rfl⟩

def full (n : Nat) : Domain n := some ⟨0, Fin.last n, Fin.le_last _⟩

def inter (left right : Domain n) : Domain n :=
  match left, right with
  | some a, some b => between (max a.lower b.lower) (min a.upper b.upper)
  | _, _ => none

theorem contains_between {a b x : Cut n} :
    Contains (between a b) x ↔ a ≤ x ∧ x ≤ b := by
  unfold between
  split
  · rfl
  · rename_i outside
    exact ⟨False.elim, fun h => (outside (h.1.trans h.2)).elim⟩

theorem contains_pin {a x : Cut n} : Contains (pin a) x ↔ x = a :=
  ⟨fun h => le_antisymm h.2 h.1, fun e => e ▸ ⟨le_rfl, le_rfl⟩⟩

theorem contains_inter {a b : Domain n} {x : Cut n} :
    Contains (inter a b) x ↔ Contains a x ∧ Contains b x := by
  cases a with
  | none => simp [inter, Contains]
  | some i =>
    cases b with
    | none => simp [inter, Contains]
    | some j =>
      change Contains (between _ _) x ↔ i.Contains x ∧ j.Contains x
      rw [contains_between, max_le_iff, le_min_iff]
      exact and_and_and_comm ..

theorem contains_between_points {d : Domain n} {x y z : Cut n}
    (hx : Contains d x) (hz : Contains d z) (xy : x ≤ y) (yz : y ≤ z) : Contains d y := by
  cases d with
  | none => exact hx
  | some i => exact ⟨hx.1.trans xy, yz.trans hz.2⟩

private theorem to_interval {d : Domain n} {x : Cut n} (h : Contains d x) :
    ∃ i, d = some i ∧ i.Contains x := by
  cases d with
  | none => exact False.elim h
  | some i => exact ⟨i, rfl, h⟩

private def candidates {m : Nat} (p : Cut n →o Cut m) (d : Domain m) : Finset (Cut n) :=
  Finset.univ.filter fun x => Contains d (p x)

private theorem mem_candidates {m : Nat} {p : Cut n →o Cut m} {d : Domain m} {x : Cut n} :
    x ∈ candidates p d ↔ Contains d (p x) := by
  simp [candidates]

/-- Pull a stage interval or pin back along the actual monotone map of
occurrence boundaries. An unvisited stage interval gives the empty domain. -/
def pullback {m : Nat} (p : Cut n →o Cut m) (d : Domain m) : Domain n :=
  let s := candidates p d
  if present : s.Nonempty then some ⟨s.min' present, s.max' present, s.min'_le_max' present⟩
  else none

theorem contains_pullback {m : Nat} {p : Cut n →o Cut m} {d : Domain m} {x : Cut n} :
    Contains (pullback p d) x ↔ Contains d (p x) := by
  unfold pullback
  dsimp only
  split <;> rename_i present
  · let s := candidates p d
    change (s.min' present ≤ x ∧ x ≤ s.max' present) ↔ _
    constructor
    · rintro ⟨lo, hi⟩
      have hmin := mem_candidates.mp (s.min'_mem present)
      have hmax := mem_candidates.mp (s.max'_mem present)
      exact contains_between_points hmin hmax (p.monotone lo) (p.monotone hi)
    · intro hx
      have mem := mem_candidates.mpr hx
      exact ⟨s.min'_le _ mem, s.le_max' _ mem⟩
  · exact ⟨False.elim, fun hx => (present ⟨x, mem_candidates.mpr hx⟩).elim⟩

theorem exact_fibre {m : Nat} {p : Cut n →o Cut m} {target : Cut m} {x : Cut n} :
    Contains (pullback p (pin target)) x ↔ p x = target :=
  contains_pullback.trans contains_pin

end Domain

/-- From cut `x`, every cut between `x` and `limit x` is available. -/
structure Horizon (n : Nat) where
  limit : Cut n → Cut n
  monotone : Monotone limit
  inflationary : ∀ x, x ≤ limit x

namespace Horizon

def Allows (h : Horizon n) (x y : Cut n) : Prop := x ≤ y ∧ y ≤ h.limit x

instance (h : Horizon n) (x y : Cut n) : Decidable (h.Allows x y) := by
  unfold Allows
  infer_instance

def unbounded (n : Nat) : Horizon n :=
  ⟨fun _ => Fin.last n, monotone_const, Fin.le_last⟩

/-- Forward propagation from a nonempty interval, including intersection with
the next requested unary domain. -/
def advance (h : Horizon n) (i : Interval n) (d : Domain n) : Domain n :=
  Domain.inter (some ⟨i.lower, h.limit i.upper, i.ordered.trans (h.inflationary _)⟩) d

theorem contains_advance {h : Horizon n} {i : Interval n} {d : Domain n} {y : Cut n} :
    Domain.Contains (h.advance i d) y ↔
      (i.lower ≤ y ∧ y ≤ h.limit i.upper) ∧ Domain.Contains d y :=
  Domain.contains_inter

/-- The greatest possible predecessor of a supported endpoint. -/
theorem predecessor {h : Horizon n} {i : Interval n} {y : Cut n}
    (lo : i.lower ≤ y) (hi : y ≤ h.limit i.upper) :
    i.Contains (min y i.upper) ∧ h.Allows (min y i.upper) y := by
  refine ⟨⟨le_min lo i.ordered, min_le_right ..⟩, min_le_left .., ?_⟩
  rcases le_total y i.upper with hy | hy
  · rw [min_eq_left hy]
    exact h.inflationary y
  · rwa [min_eq_right hy]

theorem advance_exact {h : Horizon n} {i : Interval n} {d : Domain n} {y : Cut n} :
    Domain.Contains (h.advance i d) y ↔
      Domain.Contains d y ∧ ∃ x, i.Contains x ∧ h.Allows x y := by
  rw [contains_advance]
  constructor
  · rintro ⟨⟨lo, hi⟩, mem⟩
    exact ⟨mem, _, predecessor lo hi⟩
  · rintro ⟨mem, x, ⟨lo, hi⟩, xy, cost⟩
    exact ⟨⟨lo.trans xy, cost.trans (h.monotone hi)⟩, mem⟩

section Threshold

variable {α : Type*} [Preorder α] [DecidableLE α]

private def below (measure : Cut n →o α) (bound : α) : Finset (Cut n) :=
  Finset.univ.filter fun i => measure i ≤ bound

private theorem mem_below {measure : Cut n →o α} {bound : α} {x : Cut n} :
    x ∈ below measure bound ↔ measure x ≤ bound := by simp [below]

private def lastBelow (measure bound : Cut n →o α) (self : ∀ x, measure x ≤ bound x)
    (x : Cut n) : Cut n :=
  (below measure (bound x)).max' ⟨x, mem_below.mpr (self x)⟩

private theorem le_lastBelow {measure bound : Cut n →o α} {self : ∀ x, measure x ≤ bound x}
    {x y : Cut n} : y ≤ lastBelow measure bound self x ↔ measure y ≤ bound x := by
  let s := below measure (bound x)
  have nonempty : s.Nonempty := ⟨x, mem_below.mpr (self x)⟩
  exact ⟨fun h => (measure.monotone h).trans (mem_below.mp (s.max'_mem nonempty)),
    fun h => s.le_max' y (mem_below.mpr h)⟩

/-- A nondecreasing measurement and a nondecreasing ceiling on the next cut.
The self bound certifies that an empty leg fits. -/
def ofThreshold (measure bound : Cut n →o α) (self : ∀ x, measure x ≤ bound x) : Horizon n where
  limit := lastBelow measure bound self
  monotone := fun {_ _} h => le_lastBelow.mpr ((le_lastBelow.mp le_rfl).trans (bound.monotone h))
  inflationary := fun x => le_lastBelow.mpr (self x)

theorem allows_ofThreshold {measure bound : Cut n →o α} {self : ∀ x, measure x ≤ bound x}
    {x y : Cut n} :
    (ofThreshold measure bound self).Allows x y ↔ x ≤ y ∧ measure y ≤ bound x :=
  and_congr_right fun _ => le_lastBelow (self := self)

end Threshold

/-- A segment uses the difference of two prefix weights. Several budgets may
use different measurements on the same word. -/
def budget (weight : Cut n →o Nat) (cap : Nat) : Horizon n :=
  ofThreshold weight ⟨fun x => cap + weight x, fun _ _ h => Nat.add_le_add_left (weight.monotone h) _⟩
    fun x => Nat.le_add_left (weight x) cap

theorem allows_budget {weight : Cut n →o Nat} {cap : Nat} {x y : Cut n} :
    (budget weight cap).Allows x y ↔ x ≤ y ∧ weight y - weight x ≤ cap := by
  rw [budget, allows_ofThreshold]
  exact and_congr_right fun _ => Nat.sub_le_iff_le_add.symm

def both (left right : Horizon n) : Horizon n where
  limit := fun x => min (left.limit x) (right.limit x)
  monotone := fun _ _ h => min_le_min (left.monotone h) (right.monotone h)
  inflationary := fun x => le_min (left.inflationary x) (right.inflationary x)

theorem allows_both {a b : Horizon n} {x y : Cut n} :
    (a.both b).Allows x y ↔ a.Allows x y ∧ b.Allows x y := by
  change x ≤ y ∧ y ≤ min _ _ ↔ (x ≤ y ∧ _) ∧ (x ≤ y ∧ _)
  rw [le_min_iff]
  exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.1, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2.2⟩⟩

/-- Conjoin finitely many per-leg resource budgets, including the empty family. -/
def budgets : List ((Cut n →o Nat) × Nat) → Horizon n
  | [] => unbounded n
  | (weight, cap) :: rest => (budget weight cap).both (budgets rest)

theorem allows_budgets (limits : List ((Cut n →o Nat) × Nat)) (x y : Cut n) :
    (budgets limits).Allows x y ↔
      x ≤ y ∧ ∀ b ∈ limits, b.1 y - b.1 x ≤ b.2 := by
  induction limits with
  | nil => simp [budgets, Allows, unbounded, Fin.le_last]
  | cons head tail ih =>
    obtain ⟨weight, cap⟩ := head
    rw [budgets, allows_both, allows_budget, ih, List.forall_mem_cons]
    exact ⟨fun ⟨⟨xy, first⟩, _, rest⟩ => ⟨xy, first, rest⟩,
      fun ⟨xy, first, rest⟩ => ⟨⟨xy, first⟩, xy, rest⟩⟩

/-- Pull the stage edge back through its actual cut map. Source order remains
explicit even when the map erases some occurrences. -/
def pullback {m : Nat} (p : Cut n →o Cut m) (edge : Horizon m) : Horizon n :=
  ofThreshold p ⟨fun x => edge.limit (p x), edge.monotone.comp p.monotone⟩
    fun x => edge.inflationary (p x)

theorem allows_pullback {m : Nat} {p : Cut n →o Cut m} {edge : Horizon m} {x y : Cut n} :
    (pullback p edge).Allows x y ↔ x ≤ y ∧ edge.Allows (p x) (p y) := by
  rw [pullback, allows_ofThreshold]
  exact ⟨fun h => ⟨h.1, p.monotone h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

end Horizon

/-- Cumulative cost on the actual prefix of an occurrence word. The same
construction applies to a list of separately supplied per-occurrence weights. -/
def prefixWeight {α : Type*} (word : List α) (weight : α → Nat) : Cut word.length →o Nat where
  toFun i := ((word.take i.val).map weight).sum
  monotone' := by
    intro i j hij
    obtain ⟨suffix, h⟩ := List.take_prefix_take_left (l := word) (Fin.val_le_of_le hij)
    change _ ≤ ((word.take j.val).map weight).sum
    rw [← h, List.map_append, List.sum_append_nat]
    exact Nat.le_add_right _ _

/-- The occurrence-width prefix map has bounded source and image coordinates.
The argument `width` may return zero for an erased occurrence. -/
def prefixMap {α : Type*} (word : List α) (width : α → Nat) :
    Cut word.length →o Cut (word.map width).sum where
  toFun i := ⟨prefixWeight word width i, Nat.lt_succ_of_le (by
    have h := (prefixWeight word width).monotone (Fin.le_last i)
    change ((word.take i.val).map width).sum ≤ (word.map width).sum
    change ((word.take i.val).map width).sum ≤ ((word.take word.length).map width).sum at h
    rwa [List.take_length] at h)⟩
  monotone' := fun _ _ h => (prefixWeight word width).monotone h

theorem prefixMap_zero {α : Type*} (word : List α) (width : α → Nat) :
    prefixMap word width 0 = 0 := Fin.ext (by simp [prefixMap, prefixWeight])

theorem prefixMap_last {α : Type*} (word : List α) (width : α → Nat) :
    prefixMap word width (Fin.last word.length) = Fin.last (word.map width).sum :=
  Fin.ext (by
    change ((word.take word.length).map width).sum = (word.map width).sum
    rw [List.take_length])

/-- A request with one or more cut variables. Each `next` extends the prefix
by one edge constraint and one unary domain. -/
inductive Request (n : Nat) where
  | first (domain : Domain n)
  | next (pref : Request n) (edge : Horizon n) (domain : Domain n)

namespace Request

/-- Direct semantics, independent of the solver. `earlier` lists the exact
preceding occurrence coordinates, nearest predecessor first. -/
inductive ValidThrough : Request n → Cut n → List (Cut n) → Prop where
  | first {d : Domain n} {x : Cut n} (mem : Domain.Contains d x) :
      ValidThrough (.first d) x []
  | next {pref : Request n} {x y : Cut n} {earlier : List (Cut n)}
      {edge : Horizon n} {d : Domain n} (prior : ValidThrough pref x earlier)
      (pair : edge.Allows x y) (mem : Domain.Contains d y) :
      ValidThrough (.next pref edge d) y (x :: earlier)

/-- Public tuples list the coordinate of every cut variable in source order.
`Valid` checks only the supplied domains and horizons; a tuple need not reach
either end of the word. Callers that need both word endpoints use
`r.anchored.Valid`. -/
def Valid (r : Request n) (cuts : List (Cut n)) : Prop :=
  ∃ y earlier, r.ValidThrough y earlier ∧ cuts = (y :: earlier).reverse

structure Frontier (n : Nat) where
  range : Interval n
  earlierUpper : List (Cut n)

/-- One horizon evaluation per reached edge and one saved upper bound per
preceding domain. Rejection propagates through every remaining edge. -/
def forward : Request n → Option (Frontier n)
  | .first d => d.map fun i => ⟨i, []⟩
  | .next pref edge d => do
    let prior ← pref.forward
    let range ← edge.advance prior.range d
    pure ⟨range, prior.range.upper :: prior.earlierUpper⟩

theorem forward_next_none (r : Request n) (edge : Horizon n) (d : Domain n)
    (empty : r.forward = none) : (r.next edge d).forward = none := by
  simp [forward, empty]

/-- Walk the saved bounds from the last coordinate toward the first. -/
def predecessors : List (Cut n) → Cut n → List (Cut n)
  | [], _ => []
  | ceiling :: rest, y =>
    let x := min y ceiling
    x :: predecessors rest x

private theorem ValidThrough.forward_bounds {r : Request n} {y : Cut n} {earlier : List (Cut n)}
    (valid : r.ValidThrough y earlier) :
    ∃ f, r.forward = some f ∧ f.range.Contains y ∧
      ∀ z, y ≤ z → List.Forall₂ (· ≤ ·) earlier (predecessors f.earlierUpper z) := by
  induction valid with
  | first mem =>
    obtain ⟨i, rfl, hi⟩ := Domain.to_interval mem
    exact ⟨⟨i, []⟩, rfl, hi, fun _ _ => .nil⟩
  | @next pref x y earlier edge d prior pair mem ih =>
    obtain ⟨f, hf, hx, prior_le⟩ := ih
    obtain ⟨i, hi, hy⟩ := Domain.to_interval
      (Horizon.advance_exact.mpr ⟨mem, x, hx, pair⟩)
    refine ⟨⟨i, f.range.upper :: f.earlierUpper⟩, by simp [forward, hf, hi], hy, ?_⟩
    intro z hyz
    have hpre : x ≤ min z f.range.upper := le_min (pair.1.trans hyz) hx.2
    exact .cons hpre (prior_le _ hpre)

theorem reconstruct {r : Request n} {f : Frontier n} (found : r.forward = some f)
    {y : Cut n} (hy : f.range.Contains y) :
    r.ValidThrough y (predecessors f.earlierUpper y) := by
  induction r generalizing f y with
  | first d =>
    obtain ⟨i, hd, rfl⟩ := Option.map_eq_some_iff.mp found
    exact .first (hd ▸ hy)
  | next pref edge d ih =>
    cases hp : pref.forward with
    | none => simp [forward, hp] at found
    | some prior =>
      cases ha : edge.advance prior.range d with
      | none => simp [forward, hp, ha] at found
      | some i =>
        obtain rfl : (⟨i, prior.range.upper :: prior.earlierUpper⟩ : Frontier n) = f := by
          simpa [forward, hp, ha] using found
        have hadv : Domain.Contains (edge.advance prior.range d) y := ha ▸ hy
        obtain ⟨⟨lo, hi⟩, mem⟩ := Horizon.contains_advance.mp hadv
        obtain ⟨hx, pair⟩ := Horizon.predecessor lo hi
        exact .next (ih hp hx) pair mem

/-- Every prefix has exactly its computed interval of reachable end coordinates. -/
theorem forward_exact (r : Request n) (y : Cut n) :
    (∃ earlier, r.ValidThrough y earlier) ↔
      ∃ f, r.forward = some f ∧ f.range.Contains y := by
  constructor
  · rintro ⟨_, h⟩
    obtain ⟨f, hf, hy, _⟩ := h.forward_bounds
    exact ⟨f, hf, hy⟩
  · rintro ⟨_, found, mem⟩
    exact ⟨_, reconstruct found mem⟩

/-- Solve the supplied domains and horizons. Use `r.anchored.solve` when the
tuple must include both endpoints of the complete word. -/
def solve (r : Request n) : Option (List (Cut n)) :=
  r.forward.map fun f =>
    (f.range.upper :: predecessors f.earlierUpper f.range.upper).reverse

/-- A successful solve returns a valid tuple dominating every valid tuple
coordinate by coordinate. -/
theorem solve_greatest {r : Request n} {cuts : List (Cut n)} (solved : r.solve = some cuts) :
    r.Valid cuts ∧ ∀ other, r.Valid other → List.Forall₂ (· ≤ ·) other cuts := by
  obtain ⟨f, found, rfl⟩ := Option.map_eq_some_iff.mp solved
  constructor
  · exact ⟨_, _, reconstruct found ⟨f.range.ordered, le_rfl⟩, rfl⟩
  · rintro _ ⟨y, earlier, h, rfl⟩
    obtain ⟨g, hg, hy, prior_le⟩ := h.forward_bounds
    obtain rfl : g = f := Option.some.inj (hg.symm.trans found)
    exact List.forall₂_reverse_iff.mpr (.cons hy.2 (prior_le _ hy.2))

theorem solve_none_iff (r : Request n) : r.solve = none ↔ ¬ ∃ cuts, r.Valid cuts := by
  constructor
  · rintro empty ⟨_, _, _, valid, rfl⟩
    obtain ⟨f, hf, _, _⟩ := valid.forward_bounds
    simp [solve, hf] at empty
  · intro absent
    cases hs : r.solve with
    | none => rfl
    | some cuts => exact False.elim (absent ⟨cuts, (solve_greatest hs).1⟩)

def restrictFirst (r : Request n) (restriction : Domain n) : Request n :=
  match r with
  | .first d => .first (Domain.inter d restriction)
  | .next pref edge d => .next (pref.restrictFirst restriction) edge d

def restrictLast (r : Request n) (restriction : Domain n) : Request n :=
  match r with
  | .first d => .first (Domain.inter d restriction)
  | .next pref edge d => .next pref edge (Domain.inter d restriction)

/-- Both pins apply to the same variable at degree zero. -/
def anchored (r : Request n) : Request n :=
  (r.restrictFirst (Domain.pin 0)).restrictLast (Domain.pin (Fin.last n))

private theorem through_restrictFirst {r : Request n} {d : Domain n} {y : Cut n}
    {earlier : List (Cut n)} :
    (r.restrictFirst d).ValidThrough y earlier ↔
      r.ValidThrough y earlier ∧ ∃ a, (y :: earlier).getLast? = some a ∧ Domain.Contains d a := by
  induction r generalizing y earlier with
  | first orig =>
    constructor
    · rintro ⟨mem⟩
      obtain ⟨hx, hd⟩ := Domain.contains_inter.mp mem
      exact ⟨.first hx, _, rfl, hd⟩
    · rintro ⟨⟨hx⟩, a, he, hd⟩
      cases he
      exact .first (Domain.contains_inter.mpr ⟨hx, hd⟩)
  | next pref edge orig ih =>
    constructor
    · intro valid
      cases valid with
      | next prior pair mem =>
        obtain ⟨hp, first⟩ := ih.mp prior
        exact ⟨.next hp pair mem, by simpa only [List.getLast?_cons_cons] using first⟩
    · rintro ⟨valid, first⟩
      cases valid with
      | next prior pair mem =>
        exact .next (ih.mpr ⟨prior, by simpa only [List.getLast?_cons_cons] using first⟩) pair mem

private theorem through_restrictLast {r : Request n} {d : Domain n} {y : Cut n}
    {earlier : List (Cut n)} :
    (r.restrictLast d).ValidThrough y earlier ↔ r.ValidThrough y earlier ∧ Domain.Contains d y := by
  cases r with
  | first orig =>
    constructor
    · rintro ⟨mem⟩
      obtain ⟨hx, hd⟩ := Domain.contains_inter.mp mem
      exact ⟨.first hx, hd⟩
    · rintro ⟨⟨hx⟩, hd⟩
      exact .first (Domain.contains_inter.mpr ⟨hx, hd⟩)
  | next pref edge orig =>
    constructor
    · intro valid
      cases valid with
      | next prior pair mem =>
        obtain ⟨hx, hd⟩ := Domain.contains_inter.mp mem
        exact ⟨.next prior pair hx, hd⟩
    · rintro ⟨valid, hd⟩
      cases valid with
      | next prior pair hx => exact .next prior pair (Domain.contains_inter.mpr ⟨hx, hd⟩)

theorem valid_anchored {r : Request n} {cuts : List (Cut n)} :
    r.anchored.Valid cuts ↔
      r.Valid cuts ∧ cuts.head? = some 0 ∧ cuts.getLast? = some (Fin.last n) := by
  constructor
  · rintro ⟨y, earlier, valid, rfl⟩
    obtain ⟨hfirst, hlast⟩ := through_restrictLast.mp valid
    obtain ⟨prior, a, ha, hzero⟩ := through_restrictFirst.mp hfirst
    exact ⟨⟨_, _, prior, rfl⟩, by simpa [Domain.contains_pin.mp hzero] using List.head?_reverse.trans ha,
      by simp [Domain.contains_pin.mp hlast]⟩
  · rintro ⟨⟨y, earlier, valid, rfl⟩, hfirst, hlast⟩
    refine ⟨_, _, through_restrictLast.mpr ⟨through_restrictFirst.mpr ⟨valid, 0, ?_, ?_⟩, ?_⟩, rfl⟩
    · simpa only [List.head?_reverse] using hfirst
    · exact Domain.contains_pin.mpr rfl
    · exact Domain.contains_pin.mpr (by simpa using hlast)

/-- The complete-word interface decides the anchored joint problem and
returns its greatest tuple, in source order, at the actual word length. -/
theorem solve_word_spec {α : Type*} (word : List α) (r : Request word.length) :
    match r.anchored.solve with
    | none => ¬ ∃ cuts, r.Valid cuts ∧ cuts.head? = some 0 ∧
        cuts.getLast? = some (Fin.last word.length)
    | some cuts =>
      (r.Valid cuts ∧ cuts.head? = some 0 ∧ cuts.getLast? = some (Fin.last word.length)) ∧
        ∀ other, r.Valid other → other.head? = some 0 →
          other.getLast? = some (Fin.last word.length) → List.Forall₂ (· ≤ ·) other cuts := by
  cases hs : r.anchored.solve with
  | none =>
    rintro ⟨cuts, valid⟩
    exact (solve_none_iff _).mp hs ⟨cuts, valid_anchored.mpr valid⟩
  | some cuts =>
    obtain ⟨valid, greatest⟩ := solve_greatest hs
    exact ⟨valid_anchored.mp valid,
      fun other h first last => greatest other (valid_anchored.mpr ⟨h, first, last⟩)⟩

/-- Compile every unary domain and adjacent edge of a stage request to
source occurrence coordinates. Anchoring on the source is a separate operation. -/
def pullback {m : Nat} (p : Cut n →o Cut m) : Request m → Request n
  | .first d => .first (Domain.pullback p d)
  | .next pref edge d =>
    (pullback p pref).next (Horizon.pullback p edge) (Domain.pullback p d)

private theorem through_first {d : Domain n} {y : Cut n} {earlier : List (Cut n)} :
    (first d).ValidThrough y earlier ↔ earlier = [] ∧ Domain.Contains d y := by
  constructor
  · intro h
    cases h with | first mem => exact ⟨rfl, mem⟩
  · rintro ⟨rfl, mem⟩
    exact .first mem

private theorem not_through_next_nil {r : Request n} {e : Horizon n} {d : Domain n} {y : Cut n} :
    ¬ (r.next e d).ValidThrough y [] := by intro h; cases h

private theorem through_next_cons {r : Request n} {edge : Horizon n} {d : Domain n}
    {x y : Cut n} {earlier : List (Cut n)} :
    (r.next edge d).ValidThrough y (x :: earlier) ↔
      r.ValidThrough x earlier ∧ edge.Allows x y ∧ Domain.Contains d y := by
  constructor
  · intro h
    cases h with | next prior pair mem => exact ⟨prior, pair, mem⟩
  · rintro ⟨prior, pair, mem⟩
    exact .next prior pair mem

private theorem through_pullback {m : Nat} (p : Cut n →o Cut m) (r : Request m)
    (y : Cut n) (earlier : List (Cut n)) :
    (pullback p r).ValidThrough y earlier ↔
      (y :: earlier).IsChain (· ≥ ·) ∧ r.ValidThrough (p y) (earlier.map p) := by
  induction r generalizing y earlier with
  | first d =>
    cases earlier <;> simp [pullback, through_first, Domain.contains_pullback]
  | next pref edge d ih =>
    cases earlier with
    | nil => simp [pullback, not_through_next_nil]
    | cons x xs =>
      rw [pullback, List.map_cons, through_next_cons, through_next_cons, ih,
        Horizon.allows_pullback, Domain.contains_pullback, List.isChain_cons_cons]
      exact ⟨fun ⟨⟨chain, prior⟩, ⟨xy, pair⟩, mem⟩ => ⟨⟨xy, chain⟩, prior, pair, mem⟩,
        fun ⟨⟨xy, chain⟩, prior, pair, mem⟩ => ⟨⟨chain, prior⟩, ⟨xy, pair⟩, mem⟩⟩

private theorem valid_reverse_cons {r : Request n} {y : Cut n} {earlier : List (Cut n)} :
    r.Valid (y :: earlier).reverse ↔ r.ValidThrough y earlier := by
  constructor
  · rintro ⟨z, xs, h, he⟩
    have eq : y :: earlier = z :: xs := List.reverse_inj.mp he
    cases eq
    exact h
  · exact fun h => ⟨_, _, h, rfl⟩

private theorem not_valid_nil (r : Request n) : ¬ r.Valid [] := by
  rintro ⟨_, _, _, he⟩
  simp at he

/-- A source tuple satisfies the pulled-back request exactly when it is
ordered and its coordinatewise image satisfies the entire stage request. -/
theorem valid_pullback {m : Nat} (p : Cut n →o Cut m) (r : Request m) (cuts : List (Cut n)) :
    (pullback p r).Valid cuts ↔ cuts.IsChain (· ≤ ·) ∧ r.Valid (cuts.map p) := by
  cases he : cuts.reverse with
  | nil =>
    obtain rfl : cuts = [] := by simpa using congrArg List.reverse he
    simp [not_valid_nil]
  | cons y earlier =>
    obtain rfl : cuts = (y :: earlier).reverse := by simpa using congrArg List.reverse he
    rw [valid_reverse_cons, List.isChain_reverse, List.map_reverse, List.map_cons, valid_reverse_cons]
    exact through_pullback p r y earlier

end Request

end Minerva.Transition.PathCutFeasibility

/-- info: 'Minerva.Transition.PathCutFeasibility.Domain.contains_between' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.PathCutFeasibility.Domain.contains_between

/-- info: 'Minerva.Transition.PathCutFeasibility.Domain.contains_pin' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.PathCutFeasibility.Domain.contains_pin

/-- info: 'Minerva.Transition.PathCutFeasibility.Domain.contains_inter' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.PathCutFeasibility.Domain.contains_inter

/-- info: 'Minerva.Transition.PathCutFeasibility.Domain.contains_between_points' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.PathCutFeasibility.Domain.contains_between_points

/-- info: 'Minerva.Transition.PathCutFeasibility.Domain.pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PathCutFeasibility.Domain.pullback

/-- info: 'Minerva.Transition.PathCutFeasibility.Domain.contains_pullback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PathCutFeasibility.Domain.contains_pullback

/-- info: 'Minerva.Transition.PathCutFeasibility.Domain.exact_fibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PathCutFeasibility.Domain.exact_fibre

/-- info: 'Minerva.Transition.PathCutFeasibility.Horizon.contains_advance' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.PathCutFeasibility.Horizon.contains_advance

/-- info: 'Minerva.Transition.PathCutFeasibility.Horizon.predecessor' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.PathCutFeasibility.Horizon.predecessor

/-- info: 'Minerva.Transition.PathCutFeasibility.Horizon.advance_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.PathCutFeasibility.Horizon.advance_exact

/-- info: 'Minerva.Transition.PathCutFeasibility.Horizon.ofThreshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PathCutFeasibility.Horizon.ofThreshold

/-- info: 'Minerva.Transition.PathCutFeasibility.Horizon.allows_ofThreshold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PathCutFeasibility.Horizon.allows_ofThreshold

/-- info: 'Minerva.Transition.PathCutFeasibility.Horizon.allows_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PathCutFeasibility.Horizon.allows_budget

/-- info: 'Minerva.Transition.PathCutFeasibility.Horizon.allows_both' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.PathCutFeasibility.Horizon.allows_both

/-- info: 'Minerva.Transition.PathCutFeasibility.Horizon.allows_budgets' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PathCutFeasibility.Horizon.allows_budgets

/-- info: 'Minerva.Transition.PathCutFeasibility.Horizon.allows_pullback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PathCutFeasibility.Horizon.allows_pullback

/-- info: 'Minerva.Transition.PathCutFeasibility.prefixMap_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PathCutFeasibility.prefixMap_zero

/-- info: 'Minerva.Transition.PathCutFeasibility.prefixMap_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PathCutFeasibility.prefixMap_last

/-- info: 'Minerva.Transition.PathCutFeasibility.Request.forward_next_none' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.PathCutFeasibility.Request.forward_next_none

/-- info: 'Minerva.Transition.PathCutFeasibility.Request.reconstruct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PathCutFeasibility.Request.reconstruct

/-- info: 'Minerva.Transition.PathCutFeasibility.Request.forward_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PathCutFeasibility.Request.forward_exact

/-- info: 'Minerva.Transition.PathCutFeasibility.Request.solve' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.PathCutFeasibility.Request.solve

/-- info: 'Minerva.Transition.PathCutFeasibility.Request.solve_greatest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PathCutFeasibility.Request.solve_greatest

/-- info: 'Minerva.Transition.PathCutFeasibility.Request.solve_none_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PathCutFeasibility.Request.solve_none_iff

/-- info: 'Minerva.Transition.PathCutFeasibility.Request.valid_anchored' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PathCutFeasibility.Request.valid_anchored

/-- info: 'Minerva.Transition.PathCutFeasibility.Request.solve_word_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PathCutFeasibility.Request.solve_word_spec

/-- info: 'Minerva.Transition.PathCutFeasibility.Request.valid_pullback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PathCutFeasibility.Request.valid_pullback
