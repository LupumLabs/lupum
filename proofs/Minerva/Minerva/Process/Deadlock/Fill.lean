import Minerva.Process.Deadlock.Walk

/-!
# The completed grid: one extra move at every non-final sink

## The question

`Grid.stuck_iff` reads a reachable stuck state as a grid vector, reached from the origin, with
an unfinished thread and no enabled thread. Call such a vector a non-final sink. Add to the
grid, at every vector with no enabled thread, one move of the first unfinished thread of a
priority list. Is the final vector then the only sink inside the words, and is stuck
reachability still the question whether the origin reaches a non-final sink of the original
grid, now along moves of the completed grid?

When every thread is in the list, yes to the first (`fill_sink_iff`). The second holds for
every list (`stuck_iff_fill`), with no premise on the words. It is a second route, without
the walk and its basin, to the conclusion of `Walk.stuck_iff_basin`.

## What the module owns

* `FillStep P ord k k'`: a move of the grid (`Grid.Step`), or, at a vector where no thread
  is enabled, the added move of the first thread of `ord` that is unfinished at `k`. The
  `Decidable` instance is for a finite type of threads.
* `fill_unit`: every move of the completed grid advances one unfinished thread by one
  operation. So a move from a vector inside the words stays inside them, and for two threads
  the moves go east or north by one, as `Walk.step_two_iff` says of the grid.
* `rem_fill`: each move lowers the remaining length `Walk.rem` by exactly one, so the
  completed grid is acyclic.
* `fill_sink_iff`: when every thread is in `ord`, a vector inside the words has no move of
  the completed grid iff it is the final vector `Walk.top`.
* `grid_stuck_iff_fill`: the grid reaches a non-final sink iff the completed grid reaches,
  from the origin, a vector with an unfinished thread and no enabled thread.
  `stuck_iff_fill` composes this with `Grid.stuck_iff`.

## Proof

`fill_sink_iff`: at the final vector no thread is enabled and none is unfinished, so neither
kind of move exists. At any other vector inside the words some thread is unfinished; if a
thread is enabled the grid has a move, and otherwise the first unfinished thread of `ord`
exists because that thread is in `ord`. `grid_stuck_iff_fill`: a path of the grid is a path
of the completed grid. Conversely, a path of the completed grid is a path of the grid, or it
has a first added move; the tail of that move is reached by moves of the grid, has no
enabled thread, and has an unfinished thread, the one that the added move advances. The
recovered vector need not be the end of the path.

## Premises

`hord : ∀ i, i ∈ ord` and `hk : ∀ i, k i ≤ (P i).length` are premises of `fill_sink_iff`,
for its forward direction; the backward direction needs neither. Neither can be dropped.
With `ord = []` the completed grid adds no move, so a non-final sink keeps no move; a vector
past the end of every word has no move either, and it is not the final vector. Both
instances are pinned in section `Examples`. `stuck_iff_fill` and `grid_stuck_iff_fill` have no
premise on `ord`: the intake's `hord` is not needed there, because the thread that an added
move advances is unfinished whatever the list. `WF`, `Balanced` and `NoReacquire` are not
premises. No theorem needs a finite type of threads except `rem_fill`, where `Walk.rem` is a
finite sum; `hord` forces one in `fill_sink_iff`.

## Non-claims

The added moves are edges of a graph, not lock operations; they may enter vectors that are
not legal, and no theorem here reads them as executions. Only the existential question is
preserved: the completed grid can reach a non-final sink that the grid does not reach
(section `Examples`), so it does not decide whether one given sink is reached. The module
states no space or time bound and no decision procedure for reachability in the completed
grid. The logspace reading for two threads is a paper statement, not a Lean theorem: the
completed grid on the box of the words has moves of the planar grid as its edges
(`fill_unit`), is acyclic (`rem_fill`), and has the final vector as its only sink
(`fill_sink_iff`), so after reversing its moves it is a planar DAG with one source, and
reachability between two of its vertices is in deterministic logspace (Allender,
Barrington, Chakraborty, Datta and Roy, 2009, Theorem 38). These are model theorems over the
script semantics of `Locks`. They make no claim about a Rust source program or the shipped
explorer.

The `Process.lean` root does not import this module. The `Minerva.Process.*` glob builds it,
and `module-guard-counts.tsv` enrols it.

## Citations

The report and intake, 12 November 2026: the completion of every non-final sink and
its first-added-move argument, which the intake traces to the construction in the proof of
Allender et al. 2009, Theorem 24 (p. 699). The definition and the statements are the
intake's, adapted to the landed names. Our deduction over our semantics, not a quotation.
-/

namespace Minerva.Process.Deadlock.Fill

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks
open Minerva.Process.Deadlock.Grid
open Minerva.Process.Deadlock.Walk

variable {L Θ : Type*} [DecidableEq L] [DecidableEq Θ]

/-! ## The completed grid -/

/-- A move of the completed grid: a move of the grid, or, at a vector with no enabled
thread, the added move of the first thread of `ord` that is unfinished there. -/
def FillStep (P : Θ → List (Op L)) (ord : List Θ) (k k' : Θ → ℕ) : Prop :=
  Step P k k' ∨ ((∀ i, ¬Enabled P k i) ∧ ∃ i,
    ord.find? (fun j => decide (k j < (P j).length)) = some i ∧
      k' = Function.update k i (k i + 1))

/-- A move of the completed grid is decidable over a finite type of threads. -/
instance [Fintype Θ] (P : Θ → List (Op L)) (ord : List Θ) (k k' : Θ → ℕ) :
    Decidable (FillStep P ord k k') := by
  unfold FillStep
  infer_instance

variable {P : Θ → List (Op L)} {ord : List Θ} {k k' : Θ → ℕ}

omit [DecidableEq Θ] in
/-- An enabled thread is unfinished. -/
private theorem enabled_lt {i : Θ} (h : Enabled P k i) : k i < (P i).length := by
  unfold Enabled at h
  rcases hop : (P i)[k i]? with _ | op
  · rw [hop] at h
    exact h.elim
  · exact (List.getElem?_eq_some_iff.mp hop).1

omit [DecidableEq L] [DecidableEq Θ] in
/-- The thread that an added move advances is unfinished. -/
private theorem lt_of_find {i : Θ}
    (h : ord.find? (fun j => decide (k j < (P j).length)) = some i) : k i < (P i).length :=
  of_decide_eq_true (List.find?_some (p := fun j => decide (k j < (P j).length)) h)

/-- Every move of the completed grid advances one unfinished thread by one operation. -/
theorem fill_unit (h : FillStep P ord k k') :
    ∃ i, k i < (P i).length ∧ k' = Function.update k i (k i + 1) := by
  rcases h with ⟨i, he, rfl⟩ | ⟨-, i, hi, rfl⟩
  · exact ⟨i, enabled_lt he, rfl⟩
  · exact ⟨i, lt_of_find hi, rfl⟩

omit [DecidableEq L] in
/-- Advancing an unfinished thread lowers the remaining length by exactly one. -/
private theorem rem_update [Fintype Θ] {i : Θ} (hlt : k i < (P i).length) :
    rem P (Function.update k i (k i + 1)) + 1 = rem P k := by
  unfold rem
  rw [← Finset.add_sum_erase Finset.univ
      (fun j => (P j).length - Function.update k i (k i + 1) j) (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun j => (P j).length - k j) (Finset.mem_univ i)]
  have hrest : ∑ j ∈ Finset.univ.erase i, ((P j).length - Function.update k i (k i + 1) j) =
      ∑ j ∈ Finset.univ.erase i, ((P j).length - k j) :=
    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp only [hrest, Function.update_self]
  omega

/-- Each move of the completed grid lowers the remaining length by exactly one. The completed
grid is acyclic. -/
theorem rem_fill [Fintype Θ] (h : FillStep P ord k k') : rem P k' + 1 = rem P k := by
  obtain ⟨i, hlt, rfl⟩ := fill_unit h
  exact rem_update hlt

/-! ## One sink -/

/-- When every thread is in `ord`, the final vector is the only vector inside the words with
no move of the completed grid. -/
theorem fill_sink_iff (hord : ∀ i, i ∈ ord) (hk : ∀ i, k i ≤ (P i).length) :
    (∀ k', ¬FillStep P ord k k') ↔ k = top P := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨i, hi⟩ : ∃ i, k i < (P i).length := by
      by_contra hall
      push Not at hall
      exact hne (funext fun i => le_antisymm (hk i) (hall i))
    by_cases he : ∃ j, Enabled P k j
    · obtain ⟨j, hj⟩ := he
      exact h _ (.inl ⟨j, hj, rfl⟩)
    · push Not at he
      cases hf : ord.find? (fun j => decide (k j < (P j).length)) with
      | none => exact List.find?_eq_none.mp hf i (hord i) (decide_eq_true hi)
      | some j => exact h _ (.inr ⟨he, j, hf, rfl⟩)
  · rintro rfl k' h
    obtain ⟨i, hi, -⟩ := fill_unit h
    exact lt_irrefl _ hi

/-! ## Stuck states and the completed grid -/

/-- A path of the completed grid is a path of the grid, or the tail of its first added move is
reached by moves of the grid and has an unfinished thread and no enabled thread. -/
private theorem first_added {a b : Θ → ℕ} (h : Relation.ReflTransGen (FillStep P ord) a b) :
    Relation.ReflTransGen (Step P) a b ∨
      ∃ c, Relation.ReflTransGen (Step P) a c ∧ (∃ i, c i < (P i).length) ∧
        ∀ i, ¬Enabled P c i := by
  induction h with
  | refl => exact .inl .refl
  | tail _ hs ih =>
    rcases ih with hab | hc
    · rcases hs with hs | ⟨hno, i, hi, -⟩
      · exact .inl (hab.tail hs)
      · exact .inr ⟨_, hab, ⟨i, lt_of_find hi⟩, hno⟩
    · exact .inr hc

/-- The grid reaches a vector with an unfinished thread and no enabled thread iff the
completed grid does, for every priority list. -/
theorem grid_stuck_iff_fill (ord : List Θ) :
    (∃ k, GReach P k ∧ (∃ i, k i < (P i).length) ∧ ∀ i, ¬Enabled P k i) ↔
      ∃ d, Relation.ReflTransGen (FillStep P ord) (fun _ => 0) d ∧
        (∃ i, d i < (P i).length) ∧ ∀ i, ¬Enabled P d i := by
  constructor
  · rintro ⟨k, hk, hi, hno⟩
    exact ⟨k, hk.mono fun _ _ h => .inl h, hi, hno⟩
  · rintro ⟨d, hd, hi, hno⟩
    rcases first_added hd with hd' | hc
    · exact ⟨d, hd', hi, hno⟩
    · exact hc

/-- A stuck state is reachable iff the completed grid reaches, from the origin, a vector with
an unfinished thread and no enabled thread, for every priority list. -/
theorem stuck_iff_fill (ord : List Θ) :
    system.closure (Stuck system Final) (root P) ↔
      ∃ d, Relation.ReflTransGen (FillStep P ord) (fun _ => 0) d ∧
        (∃ i, d i < (P i).length) ∧ ∀ i, ¬Enabled P d i :=
  stuck_iff.trans (grid_stuck_iff_fill ord)

/-! ## Examples

Two threads, east-first (`Walk.eastFirst`): thread `0` moves east and thread `1` north. Locks
are `Fin` indices with `0` for `A` and `1` for `B`; a vector is written `![p, q]`. -/

section Examples

/-- `+B +A -B -A` beside `+A +B -A -B`, the 17-state pair of `GridExamples.pin`. -/
private def cross : Fin 2 → List (Op (Fin 2))
  | 0 => [.acquire 1, .acquire 0, .release 1, .release 0]
  | 1 => [.acquire 0, .acquire 1, .release 0, .release 1]

/-- The completed grid reaches the sink (1, 1) of the pair through (1, 0) and adds the move
east from it; `stuck_iff_fill` reads the stuck state off the path. -/
example :
    FillStep cross eastFirst ![1, 1] ![2, 1] ∧ ¬Step cross ![1, 1] ![2, 1] ∧
      system.closure (Stuck system Final) (root cross) := by
  have h₀ : FillStep cross eastFirst (fun _ => 0) ![1, 0] := by decide
  have h₁ : FillStep cross eastFirst ![1, 0] ![1, 1] := by decide
  refine ⟨by decide, by decide, (stuck_iff_fill eastFirst).mpr ?_⟩
  exact ⟨_, (Relation.ReflTransGen.single h₀).tail h₁, ⟨0, by decide⟩, by decide⟩

/-- `+A` beside `+A +A`. -/
private def twice : Fin 2 → List (Op (Fin 1))
  | 0 => [.acquire 0]
  | 1 => [.acquire 0, .acquire 0]

/-- The completed grid reaches (1, 1) by the added move at the sink (1, 0). Thread `1` is
unfinished at (1, 1) and no thread is enabled there, yet both threads hold `A`, so the grid
does not reach it: the completion keeps only the existential question. -/
example :
    Relation.ReflTransGen (FillStep twice eastFirst) (fun _ => 0) ![1, 1] ∧
      ¬Step twice ![1, 0] ![1, 1] ∧ (∀ i, ¬Enabled twice ![1, 1] i) ∧
      ¬GReach twice ![1, 1] := by
  have h₀ : FillStep twice eastFirst (fun _ => 0) ![1, 0] := by decide
  have h₁ : FillStep twice eastFirst ![1, 0] ![1, 1] := by decide
  have hl : ¬Legal twice ![1, 1] := by decide
  exact ⟨(Relation.ReflTransGen.single h₀).tail h₁, by decide, by decide,
    fun h => hl (legal_of_gReach h)⟩

/-- Neither premise of `fill_sink_iff` can be dropped. For `+A` beside `+A +A`: with the empty
list the sink (1, 0) keeps no move; east-first, (2, 3) lies past both words and has no move.
Neither is the final vector (1, 2). -/
example :
    (∀ k', ¬FillStep twice [] ![1, 0] k') ∧ ![1, 0] ≠ top twice ∧
      (∀ k', ¬FillStep twice eastFirst ![2, 3] k') ∧ ![2, 3] ≠ top twice := by
  refine ⟨fun k' h => ?_, by decide, fun k' h => ?_, by decide⟩
  · rcases h with ⟨i, he, -⟩ | ⟨-, i, hi, -⟩
    · exact (show ∀ i, ¬Enabled twice ![1, 0] i by decide) i he
    · simp at hi
  · obtain ⟨i, hi, -⟩ := fill_unit h
    exact (show ∀ i, ¬![2, 3] i < (twice i).length by decide) i hi

end Examples

end Minerva.Process.Deadlock.Fill

/-- info: 'Minerva.Process.Deadlock.Fill.fill_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Fill.fill_unit

/-- info: 'Minerva.Process.Deadlock.Fill.rem_fill' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Fill.rem_fill

/-- info: 'Minerva.Process.Deadlock.Fill.fill_sink_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Fill.fill_sink_iff

/-- info: 'Minerva.Process.Deadlock.Fill.grid_stuck_iff_fill' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Fill.grid_stuck_iff_fill

/-- info: 'Minerva.Process.Deadlock.Fill.stuck_iff_fill' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Fill.stuck_iff_fill
