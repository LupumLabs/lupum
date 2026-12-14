import Minerva.Process.Deadlock.Grid

/-!
# The basin of a priority walk: stuck reachability inside one basin

## The question

`Grid.stuck_iff` reads a reachable stuck state as a grid vector, reached from the origin, with
an unfinished thread and no enabled thread. Fix a priority list of the threads and walk from a
vector by always moving the first enabled thread of the list. The basin is the set of vectors
whose walk ends at the final vector. Is stuck reachability a question about reachability inside
the basin?

When every thread is in the list, yes (`stuck_iff_basin`): a stuck state is reachable iff the
origin is outside the basin, or some move leaves the basin from a vector that the origin reaches
by moves inside the basin. No premise on the words.

Definitions. `top P` is the final vector, every thread at the end of its word, and `rem P k` is
the number of operations not yet executed at `k`. Moves of the grid (`Grid.Step`) are
decidable. `pick P ord k` is the first thread of the priority list `ord` that is enabled at `k`;
`walkStep P ord k` advances it by one operation, and `walk P ord n k` takes at most `n` such
steps, staying where no thread of `ord` is enabled. `Basin P ord k`: some iterate of the walk
from `k` is `top P`. `Inside P ord k k'`: `k'` is reached from `k` by moves whose two ends lie in
the basin, a path of the subgraph induced on the basin. `eastFirst` is the priority `[0, 1]` for
two threads.

Proofs. `step_of_walkStep`: a step of the walk is a move. `walkStep_eq_none_iff`: when every
thread is in `ord`, the walk has no step exactly where no thread is enabled. `rem_step`: each
move lowers the remaining length by exactly one, so the grid graph is acyclic and the walk from
`k` stops within `rem P k` steps. `basin_iff_walk`: membership in the basin is decided by the
walk of `rem P k` steps, and the `Decidable` instance reads it. `Basin.le_length`: the basin lies
inside the words. `basin_top`, `basin_final_only_sink`, `basin_sink_iff`: the final vector is in
the basin; a vector of the basin other than the final vector has its walk successor in the basin;
so the final vector is the only vector of the basin with no move into the basin.
`grid_stuck_iff_basin`: a reached vector with an unfinished thread and no enabled thread is
outside the basin, so a path to it from an origin in the basin has a move that leaves the basin
from a vector reached inside the basin. Conversely, from a reached vector outside the basin the
walk of `rem P k` steps stops at a reached vector with an unfinished thread and no enabled
thread. `stuck_iff_basin` composes this with `Grid.stuck_iff`. `step_two_iff`: for two threads a
move goes east (thread `0`) or north (thread `1`) by one; `stuck_iff_basin_two` is the east-first
form.

Premises. `hord : ∀ i, i ∈ ord` is a premise of `walkStep_eq_none_iff`, `grid_stuck_iff_basin`
and `stuck_iff_basin`. It cannot be dropped: with `ord = [0]`, the walk from the origin of the
empty word beside `+A -A` has no step, so the origin is outside the basin, yet no stuck state is
reachable. That instance is not pinned. `WF`, `Balanced` and `NoReacquire` are not premises.

Not claimed. Only `step_two_iff` and `stuck_iff_basin_two` are about two threads; the other
theorems hold for every finite type of threads. The module states no space or time bound and no
decision procedure for `Inside`. The logspace reading for two threads is a paper statement, not
a Lean theorem: the subgraph induced on the basin has moves of the planar grid as its edges
(`step_two_iff`), is acyclic (`rem_step`) and finite (`Basin.le_length`), and its only vertex
with no move inside it is the final vector (`basin_sink_iff`). So it is a planar DAG with one
sink; reversing its moves gives one source, and reachability between two vertices of a planar
DAG with one source is in deterministic logspace (Allender, Barrington, Chakraborty, Datta and
Roy, 2009, Theorem 38). That the origin is in the basin for
`WF`, `Balanced` words with no re-acquire is not formalized. These are model theorems over the
script semantics of `Locks`. They make no claim about a Rust source program or the shipped
explorer.

The `Process.lean` root does not import this module. The `Minerva.Process.*` glob builds it,
and `module-guard-counts.tsv` enrols it.
-/

namespace Minerva.Process.Deadlock.Walk

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks
open Minerva.Process.Deadlock.Grid

variable {L Θ : Type*}

/-! ## The priority walk -/

/-- The final vector: every thread at the end of its word. -/
def top (P : Θ → List (Op L)) : Θ → ℕ :=
  fun i => (P i).length

/-- The remaining length at `k`: the operations that the threads have not executed. -/
def rem [Fintype Θ] (P : Θ → List (Op L)) (k : Θ → ℕ) : ℕ :=
  ∑ i, ((P i).length - k i)

section Walk

variable [DecidableEq L] [Fintype Θ] [DecidableEq Θ]

/-- A move of the grid is decidable: some thread is enabled and advances by one. -/
instance (P : Θ → List (Op L)) (k k' : Θ → ℕ) : Decidable (Step P k k') := by
  unfold Step
  infer_instance

/-- The thread that the walk moves at `k`: the first thread of the priority list `ord` that
is enabled at `k`. -/
def pick (P : Θ → List (Op L)) (ord : List Θ) (k : Θ → ℕ) : Option Θ :=
  ord.find? fun i => decide (Enabled P k i)

/-- One step of the priority walk: the picked thread advances by one operation, and there is
no step where no thread of `ord` is enabled. -/
def walkStep (P : Θ → List (Op L)) (ord : List Θ) (k : Θ → ℕ) : Option (Θ → ℕ) :=
  (pick P ord k).map fun i => Function.update k i (k i + 1)

/-- The priority walk of at most `n` steps from `k`. It stays where `walkStep` has no step. -/
def walk (P : Θ → List (Op L)) (ord : List Θ) : ℕ → (Θ → ℕ) → Θ → ℕ
  | 0, k => k
  | n + 1, k =>
    match walkStep P ord k with
    | none => k
    | some k' => walk P ord n k'

/-- The basin: the vectors whose priority walk ends at the final vector. -/
def Basin (P : Θ → List (Op L)) (ord : List Θ) (k : Θ → ℕ) : Prop :=
  ∃ n, walk P ord n k = top P

/-- Reachability inside the basin: paths of moves whose two ends lie in the basin. -/
def Inside (P : Θ → List (Op L)) (ord : List Θ) : (Θ → ℕ) → (Θ → ℕ) → Prop :=
  Relation.ReflTransGen fun k k' => Step P k k' ∧ Basin P ord k ∧ Basin P ord k'

variable {P : Θ → List (Op L)} {ord : List Θ} {k k' : Θ → ℕ}

omit [Fintype Θ] [DecidableEq Θ] in
/-- An enabled thread is unfinished. -/
private theorem enabled_lt {i : Θ} (h : Enabled P k i) : k i < (P i).length := by
  unfold Enabled at h
  rcases hop : (P i)[k i]? with _ | op
  · rw [hop] at h
    exact h.elim
  · exact (List.getElem?_eq_some_iff.mp hop).1

/-- A step of the walk is a move of the grid. -/
theorem step_of_walkStep (h : walkStep P ord k = some k') : Step P k k' := by
  unfold walkStep pick at h
  obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp h
  have hp := List.find?_some (p := fun i => decide (Enabled P k i)) hi
  exact ⟨i, of_decide_eq_true hp, rfl⟩

/-- The walk has no step where no thread is enabled, for every priority list. -/
private theorem walkStep_none (h : ∀ i, ¬Enabled P k i) : walkStep P ord k = none := by
  unfold walkStep pick
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  exact fun i _ hi => h i (of_decide_eq_true hi)

/-- When every thread is in the priority list, the walk has no step exactly where no thread is
enabled. -/
theorem walkStep_eq_none_iff (hord : ∀ i, i ∈ ord) :
    walkStep P ord k = none ↔ ∀ i, ¬Enabled P k i := by
  refine ⟨fun h i hi => ?_, walkStep_none⟩
  unfold walkStep pick at h
  rw [Option.map_eq_none_iff, List.find?_eq_none] at h
  exact h i (hord i) (decide_eq_true hi)

/-- Each move lowers the remaining length by exactly one. The grid graph is acyclic. -/
theorem rem_step (h : Step P k k') : rem P k' + 1 = rem P k := by
  obtain ⟨i, he, rfl⟩ := h
  have hlt := enabled_lt he
  unfold rem
  rw [← Finset.add_sum_erase Finset.univ (fun j => (P j).length - Function.update k i (k i + 1) j)
      (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun j => (P j).length - k j) (Finset.mem_univ i)]
  have hrest : ∑ j ∈ Finset.univ.erase i, ((P j).length - Function.update k i (k i + 1) j) =
      ∑ j ∈ Finset.univ.erase i, ((P j).length - k j) :=
    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp only [hrest, Function.update_self]
  omega

/-- Where the walk has no step, it stays. -/
private theorem walk_of_none (h : walkStep P ord k = none) (n : ℕ) : walk P ord n k = k := by
  cases n with
  | zero => rfl
  | succ n => simp only [walk, h]

/-- Where the walk has a step, the walk of `n + 1` steps is the walk of `n` steps from it. -/
private theorem walk_of_some (h : walkStep P ord k = some k') (n : ℕ) :
    walk P ord (n + 1) k = walk P ord n k' := by
  simp only [walk, h]

/-- The walk of `m + n` steps is the walk of `n` steps from the walk of `m` steps. -/
private theorem walk_add (m n : ℕ) (k : Θ → ℕ) :
    walk P ord (m + n) k = walk P ord n (walk P ord m k) := by
  induction m generalizing k with
  | zero =>
    rw [Nat.zero_add]
    rfl
  | succ m ih =>
    rw [Nat.succ_add]
    cases hw : walkStep P ord k with
    | none => rw [walk_of_none hw, walk_of_none hw, walk_of_none hw]
    | some k₁ => rw [walk_of_some hw, walk_of_some hw, ih]

/-- The walk of `rem P k` steps from `k` has no further step. -/
private theorem walkStep_walk_rem (k : Θ → ℕ) :
    walkStep P ord (walk P ord (rem P k) k) = none := by
  generalize hr : rem P k = r
  induction r generalizing k with
  | zero =>
    cases hw : walkStep P ord k with
    | none => exact hw
    | some k₁ =>
      have := rem_step (step_of_walkStep hw)
      omega
  | succ r ih =>
    cases hw : walkStep P ord k with
    | none =>
      rw [walk_of_none hw]
      exact hw
    | some k₁ =>
      have := rem_step (step_of_walkStep hw)
      rw [walk_of_some hw]
      exact ih k₁ (by omega)

omit [Fintype Θ] [DecidableEq Θ] in
/-- No thread is enabled at the final vector. -/
private theorem not_enabled_top (i : Θ) : ¬Enabled P (top P) i :=
  fun h => lt_irrefl _ (enabled_lt h)

/-- The walk stays at the final vector. -/
private theorem walk_top (n : ℕ) : walk P ord n (top P) = top P :=
  walk_of_none (walkStep_none not_enabled_top) n

/-- Membership in the basin is decided by the walk of `rem P k` steps. -/
theorem basin_iff_walk : Basin P ord k ↔ walk P ord (rem P k) k = top P := by
  refine ⟨fun ⟨n, hn⟩ => ?_, fun h => ⟨_, h⟩⟩
  rcases le_total n (rem P k) with hle | hle
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    rw [hd, walk_add, hn, walk_top]
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    rwa [hd, walk_add, walk_of_none (walkStep_walk_rem k)] at hn

/-- Membership in the basin is decidable, by the walk of `basin_iff_walk`. -/
instance (P : Θ → List (Op L)) (ord : List Θ) (k : Θ → ℕ) : Decidable (Basin P ord k) :=
  decidable_of_iff _ basin_iff_walk.symm

/-! ## The shape of the basin -/

/-- The final vector is in the basin. -/
theorem basin_top : Basin P ord (top P) :=
  ⟨0, rfl⟩

/-- The walk is a path of moves. -/
private theorem reach_walk (n : ℕ) (k : Θ → ℕ) :
    Relation.ReflTransGen (Step P) k (walk P ord n k) := by
  induction n generalizing k with
  | zero => exact .refl
  | succ n ih =>
    cases hw : walkStep P ord k with
    | none => rw [walk_of_none hw]
    | some k₁ =>
      rw [walk_of_some hw]
      exact .head (step_of_walkStep hw) (ih k₁)

omit [Fintype Θ] in
/-- Along a path of moves no coordinate decreases. -/
private theorem le_of_reach {a b : Θ → ℕ} (h : Relation.ReflTransGen (Step P) a b) (i : Θ) :
    a i ≤ b i := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih =>
    obtain ⟨j, -, rfl⟩ := hs
    by_cases hij : i = j
    · subst hij
      rw [Function.update_self]
      omega
    · rwa [Function.update_of_ne hij]

/-- A vector of the basin is inside the words. -/
theorem Basin.le_length (h : Basin P ord k) (i : Θ) : k i ≤ (P i).length := by
  obtain ⟨n, hn⟩ := h
  have := le_of_reach (reach_walk (P := P) (ord := ord) n k) i
  rwa [hn] at this

/-- A vector of the basin other than the final vector has a walk step, and its walk successor
is a move into the basin. -/
theorem basin_final_only_sink (hk : Basin P ord k) (hne : k ≠ top P) :
    ∃ k', walkStep P ord k = some k' ∧ Step P k k' ∧ Basin P ord k' := by
  obtain ⟨n, hn⟩ := hk
  cases n with
  | zero => exact absurd hn hne
  | succ n =>
    cases hw : walkStep P ord k with
    | none => exact absurd ((walk_of_none hw _).symm.trans hn) hne
    | some k₁ =>
      rw [walk_of_some hw] at hn
      exact ⟨k₁, rfl, step_of_walkStep hw, n, hn⟩

/-- The final vector is the only vector of the basin with no move into the basin. -/
theorem basin_sink_iff (hk : Basin P ord k) :
    (∀ k', Step P k k' → ¬Basin P ord k') ↔ k = top P := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨k₁, -, hs, hb⟩ := basin_final_only_sink hk hne
    exact h k₁ hs hb
  · rintro rfl k₁ ⟨i, he, -⟩
    exact absurd he (not_enabled_top i)

/-! ## Stuck states and the basin -/

/-- A path of moves from the basin to a vector outside it has a move that leaves the basin
from a vector reached inside the basin. -/
private theorem exit_of_path {a b : Θ → ℕ} (h : Relation.ReflTransGen (Step P) a b)
    (ha : Basin P ord a) (hb : ¬Basin P ord b) :
    ∃ c c', Step P c c' ∧ Basin P ord c ∧ ¬Basin P ord c' ∧ Inside P ord a c := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd ha hb
  | @head a₀ a₁ hs _ ih =>
    by_cases h₁ : Basin P ord a₁
    · obtain ⟨c, d, hc, hbc, hbd, hin⟩ := ih h₁
      exact ⟨c, d, hc, hbc, hbd, .head ⟨hs, ha, h₁⟩ hin⟩
    · exact ⟨a₀, a₁, hs, ha, h₁, .refl⟩

/-- When every thread is in `ord`, from a reached vector outside the basin the walk reaches a
vector with an unfinished thread and no enabled thread. -/
private theorem sink_of_not_basin (hord : ∀ i, i ∈ ord) (hk : GReach P k)
    (hb : ¬Basin P ord k) :
    ∃ s, GReach P s ∧ (∃ i, s i < (P i).length) ∧ ∀ i, ¬Enabled P s i := by
  have hs : GReach P (walk P ord (rem P k) k) := hk.trans (reach_walk _ k)
  refine ⟨_, hs, ?_, (walkStep_eq_none_iff hord).mp (walkStep_walk_rem k)⟩
  by_contra hall
  push Not at hall
  exact hb (basin_iff_walk.mpr
    (funext fun i => le_antisymm ((legal_of_gReach hs).1 i) (hall i)))

/-- When every thread is in `ord`, the grid reaches a vector with an unfinished thread and no
enabled thread iff the origin is outside the basin, or some move leaves the basin from a vector
that the origin reaches inside the basin. -/
theorem grid_stuck_iff_basin (hord : ∀ i, i ∈ ord) :
    (∃ k, GReach P k ∧ (∃ i, k i < (P i).length) ∧ ∀ i, ¬Enabled P k i) ↔
      ¬Basin P ord (fun _ => 0) ∨
        ∃ c c', Step P c c' ∧ Basin P ord c ∧ ¬Basin P ord c' ∧
          Inside P ord (fun _ => 0) c := by
  constructor
  · rintro ⟨k, hk, ⟨i, hi⟩, hno⟩
    have hkb : ¬Basin P ord k := by
      rintro ⟨n, hn⟩
      rw [walk_of_none (walkStep_none hno)] at hn
      rw [hn] at hi
      exact lt_irrefl _ hi
    by_cases h0 : Basin P ord (fun _ => 0)
    · exact .inr (exit_of_path hk h0 hkb)
    · exact .inl h0
  · rintro (h0 | ⟨c, d, hs, -, hd, hin⟩)
    · exact sink_of_not_basin hord .refl h0
    · have hc : GReach P c := hin.mono fun _ _ h => h.1
      exact sink_of_not_basin hord (hc.tail hs) hd

/-- When every thread is in `ord`, a stuck state is reachable iff the origin is outside the
basin, or some move leaves the basin from a vector that the origin reaches inside the basin. -/
theorem stuck_iff_basin (hord : ∀ i, i ∈ ord) :
    system.closure (Stuck system Final) (root P) ↔
      ¬Basin P ord (fun _ => 0) ∨
        ∃ c c', Step P c c' ∧ Basin P ord c ∧ ¬Basin P ord c' ∧
          Inside P ord (fun _ => 0) c :=
  stuck_iff.trans (grid_stuck_iff_basin hord)

end Walk

/-! ## Two threads -/

/-- The east-first priority: thread `0` moves east, thread `1` moves north, and `0` goes
first. -/
def eastFirst : List (Fin 2) :=
  [0, 1]

variable [DecidableEq L]

/-- For two threads a move goes east or north by one. -/
theorem step_two_iff {P : Fin 2 → List (Op L)} {k k' : Fin 2 → ℕ} :
    Step P k k' ↔
      (Enabled P k 0 ∧ k' = ![k 0 + 1, k 1]) ∨ (Enabled P k 1 ∧ k' = ![k 0, k 1 + 1]) := by
  have h0 : Function.update k 0 (k 0 + 1) = ![k 0 + 1, k 1] := by
    funext j
    fin_cases j <;> rfl
  have h1 : Function.update k 1 (k 1 + 1) = ![k 0, k 1 + 1] := by
    funext j
    fin_cases j <;> rfl
  simp only [Step, Fin.exists_fin_two, h0, h1]

/-- For two threads, a stuck state is reachable iff the origin is outside the east-first
basin, or some move leaves the basin from a vector that the origin reaches inside it. -/
theorem stuck_iff_basin_two (P : Fin 2 → List (Op L)) :
    system.closure (Stuck system Final) (root P) ↔
      ¬Basin P eastFirst (fun _ => 0) ∨
        ∃ c c', Step P c c' ∧ Basin P eastFirst c ∧ ¬Basin P eastFirst c' ∧
          Inside P eastFirst (fun _ => 0) c :=
  stuck_iff_basin (by decide)

end Minerva.Process.Deadlock.Walk

/-- info: 'Minerva.Process.Deadlock.Walk.step_of_walkStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Walk.step_of_walkStep

/-- info: 'Minerva.Process.Deadlock.Walk.walkStep_eq_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Walk.walkStep_eq_none_iff

/-- info: 'Minerva.Process.Deadlock.Walk.rem_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Walk.rem_step

/-- info: 'Minerva.Process.Deadlock.Walk.basin_iff_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Walk.basin_iff_walk

/-- info: 'Minerva.Process.Deadlock.Walk.basin_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Walk.basin_top

/-- info: 'Minerva.Process.Deadlock.Walk.Basin.le_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Walk.Basin.le_length

/-- info: 'Minerva.Process.Deadlock.Walk.basin_final_only_sink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Walk.basin_final_only_sink

/-- info: 'Minerva.Process.Deadlock.Walk.basin_sink_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Walk.basin_sink_iff

/-- info: 'Minerva.Process.Deadlock.Walk.grid_stuck_iff_basin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Walk.grid_stuck_iff_basin

/-- info: 'Minerva.Process.Deadlock.Walk.stuck_iff_basin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Walk.stuck_iff_basin

/-- info: 'Minerva.Process.Deadlock.Walk.step_two_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Walk.step_two_iff

/-- info: 'Minerva.Process.Deadlock.Walk.stuck_iff_basin_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Walk.stuck_iff_basin_two
