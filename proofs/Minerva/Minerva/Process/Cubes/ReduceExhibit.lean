import Minerva.Process.Cubes.ReduceSem

/-! # Vector systems: two semaphore programs searched in full and reduced

## The question

How much does a selection of closed threads save on small programs, and does it find the same
dead vectors at the same depths?

## What the module owns

* `SemProgram.aloneB`: a Boolean test, the hypotheses of `closed_signal` or `closed_private`.
  `closed_of_aloneB`: it is sound at a legal vector. `aloneSel`: the least thread passing it, else
  all threads; `selected_of_aloneSel`: it keeps every class of maximal runs.
* `bfs`, `levels`, `report`: a breadth-first search over position vectors, reporting the reached
  vectors, the edges and the dead vectors with their depths.
* `phil`, `packet`, `packetSel`; `closed_singleton_iff`, `phil_origin`.

## The answer

FINITE CHECK. The searches are computed by `#eval` and recorded by `#guard`.

* `phil`, three dining philosophers. No fork is private, so the selection applies only where a
  signal is due: 75 vectors in full, 63 reduced; both reach the dead vectors `111` (the deadlock,
  depth 3) and `444` (the end, depth 12).
* `packet`, the worked example of a literature report, locks read as semaphores of value `1`. In
  full 57 vectors and 104 edges, as reported; with the report's own reduction (`packetSel`: the
  private thread `2` first, while it has steps left) 21 and 24, as reported; with `aloneSel` 19
  and 20, since signals are also selected alone. All three reach the dead vectors `112` (the
  deadlock, depth 4) and `442` (the end, depth 10).
* `phil_origin`, in the kernel: at the origin of `phil` no thread passes the test, and no thread
  is closed alone.

## Not claimed

* The searches are not proved to compute the reached sets.
-/

namespace Minerva.Process.Cubes

namespace SemProgram

variable {n m : ℕ}

instance legalDecidable (p : SemProgram (Fin n) (Fin m)) : DecidablePred p.toVSys.legal :=
  fun y => inferInstanceAs (Decidable ((∀ i, y i ≤ (p.word i).length) ∧ ∀ s, 0 ≤ p.value s y))

/-- Thread `i` can step from `x`. -/
def canStepB (p : SemProgram (Fin n) (Fin m)) (x : Fin n → ℕ) (i : Fin n) : Bool :=
  decide (p.toVSys.legal (x + vec [i]))

/-- The Boolean test: thread `i` is about to signal, or able to wait on a semaphore that no
other thread waits on later. -/
def aloneB (p : SemProgram (Fin n) (Fin m)) (x : Fin n → ℕ) (i : Fin n) : Bool :=
  match p.next x i with
  | some (SemOp.V _) => true
  | some (SemOp.P s) => canStepB p x i && (List.finRange n).all fun j =>
      decide (j = i) || !decide (SemOp.P s ∈ (p.word j).drop (x j))
  | none => false

/-- The test is sound at a legal vector. -/
theorem closed_of_aloneB (p : SemProgram (Fin n) (Fin m)) {x : Fin n → ℕ}
    (hx : p.toVSys.legal x) {i : Fin n} (h : aloneB p x i = true) : p.Closed x {i} := by
  unfold aloneB at h
  split at h
  · rename_i s hn
    exact closed_signal p hx hn
  · rename_i s hn
    simp only [canStepB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_finRange, true_implies, Bool.or_eq_true, Bool.not_eq_true'] at h
    refine closed_private p hn h.1 fun j hj => ?_
    show SemOp.P s ∉ (p.word j).drop (x j)
    simpa using (h.2 j).resolve_left hj
  · cases h

/-- The selection: the least thread passing `aloneB`, else all threads. -/
def aloneSel (p : SemProgram (Fin n) (Fin m)) (x : Fin n → ℕ) : List (Fin n) :=
  match (List.finRange n).find? (aloneB p x) with
  | some i => [i]
  | none => List.finRange n

/-- The selection `aloneSel` keeps every class of maximal runs. -/
theorem selected_of_aloneSel (p : SemProgram (Fin n) (Fin m)) :
    ∀ r, Maximal p.toVSys r →
      ∃ r', Flips p.toVSys r r' ∧ Selected p.toVSys (fun x => {i | i ∈ aloneSel p x}) r' := by
  refine selected_of_closed p _ fun x hx he => ?_
  unfold aloneSel
  split
  · rename_i i hf
    have e : {j | j ∈ [i]} = ({i} : Set (Fin n)) := by ext; simp
    rw [e]
    exact closed_of_aloneB p hx (List.find?_some hf)
  · have e : {j | j ∈ List.finRange n} = (Set.univ : Set (Fin n)) := by ext; simp
    rw [e]
    exact closed_univ p he

/-- `Closed` for one thread. -/
theorem closed_singleton_iff {Θ Sem : Type*} [DecidableEq Θ] [DecidableEq Sem] [Fintype Θ]
    (p : SemProgram Θ Sem) (x : Θ → ℕ) (i : Θ) :
    p.Closed x {i} ↔ p.toVSys.legal (x + vec [i]) ∧ ∀ s, p.next x i = some (SemOp.P s) →
      (p.toVSys.legal (x + vec [i]) → ∀ j, j ≠ i → ¬ p.Later x j (SemOp.P s)) ∧
        (¬ p.toVSys.legal (x + vec [i]) → ∀ j, j ≠ i → ¬ p.Later x j (SemOp.V s)) := by
  simp only [Closed, Set.mem_singleton_iff, exists_eq_left, forall_eq]

/-! ## Search -/

/-- A vector read from a list. -/
def ofList (l : List ℕ) : Fin n → ℕ := fun i => l.getD i 0

/-- The vectors after one step from `l` of a selected thread that can step. -/
def succB (p : SemProgram (Fin n) (Fin m)) (sel : (Fin n → ℕ) → List (Fin n)) (l : List ℕ) :
    List (List ℕ) :=
  let x : Fin n → ℕ := ofList l
  (sel x).filterMap fun i => if canStepB p x i then some (List.ofFn (x + vec [i])) else none

/-- Breadth-first levels from `front`, within `fuel` levels; `seen` holds the earlier ones. -/
def bfs (next : List ℕ → List (List ℕ)) :
    ℕ → List (List ℕ) → List (List ℕ) → List (List (List ℕ))
  | 0, _, _ => []
  | fuel + 1, front, seen =>
    let new := (front.flatMap next).foldl
      (fun acc y => if seen.contains y || acc.contains y then acc else acc ++ [y]) []
    if new.isEmpty then [] else new :: bfs next fuel new (seen ++ new)

/-- The levels of the search from the origin. -/
def levels (p : SemProgram (Fin n) (Fin m)) (sel : (Fin n → ℕ) → List (Fin n)) :
    List (List (List ℕ)) :=
  let o := List.replicate n 0
  [o] :: bfs (succB p sel) 100 [o] [o]

/-- Every thread. -/
def allSel (_ : Fin n → ℕ) : List (Fin n) := List.finRange n

/-- Reached vectors, number of edges, and the dead vectors with their depths. -/
def report (p : SemProgram (Fin n) (Fin m)) (sel : (Fin n → ℕ) → List (Fin n)) :
    ℕ × ℕ × List (List ℕ × ℕ) :=
  let lv := levels p sel
  let all := lv.flatten
  let dead := (lv.zipIdx.flatMap fun (lev, d) => lev.map fun l => (l, d)).filter fun (l, _) =>
    (List.finRange n).all fun i => !canStepB p (ofList l) i
  (all.length, (all.map fun l => (succB p sel l).length).sum, dead)

/-! ## Three dining philosophers -/

/-- Thread `i` waits on forks `i` and `i + 1`, then signals both; every fork has value `1`. -/
def phil : SemProgram (Fin 3) (Fin 3) :=
  ⟨fun _ => 1, fun i => [SemOp.P i, SemOp.P (i + 1), SemOp.V i, SemOp.V (i + 1)]⟩

/-- info: (75, 123, [([1, 1, 1], 3), ([4, 4, 4], 12)]) -/
#guard_msgs in
#eval report phil allSel

/-- info: (63, 75, [([1, 1, 1], 3), ([4, 4, 4], 12)]) -/
#guard_msgs in
#eval report phil (aloneSel phil)

-- Reached vectors: 75 in full, 63 reduced; edges 123 and 75.
#guard (report phil allSel).1 = 75
#guard (report phil (aloneSel phil)).1 = 63
-- The same dead vectors: the deadlock `111` at depth 3, and the end `444`.
#guard (report phil allSel).2.2 = (report phil (aloneSel phil)).2.2
#guard (report phil allSel).2.2 = [([1, 1, 1], 3), ([4, 4, 4], 12)]

/-! ## The worked example of a literature report -/

/-- Locks `a, b, c` as semaphores `0, 1, 2` of value `1`; acquire waits, release signals. -/
def packet : SemProgram (Fin 3) (Fin 3) :=
  ⟨fun _ => 1, ![[SemOp.P 0, SemOp.P 1, SemOp.V 1, SemOp.V 0],
    [SemOp.P 1, SemOp.P 0, SemOp.V 0, SemOp.V 1], [SemOp.P 2, SemOp.V 2]]⟩

/-- The report's reduction: the private thread `2` alone while it has steps left. -/
def packetSel (x : Fin 3 → ℕ) : List (Fin 3) := if x 2 < 2 then [2] else List.finRange 3

/-- info: (57, 104, [([1, 1, 2], 4), ([4, 4, 2], 10)]) -/
#guard_msgs in
#eval report packet allSel

/-- info: (21, 24, [([1, 1, 2], 4), ([4, 4, 2], 10)]) -/
#guard_msgs in
#eval report packet packetSel

/-- info: (19, 20, [([1, 1, 2], 4), ([4, 4, 2], 10)]) -/
#guard_msgs in
#eval report packet (aloneSel packet)

-- The reported counts (57 vectors and 104 edges in full, 21 and 24 private first) agree; the
-- test of `aloneSel` also selects a thread about to signal, hence 19 and 20.
#guard (report packet allSel).1 = 57
#guard (report packet packetSel).1 = 21
#guard (report packet (aloneSel packet)).1 = 19
-- The same dead vectors: the deadlock `112` at depth 4, and the end `442`.
#guard (report packet allSel).2.2 = (report packet packetSel).2.2
#guard (report packet allSel).2.2 = (report packet (aloneSel packet)).2.2
#guard (report packet allSel).2.2 = [([1, 1, 2], 4), ([4, 4, 2], 10)]

/-! ## At the origin of the philosophers, in the kernel -/

/-- No thread passes the test at the origin, and no thread is closed alone there. -/
theorem phil_origin : ∀ i, aloneB phil 0 i = false ∧ ¬ phil.Closed 0 {i} := by
  intro i
  rw [closed_singleton_iff]
  revert i
  unfold aloneB canStepB phil next Later
  decide +kernel

end SemProgram

end Minerva.Process.Cubes

/-- info: 'Minerva.Process.Cubes.SemProgram.closed_of_aloneB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.SemProgram.closed_of_aloneB

/-- info: 'Minerva.Process.Cubes.SemProgram.selected_of_aloneSel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.SemProgram.selected_of_aloneSel

/-- info: 'Minerva.Process.Cubes.SemProgram.closed_singleton_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.SemProgram.closed_singleton_iff

/-- info: 'Minerva.Process.Cubes.SemProgram.phil_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.SemProgram.phil_origin
