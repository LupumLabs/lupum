import Minerva.Process.Deadlock.History
import Minerva.Process.Deadlock.Bound

/-!
# Acquisition-history exhibits

Pins for `Deadlock.History`. Locks are `Fin 3`; write A, B, C for 0, 1, 2.

* The triple (prompt K7): `+A +B -B`, `+B +C -C`, `+C +A -A`. Each pair of end points
  passes AH and is reachable; the triple union is the cycle A → B → C → A, so the
  triple end is unreachable. The program reaches 35 states, decided by `Covers`.
* X and X' (`R:145`): with Y = `+B +A -A +C -C -B` stopped after three operations, X =
  `+A +C -C -A` stopped after one and X' = `+A +B -B +C -C -A` stopped after three have
  the same held set {A} and request C. (X, Y) is reachable; (X', Y) is not, because X'
  adds A → B to the edge B → A of Y.
* The 17-state pair, an excluded shape: T0 = `+B +A -B -A`, T1 = `+A +B -A -B` is not
  `Nested`. At (3, 3) the held sets {A} and {B} are disjoint and both histories are
  empty, yet the tuple is unreachable, and the program is stuck. Sufficiency of AH
  needs `Nested`. The pair is `NoReacquire` and `Balanced`; only `Nested` fails.
* The re-acquire, an excluded shape: `+A +A -A` is `Nested` and `WF`, not
  `NoReacquire`. Its end tuple passes the AH test and is unreachable: `WF` does not
  replace `NoReacquire`.

The pins are decided by `decide` in the kernel; no pin uses `native_decide`. These are
semantic witnesses, not claims about a Rust source program.
-/

namespace Minerva.Process.Deadlock.HistoryExamples

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks
open Minerva.Process.Deadlock.Reduction
open Minerva.Process.Deadlock.History

/-! ## The triple -/

/-- `+A +B -B`, `+B +C -C`, `+C +A -A`. -/
abbrev triple : Fin 3 → List (Op (Fin 3))
  | 0 => [.acquire 0, .acquire 1, .release 1]
  | 1 => [.acquire 1, .acquire 2, .release 2]
  | 2 => [.acquire 2, .acquire 0, .release 0]

/-- The end of threads `i` and `j`; the third thread stays at its start. -/
abbrev pairEnd (i j : Fin 3) : Fin 3 → List (Op (Fin 3)) :=
  fun t => if t = i ∨ t = j then triple t else []

theorem triple_shape : Nested triple ∧ NoReacquire triple := by decide

private theorem pre_pairEnd (i j : Fin 3) : ∀ t, ∃ r, triple t = pairEnd i j t ++ r := by
  intro t
  by_cases h : t = i ∨ t = j
  · exact ⟨[], by simp [h]⟩
  · exact ⟨triple t, by simp [h]⟩

/-- Each pair of end points passes AH, so each pair is jointly reachable. -/
theorem triple_pairs_reachable :
    Reaches triple (pairEnd 0 1) ∧ Reaches triple (pairEnd 1 2) ∧ Reaches triple (pairEnd 0 2) := by
  refine ⟨?_, ?_, ?_⟩
  · refine (reaches_iff triple_shape.1 triple_shape.2 (pre_pairEnd 0 1)).mpr
      ⟨by decide, acyclic_of_rank (fun l => l.val) (by decide)⟩
  · refine (reaches_iff triple_shape.1 triple_shape.2 (pre_pairEnd 1 2)).mpr
      ⟨by decide, acyclic_of_rank (fun l => (l.val + 2) % 3) (by decide)⟩
  · refine (reaches_iff triple_shape.1 triple_shape.2 (pre_pairEnd 0 2)).mpr
      ⟨by decide, acyclic_of_rank (fun l => (l.val + 1) % 3) (by decide)⟩

/-- The triple union is the cycle A → B → C → A, so the triple end is unreachable. -/
theorem triple_unreachable :
    HeldDisjoint triple ∧ ¬Acyclic triple ∧ ¬Reaches triple triple := by
  have hcyc : ¬Acyclic triple := by
    intro h
    have h01 : HistU triple 0 1 := by decide
    have h12 : HistU triple 1 2 := by decide
    have h20 : HistU triple 2 0 := by decide
    exact h 0 (.tail (.tail (.single h01) h12) h20)
  refine ⟨by decide, hcyc, fun h => hcyc ?_⟩
  exact ((reaches_iff triple_shape.1 triple_shape.2 fun i => ⟨[], by simp⟩).mp h).2

/-- One schedule for each reachable state of the triple. -/
abbrev tripleSchedules : List (List (Fin 3)) :=
  [[], [2], [1], [0], [2, 2], [1, 2], [1, 1], [0, 2], [0, 1], [0, 0], [2, 2, 2], [1, 2, 2],
    [1, 1, 1], [0, 1, 2], [0, 1, 1], [0, 0, 2], [0, 0, 0], [1, 2, 2, 2], [1, 1, 1, 2],
    [2, 2, 2, 0], [0, 1, 1, 1], [0, 0, 0, 2], [0, 0, 0, 1], [1, 1, 1, 2, 2], [1, 2, 2, 2, 0],
    [0, 1, 1, 1, 2], [2, 2, 2, 0, 0], [0, 0, 0, 1, 2], [0, 0, 0, 1, 1], [1, 1, 1, 2, 2, 2],
    [2, 2, 2, 0, 0, 0], [0, 0, 0, 1, 1, 1], [1, 1, 1, 2, 2, 2, 0], [2, 2, 2, 0, 0, 0, 1],
    [0, 0, 0, 1, 1, 1, 2]]

/-- The triple reaches exactly 35 states. -/
theorem triple_reachable_card :
    {s : State (Fin 3) (Fin 3) | system.Reach (root triple) s}.ncard = 35 := by
  rw [reachable_ncard_eq (W := tripleSchedules) (by decide)]
  decide

/-! ## X and X' -/

/-- Y = `+B +A -A +C -C -B`. -/
abbrev wordY : List (Op (Fin 3)) :=
  [.acquire 1, .acquire 0, .release 0, .acquire 2, .release 2, .release 1]

/-- X = `+A +C -C -A` beside Y. -/
abbrev progX : Fin 2 → List (Op (Fin 3))
  | 0 => [.acquire 0, .acquire 2, .release 2, .release 0]
  | 1 => wordY

/-- X' = `+A +B -B +C -C -A` beside Y. -/
abbrev progX' : Fin 2 → List (Op (Fin 3))
  | 0 => [.acquire 0, .acquire 1, .release 1, .acquire 2, .release 2, .release 0]
  | 1 => wordY

/-- X after one operation and X' after three have one coarse type: held set {A}, request
C. -/
theorem x_coarse_type :
    held ((progX 0).take 1) = {0} ∧ (progX 0)[1]? = some (.acquire 2) ∧
      held ((progX' 0).take 3) = {0} ∧ (progX' 0)[3]? = some (.acquire 2) := by
  decide

/-- (X, Y) is reachable at (1, 3); (X', Y) is unreachable at (3, 3). -/
theorem x_pin :
    JointlyReachable progX ![1, 3] ∧ ¬JointlyReachable progX' ![3, 3] := by
  have hX : Nested progX ∧ NoReacquire progX := by decide
  have hX' : Nested progX' ∧ NoReacquire progX' := by decide
  refine ⟨(jointlyReachable_iff hX.1 hX.2 _).mpr
    ⟨by decide, acyclic_of_rank (fun l => 2 - l.val) (by decide)⟩, fun h => ?_⟩
  have hab : HistU (fun i => (progX' i).take (![3, 3] i)) 0 1 := by decide
  have hba : HistU (fun i => (progX' i).take (![3, 3] i)) 1 0 := by decide
  exact ((jointlyReachable_iff hX'.1 hX'.2 _).mp h).2 0 (.tail (.single hab) hba)

/-! ## The 17-state pair: an excluded shape -/

/-- T0 = `+B +A -B -A`, T1 = `+A +B -A -B`. -/
abbrev pair17 : Fin 2 → List (Op (Fin 3))
  | 0 => [.acquire 1, .acquire 0, .release 1, .release 0]
  | 1 => [.acquire 0, .acquire 1, .release 0, .release 1]

/-- One schedule for each reachable state of `pair17`. -/
abbrev pair17Schedules : List (List (Fin 2)) :=
  [[], [1], [0], [1, 1], [0, 1], [0, 0], [1, 1, 1], [0, 0, 0], [1, 1, 1, 1], [0, 0, 0, 0],
    [1, 1, 1, 1, 0], [0, 0, 0, 0, 1], [1, 1, 1, 1, 0, 0], [0, 0, 0, 0, 1, 1],
    [1, 1, 1, 1, 0, 0, 0], [0, 0, 0, 0, 1, 1, 1], [0, 0, 0, 0, 1, 1, 1, 1]]

/-- The pair is not `Nested`. At (3, 3) it passes the AH test, yet the tuple is
unreachable. It reaches 17 states and a stuck state at (1, 1). -/
theorem pair17_excluded :
    ¬Nested pair17 ∧ NoReacquire pair17 ∧ Balanced pair17 ∧
      HeldDisjoint (fun i => (pair17 i).take (![3, 3] i)) ∧
      Acyclic (fun i => (pair17 i).take (![3, 3] i)) ∧
      ¬JointlyReachable pair17 ![3, 3] ∧
      {s : State (Fin 3) (Fin 2) | system.Reach (root pair17) s}.ncard = 17 ∧
      system.closure (Stuck system Final) (root pair17) := by
  have hW : Covers pair17 pair17Schedules := by decide
  refine ⟨by decide, by decide, (show ∀ i, held (pair17 i) = ∅ by decide), by decide,
    acyclic_of_rank (fun _ => 0) (by decide), ?_, ?_, ?_⟩
  · rintro ⟨s, hs, hp⟩
    have hv : remaining s ∈ remaining '' {s | system.Reach (root pair17) s} := ⟨s, hs, rfl⟩
    rw [remaining_image_eq hW] at hv
    have hrem : remaining s = fun _ => 1 := by
      funext i
      have := congrArg List.length (hp i)
      simp only [List.length_append, List.length_take] at this
      simp only [remaining]
      fin_cases i <;> simp at this ⊢ <;> omega
    rw [hrem] at hv
    revert hv
    decide
  · rw [reachable_ncard_eq hW]
    decide
  · refine ⟨_, (run_path (w := [0, 1]) rfl).reach, ?_, ?_⟩
    · rw [terminal_iff]
      decide
    · unfold Final
      decide

/-! ## The re-acquire: an excluded shape -/

/-- One thread runs `+A +A -A`. -/
abbrev reacquire : Fin 1 → List (Op (Fin 3))
  | 0 => [.acquire 0, .acquire 0, .release 0]

/-- `+A +A -A` is `Nested` and `WF`, not `NoReacquire`. Its end tuple passes the AH test,
yet it is unreachable: the thread blocks at its second acquire. -/
theorem reacquire_excluded :
    Nested reacquire ∧ WF reacquire ∧ ¬NoReacquire reacquire ∧
      HeldDisjoint reacquire ∧ Acyclic reacquire ∧ ¬Reaches reacquire reacquire := by
  refine ⟨by decide, (wf_iff _).mpr (by decide), by decide, by decide,
    acyclic_of_rank (fun _ => 0) (by decide), ?_⟩
  rintro ⟨s, hs, hp⟩
  have h0 : s.program 0 = [] := by
    have := hp 0
    simp only [reacquire] at this
    have h := congrArg List.length this
    simp only [List.length_append, List.length_cons, List.length_nil] at h
    exact List.length_eq_zero_iff.mp (by omega)
  -- Every reachable state has thread `0` at one of its first two positions.
  have key : ∀ t, system.Reach (root reacquire) t →
      t = root reacquire ∨
        t = ⟨fun _ => [.acquire 0, .release 0], fun l => if l = 0 then some 0 else none⟩ := by
    intro t ht
    induction ht with
    | refl => exact Or.inl rfl
    | tail _ hm ih =>
      obtain ⟨i, hi⟩ := hm
      have hi' : fire _ i = some _ := hi
      rcases ih with rfl | rfl
      · right
        have : i = 0 := Subsingleton.elim _ _
        subst this
        have hf : fire (root reacquire) 0 = some ⟨fun _ => [.acquire 0, .release 0],
            fun l => if l = 0 then some 0 else none⟩ := by
          unfold fire
          simp only [root, reacquire]
          simp only [if_true, Option.some.injEq]
          congr 1
          · funext j; fin_cases j; rfl
          · funext l; by_cases hl : l = 0 <;> simp [Function.update, hl]
        rw [hf] at hi'
        exact (Option.some.inj hi').symm
      · have : i = 0 := Subsingleton.elim _ _
        subst this
        exact absurd hi' (by unfold fire; simp)
  rcases key s hs with rfl | rfl <;> simp [root] at h0

end Minerva.Process.Deadlock.HistoryExamples

/-- info: 'Minerva.Process.Deadlock.HistoryExamples.triple_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.HistoryExamples.triple_shape

/-- info: 'Minerva.Process.Deadlock.HistoryExamples.triple_pairs_reachable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.HistoryExamples.triple_pairs_reachable

/-- info: 'Minerva.Process.Deadlock.HistoryExamples.triple_unreachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.HistoryExamples.triple_unreachable

/-- info: 'Minerva.Process.Deadlock.HistoryExamples.triple_reachable_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.HistoryExamples.triple_reachable_card

/-- info: 'Minerva.Process.Deadlock.HistoryExamples.x_coarse_type' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.HistoryExamples.x_coarse_type

/-- info: 'Minerva.Process.Deadlock.HistoryExamples.x_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.HistoryExamples.x_pin

/-- info: 'Minerva.Process.Deadlock.HistoryExamples.pair17_excluded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.HistoryExamples.pair17_excluded

/-- info: 'Minerva.Process.Deadlock.HistoryExamples.reacquire_excluded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.HistoryExamples.reacquire_excluded
