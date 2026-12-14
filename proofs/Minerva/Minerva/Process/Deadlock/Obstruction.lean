import Minerva.Process.Deadlock.Locks
import Minerva.Process.Deadlock.Join

/-!
# Obstructions: leak-waits and impossible join obligations

## The question

`Locks.deadlockFree_iff_no_waitCycle` reads deadlock freedom off wait-for cycles,
but only for `WF` and `Balanced` programs. A forgotten guard breaks `Balanced`.
What is the exact verdict when balance fails? For one-use joins, which static
shapes force every execution to end stuck?

## What the module owns

* `Locks.LeakWait`: a thread waits at an acquire of a lock whose holder has
  finished, a leaked guard with a waiter. It persists along every step
  (`LeakWait.step`, `LeakWait.reach`), so no state reachable from it is final
  (`LeakWait.never_final`), and it leads to a stuck state
  (`LeakWait.closure_stuck`).
* `Locks.deadlockFree_iff_no_obstruction`: for `WF` programs, deadlock freedom
  holds exactly when no reachable state has a wait-for cycle or a leak-wait. The
  theorem drops `Balanced`. `Balanced` only excludes the leak-wait
  (`Tracks.not_leakWait`); the leak half of `terminal_cycle_or_leak` covers the
  unbalanced side. `WF` stays: an unowned release is stuck with neither
  obstruction (`ObstructionExamples.unowned_needs_wf`).
* `Obstruction.MaximalStuck`: every reachable terminal state is stuck. In lock
  and join systems every step consumes one operation, so the rank strictly
  decreases and no execution is infinite (`Locks.mustComplete`,
  `Join.mustComplete`). Every maximal execution therefore ends at a reachable
  terminal state, and "every maximal execution is stuck" is the same statement as
  `MaximalStuck`.
* `Join.shared_target_stuck`: a completion named by two join operations anywhere
  in the scripts (`¬JoinLinear`) forces every maximal execution stuck.
  `Join.static_join_cycle_stuck`: a cycle in the static join graph (an edge
  `i → t` for each `join t` in the script of `i`, a self-join included) does the
  same. Neither theorem has a premise on releases or guards.
* The pins are in `ObstructionExamples`.

## Non-claims

These are closed model theorems over the script semantics of `Locks` and `Join`.
They make no claim about a Rust source program, `JoinHandle`, panic, or
unwinding. The join theorems give only the sufficient half T9
statement. The converse for lock-free scripts and the complexity of stuck
reachability are not mechanized here.

There is no leak-inclusive verdict for mixed scripts. `Join.terminal_cycle_or_leak`
needs `JoinLinear`. Without it, a join on a spent completion blocks with no
`WaitsFor` edge, because the join arm of `WaitsFor` needs an unfinished target.
A mixed verdict thus needs a third obstruction beside the cycle and the
leak-wait.

The `Process.lean` root does not import this module, as it does not import
`Transfer` or the `Receipt*` modules. The `Minerva.Process.*` glob builds it,
and `module-guard-counts.tsv` enrols it.

## Citations

The audit, 7 November 2026: T3 (the leak-inclusive equivalence) and T9
(impossible completion obligations). The cycle form for transactions that release
their locks is Yannakakis, Papadimitriou and Kung, "Locking policies: safety and
freedom from deadlock", FOCS 1979, §7, p. 294. The leak alternative is a
deduction over our semantics, not a quotation.
-/

namespace Minerva.Process.Deadlock

open MinervaOrder.Spine

namespace Obstruction

variable {S A : Type*} {T : LTS S A} {final : S → Prop} {s : S}

/-- Every terminal state reachable from the root is stuck. -/
def MaximalStuck (T : LTS S A) (final : S → Prop) (s : S) : Prop :=
  ∀ ⦃t⦄, T.Reach s t → T.Terminal t → Stuck T final t

/-- When no reachable state is final, every maximal execution ends stuck. -/
theorem maximalStuck_of_never_final (h : T.interior (fun t => ¬final t) s) :
    MaximalStuck T final s :=
  fun _ ht hterm => ⟨hterm, h ht⟩

/-- Under termination, `MaximalStuck` gives a reachable stuck state. -/
theorem MaximalStuck.closure_stuck (h : MaximalStuck T final s) (hs : T.MustComplete s) :
    T.closure (Stuck T final) s := by
  obtain ⟨z, hz, hterm⟩ := hs.hasCompletion
  exact ⟨z, hz, h hz hterm⟩

end Obstruction

/-! ## Leak-waits in lock systems -/

namespace Locks

variable {L Θ : Type*}

/-- A thread waits at an acquire of a lock whose holder has finished: a leaked guard
with a waiter. -/
def LeakWait (s : State L Θ) : Prop :=
  ∃ i j, WaitsFor s i j ∧ s.program j = []

instance instDecidableWaitsFor [DecidableEq Θ] (s : State L Θ) (i j : Θ) :
    Decidable (WaitsFor s i j) :=
  match h : s.program i with
  | [] => isFalse (by rintro ⟨l, r, hp, -⟩; rw [h] at hp; cases hp)
  | .release _ :: _ => isFalse (by rintro ⟨l, r, hp, -⟩; rw [h] at hp; cases hp)
  | .acquire l :: r =>
      if hl : s.holder l = some j then isTrue ⟨l, r, h, hl⟩
      else isFalse (by
        rintro ⟨l', r', hp, hl'⟩
        rw [h, List.cons.injEq, Op.acquire.injEq] at hp
        exact hl (hp.1 ▸ hl'))

instance instDecidableLeakWait [Fintype Θ] [DecidableEq Θ] (s : State L Θ) :
    Decidable (LeakWait s) := by
  unfold LeakWait
  infer_instance

section Rule

variable [DecidableEq L] [DecidableEq Θ]

/-- A leak-wait survives every step: the finished holder never releases, and the
waiter cannot pass its acquire. -/
theorem LeakWait.step {s t : State L Θ} {k : Θ} (hw : LeakWait s) (h : system.step s k t) :
    LeakWait t := by
  obtain ⟨i, j, ⟨l, r, hi, hl⟩, hj⟩ := hw
  rcases fire_eq_some_iff.mp h with ⟨m, rest, hk, hfree, rfl⟩ | ⟨m, rest, hk, hheld, rfl⟩
  · have hki : i ≠ k := by
      rintro rfl
      rw [hi, List.cons.injEq, Op.acquire.injEq] at hk
      rw [← hk.1, hl] at hfree
      cases hfree
    have hkj : j ≠ k := by
      rintro rfl
      rw [hj] at hk
      cases hk
    have hlm : l ≠ m := by
      rintro rfl
      rw [hl] at hfree
      cases hfree
    exact ⟨i, j, ⟨l, r, by simp [Function.update_of_ne hki, hi],
      by simp [Function.update_of_ne hlm, hl]⟩, by simp [Function.update_of_ne hkj, hj]⟩
  · have hki : i ≠ k := by
      rintro rfl
      rw [hi] at hk
      cases hk
    have hkj : j ≠ k := by
      rintro rfl
      rw [hj] at hk
      cases hk
    have hlm : l ≠ m := by
      rintro rfl
      rw [hl, Option.some.injEq] at hheld
      exact hkj hheld
    exact ⟨i, j, ⟨l, r, by simp [Function.update_of_ne hki, hi],
      by simp [Function.update_of_ne hlm, hl]⟩, by simp [Function.update_of_ne hkj, hj]⟩

/-- A leak-wait survives every execution. -/
theorem LeakWait.reach {s t : State L Θ} (hw : LeakWait s) (h : system.Reach s t) :
    LeakWait t := by
  induction h with
  | refl => exact hw
  | tail _ hm ih =>
    obtain ⟨k, hk⟩ := hm
    exact ih.step hk

omit [DecidableEq L] [DecidableEq Θ] in
/-- A state with a leak-wait is not final. -/
theorem LeakWait.not_final {s : State L Θ} (hw : LeakWait s) : ¬Final s := by
  obtain ⟨i, -, ⟨l, r, hi, -⟩, -⟩ := hw
  intro hfinal
  rw [hfinal i] at hi
  cases hi

/-- No state reachable from a leak-wait is final. -/
theorem LeakWait.never_final {s : State L Θ} (hw : LeakWait s) :
    system.interior (fun t => ¬Final t) s :=
  fun _ ht => (hw.reach ht).not_final

/-- A leak-wait leads to a stuck state. -/
theorem LeakWait.closure_stuck [Fintype Θ] {s : State L Θ} (hw : LeakWait s) :
    system.closure (Stuck system Final) s := by
  obtain ⟨z, hz, hterm⟩ := (mustComplete s).hasCompletion
  exact ⟨z, hz, hterm, (hw.reach hz).not_final⟩

/-- Deadlock freedom excludes a reachable leak-wait, with no premise on programs. -/
theorem no_leakWait_of_deadlockFree [Fintype Θ] {s : State L Θ}
    (h : DeadlockFree system Final s) : system.interior (fun t => ¬LeakWait t) s := by
  intro t ht hw
  obtain ⟨z, hz, hstuck⟩ := hw.closure_stuck
  exact (deadlockFree_iff_not_closure_stuck.mp h) ⟨z, ht.trans hz, hstuck⟩

omit [DecidableEq Θ] in
/-- `Balanced` excludes a leak-wait at every tracked state. This is all that balance
contributes to `deadlockFree_iff_no_waitCycle`. -/
theorem Tracks.not_leakWait {P : Θ → List (Op L)} (bal : Balanced P) {s : State L Θ}
    (hs : Tracks P s) : ¬LeakWait s := by
  rintro ⟨-, j, ⟨l, -, -, hl⟩, hj⟩
  exact hs.not_holder_of_finished bal hj l hl

/-- A reachable stuck state of a `WF` system carries a wait-for cycle or a leak-wait. -/
theorem stuck_obstruction [Finite Θ] {P : Θ → List (Op L)} (wf : WF P) {s : State L Θ}
    (hreach : system.Reach (root P) s) (hstuck : Stuck system Final s) :
    WaitCycle s ∨ LeakWait s := by
  obtain ⟨i, hi⟩ : ∃ i, s.program i ≠ [] := by
    by_contra h
    exact hstuck.2 fun i => by simpa using (not_exists.mp h) i
  rcases terminal_cycle_or_leak wf hreach hstuck.1 hi with ⟨j, -, hj⟩ | ⟨j, hij, hj⟩
  · exact Or.inl ⟨j, hj⟩
  · obtain ⟨k, -, hkj⟩ := Relation.TransGen.tail'_iff.mp hij
    exact Or.inr ⟨k, j, hkj, hj⟩

/-- For `WF` programs, deadlock freedom is exactly the absence of a reachable wait-for
cycle and of a reachable leak-wait. There is no `Balanced` premise. -/
theorem deadlockFree_iff_no_obstruction [Fintype Θ] {P : Θ → List (Op L)} (wf : WF P) :
    DeadlockFree system Final (root P) ↔
      system.interior (fun t => ¬WaitCycle t ∧ ¬LeakWait t) (root P) := by
  refine ⟨fun h t ht => ⟨no_waitCycle_of_deadlockFree h ht, no_leakWait_of_deadlockFree h ht⟩,
    fun h => ?_⟩
  rw [deadlockFree_iff_not_closure_stuck]
  rintro ⟨s, hs, hstuck⟩
  rcases stuck_obstruction wf hs hstuck with hc | hw
  · exact (h hs).1 hc
  · exact (h hs).2 hw

end Rule

end Locks

/-! ## Impossible completion obligations in join scripts -/

namespace Join

variable {L Θ : Type*}

/-- The number of join operations on `j` in the whole script family. -/
def joinCount [Fintype Θ] [DecidableEq L] [DecidableEq Θ] (P : Θ → List (Op L Θ)) (j : Θ) :
    ℕ :=
  ∑ i, (P i).count (.join j)

/-- The static join graph: an edge `i → t` for each `join t` in the script of `i`. -/
def JoinEdge (P : Θ → List (Op L Θ)) (i t : Θ) : Prop :=
  Op.join t ∈ P i

/-- The static join graph has a cycle. A self-join is a cycle of length one. -/
def JoinCycle (P : Θ → List (Op L Θ)) : Prop :=
  ∃ j, Relation.TransGen (JoinEdge P) j j

section Rule

variable [DecidableEq L] [DecidableEq Θ]

omit [DecidableEq L] [DecidableEq Θ] in
private theorem sum_update_add [Fintype Θ] [DecidableEq Θ] {β : Type*} (p : Θ → β) (k : Θ)
    (b : β) (f : β → ℕ) :
    (∑ i, f (Function.update p k b i)) + f (p k) = (∑ i, f (p i)) + f b := by
  have h1 := Finset.add_sum_erase Finset.univ (fun i => f (Function.update p k b i))
    (Finset.mem_univ k)
  have h2 := Finset.add_sum_erase Finset.univ (fun i => f (p i)) (Finset.mem_univ k)
  have h3 : ∑ i ∈ Finset.univ.erase k, f (Function.update p k b i) =
      ∑ i ∈ Finset.univ.erase k, f (p i) :=
    Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  simp only [Function.update_self] at h1
  omega

omit [DecidableEq L] [DecidableEq Θ] in
private theorem count_join_targets [DecidableEq L] [DecidableEq Θ] (j : Θ) :
    ∀ u : List (Op L Θ), (join_targets u).count j = u.count (.join j)
  | [] => rfl
  | .acquire _ :: rest => by simp [join_targets, count_join_targets j rest]
  | .release _ :: rest => by simp [join_targets, count_join_targets j rest]
  | .join t :: rest => by simp [join_targets, List.count_cons, count_join_targets j rest]

/-- Pending joins on `j` plus its spent completion equal the static count. -/
private theorem pending_add_joined [Fintype Θ] {P : Θ → List (Op L Θ)} {s : State L Θ}
    (h : system.Reach (root P) s) (j : Θ) :
    (∑ i, (s.program i).count (.join j)) + (if s.joined j = true then 1 else 0) =
      joinCount P j := by
  induction h with
  | refl => simp [root, joinCount]
  | @tail s' t' _ hm ih =>
    obtain ⟨k, hk⟩ := hm
    have := sum_update_add s'.program k
    rcases fire_eq_some_iff.mp hk with ⟨l, rest, hprog, -, rfl⟩ |
      ⟨l, rest, hprog, -, rfl⟩ | ⟨t, rest, hprog, -, hfresh, rfl⟩
    · have := this rest (fun w : List (Op L Θ) => w.count (.join j))
      simp only [hprog, List.count_cons, beq_iff_eq, reduceCtorEq, if_false, Nat.add_zero] at this
      simp only at ih ⊢
      omega
    · have := this rest (fun w : List (Op L Θ) => w.count (.join j))
      simp only [hprog, List.count_cons, beq_iff_eq, reduceCtorEq, if_false, Nat.add_zero] at this
      simp only at ih ⊢
      omega
    · have := this rest (fun w : List (Op L Θ) => w.count (.join j))
      simp only [hprog, List.count_cons, beq_iff_eq, Op.join.injEq] at this
      by_cases htj : t = j
      · subst htj
        simp only [hfresh, Bool.false_eq_true, if_false, Nat.add_zero, if_true] at ih this
        simp only [Function.update_self, if_true]
        omega
      · simp only [htj, if_false, Nat.add_zero] at this
        simp only [Function.update_of_ne (Ne.symm htj)]
        omega

/-- A reachable final state spends each completion at most once. -/
theorem joinCount_le_one_of_final [Fintype Θ] {P : Θ → List (Op L Θ)} {s : State L Θ}
    (h : system.Reach (root P) s) (hfinal : Final s) (j : Θ) : joinCount P j ≤ 1 := by
  have := pending_add_joined h j
  simp only [show ∀ i, s.program i = [] from hfinal, List.count_nil, Finset.sum_const_zero,
    Nat.zero_add] at this
  split at this <;> omega

/-- A family with at most one join on each completion is `JoinLinear`. -/
theorem joinLinear_of_joinCount_le_one [Fintype Θ] {P : Θ → List (Op L Θ)}
    (h : ∀ j, joinCount P j ≤ 1) : JoinLinear P := by
  have single : ∀ i j, (P i).count (.join j) ≤ joinCount P j := fun i j =>
    Finset.single_le_sum (f := fun i => (P i).count (.join j)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  refine ⟨fun i => List.nodup_iff_count_le_one.mpr fun j => ?_, fun i k hik j hi hk => ?_⟩
  · rw [count_join_targets]
    exact (single i j).trans (h j)
  · have hi' := List.count_pos_iff.mpr hi
    have hk' := List.count_pos_iff.mpr hk
    rw [count_join_targets] at hi' hk'
    have hpair : (P i).count (.join j) + (P k).count (.join j) ≤ joinCount P j := by
      rw [← Finset.sum_pair hik (f := fun i => (P i).count (.join j))]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have := h j
    omega

/-- A completion named by two join operations anywhere in the scripts makes every
reachable state non-final. -/
theorem not_final_of_not_joinLinear [Fintype Θ] {P : Θ → List (Op L Θ)}
    (h : ¬JoinLinear P) : system.interior (fun t => ¬Final t) (root P) :=
  fun _ hs hfinal => h (joinLinear_of_joinCount_le_one (joinCount_le_one_of_final hs hfinal))

/-- T9, shared targets: every maximal execution of a family rejected by `JoinLinear` is
stuck. -/
theorem shared_target_stuck [Fintype Θ] {P : Θ → List (Op L Θ)} (h : ¬JoinLinear P) :
    Obstruction.MaximalStuck system Final (root P) :=
  Obstruction.maximalStuck_of_never_final (not_final_of_not_joinLinear h)

/-- A family rejected by `JoinLinear` reaches a stuck state. -/
theorem shared_target_closure_stuck [Fintype Θ] {P : Θ → List (Op L Θ)}
    (h : ¬JoinLinear P) : system.closure (Stuck system Final) (root P) :=
  (shared_target_stuck h).closure_stuck (mustComplete _)

/-- An executed join of the current state belongs to an executed join of the previous
state, or it is the join that the step fires. -/
private theorem executed_join_step {P : Θ → List (Op L Θ)} {s t : State L Θ} {k i x : Θ}
    (hs : Tracks P s) (h : system.step s k t) {u : List (Op L Θ)}
    (hP : P i = u ++ t.program i) (hx : Op.join x ∈ u) :
    (∃ u₀, P i = u₀ ++ s.program i ∧ Op.join x ∈ u₀) ∨
      (i = k ∧ ∃ rest, s.program k = .join x :: rest) := by
  obtain ⟨op, rest, hk, ht⟩ : ∃ op rest, s.program k = op :: rest ∧
      t.program = Function.update s.program k rest := by
    rcases fire_eq_some_iff.mp h with ⟨l, rest, hk, -, rfl⟩ |
      ⟨l, rest, hk, -, rfl⟩ | ⟨j, rest, hk, -, -, rfl⟩ <;> exact ⟨_, rest, hk, rfl⟩
  by_cases hik : i = k
  · subst hik
    obtain ⟨u₀, hP₀, -⟩ := hs.program i
    rw [ht, Function.update_self] at hP
    rw [hk] at hP₀
    have hu : u = u₀ ++ [op] :=
      List.append_cancel_right (hP.symm.trans (by simpa using hP₀))
    rw [hu, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact Or.inl ⟨u₀, by rw [hP₀, hk], hx⟩
    · exact Or.inr ⟨rfl, rest, hk⟩
  · rw [ht, Function.update_of_ne hik] at hP
    exact Or.inl ⟨u, hP, hx⟩

/-- Executed joins admit a strictly decreasing stamp: each target is stamped below every
thread that joined it. -/
private theorem stamp_of_reach [Fintype Θ] {P : Θ → List (Op L Θ)} {s : State L Θ}
    (h : system.Reach (root P) s) :
    ∃ τ : Θ → ℕ, ∀ i u x, P i = u ++ s.program i → Op.join x ∈ u → τ x < τ i := by
  induction h with
  | refl =>
    refine ⟨fun _ => 0, fun i u x hP hx => ?_⟩
    have hlen := congrArg List.length hP
    simp only [root, List.length_append] at hlen
    have : u = [] := List.length_eq_zero_iff.mp (by omega)
    simp [this] at hx
  | @tail s t hreach hm ih =>
    obtain ⟨τ, hτ⟩ := ih
    obtain ⟨k, hk⟩ := hm
    have hs := tracks_of_reach hreach
    have hjf := joinedFinished_reach hreach
    -- The firing thread is unfinished, so no executed join names it.
    have hkbusy : s.program k ≠ [] := by
      intro hnil
      change fire s k = some t at hk
      simp [fire, hnil] at hk
    have hfinished : ∀ i u x, P i = u ++ s.program i → Op.join x ∈ u → s.program x = [] :=
      fun i u x hP hx => hjf x ((hs.joined x).mpr ⟨i, u, hP, hx⟩)
    refine ⟨Function.update τ k ((∑ i, τ i) + 1), fun i u x hP hx => ?_⟩
    have hle : τ x ≤ ∑ i, τ i :=
      Finset.single_le_sum (f := τ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
    rcases executed_join_step hs hk hP hx with ⟨u₀, hP₀, hx₀⟩ | ⟨rfl, rest, hkx⟩
    · have hxk : x ≠ k := fun hxk => hkbusy (hxk ▸ hfinished i u₀ x hP₀ hx₀)
      rw [Function.update_of_ne hxk]
      by_cases hik : i = k
      · subst hik
        rw [Function.update_self]
        omega
      · rw [Function.update_of_ne hik]
        exact hτ i u₀ x hP₀ hx₀
    · have hxk : x ≠ i := by
        rintro rfl
        rcases fire_eq_some_iff.mp hk with ⟨l, r, hp, -⟩ | ⟨l, r, hp, -⟩ |
          ⟨j, r, hp, hdone, -⟩
        · rw [hkx] at hp; cases hp
        · rw [hkx] at hp; cases hp
        · rw [hkx, List.cons.injEq, Op.join.injEq] at hp
          rw [← hp.1] at hdone
          exact hkbusy hdone
      rw [Function.update_of_ne hxk, Function.update_self]
      omega

/-- A cycle in the static join graph makes every reachable state non-final. -/
theorem not_final_of_joinCycle [Fintype Θ] {P : Θ → List (Op L Θ)} (h : JoinCycle P) :
    system.interior (fun t => ¬Final t) (root P) := by
  intro s hs hfinal
  obtain ⟨τ, hτ⟩ := stamp_of_reach hs
  have edge : ∀ i x, JoinEdge P i x → τ x < τ i := fun i x hx =>
    hτ i (P i) x (by rw [hfinal i, List.append_nil]) hx
  have chain : ∀ a b, Relation.TransGen (JoinEdge P) a b → τ b < τ a := by
    intro a b hab
    induction hab with
    | single hab => exact edge _ _ hab
    | tail _ hbc ih => exact (edge _ _ hbc).trans ih
  obtain ⟨j, hj⟩ := h
  exact lt_irrefl _ (chain j j hj)

/-- T9, static join cycles: every maximal execution of a family whose static join graph
has a cycle is stuck. -/
theorem static_join_cycle_stuck [Fintype Θ] {P : Θ → List (Op L Θ)} (h : JoinCycle P) :
    Obstruction.MaximalStuck system Final (root P) :=
  Obstruction.maximalStuck_of_never_final (not_final_of_joinCycle h)

end Rule

end Join

end Minerva.Process.Deadlock

/-- info: 'Minerva.Process.Deadlock.Obstruction.maximalStuck_of_never_final' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Obstruction.maximalStuck_of_never_final

/-- info: 'Minerva.Process.Deadlock.Obstruction.MaximalStuck.closure_stuck' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Obstruction.MaximalStuck.closure_stuck

/-- info: 'Minerva.Process.Deadlock.Locks.LeakWait.step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.LeakWait.step

/-- info: 'Minerva.Process.Deadlock.Locks.LeakWait.reach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.LeakWait.reach

/-- info: 'Minerva.Process.Deadlock.Locks.LeakWait.not_final' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.LeakWait.not_final

/-- info: 'Minerva.Process.Deadlock.Locks.LeakWait.never_final' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.LeakWait.never_final

/-- info: 'Minerva.Process.Deadlock.Locks.LeakWait.closure_stuck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.LeakWait.closure_stuck

/-- info: 'Minerva.Process.Deadlock.Locks.no_leakWait_of_deadlockFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.no_leakWait_of_deadlockFree

/-- info: 'Minerva.Process.Deadlock.Locks.Tracks.not_leakWait' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.Tracks.not_leakWait

/-- info: 'Minerva.Process.Deadlock.Locks.stuck_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.stuck_obstruction

/-- info: 'Minerva.Process.Deadlock.Locks.deadlockFree_iff_no_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.deadlockFree_iff_no_obstruction

/-- info: 'Minerva.Process.Deadlock.Join.joinCount_le_one_of_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.joinCount_le_one_of_final

/-- info: 'Minerva.Process.Deadlock.Join.joinLinear_of_joinCount_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.joinLinear_of_joinCount_le_one

/-- info: 'Minerva.Process.Deadlock.Join.not_final_of_not_joinLinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.not_final_of_not_joinLinear

/-- info: 'Minerva.Process.Deadlock.Join.shared_target_stuck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.shared_target_stuck

/-- info: 'Minerva.Process.Deadlock.Join.shared_target_closure_stuck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.shared_target_closure_stuck

/-- info: 'Minerva.Process.Deadlock.Join.not_final_of_joinCycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.not_final_of_joinCycle

/-- info: 'Minerva.Process.Deadlock.Join.static_join_cycle_stuck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.static_join_cycle_stuck
