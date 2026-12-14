import Minerva.Process.Cubes.Three

/-!
# Vector systems: counting semaphores with at most two waiters

## The question

Programs over counting semaphores, with waits `P` and signals `V` by any thread. Which of them
satisfy the top-filling axiom (`CubeAxiom`), so that with three threads the classes of runs to a
target are counted by the alternating sum over the legal cubes below it (`I2`)?

## What the module owns

* `SemOp`, `SemProgram` (initial values and one word of steps per thread), `SemProgram.delta`,
  `SemProgram.value`, `SemProgram.toVSys` (legal: inside every word, no semaphore below zero) and
  `SemProgram.TwoWaiters` (no semaphore is waited on by three threads).
* `cubeAxiom_of_twoWaiters`: at most two waiters per semaphore give `CubeAxiom`, for any finite
  type of threads. The value of `s` at `x + 1_A` is its value at `x` plus the sum over `A` of the
  effect `step p s x i` of the next step of thread `i` (`value_up`); that effect is at least `0`
  when `i` never waits on `s` (`step_nonneg`). Of three threads one does not wait on `s`, so the
  top of the cube is a legal square plus a nonnegative effect.
* `I2_of_twoWaiters`: with three threads, the count, by `I2_of_cubeAxiom_three` in `Three`.
* `waiters`, two waiters and a signaller on one semaphore of value one: `waiters_twoWaiters`, and
  `waiters_not_forward`, the forward cube axiom fails (at the origin with `a, b, c = 0, 1, 2` the
  only illegal vertex is `101`, of value `-1`), so the count here is not a case of
  `I2_of_forward`. The finite checks run in the kernel (`decide +kernel`).

## Not claimed

* `I2` for semaphore programs with more than three threads.
* The class by class form of the count (`I2Local`).
-/

namespace Minerva.Process.Cubes

/-- A step on a counting semaphore: wait or signal. -/
inductive SemOp (Sem : Type*) where
  | P (s : Sem)
  | V (s : Sem)
  deriving DecidableEq

/-- Initial values and one word of steps per thread. -/
structure SemProgram (Θ Sem : Type*) where
  init : Sem → ℕ
  word : Θ → List (SemOp Sem)

namespace SemProgram

variable {Θ Sem : Type*} [DecidableEq Θ] [DecidableEq Sem] [Fintype Θ]

/-- Signals minus waits on `s` in a word. -/
def delta (s : Sem) (l : List (SemOp Sem)) : ℤ :=
  (l.count (SemOp.V s) : ℤ) - (l.count (SemOp.P s) : ℤ)

/-- The value of `s` when thread `i` has taken `x i` steps. -/
def value (p : SemProgram Θ Sem) (s : Sem) (x : Θ → ℕ) : ℤ :=
  (p.init s : ℤ) + ∑ i, delta s ((p.word i).take (x i))

/-- Legal: inside every word, no semaphore below zero. -/
def toVSys (p : SemProgram Θ Sem) : VSys Θ :=
  ⟨fun x => (∀ i, x i ≤ (p.word i).length) ∧ ∀ s, 0 ≤ p.value s x⟩

/-- No semaphore is waited on by three threads. -/
def TwoWaiters (p : SemProgram Θ Sem) : Prop :=
  ∀ (s : Sem) (i j k : Θ), i ≠ j → j ≠ k → i ≠ k →
    ¬ (SemOp.P s ∈ p.word i ∧ SemOp.P s ∈ p.word j ∧ SemOp.P s ∈ p.word k)

/-- The effect on `s` of the next step of thread `i` at `x`. -/
def step (p : SemProgram Θ Sem) (s : Sem) (x : Θ → ℕ) (i : Θ) : ℤ :=
  delta s ((p.word i).take (x i + 1)) - delta s ((p.word i).take (x i))

theorem value_up (p : SemProgram Θ Sem) (s : Sem) (x : Θ → ℕ) (A : Finset Θ) :
    p.value s (up x A) = p.value s x + ∑ i ∈ A, p.step s x i := by
  have h : ∀ i, delta s ((p.word i).take (up x A i)) =
      delta s ((p.word i).take (x i)) + if i ∈ A then p.step s x i else 0 := by
    intro i
    unfold up step
    split_ifs <;> ring
  simp only [value, h, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
  ring

omit [DecidableEq Θ] [Fintype Θ] in
theorem step_nonneg (p : SemProgram Θ Sem) (s : Sem) (x : Θ → ℕ) (i : Θ)
    (h : SemOp.P s ∉ p.word i) : 0 ≤ p.step s x i := by
  have h0 : ∀ n, ((p.word i).take n).count (SemOp.P s) = 0 := fun n =>
    List.count_eq_zero_of_not_mem fun hm => h (List.mem_of_mem_take hm)
  have hle : ((p.word i).take (x i)).count (SemOp.V s) ≤
      ((p.word i).take (x i + 1)).count (SemOp.V s) :=
    (List.take_sublist_take_left (Nat.le_succ _)).count_le _
  simp only [step, delta, h0]
  omega

end SemProgram

open SemProgram

/-- At most two waiters per semaphore give the top-filling axiom. -/
theorem cubeAxiom_of_twoWaiters {Θ Sem : Type*} [DecidableEq Θ] [DecidableEq Sem]
    [Fintype Θ] (p : SemProgram Θ Sem) (h : p.TwoWaiters) : CubeAxiom p.toVSys := by
  intro x i j k hij hjk hik ⟨L1, V1⟩ ⟨L2, V2⟩ ⟨L3, V3⟩
  refine ⟨fun l => ?_, fun s => ?_⟩
  · have h1 := L1 l
    have h2 := L2 l
    simp only [up, Finset.mem_insert, Finset.mem_singleton] at h1 h2 ⊢
    by_cases hi : l = i
    · subst hi
      rwa [if_pos (Or.inl rfl)] at h1 ⊢
    by_cases hj : l = j
    · subst hj
      rw [if_pos (Or.inr rfl)] at h1
      rwa [if_pos (Or.inr (Or.inl rfl))]
    by_cases hk : l = k
    · subst hk
      rw [if_pos (Or.inr rfl)] at h2
      rwa [if_pos (Or.inr (Or.inr rfl))]
    rw [if_neg (by simp [hi, hj])] at h1
    rwa [if_neg (by simp [hi, hj, hk])]
  · have v1 := V1 s
    have v2 := V2 s
    have v3 := V3 s
    have hi : i ∉ ({j, k} : Finset Θ) := by simp [hij, hik]
    rw [value_up, Finset.sum_pair hij] at v1
    rw [value_up, Finset.sum_pair hik] at v2
    rw [value_up, Finset.sum_pair hjk] at v3
    rw [value_up, Finset.sum_insert hi, Finset.sum_pair hjk]
    by_cases hpi : SemOp.P s ∈ p.word i
    · by_cases hpj : SemOp.P s ∈ p.word j
      · have hpk : SemOp.P s ∉ p.word k := fun hpk => h s i j k hij hjk hik ⟨hpi, hpj, hpk⟩
        have := step_nonneg p s x k hpk
        linarith
      · have := step_nonneg p s x j hpj
        linarith
    · have := step_nonneg p s x i hpi
      linarith

/-- Three threads, at most two waiters per semaphore: the count recursion. -/
theorem I2_of_twoWaiters {Sem : Type*} [DecidableEq Sem] (p : SemProgram (Fin 3) Sem)
    (h : p.TwoWaiters) : I2 p.toVSys :=
  I2_of_cubeAxiom_three _ (cubeAxiom_of_twoWaiters p h)

/-- Two waiters and a signaller on one semaphore of value one. -/
def waiters : SemProgram (Fin 3) Unit :=
  ⟨fun _ => 1, ![[SemOp.P ()], [SemOp.V ()], [SemOp.P ()]]⟩

theorem waiters_twoWaiters : waiters.TwoWaiters := by
  unfold TwoWaiters waiters
  decide +kernel

/-- The forward axiom fails for `waiters`: at `x = 0` with `a, b, c = 0, 1, 2` the only illegal
vertex is `101`. So its count is not a case of `I2_of_forward`. -/
theorem waiters_not_forward : ¬ ForwardCube waiters.toVSys := by
  intro h
  have hl : ∀ x : Fin 3 → ℕ, waiters.toVSys.legal x ↔
      (∀ i, x i ≤ (waiters.word i).length) ∧ ∀ s, 0 ≤ waiters.value s x := fun _ => Iff.rfl
  have hc : ∀ A : Finset (Fin 3), A ≠ {0, 2} →
      (∀ i, up (fun _ => 0) A i ≤ (waiters.word i).length) ∧
        ∀ s, 0 ≤ waiters.value s (up (fun _ => 0) A) := by
    unfold waiters value delta
    decide +kernel
  have h0 : Reached waiters.toVSys (fun _ => 0) := by
    refine ⟨[], fun u hu => ?_, rfl⟩
    simp only [List.inits, List.mem_singleton] at hu
    subst hu
    exact (hl _).mpr (by unfold waiters value delta vec; decide +kernel)
  have := ((hl _).mp (h _ h0 0 1 2 (by decide) (by decide) (by decide)
    fun A _ hA => (hl _).mpr (hc A hA))).2 ()
  revert this
  unfold waiters value delta
  decide +kernel

end Minerva.Process.Cubes

/-- info: 'Minerva.Process.Cubes.SemProgram.value_up' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.SemProgram.value_up

/-- info: 'Minerva.Process.Cubes.SemProgram.step_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.SemProgram.step_nonneg

/-- info: 'Minerva.Process.Cubes.cubeAxiom_of_twoWaiters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.cubeAxiom_of_twoWaiters

/-- info: 'Minerva.Process.Cubes.I2_of_twoWaiters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.I2_of_twoWaiters

/-- info: 'Minerva.Process.Cubes.waiters_twoWaiters' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.waiters_twoWaiters

/-- info: 'Minerva.Process.Cubes.waiters_not_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.waiters_not_forward
