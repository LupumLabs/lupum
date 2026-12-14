import Minerva.Process.Cubes.Reduce
import Minerva.Process.Cubes.Semaphores

/-! # Vector systems: closed thread sets for counting semaphores

## The question

`Stubborn` quantifies over all runs outside a thread set. For a counting semaphore program, which
test at one vector, reading the next step of each selected thread and the remaining words, gives
a stubborn set?

## What the module owns

* `SemProgram.next p x i`: the next step of thread `i` at `x`. `SemProgram.Later p x j o`: thread
  `j` has the step `o` at or after its position.
* `SemProgram.Closed p x A`: some thread of `A` can step, and for a thread of `A` about to wait on
  `s`: if it can step, no thread outside `A` waits on `s` later; if it cannot, no thread outside
  `A` signals `s` later.
* `SemProgram.guarded p cand`: a candidate selection where it is closed, all threads elsewhere.
* `stubborn_of_closed`, `closed_signal`, `closed_private`, `closed_univ`, `selected_of_closed`,
  `selected_of_guarded`; the value lemmas `value_add`, `value_le_add`, `value_add_le`,
  `value_add_single`, `legal_add_single`.

## The answer

Closed sets are stubborn (`stubborn_of_closed`), so a selection closed wherever some thread can
step keeps every class of maximal runs (`selected_of_closed`), and so does any candidate guarded by
the test (`selected_of_guarded`). A thread about to signal is closed alone (`closed_signal`), and so
is a thread able to wait on a semaphore that no other thread waits on later (`closed_private`).

* `value_add`: the value of `s` at `x + v` is its value at `x` plus the effect of the next `v i`
  steps of each thread `i`. So outside steps that are no waits on `s` do not lower it
  (`value_le_add`), and outside steps that are no signals on `s` do not raise it
  (`value_add_le`).
* `stubborn_of_closed`: a thread of `A` able at `x` stays able after outside steps; an unable one
  stays unable, so the second clause of `Stubborn` holds for it vacuously.

## Not claimed

* Closed sets are not claimed minimal.
* No executable search is verified here.
-/

namespace Minerva.Process.Cubes

variable {Θ : Type*} [DecidableEq Θ]

theorem vec_singleton_self (i : Θ) : vec [i] i = 1 := by simp [vec]

theorem vec_singleton_ne {i k : Θ} (h : k ≠ i) : vec [i] k = 0 := by
  simp [vec, Ne.symm h]

namespace SemProgram

variable {Sem : Type*} [DecidableEq Sem]

section Delta

omit [DecidableEq Θ]

theorem delta_nil (s : Sem) : delta s [] = 0 := by simp [delta]

theorem delta_append (s : Sem) (l m : List (SemOp Sem)) :
    delta s (l ++ m) = delta s l + delta s m := by
  simp only [delta, List.count_append]
  push_cast
  ring

theorem delta_P_self (s : Sem) : delta s [SemOp.P s] = -1 := by simp [delta]

theorem delta_P_ne {s t : Sem} (h : t ≠ s) : delta s [SemOp.P t] = 0 := by
  simp [delta, h]

theorem delta_V_nonneg (s t : Sem) : 0 ≤ delta s [SemOp.V t] := by
  simp only [delta, List.count_singleton, beq_iff_eq, SemOp.V.injEq, reduceCtorEq, if_false]
  split_ifs <;> norm_num

end Delta

variable [Fintype Θ]

/-- The next step of thread `i` at `x`, if it has one. -/
def next (p : SemProgram Θ Sem) (x : Θ → ℕ) (i : Θ) : Option (SemOp Sem) := (p.word i)[x i]?

/-- Thread `j` has the step `o` at or after its position in `x`. -/
def Later (p : SemProgram Θ Sem) (x : Θ → ℕ) (j : Θ) (o : SemOp Sem) : Prop :=
  o ∈ (p.word j).drop (x j)

/-- A closed set of threads at `x`. Some thread of `A` can step. A thread of `A` about to wait
on `s`: if it can step, no thread outside `A` waits on `s` later; if it cannot, no thread
outside `A` signals `s` later. -/
def Closed (p : SemProgram Θ Sem) (x : Θ → ℕ) (A : Set Θ) : Prop :=
  (∃ i ∈ A, p.toVSys.legal (x + vec [i])) ∧
    ∀ i ∈ A, ∀ s, p.next x i = some (SemOp.P s) →
      (p.toVSys.legal (x + vec [i]) → ∀ j, j ∉ A → ¬ p.Later x j (SemOp.P s)) ∧
        (¬ p.toVSys.legal (x + vec [i]) → ∀ j, j ∉ A → ¬ p.Later x j (SemOp.V s))

variable (p : SemProgram Θ Sem)

omit [DecidableEq Θ] in
/-- The value at `x + v`: the value at `x` plus the effect of the next `v i` steps of each `i`. -/
theorem value_add (s : Sem) (x v : Θ → ℕ) :
    p.value s (x + v) = p.value s x + ∑ i, delta s (((p.word i).drop (x i)).take (v i)) := by
  simp only [value, Pi.add_apply, List.take_add, delta_append, Finset.sum_add_distrib]
  ring

omit [DecidableEq Θ] in
/-- Outside steps that are no waits on `s` do not lower its value. -/
theorem value_le_add (s : Sem) (x v : Θ → ℕ) (hv : ∀ j, v j ≠ 0 → ¬ p.Later x j (SemOp.P s)) :
    p.value s x ≤ p.value s (x + v) := by
  rw [value_add]
  have : ∀ j, 0 ≤ delta s (((p.word j).drop (x j)).take (v j)) := by
    intro j
    by_cases hj : v j = 0
    · simp [hj, delta]
    · have h0 : (((p.word j).drop (x j)).take (v j)).count (SemOp.P s) = 0 :=
        List.count_eq_zero_of_not_mem fun hm => hv j hj (List.mem_of_mem_take hm)
      simp only [delta, h0]
      omega
  linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => this j]

omit [DecidableEq Θ] in
/-- Outside steps that are no signals on `s` do not raise its value. -/
theorem value_add_le (s : Sem) (x v : Θ → ℕ) (hv : ∀ j, v j ≠ 0 → ¬ p.Later x j (SemOp.V s)) :
    p.value s (x + v) ≤ p.value s x := by
  rw [value_add]
  have : ∀ j, delta s (((p.word j).drop (x j)).take (v j)) ≤ 0 := by
    intro j
    by_cases hj : v j = 0
    · simp [hj, delta]
    · have h0 : (((p.word j).drop (x j)).take (v j)).count (SemOp.V s) = 0 :=
        List.count_eq_zero_of_not_mem fun hm => hv j hj (List.mem_of_mem_take hm)
      simp only [delta, h0]
      omega
  linarith [Finset.sum_nonpos fun j (_ : j ∈ Finset.univ) => this j]

/-- One step of `i` changes the value of `s` by the effect of its next step. -/
theorem value_add_single (s : Sem) {z : Θ → ℕ} {i : Θ} {o : SemOp Sem}
    (ho : p.next z i = some o) : p.value s (z + vec [i]) = p.value s z + delta s [o] := by
  rw [value_add, Finset.sum_eq_single i]
  · obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp ho
    rw [List.drop_eq_getElem_cons hlt, vec_singleton_self]
    rfl
  · intro j _ hj
    rw [vec_singleton_ne hj, List.take_zero, delta_nil]
  · simp

/-- From a legal vector, a thread takes its next step unless it waits on a semaphore of value
`0`. -/
theorem legal_add_single {z : Θ → ℕ} {i : Θ} {o : SemOp Sem} (hz : p.toVSys.legal z)
    (ho : p.next z i = some o) (hs : ∀ s, o = SemOp.P s → 1 ≤ p.value s z) :
    p.toVSys.legal (z + vec [i]) := by
  obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp ho
  refine ⟨fun k => ?_, fun s => ?_⟩
  · by_cases hk : k = i
    · subst hk
      simp only [Pi.add_apply, vec_singleton_self]
      omega
    · have := hz.1 k
      simp only [Pi.add_apply, vec_singleton_ne hk, add_zero]
      exact this
  · rw [value_add_single p s ho]
    have := hz.2 s
    cases o with
    | P t =>
      by_cases ht : t = s
      · subst ht
        have := hs t rfl
        rw [delta_P_self]
        linarith
      · rw [delta_P_ne ht]
        linarith
    | V t =>
      have := delta_V_nonneg s t
      linarith

/-- A thread with a wait on `s` as next step, able to take it: the value of `s` is positive. -/
theorem one_le_value_of_wait {x : Θ → ℕ} {i : Θ} {s : Sem} (hn : p.next x i = some (SemOp.P s))
    (hl : p.toVSys.legal (x + vec [i])) : 1 ≤ p.value s x := by
  have := hl.2 s
  rw [value_add_single p s hn, delta_P_self] at this
  linarith

/-- A thread with a wait on `s` as next step, unable to take it from a legal vector: the value
of `s` is `0`. -/
theorem value_le_zero_of_wait {x : Θ → ℕ} (hx : p.toVSys.legal x) {i : Θ} {s : Sem}
    (hn : p.next x i = some (SemOp.P s)) (hl : ¬ p.toVSys.legal (x + vec [i])) :
    p.value s x ≤ 0 := by
  by_contra hc
  exact hl (legal_add_single p hx hn fun t ht => by cases ht; omega)

omit [DecidableEq Sem] [Fintype Θ] in
/-- After outside steps the next step of a thread of `A` is unchanged. -/
theorem next_add_of_out {x : Θ → ℕ} {A : Set Θ} {w : List Θ} (hw : ∀ k ∈ w, k ∉ A) {i : Θ}
    (hi : i ∈ A) : p.next (x + vec w) i = p.next x i := by
  have : vec w i = 0 := List.count_eq_zero_of_not_mem fun hm => hw i hm hi
  simp only [next, Pi.add_apply, this, add_zero]

/-- Closed sets are stubborn. -/
theorem stubborn_of_closed {x : Θ → ℕ} (hx : p.toVSys.legal x) {A : Set Θ}
    (h : p.Closed x A) : Stubborn (p.toVSys.shift x) A := by
  have hsupp : ∀ (w : List Θ), (∀ k ∈ w, k ∉ A) → ∀ j, vec w j ≠ 0 → j ∉ A :=
    fun w hw j hj hjA => hj (List.count_eq_zero_of_not_mem fun hm => hw j hm hjA)
  refine ⟨fun w hw hrun => ?_, fun w j i hw hj hi hrun hl => ?_⟩
  · obtain ⟨i, hi, hli⟩ := h.1
    have hlt : x i < (p.word i).length := by
      have := hli.1 i
      simp only [Pi.add_apply, vec_singleton_self] at this
      omega
    obtain ⟨o, hn⟩ : ∃ o, p.next x i = some o := ⟨_, List.getElem?_eq_getElem hlt⟩
    have hy : p.toVSys.legal (x + vec w) := isRun_legal hrun
    refine ⟨i, hi, ?_⟩
    show p.toVSys.legal (x + vec (w ++ [i]))
    rw [vec_append, ← add_assoc]
    refine legal_add_single p hy (by rw [next_add_of_out p hw hi]; exact hn) fun s hs => ?_
    subst hs
    have h1 := one_le_value_of_wait p hn hli
    have h2 := value_le_add p s x (vec w) fun j hj =>
      (h.2 i hi s hn).1 hli j (hsupp w hw j hj)
    linarith
  · have hij : i ≠ j := fun e => hj (e ▸ hi)
    have hwj : ∀ k ∈ w ++ [j], k ∉ A := fun k hk => by
      rcases List.mem_append.mp hk with hk | hk
      · exact hw k hk
      · rw [List.mem_singleton.mp hk]
        exact hj
    have hy : p.toVSys.legal (x + vec w) :=
      isRun_legal (isRun_of_prefix hrun (List.prefix_append _ _))
    have hl' : p.toVSys.legal (x + vec (w ++ [j]) + vec [i]) := by
      have e : w ++ [j, i] = w ++ [j] ++ [i] := by simp
      have := hl
      rw [e, vec_append] at this
      change p.toVSys.legal (x + (vec (w ++ [j]) + vec [i])) at this
      rwa [← add_assoc] at this
    have hlt : x i < (p.word i).length := by
      have := hl'.1 i
      have hiw : vec (w ++ [j]) i = 0 :=
        List.count_eq_zero_of_not_mem fun hm => hwj i hm hi
      simp only [Pi.add_apply, vec_singleton_self, hiw] at this
      omega
    obtain ⟨o, hn⟩ : ∃ o, p.next x i = some o := ⟨_, List.getElem?_eq_getElem hlt⟩
    show p.toVSys.legal (x + vec (w ++ [i]))
    rw [vec_append, ← add_assoc]
    refine legal_add_single p hy (by rw [next_add_of_out p hw hi]; exact hn) fun s hs => ?_
    subst hs
    by_cases hli : p.toVSys.legal (x + vec [i])
    · have h1 := one_le_value_of_wait p hn hli
      have h2 := value_le_add p s x (vec w) fun k hk =>
        (h.2 i hi s hn).1 hli k (hsupp w hw k hk)
      linarith
    · exfalso
      have h1 := value_le_zero_of_wait p hx hn hli
      have h2 := value_add_le p s x (vec (w ++ [j])) fun k hk =>
        (h.2 i hi s hn).2 hli k (hsupp _ hwj k hk)
      have h3 := hl'.2 s
      rw [value_add_single p s (by rw [next_add_of_out p hwj hi]; exact hn), delta_P_self] at h3
      linarith

/-- A thread about to signal is closed alone. -/
theorem closed_signal {x : Θ → ℕ} (hx : p.toVSys.legal x) {i : Θ} {s : Sem}
    (h : p.next x i = some (SemOp.V s)) : p.Closed x {i} := by
  refine ⟨⟨i, Set.mem_singleton i, legal_add_single p hx h fun t ht => by cases ht⟩,
    fun k hk t ht => ?_⟩
  rw [Set.mem_singleton_iff] at hk
  subst hk
  rw [h] at ht
  cases ht

/-- A thread able to wait on a semaphore that no other thread waits on later is closed alone. -/
theorem closed_private {x : Θ → ℕ} {i : Θ} {s : Sem} (h : p.next x i = some (SemOp.P s))
    (hi : p.toVSys.legal (x + vec [i])) (hp : ∀ j, j ≠ i → ¬ p.Later x j (SemOp.P s)) :
    p.Closed x {i} := by
  refine ⟨⟨i, Set.mem_singleton i, hi⟩, fun k hk t ht => ?_⟩
  rw [Set.mem_singleton_iff] at hk
  subst hk
  rw [h] at ht
  cases ht
  exact ⟨fun _ j hj => hp j hj, fun hn => absurd hi hn⟩

/-- All threads: closed wherever some thread can step. -/
theorem closed_univ {x : Θ → ℕ} (h : ∃ i, p.toVSys.legal (x + vec [i])) :
    p.Closed x Set.univ := by
  obtain ⟨i, hi⟩ := h
  exact ⟨⟨i, Set.mem_univ i, hi⟩, fun _ _ _ _ =>
    ⟨fun _ j hj => absurd (Set.mem_univ j) hj, fun _ j hj => absurd (Set.mem_univ j) hj⟩⟩

/-- A selection that is closed wherever some thread can step keeps every class of maximal
runs. -/
theorem selected_of_closed (amp : (Θ → ℕ) → Set Θ)
    (h : ∀ x, p.toVSys.legal x → (∃ i, p.toVSys.legal (x + vec [i])) → p.Closed x (amp x)) :
    ∀ r, Maximal p.toVSys r → ∃ r', Flips p.toVSys r r' ∧ Selected p.toVSys amp r' :=
  selected_of_stubborn p.toVSys amp fun z hz ⟨i, hi⟩ =>
    stubborn_of_closed p (isRun_legal hz.1)
      (h _ (isRun_legal hz.1) ⟨i, by rw [← vec_append]; exact hi⟩)

open Classical in
/-- An unverified candidate, used where it is closed; all threads elsewhere. -/
noncomputable def guarded (p : SemProgram Θ Sem) (cand : (Θ → ℕ) → Set Θ) (x : Θ → ℕ) : Set Θ :=
  if p.Closed x (cand x) then cand x else Set.univ

/-- Any candidate, guarded by the test, keeps every class of maximal runs. -/
theorem selected_of_guarded (cand : (Θ → ℕ) → Set Θ) :
    ∀ r, Maximal p.toVSys r →
      ∃ r', Flips p.toVSys r r' ∧ Selected p.toVSys (p.guarded cand) r' := by
  refine selected_of_closed p _ fun x _ he => ?_
  by_cases hc : p.Closed x (cand x)
  · rw [guarded, if_pos hc]
    exact hc
  · rw [guarded, if_neg hc]
    exact closed_univ p he

end SemProgram

end Minerva.Process.Cubes

/-- info: 'Minerva.Process.Cubes.vec_singleton_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.vec_singleton_self

/-- info: 'Minerva.Process.Cubes.vec_singleton_ne' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.vec_singleton_ne

/-- info: 'Minerva.Process.Cubes.SemProgram.delta_nil' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.SemProgram.delta_nil

/-- info: 'Minerva.Process.Cubes.SemProgram.delta_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.SemProgram.delta_append

/-- info: 'Minerva.Process.Cubes.SemProgram.delta_P_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.SemProgram.delta_P_self

/-- info: 'Minerva.Process.Cubes.SemProgram.delta_P_ne' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.SemProgram.delta_P_ne

/-- info: 'Minerva.Process.Cubes.SemProgram.delta_V_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.SemProgram.delta_V_nonneg

/-- info: 'Minerva.Process.Cubes.SemProgram.value_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.SemProgram.value_add

/-- info: 'Minerva.Process.Cubes.SemProgram.value_le_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.SemProgram.value_le_add

/-- info: 'Minerva.Process.Cubes.SemProgram.value_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.SemProgram.value_add_le

/-- info: 'Minerva.Process.Cubes.SemProgram.value_add_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.SemProgram.value_add_single

/-- info: 'Minerva.Process.Cubes.SemProgram.legal_add_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.SemProgram.legal_add_single

/-- info: 'Minerva.Process.Cubes.SemProgram.one_le_value_of_wait' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.SemProgram.one_le_value_of_wait

/-- info: 'Minerva.Process.Cubes.SemProgram.value_le_zero_of_wait' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.SemProgram.value_le_zero_of_wait

/-- info: 'Minerva.Process.Cubes.SemProgram.next_add_of_out' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.SemProgram.next_add_of_out

/-- info: 'Minerva.Process.Cubes.SemProgram.stubborn_of_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.SemProgram.stubborn_of_closed

/-- info: 'Minerva.Process.Cubes.SemProgram.closed_signal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.SemProgram.closed_signal

/-- info: 'Minerva.Process.Cubes.SemProgram.closed_private' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.SemProgram.closed_private

/-- info: 'Minerva.Process.Cubes.SemProgram.closed_univ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.SemProgram.closed_univ

/-- info: 'Minerva.Process.Cubes.SemProgram.selected_of_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.SemProgram.selected_of_closed

/-- info: 'Minerva.Process.Cubes.SemProgram.selected_of_guarded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.SemProgram.selected_of_guarded
