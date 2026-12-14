import Minerva.Process.Deadlock.Clock.Defs

/-!
# A clock and one thread per counter: round-robin words

Counter values of a word that repeats one round, and two facts about any maze: a reached vector
excludes no pair, and positions only grow.

## What the module owns

* `length_partners`, `take_rounds`, `getElem?_rounds`: a round has `k` steps; prefixes and letters
  of a repeated round.
* `val_step_self`, `val_step_ne`: one step changes one counter, by one.
* `legal_of_cReach`: a reached vector excludes no pair of distinct threads.
* `le_of_steps`: positions grow along a run.
* `val_mid`, `val_round`, `step_mid`, `val_near`: counters of `table` inside a round, at a round
  end, the partner of a step, and any two counters of a thread differ by at most one.

## Non-claims

Nothing about the cells; see `Sound` and `Complete`.
-/

namespace Minerva.Process.Deadlock.Clock

open Minerva.Process.Deadlock.Exclusion

variable {k : ℕ}

theorem length_partners (i : Fin (k + 1)) : (partners i).length = k := by
  have h : (partners i).toFinset = Finset.univ.erase i := by
    ext j
    simp [mem_partners]
  rw [← List.toFinset_card_of_nodup (partners_nodup i), h,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  rfl

/-- A prefix of a repeated round: whole rounds, then a prefix of one round. -/
theorem take_rounds {α : Type*} (p : List α) : ∀ (T h m : ℕ), h < T → m ≤ p.length →
    ((List.replicate T p).flatten).take (h * p.length + m) =
      (List.replicate h p).flatten ++ p.take m := by
  intro T h
  induction h generalizing T with
  | zero =>
    intro m hT hm
    obtain ⟨T, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hT)
    simp [List.replicate_succ, List.take_append_of_le_length hm]
  | succ h ih =>
    intro m hT hm
    obtain ⟨T, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp (by omega : 0 < T))
    have e : (h + 1) * p.length + m - p.length = h * p.length + m := by
      rw [Nat.succ_mul]; omega
    rw [List.replicate_succ, List.flatten_cons, List.take_append, e,
      List.take_of_length_le (by rw [Nat.succ_mul]; omega), ih T m (by omega) hm,
      List.replicate_succ, List.flatten_cons, List.append_assoc]

/-- A letter of a repeated round. -/
theorem getElem?_rounds {α : Type*} (p : List α) : ∀ (T h m : ℕ), h < T → m < p.length →
    ((List.replicate T p).flatten)[h * p.length + m]? = p[m]? := by
  intro T h
  induction h generalizing T with
  | zero =>
    intro m hT hm
    obtain ⟨T, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hT)
    rw [List.replicate_succ, List.flatten_cons, Nat.zero_mul, Nat.zero_add,
      List.getElem?_append_left hm]
  | succ h ih =>
    intro m hT hm
    obtain ⟨T, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp (by omega : 0 < T))
    have e : (h + 1) * p.length + m - p.length = h * p.length + m := by
      rw [Nat.succ_mul]; omega
    rw [List.replicate_succ, List.flatten_cons,
      List.getElem?_append_right (by rw [Nat.succ_mul]; omega), e, ih T m (by omega) hm]

section Generic

variable {Θ : Type*} [LinearOrder Θ] (M : Maze Θ)

theorem val_step_self {i j : Θ} {s : ℕ} (hj : (M.steps i)[s]? = some j) :
    val M i j (s + 1) = val M i j s + 1 := by
  unfold val
  rw [List.take_add_one, hj]
  simp

theorem val_step_ne {i j j' : Θ} {s : ℕ} (hj : (M.steps i)[s]? = some j) (hne : j' ≠ j) :
    val M i j' (s + 1) = val M i j' s := by
  unfold val
  rw [List.take_add_one, hj]
  simp [Ne.symm hne]

theorem ne_of_step {i j : Θ} {s : ℕ} (hj : (M.steps i)[s]? = some j) : j ≠ i := by
  rintro rfl
  exact M.irrefl j (List.mem_of_getElem? hj)

/-- A reached vector excludes no pair of distinct threads. -/
theorem legal_of_cReach (hirr : ∀ i p q, ¬M.bad i i p q) {σ : Θ → ℕ} (h : CReach M σ) :
    ∀ a b, ¬M.bad a b (val M a b (σ a)) (val M b a (σ b)) := by
  induction h with
  | refl =>
    intro a b
    have : val M a b 0 = 0 := by simp [val]
    rw [this]
    exact M.zero_free a b _
  | @tail σ _ _ hs ih =>
    obtain ⟨i, ⟨j, hj, hbad⟩, rfl⟩ := hs
    have hji := ne_of_step M hj
    have key : ∀ b, ¬M.bad i b (val M i b (σ i + 1))
        (val M b i (Function.update σ i (σ i + 1) b)) := by
      intro b
      by_cases hbi : b = i
      · subst hbi; exact hirr _ _ _
      rw [Function.update_of_ne hbi]
      by_cases hbj : b = j
      · subst hbj
        rw [val_step_self M hj]
        exact hbad
      · rw [val_step_ne M hj hbj]
        exact ih i b
    intro a b
    by_cases hai : a = i
    · subst hai
      rw [Function.update_self]
      exact key b
    · by_cases hbi : b = i
      · subst hbi
        rw [M.symm, Function.update_self]
        exact key a
      · rw [Function.update_of_ne hai, Function.update_of_ne hbi]
        exact ih a b

/-- Positions grow along a run. -/
theorem le_of_steps {σ τ : Θ → ℕ} (h : Relation.ReflTransGen (CStep M) σ τ) (i : Θ) :
    σ i ≤ τ i := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih =>
    obtain ⟨i', _, rfl⟩ := hs
    by_cases hi : i = i'
    · subst hi; rw [Function.update_self]; omega
    · rw [Function.update_of_ne hi]; exact ih

end Generic

section Table

variable (n : ℕ) (cs : List (Check k))

/-- Counters inside a round. -/
theorem val_mid {i j : Fin (k + 1)} (hij : j ≠ i) {h m : ℕ}
    (hh : h < rounds k n cs.length i.val) (hm : m ≤ k) :
    val (table n cs) i j (h * k + m) = h + if j ∈ (partners i).take m then 1 else 0 := by
  have e : (table n cs).steps i = (List.replicate (rounds k n cs.length i.val) (partners i)).flatten :=
    rfl
  unfold val
  have := take_rounds (partners i) _ h m hh (by rw [length_partners]; exact hm)
  rw [length_partners] at this
  rw [e, this, List.count_append, List.count_flatten, List.map_replicate, List.sum_replicate,
    count_partners, if_neg hij, smul_eq_mul, Nat.mul_one]
  congr 1
  split_ifs with hmem
  · exact List.count_eq_one_of_mem ((partners_nodup i).sublist (List.take_sublist _ _)) hmem
  · exact List.count_eq_zero.mpr hmem

/-- Counters at a round end. -/
theorem val_round {i j : Fin (k + 1)} (hij : j ≠ i) {h : ℕ}
    (hh : h ≤ rounds k n cs.length i.val) : val (table n cs) i j (h * k) = h := by
  rcases Nat.lt_or_ge h (rounds k n cs.length i.val) with hlt | hge
  · have := val_mid n cs hij hlt (Nat.zero_le k)
    simpa using this
  · have hh' : h = rounds k n cs.length i.val := le_antisymm hh hge
    have hl : ((table n cs).steps i).length = h * k := by
      change (stepWord n cs.length i).length = _
      unfold stepWord
      rw [List.length_flatten, List.map_replicate, List.sum_replicate, length_partners, hh',
        smul_eq_mul]
    unfold val
    rw [← hl, List.take_length]
    change (stepWord n cs.length i).count j = h
    rw [count_stepWord, if_neg hij, hh']

/-- The partner of a step inside a round. -/
theorem step_mid (i : Fin (k + 1)) {h m : ℕ} (hh : h < rounds k n cs.length i.val) (hm : m < k) :
    ((table n cs).steps i)[h * k + m]? = (partners i)[m]? := by
  have := getElem?_rounds (partners i) _ h m hh (by rw [length_partners]; exact hm)
  rw [length_partners] at this
  exact this

/-- Any counter of a thread is the round count or one more. -/
theorem val_near {i j : Fin (k + 1)} (hij : j ≠ i) {pos : ℕ}
    (hpos : pos ≤ rounds k n cs.length i.val * k) :
    pos / k ≤ val (table n cs) i j pos ∧ val (table n cs) i j pos ≤ pos / k + 1 := by
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact absurd (Fin.ext (by have := j.isLt; have := i.isLt; omega)) hij
    · exact hk
  have hd := Nat.div_add_mod pos k
  have hm := Nat.mod_lt pos hk
  rcases Nat.lt_or_ge (pos / k) (rounds k n cs.length i.val) with hlt | hge
  · have e : pos = pos / k * k + pos % k := by rw [Nat.mul_comm]; exact hd.symm
    have := val_mid n cs hij hlt hm.le
    rw [← e] at this
    rw [this]
    split_ifs <;> omega
  · have hle : rounds k n cs.length i.val * k ≤ pos / k * k := Nat.mul_le_mul_right k hge
    have e : pos = pos / k * k := by
      have : pos / k * k ≤ pos := Nat.div_mul_le_self pos k
      omega
    have hr : pos / k ≤ rounds k n cs.length i.val := by
      by_contra hc
      have : (rounds k n cs.length i.val + 1) * k ≤ pos / k * k :=
        Nat.mul_le_mul_right k (by omega)
      rw [Nat.succ_mul] at this
      omega
    have := val_round n cs hij hr
    rw [← e] at this
    omega

end Table

end Minerva.Process.Deadlock.Clock

/-- info: 'Minerva.Process.Deadlock.Clock.length_partners' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.length_partners

/-- info: 'Minerva.Process.Deadlock.Clock.take_rounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.take_rounds

/-- info: 'Minerva.Process.Deadlock.Clock.getElem?_rounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.getElem?_rounds

/-- info: 'Minerva.Process.Deadlock.Clock.val_step_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.val_step_self

/-- info: 'Minerva.Process.Deadlock.Clock.val_step_ne' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.val_step_ne

/-- info: 'Minerva.Process.Deadlock.Clock.ne_of_step' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.ne_of_step

/-- info: 'Minerva.Process.Deadlock.Clock.legal_of_cReach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.legal_of_cReach

/-- info: 'Minerva.Process.Deadlock.Clock.le_of_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.le_of_steps

/-- info: 'Minerva.Process.Deadlock.Clock.val_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.val_mid

/-- info: 'Minerva.Process.Deadlock.Clock.val_round' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.val_round

/-- info: 'Minerva.Process.Deadlock.Clock.step_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.step_mid

/-- info: 'Minerva.Process.Deadlock.Clock.val_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.val_near
