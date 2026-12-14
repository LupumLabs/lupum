import Minerva.Process.Deadlock.Clock.Word

/-!
# Round-robin mazes

## The question

`Clock` and `Token` use words that repeat one round: a thread steps against every other thread
in increasing index, `R i` times. What do the counters of such a word look like, and how does one
reach a vector of round ends without scheduling single steps?

## What the module owns

* `word`, `Robin`: the word of `R i` rounds; a maze whose words are these.
* `rank`, `nth`: the place of a partner in the round, and the partner at a place.
* `val_mid`, `val_round`, `step_mid`, `val_near`, `pos_cases`: counters inside a round, at a round
  end, the partner of a step, the skew of one thread's counters, and the shape of a position.
* `st`, `full_round`, `box_reach`: round ends; a whole round whose new value no partner excludes;
  reachability between two vectors of round ends.
* `le_length_of_cReach`: reached positions stay inside the words.

## Non-claims

Nothing about cells. The lemmas restate `Clock.Word` and `Clock.Complete` for any maze with such
words; `Clock` itself is not yet rebased on them.
-/

namespace Minerva.Process.Deadlock.RoundRobin

open Minerva.Process.Deadlock.Exclusion
open Minerva.Process.Deadlock.Clock (partners partners_nodup mem_partners count_partners
  length_partners take_rounds getElem?_rounds)

variable {m : ℕ}

/-- The word of thread `i`: `R i` rounds through all partners in increasing order. -/
def word (R : Fin (m + 1) → ℕ) (i : Fin (m + 1)) : List (Fin (m + 1)) :=
  (List.replicate (R i) (partners i)).flatten

/-- The place of partner `j` in the round of `i`. -/
def rank (i j : Fin (m + 1)) : ℕ :=
  if j.val < i.val then j.val else j.val - 1

/-- The partner at place `e` of the round of `i`. -/
def nth (i : Fin (m + 1)) (e : ℕ) (he : e < m) : Fin (m + 1) :=
  if e < i.val then ⟨e, by omega⟩ else ⟨e + 1, by omega⟩

theorem count_word (R : Fin (m + 1) → ℕ) (i j : Fin (m + 1)) :
    (word R i).count j = if j = i then 0 else R i := by
  unfold word
  rw [List.count_flatten, List.map_replicate, List.sum_replicate, count_partners]
  by_cases h : j = i <;> simp [h]

theorem not_mem_word (R : Fin (m + 1) → ℕ) (i : Fin (m + 1)) : i ∉ word R i := by
  intro h
  obtain ⟨l, hl, hi⟩ := List.mem_flatten.mp h
  rw [List.eq_of_mem_replicate hl] at hi
  exact mem_partners.mp hi rfl

theorem rank_lt {i j : Fin (m + 1)} (hij : j ≠ i) : rank i j < m := by
  have h : j.val ≠ i.val := fun h => hij (Fin.ext h)
  have := i.isLt
  have := j.isLt
  unfold rank
  split_ifs <;> omega

theorem nth_ne (i : Fin (m + 1)) {e : ℕ} (he : e < m) : nth i e he ≠ i := by
  unfold nth
  split_ifs with h <;> intro hc <;> have := congrArg Fin.val hc <;> simp at this <;> omega

theorem rank_nth (i : Fin (m + 1)) {e : ℕ} (he : e < m) : rank i (nth i e he) = e := by
  unfold nth rank
  split_ifs <;> simp only at * <;> omega

theorem nth_rank {i j : Fin (m + 1)} (hij : j ≠ i) : nth i (rank i j) (rank_lt hij) = j := by
  have h : j.val ≠ i.val := fun h => hij (Fin.ext h)
  unfold nth rank
  ext
  split_ifs <;> simp <;> omega

private theorem nth_lt (i : Fin (m + 1)) {e e' : ℕ} (he : e < m) (he' : e' < m) (h : e < e') :
    nth i e he < nth i e' he' := by
  unfold nth
  split_ifs <;> simp [Fin.lt_def] <;> omega

/-- Both lists are increasing with the same members. -/
private theorem partners_eq (i : Fin (m + 1)) :
    partners i = List.ofFn fun e : Fin m => nth i e e.isLt := by
  refine List.Pairwise.eq_of_mem_iff (r := (· < ·))
    ((List.pairwise_lt_finRange _).filter _) ?_ fun a => ?_
  · exact List.pairwise_ofFn.mpr fun e e' h => nth_lt i _ _ h
  · rw [mem_partners, List.mem_ofFn]
    constructor
    · intro ha
      exact ⟨⟨rank i a, rank_lt ha⟩, nth_rank ha⟩
    · rintro ⟨e, rfl⟩
      exact nth_ne i _

/-- The round in explicit form. -/
theorem partners_getElem? (i : Fin (m + 1)) {e : ℕ} (he : e < m) :
    (partners i)[e]? = some (nth i e he) := by
  rw [partners_eq, List.getElem?_ofFn, dif_pos he]

/-- The partners before place `e` are those of smaller rank. -/
theorem mem_take_partners {i j : Fin (m + 1)} (hij : j ≠ i) (e : ℕ) :
    j ∈ (partners i).take e ↔ rank i j < e := by
  rw [List.mem_take_iff_getElem]
  constructor
  · rintro ⟨k, hk, hkj⟩
    have hk' : k < m := by rw [← length_partners i]; omega
    have := partners_getElem? i hk'
    rw [List.getElem?_eq_getElem (by rw [length_partners]; exact hk'), hkj] at this
    rw [Option.some_inj.mp this, rank_nth]
    omega
  · intro h
    have hl : rank i j < (partners i).length := by rw [length_partners]; exact rank_lt hij
    refine ⟨rank i j, lt_min h hl, ?_⟩
    have := partners_getElem? i (rank_lt hij)
    rw [List.getElem?_eq_getElem hl, nth_rank hij] at this
    exact Option.some_inj.mp this

variable (M : Maze (Fin (m + 1))) (R : Fin (m + 1) → ℕ)

/-- The maze has round-robin words with `R i` rounds. -/
def Robin : Prop := ∀ i, M.steps i = word R i

variable {M R}

theorem length_steps (hM : Robin M R) (i : Fin (m + 1)) : (M.steps i).length = R i * m := by
  rw [hM i, word, List.length_flatten, List.map_replicate, List.sum_replicate, length_partners,
    smul_eq_mul]

theorem count_steps (hM : Robin M R) {i j : Fin (m + 1)} (hij : j ≠ i) :
    (M.steps i).count j = R i := by
  rw [hM i, count_word, if_neg hij]

/-- Counters inside a round: one more against the partners already passed. -/
theorem val_mid (hM : Robin M R) {i j : Fin (m + 1)} (hij : j ≠ i) {h e : ℕ} (hh : h < R i)
    (he : e ≤ m) : val M i j (h * m + e) = h + if rank i j < e then 1 else 0 := by
  have := take_rounds (partners i) _ h e hh (by rw [length_partners]; exact he)
  rw [length_partners] at this
  unfold val
  rw [hM i, word, this, List.count_append, List.count_flatten, List.map_replicate,
    List.sum_replicate, count_partners, if_neg hij, smul_eq_mul, Nat.mul_one]
  congr 1
  split_ifs with hr
  · exact List.count_eq_one_of_mem ((partners_nodup i).sublist (List.take_sublist _ _))
      ((mem_take_partners hij e).mpr hr)
  · exact List.count_eq_zero.mpr fun hm => hr ((mem_take_partners hij e).mp hm)

/-- Counters at a round end. -/
theorem val_round (hM : Robin M R) {i j : Fin (m + 1)} (hij : j ≠ i) {h : ℕ} (hh : h ≤ R i) :
    val M i j (h * m) = h := by
  rcases Nat.lt_or_ge h (R i) with hlt | hge
  · simpa using val_mid hM hij hlt (Nat.zero_le m)
  · have hh' : h = R i := le_antisymm hh hge
    unfold val
    rw [hh', ← length_steps hM i, List.take_length, count_steps hM hij]

/-- The partner of a step inside a round. -/
theorem step_mid (hM : Robin M R) (i : Fin (m + 1)) {h e : ℕ} (hh : h < R i) (he : e < m) :
    (M.steps i)[h * m + e]? = some (nth i e he) := by
  have := getElem?_rounds (partners i) _ h e hh (by rw [length_partners]; exact he)
  rw [length_partners] at this
  rw [hM i, word, this, partners_getElem?]

/-- Any counter of a thread is the round count or one more. -/
theorem val_near (hM : Robin M R) {i j : Fin (m + 1)} (hij : j ≠ i) {pos : ℕ}
    (hpos : pos ≤ R i * m) : pos / m ≤ val M i j pos ∧ val M i j pos ≤ pos / m + 1 := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact absurd (Fin.ext (by have := j.isLt; have := i.isLt; omega)) hij
    · exact hm
  have hd := Nat.div_add_mod pos m
  have hlt := Nat.mod_lt pos hm
  rcases Nat.lt_or_ge (pos / m) (R i) with hr | hr
  · have e : pos = pos / m * m + pos % m := by rw [Nat.mul_comm]; exact hd.symm
    have := val_mid hM hij hr hlt.le
    rw [← e] at this
    rw [this]
    split_ifs <;> omega
  · have hle : R i * m ≤ pos / m * m := Nat.mul_le_mul_right m hr
    have e : pos = pos / m * m := by
      have : pos / m * m ≤ pos := Nat.div_mul_le_self pos m
      omega
    have hr' : pos / m ≤ R i := by
      by_contra hc
      have : (R i + 1) * m ≤ pos / m * m := Nat.mul_le_mul_right m (by omega)
      rw [Nat.succ_mul] at this
      omega
    have := val_round hM hij hr'
    rw [← e] at this
    omega

/-- A position inside the word is the end, or a place inside a round. -/
theorem pos_cases (i : Fin (m + 1)) {pos : ℕ} (hpos : pos ≤ R i * m) :
    pos = R i * m ∨ ∃ h e, h < R i ∧ e < m ∧ pos = h * m + e := by
  rcases Nat.eq_or_lt_of_le hpos with hp | hp
  · exact Or.inl hp
  · have hm : 0 < m := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at hp; omega
    refine Or.inr ⟨pos / m, pos % m, ?_, Nat.mod_lt pos hm, ?_⟩
    · exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt (Nat.div_mul_le_self pos m) hp)
    · rw [Nat.mul_comm]; exact (Nat.div_add_mod pos m).symm

/-- Reached positions stay inside the words. -/
theorem le_length_of_cReach {σ : Fin (m + 1) → ℕ} (h : CReach M σ) (i : Fin (m + 1)) :
    σ i ≤ (M.steps i).length := by
  induction h with
  | refl => exact Nat.zero_le _
  | tail _ hs ih =>
    obtain ⟨t, ⟨j, hj, -⟩, rfl⟩ := hs
    by_cases hti : i = t
    · subst hti
      have := (List.getElem?_eq_some_iff.mp hj).1
      rw [Function.update_self]
      omega
    · rw [Function.update_of_ne hti]
      exact ih

/-- Positions at the ends of the rounds `c`. -/
def st (c : Fin (m + 1) → ℕ) : Fin (m + 1) → ℕ := fun i => c i * m

/-- A thread takes a whole round when its new value is excluded by no partner. -/
theorem full_round (hM : Robin M R) {c : Fin (m + 1) → ℕ} (hc : ∀ j, c j ≤ R j)
    {i : Fin (m + 1)} (hi : c i < R i) (hok : ∀ j, j ≠ i → ¬M.bad i j (c i + 1) (c j)) :
    Relation.ReflTransGen (CStep M) (st c) (st (Function.update c i (c i + 1))) := by
  have step : ∀ e, e ≤ m → Relation.ReflTransGen (CStep M) (st c)
      (Function.update (st c) i (c i * m + e)) := by
    intro e
    induction e with
    | zero =>
      intro _
      rw [show Function.update (st c) i (c i * m + 0) = st c from Function.update_eq_self i (st c)]
    | succ e ih =>
      intro he
      refine (ih (by omega)).tail ?_
      have hji := nth_ne i (by omega : e < m)
      refine ⟨i, ⟨nth i e (by omega), ?_, ?_⟩, ?_⟩
      · rw [Function.update_self]; exact step_mid hM i hi _
      · rw [Function.update_self, Function.update_of_ne hji, val_mid hM hji hi (by omega : e ≤ m),
          rank_nth, if_neg (lt_irrefl e), Nat.add_zero (c i),
          show st c (nth i e _) = c (nth i e _) * m from rfl, val_round hM (Ne.symm hji) (hc _)]
        exact hok _ hji
      · rw [Function.update_self, Function.update_idem]
        rfl
  have e : st (Function.update c i (c i + 1)) = Function.update (st c) i (c i * m + m) := by
    funext j
    unfold st
    by_cases hj : j = i
    · subst hj; simp [Nat.succ_mul]
    · simp [Function.update_of_ne hj]
  rw [e]
  exact step m le_rfl

/-- Between two vectors of round ends: if every vector in between has a legal round towards the
upper one, the upper one is reached. -/
theorem box_reach (hM : Robin M R) {c c' : Fin (m + 1) → ℕ} (hle : ∀ j, c j ≤ c' j)
    (hr : ∀ j, c' j ≤ R j)
    (h : ∀ d : Fin (m + 1) → ℕ, (∀ j, c j ≤ d j) → (∀ j, d j ≤ c' j) → d ≠ c' →
      ∃ i, d i < c' i ∧ ∀ j, j ≠ i → ¬M.bad i j (d i + 1) (d j)) :
    Relation.ReflTransGen (CStep M) (st c) (st c') := by
  induction hN : (∑ j, (c' j - c j)) using Nat.strong_induction_on generalizing c with
  | _ N ih =>
    by_cases hcc : c = c'
    · subst hcc; exact Relation.ReflTransGen.refl
    · obtain ⟨i, hi, hok⟩ := h c (fun _ => le_rfl) hle hcc
      have h1 := full_round hM (fun j => (hle j).trans (hr j)) (lt_of_lt_of_le hi (hr i)) hok
      have hle' : ∀ j, Function.update c i (c i + 1) j ≤ c' j := by
        intro j
        by_cases hj : j = i
        · subst hj; rw [Function.update_self]; exact hi
        · rw [Function.update_of_ne hj]; exact hle j
      have hlt : (∑ j, (c' j - Function.update c i (c i + 1) j)) < N := by
        rw [← hN]
        apply Finset.sum_lt_sum
        · intro j _
          by_cases hj : j = i
          · subst hj; rw [Function.update_self]; omega
          · rw [Function.update_of_ne hj]
        · exact ⟨i, Finset.mem_univ _, by rw [Function.update_self]; omega⟩
      refine h1.trans (ih _ hlt hle' ?_ rfl)
      intro d hd1 hd2 hne
      refine h d (fun j => ?_) hd2 hne
      by_cases hj : j = i
      · subst hj; have := hd1 j; rw [Function.update_self] at this; omega
      · have := hd1 j; rw [Function.update_of_ne hj] at this; exact this

end Minerva.Process.Deadlock.RoundRobin

/-- info: 'Minerva.Process.Deadlock.RoundRobin.count_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.RoundRobin.count_word

/-- info: 'Minerva.Process.Deadlock.RoundRobin.not_mem_word' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.RoundRobin.not_mem_word

/-- info: 'Minerva.Process.Deadlock.RoundRobin.rank_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.RoundRobin.rank_lt

/-- info: 'Minerva.Process.Deadlock.RoundRobin.nth_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.RoundRobin.nth_ne

/-- info: 'Minerva.Process.Deadlock.RoundRobin.rank_nth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.RoundRobin.rank_nth

/-- info: 'Minerva.Process.Deadlock.RoundRobin.nth_rank' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.RoundRobin.nth_rank

/-- info: 'Minerva.Process.Deadlock.RoundRobin.partners_getElem?' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.RoundRobin.partners_getElem?

/-- info: 'Minerva.Process.Deadlock.RoundRobin.mem_take_partners' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.RoundRobin.mem_take_partners

/-- info: 'Minerva.Process.Deadlock.RoundRobin.length_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.RoundRobin.length_steps

/-- info: 'Minerva.Process.Deadlock.RoundRobin.count_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.RoundRobin.count_steps

/-- info: 'Minerva.Process.Deadlock.RoundRobin.val_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.RoundRobin.val_mid

/-- info: 'Minerva.Process.Deadlock.RoundRobin.val_round' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.RoundRobin.val_round

/-- info: 'Minerva.Process.Deadlock.RoundRobin.step_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.RoundRobin.step_mid

/-- info: 'Minerva.Process.Deadlock.RoundRobin.val_near' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.RoundRobin.val_near

/-- info: 'Minerva.Process.Deadlock.RoundRobin.pos_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.RoundRobin.pos_cases

/-- info: 'Minerva.Process.Deadlock.RoundRobin.le_length_of_cReach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.RoundRobin.le_length_of_cReach

/-- info: 'Minerva.Process.Deadlock.RoundRobin.full_round' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.RoundRobin.full_round

/-- info: 'Minerva.Process.Deadlock.RoundRobin.box_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.RoundRobin.box_reach
