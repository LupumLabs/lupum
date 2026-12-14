import Minerva.Process.Deadlock.SupersequenceAlphabet

/-!
# Supersequences over any alphabet: exhibits

Pins for `Deadlock.SupersequenceAlphabet`, from the RQ618a audit explorer (E2, E4).

* `cyc_three`, `cyc_four`: the code of `01` over three letters and of `3` over four; the shift
  wraps around. `cyc_two_tern`: the code of `011` over two letters is `tern` of `011`.
* `stair`: the strings `01` and `12` over three letters. Budget three has a witness (`012`),
  so the codes have a common supersequence with two delimiters and three of each letter
  (`stair_code_three`); budget two has none, so neither do the codes (`stair_code_two`).
* `shift_needed`: the code without the shift, `w # w`, fails at the explorer's first
  mismatch: `0` and the empty string have a common supersequence of length one, but `0 # 0`
  holds two zeros against a count of one.
* `crossed_q12`, `crossed_q11`: `01` and `10` over two letters with counts one zero and two
  ones (`101`), and with one of each (none); the first as the capped-guard instance of
  Proposition 3. `guards_needed`: `00` against counts zero zeros and two ones, infeasible,
  while the bound alone (two) is met. `cap_five`: a quota of five zeros against one
  occurrence caps at one, and both quotas are feasible.
* `stair_three`, `stair_two`: the six scripts over 13 locks of `stair` are stuck at budget
  three and deadlock free at budget two; `stair_word_three`, `stair_word_two`: so are six
  copies of the one word over 19 locks, of 172 and 160 operations (`stair_size`).

These are semantic witnesses, not claims about a Rust source program.
-/

namespace Minerva.Process.Deadlock.SupersequenceAlphabetExamples

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks
open Minerva.Process.Deadlock.Supersequence
open Minerva.Process.Deadlock.SupersequenceLength
open Minerva.Process.Deadlock.SupersequenceAlphabet
open scoped List

attribute [local instance 2000] instBEqOfDecidableEq

/-! ## The code -/

theorem cyc_three :
    cyc 3 [0, 1] = [some 0, some 1, none, some 1, some 2, none, some 2, some 0] := by
  decide

theorem cyc_four : cyc 4 [3] = [some 3, none, some 0, none, some 1, none, some 2] := by
  decide

theorem cyc_two_tern :
    (cyc 2 [0, 1, 1]).map (Option.map finTwoEquiv) = tern [false, true, true] ∧
      cyc 2 [0, 1, 1] = [some 0, some 1, some 1, none, some 1, some 0, some 0] := by
  decide

/-! ## Three letters -/

/-- The strings `01` and `12`. -/
def stair : Fin 2 → List (Fin 3)
  | 0 => [0, 1]
  | 1 => [1, 2]

theorem stair_scs : ScsA stair 3 :=
  ⟨[0, 1, 2], by decide, by decide⟩

theorem stair_not_scs : ¬ScsA stair 2 := by
  rintro ⟨w, hw, hx⟩
  have h0 := (hx 0).eq_of_length_le (by simpa [stair] using hw)
  have h1 := (hx 1).eq_of_length_le (by simpa [stair] using hw)
  rw [← h1] at h0
  simp [stair] at h0

theorem stair_code_three :
    ∃ y, (∀ a, y.count a = cycCount 3 3 a) ∧ ∀ i, cyc 3 (stair i) <+ y :=
  ⟨cyc 3 [0, 1, 2], by decide, by decide⟩

theorem stair_code_two :
    ¬∃ y, (∀ a, y.count a = cycCount 3 2 a) ∧ ∀ i, cyc 3 (stair i) <+ y :=
  fun h => stair_not_scs ((scs_iff_cyc stair 2).mpr h)

/-- The code without the shift, over two letters. -/
def noShift (w : List (Fin 2)) : List (Option (Fin 2)) :=
  w.map some ++ none :: w.map some

/-- The strings `0` and the empty string. -/
def lone : Fin 2 → List (Fin 2)
  | 0 => [0]
  | 1 => []

theorem shift_needed :
    ScsA lone 1 ∧
      ¬∃ y, (∀ a, y.count a = cycCount 2 1 a) ∧ ∀ i, noShift (lone i) <+ y := by
  refine ⟨⟨[0], by decide, by decide⟩, ?_⟩
  rintro ⟨y, hy, hx⟩
  have h := (hx 0).count_le (some 0)
  rw [hy] at h
  simp [noShift, lone, cycCount] at h

/-! ## Guards and quotas -/

/-- The crossed strings `01` and `10`. -/
def crossed : Fin 2 → List (Fin 2)
  | 0 => [0, 1]
  | 1 => [1, 0]

/-- One zero and two ones. -/
def q12 : Fin 2 → ℕ
  | 0 => 1
  | 1 => 2

theorem crossed_q12 :
    (∃ y, (∀ a, y.count a = q12 a) ∧ ∀ i, crossed i <+ y) ∧
      ScsA (Sum.elim crossed fun a => List.replicate (min (q12 a) (occ crossed a)) a) 3 := by
  have h : ∃ y, (∀ a, y.count a = q12 a) ∧ ∀ i, crossed i <+ y :=
    ⟨[1, 0, 1], by decide, by decide⟩
  refine ⟨h, ?_⟩
  have e : ∑ a, min (q12 a) (occ crossed a) = 3 := by decide
  exact e ▸ (pccs_iff_scsA_guards crossed q12).mp h

theorem crossed_q11 : ¬∃ y : List (Fin 2), (∀ a, y.count a = 1) ∧ ∀ i, crossed i <+ y := by
  rw [pccs_iff_scs_guards]
  rintro ⟨w, hw, hx, -⟩
  have hw2 : w.length ≤ 2 := by simpa using hw
  have h0 := (hx 0).eq_of_length_le (by simpa [crossed] using hw2)
  have h1 := (hx 1).eq_of_length_le (by simpa [crossed] using hw2)
  rw [← h1] at h0
  simp [crossed] at h0

/-- The string `00`. -/
def dbl : Fin 1 → List (Fin 2)
  | 0 => [0, 0]

/-- No zero and two ones. -/
def q02 : Fin 2 → ℕ
  | 0 => 0
  | 1 => 2

theorem guards_needed :
    ScsA dbl (∑ a, q02 a) ∧ ¬∃ y, (∀ a, y.count a = q02 a) ∧ ∀ i, dbl i <+ y := by
  refine ⟨⟨[0, 0], by decide, by decide⟩, ?_⟩
  rintro ⟨y, hy, hx⟩
  have h := (hx 0).count_le 0
  rw [hy] at h
  simp [dbl, q02] at h

/-- The string `0`. -/
def single : Fin 1 → List (Fin 2)
  | 0 => [0]

/-- Five zeros and no one. -/
def q50 : Fin 2 → ℕ
  | 0 => 5
  | 1 => 0

theorem cap_five :
    (∀ a, min (q50 a) (occ single a) = if a = 0 then 1 else 0) ∧
      (∃ y, (∀ a, y.count a = q50 a) ∧ ∀ i, single i <+ y) ∧
      ∃ y, (∀ a, y.count a = min (q50 a) (occ single a)) ∧ ∀ i, single i <+ y :=
  ⟨by decide, ⟨[0, 0, 0, 0, 0], by decide, by decide⟩, ⟨[0], by decide, by decide⟩⟩

/-! ## Locks -/

/-- A ring of the two followers and the four pacers. -/
def ring6 : Fin 2 ⊕ Option (Fin 3) → Fin 2 ⊕ Option (Fin 3)
  | .inl 0 => .inl 1
  | .inl 1 => .inr none
  | .inr none => .inr (some 0)
  | .inr (some 0) => .inr (some 1)
  | .inr (some 1) => .inr (some 2)
  | .inr (some 2) => .inl 0

theorem ring6_fix : ∀ t, ring6 t ≠ t := by decide

theorem ring6_cyc : ∀ t t', ∃ n, ring6^[n] t = t' := by
  have h : ∀ t t', ∃ n < 6, ring6^[n] t = t' := by decide
  exact fun t t' => (h t t').imp fun _ hn => hn.2

/-- The follower blocks first, then the pacers. -/
abbrev order6 : List (Fin 2 ⊕ Option (Fin 3)) :=
  [.inl 0, .inl 1, .inr none, .inr (some 0), .inr (some 1), .inr (some 2)]

theorem order6_nodup : order6.Nodup := by decide

theorem order6_all : ∀ t, t ∈ order6 := by decide

theorem stair_size :
    (OneWord.oneWord ring6 order6 (fun i => cyc 3 (stair i)) (cycCount 3 3)).length = 172 ∧
      (OneWord.oneWord ring6 order6 (fun i => cyc 3 (stair i)) (cycCount 3 2)).length = 160 ∧
      Fintype.card (Lock 2 (Option (Fin 3))) = 13 ∧
      Fintype.card (Lock 2 (Option (Fin 3)) ⊕ (Fin 2 ⊕ Option (Fin 3))) = 19 :=
  ⟨by decide +kernel, by decide +kernel, card_lock_cyc, card_oneWord_cyc⟩

/-- Budget three: the six scripts are stuck, by `012`. -/
theorem stair_three :
    system.closure (Stuck system Final)
      (root (scripts ring6 (fun i => cyc 3 (stair i)) (cycCount 3 3))) :=
  (stuck_scripts_iff_scsA ring6_fix ring6_cyc stair 3).mpr stair_scs

/-- Budget two: the six scripts are deadlock free. -/
theorem stair_two :
    DeadlockFree system Final (root (scripts ring6 (fun i => cyc 3 (stair i)) (cycCount 3 2))) := by
  rw [deadlockFree_iff_not_closure_stuck, stuck_scripts_iff_scsA ring6_fix ring6_cyc stair 2]
  exact stair_not_scs

/-- Budget three: six copies of the one word are stuck. -/
theorem stair_word_three :
    system.closure (Stuck system Final) (root fun _ : Fin 6 =>
      OneWord.oneWord ring6 order6 (fun i => cyc 3 (stair i)) (cycCount 3 3)) :=
  (stuck_oneWord_iff_scsA ring6_fix ring6_cyc order6_nodup order6_all (by simp) stair 3).mpr
    stair_scs

/-- Budget two: six copies of the one word are deadlock free. -/
theorem stair_word_two :
    DeadlockFree system Final (root fun _ : Fin 6 =>
      OneWord.oneWord ring6 order6 (fun i => cyc 3 (stair i)) (cycCount 3 2)) := by
  rw [deadlockFree_iff_not_closure_stuck,
    stuck_oneWord_iff_scsA ring6_fix ring6_cyc order6_nodup order6_all (by simp) stair 2]
  exact stair_not_scs

end Minerva.Process.Deadlock.SupersequenceAlphabetExamples

/-- info: 'Minerva.Process.Deadlock.SupersequenceAlphabetExamples.cyc_three' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceAlphabetExamples.cyc_three

/-- info: 'Minerva.Process.Deadlock.SupersequenceAlphabetExamples.cyc_four' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceAlphabetExamples.cyc_four

/-- info: 'Minerva.Process.Deadlock.SupersequenceAlphabetExamples.cyc_two_tern' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceAlphabetExamples.cyc_two_tern

/-- info: 'Minerva.Process.Deadlock.SupersequenceAlphabetExamples.stair_scs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceAlphabetExamples.stair_scs

/-- info: 'Minerva.Process.Deadlock.SupersequenceAlphabetExamples.stair_not_scs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceAlphabetExamples.stair_not_scs

/-- info: 'Minerva.Process.Deadlock.SupersequenceAlphabetExamples.stair_code_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceAlphabetExamples.stair_code_three

/-- info: 'Minerva.Process.Deadlock.SupersequenceAlphabetExamples.stair_code_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceAlphabetExamples.stair_code_two

/-- info: 'Minerva.Process.Deadlock.SupersequenceAlphabetExamples.shift_needed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceAlphabetExamples.shift_needed

/-- info: 'Minerva.Process.Deadlock.SupersequenceAlphabetExamples.crossed_q12' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceAlphabetExamples.crossed_q12

/-- info: 'Minerva.Process.Deadlock.SupersequenceAlphabetExamples.crossed_q11' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceAlphabetExamples.crossed_q11

/-- info: 'Minerva.Process.Deadlock.SupersequenceAlphabetExamples.guards_needed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceAlphabetExamples.guards_needed

/-- info: 'Minerva.Process.Deadlock.SupersequenceAlphabetExamples.cap_five' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceAlphabetExamples.cap_five

/-- info: 'Minerva.Process.Deadlock.SupersequenceAlphabetExamples.ring6_fix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceAlphabetExamples.ring6_fix

/-- info: 'Minerva.Process.Deadlock.SupersequenceAlphabetExamples.ring6_cyc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceAlphabetExamples.ring6_cyc

/-- info: 'Minerva.Process.Deadlock.SupersequenceAlphabetExamples.order6_nodup' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceAlphabetExamples.order6_nodup

/-- info: 'Minerva.Process.Deadlock.SupersequenceAlphabetExamples.order6_all' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceAlphabetExamples.order6_all

/-- info: 'Minerva.Process.Deadlock.SupersequenceAlphabetExamples.stair_size' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceAlphabetExamples.stair_size

/-- info: 'Minerva.Process.Deadlock.SupersequenceAlphabetExamples.stair_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceAlphabetExamples.stair_three

/-- info: 'Minerva.Process.Deadlock.SupersequenceAlphabetExamples.stair_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceAlphabetExamples.stair_two

/-- info: 'Minerva.Process.Deadlock.SupersequenceAlphabetExamples.stair_word_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceAlphabetExamples.stair_word_three

/-- info: 'Minerva.Process.Deadlock.SupersequenceAlphabetExamples.stair_word_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceAlphabetExamples.stair_word_two
