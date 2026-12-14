import Minerva.Process.Deadlock.SupersequenceLength

/-!
# Length-bounded supersequence exhibits

Pins for `Deadlock.SupersequenceLength`.

* `code_needs_delimiter`: code each bit `b` as `b` followed by its complement, with no
  delimiter. The codes of `0` and `11` are both sublists of `1010`, a word with two of
  each bit, yet `0` and `11` have no common supersequence of length two. A code with
  equal letter counts does not synchronize by itself.
* `split_needs_absent`: `sublist_split` needs the letter absent on both sides of the
  right word.
* `crossed_three`, `crossed_two`: the strings `01` and `10`. With budget three, five
  copies of one word reach a stuck state (`010`); with budget two they are deadlock
  free. The word has 120 and 112 operations over 16 locks (`crossed_size`).

These are semantic witnesses, not claims about a Rust source program.
-/

namespace Minerva.Process.Deadlock.SupersequenceLengthExamples

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks
open Minerva.Process.Deadlock.Supersequence
open Minerva.Process.Deadlock.SupersequenceLength
open scoped List

/-! ## Strings -/

/-- Each bit, then its complement. -/
def pairCode (w : List Bool) : List Bool :=
  w.flatMap fun b => [b, !b]

/-- `0` and `11`. -/
def short : Fin 2 → List Bool
  | 0 => [false]
  | 1 => [true, true]

theorem code_needs_delimiter :
    (∀ i, pairCode (short i) <+ [true, false, true, false]) ∧ ¬Scs short 2 := by
  refine ⟨by decide, ?_⟩
  rintro ⟨w, hw, hx⟩
  have h0 := (hx 0).count_le false
  have h1 := (hx 1).count_le true
  have e0 : (short 0).count false = 1 := by decide
  have e1 : (short 1).count true = 2 := by decide
  have hlen := List.count_true_add_count_false w
  rw [e0] at h0
  rw [e1] at h1
  omega

theorem split_needs_absent :
    [true] ++ false :: [] <+ [false, true] ++ false :: [] ∧ ¬[true] <+ ([] : List Bool) := by
  decide

/-! ## One word -/

/-- The crossed strings `01` and `10`. -/
def crossed : Fin 2 → List Bool
  | 0 => [false, true]
  | 1 => [true, false]

/-- A ring of the two followers and the three pacers. -/
def ring5 : Fin 2 ⊕ Option Bool → Fin 2 ⊕ Option Bool
  | .inl 0 => .inl 1
  | .inl 1 => .inr none
  | .inr none => .inr (some false)
  | .inr (some false) => .inr (some true)
  | .inr (some true) => .inl 0

theorem ring5_fix : ∀ t, ring5 t ≠ t := by decide

theorem ring5_cyc : ∀ t t', ∃ n, ring5^[n] t = t' := by
  have h : ∀ t t', ∃ n < 5, ring5^[n] t = t' := by decide
  exact fun t t' => (h t t').imp fun _ hn => hn.2

/-- The follower blocks first, then the pacers. -/
abbrev order5 : List (Fin 2 ⊕ Option Bool) :=
  [.inl 0, .inl 1, .inr none, .inr (some false), .inr (some true)]

theorem order5_nodup : order5.Nodup := by decide

theorem order5_all : ∀ t, t ∈ order5 := by
  rintro (i | _ | b)
  · fin_cases i <;> simp
  · simp
  · cases b <;> simp

theorem crossed_size :
    (OneWord.oneWord ring5 order5 (fun i => tern (crossed i)) (ternCount 3)).length = 120 ∧
      (OneWord.oneWord ring5 order5 (fun i => tern (crossed i)) (ternCount 2)).length = 112 ∧
      Fintype.card (Lock 2 (Option Bool) ⊕ (Fin 2 ⊕ Option Bool)) = 16 :=
  ⟨by decide, by decide, card_oneWord_tern⟩

/-- Budget three: five copies of the one word are stuck, by `010`. -/
theorem crossed_three :
    system.closure (Stuck system Final) (root fun _ : Fin 5 =>
      OneWord.oneWord ring5 order5 (fun i => tern (crossed i)) (ternCount 3)) :=
  (stuck_oneWord_iff_scs ring5_fix ring5_cyc order5_nodup order5_all (by simp) crossed 3).mpr
    ⟨[false, true, false], by decide, by decide⟩

/-- Budget two: five copies of the one word are deadlock free. -/
theorem crossed_two :
    DeadlockFree system Final (root fun _ : Fin 5 =>
      OneWord.oneWord ring5 order5 (fun i => tern (crossed i)) (ternCount 2)) := by
  rw [deadlockFree_iff_not_closure_stuck,
    stuck_oneWord_iff_scs ring5_fix ring5_cyc order5_nodup order5_all (by simp) crossed 2]
  rintro ⟨w, hw, hx⟩
  have h0 := (hx 0).eq_of_length_le (by simpa [crossed] using hw)
  have h1 := (hx 1).eq_of_length_le (by simpa [crossed] using hw)
  rw [← h1] at h0
  simp [crossed] at h0

end Minerva.Process.Deadlock.SupersequenceLengthExamples

/-- info: 'Minerva.Process.Deadlock.SupersequenceLengthExamples.code_needs_delimiter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceLengthExamples.code_needs_delimiter

/-- info: 'Minerva.Process.Deadlock.SupersequenceLengthExamples.split_needs_absent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceLengthExamples.split_needs_absent

/-- info: 'Minerva.Process.Deadlock.SupersequenceLengthExamples.ring5_fix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceLengthExamples.ring5_fix

/-- info: 'Minerva.Process.Deadlock.SupersequenceLengthExamples.ring5_cyc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceLengthExamples.ring5_cyc

/-- info: 'Minerva.Process.Deadlock.SupersequenceLengthExamples.order5_nodup' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceLengthExamples.order5_nodup

/-- info: 'Minerva.Process.Deadlock.SupersequenceLengthExamples.order5_all' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceLengthExamples.order5_all

/-- info: 'Minerva.Process.Deadlock.SupersequenceLengthExamples.crossed_size' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceLengthExamples.crossed_size

/-- info: 'Minerva.Process.Deadlock.SupersequenceLengthExamples.crossed_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceLengthExamples.crossed_three

/-- info: 'Minerva.Process.Deadlock.SupersequenceLengthExamples.crossed_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceLengthExamples.crossed_two
