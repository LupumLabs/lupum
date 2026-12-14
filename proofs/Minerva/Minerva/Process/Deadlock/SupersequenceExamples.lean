import Minerva.Process.Deadlock.Supersequence
import Mathlib.Data.Bool.Count

/-!
# Supersequence exhibits

Pins for `Deadlock.Supersequence` over the two letters of `Bool`. One string
`false true` with one phase of each letter is stuck, by the theorem and by an explicit
schedule decided on the script semantics of `Locks`. One string `false false` with one
phase of each letter is deadlock free. Two crossed strings `false true` and
`true false` are deadlock free with one phase of each letter and stuck with a second
phase of `false`: the supersequence `false true false`. These are semantic witnesses,
not claims about a Rust source program.
-/

namespace Minerva.Process.Deadlock.SupersequenceExamples

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks
open Minerva.Process.Deadlock.Supersequence
open scoped List

/-- The ring of one follower and two pacers. -/
def ring3 : Fin 1 ⊕ Bool → Fin 1 ⊕ Bool
  | .inl _ => .inr false
  | .inr false => .inr true
  | .inr true => .inl 0

theorem ring3_fix : ∀ t, ring3 t ≠ t := by decide

theorem ring3_cyc : ∀ t t', ∃ n, ring3^[n] t = t' := by
  have h : ∀ t t', ∃ n < 3, ring3^[n] t = t' := by decide
  exact fun t t' => (h t t').imp fun _ hn => hn.2

/-- The ring of two followers and two pacers. -/
def ring4 : Fin 2 ⊕ Bool → Fin 2 ⊕ Bool
  | .inl 0 => .inl 1
  | .inl 1 => .inr false
  | .inr false => .inr true
  | .inr true => .inl 0

theorem ring4_fix : ∀ t, ring4 t ≠ t := by decide

theorem ring4_cyc : ∀ t t', ∃ n, ring4^[n] t = t' := by
  have h : ∀ t t', ∃ n < 4, ring4^[n] t = t' := by decide
  exact fun t t' => (h t t').imp fun _ hn => hn.2

/-- The follower moves. -/
abbrev F : Fin 1 ⊕ Bool := .inl 0

/-- The pacer of `false` moves. -/
abbrev P0 : Fin 1 ⊕ Bool := .inr false

/-- The pacer of `true` moves. -/
abbrev P1 : Fin 1 ⊕ Bool := .inr true

/-- `false true` with one phase of each letter is stuck: the word is its own
supersequence. -/
theorem ft_stuck :
    ∃ s, system.Reach (root (scripts ring3 (fun _ => [false, true]) fun _ => 1)) s ∧
      Stuck system Final s :=
  (stuck_iff_supersequence ring3_fix ring3_cyc _ _).mpr
    ⟨[false, true], by decide, fun _ => List.Sublist.refl _⟩

/-- The same verdict by an explicit schedule on the script semantics. -/
theorem ft_schedule :
    ∃ s, system.Path
        [P0, P0, P0, P0, P0, P1, P1, P1, F, F, F, P0, P0, F, F, P0, P1, P1, F, F, P1, P1,
          F, F, F, P1]
        (root (scripts ring3 (fun _ => [false, true]) fun _ => 1)) s ∧
      Stuck system Final s := by
  refine ⟨_, run_path (w := [P0, P0, P0, P0, P0, P1, P1, P1, F, F, F, P0, P0, F, F, P0, P1, P1,
    F, F, P1, P1, F, F, F, P1]) rfl, ?_, ?_⟩
  · rw [terminal_iff]
    decide
  · unfold Final
    decide

/-- `false false` with one phase of each letter is deadlock free: one phase of `false`
does not serve the string twice. -/
theorem ff_deadlockFree :
    DeadlockFree system Final (root (scripts ring3 (fun _ => [false, false]) fun _ => 1)) := by
  refine (deadlockFree_iff_no_supersequence ring3_fix ring3_cyc _ _).mpr ?_
  rintro ⟨y, hcount, hsub⟩
  have h := (hsub 0).count_le false
  rw [hcount false] at h
  simp at h

/-- The two crossed strings. -/
def crossed : Fin 2 → List Bool
  | 0 => [false, true]
  | 1 => [true, false]

/-- Crossed strings with one phase of each letter are deadlock free: a word with one
`false` and one `true` has length two and cannot hold both orders. -/
theorem crossed_deadlockFree :
    DeadlockFree system Final (root (scripts ring4 crossed fun _ => 1)) := by
  refine (deadlockFree_iff_no_supersequence ring4_fix ring4_cyc _ _).mpr ?_
  rintro ⟨y, hcount, hsub⟩
  have hlen : y.length = 2 := by
    rw [← List.count_true_add_count_false y, hcount true, hcount false]
  have h0 := (hsub 0).eq_of_length (by simp [crossed, hlen])
  have h1 := (hsub 1).eq_of_length (by simp [crossed, hlen])
  rw [← h1] at h0
  simp [crossed] at h0

/-- Crossed strings with a second phase of `false` are stuck: `false true false`. -/
theorem crossed_stuck :
    ∃ s, system.Reach (root (scripts ring4 crossed fun b => if b then 1 else 2)) s ∧
      Stuck system Final s :=
  (stuck_iff_supersequence ring4_fix ring4_cyc _ _).mpr
    ⟨[false, true, false], by decide, by decide⟩

end Minerva.Process.Deadlock.SupersequenceExamples

/-- info: 'Minerva.Process.Deadlock.SupersequenceExamples.ring3_fix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceExamples.ring3_fix

/-- info: 'Minerva.Process.Deadlock.SupersequenceExamples.ring3_cyc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceExamples.ring3_cyc

/-- info: 'Minerva.Process.Deadlock.SupersequenceExamples.ring4_fix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceExamples.ring4_fix

/-- info: 'Minerva.Process.Deadlock.SupersequenceExamples.ring4_cyc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceExamples.ring4_cyc

/-- info: 'Minerva.Process.Deadlock.SupersequenceExamples.ft_stuck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceExamples.ft_stuck

/-- info: 'Minerva.Process.Deadlock.SupersequenceExamples.ft_schedule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceExamples.ft_schedule

/-- info: 'Minerva.Process.Deadlock.SupersequenceExamples.ff_deadlockFree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceExamples.ff_deadlockFree

/-- info: 'Minerva.Process.Deadlock.SupersequenceExamples.crossed_deadlockFree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceExamples.crossed_deadlockFree

/-- info: 'Minerva.Process.Deadlock.SupersequenceExamples.crossed_stuck' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceExamples.crossed_stuck
