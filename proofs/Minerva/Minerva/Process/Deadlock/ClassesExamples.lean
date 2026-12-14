import Minerva.Process.Deadlock.Classes

/-!
# Pins for contextual classes

* `empty_and_letter`: over the five locks of one string and one letter, the follower of
  the empty string and the follower of the one-letter string are not equivalent, for
  every ring order.
* `swapped_bits`: over the nine locks of two strings and two letters, the followers of
  `0 1` and `1 0` are separated although the two strings have the same letter counts.
* `follower_pin`: the follower of the empty string is its gate around its ring block.

The pins instantiate `Classes.separated_followers_of_count` and
`Classes.separated_followers`.
-/

namespace Minerva.Process.Deadlock.ClassesExamples

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks
open Minerva.Process.Deadlock.Supersequence
open Minerva.Process.Deadlock.Classes

attribute [local instance 2000] instBEqOfDecidableEq

theorem empty_and_letter {succ : Fin 1 ⊕ Unit → Fin 1 ⊕ Unit} (hfix : ∀ t, succ t ≠ t)
    (hcyc : ∀ t t', ∃ n, succ^[n] t = t') :
    ¬Equiv (follower succ 0 []) (follower succ 0 [()]) :=
  haveI : Nonempty (Fin 1 ⊕ Unit) := ⟨.inr ()⟩
  not_equiv_of_separated
    (separated_followers_of_count hfix hcyc 0 (a := ()) (by decide))

theorem swapped_bits {succ : Fin 2 ⊕ Bool → Fin 2 ⊕ Bool} (hfix : ∀ t, succ t ≠ t)
    (hcyc : ∀ t t', ∃ n, succ^[n] t = t') :
    Separated (follower succ 0 [false, true]) (follower succ 0 [true, false]) :=
  haveI : Nonempty (Fin 2 ⊕ Bool) := ⟨.inr true⟩
  separated_followers hfix hcyc (i := 0) (j := 1) (by decide) (by decide)

theorem follower_pin (succ : Fin 1 ⊕ Unit → Fin 1 ⊕ Unit) :
    follower succ 0 ([] : List Unit) =
      [.acquire (.gate 0), .acquire (.ring (.inl 0)), .acquire (.ring (succ (.inl 0))),
        .release (.ring (succ (.inl 0))), .release (.ring (.inl 0)), .release (.gate 0)] :=
  rfl

end Minerva.Process.Deadlock.ClassesExamples

/-- info: 'Minerva.Process.Deadlock.ClassesExamples.empty_and_letter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ClassesExamples.empty_and_letter

/-- info: 'Minerva.Process.Deadlock.ClassesExamples.swapped_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ClassesExamples.swapped_bits

/-- info: 'Minerva.Process.Deadlock.ClassesExamples.follower_pin' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.ClassesExamples.follower_pin
