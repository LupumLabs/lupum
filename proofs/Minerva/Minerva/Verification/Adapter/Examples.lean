/- Six small instances run through the generated `adapter.validate`.

   `sameLetters` is `Exact`: C reaches the same letter after one silent step.
   `extraLetter` is `NonExact`: C also enables letter 1 at the start. `silentCycle` is
   `Invalid`: a silent row of H does not decrease the rank. `cramped` is `sameLetters`
   with room for one pair, so its search is `Exhausted`; `unbudgeted` has no room and is
   `Invalid`. `decoupled` attains `widthBound`: with budget 49 it is `Exact`, and with budget
   48 it is `Exhausted`, so by `budget_of_complete` and `validate_exhausted_count` exactly 49
   pairs are reachable. Each `#guard` runs the generated code; these checks are tests, not
   theorems. -/
import Adapter.Funs

open Aeneas Aeneas.Std Result

namespace Minerva.Verification.Adapter.Examples

/-- Letters below `letters`, no input, no adapter domain, and one initial view. -/
def alphabet (letters : Std.Usize) : adapter.Alphabet :=
  ⟨letters, 0#usize, 0#usize, 0#usize, 0#usize, 0#usize, 0#usize, 1#usize⟩

/-- T with one memory and empty adapter tables. -/
def memoryless : adapter.Transducer :=
  ⟨1#usize, ⟨[0#u16], by scalar_tac⟩, ⟨[], by scalar_tac⟩, ⟨[], by scalar_tac⟩,
    ⟨[], by scalar_tac⟩⟩

/-- H: state 0 reads letter 0 and stops at state 1, marked `Success`. -/
def single : adapter.Plant :=
  ⟨2#usize, ⟨[⟨0#u16, .Letter 0#u16 1#u16⟩], by scalar_tac⟩,
    ⟨[none, some .Success], by scalar_tac⟩, ⟨[0#u32, 0#u32], by scalar_tac⟩⟩

/-- C: a silent step from state 0 to state 1, then letter 0 to state 2. -/
def delayed : adapter.Plant :=
  ⟨3#usize, ⟨[⟨0#u16, .Silent 1#u16⟩, ⟨1#u16, .Letter 0#u16 2#u16⟩], by scalar_tac⟩,
    ⟨[none, none, some .Success], by scalar_tac⟩, ⟨[1#u32, 0#u32, 0#u32], by scalar_tac⟩⟩

/-- C: letters 0 and 1 from state 0. -/
def wider : adapter.Plant :=
  ⟨2#usize, ⟨[⟨0#u16, .Letter 0#u16 1#u16⟩, ⟨0#u16, .Letter 1#u16 1#u16⟩], by scalar_tac⟩,
    ⟨[none, some .Success], by scalar_tac⟩, ⟨[0#u32, 0#u32], by scalar_tac⟩⟩

/-- H: a silent row from state 0 to itself. -/
def cyclic : adapter.Plant :=
  ⟨1#usize, ⟨[⟨0#u16, .Silent 0#u16⟩], by scalar_tac⟩, ⟨[none], by scalar_tac⟩,
    ⟨[0#u32], by scalar_tac⟩⟩

/-- One anchor at state 0 of each plant. -/
def anchors : alloc.vec.Vec adapter.Anchor := ⟨[⟨0#u16, 0#u16, 0#u16⟩], by scalar_tac⟩

/-- A budget above the visited pairs of each example; `sameLetters` visits two. -/
def budget : Std.Usize := 4#usize

/-- H and C read the same letter; C first takes one silent step. -/
def sameLetters : adapter.Instance :=
  ⟨alphabet 1#usize, single, delayed, anchors, memoryless, budget⟩

/-- C enables letter 1 at the start, and H does not. -/
def extraLetter : adapter.Instance :=
  ⟨alphabet 2#usize, single, wider, anchors, memoryless, budget⟩

/-- The silent row of H keeps rank 0. -/
def silentCycle : adapter.Instance :=
  ⟨alphabet 1#usize, cyclic, single, anchors, memoryless, budget⟩

/-- `sameLetters` with room for the start pair only. -/
def cramped : adapter.Instance := { sameLetters with budget := 1#usize }

/-- `sameLetters` without room for any pair. -/
def unbudgeted : adapter.Instance := { sameLetters with budget := 0#usize }

/-- A complete three-state plant on the letters `x`, `y`, `z`, `u`, `v` and `w`. On `x`, `y`
and `z` its subset construction reaches all seven nonempty sets from `{0}`: `x` rotates, `y`
adds state 1 to state 0, and `z` moves state 0 to state 1. The letters `u`, `v` and `w` loop
at every state. -/
def full (x y z u v w : Std.U16) : adapter.Plant :=
  ⟨3#usize, ⟨[⟨0#u16, .Letter x 1#u16⟩, ⟨1#u16, .Letter x 2#u16⟩, ⟨2#u16, .Letter x 0#u16⟩,
      ⟨0#u16, .Letter y 0#u16⟩, ⟨0#u16, .Letter y 1#u16⟩, ⟨1#u16, .Letter y 1#u16⟩,
      ⟨2#u16, .Letter y 2#u16⟩,
      ⟨0#u16, .Letter z 1#u16⟩, ⟨1#u16, .Letter z 1#u16⟩, ⟨2#u16, .Letter z 2#u16⟩,
      ⟨0#u16, .Letter u 0#u16⟩, ⟨1#u16, .Letter u 1#u16⟩, ⟨2#u16, .Letter u 2#u16⟩,
      ⟨0#u16, .Letter v 0#u16⟩, ⟨1#u16, .Letter v 1#u16⟩, ⟨2#u16, .Letter v 2#u16⟩,
      ⟨0#u16, .Letter w 0#u16⟩, ⟨1#u16, .Letter w 1#u16⟩, ⟨2#u16, .Letter w 2#u16⟩],
      by scalar_tac⟩,
    ⟨[none, none, none], by scalar_tac⟩, ⟨[0#u32, 0#u32, 0#u32], by scalar_tac⟩⟩

/-- H acts on the letters 0 to 2 and loops on 3 to 5; C acts on 3 to 5 and loops on 0 to 2.
Each word reaches the pair of its two projections, so all 7 * 7 = 49 pairs of nonempty sets
are reachable. Each side has three states and one memory, so `widthBound` is
(2^3 - 1) * (2^3 - 1) = 49. -/
def decoupled (b : Std.Usize) : adapter.Instance :=
  ⟨alphabet 6#usize, full 0#u16 1#u16 2#u16 3#u16 4#u16 5#u16,
    full 3#u16 4#u16 5#u16 0#u16 1#u16 2#u16, anchors, memoryless, b⟩

#guard match adapter.validate sameLetters with
  | ok .Exact => true
  | _ => false

#guard match adapter.validate extraLetter with
  | ok (.NonExact a w (.Letter l .Candidate)) => a.val == 0 && w.val.isEmpty && l.val == 1
  | _ => false

#guard match adapter.validate silentCycle with
  | ok (.Invalid (.Row .Canonical r .Rank)) => r.val == 0
  | _ => false

#guard match adapter.validate cramped with
  | ok (.Exhausted a n) => a.val == 0 && n.val == 1
  | _ => false

#guard match adapter.validate unbudgeted with
  | ok (.Invalid .Budget) => true
  | _ => false

/- Budget 49 gives `Exact`: by `budget_of_complete`, at most 49 pairs are reachable. -/
#guard match adapter.validate (decoupled 49#usize) with
  | ok .Exact => true
  | _ => false

/- Budget 48 gives `Exhausted` at anchor 0: by `validate_exhausted_count`, more than 48 pairs
   are reachable there. -/
#guard match adapter.validate (decoupled 48#usize) with
  | ok (.Exhausted a n) => a.val == 0 && n.val == 48
  | _ => false

end Minerva.Verification.Adapter.Examples

/-- info: 'Minerva.Verification.Adapter.Examples.alphabet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.Examples.alphabet

/-- info: 'Minerva.Verification.Adapter.Examples.memoryless' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.Examples.memoryless

/-- info: 'Minerva.Verification.Adapter.Examples.single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.Examples.single

/-- info: 'Minerva.Verification.Adapter.Examples.delayed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.Examples.delayed

/-- info: 'Minerva.Verification.Adapter.Examples.wider' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.Examples.wider

/-- info: 'Minerva.Verification.Adapter.Examples.cyclic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.Examples.cyclic

/-- info: 'Minerva.Verification.Adapter.Examples.anchors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.Examples.anchors

/-- info: 'Minerva.Verification.Adapter.Examples.budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.Examples.budget

/-- info: 'Minerva.Verification.Adapter.Examples.sameLetters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.Examples.sameLetters

/-- info: 'Minerva.Verification.Adapter.Examples.extraLetter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.Examples.extraLetter

/-- info: 'Minerva.Verification.Adapter.Examples.silentCycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.Examples.silentCycle

/-- info: 'Minerva.Verification.Adapter.Examples.cramped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.Examples.cramped

/-- info: 'Minerva.Verification.Adapter.Examples.unbudgeted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.Examples.unbudgeted

/-- info: 'Minerva.Verification.Adapter.Examples.full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.Examples.full

/-- info: 'Minerva.Verification.Adapter.Examples.decoupled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.Examples.decoupled
