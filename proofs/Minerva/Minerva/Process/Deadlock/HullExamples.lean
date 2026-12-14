import Minerva.Process.Deadlock.Hull

/-!
# Hull exhibits

Pins for `Deadlock.Hull` on `+B +A -B -A` beside `+A +B -A -B`, the pin of `GridExamples` with
threads `false` and `true`. Lock `0` is `A`, lock `1` is `B`; a vector `fun _ => n` is (n, n).

* `pin_acquireOnce`: each word acquires each lock once.
* `pin_outside`, `pin_succ_illegal`: (1, 1) is outside the hull, and both of its successors,
  (2, 1) and (1, 2), are illegal.
* `pin_witness`, `pin_stuck`: (1, 1) is a witness of the local test, and `Hull.stuck_iff_hull`
  gives the stuck state.
* `pin_hull_legal`: (3, 3) is in the hull and legal. The boxes of `A` and `B` meet at (2, 2),
  so `A` and `B` are tied, and (3, 3) is the maximum of (3, 1) in the box of `A` and (1, 3) in
  the box of `B`. The hull is larger than the set of illegal vectors.
  `GridExamples.pin_source` shows that (3, 3) is not reached.

Box and legality facts are decided. These are semantic witnesses, not claims about a Rust
source program.
-/

namespace Minerva.Process.Deadlock.HullExamples

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks
open Minerva.Process.Deadlock.Grid
open Minerva.Process.Deadlock.Clone
open Minerva.Process.Deadlock.Hull

/-- `+B +A -B -A` beside `+A +B -A -B`. -/
def pin : Bool → List (Op (Fin 2))
  | false => [.acquire 1, .acquire 0, .release 1, .release 0]
  | true => [.acquire 0, .acquire 1, .release 0, .release 1]

theorem pin_wf : WF pin := (wf_iff pin).mpr (by decide)

theorem pin_acquireOnce : AcquireOnce pin := by
  have key : ∀ (i : Bool) (β β' : Fin 4) (c : Fin 2), (pin i)[β.val]? = some (.acquire c) →
      (pin i)[β'.val]? = some (.acquire c) → β = β' := by decide
  have hlen : ∀ (i : Bool) (β : ℕ) (c : Fin 2), (pin i)[β]? = some (.acquire c) → β < 4 := by
    intro i β c h
    have := (List.getElem?_eq_some_iff.mp h).1
    cases i <;> simpa [pin] using this
  intro i β β' c h h'
  exact congrArg Fin.val (key i ⟨β, hlen i β c h⟩ ⟨β', hlen i β' c h'⟩ c h h')

/-- (1, 1) is outside the hull: no box has a point below it. -/
theorem pin_outside : ¬Hne pin (fun _ => 1) := by
  have key : ∀ (a x y : Fin 2), ¬(Holds pin false a x ∧ Holds pin true a y) := by
    unfold Holds
    decide
  rintro ⟨a, b, -, k₁, k₂, h₁, -, he⟩
  have hx : k₁ false < 2 := by
    have := congrFun he false
    simp only [sup_apply] at this
    omega
  have hy : k₁ true < 2 := by
    have := congrFun he true
    simp only [sup_apply] at this
    omega
  exact key a ⟨_, hx⟩ ⟨_, hy⟩ ⟨h₁ false, h₁ true⟩

/-- Both successors of (1, 1) are illegal. -/
theorem pin_succ_illegal :
    ¬Legal pin (Function.update (fun _ => 1) false 2) ∧
      ¬Legal pin (Function.update (fun _ => 1) true 2) := by
  decide

/-- (1, 1) is a witness of the local test. -/
theorem pin_witness : Witness pin (fun _ => 1) := by
  refine ⟨fun t => by cases t <;> decide, pin_outside, ⟨false, by decide⟩, fun t _ => ?_⟩
  cases t
  · exact hne_of_box (a := 0) (by unfold Box Holds; decide)
  · exact hne_of_box (a := 1) (by unfold Box Holds; decide)

/-- The local test gives the stuck state. -/
theorem pin_stuck : system.closure (Stuck system Final) (root pin) :=
  (stuck_iff_hull pin_wf pin_acquireOnce).mpr ⟨_, pin_witness⟩

/-- (3, 3) is in the hull and legal. -/
theorem pin_hull_legal : Hne pin (fun _ => 3) ∧ Legal pin (fun _ => 3) := by
  have b0 : Box pin 0 (fun _ => 2) := by unfold Box Holds; decide
  have b1 : Box pin 1 (fun _ => 2) := by unfold Box Holds; decide
  have c0 : Box pin 0 (fun t => bif t then 1 else 3) := by unfold Box Holds; decide
  have c1 : Box pin 1 (fun t => bif t then 3 else 1) := by unfold Box Holds; decide
  refine ⟨⟨0, 1, .merge (.refl 0) (.refl 1)
    ⟨_, ⟨_, _, b0, b0, (sup_self _).symm⟩, ⟨_, _, b1, b1, (sup_self _).symm⟩⟩,
    _, _, c0, c1, funext fun t => by cases t <;> rfl⟩, by decide⟩

end Minerva.Process.Deadlock.HullExamples

/-- info: 'Minerva.Process.Deadlock.HullExamples.pin_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.HullExamples.pin_wf

/-- info: 'Minerva.Process.Deadlock.HullExamples.pin_acquireOnce' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.HullExamples.pin_acquireOnce

/-- info: 'Minerva.Process.Deadlock.HullExamples.pin_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.HullExamples.pin_outside

/-- info: 'Minerva.Process.Deadlock.HullExamples.pin_succ_illegal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.HullExamples.pin_succ_illegal

/-- info: 'Minerva.Process.Deadlock.HullExamples.pin_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.HullExamples.pin_witness

/-- info: 'Minerva.Process.Deadlock.HullExamples.pin_stuck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.HullExamples.pin_stuck

/-- info: 'Minerva.Process.Deadlock.HullExamples.pin_hull_legal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.HullExamples.pin_hull_legal
