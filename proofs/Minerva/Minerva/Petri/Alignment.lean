import Minerva.Petri.Synchronization
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Aligning component places and selected actions

An injective place map gives each local resource one global coordinate. An
event selects either one local action or no contribution. Distinct components
may overlap: alignment does not assert disjoint ownership of global resources.
The global initial marking is supplied independently, never extended or summed.
-/

namespace Minerva.Petri

open MinervaOrder.PetriNet

variable {L G A E : Type*} [Fintype L] [DecidableEq G]

/-- Extend a local row by zero outside the image of its place embedding. -/
def extendRow (place : L ↪ G) (row : L → ℕ) (p : G) : ℕ :=
  ∑ q, if place q = p then row q else 0

theorem extendRow_at (place : L ↪ G) (row : L → ℕ) (q : L) :
    extendRow place row (place q) = row q := by
  classical
  simp [extendRow, place.injective.eq_iff]

theorem extendRow_outside (place : L ↪ G) (row : L → ℕ) (p : G)
    (outside : ∀ q, place q ≠ p) : extendRow place row p = 0 := by
  simp [extendRow, outside]

/-- Align a component with the global event alphabet and agreed initial marking. -/
def align (initial : G → ℕ) (place : L ↪ G) (select : E → Option A)
    (component : Net L A) : Net G E where
  pre p e := (select e).elim 0 (fun a => extendRow place (fun q => component.pre q a) p)
  post p e := (select e).elim 0 (fun a => extendRow place (fun q => component.post q a) p)
  initial := initial

theorem align_selected (initial : G → ℕ) (place : L ↪ G) (select : E → Option A)
    (component : Net L A) {e : E} {a : A} (selected : select e = some a) (q : L) :
    (align initial place select component).pre (place q) e = component.pre q a ∧
    (align initial place select component).post (place q) e = component.post q a := by
  simp [align, selected, extendRow_at]

theorem align_absent (initial : G → ℕ) (place : L ↪ G) (select : E → Option A)
    (component : Net L A) {e : E} (absent : select e = none) (p : G) :
    (align initial place select component).pre p e = 0 ∧
    (align initial place select component).post p e = 0 := by
  simp [align, absent]

theorem align_outside (initial : G → ℕ) (place : L ↪ G) (select : E → Option A)
    (component : Net L A) (e : E) (p : G) (outside : ∀ q, place q ≠ p) :
    (align initial place select component).pre p e = 0 ∧
    (align initial place select component).post p e = 0 := by
  cases h : select e <;> simp [align, h, extendRow_outside place _ p outside]

/-- For one contribution, enabledness is exactly the selected local demand. -/
theorem align_enabled_iff (initial m : G → ℕ) (place : L ↪ G) (select : E → Option A)
    (component : Net L A) (e : E) :
    Enabled (align initial place select component) m e ↔
      ∀ a, select e = some a → Enabled component (fun q => m (place q)) a := by
  constructor
  · intro enabled a selected q
    have entry := (align_selected initial place select component selected q).1
    rw [← entry]
    exact enabled (place q)
  · intro localEnabled p
    cases h : select e with
    | none => simp [align, h]
    | some a =>
      by_cases inside : ∃ q, place q = p
      · obtain ⟨q, rfl⟩ := inside
        rw [(align_selected initial place select component h q).1]
        exact localEnabled a h q
      · have outside : ∀ q, place q ≠ p := by simpa using inside
        rw [(align_outside initial place select component e p outside).1]
        exact Nat.zero_le _

/-- This projection concerns one aligned contribution, before synchronization. -/
theorem align_fire_selected (initial m : G → ℕ) (place : L ↪ G) (select : E → Option A)
    (component : Net L A) {e : E} {a : A} (selected : select e = some a)
    (enabled : Enabled (align initial place select component) m e) (q : L) :
    fire (align initial place select component) m e enabled (place q) =
      fire component (fun q => m (place q)) a
        ((align_enabled_iff initial m place select component e).mp enabled a selected) q := by
  obtain ⟨pre, post⟩ := align_selected initial place select component selected q
  simp only [fire, pre, post]

theorem align_fire_outside (initial m : G → ℕ) (place : L ↪ G) (select : E → Option A)
    (component : Net L A) (e : E)
    (enabled : Enabled (align initial place select component) m e)
    (p : G) (outside : ∀ q, place q ≠ p) :
    fire (align initial place select component) m e enabled p = m p := by
  obtain ⟨pre, post⟩ := align_outside initial place select component e p outside
  simp only [fire, pre, post, Nat.sub_zero, Nat.add_zero]

end Minerva.Petri

/-- info: 'Minerva.Petri.extendRow_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Petri.extendRow_at

/-- info: 'Minerva.Petri.extendRow_outside' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Petri.extendRow_outside

/-- info: 'Minerva.Petri.align_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Petri.align_selected

/-- info: 'Minerva.Petri.align_absent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Petri.align_absent

/-- info: 'Minerva.Petri.align_outside' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Petri.align_outside

/-- info: 'Minerva.Petri.align_enabled_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Petri.align_enabled_iff

/-- info: 'Minerva.Petri.align_fire_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Petri.align_fire_selected

/-- info: 'Minerva.Petri.align_fire_outside' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Petri.align_fire_outside
