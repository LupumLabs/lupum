import Minerva.Experiments.CutLogic.Frames
import MinervaOrder.FloorFamily

/-!
# Cut frames, punctured cut frames and antimatroid frames

The frame classes. A history is a poset `E` of events, `e ≤ f` when `e` must occur
before `f`. A cut is a down-closed set of events, and the cut frame `J(E)` orders the cuts by
inclusion. Mathlib's `LowerSet E` is exactly this frame: its order is inclusion, `⊥` is the
empty cut and `⊤` the complete cut `E`.

What the module owns:

* the frame shapes of the brief: `LowerSet E` (F1 when `E` is a finite poset), `Feasible A`
  for a family `A` of finite sets (F2 when `A` is rooted and `FloorFamily.Antimatroid A`
  holds), `Punctured L` for a frame with a greatest world, so `Punctured (LowerSet E)` is
  `J(E) - {E}` (F3d when `E` is a finite nonempty poset), `FeasiblePunctured A` (F3j when `A`
  is a rooted antimatroid with at least two members), and `FiniteCuts E`, the finite cuts of a
  possibly infinite history (F4 when `E` is a countably infinite poset whose events have
  finitely many predecessors);
* `Independent ι`: the events of `ι` with no causal order, so every set of events is a cut
  (`isLowerSet_independent`, in `Medvedev`);
* `Medvedev ι`: the nonempty finite subsets of `ι`, a smaller set being more informed;
* finiteness of `J(E)` for a finite history (`finite_lowerSet`); the empty cut is the root of
  `J(E) - {E}` when `E` is nonempty (`punctured_bot_le`); the union of a nonempty union-closed
  family is its greatest member (`feasible_le_carrier`, `carrier_mem`); and every proper cut
  of a poset with a greatest event `x` lies in `E - {x}` (`le_Iio_of_ne_top`);
* the class logics, as sets of formulas: `cutLogic` (F1: finite posets), `antimatroidLogic`
  (F2: rooted antimatroids), `puncturedCutLogic` (F3d: finite nonempty posets),
  `puncturedAntimatroidLogic` (F3j: rooted antimatroids with at least two members) and
  `finiteCutLogic` (F4: countably infinite posets whose events have finitely many
  predecessors). Histories and event types live in `Type`.

Reused, not owned: families of finite sets, `carrier`, `UnionClosed` and `Antimatroid` from
`MinervaOrder.FloorFamily`, and the complete lattice `LowerSet E` from Mathlib.
-/

namespace Minerva.Experiments.CutLogic

open MinervaOrder.FloorFamily

universe u

/-- The events of `ι` with no causal order between distinct events. -/
def Independent (ι : Type u) : Type u := ι

namespace Independent

variable {ι : Type u}

instance : PartialOrder (Independent ι) where
  le a b := a = b
  le_refl _ := rfl
  le_trans _ _ _ first second := first.trans second
  le_antisymm _ _ first _ := first

theorem le_iff {a b : Independent ι} : a ≤ b ↔ a = b := Iff.rfl

instance [Finite ι] : Finite (Independent ι) := ‹Finite ι›
instance [Nonempty ι] : Nonempty (Independent ι) := ‹Nonempty ι›
instance [DecidableEq ι] : DecidableEq (Independent ι) := ‹DecidableEq ι›

instance [Fintype ι] : Fintype (Independent ι) := ‹Fintype ι›

/-- An event of `ι`. -/
def of (i : ι) : Independent ι := i

/-- The underlying element of `ι`. -/
def event (e : Independent ι) : ι := e

@[simp] theorem event_of (i : ι) : event (of i) = i := rfl

@[simp] theorem of_event (e : Independent ι) : of (event e) = e := rfl

instance [DecidableEq ι] : DecidableRel (α := Independent ι) (· ≤ ·) :=
  fun a b => decidable_of_iff (a = b) le_iff.symm

end Independent

/-- The frame without its greatest world: a history that is never declared complete. -/
abbrev Punctured (L : Type u) [Preorder L] [OrderTop L] : Type u := {x : L // x ≠ ⊤}

/-- The feasible sets of a family, ordered by inclusion. -/
abbrev Feasible {α : Type u} [DecidableEq α] (A : Family α) : Type u :=
  {X : Finset α // X ∈ A}

/-- The feasible sets other than the union of the family. -/
abbrev FeasiblePunctured {α : Type u} [DecidableEq α] (A : Family α) : Type u :=
  {X : Finset α // X ∈ A ∧ X ≠ carrier A}

/-- The finite cuts of a history, ordered by inclusion: an unbounded future. -/
abbrev FiniteCuts (E : Type u) [Preorder E] : Type u := {X : LowerSet E // (X : Set E).Finite}

/-- The Medvedev frame on `ι`: nonempty finite sets, a smaller set being more informed. -/
abbrev Medvedev (ι : Type u) : Type u := {S : Finset ι // S.Nonempty}ᵒᵈ

section Cuts

variable {E : Type u} [Preorder E]

/-- A finite history has finitely many cuts. -/
theorem finite_lowerSet [Finite E] : Finite (LowerSet E) :=
  Finite.of_injective (fun X : LowerSet E => (X : Set E)) SetLike.coe_injective

instance [Finite E] : Finite (LowerSet E) := finite_lowerSet

theorem lowerSet_bot_ne_top [Nonempty E] : (⊥ : LowerSet E) ≠ ⊤ := by
  intro equal
  obtain ⟨e⟩ := ‹Nonempty E›
  have member : e ∈ ((⊤ : LowerSet E) : Set E) := by simp
  rw [← equal] at member
  simp at member

/-- The empty cut is the root of the punctured frame of a nonempty history. -/
theorem punctured_bot_le [Nonempty E] (X : Punctured (LowerSet E)) :
    (⟨⊥, lowerSet_bot_ne_top⟩ : Punctured (LowerSet E)) ≤ X :=
  bot_le (a := X.1)

/-- A cut that omits some event is proper. -/
theorem ne_top_of_not_mem {X : LowerSet E} {e : E} (absent : e ∉ X) : X ≠ ⊤ := by
  rintro rfl
  exact absent (by simp)

/-- When `x` is the greatest event, every proper cut lies in `E - {x}`. -/
theorem le_Iio_of_ne_top {E : Type u} [PartialOrder E] {x : E} (greatest : ∀ y, y ≤ x)
    {X : LowerSet E} (proper : X ≠ ⊤) : X ≤ LowerSet.Iio x := by
  intro y member
  refine LowerSet.mem_Iio_iff.mpr (lt_of_le_of_ne (greatest y) ?_)
  rintro rfl
  exact proper (top_unique fun z _ => X.lower (greatest z) member)

end Cuts

section Feasible

variable {α : Type u} [DecidableEq α]

/-- Every feasible set lies in the union of the family. -/
theorem feasible_le_carrier {A : Family α} (X : Feasible A) : X.1 ≤ carrier A :=
  Finset.le_sup (f := id) X.2

/-- The union of a nonempty union-closed family is a member: the complete history. -/
theorem carrier_mem {A : Family α} (union : UnionClosed A) (nonempty : A.Nonempty) :
    carrier A ∈ A :=
  (hasGreatest_iff A).mp (hasGreatest_of_unionClosed union nonempty)

end Feasible

section Classes

variable (Atom : Type*)

open MinervaOrder.Intuitionistic

/-- `Log(F1)`: the formulas valid on the cut frame of every finite poset. -/
def cutLogic : Set (Formula Atom) :=
  {φ | ∀ (E : Type) [PartialOrder E] [Finite E], Valid (LowerSet E) φ}

/-- `Log(F2)`: the formulas valid on the frame of every rooted antimatroid, a finite family of
finite sets. -/
def antimatroidLogic : Set (Formula Atom) :=
  {φ | ∀ (α : Type) [DecidableEq α] (A : Family α), Rooted A → Antimatroid A →
    Valid (Feasible A) φ}

/-- `Log(F3d)`: the formulas valid on `J(E) - {E}` for every finite nonempty poset `E`. -/
def puncturedCutLogic : Set (Formula Atom) :=
  {φ | ∀ (E : Type) [PartialOrder E] [Finite E], Nonempty E →
    Valid (Punctured (LowerSet E)) φ}

/-- `Log(F3j)`: the formulas valid on `A - {⋃ A}` for every rooted antimatroid `A` with at
least two members. -/
def puncturedAntimatroidLogic : Set (Formula Atom) :=
  {φ | ∀ (α : Type) [DecidableEq α] (A : Family α), Rooted A → Antimatroid A →
    2 ≤ A.card → Valid (FeasiblePunctured A) φ}

/-- `Log(F4)`: the formulas valid on the finite cuts of every countably infinite poset whose
events have finitely many predecessors. -/
def finiteCutLogic : Set (Formula Atom) :=
  {φ | ∀ (E : Type) [PartialOrder E], Countable E → Infinite E →
    (∀ e : E, (Set.Iic e).Finite) → Valid (FiniteCuts E) φ}

end Classes

end Minerva.Experiments.CutLogic

/-- info: 'Minerva.Experiments.CutLogic.Independent.le_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.Independent.le_iff

/-- info: 'Minerva.Experiments.CutLogic.Independent.event_of' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.Independent.event_of

/-- info: 'Minerva.Experiments.CutLogic.Independent.of_event' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.Independent.of_event

/-- info: 'Minerva.Experiments.CutLogic.finite_lowerSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.finite_lowerSet

/-- info: 'Minerva.Experiments.CutLogic.lowerSet_bot_ne_top' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.lowerSet_bot_ne_top

/-- info: 'Minerva.Experiments.CutLogic.punctured_bot_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.punctured_bot_le

/-- info: 'Minerva.Experiments.CutLogic.ne_top_of_not_mem' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.ne_top_of_not_mem

/-- info: 'Minerva.Experiments.CutLogic.le_Iio_of_ne_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.le_Iio_of_ne_top

/-- info: 'Minerva.Experiments.CutLogic.feasible_le_carrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.feasible_le_carrier

/-- info: 'Minerva.Experiments.CutLogic.carrier_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.carrier_mem
