import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Union

/-! Executable finite relations use existential composition and idempotent choice. -/

namespace MinervaOrder.FiniteRelation

universe u v w t

abbrev Table (A : Type u) (B : Type v) := A → B → Bool

def row {A : Type u} {B : Type v} [Fintype B] (r : Table A B) (a : A) : Finset B :=
  Finset.univ.filter (fun b => r a b = true)

theorem mem_row {A : Type u} {B : Type v} [Fintype B] (r : Table A B) (a : A) (b : B) :
    b ∈ row r a ↔ r a b = true := by simp [row]

def comp {A : Type u} {B : Type v} {D : Type w} [Fintype B]
    (r : Table A B) (s : Table B D) : Table A D :=
  fun a d => decide (∃ b, r a b = true ∧ s b d = true)

theorem comp_true {A : Type u} {B : Type v} {D : Type w} [Fintype B]
    (r : Table A B) (s : Table B D) (a : A) (d : D) :
    comp r s a d = true ↔ ∃ b, r a b = true ∧ s b d = true := by simp [comp]

def identity (A : Type u) [DecidableEq A] : Table A A := fun a b => decide (a = b)

theorem identity_comp {A : Type u} {B : Type v} [Fintype A] [DecidableEq A]
    (r : Table A B) : comp (identity A) r = r := by
  funext a b
  apply Bool.eq_iff_iff.mpr
  simp [comp_true, identity]

theorem comp_identity {A : Type u} {B : Type v} [Fintype B] [DecidableEq B]
    (r : Table A B) : comp r (identity B) = r := by
  funext a b
  apply Bool.eq_iff_iff.mpr
  simp [comp_true, identity]

theorem comp_assoc {A : Type u} {B : Type v} {D : Type w} {E : Type t}
    [Fintype B] [Fintype D] (r : Table A B) (s : Table B D) (t : Table D E) :
    comp (comp r s) t = comp r (comp s t) := by
  funext a e
  apply Bool.eq_iff_iff.mpr
  simp only [comp_true]
  constructor
  · rintro ⟨d, ⟨b, hr, hs⟩, ht⟩
    exact ⟨b, hr, d, hs, ht⟩
  · rintro ⟨b, hr, d, hs, ht⟩
    exact ⟨d, ⟨b, hr, hs⟩, ht⟩

def empty {A : Type u} {B : Type v} : Table A B := fun _ _ => false

theorem row_empty {A : Type u} {B : Type v} [Fintype B] (a : A) :
    row (empty : Table A B) a = ∅ := by simp [row, empty]

def choice {A : Type u} {B : Type v} (r s : Table A B) : Table A B :=
  fun a b => r a b || s a b

theorem choice_self {A : Type u} {B : Type v} (r : Table A B) : choice r r = r := by
  funext a b
  simp [choice]

theorem row_comp {A : Type u} {B : Type v} {D : Type w}
    [Fintype B] [Fintype D] [DecidableEq D] (r : Table A B) (s : Table B D) (a : A) :
    row (comp r s) a = (row r a).biUnion (row s) := by
  ext d
  simp [mem_row, Finset.mem_biUnion, comp_true]

theorem row_choice {A : Type u} {B : Type v} [Fintype B] [DecidableEq B]
    (r s : Table A B) (a : A) : row (choice r s) a = row r a ∪ row s a := by
  ext b
  simp [mem_row, choice]

end MinervaOrder.FiniteRelation

/-- info: 'MinervaOrder.FiniteRelation.Table' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FiniteRelation.Table

/-- info: 'MinervaOrder.FiniteRelation.row' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteRelation.row

/-- info: 'MinervaOrder.FiniteRelation.mem_row' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteRelation.mem_row

/-- info: 'MinervaOrder.FiniteRelation.comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteRelation.comp

/-- info: 'MinervaOrder.FiniteRelation.comp_true' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteRelation.comp_true

/-- info: 'MinervaOrder.FiniteRelation.identity' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FiniteRelation.identity

/-- info: 'MinervaOrder.FiniteRelation.identity_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteRelation.identity_comp

/-- info: 'MinervaOrder.FiniteRelation.comp_identity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteRelation.comp_identity

/-- info: 'MinervaOrder.FiniteRelation.comp_assoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteRelation.comp_assoc

/-- info: 'MinervaOrder.FiniteRelation.empty' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FiniteRelation.empty

/-- info: 'MinervaOrder.FiniteRelation.row_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteRelation.row_empty

/-- info: 'MinervaOrder.FiniteRelation.choice' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FiniteRelation.choice

/-- info: 'MinervaOrder.FiniteRelation.choice_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteRelation.choice_self

/-- info: 'MinervaOrder.FiniteRelation.row_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteRelation.row_comp

/-- info: 'MinervaOrder.FiniteRelation.row_choice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteRelation.row_choice
