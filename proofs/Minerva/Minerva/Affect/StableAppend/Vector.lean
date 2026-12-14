import Minerva.Affect.StableAppend.Basic

/-! Equality-coordinate vectors over the descriptor of the actual parent. -/

namespace Minerva.Affect.StableAppend

open CategoryTheory MinervaOrder FunctorToTypesSlice RestrictedEvidence
open FutureEvidence Refinement

universe u

variable {D : Type u}

/-- A bounded dependent function over one descriptor. -/
def Vector (n : D → ℕ) (E : (a : D) → Fin (n a) → Type u) (a : D) : Type u :=
  (i : Fin (n a)) → E a i

/-- A target coordinate reads the same numeral in the source. -/
def coordinate (n : D → ℕ) {a b : D} (h : a = b) : Fin (n b) → Fin (n a) :=
  Fin.cast (congrArg n h).symm

theorem coordinate_val (n : D → ℕ) {a b : D} (h : a = b) (i : Fin (n b)) :
    (coordinate n h i).val = i.val := rfl

/-- Convert the element over the source coordinate to its exact target fiber. -/
def elementTransport (n : D → ℕ) (E : (a : D) → Fin (n a) → Type u)
    {a b : D} (h : a = b) (i : Fin (n b)) : E a (coordinate n h i) → E b i := by
  cases h
  exact fun v => v

theorem cast_apply (n : D → ℕ) (E : (a : D) → Fin (n a) → Type u)
    {a b : D} (h : a = b) (v : Vector n E a) (i : Fin (n b)) :
    (cast (congrArg (Vector n E) h) v) i =
      elementTransport n E h i (v (coordinate n h i)) := by
  cases h
  rfl

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}
  {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u} {N : NegativeTail Θ}

def vectorFamily (d : Descriptor N D) (n : D → ℕ)
    (E : (a : D) → Fin (n a) → Type u) : (totalFunctor Θ).Elements ⥤ Type u :=
  family d (Vector n E)

def vectorNegativeFamily (d : Descriptor N D) (n : D → ℕ)
    (E : (a : D) → Fin (n a) → Type u) : NegativeFamily N (vectorFamily d n E) :=
  negativeFamily d (Vector n E)

theorem vector_world_apply (d : Descriptor N D) (n : D → ℕ)
    (E : (a : D) → Fin (n a) → Type u)
    {x y : (totalFunctor Θ).Elements} (f : x ⟶ y)
    (v : Vector n E (read d ⟨x.1, x.2.1⟩ x.2.2))
    (i : Fin (n (read d ⟨y.1, y.2.1⟩ y.2.2))) :
    ((vectorFamily d n E).map f v) i =
      elementTransport n E (read_total d f) i (v (coordinate n (read_total d f) i)) := by
  change ((family d (Vector n E)).map f v) i = _
  rw [family_map]
  exact cast_apply n E (read_total d f) v i

theorem vector_restriction_apply (d : Descriptor N D) (n : D → ℕ)
    (E : (a : D) → Fin (n a) → Type u) (x : (Refinement.diagram A).Elements)
    (t : Θ.obj ⟨x.1, x.2.upper⟩) (v : Vector n E (read d ⟨x.1, x.2.upper⟩ t))
    (i : Fin (n (read d ⟨x.1, x.2.lower⟩ (N.restriction.app x t)))) :
    ((vectorNegativeFamily d n E).restrictArgument x t v) i =
      elementTransport n E (read_restrict d x t) i
        (v (coordinate n (read_restrict d x t) i)) := by
  change ((negativeFamily d (Vector n E)).restrictArgument x t v) i = _
  rw [restriction_child]
  exact cast_apply n E (read_restrict d x t) v i

/-- The empty vector needs no inhabitant of any element fiber. -/
def emptyVector (n : D → ℕ) (E : (a : D) → Fin (n a) → Type u)
    (a : D) (empty : n a = 0) : Vector n E a :=
  fun i => False.elim (Nat.not_lt_zero i.val (empty ▸ i.isLt))

theorem vector_zero_unique (n : D → ℕ) (E : (a : D) → Fin (n a) → Type u)
    (a : D) (empty : n a = 0) (v w : Vector n E a) : v = w := by
  funext i
  exact False.elim (Nat.not_lt_zero i.val (empty ▸ i.isLt))

end Minerva.Affect.StableAppend

/-- info: 'Minerva.Affect.StableAppend.Vector' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.Vector

/-- info: 'Minerva.Affect.StableAppend.coordinate' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.coordinate

/-- info: 'Minerva.Affect.StableAppend.coordinate_val' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.coordinate_val

/-- info: 'Minerva.Affect.StableAppend.elementTransport' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.elementTransport

/-- info: 'Minerva.Affect.StableAppend.cast_apply' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.cast_apply

/-- info: 'Minerva.Affect.StableAppend.vectorFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.vectorFamily

/-- info: 'Minerva.Affect.StableAppend.vectorNegativeFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.vectorNegativeFamily

/-- info: 'Minerva.Affect.StableAppend.vector_world_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.vector_world_apply

/-- info: 'Minerva.Affect.StableAppend.vector_restriction_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.vector_restriction_apply

/-- info: 'Minerva.Affect.StableAppend.emptyVector' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.emptyVector

/-- info: 'Minerva.Affect.StableAppend.vector_zero_unique' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.vector_zero_unique
