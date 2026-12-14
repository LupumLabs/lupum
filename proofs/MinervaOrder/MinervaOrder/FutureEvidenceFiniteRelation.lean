import MinervaOrder.FiniteRelation
import MinervaOrder.FutureEvidenceReturnBaseChange

/-! Finite tables realize displayed-return kernels on constant displays. -/

namespace MinervaOrder.FiniteRelation

open CategoryTheory FutureEvidence FutureEvidence.ReturnDisplay

set_option backward.isDefEq.respectTransparency false

structure Displayed {A X Y : Type} (π : X → A) (ρ : Y → A) where
  table : Table X Y
  support : ∀ x y, table x y = true → ρ y = π x

namespace Displayed

variable {A X Y Z : Type} {π : X → A} {ρ : Y → A} {τ : Z → A}

def identity [DecidableEq X] (π : X → A) : Displayed π π where
  table := FiniteRelation.identity X
  support x y member := by
    have same : x = y := of_decide_eq_true member
    rw [same]

def comp [Fintype Y] (r : Displayed π ρ) (s : Displayed ρ τ) : Displayed π τ where
  table := FiniteRelation.comp r.table s.table
  support x z member := by
    obtain ⟨y, hr, hs⟩ := (comp_true r.table s.table x z).mp member
    exact (s.support y z hs).trans (r.support x y hr)

def empty (π : X → A) (ρ : Y → A) : Displayed π ρ where
  table := FiniteRelation.empty
  support _ _ member := Bool.noConfusion member

def choice (r s : Displayed π ρ) : Displayed π ρ where
  table := FiniteRelation.choice r.table s.table
  support x y member := by
    rcases Bool.or_eq_true_iff.mp member with hr | hs
    · exact r.support x y hr
    · exact s.support x y hs

abbrev constant (C : Type) [Category.{0} C] (T : Type) : C ⥤ Type := (Functor.const C).obj T

def projection (C : Type) [Category.{0} C] (π : X → A) : constant C X ⟶ constant C A where
  app _ := ↾π
  naturality _ _ _ := rfl

def toKernel (C : Type) [Category.{0} C] [Fintype Y] (r : Displayed π ρ) :
    Kernel (projection C π) (projection C ρ) where
  map :=
    { app := fun _ => ↾fun x =>
        { app := fun _ => row (B := Y) r.table x
          transport := by intro d e f g y member; exact member }
      naturality _ _ _ := rfl }
  support x _ y member := r.support x y ((mem_row r.table x y).mp member)

theorem mem_toKernel {C : Type} [Category.{0} C] [Fintype Y] (r : Displayed π ρ)
    {c d : C} (x : X) (f : c ⟶ d) (y : Y) :
    y ∈ ((toKernel C r).map.app c x).app f ↔ r.table x y = true :=
  mem_row r.table x y

theorem toKernel_identity {C : Type} [Category.{0} C] [Fintype X] [DecidableEq X]
    (π : X → A) : toKernel C (identity π) = Kernel.id (projection C π) := by
  apply Kernel.ext
  apply NatTrans.ext
  funext c
  apply ConcreteCategory.hom_ext
  intro x
  apply Behavior.ext
  intro d f
  apply Finset.ext
  intro y
  change y ∈ row (FiniteRelation.identity X) x ↔ y ∈ (Behavior.pure x).app f
  rw [mem_row (B := X), Behavior.pure_app_mem]
  change decide (x = y) = true ↔ y = x
  simp [eq_comm]

theorem toKernel_comp {C : Type} [Category.{0} C] [Fintype Y] [Fintype Z]
    (r : Displayed π ρ) (s : Displayed ρ τ) :
    toKernel C (comp r s) = (toKernel C r).comp (toKernel C s) := by
  apply Kernel.ext
  apply NatTrans.ext
  funext c
  apply ConcreteCategory.hom_ext
  intro x
  apply Behavior.ext
  intro d f
  apply Finset.ext
  intro z
  change z ∈ row (FiniteRelation.comp r.table s.table) x ↔ _
  refine (mem_row (B := Z) (FiniteRelation.comp r.table s.table) x z).trans
    ((comp_true r.table s.table x z).trans ?_)
  constructor
  · rintro ⟨y, hr, hs⟩
    exact (Kernel.mem_comp (toKernel C r) (toKernel C s) x f z).mpr
      ⟨y, (mem_toKernel r x f y).mpr hr, (mem_toKernel s y (𝟙 d) z).mpr hs⟩
  · intro member
    obtain ⟨y, hr, hs⟩ := (Kernel.mem_comp (toKernel C r) (toKernel C s) x f z).mp member
    exact ⟨y, (mem_toKernel r x f y).mp hr, (mem_toKernel s y (𝟙 d) z).mp hs⟩

theorem toKernel_empty {C : Type} [Category.{0} C] [Fintype Y]
    (π : X → A) (ρ : Y → A) :
    toKernel C (empty π ρ) = Kernel.empty (projection C π) (projection C ρ) := by
  apply Kernel.ext
  apply NatTrans.ext
  funext c
  apply ConcreteCategory.hom_ext
  intro x
  apply Behavior.ext
  intro d f
  exact row_empty (B := Y) x

theorem toKernel_choice {C : Type} [Category.{0} C] [Fintype Y]
    (r s : Displayed π ρ) :
    toKernel C (choice r s) = (toKernel C r).union (toKernel C s) := by
  classical
  apply Kernel.ext
  apply NatTrans.ext
  funext c
  apply ConcreteCategory.hom_ext
  intro x
  apply Behavior.ext
  intro d f
  apply Finset.ext
  intro y
  change y ∈ row (FiniteRelation.choice r.table s.table) x ↔ y ∈ row r.table x ∪ row s.table x
  simp only [mem_row, FiniteRelation.choice, Bool.or_eq_true, Finset.mem_union]

end Displayed

end MinervaOrder.FiniteRelation

/-- info: 'MinervaOrder.FiniteRelation.Displayed' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FiniteRelation.Displayed

/-- info: 'MinervaOrder.FiniteRelation.Displayed.identity' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FiniteRelation.Displayed.identity

/-- info: 'MinervaOrder.FiniteRelation.Displayed.comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteRelation.Displayed.comp

/-- info: 'MinervaOrder.FiniteRelation.Displayed.empty' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FiniteRelation.Displayed.empty

/-- info: 'MinervaOrder.FiniteRelation.Displayed.choice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteRelation.Displayed.choice

/-- info: 'MinervaOrder.FiniteRelation.Displayed.constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteRelation.Displayed.constant

/-- info: 'MinervaOrder.FiniteRelation.Displayed.projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteRelation.Displayed.projection

/-- info: 'MinervaOrder.FiniteRelation.Displayed.toKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteRelation.Displayed.toKernel

/-- info: 'MinervaOrder.FiniteRelation.Displayed.mem_toKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteRelation.Displayed.mem_toKernel

/-- info: 'MinervaOrder.FiniteRelation.Displayed.toKernel_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteRelation.Displayed.toKernel_identity

/-- info: 'MinervaOrder.FiniteRelation.Displayed.toKernel_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteRelation.Displayed.toKernel_comp

/-- info: 'MinervaOrder.FiniteRelation.Displayed.toKernel_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteRelation.Displayed.toKernel_empty

/-- info: 'MinervaOrder.FiniteRelation.Displayed.toKernel_choice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteRelation.Displayed.toKernel_choice
