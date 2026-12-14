import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Finset.Image
import Mathlib.Order.Interval.Finset.Nat

/- Finite natural and tagged support on the existing Finset carrier.
   Explicit decidability and range proofs retain the library computations
   without inheriting choice through their proof fields. No Mathlib
   declaration or instance is replaced. -/
namespace Minerva.Order.FiniteSupportConstructors
set_option autoImplicit false

private theorem insertPerm {α : Type} [DecidableEq α] (a : α) {left right : List α}
    (perm : left.Perm right) : (left.insert a).Perm (right.insert a) := by
  cases (inferInstance : Decidable (a ∈ left)) with
  | isTrue member =>
      rw [List.insert_of_mem member, List.insert_of_mem (perm.subset member)]
      exact perm
  | isFalse absent =>
      have absentRight : a ∉ right := fun member => absent (perm.mem_iff.mpr member)
      rw [List.insert_of_not_mem absent, List.insert_of_not_mem absentRight]
      exact perm.cons a

private theorem insertSwap {α : Type} [DecidableEq α] (x y : α) (entries : List α) :
    ((entries.insert y).insert x).Perm ((entries.insert x).insert y) := by
  cases (inferInstance : Decidable (x = y)) with
  | isTrue same => subst y; rfl
  | isFalse different =>
      cases (inferInstance : Decidable (x ∈ entries)) with
      | isTrue xMember =>
          cases (inferInstance : Decidable (y ∈ entries)) with
          | isTrue yMember =>
              simp only [List.insert_of_mem xMember, List.insert_of_mem yMember]
              rfl
          | isFalse yAbsent =>
              simp only [List.insert_of_mem xMember, List.insert_of_not_mem yAbsent,
                List.insert_of_mem (List.mem_cons_of_mem y xMember)]
              rfl
      | isFalse xAbsent =>
          cases (inferInstance : Decidable (y ∈ entries)) with
          | isTrue yMember =>
              simp only [List.insert_of_mem yMember, List.insert_of_not_mem xAbsent,
                List.insert_of_mem (List.mem_cons_of_mem x yMember)]
              rfl
          | isFalse yAbsent =>
              have xAbsentMore : x ∉ y :: entries := by
                intro member
                cases List.mem_cons.mp member with
                | inl same => exact different same
                | inr held => exact xAbsent held
              have yAbsentMore : y ∉ x :: entries := by
                intro member
                cases List.mem_cons.mp member with
                | inl same => exact different same.symm
                | inr held => exact yAbsent held
              rw [List.insert_of_not_mem xAbsent, List.insert_of_not_mem yAbsent,
                List.insert_of_not_mem xAbsentMore, List.insert_of_not_mem yAbsentMore]
              exact List.Perm.swap y x entries

private theorem unionPermFirst {α : Type} [DecidableEq α] (right : List α)
    {left changed : List α} (perm : left.Perm changed) :
    (left ∪ right).Perm (changed ∪ right) := by
  induction perm with
  | nil => rfl
  | cons a _ ih => exact insertPerm a ih
  | swap x y entries => exact insertSwap y x (entries ∪ right)
  | trans _ _ first second => exact first.trans second

private theorem unionPermSecond {α : Type} [DecidableEq α] (left : List α)
    {right changed : List α} (perm : right.Perm changed) :
    (left ∪ right).Perm (left ∪ changed) := by
  induction left with
  | nil => exact perm
  | cons a rest ih => exact insertPerm a ih

private def unionMultiset {α : Type} [DecidableEq α] (left right : Multiset α) : Multiset α :=
  Quotient.liftOn₂ left right (fun xs ys => (xs ∪ ys : List α))
    (fun _ _ _ _ first second => Quot.sound
      ((unionPermFirst _ first).trans (unionPermSecond _ second)))

private theorem unionNodup {α : Type} [DecidableEq α] (left right : Multiset α) :
    left.Nodup → right.Nodup → (unionMultiset left right).Nodup := by
  refine Quotient.inductionOn₂ left right ?_
  intro xs ys _leftNodup rightNodup
  exact List.Nodup.union xs rightNodup

private def unionFinset {α : Type} [DecidableEq α] (left right : Finset α) : Finset α :=
  ⟨unionMultiset left.val right.val, unionNodup left.val right.val left.nodup right.nodup⟩

def unionNat (left right : Finset Nat) : Finset Nat := unionFinset left right
def unionPair (left right : Finset (Nat × Nat)) : Finset (Nat × Nat) := unionFinset left right
def ofNatList (entries : List Nat) : Finset Nat := ⟨entries.dedup, List.nodup_dedup entries⟩

private theorem unionMember {α : Type} [DecidableEq α] (value : α) :
    ∀ left right : Multiset α,
      value ∈ unionMultiset left right ↔ value ∈ left ∨ value ∈ right := by
  intro left right
  refine Quotient.inductionOn₂ left right ?_
  intro xs ys
  exact List.mem_union_iff

theorem mem_unionNat (left right : Finset Nat) (value : Nat) :
    value ∈ unionNat left right ↔ value ∈ left ∨ value ∈ right :=
  unionMember value left.val right.val

theorem mem_unionPair (left right : Finset (Nat × Nat)) (value : Nat × Nat) :
    value ∈ unionPair left right ↔ value ∈ left ∨ value ∈ right :=
  unionMember value left.val right.val

private theorem orderedRange (start length : Nat) :
    (List.range' start length).Pairwise (· < ·) := by
  induction length generalizing start with
  | zero => exact List.Pairwise.nil
  | succ length ih =>
      rw [List.range'_succ]
      apply List.Pairwise.cons
      · intro value member
        have bounds := List.mem_range'_1.mp member
        omega
      · exact ih (start + 1)

def interval (first last : Nat) : Finset Nat :=
  ⟨List.range' first (last + 1 - first), (orderedRange first (last + 1 - first)).imp Nat.ne_of_lt⟩

def tag (station : Nat) (support : Finset Nat) : Finset (Nat × Nat) :=
  support.map ⟨fun counter => (station, counter), fun _ _ equality => congrArg Prod.snd equality⟩

end Minerva.Order.FiniteSupportConstructors

/-- info: 'Minerva.Order.FiniteSupportConstructors.unionNat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.FiniteSupportConstructors.unionNat

/-- info: 'Minerva.Order.FiniteSupportConstructors.unionPair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.FiniteSupportConstructors.unionPair

/-- info: 'Minerva.Order.FiniteSupportConstructors.ofNatList' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.FiniteSupportConstructors.ofNatList

/-- info: 'Minerva.Order.FiniteSupportConstructors.interval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.FiniteSupportConstructors.interval

/-- info: 'Minerva.Order.FiniteSupportConstructors.tag' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.FiniteSupportConstructors.tag

/-- info: 'Minerva.Order.FiniteSupportConstructors.mem_unionNat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.FiniteSupportConstructors.mem_unionNat

/-- info: 'Minerva.Order.FiniteSupportConstructors.mem_unionPair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.FiniteSupportConstructors.mem_unionPair
