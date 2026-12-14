import Mathlib.Data.List.Defs

/-! Fixed-signature raw codes, independent of formation and interpretation. -/

namespace Minerva.Affect.DependentCode

inductive Family where
  | ordinal
  | bits
  deriving DecidableEq, Repr

inductive Tri where
  | zero
  | one
  | two
  deriving DecidableEq, Repr

inductive ReadSort where
  | tri
  | bool
  | packet (family : Family)
  | pair (left right : ReadSort)
  deriving DecidableEq, Repr

/-- Raw ordinal bounds are checked before interpretation. -/
def Tri.width : Tri → Nat
  | .zero => 2
  | .one => 3
  | .two => 4

def Family.domain : Family → ReadSort
  | .ordinal => .tri
  | .bits => .packet .ordinal

mutual
  inductive Expr where
    | root
    | tri (value : Tri)
    | bit (value : Bool)
    | pair (leftSort rightSort : ReadSort) (left right : Expr)
    | fst (leftSort rightSort : ReadSort) (pair : Expr)
    | snd (leftSort rightSort : ReadSort) (pair : Expr)
    | field (level : Nat)
    | pack (family : Family) (origin value : Expr)
    | ordinalZero (origin : Expr)
    | ordinalLast (origin : Expr)
    | ordinalConst (descriptor : Tri) (child : Nat)
    | bitsFill (origin bit : Expr)
    | bitsPattern (origin head rest : Expr)
    | convert (family : Family) (source target : Expr) (plan : EqPlan) (value : Expr)
  inductive EqPlan where
    | refl (sort : ReadSort) (endpoint : Expr)
    | fstPair (leftSort rightSort : ReadSort) (left right : Expr)
    | symm (plan : EqPlan)
    | trans (sort : ReadSort) (middle : Expr) (first second : EqPlan)
end

inductive JSort where
  | read (sort : ReadSort)
  | value (family : Family) (origin : Expr)

structure FieldDecl where
  family : Family
  origin : Expr

abbrev Context := List FieldDecl

end Minerva.Affect.DependentCode

/-- info: 'Minerva.Affect.DependentCode.Family' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Family
/-- info: 'Minerva.Affect.DependentCode.Tri' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Tri
/-- info: 'Minerva.Affect.DependentCode.Tri.width' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Tri.width
/-- info: 'Minerva.Affect.DependentCode.ReadSort' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ReadSort
/-- info: 'Minerva.Affect.DependentCode.Family.domain' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Family.domain
/-- info: 'Minerva.Affect.DependentCode.Expr' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Expr
/-- info: 'Minerva.Affect.DependentCode.EqPlan' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.EqPlan
/-- info: 'Minerva.Affect.DependentCode.JSort' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.JSort
/-- info: 'Minerva.Affect.DependentCode.FieldDecl' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.FieldDecl
/-- info: 'Minerva.Affect.DependentCode.Context' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Context
