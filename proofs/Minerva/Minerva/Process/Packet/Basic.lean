import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.UnionInter

/-!
# Stable data and affine packet values

Stable observations have no executable owner constructor. Resource atoms keep
an independent nominal name and its exact key association. Recursive multiset
inventories retain multiplicity through packets and owned-value suspensions.
The latter are one-shot values, not a semantics of arbitrary function bodies.
Native ownership and agreement with a primitive remain adapter obligations.
-/

namespace Minerva.Process.Packet

inductive DataType where
  | unit
  | boolean
  | natural
  | key
  | rightName
  | pair (left right : DataType)
  deriving DecidableEq, Repr

inductive Data (Key Name : Type) where
  | unit
  | boolean (value : Bool)
  | natural (value : Nat)
  | key (value : Key)
  | rightName (value : Name)
  | pair (left right : Data Key Name)
  deriving DecidableEq, Repr

def Data.type {Key Name : Type} : Data Key Name → DataType
  | .unit => .unit
  | .boolean _ => .boolean
  | .natural _ => .natural
  | .key _ => .key
  | .rightName _ => .rightName
  | .pair left right => .pair left.type right.type

structure Association (Key Name : Type) where
  key : Key
  name : Name
  deriving DecidableEq, Repr

/-- The runtime carrier may describe an owner; source syntax cannot mint one. -/
inductive ResourceValue (Key Name : Type) where
  | unit
  | owner (association : Association Key Name)
  | tensor (left right : ResourceValue Key Name)
  | packet (datum : Data Key Name) (payload : ResourceValue Key Name)
  | closure (captured : ResourceValue Key Name)
  deriving DecidableEq, Repr

def ResourceValue.occurrences {Key Name : Type} :
    ResourceValue Key Name → Multiset (Association Key Name)
  | .unit => 0
  | .owner atom => {atom}
  | .tensor left right => left.occurrences + right.occurrences
  | .packet _ payload => payload.occurrences
  | .closure captured => captured.occurrences

def ResourceValue.names {Key Name : Type} (value : ResourceValue Key Name) : Multiset Name :=
  value.occurrences.map Association.name

def ResourceValue.Unique {Key Name : Type} (value : ResourceValue Key Name) : Prop :=
  value.names.Nodup

theorem ResourceValue.names_tensor {Key Name : Type} (left right : ResourceValue Key Name) :
    (tensor left right).names = left.names + right.names := by
  simp [names, occurrences]

theorem ResourceValue.unique_unit {Key Name : Type} : (unit : ResourceValue Key Name).Unique := by
  simp [Unique, names, occurrences]

theorem ResourceValue.unique_owner {Key Name : Type} (atom : Association Key Name) :
    (owner atom).Unique := by
  simp [Unique, names, occurrences]

theorem ResourceValue.unique_tensor_iff {Key Name : Type} (left right : ResourceValue Key Name) :
    (tensor left right).Unique ↔
      left.Unique ∧ right.Unique ∧ Disjoint left.names right.names := by
  rw [Unique, names_tensor, Multiset.nodup_add]
  rfl

theorem ResourceValue.unique_packet_iff {Key Name : Type}
    (datum : Data Key Name) (payload : ResourceValue Key Name) :
    (packet datum payload).Unique ↔ payload.Unique := Iff.rfl

theorem ResourceValue.unique_closure_iff {Key Name : Type} (captured : ResourceValue Key Name) :
    (closure captured).Unique ↔ captured.Unique := Iff.rfl

theorem ResourceValue.duplicate_owner {Key Name : Type} (atom : Association Key Name) :
    ¬ (tensor (owner atom) (owner atom)).Unique := by
  simp [Unique, names, occurrences]

end Minerva.Process.Packet

/-- info: 'Minerva.Process.Packet.ResourceValue.names_tensor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.ResourceValue.names_tensor
/-- info: 'Minerva.Process.Packet.ResourceValue.unique_unit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.ResourceValue.unique_unit
/-- info: 'Minerva.Process.Packet.ResourceValue.unique_owner' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.ResourceValue.unique_owner
/-- info: 'Minerva.Process.Packet.ResourceValue.unique_tensor_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.ResourceValue.unique_tensor_iff
/-- info: 'Minerva.Process.Packet.ResourceValue.unique_packet_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.ResourceValue.unique_packet_iff
/-- info: 'Minerva.Process.Packet.ResourceValue.unique_closure_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.ResourceValue.unique_closure_iff
/-- info: 'Minerva.Process.Packet.ResourceValue.duplicate_owner' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.ResourceValue.duplicate_owner
