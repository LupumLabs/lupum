import Minerva.Order.FiniteSupportConstructors

/- The original choice-bearing library constants are deliberately named only
   in this compatibility module, outside the strict support import path. -/
namespace Minerva.Order.FiniteSupportCompatibility
open Minerva.Order.FiniteSupportConstructors
set_option autoImplicit false

theorem unionNat_exact (left right : Finset Nat) : unionNat left right = left ∪ right := by rfl

theorem unionPair_exact (left right : Finset (Nat × Nat)) :
    unionPair left right = left ∪ right := by rfl

theorem ofNatList_exact (entries : List Nat) : ofNatList entries = entries.toFinset := by rfl

theorem interval_exact (first last : Nat) : interval first last = Finset.Icc first last := by rfl

theorem tag_exact (station : Nat) (support : Finset Nat) :
    tag station support = support.image (fun counter => (station, counter)) := by
  exact Finset.map_eq_image _ _

/-- info: 'Minerva.Order.FiniteSupportCompatibility.unionNat_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.FiniteSupportCompatibility.unionNat_exact
/-- info: 'Minerva.Order.FiniteSupportCompatibility.unionPair_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.FiniteSupportCompatibility.unionPair_exact
/-- info: 'Minerva.Order.FiniteSupportCompatibility.ofNatList_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.FiniteSupportCompatibility.ofNatList_exact
/-- info: 'Minerva.Order.FiniteSupportCompatibility.interval_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.FiniteSupportCompatibility.interval_exact
/-- info: 'Minerva.Order.FiniteSupportCompatibility.tag_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.FiniteSupportCompatibility.tag_exact
end Minerva.Order.FiniteSupportCompatibility
