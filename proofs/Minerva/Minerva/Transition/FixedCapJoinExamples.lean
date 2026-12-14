import Minerva.Transition.FixedCapJoin
import Minerva.Transition.FixedCapHistoryExamples

set_option autoImplicit false

/-! # Concrete joins on a two-state interface -/

namespace Minerva.Transition.FixedCapJoinExamples

open FixedCapHistoryExamples FixedCapNormal FixedCapJoin

private def left : Node terminalOnly 3 () :=
  (fun z => !z, .inr fun s => bif s then some 0 else some 1)

private def right : Node terminalOnly 3 () :=
  (fun z => z, .inr fun s => bif s then none else some 3)

/-- The true state keeps a reached zero, the false state takes the larger
peak, and the two distinct earlier reasons are both kept. -/
theorem affordable_union :
    join left right = (fun _ => true, .inr fun s => bif s then some 0 else some 3) := by
  apply Prod.ext
  · funext z
    cases z <;> rfl
  · apply congrArg Sum.inr
    funext s
    cases s <;> rfl

private def emptyOverflow : Node terminalOnly 0 () :=
  (fun _ => false, .inl fun _ => false)

private def emptySeen : Node terminalOnly 0 () :=
  (fun z => z, .inr fun _ => none)

/-- Two empty operands at cap zero retain both the earlier overflow and the
single earlier reason. Neither operand adds a live state. -/
theorem empty_union :
    join emptyOverflow emptySeen = (fun z => z, .inl fun _ => false) := by
  apply Prod.ext
  · funext z
    cases z <;> rfl
  · rfl

#guard match (join left right).2 with
  | .inr f => f true == some 0 && f false == some 3
  | .inl _ => false

#guard match join emptyOverflow emptySeen with
  | (mask, .inl bits) => mask true && !mask false && !bits true && !bits false
  | (_, .inr _) => false

end Minerva.Transition.FixedCapJoinExamples

/-- info: 'Minerva.Transition.FixedCapJoinExamples.affordable_union' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapJoinExamples.affordable_union

/-- info: 'Minerva.Transition.FixedCapJoinExamples.empty_union' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapJoinExamples.empty_union
