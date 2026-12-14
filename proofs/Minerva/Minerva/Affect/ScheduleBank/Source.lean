import Mathlib.Data.List.Basic

/-! Closed Boolean sources with absolute times and captured finite children. -/

namespace Minerva.Affect.ScheduleBank

/-- Every captured child is source data, not an endpoint-dependent generator. -/
inductive Source where
  | empty
  | emit (release : Nat) (value : Bool)
  | choice (left right : Source)
  | gate (release : Nat) (child : Source)
  | negate (child : Source)
  | joinCaptured (children : List (Nat × Source))

namespace Source

/-- Evaluate the source directly, preserving released occurrence order. -/
def queryDen : Source → Nat → List Bool
  | .empty, _ => []
  | .emit release value, n => if release ≤ n then [value] else []
  | .choice left right, n => queryDen left n ++ queryDen right n
  | .gate release child, n => if release ≤ n then queryDen child n else []
  | .negate child, n => (queryDen child n).map Bool.not
  | .joinCaptured children, n => children.attach.flatMap fun child =>
      if child.val.1 ≤ n then queryDen child.val.2 n else []
termination_by source _ => sizeOf source
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | have childBound := List.sizeOf_lt_of_mem child.property
      have pairBound : sizeOf child.val.2 < sizeOf child.val := by
        rcases child with ⟨⟨release, source⟩, member⟩
        simp
        omega
      omega

/-- Captured children use their actual source and the same query endpoint. -/
def queryCaptured (children : List (Nat × Source)) (n : Nat) : List Bool :=
  children.flatMap fun child => if child.1 ≤ n then queryDen child.2 n else []

@[simp]
theorem queryDen_empty (n : Nat) : queryDen .empty n = [] := by
  rw [queryDen]

@[simp]
theorem queryDen_emit (release : Nat) (value : Bool) (n : Nat) :
    queryDen (.emit release value) n = if release ≤ n then [value] else [] := by
  rw [queryDen]

@[simp]
theorem queryDen_choice (left right : Source) (n : Nat) :
    queryDen (.choice left right) n = queryDen left n ++ queryDen right n := by
  rw [queryDen]

@[simp]
theorem queryDen_gate (release : Nat) (child : Source) (n : Nat) :
    queryDen (.gate release child) n = if release ≤ n then queryDen child n else [] := by
  rw [queryDen]

@[simp]
theorem queryDen_negate (child : Source) (n : Nat) :
    queryDen (.negate child) n = (queryDen child n).map Bool.not := by
  rw [queryDen]

@[simp]
theorem queryCaptured_nil (n : Nat) : queryCaptured [] n = [] := rfl

@[simp]
theorem queryCaptured_cons (release : Nat) (child : Source)
    (children : List (Nat × Source)) (n : Nat) :
    queryCaptured ((release, child) :: children) n =
      (if release ≤ n then queryDen child n else []) ++ queryCaptured children n := rfl

@[simp]
theorem queryDen_joinCaptured (children : List (Nat × Source)) (n : Nat) :
    queryDen (.joinCaptured children) n = queryCaptured children n := by
  rw [queryDen]
  simp only [queryCaptured]
  simpa only [List.unattach, List.attach_map_subtype_val] using
    (List.flatMap_subtype (l := children.attach)
      (g := fun child : Nat × Source => if child.1 ≤ n then queryDen child.2 n else [])
      (by intro child member; rfl))

/-- Structural induction includes every actual captured child. -/
@[elab_as_elim]
theorem induction_all {P : Source → Prop} (source : Source)
    (empty : P .empty)
    (emit : ∀ release value, P (.emit release value))
    (choice : ∀ left right, P left → P right → P (.choice left right))
    (gate : ∀ release child, P child → P (.gate release child))
    (negate : ∀ child, P child → P (.negate child))
    (joinCaptured : ∀ children,
      (∀ child ∈ children, P child.2) → P (.joinCaptured children)) : P source := by
  refine Source.rec (motive_1 := P)
    (motive_2 := fun children => ∀ child ∈ children, P child.2)
    (motive_3 := fun child => P child.2)
    empty emit choice gate negate joinCaptured ?_ ?_ ?_ source
  · intro child member
    exact False.elim (List.not_mem_nil member)
  · intro head tail headIH tailIH child member
    rcases List.mem_cons.mp member with rfl | retained
    · exact headIH
    · exact tailIH child retained
  · intro release child childIH
    exact childIH

end Source

end Minerva.Affect.ScheduleBank

/-- info: 'Minerva.Affect.ScheduleBank.Source' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Source

/-- info: 'Minerva.Affect.ScheduleBank.Source.queryDen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Source.queryDen

/-- info: 'Minerva.Affect.ScheduleBank.Source.queryCaptured' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Source.queryCaptured

/-- info: 'Minerva.Affect.ScheduleBank.Source.queryDen_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Source.queryDen_empty

/-- info: 'Minerva.Affect.ScheduleBank.Source.queryDen_emit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Source.queryDen_emit

/-- info: 'Minerva.Affect.ScheduleBank.Source.queryDen_choice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Source.queryDen_choice

/-- info: 'Minerva.Affect.ScheduleBank.Source.queryDen_gate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Source.queryDen_gate

/-- info: 'Minerva.Affect.ScheduleBank.Source.queryDen_negate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Source.queryDen_negate

/-- info: 'Minerva.Affect.ScheduleBank.Source.queryCaptured_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Source.queryCaptured_nil

/-- info: 'Minerva.Affect.ScheduleBank.Source.queryCaptured_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Source.queryCaptured_cons

/-- info: 'Minerva.Affect.ScheduleBank.Source.queryDen_joinCaptured' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Source.queryDen_joinCaptured

/-- info: 'Minerva.Affect.ScheduleBank.Source.induction_all' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Source.induction_all
