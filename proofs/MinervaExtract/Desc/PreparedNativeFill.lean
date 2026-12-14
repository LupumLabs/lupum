import Desc.PreparedFill

/-! Conditional native completion of the emitted scalar loop. `Boundary` must
describe actual native configurations and the same owned backing throughout.
`Laws` covers each native step; no successful whole-loop execution is assumed. -/

open Aeneas Aeneas.Std Result ControlFlow
open affectio

namespace Desc.Prepared.NativeFill

/-- All branches return within the bound. Terminal states have no hidden successors. -/
inductive MustReturn {H : Type} (step : H → H → Prop) (post : H → Prop) : Nat → H → Prop where
  | done {budget h} (result : post h) (halt : ∀ next, ¬ step h next) :
      MustReturn step post budget h
  | next {budget h} (progress : ∃ next, step h next)
      (all : ∀ next, step h next → MustReturn step post budget next) :
      MustReturn step post (budget + 1) h

inductive Steps {H : Type} (step : H → H → Prop) : Nat → H → H → Prop where
  | nil (h) : Steps step 0 h h
  | cons {n h middle last} (head : step h middle) (tail : Steps step n middle last) :
      Steps step (n + 1) h last

/-- A bounded segment may hand control to its continuation at the boundary. -/
inductive MustReach {H : Type} (step : H → H → Prop) (post : H → Prop) : Nat → H → Prop where
  | done {budget h} (result : post h) : MustReach step post budget h
  | next {budget h} (progress : ∃ next, step h next)
      (all : ∀ next, step h next → MustReach step post budget next) :
      MustReach step post (budget + 1) h

theorem MustReturn.add {H : Type} {step : H → H → Prop} {post : H → Prop}
    {budget h} (run : MustReturn step post budget h) (extra : Nat) :
    MustReturn step post (budget + extra) h := by
  induction run with
  | done result halt => exact .done result halt
  | next progress all ih => simpa [Nat.add_right_comm] using MustReturn.next progress ih

theorem MustReach.then_return {H : Type} {step : H → H → Prop} {middle post : H → Prop}
    {headBudget tailBudget h} (run : MustReach step middle headBudget h)
    (tail : ∀ next, middle next → MustReturn step post tailBudget next) :
    MustReturn step post (headBudget + tailBudget) h := by
  induction run with
  | done result => simpa [Nat.add_comm] using (tail _ result).add _
  | next progress all ih => simpa [Nat.add_right_comm] using MustReturn.next progress ih

theorem MustReturn.map {H : Type} {step : H → H → Prop} {post other : H → Prop}
    {budget h} (run : MustReturn step post budget h) (maps : ∀ h, post h → other h) :
    MustReturn step other budget h := by
  induction run with
  | done result halt => exact .done (maps _ result) halt
  | next progress all ih => exact .next progress ih

theorem MustReturn.bound {H : Type} {step : H → H → Prop} {post : H → Prop}
    {budget h} (run : MustReturn step post budget h) {n last} (path : Steps step n h last) :
    n ≤ budget := by
  induction run generalizing n last with
  | done result halt =>
    cases path with
    | nil => omega
    | cons head tail => exact False.elim (halt _ head)
  | next progress all ih =>
    cases path with
    | nil => omega
    | cons head tail => have := ih _ head tail; omega

theorem MustReturn.terminal {H : Type} {step : H → H → Prop} {post : H → Prop}
    {budget h} (run : MustReturn step post budget h) {n last} (path : Steps step n h last)
    (halt : ∀ next, ¬ step last next) : post last := by
  induction run generalizing n last with
  | done result stopped =>
    cases path with
    | nil => exact result
    | cons head tail => exact False.elim (stopped _ head)
  | next progress all ih =>
    cases path with
    | nil => obtain ⟨next, enabled⟩ := progress; exact False.elim (halt next enabled)
    | cons head tail => exact ih _ head tail halt

theorem MustReturn.exists_return {H : Type} {step : H → H → Prop} {post : H → Prop}
    {budget h} (run : MustReturn step post budget h) :
    ∃ n last, Steps step n h last ∧ post last ∧ (∀ next, ¬ step last next) := by
  induction run with
  | done result halt => exact ⟨0, _, .nil _, result, halt⟩
  | next progress all ih =>
    obtain ⟨middle, enabled⟩ := progress
    obtain ⟨n, last, path, result, halt⟩ := ih middle enabled
    exact ⟨n + 1, last, .cons enabled path, result, halt⟩

theorem MustReturn.accessible {H : Type} {step : H → H → Prop} {post : H → Prop}
    {budget h} (run : MustReturn step post budget h) : Acc (fun next h => step h next) h := by
  induction run with
  | done result halt => exact .intro _ (fun next enabled => False.elim (halt next enabled))
  | next progress all ih => exact .intro _ ih

theorem self_loop_excluded {H : Type} {step : H → H → Prop} {post : H → Prop}
    {h} (cycle : step h h) (budget : Nat) : ¬ MustReturn step post budget h := by
  induction budget with
  | zero => intro run; cases run with | done result halt => exact halt h cycle
  | succ budget ih =>
    intro run
    cases run with
    | done result halt => exact halt h cycle
    | next progress all => exact ih (all h cycle)

/-- Native realization must bind `owns` to one owner and this capacity, and `frame` to stable borrows. -/
structure Boundary (T H : Type) where
  capacity : Nat
  administration : Nat
  step : H → H → Prop
  owns : H → alloc.vec.Vec T → Prop
  frame : H → Prop
  running : H → alloc.vec.Vec T → Usize → Nat → Prop
  returned : H → alloc.vec.Vec T → Prop

/-- A native step either decreases administration, executes the emitted body, or returns. -/
inductive Advance {T H : Type} (source : Slice T) (b : Boundary T H)
    (values : alloc.vec.Vec T) (index : Usize) (admin : Nat) (next : H) : Prop where
  | silent {remaining} (decreases : remaining < admin)
      (related : b.running next values index remaining) : Advance source b values index admin next
  | iteration {after offset remaining}
      (body : desc.prepared.append_copy_loop.body source values index = ok (.cont (after, offset)))
      (related : b.running next after offset remaining) : Advance source b values index admin next
  | returned (body : desc.prepared.append_copy_loop.body source values index = ok (.done values))
      (related : b.returned next values) : Advance source b values index admin next

/-- Native primitive and control correspondence remain local realization obligations. -/
structure Laws {T H : Type} (source : Slice T) (b : Boundary T H) : Prop where
  bounded : b.capacity ≤ Usize.max
  entry : ∀ h values index admin, b.running h values index admin →
    index.val ≤ source.val.length ∧
    values.val.length + (source.val.length - index.val) ≤ b.capacity ∧
    admin ≤ b.administration ∧ b.owns h values ∧ b.frame h
  exit : ∀ h values, b.returned h values → b.owns h values ∧ b.frame h
  progress : ∀ h values index admin, b.running h values index admin → ∃ next, b.step h next
  step : ∀ h next values index admin, b.running h values index admin → b.step h next →
    Advance source b values index admin next
  halt : ∀ h values, b.returned h values → ∀ next, ¬ b.step h next

/-- Every reachable prefix retains the same ownership and frame predicates. -/
theorem prefix_realized {T H : Type} (source : Slice T) (b : Boundary T H) (law : Laws source b)
    (h : H) (values : alloc.vec.Vec T) (index : Usize) (admin : Nat)
    (related : b.running h values index admin) {n last} (path : Steps b.step n h last) :
    ∃ current, b.owns last current ∧ b.frame last := by
  let Related h := (∃ values index admin, b.running h values index admin) ∨
    (∃ values, b.returned h values)
  have preserve : ∀ {n h last}, Steps b.step n h last → Related h → Related last := by
    intro n h last path
    induction path with
    | nil => exact id
    | cons head tail ih =>
      intro current
      apply ih
      rcases current with ⟨values, index, admin, running⟩ | ⟨values, returned⟩
      · cases law.step _ _ _ _ _ running head with
        | silent _ following => exact Or.inl ⟨_, _, _, following⟩
        | iteration _ following => exact Or.inl ⟨_, _, _, following⟩
        | returned _ following => exact Or.inr ⟨_, following⟩
      · exact False.elim (law.halt _ _ returned _ head)
  rcases preserve path (Or.inl ⟨values, index, admin, related⟩) with
    ⟨current, offset, remaining, running⟩ | ⟨current, returned⟩
  · obtain ⟨_, _, _, owned, framed⟩ := law.entry _ _ _ _ running
    exact ⟨current, owned, framed⟩
  · exact ⟨current, law.exit _ _ returned⟩

def rank {T H : Type} (source : Slice T) (b : Boundary T H) (index : Usize) (admin : Nat) : Nat :=
  (source.val.length - index.val) * (b.administration + 1) + admin + 1

private theorem continuing {T : Type} (source : Slice T) (values after : alloc.vec.Vec T)
    (index offset : Usize) (capacity : Nat) (bounded : capacity ≤ Usize.max)
    (room : values.val.length + (source.val.length - index.val) ≤ capacity)
    (body : desc.prepared.append_copy_loop.body source values index = ok (.cont (after, offset))) :
    ∃ within : index.val < source.val.length, after.val = values.val ++ [source.val[index.val]] ∧
      offset.val = index.val + 1 := by
  by_cases within : index.val < source.val.length
  · obtain ⟨filled, next, actual, appended, advanced, _, _⟩ :=
      append_copy_step source values index capacity bounded within room
    rw [actual] at body
    cases body
    exact ⟨within, appended, advanced⟩
  · have test : ¬ index < Slice.len source := by simpa using within
    simp [desc.prepared.append_copy_loop.body, test] at body

private theorem finishing {T : Type} (source : Slice T) (values : alloc.vec.Vec T)
    (index : Usize) (capacity : Nat) (bounded : capacity ≤ Usize.max)
    (room : values.val.length + (source.val.length - index.val) ≤ capacity)
    (body : desc.prepared.append_copy_loop.body source values index = ok (.done values)) :
    source.val.length ≤ index.val := by
  by_cases within : index.val < source.val.length
  · obtain ⟨filled, next, actual, _, _, _, _⟩ :=
      append_copy_step source values index capacity bounded within room
    rw [actual] at body
    cases body
  · omega

private theorem complete {T H : Type} (source : Slice T) (b : Boundary T H) (law : Laws source b)
    (expected : List T) (budget : Nat) :
    ∀ h values index admin, b.running h values index admin → rank source b index admin ≤ budget →
      values.val ++ source.val.drop index.val = expected →
      MustReturn b.step (fun last => ∃ after, b.returned last after ∧ b.owns last after ∧
        b.frame last ∧ after.val = expected) budget h := by
  induction budget with
  | zero =>
    intro h values index admin related bound contents
    simp [rank] at bound
  | succ budget ih =>
    intro h values index admin related bound contents
    obtain ⟨position, room, adminBound, _, _⟩ := law.entry _ _ _ _ related
    apply MustReturn.next (law.progress _ _ _ _ related)
    intro next enabled
    cases law.step _ _ _ _ _ related enabled with
    | silent decreases following =>
      apply ih _ _ _ _ following
      · simp only [rank] at bound ⊢; omega
      · exact contents
    | iteration body following =>
      obtain ⟨within, appended, advanced⟩ := continuing source values _ index _ b.capacity law.bounded room body
      obtain ⟨nextPosition, nextRoom, nextAdmin, _, _⟩ := law.entry _ _ _ _ following
      apply ih _ _ _ _ following
      · simp only [rank] at bound ⊢
        have remaining : source.val.length - index.val = source.val.length - (index.val + 1) + 1 := by omega
        rw [remaining, Nat.add_mul] at bound
        rw [advanced]
        simp only [Nat.one_mul] at bound
        omega
      · rw [appended, advanced, ← contents, List.drop_eq_getElem_cons within]
        simp [List.append_assoc]
    | returned body following =>
      have endPosition := finishing source values index b.capacity law.bounded room body
      obtain ⟨owned, framed⟩ := law.exit _ _ following
      exact .done ⟨values, following, owned, framed,
        by simpa [List.drop_of_length_le endPosition] using contents⟩ (law.halt _ _ following)

/-- Local realization laws imply bounded return with the actual generated fill's value. -/
theorem append_copy {T H : Type} (copy : core.marker.Copy T) (source : Slice T)
    (b : Boundary T H) (law : Laws source b) (h : H) (values : alloc.vec.Vec T) (admin : Nat)
    (related : b.running h values 0#usize admin) :
    MustReturn b.step (fun last => ∃ after,
      desc.prepared.append_copy copy values source = ok after ∧ b.returned last after ∧
      b.owns last after ∧ b.frame last ∧ after.val = values.val ++ source.val)
      (rank source b 0#usize admin) h := by
  have run := complete source b law (values.val ++ source.val) _ h values 0#usize admin
    related (by rfl) (by simp)
  apply run.map
  rintro last ⟨after, returned, owned, framed, contents⟩
  obtain ⟨_, room, _, _, _⟩ := law.entry _ _ _ _ related
  have bounded := law.bounded
  obtain ⟨logical, call, result⟩ := append_copy_contents copy values source
    (by simp at room; omega)
  have same : logical = after := Subtype.ext (result.trans contents.symm)
  subst logical
  exact ⟨after, call, returned, owned, framed, contents⟩

end Desc.Prepared.NativeFill

/-- info: 'Desc.Prepared.NativeFill.MustReturn' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.NativeFill.MustReturn

/-- info: 'Desc.Prepared.NativeFill.Steps' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.NativeFill.Steps

/-- info: 'Desc.Prepared.NativeFill.MustReturn.map' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.NativeFill.MustReturn.map

/-- info: 'Desc.Prepared.NativeFill.MustReturn.bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.NativeFill.MustReturn.bound

/-- info: 'Desc.Prepared.NativeFill.MustReturn.terminal' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.NativeFill.MustReturn.terminal

/-- info: 'Desc.Prepared.NativeFill.MustReturn.exists_return' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.NativeFill.MustReturn.exists_return

/-- info: 'Desc.Prepared.NativeFill.MustReturn.accessible' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.NativeFill.MustReturn.accessible

/-- info: 'Desc.Prepared.NativeFill.self_loop_excluded' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.NativeFill.self_loop_excluded

/-- info: 'Desc.Prepared.NativeFill.Boundary' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.NativeFill.Boundary

/-- info: 'Desc.Prepared.NativeFill.Advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.NativeFill.Advance

/-- info: 'Desc.Prepared.NativeFill.Laws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.NativeFill.Laws

/-- info: 'Desc.Prepared.NativeFill.prefix_realized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.NativeFill.prefix_realized

/-- info: 'Desc.Prepared.NativeFill.rank' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.NativeFill.rank

/-- info: 'Desc.Prepared.NativeFill.append_copy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.NativeFill.append_copy

/-- info: 'Desc.Prepared.NativeFill.MustReach' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.NativeFill.MustReach

/-- info: 'Desc.Prepared.NativeFill.MustReturn.add' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.NativeFill.MustReturn.add

/-- info: 'Desc.Prepared.NativeFill.MustReach.then_return' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.NativeFill.MustReach.then_return
