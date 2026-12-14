import Minerva.Process.Scoped.Isolation

/-!+# Component provenance for independent executions

Tags identify the component that reduces, not a namespace of action labels.
Erasure retains every step; the two projections retain order and multiplicity.
-/

namespace Minerva.Process.Scoped.Interleaving

abbrev Event := Action ⊕ Action

def action : Event → Action := Sum.elim id id

def left : Event → Option Action
  | .inl a => some a
  | .inr _ => none

def right : Event → Option Action
  | .inl _ => none
  | .inr a => some a

def system : MinervaOrder.Spine.LTS (State × State) Event where
  step before event after := match event with
    | .inl a => Step before.1 a after.1 ∧ before.2 = after.2
    | .inr a => Step before.2 a after.2 ∧ before.1 = after.1

theorem partition_length (events : List Event) :
    (events.filterMap left).length + (events.filterMap right).length = events.length := by
  induction events with
  | nil => rfl
  | cons event events ih =>
      cases event <;> simp only [List.filterMap_cons, left, right, List.length_cons] at * <;> omega

theorem path_components {before after : State × State} {events : List Event}
    (path : system.Path events before after) :
    Scoped.system.Path (events.filterMap left) before.1 after.1 ∧
      Scoped.system.Path (events.filterMap right) before.2 after.2 := by
  induction path with
  | nil => exact ⟨.nil _, .nil _⟩
  | @cons event before middle after events first rest ih =>
      cases event with
      | inl a =>
          obtain ⟨step, same⟩ := first
          exact ⟨.cons step ih.1, same ▸ ih.2⟩
      | inr a =>
          obtain ⟨step, same⟩ := first
          exact ⟨same ▸ ih.1, .cons step ih.2⟩

theorem path_forget {before after : State × State} {events : List Event}
    (path : system.Path events before after) :
    independent.Path (events.map action) before after := by
  induction path with
  | nil => exact .nil _
  | @cons event before middle after events first rest ih =>
      apply MinervaOrder.Spine.LTS.Path.cons ?_ ih
      cases event with
      | inl a => exact Or.inl first
      | inr a => exact Or.inr (Or.inl first)

theorem lift_path {before after : State × State} {word : List Action}
    (path : independent.Path word before after) :
    ∃ events, events.map action = word ∧ system.Path events before after := by
  induction path with
  | nil => exact ⟨[], rfl, .nil _⟩
  | @cons a before middle after word first rest ih =>
      obtain ⟨events, rfl, tail⟩ := ih
      simp only [independent, MinervaOrder.Spine.sync, Scoped.system, reduceCtorEq,
        false_and, exists_false, or_false] at first
      rcases first with stepped | stepped
      · exact ⟨.inl a :: events, rfl, .cons stepped tail⟩
      · exact ⟨.inr a :: events, rfl, .cons stepped tail⟩

theorem path_merge {before after : State × State} {events : List Event}
    (path : system.Path events before after) :
    Scoped.system.Path (events.map action) (before.1.merge before.2) (after.1.merge after.2) := by
  induction path with
  | nil => exact .nil _
  | @cons event before middle after events first rest ih =>
      apply MinervaOrder.Spine.LTS.Path.cons ?_ ih
      cases event with
      | inl a =>
          obtain ⟨step, same⟩ := first
          simpa only [Scoped.system, action, Sum.elim_inl, id_eq, same] using step.frame before.2
      | inr a =>
          obtain ⟨step, same⟩ := first
          simpa only [Scoped.system, action, Sum.elim_inr, id_eq, same, State.merge_comm]
            using step.frame before.1

end Minerva.Process.Scoped.Interleaving

namespace Minerva.Process.Scoped

theorem Isolated.path_interleaving {left right next : State} {word : List Action}
    (isolated : Isolated left right) (path : system.Path word (left.merge right) next) :
    ∃ afterLeft afterRight events, events.map Interleaving.action = word ∧
      Interleaving.system.Path events (left, right) (afterLeft, afterRight) ∧
      Isolated afterLeft afterRight ∧ next = afterLeft.merge afterRight := by
  obtain ⟨afterLeft, afterRight, projected, separate, represented⟩ := isolated.path_decompose path
  obtain ⟨events, erased, tagged⟩ := Interleaving.lift_path projected
  exact ⟨afterLeft, afterRight, events, erased, tagged, separate, represented⟩

end Minerva.Process.Scoped

/-- info: 'Minerva.Process.Scoped.Interleaving.partition_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Interleaving.partition_length

/-- info: 'Minerva.Process.Scoped.Interleaving.path_components' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Interleaving.path_components

/-- info: 'Minerva.Process.Scoped.Interleaving.path_forget' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Interleaving.path_forget

/-- info: 'Minerva.Process.Scoped.Interleaving.lift_path' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Interleaving.lift_path

/-- info: 'Minerva.Process.Scoped.Interleaving.path_merge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Interleaving.path_merge

/-- info: 'Minerva.Process.Scoped.Isolated.path_interleaving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Isolated.path_interleaving
