import Minerva.Affect.ScheduleBank.Basic
import Mathlib.Logic.Equiv.Defs

/-! Dependent traversal retains each actual parent beside its selected child.
The associator changes binary grouping, not lexical order or release times. -/

namespace Minerva.Affect.ScheduleBank.Bank

universe u v w z

variable {A : Type u} {B : A → Type v}

def bindSigma (outer : Bank A) (inner : (a : A) → Bank (B a)) : Bank (Sigma B) :=
  flatten (map (fun a => map (Sigma.mk a) (inner a)) outer)

theorem bindSigma_singleton (outer : Bank A) (value : (a : A) → B a) :
    bindSigma outer (fun a => [⟨0, value a⟩]) =
      map (fun a => (⟨a, value a⟩ : Sigma B)) outer := by
  induction outer with
  | nil => rfl
  | cons event outer ih =>
      simpa only [bindSigma, flatten, map, raiseTime, List.map_cons, List.map_nil,
        List.flatMap_cons, List.cons_append, List.nil_append, Nat.max_zero] using
        congrArg (List.cons _) ih

theorem map_map {X : Type u} {Y : Type v} {Z : Type w}
    (f : X → Y) (g : Y → Z) (bank : Bank X) :
    map g (map f bank) = map (g ∘ f) bank := by
  simp only [map, List.map_map]
  rfl

theorem map_id (bank : Bank A) : map id bank = bank := by
  induction bank with
  | nil => rfl
  | cons event bank ih =>
      cases event
      exact congrArg (List.cons _) ih

theorem map_flatten {X : Type u} {Y : Type v} (f : X → Y) (outer : Bank (Bank X)) :
    map f (flatten outer) = flatten (map (map f) outer) := by
  simp only [map, flatten, raiseTime, List.map_flatMap, List.flatMap_map, List.map_map]
  rfl

theorem query_bindSigma (outer : Bank A) (inner : (a : A) → Bank (B a)) (endpoint : Nat) :
    (bindSigma outer inner).query endpoint =
      (outer.query endpoint).flatMap (fun a => (inner a).query endpoint |>.map (Sigma.mk a)) := by
  rw [bindSigma, query_flatten, query_map, List.flatMap_map]
  simp only [query_map]

theorem query_sublist (bank : Bank A) {first second : Nat} (later : first ≤ second) :
    (bank.query first).Sublist (bank.query second) := by
  induction bank with
  | nil => exact List.Sublist.refl _
  | cons event bank ih =>
      rw [query_cons, query_cons]
      by_cases early : event.release ≤ first
      · simp only [if_pos early, if_pos (Nat.le_trans early later)]
        exact ih.cons_cons _
      · rw [if_neg early]
        split
        · exact ih.cons _
        · exact ih

theorem map_bindSigma {D : A → Type w} (f : (a : A) → B a → D a)
    (outer : Bank A) (inner : (a : A) → Bank (B a)) :
    map (fun pair : Sigma B => (⟨pair.1, f pair.1 pair.2⟩ : Sigma D))
        (bindSigma outer inner) =
      bindSigma outer (fun a => map (f a) (inner a)) := by
  simp only [bindSigma, map_flatten, map_map]
  unfold map
  simp only [List.map_map, Function.comp_def]

/-- Transport the retained parent and every actual child by their supplied maps. -/
theorem bindSigma_naturality {X : Type w} {D : X → Type z}
    (parent : A → X) (child : (a : A) → B a → D (parent a))
    (outer : Bank A) (inner : (a : A) → Bank (B a)) (other : (x : X) → Bank (D x))
    (same : ∀ a, map (child a) (inner a) = other (parent a)) :
    map (fun pair : Sigma B => (⟨parent pair.1, child pair.1 pair.2⟩ : Sigma D))
        (bindSigma outer inner) = bindSigma (map parent outer) other := by
  simp only [bindSigma, map, flatten, raiseTime, List.map_flatMap,
    List.flatMap_map, List.map_map]
  apply List.flatMap_congr
  intro event _
  have compared := congrArg
    (fun bank => raiseTime event.release (map (Sigma.mk (parent event.value)) bank))
    (same event.value)
  simpa only [map, raiseTime, List.map_map, Function.comp_def] using compared


/-- Every reference is regrouped by the same explicit dependent associator. -/
def associate {C : Sigma B → Type w} :
    (Sigma C) ≃ ((a : A) × (b : B a) × C ⟨a, b⟩) where
  toFun trace := ⟨trace.1.1, trace.1.2, trace.2⟩
  invFun trace := ⟨⟨trace.1, trace.2.1⟩, trace.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Both real traversals retain outer-major, middle-major, inner-major order. -/
theorem bindSigma_assoc {C : Sigma B → Type w} (outer : Bank A)
    (middle : (a : A) → Bank (B a)) (inner : (pair : Sigma B) → Bank (C pair)) :
    map associate (bindSigma (bindSigma outer middle) inner) =
      bindSigma outer (fun a => bindSigma (middle a) (fun b => inner ⟨a, b⟩)) := by
  simp only [bindSigma, flatten, map, raiseTime, List.map_flatMap,
    List.flatMap_map, List.map_map, List.flatMap_assoc]
  apply List.flatMap_congr
  intro outerEvent _
  apply List.flatMap_congr
  intro middleEvent _
  simp only [Function.comp_apply, List.map_map]
  apply List.map_congr_left
  intro innerEvent _
  exact congrArg (fun release => Event.mk release
    (⟨outerEvent.value, middleEvent.value, innerEvent.value⟩ :
      (a : A) × (b : B a) × C ⟨a, b⟩)) (Nat.max_assoc _ _ _)

end Minerva.Affect.ScheduleBank.Bank

/-- info: 'Minerva.Affect.ScheduleBank.Bank.bindSigma' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Bank.bindSigma

/-- info: 'Minerva.Affect.ScheduleBank.Bank.bindSigma_singleton' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Bank.bindSigma_singleton

/-- info: 'Minerva.Affect.ScheduleBank.Bank.map_map' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Bank.map_map

/-- info: 'Minerva.Affect.ScheduleBank.Bank.map_id' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Bank.map_id

/-- info: 'Minerva.Affect.ScheduleBank.Bank.map_flatten' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Bank.map_flatten

/-- info: 'Minerva.Affect.ScheduleBank.Bank.query_bindSigma' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Bank.query_bindSigma

/-- info: 'Minerva.Affect.ScheduleBank.Bank.query_sublist' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Bank.query_sublist

/-- info: 'Minerva.Affect.ScheduleBank.Bank.map_bindSigma' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Bank.map_bindSigma

/-- info: 'Minerva.Affect.ScheduleBank.Bank.bindSigma_naturality' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Bank.bindSigma_naturality

/-- info: 'Minerva.Affect.ScheduleBank.Bank.associate' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Bank.associate

/-- info: 'Minerva.Affect.ScheduleBank.Bank.bindSigma_assoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Bank.bindSigma_assoc
