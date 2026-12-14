import Minerva.Affect.ScheduleBank.Basic
import MinervaOrder.FutureEvidenceMonad
import Mathlib.CategoryTheory.Category.Preorder

/-! Exact schedule-bank interpretation in the existing arrow-indexed future profiles. -/

namespace Minerva.Affect.ScheduleBank

open CategoryTheory MinervaOrder.FutureEvidence

/-- This instance uses the unbounded thin natural-number chain and constant values. -/
abbrev values (A : Type) : Nat ⥤ Type := (Functor.const Nat).obj A

namespace Bank

open scoped Classical

variable {A B : Type}

/-- Only the semantic support forgets occurrence order and duplication. -/
noncomputable def behavior (bank : Bank A) (c : Nat) : Behavior (values A) c := by
  classical
  refine ⟨fun {n} _ => (bank.query n).toFinset, ?_⟩
  intro n m f g x member
  exact List.mem_toFinset.mpr
    (query_mono bank (leOfHom g) (List.mem_toFinset.mp member))

theorem behavior_app (bank : Bank A) {c n : Nat} (f : c ⟶ n) :
    (bank.behavior c).app f = (bank.query n).toFinset := by
  classical
  rfl

theorem behavior_restrict (bank : Bank A) {c d : Nat} (f : c ⟶ d) :
    (bank.behavior c).restrict f = bank.behavior d := rfl

/-- Clamping times gives the same future profile at the later anchor. -/
theorem behavior_raiseTime (bank : Bank A) {c d : Nat} (f : c ⟶ d) :
    (raiseTime d bank).behavior d = (bank.behavior c).restrict f := by
  classical
  apply Behavior.ext
  intro n g
  change ((raiseTime d bank).query n).toFinset = (bank.query n).toFinset
  rw [query_raiseTime d bank n (leOfHom g)]

def valueMap (f : A → B) : values A ⟶ values B where
  app _ := ↾f
  naturality _ _ _ := rfl

theorem behavior_map (f : A → B) (bank : Bank A) (c : Nat) :
    (map f bank).behavior c = (bank.behavior c).map (valueMap f) := by
  classical
  apply Behavior.ext
  intro n g
  change ((map f bank).query n).toFinset = (bank.query n).toFinset.image f
  rw [query_map]
  ext x
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]

theorem behavior_append (first second : Bank A) (c : Nat) :
    (first ++ second).behavior c = (first.behavior c).union (second.behavior c) := by
  classical
  apply Behavior.ext
  intro n f
  change ((first ++ second).query n).toFinset =
    (first.query n).toFinset ∪ (second.query n).toFinset
  rw [query_append, List.toFinset_append]

/-- Each available captured inner bank is interpreted at the current endpoint. -/
noncomputable def nestedBehavior (outer : Bank (Bank A)) (c : Nat) :
    Behavior (diagram (values A)) c := by
  classical
  refine ⟨fun {n} _ => (outer.query n).toFinset.image (fun inner => inner.behavior n), ?_⟩
  intro n m f g inner member
  obtain ⟨bank, retained, rfl⟩ := Finset.mem_image.mp member
  refine Finset.mem_image.mpr
    ⟨bank, List.mem_toFinset.mpr
      (query_mono outer (leOfHom g) (List.mem_toFinset.mp retained)), ?_⟩
  exact behavior_restrict bank g

theorem nestedBehavior_app (outer : Bank (Bank A)) {c n : Nat} (f : c ⟶ n) :
    (outer.nestedBehavior c).app f =
      (outer.query n).toFinset.image (fun inner => inner.behavior n) := by
  classical
  rfl

theorem nestedBehavior_restrict (outer : Bank (Bank A)) {c d : Nat} (f : c ⟶ d) :
    (outer.nestedBehavior c).restrict f = outer.nestedBehavior d := rfl

/-- Max-based flattening agrees with the host's current-inner join at every arrow. -/
theorem behavior_flatten (outer : Bank (Bank A)) (c : Nat) :
    (flatten outer).behavior c = (outer.nestedBehavior c).join := by
  classical
  apply Behavior.ext
  intro n f
  change ((flatten outer).query n).toFinset =
    ((outer.query n).toFinset.image (fun inner => inner.behavior n)).biUnion
      (fun inner => inner.app (𝟙 n))
  rw [query_flatten]
  ext x
  constructor
  · intro member
    obtain ⟨inner, retained, returned⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp member)
    refine Finset.mem_biUnion.mpr ⟨inner.behavior n, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨inner, List.mem_toFinset.mpr retained, rfl⟩
    · exact List.mem_toFinset.mpr returned
  · intro member
    obtain ⟨inner, available, returned⟩ := Finset.mem_biUnion.mp member
    obtain ⟨bank, captured, rfl⟩ := Finset.mem_image.mp available
    exact List.mem_toFinset.mpr
      (List.mem_flatMap.mpr ⟨bank, List.mem_toFinset.mp captured, List.mem_toFinset.mp returned⟩)

/-- The finite observation covers all semantic arrows from the supplied anchor. -/
theorem observe_host_true (bank : Bank A) (predicate : A → Bool) (c : Nat) :
    observe predicate bank = true ↔
      ∃ n, ∃ f : c ⟶ n, ∃ x ∈ (bank.behavior c).app f, predicate x = true := by
  classical
  rw [observe_true bank predicate c]
  constructor
  · rintro ⟨n, future, x, member, accepted⟩
    exact ⟨n, homOfLE future, x, List.mem_toFinset.mpr member, accepted⟩
  · rintro ⟨n, f, x, member, accepted⟩
    exact ⟨n, leOfHom f, x, List.mem_toFinset.mp member, accepted⟩

theorem observe_host_false (bank : Bank A) (predicate : A → Bool) (c : Nat) :
    observe predicate bank = false ↔
      ¬∃ n, ∃ f : c ⟶ n, ∃ x ∈ (bank.behavior c).app f, predicate x = true := by
  rw [← observe_host_true bank predicate c]
  cases observe predicate bank <;> simp

/-- Absence of every value is a separate observation from absence of one tag. -/
theorem observe_no_evidence (bank : Bank A) (c : Nat) :
    observe (fun _ => true) bank = false ↔
      ∀ n, ∀ f : c ⟶ n, (bank.behavior c).app f = ∅ := by
  classical
  rw [observe_host_false bank (fun _ => true) c]
  constructor
  · intro absent n f
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x member
    exact absent ⟨n, f, x, member, rfl⟩
  · intro absent ⟨n, f, x, member, _⟩
    rw [absent n f] at member
    exact Finset.notMem_empty x member

end Bank

end Minerva.Affect.ScheduleBank

/-- info: 'Minerva.Affect.ScheduleBank.values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.values

/-- info: 'Minerva.Affect.ScheduleBank.Bank.behavior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Bank.behavior

/-- info: 'Minerva.Affect.ScheduleBank.Bank.behavior_app' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Bank.behavior_app

/-- info: 'Minerva.Affect.ScheduleBank.Bank.behavior_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Bank.behavior_restrict

/-- info: 'Minerva.Affect.ScheduleBank.Bank.behavior_raiseTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Bank.behavior_raiseTime

/-- info: 'Minerva.Affect.ScheduleBank.Bank.valueMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Bank.valueMap

/-- info: 'Minerva.Affect.ScheduleBank.Bank.behavior_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Bank.behavior_map

/-- info: 'Minerva.Affect.ScheduleBank.Bank.behavior_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Bank.behavior_append

/-- info: 'Minerva.Affect.ScheduleBank.Bank.nestedBehavior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Bank.nestedBehavior

/-- info: 'Minerva.Affect.ScheduleBank.Bank.nestedBehavior_app' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Bank.nestedBehavior_app

/-- info: 'Minerva.Affect.ScheduleBank.Bank.nestedBehavior_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Bank.nestedBehavior_restrict

/-- info: 'Minerva.Affect.ScheduleBank.Bank.behavior_flatten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Bank.behavior_flatten

/-- info: 'Minerva.Affect.ScheduleBank.Bank.observe_host_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Bank.observe_host_true

/-- info: 'Minerva.Affect.ScheduleBank.Bank.observe_host_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Bank.observe_host_false

/-- info: 'Minerva.Affect.ScheduleBank.Bank.observe_no_evidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Bank.observe_no_evidence
