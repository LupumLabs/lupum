import Kripke.Generator
import Kripke.Certificate

/-! Proof-language regressions at the extracted interface. No example asserts
    correspondence with a separately compiled Rust model implementation. -/

open Aeneas Aeneas.Std Result
open minerva MinervaOrder.Spine

namespace Kripke.Examples

def permit : LTS Bool Unit := ⟨fun s _ t => s = false ∧ t = true⟩

def choices : Generator Bool Unit where
  roots := ⟨[false, false], by scalar_tac⟩
  choices
    | false => ⟨[none, some ((), true), some ((), true)], by scalar_tac⟩
    | true => ⟨[none], by scalar_tac⟩

/-- A declarative rule, independently stated from the choice sequence. -/
def permit_exact : Exact choices.toModel () permit (· = false) where
  roots s := by
    rw [choices.binding.root_iff]
    simp [choices]
  steps s a t := by
    rw [choices.binding.step_iff]
    cases s <;> cases a <;> simp [Generator.system, choices, permit]

theorem disabled_continues : choices.successor false 0#usize = .Disabled ∧
    choices.successor false 1#usize = .Step () true ∧
    choices.successor false 2#usize = .Step () true ∧
    choices.successor false 3#usize = .End := ⟨rfl, rfl, rfl, rfl⟩

theorem exhausted_indices (i : Std.Usize) (h : 3 ≤ i.val) :
    choices.initial i = none ∧ choices.successor false i = .End := by
  constructor
  · apply (choices.initial_none_iff i).mpr
    simpa [choices] using (show 2 ≤ i.val by omega)
  · apply (choices.successor_end_iff false i).mpr
    simpa [choices] using h

def unspent : kripke.Invariant Unit Bool Unit where
  holds _ s := ok (if s then .Err () else .Ok ())
  cancelled _ := ok false

theorem permit_cannot_complete {F R : Type} (FI : kripke.Final F Bool R) (terminal : F)
    (answers : Answers FI terminal) (limits : kripke.Limits) (stats : kripke.Statistics) :
    kripke.search.check choices.toModel unspent FI () () terminal limits ≠
      ok (.Complete stats) := by
  intro run
  have total := choices.total unspent () (fun _ => ⟨_, rfl⟩) ⟨false, rfl⟩
  have safe := permit_exact.complete unspent () FI terminal total choices.eq_sound answers limits
    stats run
    (P := fun s => s = false) (by intro s; cases s <;> simp [Holds, unspent])
  have h := safe false rfl (LTS.Reach.single (show permit.step false () true from ⟨rfl, rfl⟩))
  cases h

def empty : Generator Bool Unit where
  roots := ⟨[], by simp⟩
  choices _ := ⟨[], by simp⟩

theorem empty_roots : ∀ s, ¬Root empty.toModel () s := by
  intro s
  rw [empty.binding.root_iff]
  simp [empty]

theorem omitted_root : ¬Exact empty.toModel () empty.system (· = false) := by
  intro exact
  exact empty_roots false ((exact.roots false).mpr rfl)

def truncated : Generator Bool Unit where
  roots := choices.roots
  choices _ := ⟨[], by simp⟩

/-- Truncation is exact for its own executable semantics. -/
def truncated_self : Exact truncated.toModel () (enumerated truncated.toModel ())
    (Root truncated.toModel ()) := Exact.enumeration _ _

theorem omitted_transition : ¬Exact truncated.toModel () permit (· = false) := by
  intro exact
  have hs := (exact.steps false () true).mpr ⟨rfl, rfl⟩
  rw [truncated.binding.step_iff] at hs
  simp [Generator.system, truncated] at hs

def hidden : kripke.Model Unit Bool Unit Empty where
  corecmpEqInst := choices.toModel.corecmpEqInst
  initial _ i := ok (.Ok (if i.val = 0 then none else some false))
  successor _ _ i := ok (.Ok (if i.val = 0 then .End else .Step () true))

theorem first_none : ¬Root hidden () false := by
  intro hr
  obtain ⟨i, hi, _⟩ := root_lt_none hidden () hr (n := 0#usize) rfl
  have hz : (0#usize : Std.Usize).val = 0 := rfl
  omega

theorem first_end : ¬(enumerated hidden ()).step false () true := by
  rintro ⟨i, hs, ho⟩
  have hi := step_lt_end hidden () hs ho (n := 0#usize) rfl
  have hz : (0#usize : Std.Usize).val = 0 := rfl
  omega

def ledger : Generator (Bool × Bool) Unit where
  roots := ⟨[(false, false), (false, true)], by scalar_tac⟩
  choices _ := ⟨[], by simp⟩

theorem ledger_equality :
    ledger.toModel.corecmpEqInst.partialEqInst.eq (false, false) (false, true) = ok false := rfl

def frontierOnly : kripke.Model Unit (Bool × Bool) Unit Empty :=
  { ledger.toModel with
    corecmpEqInst := { partialEqInst := { eq := fun a b => ok (decide (a.1 = b.1)) } } }

theorem frontier_equality_unsound : ¬EqSound frontierOnly := by
  intro sound
  have h := sound (false, false) (false, true) rfl
  have := congrArg Prod.snd h
  contradiction

def table : Checked.Candidate Bool Unit 1 where
  decode i := decide (i.val = 1)
  out i := if i.val = 0 then [((), 1)] else []
  parent i := if i.val = 0 then none else some (0, ())

/-- The reference checker consumes the same generator as the explorer. -/
def table_accepted : Checked.Accepted choices.enumerator false table := by
  constructor <;> decide

theorem graph_acceptance_is_not_safety : ¬∀ i, Holds unspent () (table.decode i) := by
  intro holds
  have h := holds (1 : Fin 2)
  simp [Holds, unspent, table] at h

end Kripke.Examples

/-- info: 'Kripke.Examples.permit_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Examples.permit_exact

/-- info: 'Kripke.Examples.disabled_continues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Examples.disabled_continues

/-- info: 'Kripke.Examples.exhausted_indices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Examples.exhausted_indices

/-- info: 'Kripke.Examples.permit_cannot_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Examples.permit_cannot_complete

/-- info: 'Kripke.Examples.empty_roots' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Examples.empty_roots

/-- info: 'Kripke.Examples.omitted_root' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Examples.omitted_root

/-- info: 'Kripke.Examples.truncated_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Examples.truncated_self

/-- info: 'Kripke.Examples.omitted_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Examples.omitted_transition

/-- info: 'Kripke.Examples.first_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Examples.first_none

/-- info: 'Kripke.Examples.first_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Examples.first_end

/-- info: 'Kripke.Examples.ledger_equality' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Examples.ledger_equality

/-- info: 'Kripke.Examples.frontier_equality_unsound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Examples.frontier_equality_unsound

/-- info: 'Kripke.Examples.table_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Examples.table_accepted

/-- info: 'Kripke.Examples.graph_acceptance_is_not_safety' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Examples.graph_acceptance_is_not_safety
