import Minerva.Experiments.RunKoszul.ReplayRefinement
import Desc.Allocation
import Desc.FrameSchedule

/-!
# An allocation count forgets which claim received which slot

The native cut retains the generated store and both claims. Only successful
allocations on empty claims step. A square compares the whole successful cut.
-/

namespace Minerva.Verification.AllocationReplayRefinement

open Aeneas Aeneas.Std Result affectio _root_.Desc
open _root_.Desc.FrameSchedule
open Minerva.Experiments.RunKoszul.EndingCells
open Minerva.Experiments.RunKoszul.EndingCells.ReplayRefinement

structure Cut where
  store : desc.Store
  claims : Fin 2 → Option desc.Handle

private def allowance (claim : Fin 2) : Std.U64 := if claim = c0 then 1#u64 else 2#u64

private def Cut.receive (cut : Cut) (claim : Fin 2) (handle : desc.Handle) (store : desc.Store) : Cut :=
  ⟨store, Function.update cut.claims claim (some handle)⟩

private def step (cut : Cut) (claim : Fin 2) : Option Cut :=
  match cut.claims claim with
  | some _ => none
  | none => match desc.Store.allocate cut.store (allowance claim) with
    | .ok (handle, store) => some (cut.receive claim handle store)
    | .fail _ | .div => none

def concrete : Automaton Cut (Fin 2) where
  step := step
  declared cut a b := a ≠ b ∧ ∃ top,
    (step cut a >>= fun next => step next b) = some top ∧
    (step cut b >>= fun next => step next a) = some top
  symmetric := fun ⟨distinct, top, ab, ba⟩ => ⟨distinct.symm, top, ba, ab⟩
  irreflexive _ _ := fun coincides => coincides.1 rfl
  square := And.right

def slotCount : Automaton Nat (Fin 2) where
  step count _ := some (count + 1)
  declared _ a b := a ≠ b
  symmetric := Ne.symm
  irreflexive _ _ := fun distinct => distinct rfl
  square := fun _ => ⟨_, rfl, rfl⟩

def allocatedSlots (cut : Cut) : Nat := cut.store.resources.val.length

private theorem accepted_grows {before after : desc.Store} {allowance : Std.U64} {handle : desc.Handle}
    (accepted : desc.Store.allocate before allowance = ok (handle, after)) :
    after.resources.val.length = before.resources.val.length + 1 := by
  change (do
    let resources ← before.resources.push (freshState before.resources.len allowance)
    let leases ← before.leases.push 0#u64
    ok ({ store := before.identity, key := before.resources.len, lease := 0#u64 },
      { before with resources, leases })) = ok (handle, after) at accepted
  cases hp : alloc.vec.Vec.push before.resources (freshState (alloc.vec.Vec.len before.resources) allowance) with
  | fail err => simp [hp] at accepted
  | div => simp [hp] at accepted
  | ok resources =>
    cases hl : alloc.vec.Vec.push before.leases 0#u64 with
    | fail err => simp [hp, hl] at accepted
    | div => simp [hp, hl] at accepted
    | ok leases =>
      simp only [hp, bind_tc_ok, hl, Result.ok.injEq, Prod.mk.injEq] at accepted
      rw [← accepted.2]
      change resources.val.length = before.resources.val.length + 1
      simp [push_ok hp]

private theorem allocated_key {before after : desc.Store} {allowance : Std.U64} {handle : desc.Handle}
    (allocated : Allocation before after allowance handle) :
    handle.key.val = before.resources.val.length := by
  rw [allocated.handle_eq]
  rfl

theorem steps_project : ProjectsSteps concrete slotCount allocatedSlots := by
  intro cut claim next accepted
  change step cut claim = some next at accepted
  cases held : cut.claims claim with
  | some holding => simp [step, held] at accepted
  | none =>
    cases allocated : desc.Store.allocate cut.store (allowance claim) with
    | fail error => simp [step, held, allocated] at accepted
    | div => simp [step, held, allocated] at accepted
    | ok value =>
      obtain ⟨handle, after⟩ := value
      have same : cut.receive claim handle after = next := by
        simpa [step, held, allocated] using accepted
      subst next
      exact congrArg some (accepted_grows allocated).symm

theorem squares_project (origin : Cut) : ProjectsSquares concrete slotCount allocatedSlots origin := by
  intro _ _ _ declared
  exact declared.1

private def start : Cut := ⟨_root_.Desc.Frame.pairStore 0#u64, fun _ => none⟩

private def claimZeroKey (cut : Cut) : Option Nat :=
  (cut.claims c0).map fun handle => handle.key.val

private theorem step_ok {cut : Cut} {claim : Fin 2} {handle : desc.Handle} {after : desc.Store}
    (empty : cut.claims claim = none)
    (allocated : desc.Store.allocate cut.store (allowance claim) = ok (handle, after)) :
    concrete.step cut claim = some (cut.receive claim handle after) := by
  simp [concrete, step, empty, allocated]

theorem same_count_different_claims : ∃ left right : Run concrete start,
    left.word = [c0, c1] ∧ right.word = [c1, c0] ∧
    allocatedSlots left.target = 4 ∧ allocatedSlots right.target = 4 ∧
    claimZeroKey left.target = some 2 ∧ claimZeroKey right.target = some 3 ∧
    Flips slotCount (allocatedSlots start) (projectRun steps_project left) (projectRun steps_project right) ∧
    ¬ Flips concrete start left right := by
  have distinct : c0 ≠ c1 := by decide
  have wf : Wf start.store := rfl
  have size : start.store.resources.val.length = 2 := rfl
  have room : start.store.resources.val.length + 1 < Usize.max := by rw [size]; scalar_tac
  obtain ⟨ha, afterA, allocA, a⟩ := allocate_spec start.store (allowance c0) wf (by omega)
  obtain ⟨hb, ab, allocAB, _⟩ := allocate_spec afterA (allowance c1) (a.wf wf)
    (by rwa [accepted_grows allocA])
  obtain ⟨hb', afterB, allocB, b⟩ := allocate_spec start.store (allowance c1) wf (by omega)
  obtain ⟨ha', ba, allocBA, aAfterB⟩ := allocate_spec afterB (allowance c0) (b.wf wf)
    (by rwa [accepted_grows allocB])
  have first := step_ok (cut := start) (claim := c0) rfl allocA
  have second := step_ok (cut := start.receive c0 ha afterA) (claim := c1)
    (by simp [Cut.receive, Function.update_of_ne distinct.symm]; rfl) allocAB
  have first' := step_ok (cut := start) (claim := c1) rfl allocB
  have second' := step_ok (cut := start.receive c1 hb' afterB) (claim := c0)
    (by simp [Cut.receive, Function.update_of_ne distinct]; rfl) allocBA
  let left : Run concrete start := ⟨[c0, c1], (start.receive c0 ha afterA).receive c1 hb ab,
    by simp [Automaton.execute, first, second]⟩
  let right : Run concrete start := ⟨[c1, c0], (start.receive c1 hb' afterB).receive c0 ha' ba,
    by simp [Automaton.execute, first', second']⟩
  have leftCount : allocatedSlots left.target = 4 := by
    change ab.resources.val.length = 4
    rw [accepted_grows allocAB, accepted_grows allocA, size]
  have rightCount : allocatedSlots right.target = 4 := by
    change ba.resources.val.length = 4
    rw [accepted_grows allocBA, accepted_grows allocB, size]
  have leftKey : claimZeroKey left.target = some 2 := by
    change claimZeroKey ((start.receive c0 ha afterA).receive c1 hb ab) = some 2
    simp [claimZeroKey, Cut.receive, Function.update_of_ne distinct, allocated_key a, size]
  have rightKey : claimZeroKey right.target = some 3 := by
    change claimZeroKey ((start.receive c1 hb' afterB).receive c0 ha' ba) = some 3
    simp [claimZeroKey, Cut.receive, allocated_key aAfterB, accepted_grows allocB, size]
  refine ⟨left, right, rfl, rfl, leftCount, rightCount, leftKey, rightKey,
    .single (.swap (.empty slotCount (allocatedSlots start)) c0 c1 [] distinct rfl rfl), fun route => ?_⟩
  have classes := RunClass.eq_iff_flips.mpr route
  have targets := congrArg (fun cls : RunClass concrete start => claimZeroKey cls.target) classes
  change claimZeroKey left.target = claimZeroKey right.target at targets
  rw [leftKey, rightKey] at targets
  contradiction

/--
info: 'Minerva.Verification.AllocationReplayRefinement.steps_project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms steps_project

/--
info: 'Minerva.Verification.AllocationReplayRefinement.squares_project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms squares_project

/--
info: 'Minerva.Verification.AllocationReplayRefinement.same_count_different_claims' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms same_count_different_claims

end Minerva.Verification.AllocationReplayRefinement
