import Minerva.Verification.KripkeQuiver.CarrierIdentity
import Minerva.Verification.KripkeQuiver.Word

/-! A conditional specification for the native arbitrary-path wrapper. Its value
    core calls the actual generated operations; native wrapper correspondence
    remains an obligation at the unsupported raw-pointer boundary. -/

namespace Minerva.Verification.KripkeQuiver

open Aeneas Aeneas.Std Result
open minerva

variable {M S Action E Owner Ref Location : Type} {V A CAP : Std.Usize}

/-- Logical encoding of foreign refusal and the two generated recheck refusals. -/
inductive GuardError (E : Type) where
  | wrongQuiver
  | recheck (error : kripke_quiver.RecheckError E)

/-- Recheck the supplied path without readmitting or replacing it. -/
def recheck_path (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (view : View M S Action E V A) (path : potentia.path.Path S V A CAP) :
    Result (core.result.Result (Execution M S Action E V A CAP) (GuardError E)) := do
  let indices ← potentia.path.Path.arrow_indices path
  let result ← kripke_quiver.ClosedView.recheck_actions MI AE view.model view.quiver
    view.slots (alloc.vec.Vec.deref view.actions) indices
  match result with
  | .Ok actions => ok (.Ok { path, actions })
  | .Err error => ok (.Err (.recheck error))

/-- The supplied comparison precedes every arrow-word read and recheck callback. -/
def interpret_with_guard (accepted : Bool) (MI : kripke.Model M S Action E)
    (AE : core.cmp.Eq Action) (view : View M S Action E V A)
    (path : potentia.path.Path S V A CAP) :
    Result (core.result.Result (Execution M S Action E V A CAP) (GuardError E)) :=
  if accepted then recheck_path MI AE view path else ok (.Err .wrongQuiver)

theorem interpret_with_guard_false (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (view : View M S Action E V A) (path : potentia.path.Path S V A CAP) :
    interpret_with_guard false MI AE view path = ok (.Err .wrongQuiver) := rfl

theorem interpret_with_guard_true (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (view : View M S Action E V A) (path : potentia.path.Path S V A CAP) :
    interpret_with_guard true MI AE view path = recheck_path MI AE view path := rfl

/-- Owner equality replaces the supplied guard without changing any result channel. -/
theorem interpret_with_guard_refines [DecidableEq Owner]
    (world : CarrierIdentity.World Owner Location) (native : CarrierIdentity.Native Ref Location)
    {pathRef viewRef : Ref} {pathOwner viewOwner : Owner}
    (pathTarget : CarrierIdentity.Targets world native pathRef pathOwner)
    (viewTarget : CarrierIdentity.Targets world native viewRef viewOwner)
    (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (view : View M S Action E V A) (path : potentia.path.Path S V A CAP) :
    interpret_with_guard (native.guard pathRef viewRef) MI AE view path =
      interpret_with_guard (decide (pathOwner = viewOwner)) MI AE view path := by
  rw [CarrierIdentity.guard_eq_owner world native pathTarget viewTarget]

/-- Foreign refusal takes precedence even when the value core fails or diverges. -/
theorem interpret_foreign (world : CarrierIdentity.World Owner Location)
    (native : CarrierIdentity.Native Ref Location)
    {pathRef viewRef : Ref} {pathOwner viewOwner : Owner}
    (pathTarget : CarrierIdentity.Targets world native pathRef pathOwner)
    (viewTarget : CarrierIdentity.Targets world native viewRef viewOwner)
    (foreign : pathOwner ≠ viewOwner)
    (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (view : View M S Action E V A) (path : potentia.path.Path S V A CAP) :
    interpret_with_guard (native.guard pathRef viewRef) MI AE view path =
      ok (.Err .wrongQuiver) := by
  rw [(CarrierIdentity.guard_false_iff world native pathTarget viewTarget).mpr foreign]
  rfl

/-- One snapshot assigns a single generated carrier value to each live owner. -/
structure CarrierBinding (world : CarrierIdentity.World Owner Location)
    (native : CarrierIdentity.Native Ref Location) (contents : Owner → potentia.quiver.Quiv S V A)
    (reference : Ref) (owner : Owner) (value : potentia.quiver.Quiv S V A) : Prop where
  target : CarrierIdentity.Targets world native reference owner
  payload : contents owner = value

/-- This witness does not establish path admission, initiality, or row openness. -/
structure GuardedWitness (MI : kripke.Model M S Action E)
    (view : View M S Action E V A) (path : potentia.path.Path S V A CAP)
    (pathOwner viewOwner : Owner) (execution : Execution M S Action E V A CAP) : Prop where
  owner : pathOwner = viewOwner
  retained : execution.path = path
  carrier : path.quiv = view.quiver
  actions : List.Forall₂
    (Rechecked MI view.model view.quiver view.slots (alloc.vec.Vec.deref view.actions))
    (path.word.val.take path.length.val) execution.actions.val

theorem recheck_path_success (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (view : View M S Action E V A) (path : potentia.path.Path S V A CAP)
    (stateSound : Kripke.EqSound MI)
    (actionSound : ∀ x y, AE.partialEqInst.eq x y = ok true → x = y)
    (execution : Execution M S Action E V A CAP)
    (returned : recheck_path MI AE view path = ok (.Ok execution)) :
    execution.path = path ∧ List.Forall₂
      (Rechecked MI view.model view.quiver view.slots (alloc.vec.Vec.deref view.actions))
      (path.word.val.take path.length.val) execution.actions.val := by
  unfold recheck_path at returned
  cases read : potentia.path.Path.arrow_indices path with
  | fail error => simp [read] at returned
  | div => simp [read] at returned
  | ok indices =>
    simp only [read, bind_tc_ok] at returned
    have indicesWord := arrow_indices_success path indices read
    cases checked : kripke_quiver.ClosedView.recheck_actions MI AE view.model view.quiver
        view.slots (alloc.vec.Vec.deref view.actions) indices with
    | fail error => simp [checked] at returned
    | div => simp [checked] at returned
    | ok result =>
      cases result with
      | Err error => simp [checked] at returned
      | Ok actions =>
        simp only [checked, bind_tc_ok, Result.ok.injEq, core.result.Result.Ok.injEq] at returned
        subst execution
        refine ⟨rfl, ?_⟩
        simpa only [indicesWord] using recheck_actions_success MI AE view.model view.quiver view.slots
          (alloc.vec.Vec.deref view.actions) indices stateSound actionSound actions checked

theorem interpret_with_guard_success (world : CarrierIdentity.World Owner Location)
    (native : CarrierIdentity.Native Ref Location)
    (contents : Owner → potentia.quiver.Quiv S V A)
    {pathRef viewRef : Ref} {pathOwner viewOwner : Owner}
    (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (view : View M S Action E V A) (path : potentia.path.Path S V A CAP)
    (pathBinding : CarrierBinding world native contents pathRef pathOwner path.quiv)
    (viewBinding : CarrierBinding world native contents viewRef viewOwner view.quiver)
    (stateSound : Kripke.EqSound MI)
    (actionSound : ∀ x y, AE.partialEqInst.eq x y = ok true → x = y)
    (execution : Execution M S Action E V A CAP)
    (returned : interpret_with_guard (native.guard pathRef viewRef) MI AE view path =
      ok (.Ok execution)) : GuardedWitness MI view path pathOwner viewOwner execution := by
  cases accepted : native.guard pathRef viewRef with
  | false => simp [interpret_with_guard, accepted] at returned
  | true =>
    have owners := (CarrierIdentity.guard_true_iff world native pathBinding.target viewBinding.target).mp accepted
    have carrier : path.quiv = view.quiver :=
      pathBinding.payload.symm.trans ((congrArg contents owners).trans viewBinding.payload)
    have checked : recheck_path MI AE view path = ok (.Ok execution) := by
      simpa only [accepted, interpret_with_guard_true] using returned
    obtain ⟨retained, actions⟩ := recheck_path_success MI AE view path stateSound actionSound execution checked
    exact ⟨owners, retained, carrier, actions⟩

end Minerva.Verification.KripkeQuiver

/-- info: 'Minerva.Verification.KripkeQuiver.interpret_with_guard_false' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.interpret_with_guard_false
/-- info: 'Minerva.Verification.KripkeQuiver.interpret_with_guard_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.interpret_with_guard_true
/-- info: 'Minerva.Verification.KripkeQuiver.interpret_with_guard_refines' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.interpret_with_guard_refines
/-- info: 'Minerva.Verification.KripkeQuiver.interpret_foreign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.interpret_foreign
/-- info: 'Minerva.Verification.KripkeQuiver.recheck_path_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.recheck_path_success
/-- info: 'Minerva.Verification.KripkeQuiver.interpret_with_guard_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.interpret_with_guard_success
