import Issy.Lifecycle.ReferenceBodies
import Minerva.Verification.Issy.LifecycleRuntime

/-! Symbolic reference-origin correspondence for the imported accessor bodies.
The caller uses the inner accessor's origin theorem with its body closed. The
write observation updates an abstract store. Applying it to a native write still
requires a permission and store correspondence; neither is a premise proved here.
Scalar contents never serve as resource identities.
-/

namespace Minerva.Verification.Issy.LifecycleOrigins

open BorrowOrigins
open Issy.Lifecycle.ReferenceBodies
open Aeneas Aeneas.Std issy_lifecycle release.borrowed

def borrowedField (receiver : Location) : Location :=
  .field receiver borrowedType 0

def retiringField (receiver : Location) : Location :=
  .field receiver retiringType 2

theorem borrowed_origin (references : References) (receiver resource : Location)
    (associated : references (borrowedField receiver) = some resource) :
    evaluate borrowed noCalls references receiver = some resource := by
  dsimp [borrowedField, borrowedType] at associated
  simp [evaluate, borrowed, execute, resolve, initial, setLocal, assign, readLocal, associated]

def helper (references : References) : Calls :=
  fun callee receiver =>
    if callee = borrowedDeclaration then evaluate borrowed noCalls references receiver else none

theorem helper_origin (references : References) (receiver resource : Location)
    (associated : references (borrowedField receiver) = some resource) :
    helper references borrowedDeclaration receiver = some resource := by
  rw [helper, if_pos rfl, borrowed_origin references receiver resource associated]

attribute [local irreducible] borrowed helper

theorem retiring_origin (references : References) (receiver resource : Location)
    (associated : references (borrowedField (retiringField receiver)) = some resource) :
    evaluate retiring (helper references) references receiver = some resource := by
  have called := helper_origin references (retiringField receiver) resource associated
  simpa [evaluate, retiring, execute, resolve, initial, setLocal, assign, readLocal,
    retiringField, retiringType, borrowedDeclaration] using called

theorem other_resource_rejected (references : References) (receiver resource other : Location)
    (associated : references (borrowedField (retiringField receiver)) = some resource)
    (different : resource ≠ other) :
    evaluate retiring (helper references) references receiver ≠ some other := by
  rw [retiring_origin references receiver resource associated]
  exact fun equal => different (Option.some.inj equal)

attribute [local irreducible] runtime.Retiring0SBorrowed.resource_mut

theorem write_observation {S R X : Type} (references : References)
    (receiver resource : Location) (store : Store R) (replacement : R)
    (owner : U32) (state : S) (capability : X)
    (associated : references (borrowedField (retiringField receiver)) = some resource) :
    ∃ back parent,
      runtime.Retiring0SBorrowed.resource_mut
        ⟨owner, state, ⟨store resource, capability⟩, ()⟩ =
          .ok (store resource, back, parent) ∧
      (evaluate retiring (helper references) references receiver).map
        (fun target => (store target, write store target replacement)) =
          some (store resource, write store resource replacement) ∧
      back replacement = runtime.Retiring.mk owner state
        ⟨write store resource replacement resource, capability⟩ () ∧
      (∀ other, other ≠ resource → write store resource replacement other = store other) := by
  refine ⟨_, _, LifecycleRuntime.resource_mut_exact owner state (store resource) capability,
    ?_, ?_, ?_⟩
  · rw [retiring_origin references receiver resource associated]
    rfl
  · rw [write_target]
  · exact fun other different => write_frame store resource other replacement different

end Minerva.Verification.Issy.LifecycleOrigins

/-- info: 'Minerva.Verification.Issy.LifecycleOrigins.borrowed_origin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleOrigins.borrowed_origin

/-- info: 'Minerva.Verification.Issy.LifecycleOrigins.helper_origin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleOrigins.helper_origin

/-- info: 'Minerva.Verification.Issy.LifecycleOrigins.retiring_origin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleOrigins.retiring_origin

/-- info: 'Minerva.Verification.Issy.LifecycleOrigins.other_resource_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleOrigins.other_resource_rejected

/-- info: 'Minerva.Verification.Issy.LifecycleOrigins.write_observation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleOrigins.write_observation
