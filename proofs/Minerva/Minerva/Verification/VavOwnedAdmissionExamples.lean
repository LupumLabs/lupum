import Minerva.Verification.VavOwnedAdmission

namespace Minerva.Verification.VavOwnedAdmission.Examples

open Aeneas Aeneas.Std Result vav_core

def source : owned.Source :=
  { arity := 1#u8,
    first := ⟨.Input, .Append, .Parameter 0#u8⟩,
    «then» := ⟨.AfterFirst, .RefuseAfterAppend, .CursorParity .AfterFirst⟩,
    result := .AfterSecond, cursor := .AfterSecond }

def program : owned.Program :=
  ⟨1#u8, .Append, .Parameter 0#u8, .RefuseAfterAppend, .CursorParity⟩

/-- Primitive refusal syntax is well formed; formation does not execute that primitive. -/
theorem accepts : vav_owned_client.admit_owned source = ok (.Ok program) := rfl

def accepted : Accepted source := certify program accepts

/-- A future owner cannot supply the continuation's argument support. -/
theorem future_support_refused :
    vav_owned_client.admit_owned
      { source with «then» := ⟨.AfterFirst, .RefuseAfterAppend, .CursorParity .AfterSecond⟩ } =
      ok (.Err (.Support .Then)) := rfl

/-- The return cannot package the second owner with the first owner's cursor. -/
theorem stale_return_refused :
    vav_owned_client.admit_owned { source with cursor := .AfterFirst } =
      ok (.Err (.Support .Return)) := rfl

/-- Scope is checked from the source even though Lean can construct invalid raw Program values. -/
theorem out_of_scope_refused :
    vav_owned_client.admit_owned { source with arity := 0#u8 } =
      ok (.Err (.Parameter .First)) := rfl

/-- The continuation cannot reuse the consumed input owner's binder. -/
theorem reused_owner_refused :
    vav_owned_client.admit_owned
      { source with «then» := ⟨.Input, .RefuseAfterAppend, .CursorParity .AfterFirst⟩ } =
      ok (.Err (.Owner .Then)) := rfl

end Minerva.Verification.VavOwnedAdmission.Examples

/-- info: 'Minerva.Verification.VavOwnedAdmission.Examples.source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavOwnedAdmission.Examples.source

/-- info: 'Minerva.Verification.VavOwnedAdmission.Examples.program' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavOwnedAdmission.Examples.program

/-- info: 'Minerva.Verification.VavOwnedAdmission.Examples.accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavOwnedAdmission.Examples.accepts

/-- info: 'Minerva.Verification.VavOwnedAdmission.Examples.accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavOwnedAdmission.Examples.accepted

/-- info: 'Minerva.Verification.VavOwnedAdmission.Examples.future_support_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavOwnedAdmission.Examples.future_support_refused

/-- info: 'Minerva.Verification.VavOwnedAdmission.Examples.stale_return_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavOwnedAdmission.Examples.stale_return_refused

/-- info: 'Minerva.Verification.VavOwnedAdmission.Examples.out_of_scope_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavOwnedAdmission.Examples.out_of_scope_refused

/-- info: 'Minerva.Verification.VavOwnedAdmission.Examples.reused_owner_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavOwnedAdmission.Examples.reused_owner_refused
