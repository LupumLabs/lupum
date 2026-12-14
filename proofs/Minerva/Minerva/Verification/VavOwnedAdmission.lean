import Vav.AdmissionClient.Proofs

/-!
Proof-carrying admission for Vav's existing two-invocation owned fragment.
Every witness is indexed by the complete source and retains the actual Cargo
lowering result. This is source formation evidence, not executable authority.
-/

namespace Minerva.Verification.VavOwnedAdmission

open Aeneas Aeneas.Std Result vav_core

/-- An accepted program, its exact lowering result, and the canonical formation evidence. -/
structure Accepted (source : owned.Source) where
  program : owned.Program
  returned : vav_owned_client.admit_owned source = ok (.Ok program)
  source_eq : source = Vav.Owned.quote program
  scope : Vav.Owned.Scoped program

/-- A returned formation refusal. It supplies no executable owner or admitted program. -/
structure Refused (source : owned.Source) where
  error : owned.Error
  returned : vav_owned_client.admit_owned source = ok (.Err error)

/-- The exact same source, operations, binders and support are reconstructed on acceptance. -/
theorem accept_iff (source : owned.Source) (program : owned.Program) :
    vav_owned_client.admit_owned source = ok (.Ok program) ↔
      source = Vav.Owned.quote program ∧ Vav.Owned.Scoped program := by
  rw [Vav.AdmissionClient.caller_eq]
  exact Vav.Owned.admit_iff source program

/-- Formation proofs come from the generated admission call, not a caller-supplied scope assertion. -/
def certify {source : owned.Source} (program : owned.Program)
    (returned : vav_owned_client.admit_owned source = ok (.Ok program)) : Accepted source :=
  { program, returned,
    source_eq := ((accept_iff source program).mp returned).1,
    scope := ((accept_iff source program).mp returned).2 }

/-- Checking is total in the generated value model, including rejected source syntax. -/
theorem total (source : owned.Source) :
    ∃ result, vav_owned_client.admit_owned source = ok result := by
  rw [Vav.AdmissionClient.caller_eq]
  exact Vav.Owned.admit_total source

/-- Every actual domain return can be consumed through one of these indexed boundaries. -/
theorem classify (source : owned.Source) :
    Nonempty (Accepted source) ∨ Nonempty (Refused source) := by
  obtain ⟨result, returned⟩ := total source
  cases result with
  | Ok program => exact Or.inl ⟨certify program returned⟩
  | Err error => exact Or.inr ⟨⟨error, returned⟩⟩

/-- A refusal cannot also return a program for this exact source. -/
theorem refused_no_accept {source : owned.Source} (refused : Refused source)
    (program : owned.Program) :
    vav_owned_client.admit_owned source ≠ ok (.Ok program) := by
  rw [refused.returned]
  intro accepted
  cases accepted

/-- The typed accepted and refused boundaries are disjoint. -/
theorem disjoint {source : owned.Source} (accepted : Accepted source) (refused : Refused source) :
    False := refused_no_accept refused accepted.program accepted.returned

/-- Returned support is always tied to the second owner, with no stale first-return cursor. -/
theorem return_bound {source : owned.Source} (accepted : Accepted source) :
    source.result = .AfterSecond ∧ source.cursor = source.result := by
  rw [accepted.source_eq]
  exact ⟨rfl, rfl⟩

/-- The producer cannot consume a future owner and the continuation consumes its actual binder. -/
theorem invocation_bound {source : owned.Source} (accepted : Accepted source) :
    source.first.owner = .Input ∧ source.«then».owner = .AfterFirst := by
  rw [accepted.source_eq]
  exact ⟨rfl, rfl⟩

/-- The complete operations and arguments remain those of the admitted program. -/
theorem source_retained {source : owned.Source} (accepted : Accepted source) :
    source.arity = accepted.program.arity ∧
    source.first.operation = accepted.program.first ∧
    source.«then».operation = accepted.program.«then» ∧
    source.first.argument = Vav.Owned.quotePure accepted.program.argument ∧
    source.«then».argument = Vav.Owned.quoteBody accepted.program.body := by
  rcases accepted with ⟨program, returned, source_eq, scope⟩
  cases source_eq
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end Minerva.Verification.VavOwnedAdmission

/-- info: 'Minerva.Verification.VavOwnedAdmission.Accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavOwnedAdmission.Accepted

/-- info: 'Minerva.Verification.VavOwnedAdmission.Refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavOwnedAdmission.Refused

/-- info: 'Minerva.Verification.VavOwnedAdmission.accept_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavOwnedAdmission.accept_iff

/-- info: 'Minerva.Verification.VavOwnedAdmission.certify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavOwnedAdmission.certify

/-- info: 'Minerva.Verification.VavOwnedAdmission.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavOwnedAdmission.total

/-- info: 'Minerva.Verification.VavOwnedAdmission.classify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavOwnedAdmission.classify

/-- info: 'Minerva.Verification.VavOwnedAdmission.refused_no_accept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavOwnedAdmission.refused_no_accept

/-- info: 'Minerva.Verification.VavOwnedAdmission.disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavOwnedAdmission.disjoint

/-- info: 'Minerva.Verification.VavOwnedAdmission.return_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavOwnedAdmission.return_bound

/-- info: 'Minerva.Verification.VavOwnedAdmission.invocation_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavOwnedAdmission.invocation_bound

/-- info: 'Minerva.Verification.VavOwnedAdmission.source_retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavOwnedAdmission.source_retained
