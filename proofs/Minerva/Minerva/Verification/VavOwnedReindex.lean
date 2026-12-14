import Vav.ReindexClient.Proofs
import Minerva.Verification.VavOwnedAdmission

/-!
Cartesian pullback evidence over the already-admitted owned fragment. Witnesses
retain the exact Cargo return, complete substitution and source reconstruction.
This boundary changes syntax; it supplies no runtime owner or effectful substitution.
-/

namespace Minerva.Verification.VavOwnedReindex
open Aeneas Aeneas.Std Result vav_core
open Minerva.Verification.VavOwnedAdmission (Accepted)

/-- An actual Cargo return over an admitted source and a complete Cartesian map. -/
structure Reindexed {source : owned.Source} (original : Accepted source)
    (arity : Std.U8) (sigma : Slice owned.Pure) where
  program : owned.Program
  returned : vav_owned_client.reindex_owned original.program arity sigma = ok (.Ok program)
  substitution : Vav.Owned.Substitution arity original.program.arity sigma
  program_eq : program = Vav.Owned.mapProgram arity sigma original.program
  formation : vav_owned_client.admit_owned (Vav.Owned.quote program) = ok (.Ok program)

/-- The exact returned formation error for this admitted input and map. -/
structure Refused {source : owned.Source} (original : Accepted source)
    (arity : Std.U8) (sigma : Slice owned.Pure) where
  error : owned.ReindexError
  returned : vav_owned_client.reindex_owned original.program arity sigma = ok (.Err error)

/-- Derive all formation evidence from the actual Cargo return, retaining its payload. -/
def certify {source : owned.Source} (original : Accepted source)
    {arity : Std.U8} {sigma : Slice owned.Pure} (program : owned.Program)
    (returned : vav_owned_client.reindex_owned original.program arity sigma = ok (.Ok program)) :
    Reindexed original arity sigma :=
  let canonical : owned.Program.reindex original.program arity sigma = ok (.Ok program) := by
    simpa only [Vav.ReindexClient.caller_eq, vav_core.reindex_owned] using returned
  { program, returned,
    substitution := ((Vav.Owned.reindex_iff original.scope).mp canonical).1,
    program_eq := ((Vav.Owned.reindex_iff original.scope).mp canonical).2,
    formation := by
      rw [Vav.AdmissionClient.caller_eq, vav_core.admit_owned]
      exact Vav.Owned.reindex_admitted original.scope canonical }

/-- The resulting quoted source is admitted by the real Cargo admission caller. -/
def Reindexed.admission {source : owned.Source} {original : Accepted source}
    {arity : Std.U8} {sigma : Slice owned.Pure} (accepted : Reindexed original arity sigma) :
    Accepted (Vav.Owned.quote accepted.program) :=
  Minerva.Verification.VavOwnedAdmission.certify accepted.program accepted.formation

/-- Scope of the admitted input makes generated checking total for every candidate map. -/
theorem total {source : owned.Source} (original : Accepted source)
    (arity : Std.U8) (sigma : Slice owned.Pure) :
    ∃ result, vav_owned_client.reindex_owned original.program arity sigma = ok result := by
  obtain ⟨result, returned, evidence⟩ := Vav.Owned.program_reindex original.program original.scope arity sigma
  exact ⟨result, by simpa only [Vav.ReindexClient.caller_eq, vav_core.reindex_owned] using returned⟩

/-- Every returned domain result supplies one of these indexed evidence artifacts. -/
theorem classify {source : owned.Source} (original : Accepted source)
    (arity : Std.U8) (sigma : Slice owned.Pure) :
    Nonempty (Reindexed original arity sigma) ∨ Nonempty (Refused original arity sigma) := by
  obtain ⟨result, returned⟩ := total original arity sigma
  cases result with
  | Ok program => exact Or.inl ⟨certify original program returned⟩
  | Err error => exact Or.inr ⟨⟨error, returned⟩⟩

/-- All replacement coordinates are scoped, including those unused by source syntax. -/
theorem coordinates {source : owned.Source} {original : Accepted source}
    {arity : Std.U8} {sigma : Slice owned.Pure} (accepted : Reindexed original arity sigma) :
    ∀ term ∈ sigma.val, Vav.Owned.PureScoped arity.val term := accepted.substitution.coordinates

/-- Cartesian replacements preserve both operation symbols without executing either. -/
theorem operations {source : owned.Source} {original : Accepted source}
    {arity : Std.U8} {sigma : Slice owned.Pure} (accepted : Reindexed original arity sigma) :
    accepted.program.first = original.program.first ∧
      accepted.program.«then» = original.program.«then» := by
  rw [accepted.program_eq]
  exact ⟨rfl, rfl⟩

/-- A returned refusal excludes a scoped map of the complete admitted context. -/
theorem refusal_invalid {source : owned.Source} {original : Accepted source}
    {arity : Std.U8} {sigma : Slice owned.Pure} (refused : Refused original arity sigma) :
    ¬ Vav.Owned.Substitution arity original.program.arity sigma := by
  intro substitution
  have canonical := (Vav.Owned.reindex_iff (mapped := Vav.Owned.mapProgram arity sigma original.program)
    original.scope).mpr ⟨substitution, rfl⟩
  have success : vav_owned_client.reindex_owned original.program arity sigma =
      ok (.Ok (Vav.Owned.mapProgram arity sigma original.program)) := by
    simpa only [Vav.ReindexClient.caller_eq, vav_core.reindex_owned] using canonical
  rw [refused.returned] at success
  cases success

/-- Two actual returned maps, indexed by the intermediate re-admitted source. -/
structure TwoStep {source : owned.Source} (original : Accepted source)
    (middle final : Std.U8) (sigma tau : Slice owned.Pure) where
  first : Reindexed original middle sigma
  second : Reindexed first.admission final tau

/-- Both exact Cargo equations are retained; this is no runtime call-count claim. -/
theorem two_step_returns {source : owned.Source} {original : Accepted source}
    {middle final : Std.U8} {sigma tau : Slice owned.Pure} (chain : TwoStep original middle final sigma tau) :
    vav_owned_client.reindex_owned original.program middle sigma = ok (.Ok chain.first.program) ∧
    vav_owned_client.reindex_owned chain.first.program final tau = ok (.Ok chain.second.program) :=
  ⟨chain.first.returned, chain.second.returned⟩

/-- The second actual payload is the nested canonical pullback of the original program. -/
theorem two_step_result {source : owned.Source} {original : Accepted source}
    {middle final : Std.U8} {sigma tau : Slice owned.Pure} (chain : TwoStep original middle final sigma tau) :
    chain.second.program = Vav.Owned.mapProgram final tau
      (Vav.Owned.mapProgram middle sigma original.program) := by
  have second : chain.second.program = Vav.Owned.mapProgram final tau chain.first.program :=
    chain.second.program_eq
  rw [second, chain.first.program_eq]

/-- The new context and every replacement, including unused inputs, are retained. -/
theorem context_arity {source : owned.Source} {original : Accepted source}
    {arity : Std.U8} {sigma : Slice owned.Pure} (reindexed : Reindexed original arity sigma) :
    reindexed.program.arity = arity ∧ sigma.val.length = original.program.arity.val := by
  constructor
  · rw [reindexed.program_eq]; rfl
  · exact reindexed.substitution.arity

/-- The exact result source is the canonical pullback of the complete input program. -/
theorem source_retained {source : owned.Source} {original : Accepted source}
    {arity : Std.U8} {sigma : Slice owned.Pure} (reindexed : Reindexed original arity sigma) :
    Vav.Owned.quote reindexed.program =
      Vav.Owned.quote (Vav.Owned.mapProgram arity sigma original.program) := by
  rw [reindexed.program_eq]

/-- Cartesian reindexing changes no producer, continuation or final-support binder. -/
theorem binder_support {source : owned.Source} {original : Accepted source}
    {arity : Std.U8} {sigma : Slice owned.Pure} (reindexed : Reindexed original arity sigma) :
    (Vav.Owned.quote reindexed.program).first.owner = source.first.owner ∧
    (Vav.Owned.quote reindexed.program).«then».owner = source.«then».owner ∧
    (Vav.Owned.quote reindexed.program).result = source.result ∧
    (Vav.Owned.quote reindexed.program).cursor = source.cursor := by
  have invocation := Minerva.Verification.VavOwnedAdmission.invocation_bound original
  have returned := Minerva.Verification.VavOwnedAdmission.return_bound original
  exact ⟨invocation.1.symm, invocation.2.symm, returned.1.symm,
    returned.1.symm.trans returned.2.symm⟩

/-- Cursor parity remains bound to the original producer return rather than a replacement. -/
theorem cursor_body {source : owned.Source} {original : Accepted source}
    {arity : Std.U8} {sigma : Slice owned.Pure} (reindexed : Reindexed original arity sigma)
    (cursor : original.program.body = .CursorParity) :
    reindexed.program.body = .CursorParity := by
  rw [reindexed.program_eq]
  simp [Vav.Owned.mapProgram, Vav.Owned.mapBody, cursor]

/-- One exact return cannot both accept and refuse the same complete input and map. -/
theorem disjoint {source : owned.Source} {original : Accepted source}
    {arity : Std.U8} {sigma : Slice owned.Pure} (reindexed : Reindexed original arity sigma)
    (refused : Refused original arity sigma) : False := by
  have returned := reindexed.returned
  rw [refused.returned] at returned
  cases returned

end Minerva.Verification.VavOwnedReindex

/-- info: 'Minerva.Verification.VavOwnedReindex.Reindexed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavOwnedReindex.Reindexed

/-- info: 'Minerva.Verification.VavOwnedReindex.Refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavOwnedReindex.Refused

/-- info: 'Minerva.Verification.VavOwnedReindex.certify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavOwnedReindex.certify

/-- info: 'Minerva.Verification.VavOwnedReindex.Reindexed.admission' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavOwnedReindex.Reindexed.admission

/-- info: 'Minerva.Verification.VavOwnedReindex.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavOwnedReindex.total

/-- info: 'Minerva.Verification.VavOwnedReindex.classify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavOwnedReindex.classify

/-- info: 'Minerva.Verification.VavOwnedReindex.coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavOwnedReindex.coordinates

/-- info: 'Minerva.Verification.VavOwnedReindex.operations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavOwnedReindex.operations

/-- info: 'Minerva.Verification.VavOwnedReindex.refusal_invalid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavOwnedReindex.refusal_invalid

/-- info: 'Minerva.Verification.VavOwnedReindex.TwoStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavOwnedReindex.TwoStep

/-- info: 'Minerva.Verification.VavOwnedReindex.two_step_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavOwnedReindex.two_step_returns

/-- info: 'Minerva.Verification.VavOwnedReindex.two_step_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavOwnedReindex.two_step_result

/-- info: 'Minerva.Verification.VavOwnedReindex.context_arity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavOwnedReindex.context_arity

/-- info: 'Minerva.Verification.VavOwnedReindex.source_retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavOwnedReindex.source_retained

/-- info: 'Minerva.Verification.VavOwnedReindex.binder_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavOwnedReindex.binder_support

/-- info: 'Minerva.Verification.VavOwnedReindex.cursor_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavOwnedReindex.cursor_body

/-- info: 'Minerva.Verification.VavOwnedReindex.disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavOwnedReindex.disjoint
