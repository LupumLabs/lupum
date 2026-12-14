import Minerva.Verification.VavOwnedReindex
import Minerva.Verification.VavOwnedAdmissionExamples

namespace Minerva.Verification.VavOwnedReindex.Examples
open Aeneas Aeneas.Std Result vav_core

private abbrev input := Minerva.Verification.VavOwnedAdmission.Examples.accepted

def constants : Slice owned.Pure := ⟨[.Constant true], by simp; scalar_tac⟩

theorem constants_scoped : Vav.Owned.Substitution 0#u8 input.program.arity constants := by
  refine ⟨by decide, rfl, ?_⟩
  simp [constants, Vav.Owned.PureScoped]

def mapped : owned.Program := Vav.Owned.mapProgram 0#u8 constants input.program

/-- The real Cargo return is justified by the canonical checker and its direct body identity. -/
theorem constant_return :
    vav_owned_client.reindex_owned input.program 0#u8 constants = ok (.Ok mapped) := by
  rw [Vav.ReindexClient.caller_eq, vav_core.reindex_owned]
  exact (Vav.Owned.reindex_iff input.scope).mpr ⟨constants_scoped, rfl⟩

def reindexed : Reindexed input 0#u8 constants := certify input mapped constant_return

/-- This newly quoted source is admitted by the actual Cargo admission call. -/
theorem output_admitted : vav_owned_client.admit_owned (Vav.Owned.quote mapped) = ok (.Ok mapped) :=
  reindexed.formation

/-- A map from the admitted empty intermediate context. -/
def empty_map : Slice owned.Pure := ⟨[], by simp⟩

theorem empty_scoped : Vav.Owned.Substitution 0#u8 reindexed.program.arity empty_map := by
  refine ⟨by decide, ?_, ?_⟩
  · exact (congrArg UScalar.val (context_arity reindexed).1).symm
  · simp [empty_map]

def final : owned.Program := Vav.Owned.mapProgram 0#u8 empty_map reindexed.program

theorem second_return :
    vav_owned_client.reindex_owned reindexed.program 0#u8 empty_map = ok (.Ok final) := by
  rw [Vav.ReindexClient.caller_eq, vav_core.reindex_owned]
  exact (Vav.Owned.reindex_iff reindexed.admission.scope).mpr ⟨empty_scoped, rfl⟩

/-- Repeated Cartesian reindexing retains both actual returns and the intermediate context. -/
def chain : TwoStep input 0#u8 0#u8 constants empty_map :=
  ⟨reindexed, certify reindexed.admission final second_return⟩

/-- Context overflow is a returned formation refusal before substitution lookup. -/
theorem source_arity_refused :
    vav_owned_client.reindex_owned input.program 9#u8 constants = ok (.Err .SourceArity) := rfl

/-- A missing replacement is a returned arity refusal even if later syntax could ignore it. -/
theorem target_arity_refused :
    vav_owned_client.reindex_owned input.program 0#u8 empty_map = ok (.Err .TargetArity) := by
  rw [Vav.ReindexClient.caller_eq, vav_core.reindex_owned]
  simp [owned.Program.reindex, owned.check_substitution, empty_map, input,
    Minerva.Verification.VavOwnedAdmission.Examples.accepted,
    Minerva.Verification.VavOwnedAdmission.certify,
    Minerva.Verification.VavOwnedAdmission.Examples.program, lift,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

def unused_source : owned.Source :=
  { Minerva.Verification.VavOwnedAdmission.Examples.source with
    first := ⟨.Input, .Append, .Constant false⟩ }

def unused_program : owned.Program :=
  ⟨1#u8, .Append, .Constant false, .RefuseAfterAppend, .CursorParity⟩

def unused_input : Minerva.Verification.VavOwnedAdmission.Accepted unused_source :=
  Minerva.Verification.VavOwnedAdmission.certify unused_program rfl

def bad_unused : Slice owned.Pure := ⟨[.Parameter 1#u8], by simp; scalar_tac⟩

/-- An unused coordinate still prevents success; scope covers the complete map. -/
theorem unused_no_accept (program : owned.Program) :
    vav_owned_client.reindex_owned unused_input.program 1#u8 bad_unused ≠ ok (.Ok program) := by
  intro returned
  have checked := certify unused_input program returned
  have invalid := coordinates checked (.Parameter 1#u8) (by simp [bad_unused])
  exact (Nat.lt_irrefl 1) invalid

/-- Totality gives an actual returned error artifact for this invalid unused coordinate. -/
theorem unused_refused : Nonempty (Refused unused_input 1#u8 bad_unused) := by
  obtain ⟨result, returned⟩ := total unused_input 1#u8 bad_unused
  cases result with
  | Ok program => exact False.elim (unused_no_accept program returned)
  | Err error => exact ⟨⟨error, returned⟩⟩

end Minerva.Verification.VavOwnedReindex.Examples


/-- info: 'Minerva.Verification.VavOwnedReindex.Examples.constants' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavOwnedReindex.Examples.constants

/-- info: 'Minerva.Verification.VavOwnedReindex.Examples.constants_scoped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavOwnedReindex.Examples.constants_scoped

/-- info: 'Minerva.Verification.VavOwnedReindex.Examples.mapped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavOwnedReindex.Examples.mapped

/-- info: 'Minerva.Verification.VavOwnedReindex.Examples.constant_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavOwnedReindex.Examples.constant_return

/-- info: 'Minerva.Verification.VavOwnedReindex.Examples.reindexed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavOwnedReindex.Examples.reindexed

/-- info: 'Minerva.Verification.VavOwnedReindex.Examples.output_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavOwnedReindex.Examples.output_admitted

/-- info: 'Minerva.Verification.VavOwnedReindex.Examples.empty_map' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.VavOwnedReindex.Examples.empty_map

/-- info: 'Minerva.Verification.VavOwnedReindex.Examples.empty_scoped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavOwnedReindex.Examples.empty_scoped

/-- info: 'Minerva.Verification.VavOwnedReindex.Examples.final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavOwnedReindex.Examples.final

/-- info: 'Minerva.Verification.VavOwnedReindex.Examples.second_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavOwnedReindex.Examples.second_return

/-- info: 'Minerva.Verification.VavOwnedReindex.Examples.chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavOwnedReindex.Examples.chain

/-- info: 'Minerva.Verification.VavOwnedReindex.Examples.source_arity_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavOwnedReindex.Examples.source_arity_refused

/-- info: 'Minerva.Verification.VavOwnedReindex.Examples.target_arity_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavOwnedReindex.Examples.target_arity_refused

/-- info: 'Minerva.Verification.VavOwnedReindex.Examples.unused_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavOwnedReindex.Examples.unused_source

/-- info: 'Minerva.Verification.VavOwnedReindex.Examples.unused_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavOwnedReindex.Examples.unused_program

/-- info: 'Minerva.Verification.VavOwnedReindex.Examples.unused_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavOwnedReindex.Examples.unused_input

/-- info: 'Minerva.Verification.VavOwnedReindex.Examples.bad_unused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavOwnedReindex.Examples.bad_unused

/-- info: 'Minerva.Verification.VavOwnedReindex.Examples.unused_no_accept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavOwnedReindex.Examples.unused_no_accept

/-- info: 'Minerva.Verification.VavOwnedReindex.Examples.unused_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VavOwnedReindex.Examples.unused_refused
