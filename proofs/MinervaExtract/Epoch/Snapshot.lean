/- Structural snapshot rehydration over the generated Epoch model. -/
import Epoch.Registry

open Aeneas Aeneas.Std Result ControlFlow Error
open minerva

namespace Epoch.Snapshot

abbrev SnapshotState := minerva.metis.epoch.snapshot.state.SnapshotState
abbrev Epochs := minerva.metis.epoch.state.Epochs
abbrev Window := minerva.metis.epoch.state.Window

/-- The candidate component established by snapshot decoding and preserved by
    rehydration. -/
def WindowRegistryValid (window : Window) : Prop :=
  Epoch.Registry.Valid window.candidates

/-- Every open window carried by a snapshot has a valid candidate registry. -/
def StateRegistryValid (state : SnapshotState) : Prop :=
  ∀ window, state.window = some window → WindowRegistryValid window

/-- Every open window installed in a live machine has a valid registry. -/
def EpochRegistryValid (epochs : Epochs) : Prop :=
  ∀ window, epochs.window = some window → WindowRegistryValid window

/-- Snapshot installation preserves both membership components exactly. -/
def MembershipPreserved (state : SnapshotState) (epochs : Epochs) : Prop :=
  epochs.roster = state.roster ∧ epochs.family = state.family

/-- The exact generated roster comparison used by the rehydration gate. -/
def RosterCompatible
    (snapshot : minerva.metis.epoch.snapshot.EpochLedgerSnapshot)
    (roster : alloc.collections.btree.set.BTreeSet Std.U32 Global) : Prop :=
  core.cmp.impls.PartialEqShared.ne
      (alloc.collections.btree.set.BTreeSet.Insts.CoreCmpPartialEqBTreeSet
        core.cmp.PartialEqU32 core.core.clone.CloneGlobal)
      roster snapshot.state.roster = ok false

/-- The configured nonzero horizon widens to the persisted `u64` value. -/
def HorizonCompatible
    (snapshot : minerva.metis.epoch.snapshot.EpochLedgerSnapshot)
    (horizon : core.num.nonzero.NonZero Std.Usize
      core.num.niche_types.NonZeroUsizeInner) : Prop :=
  ∃ configured,
    (do
      let value ← core.num.nonzero.NonZero.get
        Usize.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroUsizeInner horizon
      let converted ←
        U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from value
      core.result.Result.unwrap_or converted core.num.U64.MAX) = ok configured ∧
    configured = snapshot.state.horizon

def Compatible
    (snapshot : minerva.metis.epoch.snapshot.EpochLedgerSnapshot)
    (roster : alloc.collections.btree.set.BTreeSet Std.U32 Global)
    (horizon : core.num.nonzero.NonZero Std.Usize
      core.num.niche_types.NonZeroUsizeInner) : Prop :=
  RosterCompatible snapshot roster ∧ HorizonCompatible snapshot horizon

/-- Typed decoder assembly preserves its exact active family and candidate
    key/declaration agreement. -/
theorem snapshot_assembly_registry
    (candidates : minerva.metis.epoch.state.Candidates)
    (protocol : alloc.collections.btree.set.BTreeSet minerva.metis.dot.Dot Global)
    (confirmations : minerva.metis.epoch.state.Round)
    (fixed : Option minerva.metis.epoch.state.LatchedWinner)
    (adopted : Bool)
    (generation : core.num.nonzero.NonZero Std.U64
      core.num.niche_types.NonZeroU64Inner)
    (roster : alloc.collections.btree.set.BTreeSet Std.U32 Global)
    (family : alloc.collections.btree.set.BTreeSet Std.U32 Global)
    (horizon : Std.U64)
    (lineage : alloc.vec.Vec minerva.metis.epoch.record.SealedEpoch)
    (arrival : Option minerva.metis.epoch.arrival.ArrivalRound)
    (snapshot : minerva.metis.epoch.snapshot.EpochLedgerSnapshot)
    (valid : Epoch.Registry.Valid candidates)
    (assembled :
      minerva.metis.epoch.snapshot.decode.snapshot_assembly_extraction_root
        candidates protocol confirmations fixed adopted generation roster family
        horizon lineage arrival = ok snapshot) :
    snapshot.state.family = family ∧ StateRegistryValid snapshot.state := by
  unfold minerva.metis.epoch.snapshot.decode.snapshot_assembly_extraction_root at assembled
  unfold minerva.metis.epoch.snapshot.decode.assemble_window at assembled
  unfold minerva.metis.epoch.snapshot.decode.assemble_snapshot at assembled
  simp at assembled
  subst snapshot
  constructor
  · rfl
  · intro window windowEq
    simp at windowEq
    subst window
    exact valid

/-- info: 'Epoch.Snapshot.snapshot_assembly_registry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Epoch.Snapshot.snapshot_assembly_registry

private theorem candidates_clone_exact
    (candidates : minerva.metis.epoch.state.Candidates) :
    minerva.metis.epoch.state.Candidates.Insts.CoreCloneClone.clone
      candidates = ok candidates := by
  rfl

private theorem window_clone_registry
    (before after : Window)
    (valid : WindowRegistryValid before)
    (cloned : minerva.metis.epoch.state.Window.Insts.CoreCloneClone.clone
      before = ok after) :
    WindowRegistryValid after := by
  unfold minerva.metis.epoch.state.Window.Insts.CoreCloneClone.clone at cloned
  simp only [candidates_clone_exact,
    alloc.collections.btree.set.BTreeSet.Insts.CoreCloneClone.clone,
    minerva.metis.epoch.state.Round.Insts.CoreCloneClone.clone,
    alloc.collections.btree.map.BTreeMap.Insts.CoreCloneClone.clone,
    bind_tc_ok] at cloned
  generalize substitutionCloneEq :
      core.option.Option.Insts.CoreCloneClone.clone
        minerva.metis.epoch.eviction.RecordedEviction.Insts.CoreCloneClone
          before.substitution = substitutionResult at cloned
  cases substitutionResult with
  | fail error => simp at cloned
  | div => simp at cloned
  | ok substitution =>
    generalize fixedCloneEq :
        core.option.Option.Insts.CoreCloneClone.clone
          minerva.metis.epoch.state.LatchedWinner.Insts.CoreCloneClone
            before.fixed = fixedResult at cloned
    cases fixedResult with
    | fail error => simp at cloned
    | div => simp at cloned
    | ok fixed =>
      simp [lift] at cloned
      rcases cloned with rfl
      exact valid

/-- Direct snapshot installation preserves membership and the candidate
    registry. -/
theorem to_epochs_registry
    (state : SnapshotState)
    (horizon : core.num.nonzero.NonZero Std.Usize
      core.num.niche_types.NonZeroUsizeInner)
    (profile : minerva.metis.epoch.state.ProfileState)
    (epochs : Epochs)
    (valid : StateRegistryValid state)
    (installed : minerva.metis.epoch.snapshot.state.SnapshotState.to_epochs
      state horizon profile = ok epochs) :
    MembershipPreserved state epochs ∧ EpochRegistryValid epochs := by
  unfold minerva.metis.epoch.snapshot.state.SnapshotState.to_epochs at installed
  generalize profileKindEq :
      minerva.metis.epoch.state.ProfileState.kind profile =
        configuredProfile at installed
  cases configuredProfile with
  | fail error => simp at installed
  | div => simp at installed
  | ok configuredProfile =>
    simp only [bind_tc_ok] at installed
    generalize profileMatchEq :
        minerva.metis.epoch.profile.EpochProfile.Insts.CoreCmpPartialEqEpochProfile.eq
          state.profile configuredProfile = profileMatches at installed
    cases profileMatches with
    | fail error => simp at installed
    | div => simp at installed
    | ok profileMatches =>
      cases profileMatches with
      | false => simp at installed
      | true =>
        simp only [
          alloc.collections.btree.set.BTreeSet.Insts.CoreCloneClone.clone,
          bind_tc_ok] at installed
        generalize windowCloneEq :
            core.option.Option.Insts.CoreCloneClone.clone
              minerva.metis.epoch.state.Window.Insts.CoreCloneClone state.window =
                clonedWindow at installed
        cases clonedWindow with
        | fail error => simp at installed
        | div => simp at installed
        | ok clonedWindow =>
          generalize lineageCloneEq :
              alloc.vec.CloneVec.clone
                minerva.metis.epoch.record.SealedEpoch.Insts.CoreCloneClone
              state.lineage = clonedLineage at installed
          cases clonedLineage with
          | fail error => simp at installed
          | div => simp at installed
          | ok clonedLineage =>
            simp only [
              alloc.collections.vec_deque.VecDeque.Insts.CoreConvertFromVec.from,
              bind_tc_ok] at installed
            generalize arrivalCloneEq :
                core.option.Option.Insts.CoreCloneClone.clone
                  minerva.metis.epoch.arrival.ArrivalRound.Insts.CoreCloneClone
                    state.arrival = clonedArrival at installed
            cases clonedArrival with
            | fail error => simp at installed
            | div => simp at installed
            | ok arrival =>
              generalize departureCloneEq :
                  core.option.Option.Insts.CoreCloneClone.clone
                    minerva.metis.stability.departure.Departure.Insts.CoreCloneClone
                      state.departure = clonedDeparture at installed
              cases clonedDeparture with
              | fail error => simp at installed
              | div => simp at installed
              | ok departure =>
                simp at installed
                subst epochs
                constructor
                · exact ⟨rfl, rfl⟩
                · intro window windowEq
                  simp only at windowEq
                  subst clonedWindow
                  cases sourceEq : state.window with
                  | none =>
                      simp [sourceEq,
                        core.option.Option.Insts.CoreCloneClone.clone] at windowCloneEq
                  | some source =>
                      simp [sourceEq,
                        core.option.Option.Insts.CoreCloneClone.clone] at windowCloneEq
                      generalize sourceCloneEq :
                          minerva.metis.epoch.state.Window.Insts.CoreCloneClone.clone
                            source = sourceResult at windowCloneEq
                      cases sourceResult with
                      | fail error => simp at windowCloneEq
                      | div => simp at windowCloneEq
                      | ok cloned =>
                          simp at windowCloneEq
                          subst cloned
                          exact window_clone_registry source window
                            (valid source sourceEq) sourceCloneEq

/-- info: 'Epoch.Snapshot.to_epochs_registry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Epoch.Snapshot.to_epochs_registry

/-- A successful generated rehydration both passed the exact configuration
    gate and preserved snapshot membership and the candidate registry. -/
theorem rehydrate_checked_sound
    (snapshot : minerva.metis.epoch.snapshot.EpochLedgerSnapshot)
    (roster : alloc.collections.btree.set.BTreeSet Std.U32 Global)
    (horizon : core.num.nonzero.NonZero Std.Usize
      core.num.niche_types.NonZeroUsizeInner)
    (profile : minerva.metis.epoch.state.ProfileState)
    (epochs : Epochs)
    (valid : StateRegistryValid snapshot.state)
    (restored : minerva.metis.epoch.snapshot.Epochs.rehydrate_checked
      snapshot roster horizon profile = ok (core.result.Result.Ok epochs)) :
    Compatible snapshot roster horizon ∧
      MembershipPreserved snapshot.state epochs ∧ EpochRegistryValid epochs := by
  unfold minerva.metis.epoch.snapshot.Epochs.rehydrate_checked at restored
  unfold minerva.metis.epoch.snapshot.Epochs.validate_rehydrate_configuration at restored
  generalize rosterEq :
      core.cmp.impls.PartialEqShared.ne
        (alloc.collections.btree.set.BTreeSet.Insts.CoreCmpPartialEqBTreeSet
          core.cmp.PartialEqU32 core.core.clone.CloneGlobal)
        roster snapshot.state.roster = rosterResult at restored
  cases rosterResult with
  | fail error => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at restored
  | div => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at restored
  | ok differs =>
      cases differs with
      | true => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at restored
      | false =>
          generalize getEq : core.num.nonzero.NonZero.get
              Usize.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroUsizeInner
                horizon = valueResult at restored
          cases valueResult with
          | fail error => simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at restored
          | div => simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at restored
          | ok value =>
              generalize conversionEq :
                  U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from
                    value = conversionResult at restored
              cases conversionResult with
              | fail error => simp [conversionEq,
                  core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at restored
              | div => simp [conversionEq,
                  core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at restored
              | ok conversion =>
                  simp only [conversionEq, bind_tc_ok] at restored
                  generalize configuredEq :
                      core.result.Result.unwrap_or conversion core.num.U64.MAX =
                        configuredResult at restored
                  cases configuredResult with
                  | fail error => simp [core.result.Result.Insts.CoreOpsTry.branch,
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at restored
                  | div => simp [core.result.Result.Insts.CoreOpsTry.branch,
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at restored
                  | ok configured =>
                    simp only [bind_tc_ok] at restored
                    by_cases horizonValueEq :
                        configured.val = snapshot.state.horizon.val
                    · have horizonEq : configured = snapshot.state.horizon :=
                        UScalar.eq_of_val_eq horizonValueEq
                      simp [horizonValueEq,
                        core.result.Result.Insts.CoreOpsTry.branch,
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at restored
                      generalize installEq :
                          minerva.metis.epoch.snapshot.state.SnapshotState.to_epochs
                            snapshot.state horizon profile = installResult at restored
                      cases installResult with
                      | fail error => cases profile <;> simp at restored
                      | div => cases profile <;> simp at restored
                      | ok installed =>
                          have configuredComputation : (do
                              let value ← core.num.nonzero.NonZero.get
                                Usize.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroUsizeInner
                                  horizon
                              let converted ←
                                U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from
                                  value
                              core.result.Result.unwrap_or converted
                                core.num.U64.MAX) = ok configured := by
                            simp [getEq, conversionEq, configuredEq]
                          have compatible : Compatible snapshot roster horizon :=
                            ⟨rosterEq, ⟨configured, configuredComputation,
                              horizonEq⟩⟩
                          have installedProperties :=
                            to_epochs_registry snapshot.state horizon profile installed
                              valid installEq
                          cases profile with
                          | CrashOnly =>
                              simp at restored
                              subst epochs
                              exact ⟨compatible, installedProperties⟩
                          | Recorded departure =>
                              cases windowEq : installed.window with
                              | none =>
                                  simp [windowEq] at restored
                                  subst epochs
                                  exact ⟨compatible, installedProperties⟩
                              | some window =>
                                  simp [windowEq] at restored
                                  subst epochs
                                  rcases installedProperties with
                                    ⟨membership, registry⟩
                                  refine ⟨compatible, ?_, ?_⟩
                                  · simpa [MembershipPreserved] using membership
                                  · intro restoredWindow restoredWindowEq
                                    simp at restoredWindowEq
                                    subst restoredWindow
                                    have windowValid := registry window windowEq
                                    simpa [WindowRegistryValid] using windowValid
                    · simp [horizonValueEq,
                        core.result.Result.Insts.CoreOpsTry.branch,
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at restored

/-- info: 'Epoch.Snapshot.rehydrate_checked_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Epoch.Snapshot.rehydrate_checked_sound

end Epoch.Snapshot
