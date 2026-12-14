/- Contract-relative proofs for the extracted Epoch latch policy. -/
import Epoch.Funs

open Aeneas Aeneas.Std Result ControlFlow Error
open minerva

namespace Epoch

abbrev Address := minerva.metis.epoch.gate.EpochAddress
abbrev Adopted := minerva.metis.epoch.record.Adopted
abbrev Mismatch := minerva.metis.epoch.gate.EpochAdoptionMismatch
abbrev NonzeroWord :=
  core.num.nonzero.NonZero Std.U64 core.num.niche_types.NonZeroU64Inner
abbrev Event (T : Type) := minerva.metis.event.Event T Address
abbrev Ideal (T : Type) := minerva.metis.ideal.Ideal T
  minerva.metis.epoch.gate.EpochGate Address (Option Address)

/-- Equality of the durable coordinates observed by the gate. -/
def sameAddress (left right : Address) : Bool :=
  decide (left.generation.val.val = right.generation.val.val) &&
  decide (left.declaration.station = right.declaration.station) &&
  decide (left.declaration.counter.val.val = right.declaration.counter.val.val)

/-- Coordinate equality is exactly structural address equality. -/
theorem sameAddress_eq_true_iff (left right : Address) :
    sameAddress left right = true ↔ left = right := by
  constructor
  · intro h
    simp [sameAddress] at h
    rcases h with ⟨generation, station, counter⟩
    cases left with
    | mk leftGeneration leftDeclaration =>
      cases right with
      | mk rightGeneration rightDeclaration =>
        simp only at generation station counter
        congr
        · apply Subtype.ext
          exact UScalar.eq_of_val_eq generation
        · cases leftDeclaration with
          | mk leftStation leftCounter =>
            cases rightDeclaration with
            | mk rightStation rightCounter =>
              simp only at station counter
              congr
              apply Subtype.ext
              exact UScalar.eq_of_val_eq counter
  · rintro rfl
    simp [sameAddress]

/-- info: 'Epoch.sameAddress_eq_true_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms Epoch.sameAddress_eq_true_iff

@[simp] private theorem new_eq (word : Std.U64) :
    core.num.nonzero.NonZero.new
      U64.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroU64Inner word =
      ok (if h : word.val = 0 then (none : Option NonzeroWord)
          else some ⟨word, h⟩) := rfl

/-- The durable address door rejects each zero coordinate at its owning
    boundary and otherwise preserves all caller-supplied coordinates. -/
theorem address_parts_policy (generation : Std.U64) (station : Std.U32)
    (counter : Std.U64) :
    minerva.metis.epoch.gate.epoch_address_parts_extraction_root
      generation station counter =
      if hg : generation.val = 0 then
        ok (core.result.Result.Err
          minerva.metis.epoch.gate.InvalidEpochAddress.ZeroGeneration)
      else if hc : counter.val = 0 then
        ok (core.result.Result.Err
          (minerva.metis.epoch.gate.InvalidEpochAddress.ZeroDeclarationCounter
            station))
      else
        ok (core.result.Result.Ok
          ({ generation := ⟨generation, hg⟩,
             declaration := { station, counter := ⟨counter, hc⟩ } } : Address)) := by
  unfold minerva.metis.epoch.gate.epoch_address_parts_extraction_root
    minerva.metis.epoch.gate.EpochAddress.try_from_parts
    minerva.metis.dot.Dot.from_parts
  by_cases hg : generation.val = 0 <;>
    by_cases hc : counter.val = 0 <;>
      simp [hg, hc]

/-- info: 'Epoch.address_parts_policy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Epoch.address_parts_policy

/-- A fresh registry derives its sole key from the declaration and pairs the
    supplied adoption round with that exact value. -/
theorem candidate_registry_singleton
    (declaration : minerva.metis.epoch.record.Declaration)
    (adoptions : minerva.metis.epoch.state.Round) :
    minerva.metis.epoch.state.candidate_registry_extraction_root
      declaration adoptions =
      ok { by_address := { entries := [
        (declaration.address, { declaration, adoptions })] } } := by
  rfl

/-- info: 'Epoch.candidate_registry_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Epoch.candidate_registry_singleton

/-- Every registry write derives the key from the stored declaration and
    moves its adoption round into the same candidate entry. -/
theorem candidate_insert_policy
    (candidates : minerva.metis.epoch.state.Candidates)
    (declaration : minerva.metis.epoch.record.Declaration)
    (adoptions : minerva.metis.epoch.state.Round) :
    minerva.metis.epoch.state.Candidates.insert
      candidates declaration adoptions = (do
        let (_, byAddress) ← alloc.collections.btree.map.BTreeMap.insert
          core.core.clone.CloneGlobal
          minerva.metis.epoch.gate.EpochAddress.Insts.CoreCmpOrd
          candidates.by_address declaration.address
          ({ declaration, adoptions } : minerva.metis.epoch.state.CandidateState)
        ok { by_address := byAddress }) := by
  rfl

/-- info: 'Epoch.candidate_insert_policy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Epoch.candidate_insert_policy

/-- A newly fixed winner can only come from a complete confirmation join
    covered by a witnessed watermark and selected by the fixed winner loop. -/
theorem fresh_latch_provenance
    (window latched : minerva.metis.epoch.state.Window)
    (stability : minerva.metis.stability.Stability)
    (profile : minerva.metis.epoch.profile.EpochProfile)
    (carried : minerva.metis.version_vector.VersionVector)
    (winner : minerva.metis.epoch.state.LatchedWinner)
    (fresh : window.fixed = none)
    (latch : minerva.metis.epoch.run.Epochs.latch_winner
      window stability profile carried = ok latched)
    (fixed : latched.fixed = some winner) :
    ∃ join watermark,
      minerva.metis.epoch.state.Round.join_when_complete
        window.confirmations stability profile window.substitution carried =
          ok (some join) ∧
      minerva.metis.stability.Stability.watermark_cut stability =
        ok (some watermark) ∧
      minerva.metis.version_vector.lattice.VersionVector.is_at_most
        join watermark = ok true ∧
      minerva.metis.epoch.state.Candidates.winner window.candidates =
        ok (some winner) := by
  unfold minerva.metis.epoch.run.Epochs.latch_winner at latch
  simp [fresh] at latch
  generalize joinResultEq :
      minerva.metis.epoch.state.Round.join_when_complete
        window.confirmations stability profile window.substitution carried =
          joinResult at latch
  cases joinResult with
  | fail error => simp at latch
  | div => simp at latch
  | ok report =>
      cases report with
      | none =>
          simp at latch
          subst latched
          simp [fresh] at fixed
      | some join =>
          simp at latch
          generalize watermarkResultEq :
              minerva.metis.stability.Stability.watermark_cut stability =
                watermarkResult at latch
          cases watermarkResult with
          | fail error => simp at latch
          | div => simp at latch
          | ok report =>
              cases report with
              | none =>
                  simp at latch
                  subst latched
                  simp [fresh] at fixed
              | some watermark =>
                  simp [minerva.metis.attest.views.Cut.as_vector] at latch
                  generalize coveredEq :
                      minerva.metis.version_vector.lattice.VersionVector.is_at_most
                        join watermark = covered at latch
                  cases covered with
                  | fail error => simp at latch
                  | div => simp at latch
                  | ok covered =>
                      cases covered with
                      | false =>
                          simp at latch
                          subst latched
                          simp [fresh] at fixed
                      | true =>
                          simp at latch
                          generalize winnerEq :
                              minerva.metis.epoch.state.Candidates.winner
                                window.candidates = selected at latch
                          cases selected with
                          | fail error => simp at latch
                          | div => simp at latch
                          | ok selected =>
                              cases selected with
                              | none =>
                                  simp at latch
                                  subst latched
                                  simp at fixed
                              | some selected =>
                                  simp at latch
                                  subst latched
                                  simp only at fixed
                                  cases fixed
                                  exact ⟨join, watermark, rfl, rfl,
                                    coveredEq, rfl⟩

/-- info: 'Epoch.fresh_latch_provenance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Epoch.fresh_latch_provenance

/-- Membership acts require the same local assent used by public adoption. -/
def assentAccepted (arrival : Option minerva.metis.epoch.arrival.ArrivalRound)
    (station : Std.U32) (candidate : minerva.metis.epoch.record.Declaration) :
    Prop :=
  match candidate.membership with
  | none => True
  | some (minerva.metis.epoch.eviction.DeclaredMembership.Admission
      admission commitment) =>
      core.option.Option.is_some_and
        minerva.metis.epoch.run.Epochs.adopt_inner.closure.Insts.CoreOpsFunctionFnOnceTupleSharedArrivalRoundBool
        arrival (station, admission, commitment) = ok true
  | some (minerva.metis.epoch.eviction.DeclaredMembership.Eviction _) => False

/-- Exact success evidence retained by the source-derived public adoption
    path: declaration-bearing latch, admission assent, registry fold, and
    adopted state. -/
def successfulMint
    (before : minerva.metis.epoch.state.Epochs) (station : Std.U32)
    (ownCounter : Std.U64) (stability : minerva.metis.stability.Stability)
    (adopted : Adopted) (after : minerva.metis.epoch.state.Epochs) : Prop :=
  ∃ window carried latched winner winnerAddress candidate own candidates,
    before.profile = minerva.metis.epoch.state.ProfileState.CrashOnly ∧
    before.window = some window ∧
    minerva.metis.version_vector.VersionVector.new = ok carried ∧
    minerva.metis.epoch.run.Epochs.latch_winner window stability
      minerva.metis.epoch.profile.EpochProfile.CrashOnly carried = ok latched ∧
    latched.fixed = some winner ∧
    minerva.metis.epoch.state.LatchedWinner.declaration winner = ok candidate ∧
    minerva.metis.epoch.record.Declaration.Insts.CoreCloneClone.clone candidate =
      ok adopted.declaration ∧
    minerva.metis.epoch.state.LatchedWinner.address winner = ok winnerAddress ∧
    assentAccepted before.arrival station adopted.declaration ∧
    minerva.metis.epoch.run.Epochs.adoption_report station ownCounter =
      ok own ∧
    minerva.metis.epoch.state.Candidates.fold_adoption latched.candidates
      winnerAddress station own = ok (some (core.result.Result.Ok ()), candidates) ∧
    after = { before with window := some {
      latched with candidates := candidates, adopted := true } }

/-- Every successful extraction result carries the complete evidence chain
    from the real public `Epochs::adopt` implementation. -/
theorem successful_mint_provenance
    (before : minerva.metis.epoch.state.Epochs) (station : Std.U32)
    (ownCounter : Std.U64) (stability : minerva.metis.stability.Stability)
    (adopted : Adopted) (after : minerva.metis.epoch.state.Epochs)
    (success : minerva.metis.epoch.state.epoch_adopt_extraction_root
      before station ownCounter stability =
      ok (core.result.Result.Ok adopted, after)) :
    successfulMint before station ownCounter stability adopted after := by
  unfold minerva.metis.epoch.state.epoch_adopt_extraction_root
    minerva.metis.epoch.run.Epochs.adopt at success
  unfold successfulMint
  cases profileEq : before.profile with
  | Recorded candidates =>
      simp [minerva.metis.epoch.run.Epochs.require_profile,
        minerva.metis.epoch.state.ProfileState.kind, profileEq,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from]
        at success
  | CrashOnly =>
    simp [minerva.metis.epoch.run.Epochs.require_profile,
      minerva.metis.epoch.state.ProfileState.kind, profileEq,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
      at success
    unfold minerva.metis.epoch.run.Epochs.adopt_inner at success
    simp [profileEq, minerva.metis.epoch.state.ProfileState.kind] at success
    generalize carriedEq :
        minerva.metis.version_vector.VersionVector.new =
          carriedResult at success
    cases carriedResult with
    | fail error => simp at success
    | div => simp at success
    | ok carried =>
      simp at success
      cases windowEq : before.window with
      | none => simp [windowEq] at success
      | some window =>
        simp [windowEq] at success
        generalize latchEq :
            minerva.metis.epoch.run.Epochs.latch_winner window stability
              minerva.metis.epoch.profile.EpochProfile.CrashOnly carried =
                latchResult at success
        cases latchResult with
        | fail error => simp at success
        | div => simp at success
        | ok latched =>
          simp at success
          cases fixedEq : latched.fixed with
          | none => simp [fixedEq] at success
          | some winner =>
            simp [fixedEq] at success
            generalize declarationEq :
                minerva.metis.epoch.state.LatchedWinner.declaration winner =
                  declarationResult at success
            cases declarationResult with
            | fail error => simp at success
            | div => simp at success
            | ok candidate =>
              simp at success
              generalize cloneEq :
                  minerva.metis.epoch.record.Declaration.Insts.CoreCloneClone.clone
                    candidate = cloneResult at success
              cases cloneResult with
              | fail error => simp at success
              | div => simp at success
              | ok candidate1 =>
                simp at success
                generalize addressEq :
                    minerva.metis.epoch.state.LatchedWinner.address winner =
                      addressResult at success
                cases addressResult with
                | fail error => simp at success
                | div => simp at success
                | ok winnerAddress =>
                  simp at success
                  cases membershipEq : candidate1.membership with
                  | none =>
                    simp [membershipEq] at success
                    have assent : assentAccepted before.arrival station candidate1 := by
                      simp [assentAccepted, membershipEq]
                    generalize ownEq :
                        minerva.metis.epoch.run.Epochs.adoption_report
                          station ownCounter = ownResult at success
                    cases ownResult with
                    | fail error => simp at success
                    | div => simp at success
                    | ok own =>
                      simp at success
                      generalize foldEq :
                          minerva.metis.epoch.state.Candidates.fold_adoption
                            latched.candidates winnerAddress station own =
                              foldResult at success
                      cases foldResult with
                      | fail error => simp at success
                      | div => simp at success
                      | ok foldResult =>
                        rcases foldResult with ⟨folded, candidates⟩
                        cases folded with
                        | none => simp at success
                        | some folded =>
                          cases folded with
                          | Err error =>
                            simp [minerva.metis.dot.RawDot.new] at success
                          | Ok value =>
                            cases value
                            simp at success
                            rcases success with ⟨rfl, rfl⟩
                            exact ⟨window, carried, latched, winner,
                              winnerAddress, candidate, own, candidates, rfl,
                              rfl, rfl, latchEq, fixedEq, declarationEq,
                              cloneEq, addressEq, assent, rfl, foldEq,
                              by simp [fixedEq]⟩
                  | some membership =>
                    cases membership with
                    | Eviction required =>
                      simp [membershipEq] at success
                    | Admission admission commitment =>
                      simp [membershipEq, core.option.Option.as_ref] at success
                      generalize assentEq :
                          core.option.Option.is_some_and
                            minerva.metis.epoch.run.Epochs.adopt_inner.closure.Insts.CoreOpsFunctionFnOnceTupleSharedArrivalRoundBool
                            before.arrival (station, admission, commitment) =
                              assentResult at success
                      cases assentResult with
                      | fail error => simp at success
                      | div => simp at success
                      | ok assented =>
                        cases assented with
                        | false => simp at success
                        | true =>
                          simp at success
                          have assent : assentAccepted
                              before.arrival station candidate1 := by
                            simpa [assentAccepted, membershipEq] using assentEq
                          generalize ownEq :
                              minerva.metis.epoch.run.Epochs.adoption_report
                                station ownCounter = ownResult at success
                          cases ownResult with
                          | fail error => simp at success
                          | div => simp at success
                          | ok own =>
                            simp at success
                            generalize foldEq :
                                minerva.metis.epoch.state.Candidates.fold_adoption
                                  latched.candidates winnerAddress station own =
                                    foldResult at success
                            cases foldResult with
                            | fail error => simp at success
                            | div => simp at success
                            | ok foldResult =>
                              rcases foldResult with ⟨folded, candidates⟩
                              cases folded with
                              | none => simp at success
                              | some folded =>
                                cases folded with
                                | Err error =>
                                  simp [minerva.metis.dot.RawDot.new] at success
                                | Ok value =>
                                  cases value
                                  simp at success
                                  rcases success with ⟨rfl, rfl⟩
                                  exact ⟨window, carried, latched, winner,
                                    winnerAddress, candidate, own, candidates,
                                    rfl, rfl, rfl, latchEq, fixedEq,
                                    declarationEq, cloneEq, addressEq, assent,
                                    rfl, foldEq, by simp [fixedEq]⟩

/-- info: 'Epoch.successful_mint_provenance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Epoch.successful_mint_provenance

private theorem address_eq (left right : Address) :
    minerva.metis.epoch.gate.EpochAddress.Insts.CoreCmpPartialEqEpochAddress.eq
      left right = ok (sameAddress left right) := by
  simp [minerva.metis.epoch.gate.EpochAddress.Insts.CoreCmpPartialEqEpochAddress.eq,
    minerva.metis.dot.Dot.Insts.CoreCmpPartialEqDot.eq, sameAddress,
    core.num.nonzero.NonZero.Insts.CoreCmpPartialEqNonZero.eq,
    MinervaExtract.NonZeroModel.beq]
  by_cases generation : left.generation.val.val = right.generation.val.val <;>
    by_cases station : left.declaration.station = right.declaration.station <;>
      simp [generation, station]

/-- The retained vector is the source-ordered subsequence for one address. -/
def retained {T : Type} (address : Address)
    (pending : alloc.vec.Vec (Event T)) : alloc.vec.Vec (Event T) :=
  ⟨pending.val.filter (fun event => sameAddress address event.deps),
    (List.length_filter_le _ _).trans pending.property⟩

private theorem retainList_eq {T : Type} (address : Address)
    (events : List (Event T)) :
    MinervaExtract.retainList
      (minerva.metis.ideal.Ideal.advance_progress.closure.Insts.CoreOpsFunctionFnMutTupleSharedEventBool
        T
        minerva.metis.epoch.gate.EpochGate.Insts.MinervaMetisGateGateEpochAddressOptionEpochAddress)
      events (some address) =
      ok ⟨events.filter (fun event => sameAddress address event.deps),
        List.length_filter_le _ _⟩ := by
  induction events with
  | nil => rfl
  | cons event tail ih =>
    have shift : (1#u128 <<< 32#i32) = ok 4294967296#u128 := by
      rfl
    have subtract : (4294967296#u128 - 1#u128) = ok 4294967295#u128 := by
      rfl
    simp only [MinervaExtract.retainList]
    simp [minerva.metis.ideal.Ideal.advance_progress.closure.Insts.CoreOpsFunctionFnMutTupleSharedEventBool,
      minerva.metis.ideal.Ideal.advance_progress.closure.Insts.CoreOpsFunctionFnOnceTupleSharedEventBool,
      minerva.metis.ideal.Ideal.advance_progress.closure.Insts.CoreOpsFunctionFnMutTupleSharedEventBool.call_mut,
      minerva.metis.epoch.gate.EpochGate.Insts.MinervaMetisGateGateEpochAddressOptionEpochAddress.stale,
      minerva.kairos.stamp.Kairos.station_id, shift, subtract, lift, address_eq, ih,
      core.cmp.PartialEq.ne.default]
    cases h : sameAddress address event.deps <;> simp [h]

private theorem vec_retain_eq {T : Type} (address : Address)
    (pending : alloc.vec.Vec (Event T)) :
    alloc.vec.Vec.retain Global
      (minerva.metis.ideal.Ideal.advance_progress.closure.Insts.CoreOpsFunctionFnMutTupleSharedEventBool
        T
        minerva.metis.epoch.gate.EpochGate.Insts.MinervaMetisGateGateEpochAddressOptionEpochAddress)
      pending (some address) = ok (retained address pending) := by
  simp [alloc.vec.Vec.retain, retainList_eq, retained]

/-- Successful public adoption latches and keeps exactly the winner subsequence;
    mismatch refusal leaves the complete buffer unchanged. -/
theorem adoption_prunes {T : Type} (ideal : Ideal T) (adopted : Adopted) :
    minerva.metis.epoch.gate.epoch_adoption_pruning_extraction_root
      ideal adopted =
      let requested := adopted.declaration.address
      match ideal.progress with
      | none => ok (core.result.Result.Ok (),
          ({ progress := some requested,
             pending := retained requested ideal.pending } : Ideal T))
      | some held =>
        if sameAddress held requested then
          ok (core.result.Result.Ok (),
            ({ progress := some held,
               pending := retained held ideal.pending } : Ideal T))
        else
          ok (core.result.Result.Err ({ adopted := held, requested } : Mismatch),
            ideal) := by
  unfold minerva.metis.epoch.gate.epoch_adoption_pruning_extraction_root
    minerva.metis.epoch.gate.IdealTEpochGateEpochAddressOptionEpochAddress.adopt_epoch
    minerva.metis.ideal.Ideal.impl.progress
    minerva.metis.epoch.gate.validate_epoch_adoption
    minerva.metis.epoch.record.Adopted.address
    minerva.metis.epoch.record.Declaration.impl.address
    minerva.metis.epoch.gate.EpochAddress.impl.declaration
    minerva.metis.dot.Dot.impl.station
    minerva.metis.ideal.Ideal.advance_progress
    core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
  cases progress : ideal.progress with
  | none => simp [vec_retain_eq,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      minerva.metis.epoch.gate.EpochGate.Insts.MinervaMetisGateGateEpochAddressOptionEpochAddress.advance]
  | some held =>
    cases h : sameAddress held adopted.declaration.address <;>
      simp [h, address_eq, vec_retain_eq,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        minerva.metis.epoch.gate.EpochGate.Insts.MinervaMetisGateGateEpochAddressOptionEpochAddress.advance]

/-- info: 'Epoch.adoption_prunes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Epoch.adoption_prunes

/-- The source-selected contact is a one-way latch. Bottom accepts the opaque
    adoption witness, an equal latch is idempotent, and a different latch is
    refused without changing progress. The resulting stable regions partition
    dependencies by exact durable-address equality. -/
theorem latch_policy (progress : Option Address) (adopted : Adopted)
    (dep : Address) :
    minerva.metis.epoch.gate.epoch_latch_policy_extraction_root
      progress adopted dep =
      let requested := adopted.declaration.address
      match progress with
      | none => ok (core.result.Result.Ok (), some requested,
          sameAddress requested dep, !sameAddress requested dep)
      | some held =>
        if sameAddress held requested then
          ok (core.result.Result.Ok (), some held,
            sameAddress held dep, !sameAddress held dep)
        else
          ok (core.result.Result.Err ({ adopted := held, requested } : Mismatch),
            some held, sameAddress held dep, !sameAddress held dep) := by
  unfold minerva.metis.epoch.gate.epoch_latch_policy_extraction_root
    minerva.metis.epoch.gate.validate_epoch_adoption
    minerva.metis.epoch.record.Adopted.address
    minerva.metis.epoch.record.Declaration.impl.address
    minerva.metis.epoch.gate.EpochAddress.impl.declaration
    minerva.metis.dot.Dot.impl.station
    minerva.metis.epoch.gate.EpochGate.Insts.MinervaMetisGateGateEpochAddressOptionEpochAddress.advance
    minerva.metis.epoch.gate.EpochGate.Insts.MinervaMetisGateGateEpochAddressOptionEpochAddress.deliverable
    minerva.metis.epoch.gate.EpochGate.Insts.MinervaMetisGateGateEpochAddressOptionEpochAddress.stale
    core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
  cases progress with
  | none => simp [address_eq, core.cmp.PartialEq.ne.default]
  | some held =>
    cases h : sameAddress held adopted.declaration.address <;>
      simp [h, address_eq, core.cmp.PartialEq.ne.default]

/-- info: 'Epoch.latch_policy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Epoch.latch_policy

end Epoch
