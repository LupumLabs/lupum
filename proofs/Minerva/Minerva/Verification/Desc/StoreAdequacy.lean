import Desc.FrameSchedule

/-!
# Store adequacy on the description store

`StoreAdequacy` instantiates Ad1 to Ad3 of the store adequacy contract on the generated
description store. Each field cites a landed statement by `type_of%`, so nothing is restated. The module is
correspondence with the extracted store, so it is under `Minerva.Verification`.

- Ad1. The footprint of a context is exact: append splits it into disjoint parts, the empty
  context is the unit, and a context cannot contract a resource. One world exists, and its
  transport is the identity. A mutating step is not a world arrow.
- Private permissions. The set J is empty for `desc.Once`. The entry right is the public lease
  generation (`suspend_ok`), not a private cell. The footprint of a suspension claim is its one
  resource `(store, key)` (`onceFootprint`). This settles the audit question on private
  permissions against leases for `desc.Once`: J = ∅.
- Ad2. Each primitive gives its survivors, its frame and its ordered trace append. Every
  `Owns.*` conclusion has the form `∃ …, … = ok …`, so a command under its premises does not
  fail and does not diverge. A refusal is an `ok` reply. A refused `force` or `discard`
  returns the suspension and the store unchanged. Schedules compose and decompose
  (`exec_append_of`, `exec_append_ok`).
- Ad3. `exec` is deterministic. The observation `RunObs` is the whole result: replies, keyed
  log, final holdings and store. Nothing is forgotten.
- Ad4 (answer correctness, the bridge from execution to denotation) is owed in full. The
  one-world Kleisli unit and free-algebra laws (`KleisliRefinement.unit_kleisli`,
  `FreeTransport.kleisli_freeAlgebraMap`) are generic. They also hold for a constant-empty
  map that identifies the discriminator schedules, so they are not a bridge, not even at one
  world. The bridge waits for the Day model of `Once` (N1) and a denotation of schedules
  into it.

The discriminator writes two different constant bits through one claim and then closes it.
Both schedules are accepted, and their traces differ (`discriminator`). So a denotation that
identifies the two schedules is not adequate (`not_adequate_of_identifies`). The erasure that
keeps only the addressed claims is such a denotation (`erasure_not_adequate`). No frozen-lease
token occurs in these schedules, so a token law is not necessary to exclude the degenerate
interpretation.

Owed:
- General D9: equal denotations of a Day-model denotation give equal observations. For
  `den := FrameSchedule.exec` it is `congrArg` and carries no content.
- The H5 insufficiency half: a token subsystem beside a degenerate interpretation.
- Ad4 in full: a denotation of schedules into the Day model of `Once` and its
  correspondence with `exec`, at one world and over many worlds with signed extension.
-/

open Aeneas Aeneas.Std Result
open affectio
open Desc

namespace Minerva.Verification.Desc.StoreAdequacy

set_option linter.dupNamespace false in
/-- Ad1 to Ad3 of store adequacy on the description store, at one world with identity
transport. Ad4 is owed. The
private permission set J is empty: the entry right of `desc.Once` is the public lease
generation (`suspend_ok`). -/
structure StoreAdequacy : Prop where
  /-- Ad1: footprints split exactly along append. -/
  spatial : type_of% @Owns.append_iff
  /-- Ad1: the empty context is the unit. -/
  unit : type_of% @Owns.nil
  /-- Ad1: no contraction. -/
  noContraction : type_of% @Owns.no_duplicate
  /-- Ad1: a suspension claim has the footprint of its one resource. -/
  onceFootprint : ∀ (once : desc.Once) (state : desc.State),
    footprint [{ handle := once.handle, state }] = {resourceId once.handle}
  /-- Ad2: run. -/
  run : type_of% @Owns.run
  /-- Ad2: close. -/
  close : type_of% @Owns.close
  /-- Ad2: advance. -/
  advance : type_of% @Owns.advance
  /-- Ad2: suspend. -/
  suspend : type_of% @Owns.suspend
  /-- Ad2: force. -/
  force : type_of% @Owns.force
  /-- Ad2: discard. -/
  discard : type_of% @Owns.discard
  /-- Ad2: an entered suspension is entered once. -/
  entry : type_of% @force_once
  /-- Ad2: a discard excludes a later force. -/
  entryDiscard : type_of% @discard_excludes_force
  /-- Accepted parts compose to an accepted schedule. -/
  compose : type_of% @FrameSchedule.exec_append_of
  /-- An accepted schedule decomposes into accepted parts. -/
  decompose : type_of% @FrameSchedule.exec_append_ok

theorem onceFootprint (once : desc.Once) (state : desc.State) :
    footprint [{ handle := once.handle, state }] = {resourceId once.handle} := by
  simp [footprint]

theorem storeAdequacy : StoreAdequacy :=
  ⟨Owns.append_iff, Owns.nil, Owns.no_duplicate, onceFootprint, Owns.run, Owns.close,
    Owns.advance, Owns.suspend, Owns.force, Owns.discard, force_once, discard_excludes_force,
    FrameSchedule.exec_append_of, FrameSchedule.exec_append_ok⟩

/-- Ad3: the retained observation of a schedule is the whole deterministic result. -/
abbrev RunObs {n : ℕ} (s : FrameSchedule.Schedule n) (holdings : Fin n → FrameSchedule.Holding)
    (store : desc.Store) :=
  FrameSchedule.exec s holdings store

/-! ## Discriminator -/

/-- One claim: the handle of the first cell of the two-cell fixture. -/
def token : Fin 1 → FrameSchedule.Holding := fun _ => .handle (Frame.first 0#u64).handle

/-- Write a constant bit through the claim, then close it. -/
def emitClose (bit : Bool) : FrameSchedule.Schedule 1 :=
  [(0, .run (Frame.write bit) Frame.noArgs), (0, .close)]

/-- The write and the close are accepted, and the trace is the write then the close. -/
theorem emit_close (bit : Bool) :
    ∃ r l f after,
      FrameSchedule.exec (emitClose bit) token (Frame.pairStore 0#u64) = ok ((r, l, f), after) ∧
      after.trace.val = [.Write 0#usize bit, .Close 0#usize 1#usize] := by
  have hus : 1 < Usize.max := by scalar_tac
  have hu64 : 1 < U64.max := by scalar_tac
  obtain ⟨o, st, next, tr, -, hat, hn, htr, hrun, hown⟩ :=
    Frame.write_accepted (Frame.pair_owns 0#u64) bit Frame.noArgs rfl (by decide) (by decide)
      (by simp [Frame.first, Frame.cell]; scalar_tac) (by simp [Frame.first]; scalar_tac)
      (by simp [Frame.pairStore]; scalar_tac)
  have hlen : tr.val.length = 1 := by rw [htr]; rfl
  obtain ⟨hc, hstate, hlive⟩ := view_ok hown.invariant.shape hown.head
  rw [hstate] at hlive
  obtain ⟨n2, -, t2, ht2, hclose⟩ := close_ok hown.invariant.shape hc hlive
    (by simp only [hn, Frame.first]; simpa using hu64)
    (by show tr.val.length < _; rw [hlen]; exact hus)
  have e1 := (show FrameSchedule.step (.run (Frame.write bit) Frame.noArgs) (token 0)
      (Frame.pairStore 0#u64) = _ by
    simp only [FrameSchedule.step, token, hrun, bind_tc_ok]; rfl)
  have e2 := (show FrameSchedule.step .close
      (Function.update token 0 (FrameSchedule.Holding.ofRun (Frame.first 0#u64).handle
        (.Ok (o, some (desc.Handle.mk (Frame.pairStore 0#u64).identity
          (Frame.first 0#u64).handle.key next)))) 0)
      { Frame.pairStore 0#u64 with
        resources := (Frame.pairStore 0#u64).resources.set (Frame.first 0#u64).handle.key st,
        leases := (Frame.pairStore 0#u64).leases.set (Frame.first 0#u64).handle.key next,
        trace := tr } = _ by
    simp only [Function.update_self, FrameSchedule.Holding.ofRun, FrameSchedule.step, hclose,
      bind_tc_ok]
    rfl)
  refine ⟨_, _, _, _, FrameSchedule.exec_cons_of e1 (FrameSchedule.exec_cons_of e2 rfl), ?_⟩
  rw [ht2, htr, ← hstate]
  have hp := hat.2.2.1
  have hk := hat.1
  simp only [Frame.first, Frame.cell] at hp hk
  simp [Frame.pairStore, Frame.first, hk, hp]
  rfl

/-- Two schedules on one claim with distinct written bits are accepted with distinct
traces. -/
theorem discriminator :
    ∃ rA lA fA aA rB lB fB aB,
      FrameSchedule.exec (emitClose true) token (Frame.pairStore 0#u64) =
        ok ((rA, lA, fA), aA) ∧
      FrameSchedule.exec (emitClose false) token (Frame.pairStore 0#u64) =
        ok ((rB, lB, fB), aB) ∧
      aA.trace ≠ aB.trace := by
  obtain ⟨rA, lA, fA, aA, hA, tA⟩ := emit_close true
  obtain ⟨rB, lB, fB, aB, hB, tB⟩ := emit_close false
  refine ⟨rA, lA, fA, aA, rB, lB, fB, aB, hA, hB, fun same => ?_⟩
  have := tA.symm.trans ((congrArg Subtype.val same).trans tB)
  simp at this

/-! ## Degeneracy exclusion -/

/-- A denotation of one-claim schedules is adequate on the fixture when equal denotations give
equal executions. -/
def Adequate {D : Type} (den : FrameSchedule.Schedule 1 → D) : Prop :=
  ∀ s s', den s = den s' →
    FrameSchedule.exec s token (Frame.pairStore 0#u64) =
      FrameSchedule.exec s' token (Frame.pairStore 0#u64)

/-- A denotation that identifies the two discriminating schedules is not adequate. -/
theorem not_adequate_of_identifies {D : Type} (den : FrameSchedule.Schedule 1 → D)
    (same : den (emitClose true) = den (emitClose false)) : ¬ Adequate den := by
  intro adequate
  obtain ⟨rA, lA, fA, aA, rB, lB, fB, aB, hA, hB, differ⟩ := discriminator
  have h := adequate _ _ same
  rw [hA, hB] at h
  exact differ (congrArg (fun p => p.2.trace) (Result.ok.inj h))

/-- The erasure that keeps only the addressed claims is not adequate. -/
theorem erasure_not_adequate :
    ¬ Adequate (fun s : FrameSchedule.Schedule 1 => s.map Prod.fst) :=
  not_adequate_of_identifies _ rfl

end Minerva.Verification.Desc.StoreAdequacy

/-- info: 'Minerva.Verification.Desc.StoreAdequacy.StoreAdequacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.StoreAdequacy.StoreAdequacy

/-- info: 'Minerva.Verification.Desc.StoreAdequacy.onceFootprint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.StoreAdequacy.onceFootprint

/-- info: 'Minerva.Verification.Desc.StoreAdequacy.storeAdequacy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.StoreAdequacy.storeAdequacy

/-- info: 'Minerva.Verification.Desc.StoreAdequacy.RunObs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.StoreAdequacy.RunObs

/-- info: 'Minerva.Verification.Desc.StoreAdequacy.token' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.StoreAdequacy.token

/-- info: 'Minerva.Verification.Desc.StoreAdequacy.emitClose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.StoreAdequacy.emitClose

/-- info: 'Minerva.Verification.Desc.StoreAdequacy.emit_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.StoreAdequacy.emit_close

/-- info: 'Minerva.Verification.Desc.StoreAdequacy.discriminator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.StoreAdequacy.discriminator

/-- info: 'Minerva.Verification.Desc.StoreAdequacy.Adequate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.StoreAdequacy.Adequate

/-- info: 'Minerva.Verification.Desc.StoreAdequacy.not_adequate_of_identifies' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.StoreAdequacy.not_adequate_of_identifies

/-- info: 'Minerva.Verification.Desc.StoreAdequacy.erasure_not_adequate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.StoreAdequacy.erasure_not_adequate
