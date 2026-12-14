import Desc.Vave.ProtectedDemand
import Desc.PreparedBank

/-! Actual extracted calls distinguish an admitted bank from an exhausted bank.
The counted denier is a logical failure fixture, without a native cost claim. -/

open Aeneas Aeneas.Std Result affectio vav_core
open MinervaExtract.ResultModel.State.FiniteDemand (Supports)

namespace Desc.Vave.Protected.DemandExamples

open Demand

theorem bank_supports (before : desc.Store) (wf : Wf before) (request : Desc.Request)
    (empty : request.env = Slice.new Bool) (owner : desc.Handle) (limits : desc.prepared.Limits)
    (admission : desc.prepared.Admission)
    (admitted : desc.prepared.admit desc.prepared.bank.Error before request.program owner request.env limits =
      ok (.Ok admission)) :
    Supports (step Desc.Prepared.Bank.reserve) (Valid Desc.Prepared.Bank.Empty) Prod.fst
      (fun left right => left.2 = right.2 ∧ left.2.stage = .Done)
      (interface desc.prepared.bank.Error ⟨request.program, owner, limits⟩)
      (before, Desc.Prepared.Bank.atStage admission .Prefix)
      (before, Desc.Prepared.Bank.atStage admission .Prefix) :=
  accepted_supports Desc.Prepared.Bank.reserve Desc.Prepared.Bank.contents
    (fun left right => left = right ∧ left.stage = .Done) request empty before wf owner limits admission
    _ _ _ _ rfl rfl admitted (Desc.Prepared.Bank.calls admission) (Desc.Prepared.Bank.calls admission) ⟨rfl, rfl⟩

theorem exhausted_denies (before : desc.Store) (wf : Wf before) (program : desc.Program)
    (owner : desc.Handle) (limits : desc.prepared.Limits) (admission spent : desc.prepared.Admission)
    (admitted : desc.prepared.admit desc.prepared.bank.Error before program owner (Slice.new Bool) limits =
      ok (.Ok admission)) :
    (factory Desc.Prepared.Bank.reserve).invoke (Desc.Prepared.Bank.atStage spent .Done)
      before program owner limits =
      ok (.Err (.Storage .Sequence), Desc.Prepared.Bank.atStage spent .Done, before) := by
  apply prefix_denied Desc.Prepared.Bank.reserve before wf program owner limits admission _ _ .Sequence admitted
  simp [desc.prepared.bank.Reservations.Insts.AffectioDescPreparedReservationError.booleans,
    Desc.Prepared.Bank.atStage]

/-- Exact matching can admit two honest denials without promising successful preparation. -/
theorem exhausted_supports (before : desc.Store) (wf : Wf before) (program : desc.Program)
    (owner : desc.Handle) (limits : desc.prepared.Limits) (admission spent : desc.prepared.Admission)
    (admitted : desc.prepared.admit desc.prepared.bank.Error before program owner (Slice.new Bool) limits =
      ok (.Ok admission)) :
    Supports (step Desc.Prepared.Bank.reserve) (Valid Desc.Prepared.Bank.Empty) Prod.fst
      (fun left right => left.2 = right.2)
      (interface desc.prepared.bank.Error ⟨program, owner, limits⟩)
      (before, Desc.Prepared.Bank.atStage spent .Done) (before, Desc.Prepared.Bank.atStage spent .Done) :=
  denied_supports Desc.Prepared.Bank.reserve Desc.Prepared.Bank.Empty Eq _ before wf
    (Desc.Prepared.Bank.atStage spent .Done) (Desc.Prepared.Bank.atStage spent .Done)
    (Desc.Prepared.Bank.atStage spent .Done) (Desc.Prepared.Bank.atStage spent .Done)
    rfl rfl rfl rfl _ before before (exhausted_denies before wf program owner limits admission spent admitted)
    (exhausted_denies before wf program owner limits admission spent admitted) rfl

theorem ready_exhausted_separated (before : desc.Store) (wf : Wf before) (request : Desc.Request)
    (empty : request.env = Slice.new Bool) (owner : desc.Handle) (limits : desc.prepared.Limits)
    (admission spent : desc.prepared.Admission)
    (admitted : desc.prepared.admit desc.prepared.bank.Error before request.program owner request.env limits =
      ok (.Ok admission)) :
    ¬ Supports (step Desc.Prepared.Bank.reserve) (Valid Desc.Prepared.Bank.Empty) Prod.fst
      (fun _ _ => True) (interface desc.prepared.bank.Error ⟨request.program, owner, limits⟩)
      (before, Desc.Prepared.Bank.atStage admission .Prefix)
      (before, Desc.Prepared.Bank.atStage spent .Done) := by
  obtain ⟨receipt, after, accepted, _⟩ := Demand.accepted Desc.Prepared.Bank.reserve
    Desc.Prepared.Bank.contents request empty before wf owner limits admission
    (Desc.Prepared.Bank.atStage admission .Prefix) (Desc.Prepared.Bank.atStage admission .Done) rfl admitted
    (Desc.Prepared.Bank.calls admission)
  have denied := exhausted_denies before wf request.program owner limits admission spent (by simpa [empty] using admitted)
  intro worlds
  have related := worlds.2.2.2
  simp only [step, accepted, denied, bind_tc_ok, uncurry] at related
  cases related

theorem exhausted_tail_retains (source : owned.continuation.Captured)
    (checked : Continuation.Checked source) (bit : Bool)
    (receipt : desc.prepared.Receipt) (endpoint : vave.Endpoint)
    (rep : Represents receipt (.Returned endpoint)) (before middle : desc.Store) (wf : Wf middle)
    (owner : desc.Handle) (limits : desc.prepared.Limits) (initial : Desc.Prepared.Bank.Storage)
    (admission spent : desc.prepared.Admission)
    (first : (factory Desc.Prepared.Bank.reserve).invoke initial before
      (Source.primitive source.program.first bit) owner limits =
      ok (.Ok receipt, Desc.Prepared.Bank.atStage spent .Done, middle))
    (admitted : desc.prepared.admit desc.prepared.bank.Error middle
      (Source.primitive source.program.«then» (checked.binding endpoint).bit) endpoint.owner
      (Slice.new Bool) limits = ok (.Ok admission)) :
    vave.continuation.protected.run (factory Desc.Prepared.Bank.reserve)
      (Continuation.prepare source bit) before owner limits initial =
      ok (⟨source, finish receipt (.Err (.Storage .Sequence))⟩,
        middle, Desc.Prepared.Bank.atStage spent .Done) ∧
    vave.continuation.protected.Execution.retained
      (E := desc.prepared.bank.Error) ⟨source, finish receipt (.Err (.Storage .Sequence))⟩ =
      ok (some ⟨source, ⟨receipt⟩⟩) := by
  refine ⟨?_, (finish_retained source receipt (.Err (.Storage desc.prepared.bank.Error.Sequence))).1⟩
  exact run_continued (factory Desc.Prepared.Bank.reserve) source bit checked.count receipt endpoint rep
    (checked.binding endpoint) before middle middle owner limits initial _ _ _ first
    (exhausted_denies middle wf _ endpoint.owner limits admission spent admitted)

private def countedDenier : desc.prepared.Reservation Nat Unit := {
  booleans := fun attempts _ => ok (.Err (), attempts + 1)
  events := fun attempts _ => ok (.Err (), attempts + 1)
  packets := fun attempts _ => ok (.Err (), attempts + 1) }

theorem counted_denial (before : desc.Store) (wf : Wf before) (program : desc.Program)
    (owner : desc.Handle) (limits : desc.prepared.Limits) (admission : desc.prepared.Admission)
    (attempts : Nat)
    (admitted : desc.prepared.admit Unit before program owner (Slice.new Bool) limits = ok (.Ok admission)) :
    (factory countedDenier).invoke attempts before program owner limits =
      ok (.Err (.Storage ()), attempts + 1, before) :=
  prefix_denied countedDenier before wf program owner limits admission attempts (attempts + 1) () admitted rfl

theorem counted_denial_supports (before : desc.Store) (wf : Wf before) (program : desc.Program)
    (owner : desc.Handle) (limits : desc.prepared.Limits) (admission : desc.prepared.Admission)
    (admitted : desc.prepared.admit Unit before program owner (Slice.new Bool) limits = ok (.Ok admission)) :
    Supports (step countedDenier) (Valid (fun _ => True)) Prod.fst
      (fun left right => left.2 = 3 ∧ right.2 = 6)
      (interface Unit ⟨program, owner, limits⟩) (before, 2) (before, 5) :=
  denied_supports countedDenier (fun _ => True) (fun left right => left = 3 ∧ right = 6)
    _ before wf 2 5 3 6 trivial trivial trivial trivial _ before before
    (counted_denial before wf program owner limits admission 2 admitted)
    (counted_denial before wf program owner limits admission 5 admitted) ⟨rfl, rfl⟩

end Desc.Vave.Protected.DemandExamples

/-- info: 'Desc.Vave.Protected.DemandExamples.bank_supports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.DemandExamples.bank_supports

/-- info: 'Desc.Vave.Protected.DemandExamples.exhausted_denies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.DemandExamples.exhausted_denies

/-- info: 'Desc.Vave.Protected.DemandExamples.exhausted_supports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.DemandExamples.exhausted_supports

/-- info: 'Desc.Vave.Protected.DemandExamples.ready_exhausted_separated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.DemandExamples.ready_exhausted_separated

/-- info: 'Desc.Vave.Protected.DemandExamples.exhausted_tail_retains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.DemandExamples.exhausted_tail_retains

/-- info: 'Desc.Vave.Protected.DemandExamples.counted_denial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.DemandExamples.counted_denial

/-- info: 'Desc.Vave.Protected.DemandExamples.counted_denial_supports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.DemandExamples.counted_denial_supports
