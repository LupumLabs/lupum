import Minerva.Verification.Vave.SequenceFactory
import Desc.SourceCapacity

/-! Finite actual-call histories and the emitted consuming driver. -/

open Aeneas Aeneas.Std Result ControlFlow WP affectio vav_core
open vave.continuation.sequence

namespace Minerva.Verification.Vave.Sequence

def nextResidual (residual : Residual) (index : Usize) (selected : Bool)
    (owner : desc.Handle) (receipt : desc.prepared.Receipt) : Residual :=
  ⟨residual.prepared, index, selected, owner,
    ⟨residual.journal.slots.set residual.next (some receipt), index⟩⟩

/-- Each constructor retains an actual invocation; only Ok continues. -/
inductive Run {I E : Type} (invoker : vave.continuation.protected.Invoker I E)
    (limits : desc.prepared.Limits) :
    Residual → desc.Store → I → Progress E → desc.Store → I → List desc.prepared.Receipt → Nat → Prop
  | completed (residual : Residual) (store : desc.Store) (provider : I) (count : Usize)
      (size : Prepared.invocations residual.prepared = ok count) (finished : ¬ residual.next < count) :
      Run invoker limits residual store provider
        (.Stopped ⟨residual.prepared, residual.journal, .Completed⟩) store provider [] 0
  | denied (residual : Residual) (store : desc.Store) (provider : I)
      (count : Usize) (program : desc.Program) (after : desc.Store) (next : I)
      (error : desc.prepared.PrepareError E)
      (size : Prepared.invocations residual.prepared = ok count) (within : residual.next < count)
      (picked : Residual.pending residual = ok program)
      (call : invoker.invoke provider store program residual.attempted limits = ok (.Err error, next, after)) :
      Run invoker limits residual store provider (.Paused error residual) after next [] 1
  | stopped (residual : Residual) (store : desc.Store) (provider : I)
      (count index : Usize) (program : desc.Program) (after : desc.Store) (next : I)
      (receipt : desc.prepared.Receipt) (stop : Stop)
      (size : Prepared.invocations residual.prepared = ok count) (within : residual.next < count)
      (length : residual.journal.slots.val.length = count.val) (filled : residual.journal.filled = residual.next)
      (advance : residual.next + 1#usize = ok index) (distance : index.val = residual.next.val + 1)
      (picked : Residual.pending residual = ok program)
      (call : invoker.invoke provider store program residual.attempted limits = ok (.Ok receipt, next, after))
      (tagged : (stop = .Refused ∧ receipt.outcome.tag = .Refusal) ∨
        (stop = .Faulted ∧ receipt.outcome.tag = .Fault)) :
      Run invoker limits residual store provider
        (.Stopped ⟨residual.prepared, ⟨residual.journal.slots.set residual.next (some receipt), index⟩, stop⟩)
        after next [receipt] 1
  | continued (residual : Residual) (store : desc.Store) (provider : I)
      (count index : Usize) (program : desc.Program) (middle : desc.Store) (next : I)
      (receipt : desc.prepared.Receipt) (owner : desc.Handle) (selected : Bool)
      (progress : Progress E) (after : desc.Store) (final : I)
      (receipts : List desc.prepared.Receipt) (attempts : Nat)
      (size : Prepared.invocations residual.prepared = ok count) (within : residual.next < count)
      (length : residual.journal.slots.val.length = count.val) (filled : residual.journal.filled = residual.next)
      (advance : residual.next + 1#usize = ok index) (distance : index.val = residual.next.val + 1)
      (picked : Residual.pending residual = ok program)
      (call : invoker.invoke provider store program residual.attempted limits = ok (.Ok receipt, next, middle))
      (tagged : receipt.outcome.tag = .Ok) (returned : receipt.owner = some owner)
      (selection : index.val < count.val → Prepared.selected residual.prepared residual.next receipt = ok selected)
      (finished : count.val ≤ index.val → selected = residual.selected)
      (tail : Run invoker limits (nextResidual residual index selected owner receipt) middle next
        progress after final receipts attempts) :
      Run invoker limits residual store provider progress after final (receipt :: receipts) (attempts + 1)

/-- A prefix of the resumed loop ends at the exact inputs of its next iteration. -/
inductive ResumePrefix {I E : Type} (invoker : vave.continuation.protected.Invoker I E)
    (limits : desc.prepared.Limits) :
    Residual → desc.Store → I → Nat → Residual → desc.Store → I → Prop
  | zero (residual : Residual) (store : desc.Store) (provider : I) :
      ResumePrefix invoker limits residual store provider 0 residual store provider
  | step {residual advanced reached : Residual} {store middle before : desc.Store}
      {provider next current : I} {offset : Nat}
      (executed : Residual.resume_with_loop.body invoker limits residual.prepared residual.next
        residual.selected residual.attempted residual.journal store provider =
          ok (.cont (advanced.prepared, advanced.next, advanced.selected, advanced.attempted,
            advanced.journal, middle, next)))
      (tail : ResumePrefix invoker limits advanced middle next offset reached before current) :
      ResumePrefix invoker limits residual store provider (offset + 1) reached before current

set_option backward.isDefEq.respectTransparency false in
/-- A suffix lookup selects the invocation at that ordinal in this resumed loop. -/
theorem Run.committed_call_at {I E : Type} {invoker : vave.continuation.protected.Invoker I E}
    {limits : desc.prepared.Limits} {start : Residual} {before after : desc.Store}
    {provider final : I} {progress : Progress E} {receipts : List desc.prepared.Receipt} {attempts : Nat}
    (run : Run invoker limits start before provider progress after final receipts attempts)
    {offset : Nat} {receipt : desc.prepared.Receipt} (found : receipts[offset]? = some receipt) :
    ∃ (reached : Residual) (store : desc.Store) (current : I) (program : desc.Program)
      (nextStore : desc.Store) (nextProvider : I),
      ResumePrefix invoker limits start before provider offset reached store current ∧
      reached.next.val = start.next.val + offset ∧
      Residual.pending reached = ok program ∧
      invoker.invoke current store program reached.attempted limits =
        ok (.Ok receipt, nextProvider, nextStore) := by
  induction run generalizing offset receipt with
  | completed => simp at found
  | denied => simp at found
  | stopped residual store provider count index program after next entered stop size within length filled
      advance distance picked call tagged =>
    cases offset with
    | zero =>
      have same : receipt = entered := by simpa using found.symm
      subst receipt
      exact ⟨residual, store, provider, program, after, next, .zero _ _ _, by simp, picked, call⟩
    | succ offset => simp at found
  | continued residual store provider count index program middle next entered owner selected progress
      after final receipts attempts size within length filled advance distance picked call tagged
      returned selection finished tail ih =>
    cases offset with
    | zero =>
      have same : receipt = entered := by simpa using found.symm
      subst receipt
      exact ⟨residual, store, provider, program, middle, next, .zero _ _ _, by simp, picked, call⟩
    | succ offset =>
      obtain ⟨reached, currentStore, currentProvider, selectedProgram, nextStore, nextProvider,
        priorSteps, position, pending, invoked⟩ := ih (offset := offset) (by simpa using found)
      have step := body_continued invoker residual.prepared residual.next residual.selected residual.attempted
        residual.journal store middle limits provider next count index program entered owner selected
        size within length filled advance distance picked call tagged returned selection finished
      refine ⟨reached, currentStore, currentProvider, selectedProgram, nextStore, nextProvider,
        .step (by simpa only [nextResidual] using step) priorSteps, ?_, pending, invoked⟩
      dsimp only [nextResidual] at position
      omega

set_option backward.isDefEq.respectTransparency false in
theorem Run.emitted {I E : Type} {invoker : vave.continuation.protected.Invoker I E}
    {limits : desc.prepared.Limits} {residual : Residual} {before after : desc.Store}
    {provider final : I} {progress : Progress E} {receipts : List desc.prepared.Receipt} {attempts : Nat}
    (run : Run invoker limits residual before provider progress after final receipts attempts) :
    Residual.resume_with invoker residual before limits provider = ok (progress, after, final) := by
  induction run with
  | completed residual store provider count size finished =>
    unfold Residual.resume_with Residual.resume_with_loop
    rw [loop.eq_1]
    dsimp only
    rw [body_completed invoker residual store limits provider count size finished]
  | denied residual store provider count program after next error size within picked call =>
    exact resume_denied invoker residual store after limits provider next error count program size within picked call
  | stopped residual store provider count index program after next receipt stop size within length filled advance distance picked call tagged =>
    unfold Residual.resume_with Residual.resume_with_loop
    rw [loop.eq_1]
    dsimp only
    rw [body_stopped invoker residual.prepared residual.next residual.selected residual.attempted
      residual.journal store after limits provider next count index program receipt stop size within length
      filled advance distance picked call tagged]
  | continued residual store provider count index program middle next receipt owner selected progress after final receipts attempts size within length filled advance distance picked call tagged returned selection finished tail ih =>
    unfold Residual.resume_with Residual.resume_with_loop
    rw [loop.eq_1]
    dsimp only
    rw [body_continued invoker residual.prepared residual.next residual.selected residual.attempted
      residual.journal store middle limits provider next count index program receipt owner selected size within
      length filled advance distance picked call tagged returned selection finished]
    simpa only [Residual.resume_with, Residual.resume_with_loop, nextResidual] using ih

set_option backward.isDefEq.respectTransparency false in
theorem Run.attempts_le {I E : Type} {invoker : vave.continuation.protected.Invoker I E}
    {limits : desc.prepared.Limits} {residual : Residual} {before after : desc.Store}
    {provider final : I} {progress : Progress E} {receipts : List desc.prepared.Receipt} {attempts : Nat}
    (run : Run invoker limits residual before provider progress after final receipts attempts)
    (count : Usize) (size : Prepared.invocations residual.prepared = ok count) :
    attempts ≤ count.val - residual.next.val := by
  induction run generalizing count with
  | completed => simp
  | denied residual store provider localCount program after next error localSize within picked call =>
    have same : localCount = count := Result.ok.inj (localSize.symm.trans size)
    subst count
    have bound : residual.next.val < localCount.val := within
    omega
  | stopped residual store provider localCount index program after next receipt stop localSize within length filled advance distance picked call tagged =>
    have same : localCount = count := Result.ok.inj (localSize.symm.trans size)
    subst count
    have bound : residual.next.val < localCount.val := within
    omega
  | continued residual store provider localCount index program middle next receipt owner selected progress after final receipts attempts localSize within length filled advance distance picked call tagged returned selection finished tail ih =>
    have same : localCount = count := Result.ok.inj (localSize.symm.trans size)
    subst count
    have rest := ih localCount (by simpa only [nextResidual] using localSize)
    have bound : residual.next.val < localCount.val := within
    dsimp only [nextResidual] at rest
    omega

theorem Run.receipts_le_attempts {I E : Type} {invoker : vave.continuation.protected.Invoker I E}
    {limits : desc.prepared.Limits} {residual : Residual} {before after : desc.Store}
    {provider final : I} {progress : Progress E} {receipts : List desc.prepared.Receipt} {attempts : Nat}
    (run : Run invoker limits residual before provider progress after final receipts attempts) :
    receipts.length ≤ attempts := by
  induction run <;> simp_all

theorem next_selection (prepared : Prepared) (compiled : Compiled prepared)
    (checked : RecordsChecked prepared.source) (index advanced count : Usize)
    (selected : Bool) (receipt : desc.prepared.Receipt) (state : desc.State)
    (size : count.val = prepared.tails.val.length + 1)
    (distance : advanced.val = index.val + 1)
    (snapshot : receipt.outcome.resource = some state) :
    ∃ bit, (advanced.val < count.val → Prepared.selected prepared index receipt = ok bit) ∧
      (count.val ≤ advanced.val → bit = selected) := by
  by_cases more : advanced.val < count.val
  · have length : prepared.tails.val.length = prepared.source.program.source.tails.val.length := by
      rw [compiled.2.2.1, List.length_map]
    obtain ⟨bit, actual⟩ := selection_total prepared checked index receipt state (by omega) snapshot
    exact ⟨bit, fun _ => actual, by omega⟩
  · exact ⟨selected, by omega, fun _ => rfl⟩

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A returned emitted loop contains exactly a finite actual-call history. -/
theorem run_of_emitted {I E : Type} (invoker : vave.continuation.protected.Invoker I E)
    (law : InvocationLaw invoker) (limits : desc.prepared.Limits)
    (prepared : Prepared) (entry : desc.Handle) (history : List desc.prepared.Receipt)
    (residual : Residual) (cut : AtCut prepared entry history residual)
    (checked : RecordsChecked prepared.source) (before : desc.Store) (wf : Desc.Wf before)
    (provider : I) (progress : Progress E) (after : desc.Store) (final : I)
    (emitted : Residual.resume_with invoker residual before limits provider = ok (progress, after, final)) :
    ∃ receipts attempts, Run invoker limits residual before provider progress after final receipts attempts := by
  cases residual with
  | mk p index selected owner journal =>
    have same := cut.prepared_eq
    dsimp only at same
    subst p
    obtain ⟨count, size, countValue, positive⟩ := compiled_count prepared cut.compiled
    by_cases within : index < count
    · have active : index.val < prepared.tails.val.length + 1 := by
        have bound : index.val < count.val := within
        omega
      obtain ⟨request, empty, picked⟩ := pending_request
        ⟨prepared, index, selected, owner, journal⟩ cut.compiled active
      cases call : invoker.invoke provider before request.program owner limits with
      | fail error =>
        unfold Residual.resume_with Residual.resume_with_loop at emitted
        rw [loop.eq_1] at emitted
        dsimp only at emitted
        rw [body_failed invoker ⟨prepared, index, selected, owner, journal⟩ before limits provider count
          request.program error size within picked call] at emitted
        simp at emitted
      | div =>
        unfold Residual.resume_with Residual.resume_with_loop at emitted
        rw [loop.eq_1] at emitted
        dsimp only at emitted
        rw [body_diverged invoker ⟨prepared, index, selected, owner, journal⟩ before limits provider count
          request.program size within picked call] at emitted
        simp at emitted
      | ok result =>
        rcases result with ⟨result, next, middle⟩
        cases result with
        | Err error =>
          have actual := resume_denied invoker ⟨prepared, index, selected, owner, journal⟩ before middle limits provider next error count
            request.program size within picked call
          have equal := Result.ok.inj (actual.symm.trans emitted)
          simp only [Prod.mk.injEq] at equal
          rcases equal with ⟨rfl, rfl, rfl⟩
          exact ⟨[], 1, .denied _ _ _ count request.program middle next error size within picked call⟩
        | Ok receipt =>
          obtain ⟨post, _, _⟩ := law.returned provider before request owner limits receipt next middle empty wf call
          have length : journal.slots.val.length = count.val := (journal_length cut.journal).trans countValue.symm
          have filled : journal.filled = index := UScalar.eq_of_val_eq (cut.journal.2.1.trans cut.index.symm)
          obtain ⟨advanced, advance, distance⟩ := spec_imp_exists
            (Usize.add_spec (x := index) (y := 1#usize) (by have := count.hmax; scalar_tac))
          have distance : advanced.val = index.val + 1 := by simpa using distance
          cases tagged : receipt.outcome.tag with
          | Refusal =>
            let run := Run.stopped (invoker := invoker) (limits := limits) ⟨prepared, index, selected, owner, journal⟩ before provider count advanced
              request.program middle next receipt .Refused size within length filled advance distance
              picked call (.inl ⟨rfl, tagged⟩)
            have equal := Result.ok.inj (run.emitted.symm.trans emitted)
            simp only [Prod.mk.injEq] at equal
            rcases equal with ⟨rfl, rfl, rfl⟩
            exact ⟨[receipt], 1, run⟩
          | Fault =>
            let run := Run.stopped (invoker := invoker) (limits := limits) ⟨prepared, index, selected, owner, journal⟩ before provider count advanced
              request.program middle next receipt .Faulted size within length filled advance distance
              picked call (.inr ⟨rfl, tagged⟩)
            have equal := Result.ok.inj (run.emitted.symm.trans emitted)
            simp only [Prod.mk.injEq] at equal
            rcases equal with ⟨rfl, rfl, rfl⟩
            exact ⟨[receipt], 1, run⟩
          | Ok =>
            obtain ⟨endpoint, returned, snapshot⟩ := law.ok_owner provider before wf request empty owner
              limits receipt next middle call tagged
            obtain ⟨bit, selection, finished⟩ := next_selection prepared cut.compiled checked index advanced
              count selected receipt endpoint.state countValue distance snapshot
            have advancedCut := cut_advanced prepared entry history ⟨prepared, index, selected, owner, journal⟩ cut receipt advanced endpoint.owner bit
              active distance tagged returned (by simpa only [countValue] using selection)
            have tailReturn := emitted
            unfold Residual.resume_with Residual.resume_with_loop at tailReturn
            rw [loop.eq_1] at tailReturn
            dsimp only at tailReturn
            rw [body_continued invoker prepared index selected owner journal before middle limits provider next
              count advanced request.program receipt endpoint.owner bit size within length filled advance distance
              picked call tagged returned selection finished] at tailReturn
            obtain ⟨receipts, attempts, tail⟩ := run_of_emitted invoker law limits prepared entry
              (history ++ [receipt]) (nextResidual ⟨prepared, index, selected, owner, journal⟩ advanced bit endpoint.owner receipt)
              advancedCut checked middle post.wf next progress after final tailReturn
            exact ⟨receipt :: receipts, attempts + 1, .continued _ before provider count advanced request.program
              middle next receipt endpoint.owner bit progress after final receipts attempts size within length filled
              advance distance picked call tagged returned selection finished tail⟩
    · let run := Run.completed (invoker := invoker) (limits := limits) ⟨prepared, index, selected, owner, journal⟩ before provider count size within
      have equal := Result.ok.inj (run.emitted.symm.trans emitted)
      simp only [Prod.mk.injEq] at equal
      rcases equal with ⟨rfl, rfl, rfl⟩
      exact ⟨[], 0, run⟩
termination_by prepared.tails.val.length + 1 - residual.next.val
decreasing_by
  simp_all only [nextResidual]
  omega

theorem emitted_iff_run {I E : Type} (invoker : vave.continuation.protected.Invoker I E)
    (law : InvocationLaw invoker) (limits : desc.prepared.Limits)
    (prepared : Prepared) (entry : desc.Handle) (history : List desc.prepared.Receipt)
    (residual : Residual) (cut : AtCut prepared entry history residual)
    (checked : RecordsChecked prepared.source) (before : desc.Store) (wf : Desc.Wf before)
    (provider : I) (progress : Progress E) (after : desc.Store) (final : I) :
    Residual.resume_with invoker residual before limits provider = ok (progress, after, final) ↔
      ∃ receipts attempts, Run invoker limits residual before provider progress after final receipts attempts := by
  exact ⟨run_of_emitted invoker law limits prepared entry history residual cut checked before wf provider
    progress after final, fun ⟨_, _, run⟩ => run.emitted⟩

def StoppedAt (prepared : Prepared) (history : List desc.prepared.Receipt) (execution : Execution) : Prop :=
  execution.prepared = prepared ∧
    JournalAt execution.journal history (prepared.tails.val.length + 1) ∧
    match execution.stop with
    | .Completed => history.length = prepared.tails.val.length + 1 ∧
        ∀ receipt ∈ history, receipt.outcome.tag = .Ok
    | .Refused => ∃ prior last, history = prior ++ [last] ∧
        (∀ receipt ∈ prior, receipt.outcome.tag = .Ok) ∧ last.outcome.tag = .Refusal
    | .Faulted => ∃ prior last, history = prior ++ [last] ∧
        (∀ receipt ∈ prior, receipt.outcome.tag = .Ok) ∧ last.outcome.tag = .Fault

def EndAt {E : Type} (prepared : Prepared) (entry : desc.Handle)
    (history : List desc.prepared.Receipt) : Progress E → Prop
  | .Paused _ residual => AtCut prepared entry history residual ∧
      residual.next.val < prepared.tails.val.length + 1
  | .Stopped execution => StoppedAt prepared history execution

set_option backward.isDefEq.respectTransparency false in
/-- The installed history is the old prefix followed by this attempt's actual receipts. -/
theorem Run.end_at {I E : Type} {invoker : vave.continuation.protected.Invoker I E}
    {limits : desc.prepared.Limits} {residual : Residual} {before after : desc.Store}
    {provider final : I} {progress : Progress E} {receipts : List desc.prepared.Receipt} {attempts : Nat}
    (run : Run invoker limits residual before provider progress after final receipts attempts)
    (prepared : Prepared) (entry : desc.Handle) (history : List desc.prepared.Receipt)
    (cut : AtCut prepared entry history residual) :
    EndAt prepared entry (history ++ receipts) progress := by
  induction run generalizing history with
  | completed residual store provider count size finished =>
    obtain ⟨actual, actualSize, countValue, _⟩ := compiled_count prepared cut.compiled
    have same : actual = count := Result.ok.inj (actualSize.symm.trans (by simpa only [cut.prepared_eq] using size))
    subst actual
    have last : count.val ≤ residual.next.val := Nat.le_of_not_gt finished
    refine ⟨cut.prepared_eq, by simpa using cut.journal, ?_, ?_⟩
    · simp only [List.append_nil]
      have bound := cut_bound cut
      have cursor := cut.index
      omega
    · simpa using cut.prior_ok
  | denied residual store provider count program after next error size within picked call =>
    obtain ⟨actual, actualSize, countValue, _⟩ := compiled_count prepared cut.compiled
    have same : actual = count := Result.ok.inj (actualSize.symm.trans (by simpa only [cut.prepared_eq] using size))
    subst actual
    exact ⟨by simpa using cut, by have : residual.next.val < count.val := within; omega⟩
  | stopped residual store provider count index program after next receipt stop size within length filled advance distance picked call tagged =>
    have active : residual.next.val < prepared.tails.val.length + 1 := by
      obtain ⟨actual, actualSize, countValue, _⟩ := compiled_count prepared cut.compiled
      have same : actual = count := Result.ok.inj (actualSize.symm.trans (by simpa only [cut.prepared_eq] using size))
      subst actual
      have : residual.next.val < count.val := within
      omega
    have cursor := cut.index
    have installed := journal_installed residual.journal history _ cut.journal residual.next index
      cursor (by omega) distance receipt
    rcases tagged with ⟨rfl, tagged⟩ | ⟨rfl, tagged⟩
    all_goals exact ⟨cut.prepared_eq, installed, history, receipt, rfl, cut.prior_ok, tagged⟩
  | continued residual store provider count index program middle next receipt owner selected progress after final receipts attempts size within length filled advance distance picked call tagged returned selection finished tail ih =>
    obtain ⟨actual, actualSize, countValue, _⟩ := compiled_count prepared cut.compiled
    have same : actual = count := Result.ok.inj (actualSize.symm.trans (by simpa only [cut.prepared_eq] using size))
    subst actual
    have active : residual.next.val < prepared.tails.val.length + 1 := by
      have : residual.next.val < count.val := within
      omega
    have advancedCut := cut_advanced prepared entry history residual cut receipt index owner selected active
      distance tagged returned (by simpa only [cut.prepared_eq, countValue] using selection)
    have equal : nextResidual residual index selected owner receipt =
        ⟨prepared, index, selected, owner, ⟨residual.journal.slots.set residual.next (some receipt), index⟩⟩ := by
      simp only [nextResidual, cut.prepared_eq]
    rw [← equal] at advancedCut
    simpa only [List.append_assoc, List.singleton_append] using ih (history ++ [receipt]) advancedCut

/-- Each return is deterministic for the supplied Store, bounds and provider. -/
theorem Run.return_unique {I E : Type} {invoker : vave.continuation.protected.Invoker I E}
    {limits : desc.prepared.Limits} {residual : Residual} {before left right : desc.Store}
    {provider first second : I} {p q : Progress E}
    {xs ys : List desc.prepared.Receipt} {n m : Nat}
    (a : Run invoker limits residual before provider p left first xs n)
    (b : Run invoker limits residual before provider q right second ys m) :
    p = q ∧ left = right ∧ first = second := by
  simpa only [Prod.mk.injEq] using Result.ok.inj (a.emitted.symm.trans b.emitted)

def receiptTrace (receipts : List desc.prepared.Receipt) : List desc.Event :=
  receipts.flatMap (fun receipt => receipt.outcome.trace.val)

set_option backward.isDefEq.respectTransparency false in
/-- Only the receipts newly committed in this resume append to its current Store baseline. -/
theorem Run.store_trace {I E : Type} {invoker : vave.continuation.protected.Invoker I E}
    (law : InvocationLaw invoker) {limits : desc.prepared.Limits}
    {residual : Residual} {before after : desc.Store} {provider final : I}
    {progress : Progress E} {receipts : List desc.prepared.Receipt} {attempts : Nat}
    (run : Run invoker limits residual before provider progress after final receipts attempts)
    (prepared : Prepared) (entry : desc.Handle) (history : List desc.prepared.Receipt)
    (cut : AtCut prepared entry history residual) (wf : Desc.Wf before) :
    Desc.Wf after ∧ after.trace.val = before.trace.val ++ receiptTrace receipts := by
  induction run generalizing history with
  | completed => exact ⟨wf, by simp [receiptTrace]⟩
  | denied residual store provider count program after next error size within picked call =>
    have same := law.denied provider store program residual.attempted limits error next after call
    subst after
    exact ⟨wf, by simp [receiptTrace]⟩
  | stopped residual store provider count index program after next receipt stop size within length filled advance distance picked call tagged =>
    obtain ⟨actual, actualSize, countValue, _⟩ := compiled_count prepared cut.compiled
    have sameCount : actual = count := Result.ok.inj (actualSize.symm.trans (by simpa only [cut.prepared_eq] using size))
    subst actual
    have active : residual.next.val < prepared.tails.val.length + 1 := by
      have : residual.next.val < count.val := within
      omega
    obtain ⟨request, empty, actualPicked⟩ := pending_request residual
      (by simpa only [cut.prepared_eq] using cut.compiled) (by simpa only [cut.prepared_eq] using active)
    have sameProgram := Result.ok.inj (picked.symm.trans actualPicked)
    subst program
    obtain ⟨post, trace, _⟩ := law.returned provider store request residual.attempted limits receipt next after empty wf call
    exact ⟨post.wf, by simpa [receiptTrace] using trace⟩
  | continued residual store provider count index program middle next receipt owner selected progress after final receipts attempts size within length filled advance distance picked call tagged returned selection finished tail ih =>
    obtain ⟨actual, actualSize, countValue, _⟩ := compiled_count prepared cut.compiled
    have sameCount : actual = count := Result.ok.inj (actualSize.symm.trans (by simpa only [cut.prepared_eq] using size))
    subst actual
    have active : residual.next.val < prepared.tails.val.length + 1 := by
      have : residual.next.val < count.val := within
      omega
    obtain ⟨request, empty, actualPicked⟩ := pending_request residual
      (by simpa only [cut.prepared_eq] using cut.compiled) (by simpa only [cut.prepared_eq] using active)
    have sameProgram := Result.ok.inj (picked.symm.trans actualPicked)
    subst program
    obtain ⟨post, trace, _⟩ := law.returned provider store request residual.attempted limits receipt next middle empty wf call
    have advancedCut := cut_advanced prepared entry history residual cut receipt index owner selected active
      distance tagged returned (by simpa only [cut.prepared_eq, countValue] using selection)
    have equal : nextResidual residual index selected owner receipt =
        ⟨prepared, index, selected, owner, ⟨residual.journal.slots.set residual.next (some receipt), index⟩⟩ := by
      simp only [nextResidual, cut.prepared_eq]
    rw [← equal] at advancedCut
    obtain ⟨afterWf, laterTrace⟩ := ih (history ++ [receipt]) advancedCut post.wf
    have appended := laterTrace.trans (congrArg (fun initial => initial ++ receiptTrace receipts) trace)
    exact ⟨afterWf, by simpa [receiptTrace, List.append_assoc] using appended⟩

/-- Fresh ownership belongs to the current invocation, independently of historical provenance. -/
theorem InvocationLaw.frame {I E : Type} {invoker : vave.continuation.protected.Invoker I E}
    (law : InvocationLaw invoker) (provider : I) (before : desc.Store) (wf : Desc.Wf before)
    (request : Desc.Request) (empty : request.env = Slice.new Bool)
    (origin : Desc.Claim) (frame : List Desc.Claim) (limits : desc.prepared.Limits)
    (receipt : desc.prepared.Receipt) (next : I) (after : desc.Store)
    (call : invoker.invoke provider before request.program origin.handle limits = ok (.Ok receipt, next, after))
    (owns : Desc.Owns before (origin :: frame)) (scope : Desc.Scoped request.program)
    (room : Desc.StoreRunRoom before request.program origin.state) :
    Desc.RunPost request.program (Slice.new Bool) origin frame before after receipt.outcome receipt.owner := by
  exact (law.returned provider before request origin.handle limits receipt next after empty wf call).1.run_post owns scope room

/-- Provider history is retained across successes and denials; initial storage is separate. -/
theorem Run.factory_requests {R E : Type} (reserve : desc.prepared.Reservation R E)
    (log : R → List Desc.Prepared.Schedule.Attempt) (tracks : Desc.Prepared.Schedule.Tracks reserve log)
    {limits : desc.prepared.Limits} {residual : Residual} {before after : desc.Store}
    {provider final : R} {progress : Progress E} {receipts : List desc.prepared.Receipt} {attempts : Nat}
    (run : Run (Desc.Vave.Protected.factory reserve) limits residual before provider progress after final receipts attempts) :
    ∃ added, log final = log provider ++ added ∧ added.length ≤ 6 * attempts := by
  induction run with
  | completed => exact ⟨[], by simp, by simp⟩
  | denied residual store provider count program after next error size within picked call =>
    obtain ⟨added, trace, profile⟩ := Desc.Vave.Protected.Schedule.factory_profile reserve log tracks
      store after program residual.attempted limits provider next (.Err error) call
    exact ⟨added, trace, by simpa using profile.length_le⟩
  | stopped residual store provider count index program after next receipt stop size within length filled advance distance picked call tagged =>
    obtain ⟨added, trace, profile⟩ := Desc.Vave.Protected.Schedule.factory_profile reserve log tracks
      store after program residual.attempted limits provider next (.Ok receipt) call
    exact ⟨added, trace, by simpa using profile.length_le⟩
  | continued residual store provider count index program middle next receipt owner selected progress after final receipts attempts size within length filled advance distance picked call tagged returned selection finished tail ih =>
    obtain ⟨firstLog, firstTrace, profile⟩ := Desc.Vave.Protected.Schedule.factory_profile reserve log tracks
      store middle program residual.attempted limits provider next (.Ok receipt) call
    obtain ⟨laterLog, laterTrace, bound⟩ := ih
    refine ⟨firstLog ++ laterLog, by simp only [laterTrace, firstTrace, List.append_assoc], ?_⟩
    have := profile.length_le
    simp only [List.length_append]
    omega

theorem Run.factory_request_bound {R E : Type} (reserve : desc.prepared.Reservation R E)
    (log : R → List Desc.Prepared.Schedule.Attempt) (tracks : Desc.Prepared.Schedule.Tracks reserve log)
    {limits : desc.prepared.Limits} {residual : Residual} {before after : desc.Store}
    {provider final : R} {progress : Progress E} {receipts : List desc.prepared.Receipt} {attempts : Nat}
    (run : Run (Desc.Vave.Protected.factory reserve) limits residual before provider progress after final receipts attempts)
    (count : Usize) (size : Prepared.invocations residual.prepared = ok count) :
    ∃ added, log final = log provider ++ added ∧ added.length ≤ 6 * (count.val - residual.next.val) := by
  obtain ⟨added, trace, bound⟩ := run.factory_requests reserve log tracks
  exact ⟨added, trace, bound.trans (Nat.mul_le_mul_left 6 (run.attempts_le count size))⟩

/-- Return existence is a local call premise, separate from partial-correctness laws. -/
def ReturningCalls {I E : Type} (invoker : vave.continuation.protected.Invoker I E) : Prop :=
  ∀ provider before (request : Desc.Request) owner limits,
    request.env = Slice.new Bool → Desc.Wf before →
    ∃ result next after, invoker.invoke provider before request.program owner limits = ok (result, next, after)

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Bounded control terminates when every selected primitive call returns. -/
theorem run_exists {I E : Type} (invoker : vave.continuation.protected.Invoker I E)
    (law : InvocationLaw invoker) (returns : ReturningCalls invoker) (limits : desc.prepared.Limits)
    (prepared : Prepared) (entry : desc.Handle) (history : List desc.prepared.Receipt)
    (residual : Residual) (cut : AtCut prepared entry history residual)
    (checked : RecordsChecked prepared.source) (before : desc.Store) (wf : Desc.Wf before) (provider : I) :
    ∃ progress after final receipts attempts,
      Run invoker limits residual before provider progress after final receipts attempts := by
  cases residual with
  | mk p index selected owner journal =>
    have same := cut.prepared_eq
    dsimp only at same
    subst p
    obtain ⟨count, size, countValue, _⟩ := compiled_count prepared cut.compiled
    by_cases within : index < count
    · have active : index.val < prepared.tails.val.length + 1 := by
        have bound : index.val < count.val := within
        omega
      obtain ⟨request, empty, picked⟩ := pending_request
        ⟨prepared, index, selected, owner, journal⟩ cut.compiled active
      obtain ⟨result, next, middle, call⟩ := returns provider before request owner limits empty wf
      cases result with
      | Err error =>
        exact ⟨.Paused error ⟨prepared, index, selected, owner, journal⟩, middle, next, [], 1,
          .denied _ before provider count request.program middle next error size within picked call⟩
      | Ok receipt =>
        obtain ⟨post, _, _⟩ := law.returned provider before request owner limits receipt next middle empty wf call
        have length : journal.slots.val.length = count.val := (journal_length cut.journal).trans countValue.symm
        have filled : journal.filled = index := UScalar.eq_of_val_eq (cut.journal.2.1.trans cut.index.symm)
        obtain ⟨advanced, advance, distance⟩ := spec_imp_exists
          (Usize.add_spec (x := index) (y := 1#usize) (by have := count.hmax; scalar_tac))
        have distance : advanced.val = index.val + 1 := by simpa using distance
        cases tagged : receipt.outcome.tag with
        | Refusal =>
          exact ⟨_, middle, next, [receipt], 1, .stopped ⟨prepared, index, selected, owner, journal⟩
            before provider count advanced request.program middle next receipt .Refused size within length
            filled advance distance picked call (.inl ⟨rfl, tagged⟩)⟩
        | Fault =>
          exact ⟨_, middle, next, [receipt], 1, .stopped ⟨prepared, index, selected, owner, journal⟩
            before provider count advanced request.program middle next receipt .Faulted size within length
            filled advance distance picked call (.inr ⟨rfl, tagged⟩)⟩
        | Ok =>
          obtain ⟨endpoint, returned, snapshot⟩ := law.ok_owner provider before wf request empty owner limits
            receipt next middle call tagged
          obtain ⟨bit, selection, finished⟩ := next_selection prepared cut.compiled checked index advanced count
            selected receipt endpoint.state countValue distance snapshot
          have advancedCut := cut_advanced prepared entry history ⟨prepared, index, selected, owner, journal⟩
            cut receipt advanced endpoint.owner bit active distance tagged returned
            (by simpa only [countValue] using selection)
          obtain ⟨progress, after, final, receipts, attempts, tail⟩ := run_exists invoker law returns limits
            prepared entry (history ++ [receipt])
            (nextResidual ⟨prepared, index, selected, owner, journal⟩ advanced bit endpoint.owner receipt)
            advancedCut checked middle post.wf next
          exact ⟨progress, after, final, receipt :: receipts, attempts + 1,
            .continued _ before provider count advanced request.program middle next receipt endpoint.owner bit
              progress after final receipts attempts size within length filled advance distance picked call tagged
              returned selection finished tail⟩
    · exact ⟨_, before, provider, [], 0,
        .completed ⟨prepared, index, selected, owner, journal⟩ before provider count size within⟩
termination_by prepared.tails.val.length + 1 - residual.next.val
decreasing_by
  simp_all only [nextResidual]
  omega

theorem emitted_exists {I E : Type} (invoker : vave.continuation.protected.Invoker I E)
    (law : InvocationLaw invoker) (returns : ReturningCalls invoker) (limits : desc.prepared.Limits)
    (prepared : Prepared) (entry : desc.Handle) (history : List desc.prepared.Receipt)
    (residual : Residual) (cut : AtCut prepared entry history residual)
    (checked : RecordsChecked prepared.source) (before : desc.Store) (wf : Desc.Wf before) (provider : I) :
    ∃ progress after final, Residual.resume_with invoker residual before limits provider = ok (progress, after, final) := by
  obtain ⟨progress, after, final, _, _, run⟩ :=
    run_exists invoker law returns limits prepared entry history residual cut checked before wf provider
  exact ⟨progress, after, final, run.emitted⟩

/-- Logical vector room at this resume, independent of its operational Limits. -/
def ResumeRoom (prepared : Prepared) (index : Usize) (before : desc.Store) (state : desc.State) : Prop :=
  state.prefix.val.length + (prepared.tails.val.length + 1 - index.val) ≤ Usize.max ∧
    before.trace.val.length + 2 * (prepared.tails.val.length + 1 - index.val) ≤ Usize.max

set_option backward.isDefEq.respectTransparency false in
/-- One resume preserves the fresh caller frame through its actual committed prefix. -/
theorem Run.frame {I E : Type} {invoker : vave.continuation.protected.Invoker I E}
    (law : InvocationLaw invoker) {limits : desc.prepared.Limits}
    {residual : Residual} {before after : desc.Store} {provider final : I}
    {progress : Progress E} {receipts : List desc.prepared.Receipt} {attempts : Nat}
    (run : Run invoker limits residual before provider progress after final receipts attempts)
    (prepared : Prepared) (entry : desc.Handle) (history : List desc.prepared.Receipt)
    (cut : AtCut prepared entry history residual)
    (origin : Desc.Claim) (frame : List Desc.Claim) (sameOwner : residual.attempted = origin.handle)
    (owns : Desc.Owns before (origin :: frame)) (room : ResumeRoom prepared residual.next before origin.state) :
    Desc.Owns after frame := by
  induction run generalizing history origin with
  | completed => exact owns.tail
  | denied residual store provider count program after next error size within picked call =>
    have unchanged := law.denied provider store program residual.attempted limits error next after call
    simpa only [unchanged] using owns.tail
  | stopped residual store provider count index program after next receipt stop size within length filled advance distance picked call tagged =>
    obtain ⟨actual, actualSize, countValue, _⟩ := compiled_count prepared cut.compiled
    have sameCount : actual = count := Result.ok.inj (actualSize.symm.trans (by simpa only [cut.prepared_eq] using size))
    subst actual
    have active : residual.next.val < prepared.tails.val.length + 1 := by
      have : residual.next.val < count.val := within
      omega
    obtain ⟨operation, bit, actualPicked⟩ := pending_primitive residual
      (by simpa only [cut.prepared_eq] using cut.compiled) (by simpa only [cut.prepared_eq] using active)
    have sameProgram := Result.ok.inj (picked.symm.trans actualPicked)
    subst program
    have localRoom : Desc.StoreRunRoom store (Desc.Source.primitive operation bit) origin.state := by
      obtain ⟨prefixRoom, traceRoom⟩ := room
      constructor
      · change origin.state.prefix.val.length + 1 ≤ Usize.max
        omega
      · change store.trace.val.length + 2 ≤ Usize.max
        omega
    have entered := law.frame provider store owns.invariant.shape (Desc.Source.request operation bit) rfl
      origin frame limits receipt next after (by simpa only [sameOwner, Desc.Source.request] using call)
      owns (Desc.admitted_scoped (Desc.Source.request operation bit).admitted) localRoom
    exact entered.frame
  | continued residual store provider count index program middle next receipt owner selected progress after final receipts attempts size within length filled advance distance picked call tagged returned selection finished tail ih =>
    obtain ⟨actual, actualSize, countValue, _⟩ := compiled_count prepared cut.compiled
    have sameCount : actual = count := Result.ok.inj (actualSize.symm.trans (by simpa only [cut.prepared_eq] using size))
    subst actual
    have active : residual.next.val < prepared.tails.val.length + 1 := by
      have : residual.next.val < count.val := within
      omega
    obtain ⟨operation, bit, actualPicked⟩ := pending_primitive residual
      (by simpa only [cut.prepared_eq] using cut.compiled) (by simpa only [cut.prepared_eq] using active)
    have sameProgram := Result.ok.inj (picked.symm.trans actualPicked)
    subst program
    have localRoom : Desc.StoreRunRoom store (Desc.Source.primitive operation bit) origin.state := by
      obtain ⟨prefixRoom, traceRoom⟩ := room
      constructor
      · change origin.state.prefix.val.length + 1 ≤ Usize.max
        omega
      · change store.trace.val.length + 2 ≤ Usize.max
        omega
    have entered := law.frame provider store owns.invariant.shape (Desc.Source.request operation bit) rfl
      origin frame limits receipt next middle (by simpa only [sameOwner, Desc.Source.request] using call)
      owns (Desc.admitted_scoped (Desc.Source.request operation bit).admitted) localRoom
    let packet := entered.returned (.inl tagged)
    have kept := (entered.returned_owns packet).1
    have actualOwner : packet.claim.handle = owner := Option.some.inj (packet.handle.symm.trans returned)
    have lengths := Desc.Source.successful_lengths entered.provenance tagged packet.resource
    simp only [Desc.Source.request, Desc.Source.primitive, List.length_singleton] at lengths
    have traceLength := congrArg List.length entered.trace
    simp only [List.length_append, lengths.1] at traceLength
    have nextRoom : ResumeRoom prepared index middle packet.claim.state := by
      obtain ⟨prefixRoom, traceRoom⟩ := room
      constructor <;> omega
    have advancedCut := cut_advanced prepared entry history residual cut receipt index owner selected active
      distance tagged returned (by simpa only [cut.prepared_eq, countValue] using selection)
    have equal : nextResidual residual index selected owner receipt =
        ⟨prepared, index, selected, owner, ⟨residual.journal.slots.set residual.next (some receipt), index⟩⟩ := by
      simp only [nextResidual, cut.prepared_eq]
    rw [← equal] at advancedCut
    exact ih (history ++ [receipt]) advancedCut packet.claim (by simpa only [nextResidual] using actualOwner.symm)
      kept nextRoom

end Minerva.Verification.Vave.Sequence

/-- info: 'Minerva.Verification.Vave.Sequence.nextResidual' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.nextResidual

/-- info: 'Minerva.Verification.Vave.Sequence.Run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Run

/-- info: 'Minerva.Verification.Vave.Sequence.ResumePrefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.ResumePrefix

/-- info: 'Minerva.Verification.Vave.Sequence.Run.committed_call_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Run.committed_call_at

/-- info: 'Minerva.Verification.Vave.Sequence.Run.emitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Run.emitted

/-- info: 'Minerva.Verification.Vave.Sequence.Run.attempts_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Run.attempts_le

/-- info: 'Minerva.Verification.Vave.Sequence.Run.receipts_le_attempts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Run.receipts_le_attempts

/-- info: 'Minerva.Verification.Vave.Sequence.next_selection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.next_selection

/-- info: 'Minerva.Verification.Vave.Sequence.run_of_emitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.run_of_emitted

/-- info: 'Minerva.Verification.Vave.Sequence.emitted_iff_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.emitted_iff_run

/-- info: 'Minerva.Verification.Vave.Sequence.StoppedAt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.StoppedAt

/-- info: 'Minerva.Verification.Vave.Sequence.EndAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.EndAt

/-- info: 'Minerva.Verification.Vave.Sequence.Run.end_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Run.end_at

/-- info: 'Minerva.Verification.Vave.Sequence.Run.return_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Run.return_unique

/-- info: 'Minerva.Verification.Vave.Sequence.receiptTrace' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.receiptTrace

/-- info: 'Minerva.Verification.Vave.Sequence.Run.store_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Run.store_trace

/-- info: 'Minerva.Verification.Vave.Sequence.InvocationLaw.frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.InvocationLaw.frame

/-- info: 'Minerva.Verification.Vave.Sequence.Run.factory_requests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Run.factory_requests

/-- info: 'Minerva.Verification.Vave.Sequence.Run.factory_request_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Run.factory_request_bound

/-- info: 'Minerva.Verification.Vave.Sequence.ReturningCalls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.ReturningCalls

/-- info: 'Minerva.Verification.Vave.Sequence.run_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.run_exists

/-- info: 'Minerva.Verification.Vave.Sequence.emitted_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.emitted_exists

/-- info: 'Minerva.Verification.Vave.Sequence.ResumeRoom' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.ResumeRoom

/-- info: 'Minerva.Verification.Vave.Sequence.Run.frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Run.frame

/-- info: 'vave.continuation.sequence.PreparationFailure.into_parts' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vave.continuation.sequence.PreparationFailure.into_parts

/-- info: 'vave.continuation.sequence.Prepared.new_with_loop.body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vave.continuation.sequence.Prepared.new_with_loop.body

/-- info: 'vave.continuation.sequence.Prepared.new_with_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vave.continuation.sequence.Prepared.new_with_loop

/-- info: 'vave.continuation.sequence.Prepared.new_with' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vave.continuation.sequence.Prepared.new_with

/-- info: 'vave.continuation.sequence.Prepared.impl.source' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vave.continuation.sequence.Prepared.impl.source

/-- info: 'vave.continuation.sequence.Prepared.invocations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vave.continuation.sequence.Prepared.invocations

/-- info: 'vave.continuation.sequence.Residual.finish' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vave.continuation.sequence.Residual.finish

/-- info: 'vave.continuation.sequence.Prepared.selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vave.continuation.sequence.Prepared.selected

/-- info: 'vave.continuation.sequence.Residual.resume_with_loop.body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vave.continuation.sequence.Residual.resume_with_loop.body

/-- info: 'vave.continuation.sequence.Residual.resume_with_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vave.continuation.sequence.Residual.resume_with_loop

/-- info: 'vave.continuation.sequence.Residual.resume_with' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vave.continuation.sequence.Residual.resume_with

/-- info: 'vave.continuation.sequence.Journal.new_with_loop.body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vave.continuation.sequence.Journal.new_with_loop.body

/-- info: 'vave.continuation.sequence.Journal.new_with_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vave.continuation.sequence.Journal.new_with_loop

/-- info: 'vave.continuation.sequence.Journal.new_with' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vave.continuation.sequence.Journal.new_with

/-- info: 'vave.continuation.sequence.Prepared.start_backed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vave.continuation.sequence.Prepared.start_backed

/-- info: 'vave.continuation.sequence.StartFailure.into_parts' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vave.continuation.sequence.StartFailure.into_parts

/-- info: 'vave.continuation.sequence.Journal.receipt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vave.continuation.sequence.Journal.receipt

/-- info: 'vave.continuation.sequence.Journal.last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vave.continuation.sequence.Journal.last

/-- info: 'vave.continuation.sequence.Residual.impl.prepared' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vave.continuation.sequence.Residual.impl.prepared

/-- info: 'vave.continuation.sequence.Residual.stage' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vave.continuation.sequence.Residual.stage

/-- info: 'vave.continuation.sequence.Residual.pending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vave.continuation.sequence.Residual.pending

/-- info: 'vave.continuation.sequence.Residual.receipt_count' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vave.continuation.sequence.Residual.receipt_count

/-- info: 'vave.continuation.sequence.Residual.receipt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vave.continuation.sequence.Residual.receipt

/-- info: 'vave.continuation.sequence.bound_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vave.continuation.sequence.bound_record

/-- info: 'vave.continuation.sequence.Residual.record_for_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vave.continuation.sequence.Residual.record_for_tail

/-- info: 'vave.continuation.sequence.Execution.impl.prepared' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vave.continuation.sequence.Execution.impl.prepared

/-- info: 'vave.continuation.sequence.Execution.impl.stop' does not depend on any axioms -/
#guard_msgs in
#print axioms vave.continuation.sequence.Execution.impl.stop

/-- info: 'vave.continuation.sequence.Execution.stage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vave.continuation.sequence.Execution.stage

/-- info: 'vave.continuation.sequence.Execution.receipt_count' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vave.continuation.sequence.Execution.receipt_count

/-- info: 'vave.continuation.sequence.Execution.receipt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vave.continuation.sequence.Execution.receipt

/-- info: 'vave.continuation.sequence.Execution.last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vave.continuation.sequence.Execution.last

/-- info: 'vave.continuation.sequence.Execution.owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vave.continuation.sequence.Execution.owner

/-- info: 'vave.continuation.sequence.Execution.record_for_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vave.continuation.sequence.Execution.record_for_tail

/-- info: 'vave.continuation.sequence.sequence_caller_with' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms vave.continuation.sequence.sequence_caller_with
