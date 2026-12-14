import Minerva.Verification.Vave.SequenceCut
import Minerva.Transition.ObservationGame

/-! Journal reservation at the emitted retry boundary. A caller may choose new
limits on each attempt. The recovered plan still determines the journal size. -/

open Aeneas Aeneas.Std Result affectio vav_core
open vave.continuation.sequence
open Minerva.Verification.Vave.Sequence

namespace Minerva.Verification.ReservationRetry

/-- An allocator test double at the extracted storage interface.
Every receipt reservation advances its private counter, including denial. -/
def countedStorage (grant : Nat → Bool) : Storage Nat where
  alternatives n _ := ok (.Ok (alloc.vec.Vec.new Alternatives), n)
  receipts n _ := ok ((if grant n then .Ok (alloc.vec.Vec.new (Option desc.prepared.Receipt))
    else .Err ⟨⟩), n + 1)

theorem counted_contents (grant : Nat → Bool) : StorageContents (countedStorage grant) := by
  constructor
  · intro n count values next call
    cases call
    rfl
  · intro n count values next call
    cases h : grant n <;> simp [countedStorage, h] at call
    obtain ⟨rfl, _⟩ := call
    rfl

/-- Admission ends this experiment as soon as start returns a progress value.
The progress value can itself represent a paused computation. -/
inductive Cut (S I : Type) where
  | pending (prepared : Prepared) (owner : desc.Handle) (store : desc.Store) (allocator : S) (invoker : I)
  | admitted

/-- Recover retry inputs only through the emitted failure destructor. -/
def retry {S I E : Type} (storage : Storage S) (invoker : vave.continuation.protected.Invoker I E)
    (cut : Cut S I) (limits : desc.prepared.Limits) : List (Cut S I) :=
  match cut with
  | .admitted => []
  | .pending prepared owner store allocator provider =>
    match Prepared.start_backed storage invoker prepared store owner limits allocator provider with
    | .ok (.Ok _, _, _, _) => [.admitted]
    | .ok (.Err refusal, nextStore, nextAllocator, nextProvider) =>
      match refusal.into_parts with
      | .ok (_, plan, attempted) => [.pending plan attempted nextStore nextAllocator nextProvider]
      | _ => []
    | _ => []

/-- The winning observation requires an actual returned start on the emitted driver. -/
theorem retry_admitted_iff {S I E : Type} (storage : Storage S)
    (invoker : vave.continuation.protected.Invoker I E) (prepared : Prepared)
    (owner : desc.Handle) (store : desc.Store) (allocator : S) (provider : I) (limits : desc.prepared.Limits) :
    retry storage invoker (.pending prepared owner store allocator provider) limits = [.admitted] ↔
      ∃ progress after next final, Prepared.start_backed storage invoker prepared store owner limits
        allocator provider = ok (.Ok progress, after, next, final) := by
  cases call : Prepared.start_backed storage invoker prepared store owner limits allocator provider with
  | ok returned =>
    obtain ⟨answer, after, next, final⟩ := returned
    cases answer <;> simp [retry, call, StartFailure.into_parts]
  | fail | div => simp [retry, call]

theorem retry_denied {I E : Type} (grant : Nat → Bool) (n : Nat) (denied : grant n = false)
    (invoker : vave.continuation.protected.Invoker I E) (prepared : Prepared)
    (owner : desc.Handle) (store : desc.Store) (provider : I) (limits : desc.prepared.Limits)
    {count : Usize} (size : prepared.invocations = ok count) :
    retry (countedStorage grant) invoker (.pending prepared owner store n provider) limits =
      [.pending prepared owner store (n + 1) provider] := by
  have call := start_denial (countedStorage grant) invoker prepared store owner limits count n (n + 1)
    provider ⟨⟩ size (by simp [countedStorage, denied])
  simp only [retry, call, StartFailure.into_parts]

/-- Every finite denial prefix is compatible with opposite answers to the
next journal request, even for the same prepared plan and request size. -/
theorem finite_prefix_ambiguous {I E : Type} (bound : Nat)
    (invoker : vave.continuation.protected.Invoker I E) (prepared : Prepared)
    (owner : desc.Handle) (store : desc.Store) (provider : I)
    {count : Usize} (size : prepared.invocations = ok count) :
    let never := countedStorage (fun _ => false)
    let later := countedStorage (fun n => decide (bound ≤ n))
    (∀ n < bound, ∀ limits,
      let state := Cut.pending prepared owner store n provider
      let next := Cut.pending prepared owner store (n + 1) provider
      retry never invoker state limits = [next] ∧ retry later invoker state limits = [next]) ∧
    Journal.new_with never count bound = ok (.Err ⟨⟩, bound + 1) ∧
    ∃ journal, Journal.new_with later count bound = ok (.Ok journal, bound + 1) ∧
      JournalAt journal [] count.val := by
  dsimp only
  refine ⟨?_, journal_denial _ _ _ _ _ rfl, ?_⟩
  · intro n before limits
    exact ⟨retry_denied _ _ rfl invoker prepared owner store provider limits size,
      retry_denied _ _ (decide_eq_false (by omega)) invoker prepared owner store provider limits size⟩
  · apply journal_created _ (counted_contents _) _ _ _ (alloc.vec.Vec.new (Option desc.prepared.Receipt))
    simp [countedStorage]

open Minerva.Transition.ObservationGame

/-- A start with no returned progress or recoverable refusal has no successor.
Thus it cannot witness a winning move. -/
def arena {S I E : Type} (storage : Storage S) (invoker : vave.continuation.protected.Invoker I E) :
    Arena (Cut S I) desc.prepared.Limits Bool where
  observe
    | .admitted => true
    | .pending .. => false
  safe _ := true
  returned := id
  step := retry storage invoker

/-- Returning the plan and handle indefinitely supplies no finite admission bound,
even if the caller varies the execution limits after every denial. -/
theorem no_bounded_admission {I E : Type} (invoker : vave.continuation.protected.Invoker I E)
    (prepared : Prepared) (owner : desc.Handle) (store : desc.Store) (provider : I)
    {count : Usize} (size : prepared.invocations = ok count) (fuel n : Nat)
    (strategy : Strategy desc.prepared.Limits Bool) :
    ¬ (arena (countedStorage (fun _ => false)) invoker).CompletesWithin fuel strategy
      (.pending prepared owner store n provider) := by
  induction fuel generalizing n strategy with
  | zero =>
    intro win
    exact Bool.noConfusion win.zero
  | succ fuel ih =>
    intro win
    obtain ⟨limits, _, _, allNext⟩ := Arena.CompletesWithin.move
      (arena (countedStorage (fun _ => false)) invoker) (state := .pending prepared owner store n provider)
      Bool.false_ne_true win
    have member : Cut.pending prepared owner store (n + 1) provider ∈
        retry (countedStorage (fun _ => false)) invoker (.pending prepared owner store n provider) limits := by
      rw [retry_denied _ _ rfl invoker prepared owner store provider limits size]
      exact .head _
    exact ih (n + 1) _ (allNext _ member)

end Minerva.Verification.ReservationRetry


/-- info: 'Minerva.Verification.ReservationRetry.counted_contents' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.ReservationRetry.counted_contents

/-- info: 'Minerva.Verification.ReservationRetry.retry_denied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReservationRetry.retry_denied

/-- info: 'Minerva.Verification.ReservationRetry.finite_prefix_ambiguous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReservationRetry.finite_prefix_ambiguous

/-- info: 'Minerva.Verification.ReservationRetry.no_bounded_admission' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReservationRetry.no_bounded_admission

/-- info: 'Minerva.Verification.ReservationRetry.retry_admitted_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReservationRetry.retry_admitted_iff
