import Desc.Dependent
import Desc.JudgmentExamples
import Desc.SubstitutionExamples

open Aeneas Aeneas.Std Result
open affectio
open MinervaExtract.ResultModel

namespace Desc.DependentExamples

open RunResult DependentResult

/-- The cursor is bounded by actual writes, not by the submitted step count. -/
structure Prefix (initial : desc.State) (success : Success) where
  writes : List Bool
  cursor : Fin (writes.length + 1)
  trace : writes = writeBits success.outcome.trace.val
  terminal : success.claim.state.prefix.val = initial.prefix.val ++ writes
  position : cursor.val = writes.length

def prefixRule (request : Request) (initial : desc.State) : Rule request initial (Prefix initial) :=
  fun success path =>
    ⟨writeBits success.outcome.trace.val, ⟨_, Nat.lt_succ_self _⟩, rfl, path.replay.prefix_eq, rfl⟩

theorem prefix_rule_transport (left right : Request) (initial : desc.State) (success : Success)
    (lp : RunState left.program left.env initial success.outcome success.claim.state)
    (rp : RunState right.program right.env initial success.outcome success.claim.state) :
    prefixRule left initial success lp = prefixRule right initial success rp := rfl

def requestForCount (count : Nat) : Request :=
  let bit := count % 2 == 1
  { program := JudgmentExamples.appendProgram bit false, env := Slice.new Bool,
    admitted := JudgmentExamples.append_admitted bit false, environment := rfl }

def next (outcome : desc.Outcome) (_state : desc.State) : Request :=
  requestForCount (writeBits outcome.trace.val).length

def selected {initial : desc.State} (packet : Sigma (Prefix initial)) : Request :=
  requestForCount packet.2.cursor.val

theorem selected_eq_next {initial : desc.State} (packet : Sigma (Prefix initial)) :
    selected packet = next packet.1.outcome packet.1.claim.state := by
  simp only [selected, next, packet.2.position, packet.2.trace]

/-- A pure tail index and the continuation's capacity belong to this returned store. -/
structure Input (initial : desc.State) (frame : List Claim)
    (packet : Sigma (Prefix initial)) (after : desc.Store) where
  index : Fin (packet.1.claim.state.prefix.val.length + 1)
  owns : Owns after (packet.1.claim :: frame)
  room : StoreRunRoom after (selected packet).program packet.1.claim.state

def Tail (initial : desc.State) (frame : List Claim) : Computation (Sigma (Prefix initial)) → Type
  | .ok (.Ok packet, after) => Input initial frame packet after
  | _ => Unit

def Target {initial : desc.State} {frame : List Claim} :
    (r : Computation (Sigma (Prefix initial))) → Tail initial frame r → Type
  | .ok (.Ok packet, _), t => Success × Fin (t.index.val + 1) × Fin (packet.2.cursor.val + 1)
  | _, _ => Empty

def erase {initial : desc.State} {frame : List Claim} :
    ∀ r t, @Target initial frame r t → Success
  | .ok (.Ok _, _), _, value => value.1
  | .ok (.Err _, _), _, value => nomatch value
  | .fail _, _, value => nomatch value
  | .div, _, value => nomatch value

def continueWith {initial : desc.State} {frame : List Claim}
    (packet : Sigma (Prefix initial)) (after : desc.Store) (t : Input initial frame packet after) :
    Computation (Target (ok (.Ok packet, after)) t) :=
  State.mapValue (fun success =>
      (success, ⟨t.index.val, Nat.lt_succ_self _⟩, ⟨packet.2.cursor.val, Nat.lt_succ_self _⟩))
    (normalize (desc.Store.run after (selected packet).program packet.1.claim.handle (selected packet).env))

theorem continuation_erases {initial : desc.State} {frame : List Claim}
    (packet : Sigma (Prefix initial)) (after : desc.Store) (t : Input initial frame packet after) :
    restore (State.mapValue (erase (ok (.Ok packet, after)) t) (continueWith packet after t)) =
      desc.Store.run after (next packet.1.outcome packet.1.claim.state).program packet.1.claim.handle
        (next packet.1.outcome packet.1.claim.state).env := by
  have h := t.owns.run_judgment (selected packet).program (selected packet).env
    (admitted_scoped (selected packet).admitted) t.room
  unfold continueWith
  rw [State.mapValue_comp]
  have projection (r : Computation Success) :
      State.mapValue
        ((erase (ok (.Ok packet, after)) t) ∘
          (fun success =>
            (success, ⟨t.index.val, Nat.lt_succ_self _⟩, ⟨packet.2.cursor.val, Nat.lt_succ_self _⟩))) r = r := by
    cases r with
    | fail _ => rfl
    | div => rfl
    | ok pair => rcases pair with ⟨result, state⟩; cases result <;> rfl
  rw [projection, restore_normalize h, selected_eq_next]

theorem actual_source_erasure {before : desc.Store} {origin : Claim} {frame : List Claim}
    (owned : Owns before (origin :: frame)) (request : Request)
    (room : StoreRunRoom before request.program origin.state)
    (t : Tail origin.state frame
      (interpret (owned.run_judgment request.program request.env (admitted_scoped request.admitted) room)
        (prefixRule request origin.state))) :
    restore (State.mapValue (erase _ t)
      (State.extendTail continueWith
        (interpret (owned.run_judgment request.program request.env (admitted_scoped request.admitted) room)
          (prefixRule request origin.state)) t)) =
      thenRun (desc.Store.run before request.program origin.handle request.env) (runNext next) :=
  interpret_extend_erases _ _ continueWith erase next continuation_erases t

theorem continuation_keeps_indices {initial : desc.State} {frame : List Claim}
    (packet : Sigma (Prefix initial)) (after : desc.Store) (t : Input initial frame packet after)
    (success : Success) (final : desc.Store)
    (call : desc.Store.run after (selected packet).program packet.1.claim.handle (selected packet).env =
      ok (.Ok success.raw, final)) :
    continueWith packet after t =
      ok (.Ok (success, ⟨t.index.val, Nat.lt_succ_self _⟩,
        ⟨packet.2.cursor.val, Nat.lt_succ_self _⟩), final) := by
  unfold continueWith
  rw [call, normalize_success]
  rfl

theorem different_tails_remain_observable {initial : desc.State} {frame : List Claim}
    (packet : Sigma (Prefix initial)) (after : desc.Store) (left right : Input initial frame packet after)
    (different : left.index.val ≠ right.index.val) (success : Success) (final : desc.Store)
    (call : desc.Store.run after (selected packet).program packet.1.claim.handle (selected packet).env =
      ok (.Ok success.raw, final)) :
    State.mapValue (fun value => value.2.1.val) (continueWith packet after left) ≠
      State.mapValue (fun value => value.2.1.val) (continueWith packet after right) := by
  rw [continuation_keeps_indices packet after left success final call,
    continuation_keeps_indices packet after right success final call]
  intro same
  exact different (core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok.inj same)))

theorem stopped_has_no_success_payload (outcome : desc.Outcome) (renewed : Option desc.Handle)
    (after : desc.Store) (tag : outcome.tag = .Refusal ∨ outcome.tag = .Fault)
    {initial : desc.State} {frame : List Claim} :
    State.extendTail (B := @Target initial frame) continueWith
        (ok (.Err (.protocol outcome renewed tag), after)) () =
      ok (.Err (.protocol outcome renewed tag), after) := rfl

theorem rejection_retains_store (reason : desc.Refusal) (after : desc.Store)
    {initial : desc.State} {frame : List Claim} :
    State.extendTail (B := @Target initial frame) continueWith
        (ok (.Err (.startup reason), after)) () = ok (.Err (.startup reason), after) := rfl

theorem outer_effects_propagate (error : Error) {initial : desc.State} {frame : List Claim} :
    State.extendTail (B := @Target initial frame) continueWith (fail error) () = fail error ∧
      State.extendTail (B := @Target initial frame) continueWith div () = div := ⟨rfl, rfl⟩

theorem tail_projection {initial : desc.State} {frame : List Claim}
    (r : Computation (Sigma (Prefix initial))) (t : Tail initial frame r) :
    State.extendTail (T := fun q => Tail initial frame q × Bool) (B := fun q d => Target q d.1)
        (fun packet after d => continueWith packet after d.1) r (t, false) =
      State.extendTail (T := fun q => Tail initial frame q × Bool) (B := fun q d => Target q d.1)
        (fun packet after d => continueWith packet after d.1) r (t, true) := by
  exact (State.extendTail_reindex (T := Tail initial frame) (D := fun q => Tail initial frame q × Bool)
    (B := Target)
    (fun _ d => d.1) continueWith r (t, false)).trans
      (State.extendTail_reindex (T := Tail initial frame) (D := fun q => Tail initial frame q × Bool)
        (B := Target)
        (fun _ d => d.1) continueWith r (t, true)).symm

theorem pure_substitution_retains_witness {request mapped : Request} {origin : Claim}
    {frame : List Claim} {before : desc.Store} {sigma : Slice desc.Term}
    (hs : Substitution mapped.program.arity request.program.arity sigma)
    (hm : Reindexed mapped.program.arity sigma request.program mapped.program)
    (henv : request.env = hs.environment mapped.env mapped.environment)
    (h : RunJudgment request.program request.env origin frame before
      (desc.Store.run before request.program origin.handle request.env))
    (mappedH : RunJudgment mapped.program mapped.env origin frame before
      (desc.Store.run before mapped.program origin.handle mapped.env)) :
    interpret mappedH (prefixRule mapped origin.state) = interpret h (prefixRule request origin.state) :=
  interpret_reindex hs hm henv h mappedH _ _ (prefix_rule_transport mapped request origin.state)

theorem different_witnesses_remain_distinct (success : Success) (after : desc.Store) :
    certify (fun _ => Bool) (ok (.Ok success.raw, after)) (fun _ _ _ => false) ≠
      certify (fun _ => Bool) (ok (.Ok success.raw, after)) (fun _ _ _ => true) := by
  rw [certify_return _ _ _ success after (normalize_success success after),
    certify_return _ _ _ success after (normalize_success success after)]
  intro same
  have payload := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok.inj same))
  have impossible : false = true := congrArg (fun p : Sigma (fun _ : Success => Bool) => p.2) payload
  cases impossible

def runPrefix {before : desc.Store} {origin : Claim} {frame : List Claim}
    (owned : Owns before (origin :: frame)) (request : Request)
    (room : StoreRunRoom before request.program origin.state) : Computation (Sigma (Prefix origin.state)) :=
  interpret (owned.run_judgment request.program request.env (admitted_scoped request.admitted) room)
    (prefixRule request origin.state)

theorem diagonal_preserves_prefix {before : desc.Store} {origin : Claim} {frame : List Claim}
    (owned : Owns before (origin :: frame)) (request : Request) (bit : Bool)
    (arity : request.program.arity = 2#usize) (env : request.env = ⟨[bit, bit], by scalar_tac⟩)
    (room : StoreRunRoom before request.program origin.state) :
    ∃ mapped : Request, ∃ mappedRoom : StoreRunRoom before mapped.program origin.state,
      desc.Program.reindex request.program 1#usize SubstitutionExamples.diagonal = ok (.Ok mapped.program) ∧
        runPrefix owned mapped mappedRoom = runPrefix owned request room := by
  have hs : Substitution 1#usize request.program.arity SubstitutionExamples.diagonal := by
    rw [arity]
    exact SubstitutionExamples.diagonal_fits
  obtain ⟨program, reindexed, hm⟩ := reindex_ok hs
  let mapped : Request :=
    { program, env := ⟨[bit], by scalar_tac⟩,
      admitted := reindex_admitted request.admitted hs hm, environment := by rw [hm.1]; rfl }
  have mappedRoom := (reindex_store_room hm before origin.state).mpr room
  refine ⟨mapped, mappedRoom, reindexed, ?_⟩
  have hs' : Substitution mapped.program.arity request.program.arity SubstitutionExamples.diagonal := by
    simpa [mapped, hm.1] using hs
  have hm' : Reindexed mapped.program.arity SubstitutionExamples.diagonal request.program mapped.program := by
    simpa [mapped, hm.1] using hm
  have env' : request.env = hs'.environment mapped.env mapped.environment := by rw [env]; rfl
  exact pure_substitution_retains_witness hs' hm' env' _ _

theorem missing_owner_is_rejected (outcome : desc.Outcome) (after : desc.Store)
    (ht : outcome.tag = .Ok) :
    normalize (ok (.Ok (outcome, none), after)) = fail .assertionFailure := by
  rcases outcome with ⟨tag, history, resource, trace⟩
  dsimp only at ht
  cases ht
  cases resource <;> rfl

end Desc.DependentExamples

/-- info: 'Desc.DependentExamples.Prefix' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.DependentExamples.Prefix

/-- info: 'Desc.DependentExamples.prefixRule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.DependentExamples.prefixRule

/-- info: 'Desc.DependentExamples.prefix_rule_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.DependentExamples.prefix_rule_transport

/-- info: 'Desc.DependentExamples.requestForCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.DependentExamples.requestForCount

/-- info: 'Desc.DependentExamples.next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.DependentExamples.next

/-- info: 'Desc.DependentExamples.selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.DependentExamples.selected

/-- info: 'Desc.DependentExamples.selected_eq_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.DependentExamples.selected_eq_next

/-- info: 'Desc.DependentExamples.Input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.DependentExamples.Input

/-- info: 'Desc.DependentExamples.Tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.DependentExamples.Tail

/-- info: 'Desc.DependentExamples.Target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.DependentExamples.Target

/-- info: 'Desc.DependentExamples.erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.DependentExamples.erase

/-- info: 'Desc.DependentExamples.continueWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.DependentExamples.continueWith

/-- info: 'Desc.DependentExamples.continuation_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.DependentExamples.continuation_erases

/-- info: 'Desc.DependentExamples.actual_source_erasure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.DependentExamples.actual_source_erasure

/-- info: 'Desc.DependentExamples.continuation_keeps_indices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.DependentExamples.continuation_keeps_indices

/-- info: 'Desc.DependentExamples.different_tails_remain_observable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.DependentExamples.different_tails_remain_observable

/-- info: 'Desc.DependentExamples.stopped_has_no_success_payload' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.DependentExamples.stopped_has_no_success_payload

/-- info: 'Desc.DependentExamples.rejection_retains_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.DependentExamples.rejection_retains_store

/-- info: 'Desc.DependentExamples.outer_effects_propagate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.DependentExamples.outer_effects_propagate

/-- info: 'Desc.DependentExamples.tail_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.DependentExamples.tail_projection

/-- info: 'Desc.DependentExamples.pure_substitution_retains_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.DependentExamples.pure_substitution_retains_witness

/-- info: 'Desc.DependentExamples.different_witnesses_remain_distinct' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.DependentExamples.different_witnesses_remain_distinct

/-- info: 'Desc.DependentExamples.runPrefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.DependentExamples.runPrefix

/-- info: 'Desc.DependentExamples.diagonal_preserves_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.DependentExamples.diagonal_preserves_prefix

/-- info: 'Desc.DependentExamples.missing_owner_is_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.DependentExamples.missing_owner_is_rejected
