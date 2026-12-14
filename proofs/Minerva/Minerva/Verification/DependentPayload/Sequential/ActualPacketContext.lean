import Minerva.Verification.DependentPayload.Sequential.CompletedPacketContext

/-! Two generated calls linked by the first returned advancement and remainder.
Every call starts at History.Start. Call linkage and field-origin agreement are
separate obligations; snapshots retain values, not native chronology or authority. -/

namespace Minerva.Verification.DependentPayload.Sequential.ActualPacketContext

open Aeneas Aeneas.Std Result
open dependent_payload.continuation
open Minerva.Affect.DependentCode

/-- Conversion retains the decoded advanced child, whose value is at most three. -/
def nextIndex (completed : Completion) : Usize :=
  ⟨(_root_.DependentPayload.Continuation.decode completed.advanced).2.val, by
    have parent := (_root_.DependentPayload.Continuation.decode completed.advanced).1.isLt
    have child := (_root_.DependentPayload.Continuation.decode completed.advanced).2.isLt
    have bound : (_root_.DependentPayload.Continuation.decode completed.advanced).2.val < 4 := by omega
    scalar_tac⟩

@[simp] theorem nextIndex_val (completed : Completion) :
    (nextIndex completed).val =
      (_root_.DependentPayload.Continuation.decode completed.advanced).2.val := rfl

theorem nextIndex_lt_four (completed : Completion) : (nextIndex completed).val < 4 := by
  have parent := (_root_.DependentPayload.Continuation.decode completed.advanced).1.isLt
  have child := (_root_.DependentPayload.Continuation.decode completed.advanced).2.isLt
  change (_root_.DependentPayload.Continuation.decode completed.advanced).2.val < 4
  omega

/-- Only returned data determines the second source; no proof witness is selected. -/
def nextCall (completed : Completion) (remaining : Usize) : ClosedContinuation.Call where
  input := .One
  capacity := 5#usize
  guard := .Parameter 0#usize
  left := nextIndex completed
  right := nextIndex completed
  head := false
  captures := ⟨[], by simp⟩
  before := remaining

@[simp] theorem nextCall_before (completed : Completion) (remaining : Usize) :
    (nextCall completed remaining).before = remaining := rfl

/-- Both source branches use the actual advanced child, independently of the old requested slot. -/
theorem nextCall_selectors (first : ClosedContinuation.Packet) :
    (nextCall first.completion first.after).left.val = (PacketContinuation.actualOrdinal first).2.val ∧
      (nextCall first.completion first.after).right.val = (PacketContinuation.actualOrdinal first).2.val :=
  ⟨rfl, rfl⟩

/-- First refusal bypasses the second call; second normal outcomes retain the first completion. -/
def run (call : ClosedContinuation.Call) :
    Result ((core.result.Result
      (Completion × core.result.Result Completion dependent_sequential.ExecutionError)
      dependent_sequential.ExecutionError) × Usize) := do
  let (first, middle) ← dependent_sequential.Program.run call.program call.head call.before
  match first with
  | .Err error => ok (.Err error, middle)
  | .Ok completed =>
    let second := nextCall completed middle
    let (outcome, after) ← dependent_sequential.Program.run second.program second.head second.before
    ok (.Ok (completed, outcome), after)

theorem run_after_first {call : ClosedContinuation.Call} {completed : Completion} {middle : Usize}
    (returned : dependent_sequential.Program.run call.program call.head call.before =
      ok (.Ok completed, middle)) :
    run call = (do
      let second := nextCall completed middle
      let (outcome, after) ← dependent_sequential.Program.run second.program second.head second.before
      ok (.Ok (completed, outcome), after)) := by
  rw [run, returned]
  rfl

theorem run_of_returns {call : ClosedContinuation.Call} {completed : Completion} {middle after : Usize}
    {outcome : core.result.Result Completion dependent_sequential.ExecutionError}
    (firstReturned : dependent_sequential.Program.run call.program call.head call.before =
      ok (.Ok completed, middle))
    (secondReturned : dependent_sequential.Program.run (nextCall completed middle).program
      (nextCall completed middle).head (nextCall completed middle).before = ok (outcome, after)) :
    run call = ok (.Ok (completed, outcome), after) := by
  rw [run_after_first firstReturned]
  dsimp only
  rw [secondReturned]
  rfl

/-- Exact complete-call linkage combines the two existing actual-return packets. -/
theorem run_of_packets (first second : ClosedContinuation.Packet)
    (linked : second.call = nextCall first.completion first.after) :
    run first.call = ok (.Ok (first.completion, .Ok second.completion), second.after) := by
  apply run_of_returns first.program_return
  simpa only [linked] using second.program_return

theorem first_refusal {call : ClosedContinuation.Call} {error : dependent_sequential.ExecutionError}
    {after : Usize}
    (refused : dependent_sequential.Program.run call.program call.head call.before =
      ok (.Err error, after)) :
    run call = ok (.Err error, after) ∧
      ¬∃ packet : ClosedContinuation.Packet, packet.call = call := by
  refine ⟨?_, ClosedContinuation.no_packet_of_refusal refused⟩
  rw [run, refused]
  rfl

theorem second_refusal (first : ClosedContinuation.Packet) {error : dependent_sequential.ExecutionError}
    {after : Usize}
    (refused : dependent_sequential.Program.run (nextCall first.completion first.after).program
      (nextCall first.completion first.after).head (nextCall first.completion first.after).before =
        ok (.Err error, after)) :
    run first.call = ok (.Ok (first.completion, .Err error), after) ∧
      ¬∃ packet : ClosedContinuation.Packet, packet.call = nextCall first.completion first.after :=
  ⟨run_of_returns first.program_return refused, ClosedContinuation.no_packet_of_refusal refused⟩

/-- Existing refusal witnesses distinguish collection, selection and finishing prefixes. -/
theorem first_effect_refusal {call : ClosedContinuation.Call} {error : dependent_payload.continuation.Error}
    {after : Usize}
    (refused : dependent_sequential.Program.run call.program call.head call.before =
      ok (.Err (.Effect error), after)) :
    run call = ok (.Err (.Effect error), after) ∧
      Nonempty (ActualReturn.RefusalPrefix call.input call.capacity call.guard call.left call.right
        call.head call.captures call.before error after) ∧
      ¬∃ packet : ClosedContinuation.Packet, packet.call = call :=
  ⟨(first_refusal refused).1,
    (ActualReturn.program_refusal_iff _ _ _ _ _ _ _ _ _ _).mp refused,
    (first_refusal refused).2⟩

theorem second_effect_refusal (first : ClosedContinuation.Packet)
    {error : dependent_payload.continuation.Error} {after : Usize}
    (refused : dependent_sequential.Program.run (nextCall first.completion first.after).program
      (nextCall first.completion first.after).head (nextCall first.completion first.after).before =
        ok (.Err (.Effect error), after)) :
    run first.call = ok (.Ok (first.completion, .Err (.Effect error)), after) ∧
      Nonempty (ActualReturn.RefusalPrefix (nextCall first.completion first.after).input
        (nextCall first.completion first.after).capacity (nextCall first.completion first.after).guard
        (nextCall first.completion first.after).left (nextCall first.completion first.after).right
        (nextCall first.completion first.after).head (nextCall first.completion first.after).captures
        (nextCall first.completion first.after).before error after) ∧
      ¬∃ packet : ClosedContinuation.Packet, packet.call = nextCall first.completion first.after :=
  ⟨(second_refusal first refused).1,
    (ActualReturn.program_refusal_iff _ _ _ _ _ _ _ _ _ _).mp refused,
    (second_refusal first refused).2⟩

theorem first_failure {call : ClosedContinuation.Call} {error : Aeneas.Std.Error}
    (failed : dependent_sequential.Program.run call.program call.head call.before = fail error) :
    run call = fail error ∧
      (∀ result after, run call ≠ ok (result, after)) ∧
      ¬∃ packet : ClosedContinuation.Packet, packet.call = call := by
  have equation : run call = fail error := by rw [run, failed]; rfl
  refine ⟨equation, ?_, ClosedContinuation.no_packet_of_failure failed⟩
  intro result after normal
  rw [equation] at normal
  cases normal

theorem first_divergence {call : ClosedContinuation.Call}
    (diverged : dependent_sequential.Program.run call.program call.head call.before = div) :
    run call = div ∧
      (∀ result after, run call ≠ ok (result, after)) ∧
      ¬∃ packet : ClosedContinuation.Packet, packet.call = call := by
  have equation : run call = div := by rw [run, diverged]; rfl
  refine ⟨equation, ?_, ClosedContinuation.no_packet_of_divergence diverged⟩
  intro result after normal
  rw [equation] at normal
  cases normal

theorem second_failure (first : ClosedContinuation.Packet) {error : Aeneas.Std.Error}
    (failed : dependent_sequential.Program.run (nextCall first.completion first.after).program
      (nextCall first.completion first.after).head (nextCall first.completion first.after).before = fail error) :
    run first.call = fail error ∧
      (∀ result after, run first.call ≠ ok (result, after)) ∧
      ¬∃ packet : ClosedContinuation.Packet, packet.call = nextCall first.completion first.after := by
  have equation : run first.call = fail error := by
    rw [run_after_first first.program_return]
    dsimp only
    rw [failed]
    rfl
  refine ⟨equation, ?_, ClosedContinuation.no_packet_of_failure failed⟩
  intro result after normal
  rw [equation] at normal
  cases normal

theorem second_divergence (first : ClosedContinuation.Packet)
    (diverged : dependent_sequential.Program.run (nextCall first.completion first.after).program
      (nextCall first.completion first.after).head (nextCall first.completion first.after).before = div) :
    run first.call = div ∧
      (∀ result after, run first.call ≠ ok (result, after)) ∧
      ¬∃ packet : ClosedContinuation.Packet, packet.call = nextCall first.completion first.after := by
  have equation : run first.call = div := by
    rw [run_after_first first.program_return]
    dsimp only
    rw [diverged]
    rfl
  refine ⟨equation, ?_, ClosedContinuation.no_packet_of_divergence diverged⟩
  intro result after normal
  rw [equation] at normal
  cases normal

def context : Context := PacketContinuation.context ++ [⟨.ordinal, .root⟩]

/-- Another actual ordinal fits this declaration exactly when its descriptor matches the old root. -/
theorem append_agreement_iff (first second : ClosedContinuation.Packet) :
    (PacketContinuation.actualOrdinal second).1 = cast (domain_interpret .ordinal)
      ((CompletedPacketContext.snapshot first).eval
        (.root : Has PacketContinuation.context .root (.read Family.ordinal.domain))) ↔
    PacketContinuation.descriptor second = PacketContinuation.descriptor first := by
  change (PacketContinuation.actualOrdinal second).1 = PacketContinuation.descriptor first ↔ _
  rw [PacketContinuation.actualOrdinal_origin]
  rfl

/-- Both supplied receipts stay external to this forgetful snapshot. -/
def extend (first second : ClosedContinuation.Packet)
    (_linked : second.call = nextCall first.completion first.after)
    (sameRoot : PacketContinuation.descriptor second = PacketContinuation.descriptor first) :
    LawfulPackets context :=
  (CompletedPacketContext.snapshot first).snoc (f := .ordinal) (r := .root) .root
    (PacketContinuation.actualOrdinal second) ((append_agreement_iff first second).mpr sameRoot)

theorem extend_root (first second : ClosedContinuation.Packet)
    (linked : second.call = nextCall first.completion first.after)
    (sameRoot : PacketContinuation.descriptor second = PacketContinuation.descriptor first) :
    (extend first second linked sameRoot).root = PacketContinuation.descriptor first := rfl

theorem extend_lookup_old (first second : ClosedContinuation.Packet)
    (linked : second.call = nextCall first.completion first.after)
    (sameRoot : PacketContinuation.descriptor second = PacketContinuation.descriptor first)
    {family : Family} {level : Nat} {origin : Expr}
    (lookup : PacketContinuation.context[level]? = some ⟨family, origin⟩) :
    (extend first second linked sameRoot).lookup family level origin
      (Context.inclusion_append PacketContinuation.context [⟨.ordinal, .root⟩]
        level ⟨family, origin⟩ lookup) =
      (CompletedPacketContext.snapshot first).lookup family level origin lookup :=
  (CompletedPacketContext.snapshot first).lookup_snoc_old .root
    (PacketContinuation.actualOrdinal second) ((append_agreement_iff first second).mpr sameRoot) lookup

theorem extend_first (first second : ClosedContinuation.Packet)
    (linked : second.call = nextCall first.completion first.after)
    (sameRoot : PacketContinuation.descriptor second = PacketContinuation.descriptor first) :
    (extend first second linked sameRoot).lookup .ordinal 0 .root rfl = PacketContinuation.actualOrdinal first :=
  (extend_lookup_old first second linked sameRoot rfl).trans (CompletedPacketContext.snapshot_ordinal first)

theorem extend_second (first second : ClosedContinuation.Packet)
    (linked : second.call = nextCall first.completion first.after)
    (sameRoot : PacketContinuation.descriptor second = PacketContinuation.descriptor first) :
    (extend first second linked sameRoot).lookup .ordinal 1 .root rfl = PacketContinuation.actualOrdinal second :=
  (CompletedPacketContext.snapshot first).lookup_snoc_fresh .root
    (PacketContinuation.actualOrdinal second) ((append_agreement_iff first second).mpr sameRoot) rfl

theorem extend_eval_old (first second : ClosedContinuation.Packet)
    (linked : second.call = nextCall first.completion first.after)
    (sameRoot : PacketContinuation.descriptor second = PacketContinuation.descriptor first)
    {e : Expr} {sort : JSort} (typing : Has PacketContinuation.context e sort) :
    (extend first second linked sameRoot).eval (typing.weaken_append [⟨.ordinal, .root⟩]) =
      evalOperation typing PacketContinuation.returnedEnv first :=
  ((CompletedPacketContext.snapshot first).eval_snoc .root (PacketContinuation.actualOrdinal second)
    ((append_agreement_iff first second).mpr sameRoot) typing).trans
      (CompletedPacketContext.snapshot_eval first typing)

theorem extend_prefix_data (first second : ClosedContinuation.Packet)
    (linked : second.call = nextCall first.completion first.after)
    (sameRoot : PacketContinuation.descriptor second = PacketContinuation.descriptor first) :
    HEq ((extend first second linked sameRoot).take PacketContinuation.context.length).packets
      (CompletedPacketContext.snapshot first).packets :=
  (CompletedPacketContext.snapshot first).packets_take_snoc .root
    (PacketContinuation.actualOrdinal second) ((append_agreement_iff first second).mpr sameRoot)

/-- At the One1 profile, the actual second selection and advancement stay in the original fibre. -/
theorem one_one_next_ordinal (first second : ClosedContinuation.Packet)
    (linked : second.call = nextCall first.completion first.after)
    (profile : PacketContinuation.actualOrdinal first = (⟨(1 : Fin 3), (1 : Fin 3)⟩ : Packet .ordinal)) :
    PacketContinuation.actualOrdinal second = (⟨(1 : Fin 3), (2 : Fin 3)⟩ : Packet .ordinal) := by
  have index : nextIndex first.completion = 1#usize := UScalar.eq_of_val_eq (by
    change (PacketContinuation.actualOrdinal first).2.val = 1
    rw [profile]
    rfl)
  have actualIndex : second.index = 1#usize := by
    change ActualReturn.chosenIndex second.prefix.decision second.call.left second.call.right = _
    have left : second.call.left = nextIndex first.completion := congrArg ClosedContinuation.Call.left linked
    have right : second.call.right = nextIndex first.completion := congrArg ClosedContinuation.Call.right linked
    cases second.prefix.decision
    · exact right.trans index
    · exact left.trans index
  have checked := second.prefix.checked
  have rows := checked.1.2
  have input : second.call.input = .One := by rw [linked]; rfl
  rw [input] at rows
  have selected := checked.2.1
  change second.completion.collected.values.val[second.index.val]? = some second.completion.selected at selected
  rw [rows, actualIndex] at selected
  change some (dependent_payload.collection.Payload.One true) = some second.completion.selected at selected
  have payload := Option.some.inj selected
  have advanced := checked.2.2
  rw [← payload] at advanced
  exact advanced

theorem one_one_same_root (first second : ClosedContinuation.Packet)
    (linked : second.call = nextCall first.completion first.after)
    (profile : PacketContinuation.actualOrdinal first = (⟨(1 : Fin 3), (1 : Fin 3)⟩ : Packet .ordinal)) :
    PacketContinuation.descriptor second = PacketContinuation.descriptor first := by
  rw [← PacketContinuation.actualOrdinal_origin second, ← PacketContinuation.actualOrdinal_origin first,
    one_one_next_ordinal first second linked profile, profile]

end Minerva.Verification.DependentPayload.Sequential.ActualPacketContext

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualPacketContext.nextIndex' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualPacketContext.nextIndex

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualPacketContext.nextIndex_val' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualPacketContext.nextIndex_val

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualPacketContext.nextIndex_lt_four' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualPacketContext.nextIndex_lt_four

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualPacketContext.nextCall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualPacketContext.nextCall

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualPacketContext.nextCall_before' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualPacketContext.nextCall_before

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualPacketContext.nextCall_selectors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualPacketContext.nextCall_selectors

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualPacketContext.run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualPacketContext.run

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualPacketContext.run_after_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualPacketContext.run_after_first

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualPacketContext.run_of_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualPacketContext.run_of_returns

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualPacketContext.run_of_packets' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualPacketContext.run_of_packets

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualPacketContext.first_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualPacketContext.first_refusal

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualPacketContext.second_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualPacketContext.second_refusal

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualPacketContext.first_effect_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualPacketContext.first_effect_refusal

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualPacketContext.second_effect_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualPacketContext.second_effect_refusal

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualPacketContext.first_failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualPacketContext.first_failure

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualPacketContext.first_divergence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualPacketContext.first_divergence

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualPacketContext.second_failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualPacketContext.second_failure

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualPacketContext.second_divergence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualPacketContext.second_divergence

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualPacketContext.context' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualPacketContext.context

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualPacketContext.append_agreement_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualPacketContext.append_agreement_iff

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualPacketContext.extend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualPacketContext.extend

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualPacketContext.extend_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualPacketContext.extend_root

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualPacketContext.extend_lookup_old' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualPacketContext.extend_lookup_old

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualPacketContext.extend_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualPacketContext.extend_first

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualPacketContext.extend_second' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualPacketContext.extend_second

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualPacketContext.extend_eval_old' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualPacketContext.extend_eval_old

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualPacketContext.extend_prefix_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualPacketContext.extend_prefix_data

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualPacketContext.one_one_next_ordinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualPacketContext.one_one_next_ordinal

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualPacketContext.one_one_same_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualPacketContext.one_one_same_root
