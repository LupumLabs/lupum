import Minerva.Verification.ReceiptLetJoin
import Minerva.Verification.Vave.ReceiptIndexedBindExamples

/-! Controls for contraction, shared issuance and generated receipt reads. -/

namespace Minerva.Verification.ReceiptLetJoin.Examples

open Aeneas Aeneas.Std issy_lifecycle shared_bounds
open Issy.SharedBoundsFutureCore
open affectio vav_core vave.continuation.sequence

variable {frame : List Issuance}

private def fromCall {D : Type} (c : CallSite frame) (i : CallReceipt frame) (_ : D) : Prop :=
  issue CallSite.invoke c = .ok i

private def held (i : CallReceipt frame) := payload i.reply.invocation.canonical

private def next (i : CallReceipt frame) := Issy.SharedBoundsFollowup.followupRequest i.reply.invocation

private def forget (_ : Bool) : Unit := ()

private def enabled : Query (CallReceipt frame) Unit (fun i => Payload i.reply.invocation.canonical)
    (fun _ => Request) :=
  followup.subst fun _ => true

/-- Two different duplicable inputs contract. Each original witness runs the
whole join on the same actual call and returns its complete dependent fields. -/
theorem coalesced_shared_middle (c : CallSite frame) :
    let i := c.issued
    false ≠ true ∧ forget false = forget true ∧
    (∀ d : Bool, fromCall c i d ∧ (enabled.subst forget).run i d = some (held i, next i)) ∧
    JointImage forget (fromCall c) (enabled.subst forget) i () (held i) (next i) ∧
    ImageJoin forget (fromCall c) (enabled.subst forget) enabled i () (held i) (next i) := by
  dsimp only
  have accepts (d : Bool) : (enabled.subst forget).run c.issued d = some (held c.issued, next c.issued) :=
    (Query.run_subst ..).trans ((Query.run_subst ..).trans (followup_read c.issued))
  have source : JointImage forget (fromCall c) (enabled.subst forget) c.issued ()
      (held c.issued) (next c.issued) := ⟨false, c.issue_exact, rfl, accepts false⟩
  exact ⟨by decide, rfl, fun d => ⟨c.issue_exact, accepts d⟩, source,
    (substitution_exact ..).mp source⟩

private def splitArms : Query (CallReceipt frame) Bool (fun i => Payload i.reply.invocation.canonical)
    (fun _ => Request) where
  left := .branch .data .absent followup.left
  right := .branch .data followup.right .absent
  qualify := (enabled.subst forget).qualify

/-- Only the false branch admits the left read. Only true admits the right.
Their target fields pass the actual followup qualification. -/
theorem contraction_creates_join (c : CallSite frame) :
    let i := c.issued
    ImageJoin forget (fromCall c) splitArms enabled i () (held i) (next i) ∧
    ¬ JointImage forget (fromCall c) splitArms i () (held i) (next i) := by
  dsimp only
  have eligibility := ((enabled.run_iff c.issued () _ _).mp ((Query.run_subst ..).trans (followup_read c.issued))).2.2
  refine ⟨⟨⟨false, c.issue_exact, rfl, rfl⟩, ⟨true, c.issue_exact, rfl, rfl⟩, eligibility⟩, ?_⟩
  rintro ⟨d, _, _, run⟩
  have both := (splitArms.run_iff ..).mp run
  cases d
  · have impossible := both.2.1
    change none = some _ at impossible
    cases impossible
  · have impossible := both.1
    change none = some _ at impossible
    cases impossible

/-- Both reads can use the very same receipt and duplicable witness. Closing
the qualification still prevents an eligible target triple. -/
theorem ineligible_shared_middle (c : CallSite frame) :
    let i := c.issued
    let target := followup.subst (fun _ : Unit => false)
    let source := target.subst forget
    ArmImage forget (fromCall c) source.left i () (held i) ∧
    ArmImage forget (fromCall c) source.right i () (next i) ∧
    ¬ ImageJoin forget (fromCall c) source target i () (held i) (next i) := by
  refine ⟨⟨false, c.issue_exact, rfl, rfl⟩, ⟨false, c.issue_exact, rfl, rfl⟩, ?_⟩
  rintro ⟨_, _, check, found, _⟩
  change none = some _ at found
  cases found

private def rootOwner (wide : Bool) : State :=
  ⟨⟨⟨⟨3#u32, if wide then 7#u32 else 6#u32⟩⟩, ⟨⟨1#u32, 2#u32⟩⟩, ⟨2#u32⟩⟩,
    by cases wide <;> constructor <;> unfold Issy.BoundsObservation.Valid <;> decide⟩

private def first : Request := ⟨.Left, 3#u32, 8#u32, 11#u32⟩
private def second : Request := ⟨.Left, 4#u32, 1#u32, 13#u32⟩

private theorem supplied (wide : Bool) :
    shared_bounds_client.issue 3#u32 (if wide then 7#u32 else 6#u32) 1#u32 2#u32 2#u32 =
      .ok (.Ok (rootOwner wide).val) := by
  rw [Issy.SharedBoundsGenerated.issue_complete]
  cases wide <;> rfl

private def entry (wide : Bool) : Issuance :=
  ⟨3#u32, if wide then 7#u32 else 6#u32, 1#u32, 2#u32, 2#u32, rootOwner wide, supplied wide⟩

private def siteAt (frame : List Issuance) (position : Fin frame.length) : CallSite frame where
  position := position
  prior := [(first, Issy.SharedBoundsGenerated.complete frame[position].root.val first)]
  current := afterCall frame[position].root first
  reached := .cons (actual_step _ _) (.nil _)
  request := second

/-- Two recorded initial owners reach the same current owner. -/
private def site (wide : Bool) : CallSite [entry false, entry true] :=
  siteAt _ (if wide then 1 else 0)

private theorem different_receipts : (site false).issued ≠ (site true).issued := by
  intro same
  have upper := congrArg (fun i : CallReceipt _ => i.site.root.val.left.pair.right.val) same
  exact (by decide : (6 : Nat) ≠ 7) upper

/-- The same command on the same current owner returns exactly the same
complete reply. Both own joins succeed. Importing the second issuance as
the first caller's left or joined witness fails. -/
theorem equal_returns_crossed_issuer :
    let c := site false
    let d := site true
    let i := c.issued
    let j := d.issued
    shared_bounds_client.issue 3#u32 6#u32 1#u32 2#u32 2#u32 = .ok (.Ok c.root.val) ∧
    shared_bounds_client.issue 3#u32 7#u32 1#u32 2#u32 2#u32 = .ok (.Ok d.root.val) ∧
    c.current = d.current ∧ c.request = d.request ∧ c.prior.length = d.prior.length ∧
    i.reply = j.reply ∧ i ≠ j ∧
    dependentLet (issue CallSite.invoke c) followup true = .ok (some ⟨i, held i, next i⟩) ∧
    dependentLet (issue CallSite.invoke d) followup true = .ok (some ⟨j, held j, next j⟩) ∧
    ¬ ArmImage forget (fromCall c) (enabled.subst forget).left j () (held j) ∧
    ¬ JointImage forget (fromCall c) (enabled.subst forget) j () (held j) (next j) := by
  dsimp only
  have foreign {x : Bool} : ¬ fromCall (site false) (site true).issued x := fun found =>
    different_receipts (Result.ok.inj ((site false).issue_exact.symm.trans found))
  exact ⟨supplied false, supplied true, rfl, rfl, rfl, rfl, different_receipts,
    (followup_let _).1, (followup_let _).1, fun ⟨_, h, _⟩ => foreign h,
    fun ⟨_, h, _⟩ => foreign h⟩

private def twinFrame := [entry false, entry false]

private def twinRegistry : Registration twinFrame Bool (fun _ => entry false) where
  position := fun id => if id then ⟨1, by decide⟩ else ⟨0, by decide⟩
  unique := by
    intro a b same
    cases a <;> cases b <;> first | rfl | cases (by simpa using congrArg Fin.val same : False)
  recorded := by intro id; cases id <;> rfl

/-- Two positions have identical complete issuance data, roots, histories,
requests and replies. Both legitimate joins succeed. Each crossed join fails. -/
theorem identical_issuance_inputs_crossed_positions :
    let c := siteAt twinFrame (twinRegistry.position false)
    let d := siteAt twinFrame (twinRegistry.position true)
    twinFrame[c.position] = twinFrame[d.position] ∧ c.root = d.root ∧ c.prior = d.prior ∧
    c.current = d.current ∧ c.request = d.request ∧ c.issued.reply = d.issued.reply ∧
    c.issued ≠ d.issued ∧
    JointImage forget (fromCall c) (enabled.subst forget) c.issued () (held c.issued) (next c.issued) ∧
    JointImage forget (fromCall d) (enabled.subst forget) d.issued () (held d.issued) (next d.issued) ∧
    ¬ JointImage forget (fromCall c) (enabled.subst forget) d.issued () (held d.issued) (next d.issued) ∧
    ¬ JointImage forget (fromCall d) (enabled.subst forget) c.issued () (held c.issued) (next c.issued) := by
  dsimp only
  let c := siteAt twinFrame (twinRegistry.position false)
  let d := siteAt twinFrame (twinRegistry.position true)
  have different : c.issued ≠ d.issued :=
    (registered_issuances twinRegistry Bool.false_ne_true c d rfl rfl).2.2
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, different, (coalesced_shared_middle c).2.2.2.1,
    (coalesced_shared_middle d).2.2.2.1, ?_, ?_⟩
  · exact fun ⟨_, cross, _⟩ => different (Result.ok.inj (c.issue_exact.symm.trans cross))
  · exact fun ⟨_, cross, _⟩ => different (Result.ok.inj (d.issue_exact.symm.trans cross)).symm

/-- Entered domain refusal preserves the exact lower word and returned owner
for Issy's followup. The outer failure and divergence have no joined row. -/
theorem refusal_payload_and_outer_failure :
    let c := site false
    let i := c.issued
    i.reply.invocation.canonical = .Err ⟨3#u32⟩ ∧
    (next i).payload = 3#u32 ∧
    (∃ secondReply : Reply, SharedBounds.invoke i.reply.owner (next i) = .ok secondReply ∧
      SharedBounds.invoke_with_followup c.current.val c.request =
        .ok ⟨i.reply.invocation, secondReply.invocation, secondReply.owner⟩) ∧
    dependentLet (.fail .panic) (followup (frame := [entry false, entry true])) true = .fail .panic ∧
    dependentLet .div (followup (frame := [entry false, entry true])) true = .div := by
  exact ⟨rfl, rfl, (followup_let _).2, rfl, rfl⟩

private def capture (i : CallReceipt frame) : Bool :=
  let word := match i.reply.invocation.canonical with
    | .Ok saved => saved
    | .Err refusal => refusal.previous_lower
  word.val % 2 == 1

private def useLast (i : CallReceipt frame) : Bool :=
  match i.reply.invocation.canonical with
  | .Ok _ => false
  | .Err _ => true

private def fieldOffset (b : Bool) : Usize := if b then 1#usize else 0#usize

private abbrev native := Vave.ReceiptIndexedBind.Examples.invoker

private def replaySite {bit last : Bool} (r : Vave.ReceiptIndexedBind.Examples.Replay false bit last) :
    TailSite native where
  prepared := r.start.prepared
  entry := r.start.attempted
  start := r.start
  before := _
  prior := []
  added := [r.first]
  paused := r.paused
  middle := r.middle
  ordinal := 0#usize
  limits := Vave.ReceiptIndexedBind.Examples.small
  initial := ()
  final := ()
  reason := .PrefixLimit
  attempts := 2
  startAt := r.startCut
  reached := r.pauseRun

private theorem replay_receipt {bit last : Bool} (replay : Vave.ReceiptIndexedBind.Examples.Replay false bit last) :
    ∃ r : TailReceipt native, r.site.prepared = replay.start.prepared ∧ r.site.start = replay.start ∧
      r.site.paused = replay.paused ∧ r.site.history = [replay.first] ∧
      r.site.ordinal = 0#usize ∧ r.reply = replay.value :=
  ⟨⟨replaySite replay, replay.value, replay.read⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- At this caller-selected resume the zero ordinal is the first actual
invocation of the factory at the original limit and provider state. -/
theorem selected_resume_producer (bit last : Bool) :
    ∃ r : Vave.ReceiptIndexedBind.Examples.Replay false bit last,
      let s := replaySite r
      s.reason = .PrefixLimit ∧ s.attempts = 2 ∧
      ∃ after, native.invoke () s.before (Desc.Source.primitive .Append bit) r.start.attempted
        Vave.ReceiptIndexedBind.Examples.small = .ok (.Ok r.value.witness, (), after) := by
  obtain ⟨r⟩ := Vave.ReceiptIndexedBind.Examples.native_field_pause_resume false bit last
  let i : TailReceipt native := ⟨replaySite r, r.value, r.read⟩
  obtain ⟨offset, atCall, before, after, current, nextProvider, program, position, _, _, prefixRun, _, pending, called⟩ :=
    (producing_call i).mpr (Nat.zero_le _)
  have zero : offset = 0 := by simpa [i, replaySite] using position.symm
  subst offset
  refine ⟨r, rfl, rfl, after, ?_⟩
  cases prefixRun with
  | zero =>
    cases Result.ok.inj (r.firstPending.symm.trans pending)
    exact called

private def retrySite {bit last : Bool} (r : Vave.ReceiptIndexedBind.Examples.Replay false bit last) :
    TailSite native where
  prepared := r.start.prepared
  entry := _
  start := r.paused
  before := r.middle
  prior := [r.first]
  added := []
  paused := r.paused
  middle := r.middle
  ordinal := 0#usize
  limits := Vave.ReceiptIndexedBind.Examples.small
  initial := ()
  final := ()
  reason := .PrefixLimit
  attempts := 1
  startAt := r.cut
  reached := by
    have law : Vave.Sequence.InvocationLaw native := by
      apply Vave.Sequence.factory_law
      constructor <;> intro initial count values next call <;> cases call <;> rfl
    obtain ⟨_, tail, _, _, pending, _, denied⟩ := Vave.ReceiptIndexedBind.prefix_pause_calls law r.pauseRun
    obtain ⟨count, size, countValue, _⟩ := Vave.Sequence.compiled_count _ r.cut.compiled
    have active := (r.pauseRun.end_at _ _ [] r.startCut).2
    exact .denied _ _ _ count tail _ _ .PrefixLimit (r.cut.prepared_eq ▸ size)
      (by change r.paused.next.val < count.val; omega) pending denied

/-- A generated preparation retry starts with one recorded append and returns
the same residual and store after one denied attempt. Its ordinal-zero record
remains readable. The selected retry has no producing call for that ordinal. -/
theorem denied_retry_retains_record (bit last : Bool) :
    ∃ r : Vave.ReceiptIndexedBind.Examples.Replay false bit last,
      let s := retrySite r
      let i : TailReceipt native := ⟨s, r.value, r.read⟩
      s.start = r.paused ∧ s.paused = r.paused ∧ s.prior = [r.first] ∧ s.added = [] ∧
      s.history = [r.first] ∧ s.reason = .PrefixLimit ∧ s.attempts = 1 ∧
      Residual.resume_with native s.start s.before s.limits s.initial =
        .ok (.Paused .PrefixLimit s.paused, r.middle, ()) ∧
      s.prior[s.ordinal.val]? = some i.reply.witness ∧
      Journal.receipt s.start.journal s.ordinal = .ok (some i.reply.witness) ∧
      Residual.record_for_tail s.start s.ordinal = .ok (some i.reply) ∧
      readAt s 0#usize = .ok (some ⟨i, r.first, .ok (some bit)⟩) ∧ ¬ EnteredHere i := by
  obtain ⟨r⟩ := Vave.ReceiptIndexedBind.Examples.native_field_pause_resume false bit last
  let s := retrySite r
  let i : TailReceipt native := ⟨s, r.value, r.read⟩
  have old : s.ordinal.val < s.prior.length := by change 0 < 1; decide
  obtain ⟨found, journal, record⟩ := retained_record i old
  have word : get_record i.reply 0#usize = .ok (some bit) := r.observes.get 0#usize
  have own := readAt_ok i word
  have witness : i.reply.witness = r.first := r.observes.witness
  rw [witness] at own
  exact ⟨r, rfl, rfl, rfl, rfl, rfl, rfl, rfl, s.reached.emitted, found, journal, record, own,
    fun here => (Nat.not_le.mpr old) ((producing_call i).mp here)⟩

/-- Specialize the generated Vave source to the parity of Issy's exact
canonical word. The short Vav record has the word bit and its complement.
The native tail consumes its first field on success and its last on refusal. -/
theorem issued_word_native_join (c : CallSite frame) :
    let i := c.issued
    let bit := capture i
    let last := useLast i
    let selected := Vave.ReceiptIndexedBind.Examples.operand false bit last
    dependentLet (issue CallSite.invoke c) followup true = .ok (some ⟨i, held i, next i⟩) ∧
    ∃ (replay : Vave.ReceiptIndexedBind.Examples.Replay false bit last) (r : TailReceipt native),
      r.site.start = replay.start ∧ r.site.paused = replay.paused ∧
      r.site.history = [replay.first] ∧ r.site.ordinal = 0#usize ∧
      r.reply = replay.value ∧ r.reply.witness = replay.first ∧
      readThrough c r.site (fun j => fieldOffset (useLast j)) =
        .ok (some ⟨i, (held i, next i), ⟨r, replay.first, .ok (some selected)⟩⟩) ∧
      Prepared.selected replay.paused.prepared 0#usize replay.first = .ok selected ∧
      Vave.ReceiptIndexedBind.Examples.invoker.invoke () replay.middle
        (Desc.Source.primitive .Append selected) replay.paused.attempted
        Vave.ReceiptIndexedBind.Examples.large = .ok (.Ok replay.second, (), replay.after) := by
  dsimp only
  let bit := capture c.issued
  let last := useLast c.issued
  obtain ⟨replay⟩ := Vave.ReceiptIndexedBind.Examples.native_field_pause_resume false bit last
  obtain ⟨r, _, start, paused, history, ordinal, value⟩ := replay_receipt replay
  have word : get_record r.reply (fieldOffset last) =
      .ok (some (Vave.ReceiptIndexedBind.Examples.operand false bit last)) := by
    rw [value]
    exact (replay.observes.get _).trans (by cases last <;> rfl)
  have witness : r.reply.witness = replay.first := value ▸ replay.observes.witness
  refine ⟨(followup_let _).1, replay, r, start, paused, history, ordinal, value,
    witness, ?_, replay.selected, replay.secondCall⟩
  rw [← witness]
  exact readThrough_ok c r (fun j => fieldOffset (useLast j)) word

private theorem same_first {bit left right : Bool}
    (a : Vave.ReceiptIndexedBind.Examples.Replay false bit left)
    (b : Vave.ReceiptIndexedBind.Examples.Replay false bit right) : a.first = b.first := by
  obtain ⟨p, _, created, committed⟩ := a.commit
  obtain ⟨q, _, created', committed'⟩ := b.commit
  have prepared : p = q :=
    core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok.inj (created.symm.trans created')))
  subst q
  exact congrArg Prod.fst (Result.ok.inj (committed.symm.trans committed'))

/-- Two generated runs from the same initial store commit the same first
append. Their source programs use different tail selectors. Both local
lookups succeed with identical receipt and fields. Crossing the sources fails. -/
theorem equal_native_receipt_crossed_source :
    ∃ i j : TailReceipt native, i.site.prepared.source ≠ j.site.prepared.source ∧
      i.site.ordinal = 0#usize ∧ j.site.ordinal = 0#usize ∧ i.reply.witness = j.reply.witness ∧
      Vave.ReceiptIndexedBind.Observes i.reply i.reply.witness [true, false] ∧
      Vave.ReceiptIndexedBind.Observes j.reply j.reply.witness [true, false] ∧
      readAt i.site 0#usize = .ok (some ⟨i, i.reply.witness, .ok (some true)⟩) ∧
      readAt j.site 0#usize = .ok (some ⟨j, j.reply.witness, .ok (some true)⟩) ∧
      readAt i.site 0#usize ≠ .ok (some ⟨j, j.reply.witness, .ok (some true)⟩) := by
  obtain ⟨a⟩ := Vave.ReceiptIndexedBind.Examples.native_field_pause_resume false true false
  obtain ⟨b⟩ := Vave.ReceiptIndexedBind.Examples.native_field_pause_resume false true true
  obtain ⟨i, plan, _, _, _, ordinal, value⟩ := replay_receipt a
  obtain ⟨j, plan', _, _, _, ordinal', value'⟩ := replay_receipt b
  have different : i.site.prepared.source ≠ j.site.prepared.source := by
    rw [plan, plan', a.startSource, b.startSource]
    intro same
    have sizes := congrArg (fun s : owned.sequence.Captured =>
      s.program.source.tails.val.map (fun tail => tail.consumer.nonempty.bytes.val.length)) same
    exact (by decide : ([13] : List Nat) ≠ [20]) sizes
  have left : Vave.ReceiptIndexedBind.Observes i.reply i.reply.witness [true, false] := by
    rw [value, a.observes.witness]
    exact a.observes
  have right : Vave.ReceiptIndexedBind.Observes j.reply j.reply.witness [true, false] := by
    rw [value', b.observes.witness]
    exact b.observes
  have same : i.reply.witness = j.reply.witness := by
    rw [value, value', a.observes.witness, b.observes.witness]
    exact same_first a b
  exact ⟨i, j, different, ordinal, ordinal', same, left, right, readAt_ok i (left.get 0#usize),
    readAt_ok j (right.get 0#usize), readAt_other_source i j (left.get 0#usize) different _ _⟩

end Minerva.Verification.ReceiptLetJoin.Examples

/-- info: 'Minerva.Verification.ReceiptLetJoin.Examples.coalesced_shared_middle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.Examples.coalesced_shared_middle

/-- info: 'Minerva.Verification.ReceiptLetJoin.Examples.contraction_creates_join' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.Examples.contraction_creates_join

/-- info: 'Minerva.Verification.ReceiptLetJoin.Examples.ineligible_shared_middle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.Examples.ineligible_shared_middle

/-- info: 'Minerva.Verification.ReceiptLetJoin.Examples.equal_returns_crossed_issuer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.Examples.equal_returns_crossed_issuer

/-- info: 'Minerva.Verification.ReceiptLetJoin.Examples.refusal_payload_and_outer_failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.Examples.refusal_payload_and_outer_failure

/-- info: 'Minerva.Verification.ReceiptLetJoin.Examples.issued_word_native_join' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.Examples.issued_word_native_join

/-- info: 'Minerva.Verification.ReceiptLetJoin.Examples.equal_native_receipt_crossed_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.Examples.equal_native_receipt_crossed_source

/-- info: 'Minerva.Verification.ReceiptLetJoin.Examples.identical_issuance_inputs_crossed_positions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.Examples.identical_issuance_inputs_crossed_positions

/-- info: 'Minerva.Verification.ReceiptLetJoin.Examples.selected_resume_producer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.Examples.selected_resume_producer

/-- info: 'Minerva.Verification.ReceiptLetJoin.Examples.denied_retry_retains_record' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptLetJoin.Examples.denied_retry_retains_record
