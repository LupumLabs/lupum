import Minerva.Verification.Desc.PreparedCustodyNative
import Desc.PreparedCommitProgram
import Desc.Vave.Protected

/-! Exact commit/caller cuts. The native source-projected recipe, conditional
local native interpretation, generated commit, and handwritten reservation
factory adapter are distinct evidence. In particular the supplied reservation
factory is not identified with native Prepared::new/Heap by this module. -/

namespace Minerva.Verification.Desc.PreparedCustody.Handoff

open Aeneas Aeneas.Std Result affectio
open Desc.Prepared

private theorem bind_ok {A B : Type} (input : Result A) (next : A → Result B) (value : B) :
    (input >>= next) = ok value ↔ ∃ middle, input = ok middle ∧ next middle = ok value := by
  cases input <;> simp

/-- The source-projected accepted recipe has an exact field assignment, actual
generated Receipt/Store erasure, and exclusive endpoint custody. Bounds is
visible; primitive realization and entry field attachment are not manufactured. -/
theorem at_commit {Vector : Type} (input : Contact.Program)
    (accepted : Contact.check input = true) (primitives : Native.Primitives Vector)
    (prepared : desc.prepared.Prepared) (native : Native.Entry Vector)
    (fields : Entry) (fits : fields.Fits prepared) (bounds : Bounds prepared)
    (attached : native.Attaches primitives.observe fields)
    {platform : Platform} {owns : Token → Backing.Storage → Prop}
    (custody : Custody platform owns fields.cells) :
    ∃ result, Native.interpret input primitives prepared native = some (ok result) ∧
      desc.prepared.prepared_commit_extraction_root prepared =
        ok (result.receipt.value, { prepared with store := result.storeValue }) ∧
      result.Attaches primitives.observe (commit prepared fields (Entry.key_bounds fits bounds)) ∧
      Custody platform owns (commit prepared fields (Entry.key_bounds fits bounds)).cells ∧
      (commit prepared fields (Entry.key_bounds fits bounds)).store.Fits result.storeValue ∧
      (commit prepared fields (Entry.key_bounds fits bounds)).receipt.Fits result.receipt.value := by
  obtain ⟨result, nativeCall, attached, receipt, written⟩ :=
    Native.execute_refines primitives prepared native fields fits bounds attached
  refine ⟨result, ?_, ?_, attached, custody.commit fits (Entry.key_bounds fits bounds), ?_, ?_⟩
  · rw [Native.interpret_accepted input accepted, nativeCall]
  · rw [receipt, written]
    exact root_eq prepared bounds
  · rw [written]
    exact (commit_fits fits bounds).1
  · rw [receipt]
    exact (commit_fits fits bounds).2

/-- Native caller interpretation retains the exact successful Prepared middle.
The actual native preparation return/entry realization is an explicit premise;
neither source contact nor the abstract reservation laws discharge it. -/
theorem native_invoke {Vector Error : Type} (caller : Contact.Caller)
    (sourceCaller : Contact.checkCaller caller = true) (input : Contact.Program)
    (sourceCommit : Contact.check input = true) (primitives : Native.Primitives Vector)
    (prepare : Result (core.result.Result (desc.prepared.Prepared × Native.Entry Vector) Error))
    (prepared : desc.prepared.Prepared) (native : Native.Entry Vector)
    (returned : prepare = ok (.Ok (prepared, native)))
    (fields : Entry) (fits : fields.Fits prepared) (bounds : Bounds prepared)
    (attached : native.Attaches primitives.observe fields)
    {platform : Platform} {owns : Token → Backing.Storage → Prop}
    (custody : Custody platform owns fields.cells) :
    caller = Contact.caller ∧ input = Contact.program ∧
      ∃ result, Native.invoke primitives prepare = ok (.Ok result) ∧
        desc.prepared.Prepared.commit prepared =
          ok (result.receipt.value, { prepared with store := result.storeValue }) ∧
        result.Attaches primitives.observe (commit prepared fields (Entry.key_bounds fits bounds)) ∧
        Custody platform owns (commit prepared fields (Entry.key_bounds fits bounds)).cells := by
  obtain ⟨result, call, attached, generated, conserved⟩ :=
    Native.execute_custody primitives prepared native fields fits bounds attached custody
  refine ⟨Contact.checkCaller_sound caller sourceCaller, Contact.check_sound input sourceCommit,
    result, ?_, generated, attached, conserved⟩
  rw [Native.invoke_middle primitives prepare prepared native returned, call]
  rfl

/-- A successful handwritten factory-adapter call exposes the exact Prepared
middle returned by the actual generated factory. Its full ordinary Receipt is
retained through `back (.Ok written)`, including both displaced buffers. -/
theorem factory_middle {R E : Type} (reserve : desc.prepared.Reservation R E)
    (law : ReservationContents reserve) (store : desc.Store) (wf : _root_.Desc.Wf store)
    (request : _root_.Desc.Request) (owner : desc.Handle) (empty : request.env = Slice.new Bool)
    (limits : desc.prepared.Limits) (storage next : R)
    (receipt : desc.prepared.Receipt) (after : desc.Store)
    (called : (Desc.Vave.Protected.factory reserve).invoke storage store request.program owner limits =
      ok (.Ok receipt, next, after)) :
    ∃ prepared before,
      ∃ back : core.result.Result desc.prepared.Prepared (desc.prepared.PrepareError E) → desc.Store,
      ∃ ready : Ready prepared ⟨owner, before⟩ request,
      desc.prepared.prepared_factory_extraction_root reserve store request.program owner
        request.env limits storage = ok (.Ok prepared, back, next) ∧
      desc.prepared.Prepared.commit prepared =
        ok (receipt, { prepared with store := committed prepared }) ∧
      receipt = retained prepared ready.bounds ∧
      after = back (.Ok { prepared with store := committed prepared }) ∧
      after = committed prepared := by
  unfold Desc.Vave.Protected.factory at called
  obtain ⟨⟨construction, back, provider⟩, constructed, called⟩ := (bind_ok _ _ _).mp called
  simp only [uncurry] at called
  cases construction with
  | Err reason => simp at called
  | Ok prepared =>
    rw [← empty] at constructed
    obtain ⟨before, _, ready, writeback⟩ :=
      factory_ready reserve law store wf request owner limits storage provider prepared back constructed
    simp only [commit_eq prepared ready.bounds, bind_tc_ok] at called
    cases called
    exact ⟨prepared, before, back, ready, constructed, commit_eq prepared ready.bounds,
      rfl, rfl, by simp only [writeback, factoryWriteback]⟩

/-- Ready adds semantic handoff to the exact commit cut; Bounds alone supplies
only index safety. Retained native frames are a separate entry-custody premise. -/
theorem ready_observations {prepared : desc.prepared.Prepared} {origin : _root_.Desc.Claim}
    {request : _root_.Desc.Request} (ready : Ready prepared origin request) :
    desc.prepared.prepared_commit_extraction_root prepared =
      ok (retained prepared ready.bounds, { prepared with store := committed prepared }) ∧
    desc.Store.run prepared.store request.program origin.handle request.env =
      ok (.Ok ((retained prepared ready.bounds).outcome,
        (retained prepared ready.bounds).owner), committed prepared) ∧
    (retained prepared ready.bounds).retired_state = origin.state ∧
    (retained prepared ready.bounds).retired_trace = prepared.store.trace := by
  refine ⟨root_eq prepared ready.bounds, ?_, ready.retired_state, rfl⟩
  rw [← ready.correspondence, commit_eq prepared ready.bounds]
  rfl

/-- Horatio's actual typed-source projection decodes to the interpreted moves. -/
theorem source_commit_checked : Contact.check _root_.Desc.PreparedCommitProgram.program = true := by
  decide

/-- The native source projection retains the same Prepared and ordinary Receipt,
including the explicit administrative-denial route. -/
theorem source_caller_checked : Contact.checkCaller _root_.Desc.PreparedCommitProgram.caller = true := by
  decide

/-- The final contact theorem consumes both generated checked descriptors. The
actual preparation return and per-field native entry interpretation remain
premises; a projected source program does not establish native Heap adequacy. -/
theorem source_invoke {Vector Error : Type} (primitives : Native.Primitives Vector)
    (prepare : Result (core.result.Result (desc.prepared.Prepared × Native.Entry Vector) Error))
    (prepared : desc.prepared.Prepared) (native : Native.Entry Vector)
    (returned : prepare = ok (.Ok (prepared, native)))
    (fields : Entry) (fits : fields.Fits prepared) (bounds : Bounds prepared)
    (attached : native.Attaches primitives.observe fields)
    {platform : Platform} {owns : Token → Backing.Storage → Prop}
    (custody : Custody platform owns fields.cells) :
    ∃ result, Native.invoke primitives prepare = ok (.Ok result) ∧
      desc.prepared.Prepared.commit prepared =
        ok (result.receipt.value, { prepared with store := result.storeValue }) ∧
      result.Attaches primitives.observe (commit prepared fields (Entry.key_bounds fits bounds)) ∧
      Custody platform owns (commit prepared fields (Entry.key_bounds fits bounds)).cells := by
  exact (native_invoke _root_.Desc.PreparedCommitProgram.caller source_caller_checked
    _root_.Desc.PreparedCommitProgram.program source_commit_checked primitives prepare prepared native
    returned fields fits bounds attached custody).2.2

end Minerva.Verification.Desc.PreparedCustody.Handoff

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Handoff.at_commit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Handoff.at_commit

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Handoff.native_invoke' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Handoff.native_invoke

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Handoff.factory_middle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Handoff.factory_middle

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Handoff.ready_observations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Handoff.ready_observations

/-- info: 'Desc.PreparedCommitProgram.program' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.PreparedCommitProgram.program

/-- info: 'Desc.PreparedCommitProgram.caller' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.PreparedCommitProgram.caller

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Handoff.source_commit_checked' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Handoff.source_commit_checked

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Handoff.source_caller_checked' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Handoff.source_caller_checked

/-- info: 'Minerva.Verification.Desc.PreparedCustody.Handoff.source_invoke' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedCustody.Handoff.source_invoke
