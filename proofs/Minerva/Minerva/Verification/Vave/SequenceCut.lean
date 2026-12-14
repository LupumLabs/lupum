import Minerva.Verification.Vave.SequenceSource
import Desc.Vave.Preparation
import Desc.Vave.Record

/-! Actual upfront construction and initialized receipt cuts. -/

open Aeneas Aeneas.Std Result ControlFlow WP affectio vav_core
open vave.continuation.sequence

namespace Minerva.Verification.Vave.Sequence

/-- Only logical empty contents are promised by successful upfront reservations. -/
structure StorageContents {S : Type} (storage : Storage S) : Prop where
  alternatives : ∀ initial count values next,
    storage.alternatives initial count = ok (.Ok values, next) → values.val = []
  receipts : ∀ initial count values next,
    storage.receipts initial count = ok (.Ok values, next) → values.val = []

def compiledTail (tail : owned.sequence.Tail) : Alternatives :=
  ⟨Desc.Source.primitive tail.operation false, Desc.Source.primitive tail.operation true⟩

def Compiled (prepared : Prepared) : Prop :=
  CapturedScoped prepared.source ∧
    prepared.source.program.source.tails.val.length + 1 ≤ Usize.max ∧
    prepared.tails.val = prepared.source.program.source.tails.val.map compiledTail ∧
    ∃ bit, owned.sequence.Captured.first prepared.source =
      ok (prepared.source.program.source.first.operation, bit) ∧
      prepared.first = Desc.Source.primitive prepared.source.program.source.first.operation bit

def JournalAt (journal : Journal) (receipts : List desc.prepared.Receipt) (count : Nat) : Prop :=
  receipts.length ≤ count ∧ journal.filled.val = receipts.length ∧
    journal.slots.val = receipts.map some ++ List.replicate (count - receipts.length) none

theorem journal_length {journal : Journal} {receipts : List desc.prepared.Receipt} {count : Nat}
    (shape : JournalAt journal receipts count) : journal.slots.val.length = count := by
  obtain ⟨bound, _, contents⟩ := shape
  simp only [contents, List.length_append, List.length_map, List.length_replicate]
  omega

theorem journal_initialized_loop (count : Usize)
    (slots : alloc.vec.Vec (Option desc.prepared.Receipt)) (empty : slots.val = []) :
    ∃ after, Journal.new_with_loop count slots 0#usize = ok after ∧
      after.val = List.replicate count.val none := by
  unfold Journal.new_with_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat
    (inv := fun q => q.2.val ≤ count.val ∧ q.1.val = List.replicate q.2.val none)
    (measure := fun q => count.val - q.2.val)
  · rintro ⟨current, index⟩ ⟨position, same⟩
    dsimp only at position same ⊢
    by_cases within : index.val < count.val
    · have test : index < count := within
      have room : current.val.length < Usize.max := by
        have maximum := count.hmax
        simp only [same, List.length_replicate]
        scalar_tac
      obtain ⟨after, pushed, appended⟩ := Desc.vec_push current none room
      obtain ⟨next, advanced, distance⟩ := spec_imp_exists
        (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
      have distance : next.val = index.val + 1 := by simpa using distance
      simp only [Journal.new_with_loop.body, test, if_true, pushed, advanced,
        bind_tc_ok, spec_ok]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      simpa only [same, distance, List.replicate_add, List.replicate_one] using appended
    · have test : ¬ index < count := within
      simp only [Journal.new_with_loop.body, test, if_false, spec_ok]
      have last : index.val = count.val := by omega
      simpa only [last] using same
  · exact ⟨by simp, by simpa using empty⟩

theorem journal_denial {S : Type} (storage : Storage S) (count : Usize)
    (initial next : S) (error : alloc.collections.TryReserveError)
    (denied : storage.receipts initial count = ok (.Err error, next)) :
    Journal.new_with storage count initial = ok (.Err error, next) := by
  simp [Journal.new_with, denied, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

theorem journal_created {S : Type} (storage : Storage S) (law : StorageContents storage)
    (count : Usize) (initial next : S) (slots : alloc.vec.Vec (Option desc.prepared.Receipt))
    (reserved : storage.receipts initial count = ok (.Ok slots, next)) :
    ∃ journal, Journal.new_with storage count initial = ok (.Ok journal, next) ∧
      JournalAt journal [] count.val := by
  obtain ⟨after, initialized, contents⟩ := journal_initialized_loop count slots
    (law.receipts initial count slots next reserved)
  refine ⟨⟨after, 0#usize⟩, ?_, ?_⟩
  · simp [Journal.new_with, reserved, core.result.Result.Insts.CoreOpsTry.branch, initialized]
  · exact ⟨by simp, by simp, by simpa using contents⟩

theorem prepared_denial {S : Type} (storage : Storage S)
    (source : owned.sequence.Captured) (initial next : S) (error : alloc.collections.TryReserveError)
    (denied : storage.alternatives initial (alloc.vec.Vec.len source.program.source.tails) =
      ok (.Err error, next)) :
    Prepared.new_with storage source initial = ok (.Err ⟨error, source⟩, next) := by
  simp [Prepared.new_with, vav.owned.sequence.Captured.impl.program,
    vav.owned.sequence.Program.impl.source, owned.sequence.Captured.impl.program,
    owned.sequence.Program.impl.source, denied]

theorem start_denial {S I E : Type} (storage : Storage S)
    (invoker : vave.continuation.protected.Invoker I E) (prepared : Prepared)
    (store : desc.Store) (attempted : desc.Handle) (limits : desc.prepared.Limits)
    (count : Usize) (initial next : S) (provider : I) (error : alloc.collections.TryReserveError)
    (size : Prepared.invocations prepared = ok count)
    (denied : storage.receipts initial count = ok (.Err error, next)) :
    Prepared.start_backed storage invoker prepared store attempted limits initial provider =
      ok (.Err ⟨error, prepared, attempted⟩, store, next, provider) := by
  simp [Prepared.start_backed, size, journal_denial storage count initial next error denied]


set_option backward.isDefEq.respectTransparency false in
theorem alternatives_loop (source : owned.sequence.Captured) (count : Usize)
    (values : alloc.vec.Vec Alternatives) (empty : values.val = [])
    (size : count.val = source.program.source.tails.val.length) :
    ∃ after, Prepared.new_with_loop source count values 0#usize = ok after ∧
      after.val = source.program.source.tails.val.map compiledTail := by
  unfold Prepared.new_with_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat
    (inv := fun q => q.2.val ≤ count.val ∧
      q.1.val = (source.program.source.tails.val.take q.2.val).map compiledTail)
    (measure := fun q => count.val - q.2.val)
  · rintro ⟨current, index⟩ ⟨position, contents⟩
    dsimp only at position contents ⊢
    by_cases within : index.val < count.val
    · have test : index < count := within
      have indexBound : index.val < source.program.source.tails.val.length := by omega
      have fetched := Desc.vec_index source.program.source.tails index indexBound
      have currentLength : current.val.length = index.val := by
        simp only [contents, List.length_map, List.length_take]
        exact Nat.min_eq_left (by omega)
      have room : current.val.length < Usize.max := by
        have maximum := count.hmax
        rw [currentLength]
        scalar_tac
      obtain ⟨after, pushed, appended⟩ := Desc.vec_push current
        (compiledTail source.program.source.tails.val[index.val]) room
      obtain ⟨next, advanced, distance⟩ := spec_imp_exists
        (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
      have distance : next.val = index.val + 1 := by simpa using distance
      simp only [compiledTail] at pushed
      simp only [Prepared.new_with_loop.body, test, if_true,
        vav.owned.sequence.Captured.impl.program, owned.sequence.Captured.impl.program,
        vav.owned.sequence.Program.impl.source, owned.sequence.Program.impl.source,
        vav.owned.sequence.Tail.impl.operation, owned.sequence.Tail.impl.operation,
        fetched, Desc.Vave.primitive_eq, bind_tc_ok, pushed, advanced, spec_ok]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [distance, List.take_succ_eq_append_getElem indexBound, List.map_append]
      simpa only [contents, List.map_cons, List.map_nil] using appended
    · have test : ¬ index < count := within
      simp only [Prepared.new_with_loop.body, test, if_false, spec_ok]
      have last : index.val = source.program.source.tails.val.length := by omega
      simpa only [last, List.take_length] using contents
  · exact ⟨by simp, by simpa using empty⟩

theorem prepared_created {S : Type} (storage : Storage S) (law : StorageContents storage)
    (source : owned.sequence.Captured) (scope : CapturedScoped source)
    (room : source.program.source.tails.val.length + 1 ≤ Usize.max)
    (initial next : S) (values : alloc.vec.Vec Alternatives)
    (reserved : storage.alternatives initial (alloc.vec.Vec.len source.program.source.tails) =
      ok (.Ok values, next)) :
    ∃ prepared, Prepared.new_with storage source initial = ok (.Ok prepared, next) ∧
      Compiled prepared ∧ prepared.source = source := by
  obtain ⟨bit, firstCall⟩ := first_total source scope
  obtain ⟨tails, generated, contents⟩ := alternatives_loop source
    (alloc.vec.Vec.len source.program.source.tails) values
    (law.alternatives _ _ _ _ reserved) rfl
  refine ⟨⟨source, Desc.Source.primitive source.program.source.first.operation bit, tails⟩,
    ?_, ⟨scope, room, contents, bit, firstCall, rfl⟩, rfl⟩
  simp [Prepared.new_with, vav.owned.sequence.Captured.impl.program,
    owned.sequence.Captured.impl.program, vav.owned.sequence.Program.impl.source,
    owned.sequence.Program.impl.source, reserved, firstCall, Desc.Vave.primitive_eq, generated]

theorem compiled_count (prepared : Prepared) (compiled : Compiled prepared) :
    ∃ count, Prepared.invocations prepared = ok count ∧
      count.val = prepared.tails.val.length + 1 ∧ 0 < count.val := by
  have size : prepared.tails.val.length = prepared.source.program.source.tails.val.length := by
    rw [compiled.2.2.1, List.length_map]
  obtain ⟨count, added, countValue⟩ := spec_imp_exists
    (Usize.add_spec (x := alloc.vec.Vec.len prepared.source.program.source.tails)
      (y := 1#usize) (by have := compiled.2.1; scalar_tac))
  refine ⟨count, ?_, ?_, ?_⟩
  · simpa [Prepared.invocations, vav.owned.sequence.Program.invocations,
      vav.owned.sequence.Captured.impl.program, owned.sequence.Captured.impl.program,
      owned.sequence.Program.invocations] using added
  · simpa [size] using countValue
  · have value : count.val = prepared.source.program.source.tails.val.length + 1 := by simpa using countValue
    omega


/-- Historical provenance, independent of current Store liveness. -/
structure AtCut (prepared : Prepared) (entry : desc.Handle)
    (history : List desc.prepared.Receipt) (residual : Residual) : Prop where
  compiled : Compiled prepared
  prepared_eq : residual.prepared = prepared
  index : residual.next.val = history.length
  journal : JournalAt residual.journal history (prepared.tails.val.length + 1)
  prior_ok : ∀ receipt ∈ history, receipt.outcome.tag = .Ok
  attempted : match history.getLast? with
    | none => residual.attempted = entry
    | some last => last.owner = some residual.attempted
  selected_zero : residual.next.val = 0 → residual.selected = false
  selected : ∀ last, history.getLast? = some last →
    residual.next.val < prepared.tails.val.length + 1 →
    (do let index ← residual.next - 1#usize
        Prepared.selected prepared index last) = ok residual.selected

theorem initial_cut (prepared : Prepared) (compiled : Compiled prepared)
    (entry : desc.Handle) (journal : Journal)
    (shape : JournalAt journal [] (prepared.tails.val.length + 1)) :
    AtCut prepared entry [] ⟨prepared, 0#usize, false, entry, journal⟩ := by
  exact ⟨compiled, rfl, by simp, shape, by simp, by simp, by simp, by simp⟩

theorem cut_bound {prepared : Prepared} {entry : desc.Handle}
    {history : List desc.prepared.Receipt} {residual : Residual}
    (cut : AtCut prepared entry history residual) :
    residual.next.val ≤ prepared.tails.val.length + 1 := by
  rw [cut.index]
  exact cut.journal.1

theorem pending_first (prepared : Prepared) (selected : Bool) (attempted : desc.Handle)
    (journal : Journal) :
    Residual.pending ⟨prepared, 0#usize, selected, attempted, journal⟩ = ok prepared.first := by
  simp [Residual.pending]

set_option backward.isDefEq.respectTransparency false in
theorem pending_total (prepared : Prepared) (index : Usize) (selected : Bool)
    (attempted : desc.Handle) (journal : Journal)
    (bound : index.val < prepared.tails.val.length + 1) :
    ∃ program, Residual.pending ⟨prepared, index, selected, attempted, journal⟩ = ok program := by
  by_cases first : index = 0#usize
  · subst index
    exact ⟨prepared.first, pending_first prepared selected attempted journal⟩
  · have positive : 0 < index.val := by scalar_tac
    obtain ⟨prior, subtracted, priorValue⟩ := spec_imp_exists
      (Usize.sub_spec (x := index) (y := 1#usize) (by scalar_tac))
    have value : prior.val = index.val - 1 := by simpa using priorValue.1
    have within : prior.val < prepared.tails.val.length := by omega
    have fetched := Desc.vec_index prepared.tails prior within
    rw [alloc.vec.Vec.index_slice_index] at fetched
    cases selected with
    | false => exact ⟨prepared.tails.val[prior.val].when_false,
        by simp [Residual.pending, first, subtracted, fetched]⟩
    | true => exact ⟨prepared.tails.val[prior.val].when_true,
        by simp [Residual.pending, first, subtracted, fetched]⟩

theorem pending_tail (prepared : Prepared) (index : Usize) (selected : Bool)
    (attempted : desc.Handle) (journal : Journal) (prior : Usize) (value : Alternatives)
    (nonzero : index ≠ 0#usize) (subtracted : index - 1#usize = ok prior)
    (fetched : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Alternatives)
      prepared.tails prior = ok value) :
    Residual.pending ⟨prepared, index, selected, attempted, journal⟩ =
      ok (if selected then value.when_true else value.when_false) := by
  rw [alloc.vec.Vec.index_slice_index] at fetched
  cases selected <;> simp [Residual.pending, nonzero, subtracted, fetched]


set_option backward.isDefEq.respectTransparency false in
theorem journal_empty_slot (journal : Journal) (history : List desc.prepared.Receipt)
    (count : Nat) (shape : JournalAt journal history count) (index : Usize)
    (cursor : index.val = history.length) (within : history.length < count) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option desc.prepared.Receipt))
      journal.slots index = ok (none, journal.slots.set index) := by
  have bound : index.val < journal.slots.val.length := by rw [journal_length shape]; omega
  have value : journal.slots.val[index.val]? = some none := by
    rw [shape.2.2]
    simp [cursor, within]
  have empty : journal.slots.val[index.val] = none := by
    apply Option.some.inj
    simpa only [List.getElem?_eq_getElem bound] using value
  exact (Desc.vec_index_mut journal.slots index bound).trans (by rw [empty])

set_option backward.isDefEq.respectTransparency false in
theorem journal_installed (journal : Journal) (history : List desc.prepared.Receipt)
    (count : Nat) (shape : JournalAt journal history count) (index next : Usize)
    (cursor : index.val = history.length) (within : history.length < count)
    (advanced : next.val = index.val + 1) (receipt : desc.prepared.Receipt) :
    JournalAt ⟨journal.slots.set index (some receipt), next⟩ (history ++ [receipt]) count := by
  refine ⟨by simp; omega, by simp; omega, ?_⟩
  have remaining : count - history.length = count - (history.length + 1) + 1 := by omega
  simp only [alloc.vec.Vec.set_val_eq, shape.2.2, cursor, remaining, List.replicate_succ,
    List.map_append, List.map_cons, List.map_nil, List.length_append, List.length_singleton,
    List.append_assoc, List.singleton_append]
  rw [List.set_append_right (s := history.map some) _ _ (by simp)]
  simp

theorem installed_lookup (journal : Journal) (index : Usize) (receipt : desc.prepared.Receipt)
    (within : index.val < journal.slots.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option desc.prepared.Receipt))
      (journal.slots.set index (some receipt)) index = ok (some receipt) := by
  have bound : index.val < (journal.slots.set index (some receipt)).val.length := by simpa using within
  rw [Desc.vec_index _ _ bound]
  simp

theorem successor_predecessor (index next : Usize) (advanced : next.val = index.val + 1) :
    next - 1#usize = ok index := by
  obtain ⟨prior, subtracted, value⟩ := spec_imp_exists
    (Usize.sub_spec (x := next) (y := 1#usize) (by scalar_tac))
  have same : prior = index := UScalar.eq_of_val_eq (by scalar_tac)
  simpa only [same] using subtracted


theorem cut_advanced (prepared : Prepared) (entry : desc.Handle)
    (history : List desc.prepared.Receipt) (residual : Residual)
    (cut : AtCut prepared entry history residual) (receipt : desc.prepared.Receipt)
    (next : Usize) (owner : desc.Handle) (selected : Bool)
    (within : residual.next.val < prepared.tails.val.length + 1)
    (advanced : next.val = residual.next.val + 1) (good : receipt.outcome.tag = .Ok)
    (returned : receipt.owner = some owner)
    (selection : next.val < prepared.tails.val.length + 1 →
      Prepared.selected prepared residual.next receipt = ok selected) :
    AtCut prepared entry (history ++ [receipt])
      ⟨prepared, next, selected, owner, ⟨residual.journal.slots.set residual.next (some receipt), next⟩⟩ := by
  have cursor := cut.index
  refine ⟨cut.compiled, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_singleton]
    omega
  · exact journal_installed residual.journal history _ cut.journal residual.next next cut.index
      (by omega) advanced receipt
  · intro value member
    rcases List.mem_append.mp member with old | last
    · exact cut.prior_ok value old
    · simpa only [List.mem_singleton.mp last] using good
  · simpa using returned
  · intro zero
    dsimp only at zero
    omega
  · intro last final active
    have same : last = receipt := by simpa using final.symm
    subst last
    simp only [successor_predecessor residual.next next advanced, bind_tc_ok]
    exact selection active

set_option backward.isDefEq.respectTransparency false in
theorem pending_source_tail (prepared : Prepared) (compiled : Compiled prepared)
    (index : Usize) (selected : Bool) (attempted : desc.Handle) (journal : Journal)
    (prior : Usize) (tail : owned.sequence.Tail) (nonzero : index ≠ 0#usize)
    (subtracted : index - 1#usize = ok prior)
    (fetched : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice owned.sequence.Tail)
      prepared.source.program.source.tails prior = ok tail) :
    Residual.pending ⟨prepared, index, selected, attempted, journal⟩ =
      ok (Desc.Source.primitive tail.operation selected) := by
  rw [alloc.vec.Vec.index_slice_index] at fetched
  unfold alloc.vec.Vec.index_usize at fetched
  simp only [alloc.vec.Vec.getElem?_Nat_eq] at fetched
  cases lookup : prepared.source.program.source.tails.val[prior.val]? with
  | none => simp [lookup] at fetched
  | some found =>
    simp only [lookup, Result.ok.injEq] at fetched
    subst tail
    have mapped : prepared.tails.val[prior.val]? = some (compiledTail found) := by
      rw [compiled.2.2.1, List.getElem?_map, lookup]
      rfl
    have indexed : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Alternatives)
        prepared.tails prior = ok (compiledTail found) := by
      simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, mapped]
    rw [pending_tail prepared index selected attempted journal prior (compiledTail found)
      nonzero subtracted indexed]
    cases selected <;> rfl


/-- Existing record admission evidence for each submitted tail and original captures. -/
def RecordsChecked (source : owned.sequence.Captured) : Prop :=
  ∀ tail ∈ source.program.source.tails.val,
    ∃ checked : Desc.Vave.Record.Checked tail.template tail.consumer,
      ∃ values : Vav.Indexed.Env checked.declaration.«parameters».val,
        Vav.Evaluation.Captures values (alloc.vec.Vec.deref source.captures)

theorem view_selection_eq {W : Type} (operation : owned.Operation) (program : record.Program)
    (consumer : record.continuation.Continuation) (checked : Desc.Vave.Record.Checked program consumer)
    (values : Vav.Indexed.Env checked.declaration.«parameters».val) (captures : Slice Bool)
    (agree : Vav.Evaluation.Captures values captures) (witness : W) (readout : Bool) :
    owned.continuation.TailView.select ⟨operation, program, consumer, captures⟩ witness readout =
      ok (checked.cases.eval ((checked.realized.checked.code.recordCode checked.entry).eval values readout)) := by
  let label := Vav.Indexed.eval checked.realized.checked.code.condition (readout, values)
  let result : record.Record W := ⟨witness, program.body, captures, label,
    if label then checked.declaration.lengths.when_true else checked.declaration.lengths.when_false⟩
  have returned : bind_record program witness readout captures = ok (.Ok result) :=
    Vav.RecordBinding.bind_return program checked.declaration checked.view checked.realized
      witness readout values captures agree
  have evaluated := Vav.Evaluation.evaluate
    (Vav.SubstitutionExecution.checked_code_encodes checked.realized.checked) values captures agree readout
  have declaration : assignment.Quotation.declaration program.assignment = ok checked.declaration := checked.view
  have bound : record.Program.bind_captures program witness readout captures = ok result := by
    simp only [record.Program.bind_captures, declaration, assignment.Declaration.impl.condition,
      encoding.CheckedBytes.impl.term, term.Term.evaluate, evaluated,
      assignment.Declaration.impl.lengths, bind_tc_ok]
    cases computed : label <;> simp_all [result, label]
  have selected := Vav.RecordContinuation.bind_apply consumer checked.cases checked.selector program
    checked.declaration checked.view checked.realized checked.entry checked.body witness readout values captures
    agree result returned
  simpa only [owned.continuation.TailView.select, owned.continuation.TailView.bind,
    bound, bind_tc_ok, apply_record_continuation] using selected

theorem view_selection {W : Type} (operation : owned.Operation) (program : record.Program)
    (consumer : record.continuation.Continuation) (checked : Desc.Vave.Record.Checked program consumer)
    (values : Vav.Indexed.Env checked.declaration.«parameters».val) (captures : Slice Bool)
    (agree : Vav.Evaluation.Captures values captures) (witness : W) (readout : Bool) :
    ∃ bit, owned.continuation.TailView.select ⟨operation, program, consumer, captures⟩ witness readout = ok bit := by
  exact ⟨_, view_selection_eq operation program consumer checked values captures agree witness readout⟩

set_option backward.isDefEq.respectTransparency false in
theorem selection_total (prepared : Prepared) (checked : RecordsChecked prepared.source)
    (index : Usize) (receipt : desc.prepared.Receipt) (state : desc.State)
    (within : index.val < prepared.source.program.source.tails.val.length)
    (snapshot : receipt.outcome.resource = some state) :
    ∃ bit, Prepared.selected prepared index receipt = ok bit := by
  let tail := prepared.source.program.source.tails.val[index.val]
  obtain ⟨recordChecked, values, agree⟩ := checked tail (List.getElem_mem within)
  let readout : Bool := ¬ ((alloc.vec.Vec.len state.prefix).val % (2#usize).val == 0)
  obtain ⟨bit, selected⟩ := view_selection tail.operation tail.template tail.consumer recordChecked values
    (alloc.vec.Vec.deref prepared.source.captures) agree receipt readout
  have fetched := Desc.vec_index prepared.source.program.source.tails index within
  have test : index < alloc.vec.Vec.len prepared.source.program.source.tails := by simpa using within
  refine ⟨bit, ?_⟩
  simpa only [Prepared.selected, vav.owned.sequence.Captured.tail, owned.sequence.Captured.tail,
    test, if_true, fetched, owned.continuation.TailView.new, bind_tc_ok,
    desc.prepared.Receipt.impl.outcome, snapshot,
    core.num.Usize.is_multiple_of, UScalar.is_multiple_of,
    vav.owned.continuation.TailView.select, alloc.vec.Vec.len_val, readout, tail]
    using selected


set_option backward.isDefEq.respectTransparency false in
theorem pending_primitive (residual : Residual) (compiled : Compiled residual.prepared)
    (within : residual.next.val < residual.prepared.tails.val.length + 1) :
    ∃ operation bit, Residual.pending residual = ok (Desc.Source.primitive operation bit) := by
  cases residual with
  | mk prepared index selected owner journal =>
    dsimp only at compiled within
    by_cases first : index = 0#usize
    · subst index
      obtain ⟨bit, _, actual⟩ := compiled.2.2.2
      exact ⟨prepared.source.program.source.first.operation, bit,
        (pending_first prepared selected owner journal).trans (congrArg ok actual)⟩
    · have positive : 0 < index.val := by scalar_tac
      obtain ⟨prior, subtracted, value⟩ := spec_imp_exists
        (Usize.sub_spec (x := index) (y := 1#usize) (by scalar_tac))
      have priorValue : prior.val = index.val - 1 := by simpa using value.1
      have count : prepared.tails.val.length = prepared.source.program.source.tails.val.length := by
        rw [compiled.2.2.1, List.length_map]
      have bound : prior.val < prepared.source.program.source.tails.val.length := by omega
      let tail := prepared.source.program.source.tails.val[prior.val]
      have fetched := Desc.vec_index prepared.source.program.source.tails prior bound
      exact ⟨tail.operation, selected,
        pending_source_tail prepared compiled index selected owner journal prior tail first subtracted fetched⟩

theorem pending_request (residual : Residual) (compiled : Compiled residual.prepared)
    (within : residual.next.val < residual.prepared.tails.val.length + 1) :
    ∃ request : Desc.Request, request.env = Slice.new Bool ∧
      Residual.pending residual = ok request.program := by
  obtain ⟨operation, bit, actual⟩ := pending_primitive residual compiled within
  exact ⟨Desc.Source.request operation bit, rfl, actual⟩

private theorem construction_bind_ok {A B : Type} (x : Result A) (f : A → Result B) (b : B) :
    (x >>= f) = ok b ↔ ∃ a, x = ok a ∧ f a = ok b := by
  cases x <;> simp

theorem journal_success {S : Type} (storage : Storage S) (law : StorageContents storage)
    (count : Usize) (initial next : S) (journal : Journal)
    (call : Journal.new_with storage count initial = ok (.Ok journal, next)) :
    JournalAt journal [] count.val := by
  have route := call
  unfold Journal.new_with at route
  obtain ⟨⟨reserved, returned⟩, reservation, route⟩ := (construction_bind_ok _ _ _).mp route
  cases reserved with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at route
  | Ok values =>
    obtain ⟨image, generated, correct⟩ := journal_created storage law count initial returned values reservation
    have same : journal = image := core.result.Result.Ok.inj
      (congrArg Prod.fst (Result.ok.inj (call.symm.trans generated)))
    simpa only [same] using correct

theorem prepared_success {S : Type} (storage : Storage S) (law : StorageContents storage)
    (source : owned.sequence.Captured) (scope : CapturedScoped source)
    (room : source.program.source.tails.val.length + 1 ≤ Usize.max)
    (initial next : S) (prepared : Prepared)
    (call : Prepared.new_with storage source initial = ok (.Ok prepared, next)) :
    Compiled prepared ∧ prepared.source = source := by
  have route := call
  simp only [Prepared.new_with, vav.owned.sequence.Captured.impl.program,
    owned.sequence.Captured.impl.program, vav.owned.sequence.Program.impl.source,
    owned.sequence.Program.impl.source, bind_tc_ok] at route
  obtain ⟨⟨reserved, returned⟩, reservation, route⟩ := (construction_bind_ok _ _ _).mp route
  cases reserved with
  | Err error => simp at route
  | Ok values =>
    obtain ⟨image, generated, correct, sameSource⟩ := prepared_created storage law source scope room
      initial returned values reservation
    have same : prepared = image := core.result.Result.Ok.inj
      (congrArg Prod.fst (Result.ok.inj (call.symm.trans generated)))
    simpa only [same] using And.intro correct sameSource

end Minerva.Verification.Vave.Sequence

/-- info: 'Minerva.Verification.Vave.Sequence.StorageContents' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.StorageContents

/-- info: 'Minerva.Verification.Vave.Sequence.compiledTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.compiledTail

/-- info: 'Minerva.Verification.Vave.Sequence.Compiled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.Compiled

/-- info: 'Minerva.Verification.Vave.Sequence.JournalAt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.JournalAt

/-- info: 'Minerva.Verification.Vave.Sequence.journal_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.journal_length

/-- info: 'Minerva.Verification.Vave.Sequence.journal_initialized_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.journal_initialized_loop

/-- info: 'Minerva.Verification.Vave.Sequence.journal_denial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.journal_denial

/-- info: 'Minerva.Verification.Vave.Sequence.journal_created' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.journal_created

/-- info: 'Minerva.Verification.Vave.Sequence.prepared_denial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.prepared_denial

/-- info: 'Minerva.Verification.Vave.Sequence.start_denial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.start_denial

/-- info: 'Minerva.Verification.Vave.Sequence.alternatives_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.alternatives_loop

/-- info: 'Minerva.Verification.Vave.Sequence.prepared_created' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.prepared_created

/-- info: 'Minerva.Verification.Vave.Sequence.compiled_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.compiled_count

/-- info: 'Minerva.Verification.Vave.Sequence.AtCut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.AtCut

/-- info: 'Minerva.Verification.Vave.Sequence.initial_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.initial_cut

/-- info: 'Minerva.Verification.Vave.Sequence.cut_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.cut_bound

/-- info: 'Minerva.Verification.Vave.Sequence.pending_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.pending_first

/-- info: 'Minerva.Verification.Vave.Sequence.pending_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.pending_total

/-- info: 'Minerva.Verification.Vave.Sequence.pending_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.pending_tail

/-- info: 'Minerva.Verification.Vave.Sequence.journal_empty_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.journal_empty_slot

/-- info: 'Minerva.Verification.Vave.Sequence.journal_installed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.journal_installed

/-- info: 'Minerva.Verification.Vave.Sequence.installed_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.installed_lookup

/-- info: 'Minerva.Verification.Vave.Sequence.successor_predecessor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.successor_predecessor

/-- info: 'Minerva.Verification.Vave.Sequence.cut_advanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.cut_advanced

/-- info: 'Minerva.Verification.Vave.Sequence.pending_source_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.pending_source_tail

/-- info: 'Minerva.Verification.Vave.Sequence.RecordsChecked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.RecordsChecked

/-- info: 'Minerva.Verification.Vave.Sequence.view_selection_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.view_selection_eq

/-- info: 'Minerva.Verification.Vave.Sequence.view_selection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.view_selection

/-- info: 'Minerva.Verification.Vave.Sequence.selection_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.selection_total

/-- info: 'Minerva.Verification.Vave.Sequence.pending_primitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.pending_primitive

/-- info: 'Minerva.Verification.Vave.Sequence.pending_request' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.pending_request

/-- info: 'Minerva.Verification.Vave.Sequence.journal_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.journal_success

/-- info: 'Minerva.Verification.Vave.Sequence.prepared_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.prepared_success

/-- info: 'vave.continuation.sequence.Alternatives' does not depend on any axioms -/
#guard_msgs in
#print axioms vave.continuation.sequence.Alternatives

/-- info: 'vave.continuation.sequence.Storage' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vave.continuation.sequence.Storage

/-- info: 'vave.continuation.sequence.Prepared' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vave.continuation.sequence.Prepared

/-- info: 'vave.continuation.sequence.PreparationFailure' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vave.continuation.sequence.PreparationFailure

/-- info: 'vave.continuation.sequence.Stop' does not depend on any axioms -/
#guard_msgs in
#print axioms vave.continuation.sequence.Stop

/-- info: 'vave.continuation.sequence.Journal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vave.continuation.sequence.Journal

/-- info: 'vave.continuation.sequence.Execution' does not depend on any axioms -/
#guard_msgs in
#print axioms vave.continuation.sequence.Execution

/-- info: 'vave.continuation.sequence.Residual' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vave.continuation.sequence.Residual

/-- info: 'vave.continuation.sequence.Progress' does not depend on any axioms -/
#guard_msgs in
#print axioms vave.continuation.sequence.Progress

/-- info: 'vave.continuation.sequence.StartFailure' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vave.continuation.sequence.StartFailure

/-- info: 'vave.continuation.sequence.CallerError' depends on axioms: [propext] -/
#guard_msgs in
#print axioms vave.continuation.sequence.CallerError
