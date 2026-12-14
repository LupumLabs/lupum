/- Target correspondence for the independently generated Reader baseline. -/
import ReaderComposition.BeforeFuns
import Reader.Funs

open Aeneas Aeneas.Std Result ControlFlow Error

namespace ReaderComposition

namespace Before
abbrev Cursor := Repair.ReaderBefore.minerva.metis.epoch.snapshot.decode.reader.Cursor
abbrev Dot := Repair.ReaderBefore.minerva.metis.dot.Dot
abbrev StampError := Repair.ReaderBefore.minerva.kairos.stamp.wire.ReaderBeforeStampDecodeError
abbrev VectorError := Repair.ReaderBefore.minerva.metis.version_vector.wire.ReaderBeforeVectorDecodeError
abbrev CountError := Repair.ReaderBefore.minerva.metis.epoch.snapshot.decode.reader.ReaderBeforeCountPreflightError
abbrev Collection := Repair.ReaderBefore.minerva.metis.epoch.snapshot.error.ReaderBeforeEpochLedgerCollection
abbrev Field := Repair.ReaderBefore.minerva.metis.epoch.snapshot.error.ReaderBeforeEpochLedgerVectorField
abbrev DecodeError := Repair.ReaderBefore.minerva.metis.epoch.snapshot.error.ReaderBeforeEpochLedgerDecodeError
abbrev preflight_count := Repair.ReaderBefore.minerva.metis.epoch.snapshot.decode.reader.preflight_count
abbrev usize_saturating_from_u64 := Repair.ReaderBefore.minerva.metis.epoch.snapshot.decode.reader.usize_saturating_from_u64
abbrev Cursor_new := Repair.ReaderBefore.minerva.metis.epoch.snapshot.decode.reader.Cursor.new
abbrev Cursor_offset := Repair.ReaderBefore.minerva.metis.epoch.snapshot.decode.reader.Cursor.offset
abbrev Cursor_impl_remaining := Repair.ReaderBefore.minerva.metis.epoch.snapshot.decode.reader.Cursor.impl.remaining
abbrev Cursor_remaining_len := Repair.ReaderBefore.minerva.metis.epoch.snapshot.decode.reader.Cursor.remaining_len
abbrev Cursor_retain_suffix := Repair.ReaderBefore.minerva.metis.epoch.snapshot.decode.reader.Cursor.retain_suffix
abbrev Cursor_finish := Repair.ReaderBefore.minerva.metis.epoch.snapshot.decode.reader.Cursor.finish
abbrev Cursor_take_array := Repair.ReaderBefore.minerva.metis.epoch.snapshot.decode.reader.Cursor.take_array
abbrev read_u64 := Repair.ReaderBefore.minerva.metis.epoch.snapshot.decode.reader.read_u64
abbrev read_count := Repair.ReaderBefore.minerva.metis.epoch.snapshot.decode.reader.read_count
abbrev read_u8 := Repair.ReaderBefore.minerva.metis.epoch.snapshot.decode.reader.read_u8
abbrev read_u32 := Repair.ReaderBefore.minerva.metis.epoch.snapshot.decode.reader.read_u32
abbrev read_array := Repair.ReaderBefore.minerva.metis.epoch.snapshot.decode.reader.read_array
abbrev snapshot_reader_extraction_root := Repair.ReaderBefore.minerva.metis.epoch.snapshot.decode.reader.snapshot_reader_extraction_root
abbrev snapshot_reader_remaining_extraction_root := Repair.ReaderBefore.minerva.metis.epoch.snapshot.decode.reader.snapshot_reader_remaining_extraction_root
end Before

namespace After
abbrev Cursor := minerva.metis.epoch.snapshot.decode.reader.Cursor
abbrev Dot := minerva.metis.dot.Dot
abbrev StampError := minerva.kairos.stamp.wire.DecodeError
abbrev VectorError := minerva.metis.version_vector.wire.DecodeError
abbrev CountError := minerva.metis.epoch.snapshot.decode.reader.CountPreflightError
abbrev Collection := minerva.metis.epoch.snapshot.error.EpochLedgerCollection
abbrev Field := minerva.metis.epoch.snapshot.error.EpochLedgerVectorField
abbrev DecodeError := minerva.metis.epoch.snapshot.error.EpochLedgerDecodeError
abbrev preflight_count := minerva.metis.epoch.snapshot.decode.reader.preflight_count
abbrev usize_saturating_from_u64 := minerva.metis.epoch.snapshot.decode.reader.usize_saturating_from_u64
abbrev Cursor_new := minerva.metis.epoch.snapshot.decode.reader.Cursor.new
abbrev Cursor_offset := minerva.metis.epoch.snapshot.decode.reader.Cursor.offset
abbrev Cursor_impl_remaining := minerva.metis.epoch.snapshot.decode.reader.Cursor.impl.remaining
abbrev Cursor_remaining_len := minerva.metis.epoch.snapshot.decode.reader.Cursor.remaining_len
abbrev Cursor_retain_suffix := minerva.metis.epoch.snapshot.decode.reader.Cursor.retain_suffix
abbrev Cursor_finish := minerva.metis.epoch.snapshot.decode.reader.Cursor.finish
abbrev Cursor_take_array := minerva.metis.epoch.snapshot.decode.reader.Cursor.take_array
abbrev read_u64 := minerva.metis.epoch.snapshot.decode.reader.read_u64
abbrev read_count := minerva.metis.epoch.snapshot.decode.reader.read_count
abbrev read_u8 := minerva.metis.epoch.snapshot.decode.reader.read_u8
abbrev read_u32 := minerva.metis.epoch.snapshot.decode.reader.read_u32
abbrev read_array := minerva.metis.epoch.snapshot.decode.reader.read_array
abbrev snapshot_reader_extraction_root := minerva.metis.epoch.snapshot.decode.reader.snapshot_reader_extraction_root
abbrev snapshot_reader_remaining_extraction_root := minerva.metis.epoch.snapshot.decode.reader.snapshot_reader_remaining_extraction_root
end After

def cursor (value : Before.Cursor) : After.Cursor := ⟨value.remaining, value.frame_len⟩

def dot (value : Before.Dot) : After.Dot := ⟨value.station, value.counter⟩

def stampError : Before.StampError → After.StampError
  | .UnknownVersion value => .UnknownVersion value
  | .UnexpectedLength expected actual => .UnexpectedLength expected actual

def vectorError : Before.VectorError → After.VectorError
  | .UnknownVersion value => .UnknownVersion value
  | .UnexpectedLength expected actual => .UnexpectedLength expected actual
  | .ZeroCounter station => .ZeroCounter station
  | .NonAscendingStations previous next => .NonAscendingStations previous next

def countError : Before.CountError → After.CountError
  | .TooMany => .TooMany
  | .InsufficientBytes needed => .InsufficientBytes needed

def collection : Before.Collection → After.Collection
  | .AdmissionBase => .AdmissionBase
  | .AdmissionJoiners => .AdmissionJoiners
  | .ArrivalFamily => .ArrivalFamily
  | .DepartureProposals => .DepartureProposals
  | .FixedWinner => .FixedWinner
  | .Family => .Family
  | .HistoricalDepartures => .HistoricalDepartures
  | .Lineage => .Lineage
  | .Roster => .Roster
  | .SealedCandidates => .SealedCandidates
  | .SealedDeclaration => .SealedDeclaration
  | .SealedProtocol => .SealedProtocol
  | .WindowCandidates => .WindowCandidates
  | .WindowProtocol => .WindowProtocol

def field : Before.Field → After.Field
  | .CandidateAdoptions => .CandidateAdoptions
  | .CandidateCut => .CandidateCut
  | .Confirmations => .Confirmations
  | .SealedJoin => .SealedJoin

def decodeError : Before.DecodeError → After.DecodeError
  | .UnknownVersion value => .UnknownVersion value
  | .UnexpectedLength offset expected actual => .UnexpectedLength offset expected actual
  | .ZeroGeneration => .ZeroGeneration
  | .ZeroHorizon => .ZeroHorizon
  | .TooMany collection count limit => .TooMany (ReaderComposition.collection collection) count limit
  | .NonAscendingRoster previous next => .NonAscendingRoster previous next
  | .NonAscendingFamily previous next => .NonAscendingFamily previous next
  | .NonAscendingHistoricalDepartures previous next => .NonAscendingHistoricalDepartures previous next
  | .NonAscendingDots collection previous next => .NonAscendingDots (ReaderComposition.collection collection) (dot previous) (dot next)
  | .ZeroDot collection station => .ZeroDot (ReaderComposition.collection collection) station
  | .BadTag label tag => .BadTag label tag
  | .Rank error => .Rank (stampError error)
  | .Vector field error => .Vector (ReaderComposition.field field) (vectorError error)
  | .TooManyVectorEntries field count limit => .TooManyVectorEntries (ReaderComposition.field field) count limit
  | .HistoricalBoundMismatch bound rows historical actual => .HistoricalBoundMismatch bound rows historical actual
  | .InvalidState reason => .InvalidState reason

@[simp] theorem cursor_inj (left right : Before.Cursor) :
    cursor left = cursor right ↔ left = right := by
  cases left; cases right; simp [cursor]

@[simp] theorem dot_inj (left right : Before.Dot) :
    dot left = dot right ↔ left = right := by
  cases left; cases right; simp [dot]

@[simp] theorem stampError_inj (left right : Before.StampError) :
    stampError left = stampError right ↔ left = right := by
  cases left <;> cases right <;> simp [stampError]

@[simp] theorem vectorError_inj (left right : Before.VectorError) :
    vectorError left = vectorError right ↔ left = right := by
  cases left <;> cases right <;> simp [vectorError]

@[simp] theorem countError_inj (left right : Before.CountError) :
    countError left = countError right ↔ left = right := by
  cases left <;> cases right <;> simp [countError]

@[simp] theorem collection_inj (left right : Before.Collection) :
    collection left = collection right ↔ left = right := by
  cases left <;> cases right <;> simp [collection]

@[simp] theorem field_inj (left right : Before.Field) :
    field left = field right ↔ left = right := by
  cases left <;> cases right <;> simp [field]

@[simp] theorem decodeError_inj (left right : Before.DecodeError) :
    decodeError left = decodeError right ↔ left = right := by
  cases left <;> cases right <;> simp [decodeError]

def mapResult (f : α → β) : Result α → Result β
  | .ok value => .ok (f value)
  | .fail error => .fail error
  | .div => .div

def mapRustResult (f : α → β) : core.result.Result α Before.DecodeError → core.result.Result β After.DecodeError
  | .Ok value => .Ok (f value)
  | .Err error => .Err (decodeError error)

theorem mapResult_injective (f : α → β) (injective : Function.Injective f) :
    Function.Injective (mapResult f) := by
  intro left right equal
  cases left <;> cases right <;> simp_all [mapResult, injective.eq_iff]

theorem mapRustResult_injective (f : α → β) (injective : Function.Injective f) :
    Function.Injective (mapRustResult f) := by
  intro left right equal
  cases left <;> cases right <;> simp_all [mapRustResult, injective.eq_iff]

def withCursor (f : α → β) (value : α × Before.Cursor) : β × After.Cursor :=
  (f value.1, cursor value.2)

@[simp] theorem mapResult_bind (f : β → γ) (value : Result α) (next : α → Result β) :
    mapResult f (value >>= next) = (value >>= fun x => mapResult f (next x)) := by
  cases value <;> rfl

@[simp] theorem bind_mapResult (f : α → β) (value : Result α) (next : β → Result γ) :
    (mapResult f value >>= next) = (value >>= fun x => next (f x)) := by
  cases value <;> rfl

theorem new_eq (frame : Slice Std.U8) :
    mapResult cursor (Before.Cursor_new frame) = After.Cursor_new frame := rfl

theorem offset_eq (c : Before.Cursor) :
    Before.Cursor_offset c = After.Cursor_offset (cursor c) := rfl

theorem remaining_eq (c : Before.Cursor) :
    Before.Cursor_impl_remaining c = After.Cursor_impl_remaining (cursor c) := rfl

theorem remaining_len_eq (c : Before.Cursor) :
    Before.Cursor_remaining_len c = After.Cursor_remaining_len (cursor c) := rfl

theorem take_array_eq (n : Std.Usize) (c : Before.Cursor) :
    mapResult (mapRustResult (withCursor id)) (Before.Cursor_take_array n c) =
      After.Cursor_take_array n (cursor c) := by
  simp only [Before.Cursor_take_array, After.Cursor_take_array,
    Repair.ReaderBefore.minerva.metis.epoch.snapshot.decode.reader.Cursor.take_array,
    minerva.metis.epoch.snapshot.decode.reader.Cursor.take_array,
    ← offset_eq, mapResult_bind]
  congr 1
  funext offset
  cases h : core.slice.Slice.split_first_chunk n c.remaining with
  | fail e => simp [h, cursor, mapResult]
  | div => simp [h, cursor, mapResult]
  | ok value =>
    rcases value with _ | ⟨taken, remaining⟩ <;>
      simp [h, cursor, mapResult, mapRustResult, withCursor, decodeError]

theorem preflight_eq (count : Std.U64) (max minRow remaining : Std.Usize) :
    mapResult (fun value => match value with
      | .Ok value => .Ok value
      | .Err error => .Err (countError error))
      (Before.preflight_count count max minRow remaining) =
    After.preflight_count count max minRow remaining := by
  simp only [Before.preflight_count, After.preflight_count,
    Repair.ReaderBefore.minerva.metis.epoch.snapshot.decode.reader.preflight_count,
    minerva.metis.epoch.snapshot.decode.reader.preflight_count, lift, bind_tc_ok]
  split
  · rfl
  · simp only [mapResult_bind]
    congr 1
    funext needed
    split <;> rfl

theorem finish_eq (c : Before.Cursor) :
    mapResult (mapRustResult id) (Before.Cursor_finish c) =
      After.Cursor_finish (cursor c) := by
  simp only [Before.Cursor_finish, After.Cursor_finish,
    Repair.ReaderBefore.minerva.metis.epoch.snapshot.decode.reader.Cursor.finish,
    minerva.metis.epoch.snapshot.decode.reader.Cursor.finish,
    mapResult_bind, cursor]
  congr 1
  funext empty
  cases empty
  · change mapResult (mapRustResult id) (Before.Cursor_offset c >>= _) =
      (Before.Cursor_offset c >>= _)
    rw [mapResult_bind]
    rfl
  · rfl

theorem read_u64_eq (c : Before.Cursor) :
    mapResult (mapRustResult (withCursor id)) (Before.read_u64 c) =
      After.read_u64 (cursor c) := by
  simp only [Before.read_u64, After.read_u64,
    Repair.ReaderBefore.minerva.metis.epoch.snapshot.decode.reader.read_u64,
    minerva.metis.epoch.snapshot.decode.reader.read_u64, ← take_array_eq]
  simp only [mapResult_bind, bind_mapResult]
  congr 1
  funext value
  cases value with
  | Err error => rfl
  | Ok pair => rcases pair with ⟨bytes, next⟩; rfl

theorem read_u32_eq (c : Before.Cursor) :
    mapResult (mapRustResult (withCursor id)) (Before.read_u32 c) =
      After.read_u32 (cursor c) := by
  simp only [Before.read_u32, After.read_u32,
    Repair.ReaderBefore.minerva.metis.epoch.snapshot.decode.reader.read_u32,
    minerva.metis.epoch.snapshot.decode.reader.read_u32, ← take_array_eq]
  simp only [mapResult_bind, bind_mapResult]
  congr 1
  funext value
  cases value with
  | Err error => rfl
  | Ok pair => rcases pair with ⟨bytes, next⟩; rfl

theorem read_array_eq (n : Std.Usize) (c : Before.Cursor) :
    mapResult (mapRustResult (withCursor id)) (Before.read_array n c) =
      After.read_array n (cursor c) := take_array_eq n c

theorem read_u8_eq (c : Before.Cursor) :
    mapResult (mapRustResult (withCursor id)) (Before.read_u8 c) =
      After.read_u8 (cursor c) := by
  simp only [Before.read_u8, After.read_u8,
    Repair.ReaderBefore.minerva.metis.epoch.snapshot.decode.reader.read_u8,
    minerva.metis.epoch.snapshot.decode.reader.read_u8, ← take_array_eq,
    mapResult_bind, bind_mapResult]
  congr 1
  funext value
  cases value with
  | Err error => rfl
  | Ok pair =>
    rcases pair with ⟨bytes, next⟩
    change mapResult _ (Array.index_usize bytes 0#usize >>= _) =
      (Array.index_usize bytes 0#usize >>= _)
    rw [mapResult_bind]
    rfl

theorem read_count_eq (c : Before.Cursor) (field : Before.Collection)
    (max minRow : Std.Usize) :
    mapResult (mapRustResult (withCursor id)) (Before.read_count c field max minRow) =
      After.read_count (cursor c) (collection field) max minRow := by
  simp only [Before.read_count, After.read_count,
    Repair.ReaderBefore.minerva.metis.epoch.snapshot.decode.reader.read_count,
    minerva.metis.epoch.snapshot.decode.reader.read_count, ← read_u64_eq,
    mapResult_bind, bind_mapResult]
  congr 1
  funext value
  cases value with
  | Err error => rfl
  | Ok pair =>
    rcases pair with ⟨count, next⟩
    simp only [mapRustResult, withCursor, id_eq,
      core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      Repair.ReaderBefore.minerva.metis.epoch.snapshot.decode.reader.Cursor.remaining_len,
      minerva.metis.epoch.snapshot.decode.reader.Cursor.remaining_len, cursor,
      ← preflight_eq, bind_mapResult]
    change mapResult _ (Before.preflight_count count max minRow next.remaining.len >>= _) =
      (Before.preflight_count count max minRow next.remaining.len >>= _)
    rw [mapResult_bind]
    congr 1
    funext preflight
    cases preflight with
    | Ok value => cases value; rfl
    | Err error =>
      cases error with
      | TooMany => rfl
      | InsufficientBytes needed =>
        change mapResult _ (Before.Cursor_offset next >>= _) =
          (Before.Cursor_offset next >>= _)
        rw [mapResult_bind]
        congr 1
        funext offset
        change mapResult _ (Before.usize_saturating_from_u64 needed >>= _) =
          (Before.usize_saturating_from_u64 needed >>= _)
        rw [mapResult_bind]
        rfl

theorem remaining_root_eq (frame : Slice Std.U8) :
    Before.snapshot_reader_remaining_extraction_root frame =
      After.snapshot_reader_remaining_extraction_root frame := rfl

theorem retain_suffix_eq (c : Before.Cursor) (suffix : Std.Usize) :
    mapResult (mapRustResult cursor) (Before.Cursor_retain_suffix c suffix) =
      After.Cursor_retain_suffix (cursor c) suffix := by
  simp only [Before.Cursor_retain_suffix, After.Cursor_retain_suffix,
    Repair.ReaderBefore.minerva.metis.epoch.snapshot.decode.reader.Cursor.retain_suffix,
    minerva.metis.epoch.snapshot.decode.reader.Cursor.retain_suffix,
    cursor, lift, bind_tc_ok]
  cases Usize.checked_sub c.remaining.len suffix with
  | none =>
    change mapResult _ (Before.Cursor_offset c >>= _) = (Before.Cursor_offset c >>= _)
    rw [mapResult_bind]
    rfl
  | some consumed =>
    simp only [mapResult_bind]
    congr 1
    funext splitResult
    cases splitResult with
    | none =>
      change mapResult _ (Before.Cursor_offset c >>= _) = (Before.Cursor_offset c >>= _)
      rw [mapResult_bind]
      rfl
    | some parts => rcases parts with ⟨taken, remaining⟩; rfl

abbrev SnapshotBefore := Std.U8 × Std.U32 × Std.U64 × Array Std.U8 32#usize ×
  Std.Usize × Std.Usize × core.result.Result Unit Before.DecodeError

def snapshotOutput (value : SnapshotBefore) :=
  let (tag, station, count, payload, offset, remaining, finished) := value
  (tag, station, count, payload, offset, remaining, mapRustResult id finished)

theorem snapshotOutput_injective : Function.Injective snapshotOutput := by
  intro left right equal
  rcases left with ⟨lt, ls, lc, lp, lo, lr, lf⟩
  rcases right with ⟨rt, rs, rc, rp, ro, rr, rf⟩
  have finished : mapRustResult id lf = mapRustResult id rf ↔ lf = rf :=
    (mapRustResult_injective (id : Unit → Unit) (fun _ _ h => h)).eq_iff
  simpa only [snapshotOutput, Prod.mk.injEq, finished] using equal

theorem snapshot_root_eq (frame : Slice Std.U8) (suffix : Std.Usize) :
    mapResult (mapRustResult snapshotOutput)
      (Before.snapshot_reader_extraction_root frame suffix) =
      After.snapshot_reader_extraction_root frame suffix := by
  simp only [Before.snapshot_reader_extraction_root, After.snapshot_reader_extraction_root,
    Repair.ReaderBefore.minerva.metis.epoch.snapshot.decode.reader.snapshot_reader_extraction_root,
    minerva.metis.epoch.snapshot.decode.reader.snapshot_reader_extraction_root,
    ← new_eq, mapResult_bind, bind_mapResult]
  congr 1
  funext initial
  simp only [← read_u8_eq, bind_mapResult]
  congr 1
  funext value
  cases value with
  | Err error => rfl
  | Ok pair =>
    rcases pair with ⟨tag, next⟩
    simp only [mapRustResult, withCursor, id_eq,
      core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    change mapResult _ (Before.read_u32 next >>= _) = (After.read_u32 (cursor next) >>= _)
    simp only [← read_u32_eq, mapResult_bind, bind_mapResult]
    congr 1
    funext value
    cases value with
    | Err error => rfl
    | Ok pair =>
      rcases pair with ⟨station, next⟩
      simp only [mapRustResult, withCursor, id_eq,
        bind_tc_ok]
      change mapResult _ (Before.read_u64 next >>= _) = (After.read_u64 (cursor next) >>= _)
      simp only [← read_u64_eq, mapResult_bind, bind_mapResult]
      congr 1
      funext value
      cases value with
      | Err error => rfl
      | Ok pair =>
        rcases pair with ⟨count, next⟩
        simp only [mapRustResult, withCursor, id_eq,
          bind_tc_ok]
        change mapResult _ (Before.read_array 32#usize next >>= _) =
          (After.read_array 32#usize (cursor next) >>= _)
        simp only [← read_array_eq, mapResult_bind, bind_mapResult]
        congr 1
        funext value
        cases value with
        | Err error => rfl
        | Ok pair =>
          rcases pair with ⟨payload, next⟩
          simp only [mapRustResult, withCursor, id_eq,
            bind_tc_ok]
          change mapResult _ (Before.Cursor_retain_suffix next suffix >>= _) =
            (After.Cursor_retain_suffix (cursor next) suffix >>= _)
          simp only [← retain_suffix_eq, mapResult_bind, bind_mapResult]
          congr 1
          funext retained
          cases retained with
          | Err error => rfl
          | Ok final =>
            change mapResult _ (Before.Cursor_offset final >>= _) =
              (After.Cursor_offset (cursor final) >>= _)
            simp only [← offset_eq, mapResult_bind]
            congr 1
            funext offset
            simp only [← remaining_len_eq, ← finish_eq, bind_mapResult]
            rfl

theorem stampError_discriminant_eq (value : Before.StampError) :
    (read_discriminant (stampError value) : Std.Isize) = read_discriminant value := by
  cases value <;> rfl

theorem vectorError_discriminant_eq (value : Before.VectorError) :
    (read_discriminant (vectorError value) : Std.Isize) = read_discriminant value := by
  cases value <;> rfl

theorem countError_discriminant_eq (value : Before.CountError) :
    (read_discriminant (countError value) : Std.Isize) = read_discriminant value := by
  cases value <;> rfl

theorem collection_discriminant_eq (value : Before.Collection) :
    (read_discriminant (collection value) : Std.Isize) = read_discriminant value := by
  cases value <;> rfl

theorem field_discriminant_eq (value : Before.Field) :
    (read_discriminant (field value) : Std.Isize) = read_discriminant value := by
  cases value <;> rfl

theorem decodeError_discriminant_eq (value : Before.DecodeError) :
    (read_discriminant (decodeError value) : Std.Isize) = read_discriminant value := by
  cases value <;> rfl

/-- info: 'ReaderComposition.cursor_inj' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ReaderComposition.cursor_inj
/-- info: 'ReaderComposition.dot_inj' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ReaderComposition.dot_inj
/-- info: 'ReaderComposition.stampError_inj' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ReaderComposition.stampError_inj
/-- info: 'ReaderComposition.vectorError_inj' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ReaderComposition.vectorError_inj
/-- info: 'ReaderComposition.countError_inj' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ReaderComposition.countError_inj
/-- info: 'ReaderComposition.collection_inj' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ReaderComposition.collection_inj
/-- info: 'ReaderComposition.field_inj' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ReaderComposition.field_inj
/-- info: 'ReaderComposition.decodeError_inj' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ReaderComposition.decodeError_inj
/-- info: 'ReaderComposition.mapResult_injective' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ReaderComposition.mapResult_injective
/-- info: 'ReaderComposition.mapRustResult_injective' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ReaderComposition.mapRustResult_injective
/-- info: 'ReaderComposition.mapResult_bind' does not depend on any axioms -/
#guard_msgs in
#print axioms ReaderComposition.mapResult_bind
/-- info: 'ReaderComposition.bind_mapResult' does not depend on any axioms -/
#guard_msgs in
#print axioms ReaderComposition.bind_mapResult
/-- info: 'ReaderComposition.new_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ReaderComposition.new_eq
/-- info: 'ReaderComposition.offset_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ReaderComposition.offset_eq
/-- info: 'ReaderComposition.remaining_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ReaderComposition.remaining_eq
/-- info: 'ReaderComposition.remaining_len_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ReaderComposition.remaining_len_eq
/-- info: 'ReaderComposition.take_array_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ReaderComposition.take_array_eq
/-- info: 'ReaderComposition.preflight_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ReaderComposition.preflight_eq
/-- info: 'ReaderComposition.finish_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ReaderComposition.finish_eq
/-- info: 'ReaderComposition.read_u64_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ReaderComposition.read_u64_eq
/-- info: 'ReaderComposition.read_u32_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ReaderComposition.read_u32_eq
/-- info: 'ReaderComposition.read_array_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ReaderComposition.read_array_eq
/-- info: 'ReaderComposition.read_u8_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ReaderComposition.read_u8_eq
/-- info: 'ReaderComposition.read_count_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ReaderComposition.read_count_eq
/-- info: 'ReaderComposition.remaining_root_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ReaderComposition.remaining_root_eq
/-- info: 'ReaderComposition.retain_suffix_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ReaderComposition.retain_suffix_eq
/-- info: 'ReaderComposition.snapshotOutput_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ReaderComposition.snapshotOutput_injective
/-- info: 'ReaderComposition.snapshot_root_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ReaderComposition.snapshot_root_eq
/-- info: 'ReaderComposition.stampError_discriminant_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ReaderComposition.stampError_discriminant_eq
/-- info: 'ReaderComposition.vectorError_discriminant_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ReaderComposition.vectorError_discriminant_eq
/-- info: 'ReaderComposition.countError_discriminant_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ReaderComposition.countError_discriminant_eq
/-- info: 'ReaderComposition.collection_discriminant_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ReaderComposition.collection_discriminant_eq
/-- info: 'ReaderComposition.field_discriminant_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ReaderComposition.field_discriminant_eq
/-- info: 'ReaderComposition.decodeError_discriminant_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ReaderComposition.decodeError_discriminant_eq

end ReaderComposition
