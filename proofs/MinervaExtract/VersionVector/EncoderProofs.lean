/- Production encoder membership in the canonical wire relation. -/
import CollectionBounds
import VersionVector.WireProofs
import VersionVector.Proofs
import ByteVec
import WireWords
import ListChain

open Aeneas Aeneas.Std Result ControlFlow Error WP
open minerva

namespace VersionVector.Wire

def encodedRowBytes (station : Key) (counter : Value) : EntryBytes :=
  Array.make 12#usize
    ((core.num.U32.to_be_bytes station).val ++
      (core.num.U64.to_be_bytes counter).val)

private theorem encoded_row_rep (station : Key) (counter : Value) :
    RowRep (encodedRowBytes station counter) station counter := by
  let stationBytes := core.num.U32.to_be_bytes station
  let counterBytes := core.num.U64.to_be_bytes counter
  refine ⟨stationBytes.val[0]!, stationBytes.val[1]!, stationBytes.val[2]!,
    stationBytes.val[3]!, counterBytes.val[0]!, counterBytes.val[1]!,
    counterBytes.val[2]!, counterBytes.val[3]!, counterBytes.val[4]!,
    counterBytes.val[5]!, counterBytes.val[6]!, counterBytes.val[7]!,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (simp [encodedRowBytes, Array.make, stationBytes, counterBytes]; done)
    | skip
  · have rebuilt :
        Array.make 4#usize [stationBytes.val[0]!, stationBytes.val[1]!,
          stationBytes.val[2]!, stationBytes.val[3]!] = stationBytes := by
      apply Subtype.ext
      exact (MinervaExtract.BigEndian.array_four_rebuild stationBytes).symm
    rw [rebuilt]
    exact (MinervaExtract.BigEndian.u32_from_to_be station).symm
  · have rebuilt :
        Array.make 8#usize [counterBytes.val[0]!, counterBytes.val[1]!,
          counterBytes.val[2]!, counterBytes.val[3]!, counterBytes.val[4]!,
          counterBytes.val[5]!, counterBytes.val[6]!, counterBytes.val[7]!] =
            counterBytes := by
      apply Subtype.ext
      exact (MinervaExtract.BigEndian.array_eight_rebuild counterBytes).symm
    rw [rebuilt]
    exact (MinervaExtract.BigEndian.u64_from_to_be counter).symm

def encodedRow (station : Key) (counter : Value)
    (positive : 0 < counter.val) : CanonicalRow where
  bytes := encodedRowBytes station counter
  station := station
  counter := counter
  decoded := encoded_row_rep station counter
  positive := positive

def encodedRows : (entries : List (Key × Value)) →
    VersionVector.Positive entries → List CanonicalRow
  | [], _ => []
  | (station, counter) :: rest, positive =>
      encodedRow station counter positive.1 :: encodedRows rest positive.2

def encodeEntries : List (Key × Value) → List Std.U8
  | [] => []
  | pair :: rest =>
      (core.num.U32.to_be_bytes pair.1).val ++
        (core.num.U64.to_be_bytes pair.2).val ++ encodeEntries rest

@[simp]
private theorem encodedRows_entries (entries : List (Key × Value))
    (positive : VersionVector.Positive entries) :
    (encodedRows entries positive).map
        (fun row => (row.station, row.counter)) = entries := by
  induction entries with
  | nil => rfl
  | cons pair rest ih =>
      rcases pair with ⟨station, counter⟩
      simp [encodedRows, encodedRow, ih]

@[simp]
private theorem encodedRows_bytes (entries : List (Key × Value))
    (positive : VersionVector.Positive entries) :
    (encodedRows entries positive).flatMap (fun row => row.bytes.val) =
      encodeEntries entries := by
  induction entries with
  | nil => rfl
  | cons pair rest ih =>
      rcases pair with ⟨station, counter⟩
      simp [encodedRows, encodedRow, encodedRowBytes, Array.make,
        encodeEntries, ih]

private theorem encodedRows_ordered (entries : List (Key × Value))
    (positive : VersionVector.Positive entries)
    (ordered : entries.IsChain EntrySeparated) :
    (encodedRows entries positive).IsChain StationSeparated := by
  induction entries with
  | nil => exact .nil
  | cons first rest ih =>
      cases rest with
      | nil => exact .singleton _
      | cons second tail =>
          rcases first with ⟨firstStation, firstCounter⟩
          rcases second with ⟨secondStation, secondCounter⟩
          have source := List.isChain_cons_cons.mp ordered
          apply List.IsChain.cons_cons
          · exact source.1
          · exact ih positive.2 source.2

def encoderRows (entries : List (Key × Value))
    (positive : VersionVector.Positive entries)
    (ordered : entries.IsChain EntrySeparated) : CanonicalRows where
  rows := encodedRows entries positive
  ordered := encodedRows_ordered entries positive ordered

@[simp]
theorem encoderRows_entries (entries : List (Key × Value))
    (positive : VersionVector.Positive entries)
    (ordered : entries.IsChain EntrySeparated) :
    (encoderRows entries positive ordered).entries = entries := by
  simp [encoderRows, CanonicalRows.entries]

@[simp]
theorem encoderRows_bytes (entries : List (Key × Value))
    (positive : VersionVector.Positive entries)
    (ordered : entries.IsChain EntrySeparated) :
    (encoderRows entries positive ordered).bytes = encodeEntries entries := by
  simp [encoderRows, CanonicalRows.bytes]

/-- Representation invariants supplied by the production `BTreeMap` and
    zero-eliding mutation API. -/
def EncoderWellFormed (vector : Vector) : Prop :=
  MinervaExtract.OrderedEntries.Canonical vector.counters.entries

/-- Canonical rows retain the decoder's positive-counter evidence after
    erasure to finite-map entries. -/
theorem CanonicalRows.entries_positive (rows : CanonicalRows) :
    VersionVector.Positive rows.entries := by
  unfold CanonicalRows.entries
  induction rows.rows with
  | nil => exact trivial
  | cons row rest ih => exact ⟨row.positive, ih⟩

/-- Canonical row order is exactly the order observed by the encoder. -/
theorem CanonicalRows.entries_ordered (rows : CanonicalRows) :
    VersionVector.Ordered rows.entries := by
  unfold CanonicalRows.entries VersionVector.Ordered
  apply MinervaExtract.ListChain.map
    (R := StationSeparated) (S := VersionVector.EntrySeparated)
    (fun row : CanonicalRow => (row.station, row.counter))
  · intro left right separated
    exact separated
  · exact rows.ordered

/-- The relational wire format carries the complete semantic precondition of
    the production encoder. -/
theorem canonicalRep_wellFormed (vector : Vector) (wireBytes : List Std.U8)
    (canonical : CanonicalRep vector wireBytes) : EncoderWellFormed vector := by
  rcases canonical with
    ⟨header, rows, headerSem, wireExact, vectorEntries⟩
  unfold EncoderWellFormed
  rw [vectorEntries]
  exact ⟨rows.entries_positive, rows.entries_ordered⟩

/-- Every successful generated prefix decode satisfies the encoder's semantic
    domain, independently of the input's remaining suffix. -/
theorem from_prefix_success_wellFormed (bytes tail : Slice Std.U8)
    (vector : Vector)
    (accepted :
      minerva.metis.version_vector.wire.VersionVector.from_prefix bytes =
        ok (core.result.Result.Ok (vector, tail))) :
    EncoderWellFormed vector := by
  rcases from_prefix_success_canonical bytes tail vector accepted with
    ⟨wireBytes, decomposition, canonical⟩
  exact canonicalRep_wellFormed vector wireBytes canonical

/-- Every successful generated whole-frame decode satisfies the same semantic
    domain. Tail rejection cannot manufacture a vector. -/
theorem from_bytes_success_wellFormed (bytes : Slice Std.U8) (vector : Vector)
    (accepted :
      minerva.metis.version_vector.wire.version_vector_decoder_extraction_root
          bytes = ok (core.result.Result.Ok vector)) :
    EncoderWellFormed vector := by
  unfold minerva.metis.version_vector.wire.version_vector_decoder_extraction_root
    minerva.metis.version_vector.wire.VersionVector.from_bytes at accepted
  generalize prefixEq :
      minerva.metis.version_vector.wire.VersionVector.from_prefix bytes =
        prefixResult at accepted
  cases prefixResult with
  | fail error => simp at accepted
  | div => simp at accepted
  | ok result =>
      cases result with
      | Err error =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
            at accepted
      | Ok pair =>
          rcases pair with ⟨decoded, tail⟩
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.slice.Slice.is_empty] at accepted
          split at accepted
          · have decodedExact : decoded = vector := by simpa using accepted
            subst decoded
            exact from_prefix_success_wellFormed bytes tail vector prefixEq
          · generalize differenceEq : Slice.len bytes - Slice.len tail =
                difference at accepted
            cases difference <;> simp at accepted

/-- An entry count whose complete V1 frame fits the wire and host limits. -/
def EncoderCountRepresentable (entryCount : ℕ) : Prop :=
  entryCount ≤ Std.U32.max ∧
    5 + entryCount * 12 ≤ Std.Isize.max.toNat

/-- Values whose entry count is representable by the V1 encoder. -/
def EncoderRepresentable (vector : Vector) : Prop :=
  EncoderCountRepresentable vector.counters.entries.length

/-- Exact semantic domain on which encoding succeeds in the functional
    reservation model. -/
def EncoderAdmissible (vector : Vector) : Prop :=
  EncoderRepresentable vector ∧ EncoderWellFormed vector

def encodedHeader (count : Std.U32) : Array Std.U8 5#usize :=
  Array.make 5#usize (1#u8 :: (core.num.U32.to_be_bytes count).val)

private theorem encoded_header_sem (count : Std.U32) (rowCount : Nat)
    (countExact : count.val = rowCount) :
    HeaderSem (encodedHeader count) rowCount := by
  let countBytes := core.num.U32.to_be_bytes count
  refine ⟨1#u8, countBytes.val[0]!, countBytes.val[1]!,
    countBytes.val[2]!, countBytes.val[3]!, ?_, rfl, ?_⟩
  · unfold encodedHeader Array.make
    simp only [countBytes]
    rw [MinervaExtract.BigEndian.array_four_rebuild]
    simp
  · have rebuilt :
        Array.make 4#usize [countBytes.val[0]!, countBytes.val[1]!,
          countBytes.val[2]!, countBytes.val[3]!] = countBytes := by
      apply Subtype.ext
      exact (MinervaExtract.BigEndian.array_four_rebuild countBytes).symm
    rw [rebuilt, MinervaExtract.BigEndian.u32_from_to_be, countExact]

@[simp]
theorem encodeEntries_length (entries : List (Key × Value)) :
    (encodeEntries entries).length = entries.length * 12 := by
  induction entries with
  | nil => rfl
  | cons pair rest ih =>
      rcases pair with ⟨station, counter⟩
      simp only [encodeEntries, List.length_append, Array.length_eq,
        List.length_cons, ih]
      scalar_tac

private theorem to_bytes_body_nil (out : alloc.vec.Vec Std.U8) :
    minerva.metis.version_vector.wire.VersionVector.to_bytes_loop.body
        { remaining := [] } out = ok (done out) := by
  rfl

private theorem to_bytes_body_cons (station : Key) (counter : Value)
    (rest : List (Key × Value)) (out : alloc.vec.Vec Std.U8)
    (within : out.val.length + 12 ≤ Std.Usize.max) :
    minerva.metis.version_vector.wire.VersionVector.to_bytes_loop.body
        { remaining := (station, counter) :: rest } out
      ⦃ flow => ∃ nextOut,
        flow = cont ({ remaining := rest }, nextOut) ∧
          nextOut.val = out.val ++
            (core.num.U32.to_be_bytes station).val ++
            (core.num.U64.to_be_bytes counter).val ⦄ := by
  unfold minerva.metis.version_vector.wire.VersionVector.to_bytes_loop.body
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
  simp only [bind_tc_ok]
  step*
  have firstWithin : out.val.length + s.val.length ≤ Std.Usize.max := by
    have sLength : s.val.length = 4 := by
      rw [s_post]
      simp [Array.to_slice]
    omega
  step with (MinervaExtract.ByteVec.extendFromSlice_exact out s firstWithin)
  step*
  have sLength : s.val.length = 4 := by
    rw [s_post]
    simp [Array.to_slice]
  have out1Length : out1.val.length = out.val.length + 4 := by
    rw [out1_post]
    simp [sLength]
  have s1Length : s1.val.length = 8 := by
    rw [s1_post]
    simp [Array.to_slice]
  have secondWithin : out1.val.length + s1.val.length ≤ Std.Usize.max := by
    omega
  step with (MinervaExtract.ByteVec.extendFromSlice_exact out1 s1 secondWithin)
  refine ⟨out2, rfl, ?_⟩
  have aExact : a = core.num.U32.to_be_bytes station := by
    apply Subtype.ext
    exact a_post
  have a1Exact : a1 = core.num.U64.to_be_bytes counter := by
    apply Subtype.ext
    exact a1_post
  simp_all

theorem to_bytes_loop_exact
    (iter : alloc.collections.btree.map.Iter Key Value)
    (out : alloc.vec.Vec Std.U8)
    (within : out.val.length + (encodeEntries iter.remaining).length ≤
      Std.Usize.max) :
    minerva.metis.version_vector.wire.VersionVector.to_bytes_loop iter out
      ⦃ result => result.val = out.val ++ encodeEntries iter.remaining ⦄ := by
  unfold minerva.metis.version_vector.wire.VersionVector.to_bytes_loop
  let target := out.val ++ encodeEntries iter.remaining
  apply loop.spec_decr_nat
    (measure := fun state : alloc.collections.btree.map.Iter Key Value ×
        alloc.vec.Vec Std.U8 => state.1.remaining.length)
    (inv := fun state =>
      state.2.val ++ encodeEntries state.1.remaining = target ∧
        state.2.val.length + (encodeEntries state.1.remaining).length ≤
          Std.Usize.max)
    (post := fun result => result.val = target)
    (body := fun state =>
      minerva.metis.version_vector.wire.VersionVector.to_bytes_loop.body
        state.1 state.2)
    (x := (iter, out))
  · intro state invariant
    rcases state with ⟨nextIter, nextOut⟩
    rcases nextIter with ⟨schedule⟩
    simp only at invariant ⊢
    cases schedule with
    | nil =>
        rw [to_bytes_body_nil]
        simpa [encodeEntries] using invariant.1
    | cons pair rest =>
        rcases pair with ⟨station, counter⟩
        have headWithin : nextOut.val.length + 12 ≤ Std.Usize.max := by
          have capacity := invariant.2
          simp only [encodeEntries, List.length_append, Array.length_eq] at capacity
          scalar_tac
        step with (to_bytes_body_cons station counter rest nextOut headWithin)
        rw [r_post1]
        constructor
        · rw [r_post2]
          simpa only [encodeEntries, List.append_assoc] using invariant.1
        · constructor
          · rw [r_post2]
            have capacity := invariant.2
            simp only [encodeEntries, List.length_append, Array.length_eq] at capacity ⊢
            scalar_tac
          · simp
  · dsimp [target]
    exact ⟨rfl, within⟩

private theorem isize_max_toNat_le_usize_max :
    Std.Isize.max.toNat ≤ Std.Usize.max := by
  cases System.Platform.numBits_eq <;> rename_i bits <;>
    simp [Std.Isize.max, Std.Isize.numBits, Std.Usize.max,
      Std.Usize.numBits, bits]

private theorem max_frame_len_exact :
    minerva.metis.version_vector.wire.VV_MAX_FRAME_LEN
      ⦃ limit => limit.val = Std.Isize.max.toNat ⦄ := by
  unfold minerva.metis.version_vector.wire.VV_MAX_FRAME_LEN
  simp only [WP.spec_ok]
  cases System.Platform.numBits_eq <;> rename_i bits <;>
    simp [IScalar.hcast_val_eq, core.num.Isize.MAX, Std.Isize.max,
      Std.Isize.numBits, bits]

private theorem encode_plan_exact (vector : Vector)
    (representable : EncoderRepresentable vector) :
    minerva.metis.version_vector.wire.V1EncodePlan.for_vector vector
      ⦃ result => ∃ plan,
        result = core.result.Result.Ok plan ∧
          plan.entry_count.val = vector.counters.entries.length ∧
          plan.encoded_len.val =
            5 + vector.counters.entries.length * 12 ⦄ := by
  rcases representable with ⟨countWithin, frameWithin⟩
  have mapWithin : vector.counters.entries.length ≤ Std.Usize.max := by
    scalar_tac
  unfold minerva.metis.version_vector.wire.V1EncodePlan.for_vector
  step with
    (MinervaExtract.CollectionBounds.btree_map_len_exact
      vector.counters mapWithin)
  step with max_frame_len_exact
  unfold minerva.metis.version_vector.wire.V1EncodePlan.for_entries
  step*
  rcases r_post1 (by omega) with ⟨count, rfl, countExact⟩
  all_goals
    simp_all [minerva.metis.version_vector.wire.VV_WIRE_ENTRY_LEN,
      minerva.metis.version_vector.wire.VV_WIRE_HEADER_LEN]
    <;> scalar_tac

theorem encoder_exact (vector : Vector) (admitted : EncoderAdmissible vector) :
    minerva.metis.version_vector.wire.version_vector_encoder_extraction_root vector
      ⦃ result => ∃ bytes count,
        result = core.result.Result.Ok bytes ∧
          count.val = vector.counters.entries.length ∧
          bytes.val = (encodedHeader count).val ++
            encodeEntries vector.counters.entries ⦄ := by
  rcases admitted with ⟨representable, wellFormed⟩
  rcases representable with ⟨countWithin, frameWithin⟩
  unfold minerva.metis.version_vector.wire.version_vector_encoder_extraction_root
    minerva.metis.version_vector.wire.VersionVector.to_bytes
  step with (encode_plan_exact vector ⟨countWithin, frameWithin⟩)
  rw [r_post1]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  unfold alloc.vec.Vec.try_reserve_exact
  simp only [bind_tc_ok]
  step with alloc.vec.Vec.push_spec
  · simp only [List.length_nil]
    have bound := Usize.cMax_bound_concrete
    omega
  step*
  have headerWithin : result.val.length + s.val.length ≤ Std.Usize.max := by
    have out1Length : result.val.length = 1 := by
      rw [result_post]
      simp
    have sLength : s.val.length = 4 := by
      rw [s_post]
      simp [Array.to_slice]
    have bound := Usize.cMax_bound_concrete
    omega
  step with (MinervaExtract.ByteVec.extendFromSlice_exact result s headerWithin)
  have prefixLength : out2.val.length = 5 := by
    rw [out2_post, result_post]
    simp [s_post, Array.to_slice]
  have loopWithin : out2.val.length +
      (encodeEntries vector.counters.entries).length ≤ Std.Usize.max := by
    rw [prefixLength, encodeEntries_length]
    have isizeWithinUsize := isize_max_toNat_le_usize_max
    omega
  unfold SharedABTreeMap.Insts.CoreIterTraitsCollectIntoIteratorPairSharedAKSharedAVIter.into_iter
  simp only [bind_tc_ok]
  step with (to_bytes_loop_exact
    { remaining := vector.counters.entries } out2 loopWithin)
  have outputLength : out3.val.length = r.encoded_len.val := by
    rw [out3_post]
    simp only [List.length_append, encodeEntries_length, prefixLength,
      r_post3]
  have outputLengthScalar : alloc.vec.Vec.len out3 = r.encoded_len := by
    scalar_tac
  rw [outputLengthScalar]
  step*
  refine ⟨out3, r.entry_count, rfl, r_post2, ?_⟩
  rw [out3_post]
  have countArrayExact : a = core.num.U32.to_be_bytes r.entry_count := by
      apply Subtype.ext
      exact a_post
  have headerExact : out2.val = (encodedHeader r.entry_count).val := by
      rw [out2_post, result_post]
      unfold minerva.metis.version_vector.wire.VV_WIRE_V1
      simp [encodedHeader, Array.make,
        s_post, Array.to_slice, countArrayExact]
  rw [headerExact]

/-- Every admitted production encoding inhabits the parser's functional
    canonical representation. -/
theorem encoder_canonical (vector : Vector) (admitted : EncoderAdmissible vector) :
    minerva.metis.version_vector.wire.version_vector_encoder_extraction_root vector
      ⦃ result => ∃ bytes,
        result = core.result.Result.Ok bytes ∧
          CanonicalRep vector bytes.val ⦄ := by
  rcases admitted with ⟨representable, positive, ordered⟩
  step with (encoder_exact vector ⟨representable, positive, ordered⟩)
  rename_i count encodedResult
  let rows := encoderRows vector.counters.entries positive ordered
  have rowLength : rows.rows.length = vector.counters.entries.length := by
    have entries := congrArg List.length
      (encodedRows_entries vector.counters.entries positive)
    dsimp [rows, encoderRows]
    simpa only [List.length_map] using entries
  refine ⟨result, result_post1, encodedHeader count, rows, ?_, ?_, ?_⟩
  · exact encoded_header_sem count rows.rows.length (by
      rw [result_post2, rowLength])
  · rw [result_post3]
    simp [rows]
  · simp [rows]

/-- info: 'VersionVector.Wire.encoder_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.encoder_exact

/-- info: 'VersionVector.Wire.encoderRows_entries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.encoderRows_entries

/-- info: 'VersionVector.Wire.encoderRows_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.encoderRows_bytes

/-- info: 'VersionVector.Wire.CanonicalRows.entries_positive' does not depend on any axioms -/
#guard_msgs in #print axioms VersionVector.Wire.CanonicalRows.entries_positive

/-- info: 'VersionVector.Wire.CanonicalRows.entries_ordered' does not depend on any axioms -/
#guard_msgs in #print axioms VersionVector.Wire.CanonicalRows.entries_ordered

/-- info: 'VersionVector.Wire.encodeEntries_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.encodeEntries_length

/-- info: 'VersionVector.Wire.to_bytes_loop_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.to_bytes_loop_exact

/-- info: 'VersionVector.Wire.encoder_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.encoder_canonical

/-- info: 'VersionVector.Wire.canonicalRep_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.canonicalRep_wellFormed

/-- info: 'VersionVector.Wire.from_prefix_success_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.from_prefix_success_wellFormed

/-- info: 'VersionVector.Wire.from_bytes_success_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.from_bytes_success_wellFormed

end VersionVector.Wire
