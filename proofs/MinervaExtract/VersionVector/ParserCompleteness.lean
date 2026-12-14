/- Canonical-input completeness for the generated VersionVector parser. -/
import VersionVector.Preservation
import ScalarCasts

open Aeneas Aeneas.Std Result ControlFlow Error WP
open minerva

namespace VersionVector.Wire

private def rowListBytes (rows : List CanonicalRow) : List Std.U8 :=
  rows.flatMap fun row => row.bytes.val

private def rowListEntries (rows : List CanonicalRow) : List (Key × Value) :=
  rows.map fun row => (row.station, row.counter)

private def rowListLastStation (rows : List CanonicalRow) : Option Key :=
  rows.getLast?.map CanonicalRow.station

@[simp]
private theorem rowListBytes_cons (row : CanonicalRow) (rows : List CanonicalRow) :
    rowListBytes (row :: rows) = row.bytes.val ++ rowListBytes rows := rfl

@[simp]
private theorem rowListEntries_append (left right : List CanonicalRow) :
    rowListEntries (left ++ right) =
      rowListEntries left ++ rowListEntries right := by
  simp [rowListEntries]

private theorem rowListBytes_length (rows : List CanonicalRow) :
    (rowListBytes rows).length = rows.length * 12 := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
      simp only [rowListBytes_cons, List.length_append, ih, List.length_cons]
      have rowLength : row.bytes.val.length = 12 := by simp
      omega

/-- A generated loop state is an exact split of one canonical row sequence. -/
private def CompleteRowsState (target : CanonicalRows)
    (remaining : Slice Std.U8) (map : Map) (previous : Option Key) : Prop :=
  ∃ consumed pending,
    target.rows = consumed ++ pending ∧
      remaining.val = rowListBytes pending ∧
      map.entries = rowListEntries consumed ∧
      previous = rowListLastStation consumed

private theorem consumed_before_next (target : CanonicalRows)
    (consumed rest : List CanonicalRow) (row : CanonicalRow)
    (split : target.rows = consumed ++ row :: rest) :
    ∀ pair ∈ rowListEntries consumed, pair.1.val < row.station.val := by
  have ordered : target.rows.Pairwise StationSeparated := target.ordered.pairwise
  rw [split] at ordered
  have cross := (List.pairwise_append.mp ordered).2.2
  intro pair member
  rcases List.mem_map.mp member with ⟨held, heldMember, rfl⟩
  exact cross held heldMember row (by simp)

set_option maxHeartbeats 1000000 in
/-- The generated row loop accepts every canonical row sequence and returns
    its exact ordered map while preserving the caller's tail. -/
theorem from_prefix_loop_complete (entries tail : Slice Std.U8)
    (rows : CanonicalRows) (exact : entries.val = rows.bytes) :
    minerva.metis.version_vector.wire.VersionVector.from_prefix_loop
        entries tail { entries := [] } none
      ⦃ result => result = core.result.Result.Ok
          ({ counters := { entries := rows.entries } }, tail) ⦄ := by
  unfold minerva.metis.version_vector.wire.VersionVector.from_prefix_loop
  apply loop.spec_decr_nat
    (measure := fun state : Slice Std.U8 × Map × Option Key =>
      state.1.length)
    (inv := fun state => CompleteRowsState rows state.1 state.2.1 state.2.2)
    (post := fun result => result = core.result.Result.Ok
      ({ counters := { entries := rows.entries } }, tail))
    (body := fun state =>
      minerva.metis.version_vector.wire.VersionVector.from_prefix_loop.body
        tail state.1 state.2.1 state.2.2)
    (x := (entries, { entries := [] }, none))
  · intro state active
    rcases state with ⟨remaining, map, previous⟩
    rcases active with
      ⟨consumed, pending, targetSplit, remainingExact, mapExact, previousExact⟩
    simp only at targetSplit remainingExact mapExact previousExact ⊢
    have targetEntries : rows.entries =
        rowListEntries consumed ++ rowListEntries pending := by
      change rowListEntries rows.rows = _
      rw [targetSplit, rowListEntries_append]
    have mapIdentity : map = { entries := rowListEntries consumed } := by
      cases map
      simp_all
    rw [mapIdentity]
    unfold minerva.metis.version_vector.wire.VersionVector.from_prefix_loop.body
    unfold core.slice.Slice.split_first_chunk
    split
    · rename_i splitWithin
      change 12 ≤ remaining.length at splitWithin
      cases pending with
      | nil =>
          simp [rowListBytes] at remainingExact
          have : remaining.length = 0 := by
            change remaining.val.length = 0
            rw [remainingExact]
            rfl
          omega
      | cons row rest =>
          simp only [bind_tc_ok]
          step* +splitIte +splitMatch
          all_goals
            have rowBytesExact :
                (MinervaExtract.SliceModel.chunk remaining 12#usize
                  splitWithin).val = row.bytes.val := by
              simp [MinervaExtract.SliceModel.chunk, remainingExact,
                rowListBytes]
            have stationValue : station = core.num.U32.from_be_bytes
                (Array.make 4#usize [s0, s1, s2, s3]) := by
              apply U32.bv_eq_imp_eq
              simpa only [core.num.U32.from_be_bytes] using station_post
            have counterValue : counter = core.num.U64.from_be_bytes
                (Array.make 8#usize [c0, c1, c2, c3, c4, c5, c6, c7]) := by
              apply U64.bv_eq_imp_eq
              simpa only [core.num.U64.from_be_bytes] using counter_post
            rcases row.decoded with
              ⟨rs0, rs1, rs2, rs3, rc0, rc1, rc2, rc3, rc4, rc5, rc6, rc7,
                hrs0, hrs1, hrs2, hrs3, hrc0, hrc1, hrc2, hrc3,
                hrc4, hrc5, hrc6, hrc7, rowStation, rowCounter⟩
            have stationExact : station = row.station := by
              rw [stationValue, rowStation]
              congr 2
              all_goals simp_all
            have counterExact : counter = row.counter := by
              rw [counterValue, rowCounter]
              congr 2
              all_goals simp_all
            have counterNonzero : ¬counter = 0#u64 := by
              rw [counterExact]
              apply UScalar.ne_of_val_ne
              exact Nat.ne_of_gt row.positive
            have restExact :
                (MinervaExtract.SliceModel.dropView remaining 12#usize).val =
                  rowListBytes rest := by
              simp [MinervaExtract.SliceModel.dropView, remainingExact,
                rowListBytes]
            have before := consumed_before_next rows consumed rest row targetSplit
            have nextMap := insert_after (rowListEntries consumed)
              row.station row.counter before
            have nextTarget : rows.rows =
                (consumed ++ [row]) ++ rest := by
              simpa only [List.append_assoc, List.singleton_append] using targetSplit
          all_goals
            have previousBefore (prior : Key) (selected : previous = some prior) :
                prior.val < row.station.val := by
              cases consumed with
              | nil =>
                  have impossible : (none : Option Key) = some prior :=
                    previousExact.symm.trans selected
                  contradiction
              | cons first more =>
                  let last := (first :: more).getLast (by simp)
                  have lastBefore := before (last.station, last.counter) (by
                    apply List.mem_map.mpr
                    exact ⟨last, List.getLast_mem _, rfl⟩)
                  have lastOption : (first :: more).getLast? = some last :=
                    List.getLast?_eq_some_getLast (by simp)
                  have previousLast : previous = some last.station := by
                    rw [previousExact]
                    simp [rowListLastStation, lastOption]
                  have selectedExact : prior = last.station := by
                    exact (Option.some.inj (previousLast.symm.trans selected)).symm
                  subst prior
                  exact lastBefore
          all_goals first
            | (exfalso; apply counterNonzero; assumption)
            | (exfalso;
               have priorBefore := previousBefore _ (by assumption);
               scalar_tac)
            | skip
          all_goals rw [stationExact, counterExact, nextMap]
          all_goals simp only [bind_tc_ok]
          all_goals constructor
          all_goals
            first
            | (refine ⟨consumed ++ [row], rest, nextTarget, restExact, ?_, ?_⟩;
               · simp [rowListEntries]
               · simp [rowListLastStation])
            | (have remainingLength := rowListBytes_length (row :: rest);
               have restLength := rowListBytes_length rest;
               change (MinervaExtract.SliceModel.dropView remaining
                 12#usize).val.length < remaining.val.length;
               rw [restExact, remainingExact];
               rw [rowListBytes_length, rowListBytes_length];
               simp)
    · rename_i tooShort
      simp only [bind_tc_ok]
      have pendingEmpty : pending = [] := by
        by_contra nonempty
        obtain ⟨row, rest, rfl⟩ := List.exists_cons_of_ne_nil nonempty
        have length := rowListBytes_length (row :: rest)
        change ¬12 ≤ remaining.length at tooShort
        have remainingLength : remaining.length =
            (rowListBytes (row :: rest)).length :=
          congrArg List.length remainingExact
        have atLeast : 12 ≤ (rowListBytes (row :: rest)).length := by
          rw [length]
          simp
        apply tooShort
        rw [remainingLength]
        exact atLeast
      subst pending
      simp only [rowListBytes, rowListEntries, List.append_nil] at targetSplit remainingExact targetEntries
      have remainingEmpty : remaining.val = [] := remainingExact
      simp
      simpa [rowListEntries] using targetEntries.symm
  · change CompleteRowsState rows entries { entries := [] } none
    unfold CompleteRowsState
    refine ⟨[], rows.rows, by simp, ?_, by simp [rowListEntries], by simp [rowListLastStation]⟩
    simpa [CanonicalRows.bytes, rowListBytes] using exact

private theorem inspect_frame_complete (bytes tail : Slice Std.U8)
    (header : Array Std.U8 5#usize) (rows : CanonicalRows)
    (headerSem : HeaderSem header rows.rows.length)
    (source : bytes.val = header.val ++ rows.bytes ++ tail.val) :
    minerva.metis.version_vector.wire.inspect_frame bytes
      ⦃ result => ∃ frame,
        result = core.result.Result.Ok frame ∧
          frame.entries.val = rows.bytes ∧
          frame.tail = tail ∧
          frame.entry_count.val = rows.rows.length ⦄ := by
  rcases headerSem with
    ⟨headerVersion, h0, h1, h2, h3, headerBytes, versionValue, countValue⟩
  have headerWithin : 5 ≤ bytes.length := by
    change 5 ≤ bytes.val.length
    rw [source]
    simp
  have rowsBytesWithin : rows.bytes.length ≤ Std.Usize.max := by
    have bytesBound := bytes.property
    have contained : rows.bytes.length ≤ bytes.val.length := by
      rw [source]
      simp
      omega
    exact contained.trans bytesBound
  unfold minerva.metis.version_vector.wire.inspect_frame
  unfold core.slice.Slice.split_first_chunk
  split
  · rename_i splitWithin
    simp only [bind_tc_ok]
    step* +splitIte +splitMatch
    all_goals
      have selectedHeader :
          (MinervaExtract.SliceModel.chunk bytes 5#usize splitWithin).val =
            header.val := by
        simp [MinervaExtract.SliceModel.chunk, source]
      have versionExact : version = headerVersion := by simp_all
      have b0Exact : c0 = h0 := by simp_all
      have b1Exact : c1 = h1 := by simp_all
      have b2Exact : c2 = h2 := by simp_all
      have b3Exact : c3 = h3 := by simp_all
      have tagExact : version =
          minerva.metis.version_vector.wire.VV_WIRE_V1 := by
        apply UScalar.eq_of_val_eq
        simp [versionExact, versionValue,
          minerva.metis.version_vector.wire.VV_WIRE_V1]
    · exfalso
      simp_all
    · have countExact : count.val = rows.rows.length := by
        have decoded : count = core.num.U32.from_be_bytes
            (Array.make 4#usize [c0, c1, c2, c3]) := by
          apply U32.bv_eq_imp_eq
          simpa only [core.num.U32.from_be_bytes] using count_post
        rw [decoded, b0Exact, b1Exact, b2Exact, b3Exact]
        exact countValue
      have rowsLength := CanonicalRows.bytes_length rows
      have sourceLength : bytes.length =
          5 + rows.rows.length * 12 + tail.length := by
        change bytes.val.length =
          5 + rows.rows.length * 12 + tail.val.length
        rw [source, List.length_append, List.length_append, rowsLength]
        simp
      unfold minerva.metis.version_vector.wire.usize_saturating_from_u64
      simp only [lift]
      simp only [bind_tc_ok]
      step
      · have countBound := count.hBounds
        rw [core.convert.num.FromU64U32.from_val_eq,
          MinervaExtract.ScalarCasts.usize_to_u64_val]
        unfold minerva.metis.version_vector.wire.VV_WIRE_ENTRY_LEN
        simp [Std.U64.max, Std.U64.numBits, UScalarTy.numBits]
          at countBound ⊢
        omega
      · rename_i rowBytes rowBytesPost
        step
        · have countBound := count.hBounds
          rw [i_post, i3_post,
            MinervaExtract.ScalarCasts.usize_to_u64_val]
          unfold minerva.metis.version_vector.wire.VV_WIRE_HEADER_LEN
          unfold minerva.metis.version_vector.wire.VV_WIRE_ENTRY_LEN
          rw [core.convert.num.FromU64U32.from_val_eq]
          simp [Std.U64.max, Std.U64.numBits, UScalarTy.numBits]
            at countBound ⊢
          omega
        · rename_i frameLength frameLengthPost
          have frameExact : frame_len.val =
              5 + rows.rows.length * 12 := by
            rw [frame_len_post, i3_post, i_post,
              core.convert.num.FromU64U32.from_val_eq,
              MinervaExtract.ScalarCasts.usize_to_u64_val,
              countExact]
            simp [minerva.metis.version_vector.wire.VV_WIRE_HEADER_LEN,
              minerva.metis.version_vector.wire.VV_WIRE_ENTRY_LEN]
          have frameWithin : frame_len.val ≤ Std.Usize.max := by
            rw [frameExact]
            have bytesBound := bytes.property
            change bytes.val.length ≤ Std.Usize.max at bytesBound
            rw [source, List.length_append, List.length_append, rowsLength]
              at bytesBound
            have headerLength : header.val.length = 5 := by simp
            omega
          split
          · rename_i saturated
            exfalso
            have maxCast :=
              MinervaExtract.ScalarCasts.usize_to_u64_val core.num.Usize.MAX
            have maxValue : core.num.Usize.MAX.val = Std.Usize.max := by
              exact UScalar.ofNatCore_val_eq _
            simp only [UScalar.lt_equiv, maxCast] at saturated
            rw [maxValue] at saturated
            omega
          · rename_i notSaturated
            have frameInBounds :
                frame_len.val < 2 ^ UScalarTy.Usize.numBits := by
              change frame_len.val < 2 ^ System.Platform.numBits
              have maxSucc := Usize.max_succ_eq_pow
              omega
            have frameCast : (UScalar.cast .Usize frame_len).val =
                frame_len.val :=
              UScalar.cast_val_mod_pow_of_inBounds_eq .Usize frame_len
                frameInBounds
            simp only [bind_tc_ok]
            have inputCast :=
              MinervaExtract.ScalarCasts.usize_to_u64_val bytes.len
            have enough : ¬(UScalar.cast .U64 bytes.len < frame_len) := by
              simp only [UScalar.lt_equiv, inputCast]
              rw [frameExact, Slice.len_val, sourceLength]
              omega
            simp only [enough, ↓reduceIte]
            step
            · rw [frameCast, frameExact]
              simp [minerva.metis.version_vector.wire.VV_WIRE_HEADER_LEN]
            · rename_i entryBytes entryBytesPost
              have entryBytesExact : entry_bytes.val = rows.bytes.length := by
                rw [entry_bytes_post1, frameCast, frameExact, rowsLength]
                simp [minerva.metis.version_vector.wire.VV_WIRE_HEADER_LEN]
              unfold core.slice.Slice.split_at_checked
              split
              · rename_i entriesWithin
                simp only [bind_tc_ok]
                refine ⟨{
                  entries := MinervaExtract.SliceModel.takeView
                    (MinervaExtract.SliceModel.dropView bytes 5#usize)
                    entry_bytes entriesWithin
                  tail := MinervaExtract.SliceModel.dropView
                    (MinervaExtract.SliceModel.dropView bytes 5#usize)
                    entry_bytes
                  entry_count := count
                }, rfl, ?_, ?_, countExact⟩
                · simp [MinervaExtract.SliceModel.takeView,
                    MinervaExtract.SliceModel.dropView, source,
                    entryBytesExact]
                · apply Subtype.ext
                  simp [MinervaExtract.SliceModel.dropView, source,
                    entryBytesExact]
              · rename_i entriesTooShort
                exfalso
                apply entriesTooShort
                change entry_bytes.val ≤
                  (MinervaExtract.SliceModel.dropView bytes 5#usize).val.length
                rw [entryBytesExact]
                simp [MinervaExtract.SliceModel.dropView, source]
  · rename_i tooShort
    change ¬5 ≤ bytes.length at tooShort
    contradiction

/-- Every canonical representation is accepted as one exact prefix and the
    supplied affine tail is returned unchanged. -/
theorem from_prefix_complete (bytes tail : Slice Std.U8) (vector : Vector)
    (wireBytes : List Std.U8) (canonical : CanonicalRep vector wireBytes)
    (decomposition : bytes.val = wireBytes ++ tail.val) :
    minerva.metis.version_vector.wire.VersionVector.from_prefix bytes
      ⦃ result => result = core.result.Result.Ok (vector, tail) ⦄ := by
  rcases canonical with
    ⟨header, rows, headerSem, wireExact, vectorEntries⟩
  have source : bytes.val = header.val ++ rows.bytes ++ tail.val := by
    rw [decomposition, wireExact, List.append_assoc]
  unfold minerva.metis.version_vector.wire.VersionVector.from_prefix
  step with (inspect_frame_complete bytes tail header rows headerSem source)
  rw [r_post1]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
    alloc.collections.btree.map.BTreeMapKVGlobal.new]
  step with (from_prefix_loop_complete r.entries r.tail rows r_post2)
  rw [result_post, r_post3]
  rcases vector with ⟨⟨entries⟩⟩
  simp_all

def vecSlice (bytes : alloc.vec.Vec Std.U8) : Slice Std.U8 :=
  ⟨bytes.val, bytes.property⟩

def emptySlice : Slice Std.U8 :=
  ⟨[], by simp⟩

/-- Every canonical representation is accepted by the production whole-frame
    decoder. -/
theorem from_bytes_complete (bytes : Slice Std.U8) (vector : Vector)
    (canonical : CanonicalRep vector bytes.val) :
    minerva.metis.version_vector.wire.version_vector_decoder_extraction_root
        bytes
      ⦃ result => result = core.result.Result.Ok vector ⦄ := by
  unfold minerva.metis.version_vector.wire.version_vector_decoder_extraction_root
  unfold minerva.metis.version_vector.wire.VersionVector.from_bytes
  step with (from_prefix_complete bytes emptySlice vector bytes.val canonical
    (by simp [emptySlice]))
  rw [r_post]
  simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.slice.Slice.is_empty, emptySlice]

/-- Every admitted successful production encoding is accepted in full by the
    generated prefix parser. -/
theorem encoder_prefix_round_trip (vector : Vector)
    (admitted : EncoderAdmissible vector) :
    minerva.metis.version_vector.wire.version_vector_encoder_extraction_root
        vector
      ⦃ encoded =>
        match encoded with
        | core.result.Result.Ok bytes =>
            minerva.metis.version_vector.wire.VersionVector.from_prefix
                (vecSlice bytes)
              ⦃ decoded => decoded =
                core.result.Result.Ok (vector, emptySlice) ⦄
        | core.result.Result.Err _ => False ⦄ := by
  step with (encoder_canonical vector admitted)
  rw [encoded_post1]
  exact from_prefix_complete (vecSlice encoded) emptySlice vector encoded.val
    encoded_post2 (by simp [vecSlice, emptySlice])

/-- Every admitted successful production encoding is accepted in full by the
    generated production decoder. -/
theorem encoder_round_trip (vector : Vector)
    (admitted : EncoderAdmissible vector) :
    minerva.metis.version_vector.wire.version_vector_encoder_extraction_root
        vector
      ⦃ encoded =>
        match encoded with
        | core.result.Result.Ok bytes =>
            minerva.metis.version_vector.wire.version_vector_decoder_extraction_root
                (vecSlice bytes)
              ⦃ decoded => decoded = core.result.Result.Ok vector ⦄
        | core.result.Result.Err _ => False ⦄ := by
  step with (encoder_canonical vector admitted)
  rw [encoded_post1]
  exact from_bytes_complete (vecSlice encoded) vector encoded_post2

/-- A merge of well-formed production values needs only the independent frame
    bound to enter the prefix round-trip theorem. -/
theorem merge_encoder_prefix_round_trip (left right : Vector)
    (leftWellFormed : EncoderWellFormed left)
    (rightWellFormed : EncoderWellFormed right) :
    minerva.metis.version_vector.lattice.version_vector_merge_extraction_root
        left right
      ⦃ merged => EncoderRepresentable merged →
        minerva.metis.version_vector.wire.version_vector_encoder_extraction_root
            merged
          ⦃ encoded =>
            match encoded with
            | core.result.Result.Ok bytes =>
                minerva.metis.version_vector.wire.VersionVector.from_prefix
                    (vecSlice bytes)
                  ⦃ decoded => decoded =
                    core.result.Result.Ok (merged, emptySlice) ⦄
            | core.result.Result.Err _ => False ⦄ ⦄ := by
  step with (merge_preserves_wellFormed left right
    leftWellFormed rightWellFormed)
  exact encoder_prefix_round_trip merged ⟨merged_post2, merged_post1⟩

/-- A merge of well-formed production values needs no repeated semantic
    premise at the whole-frame codec boundary. -/
theorem merge_encoder_round_trip (left right : Vector)
    (leftWellFormed : EncoderWellFormed left)
    (rightWellFormed : EncoderWellFormed right) :
    minerva.metis.version_vector.lattice.version_vector_merge_extraction_root
        left right
      ⦃ merged => EncoderRepresentable merged →
        minerva.metis.version_vector.wire.version_vector_encoder_extraction_root
            merged
          ⦃ encoded =>
            match encoded with
            | core.result.Result.Ok bytes =>
                minerva.metis.version_vector.wire.version_vector_decoder_extraction_root
                    (vecSlice bytes)
                  ⦃ decoded => decoded = core.result.Result.Ok merged ⦄
            | core.result.Result.Err _ => False ⦄ ⦄ := by
  step with (merge_preserves_wellFormed left right
    leftWellFormed rightWellFormed)
  exact encoder_round_trip merged ⟨merged_post2, merged_post1⟩

/-- info: 'VersionVector.Wire.from_prefix_loop_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.from_prefix_loop_complete

/-- info: 'VersionVector.Wire.from_prefix_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.from_prefix_complete

/-- info: 'VersionVector.Wire.from_bytes_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.from_bytes_complete

/-- info: 'VersionVector.Wire.encoder_prefix_round_trip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.encoder_prefix_round_trip

/-- info: 'VersionVector.Wire.encoder_round_trip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.encoder_round_trip

/-- info: 'VersionVector.Wire.merge_encoder_prefix_round_trip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.merge_encoder_prefix_round_trip

/-- info: 'VersionVector.Wire.merge_encoder_round_trip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.merge_encoder_round_trip

end VersionVector.Wire
