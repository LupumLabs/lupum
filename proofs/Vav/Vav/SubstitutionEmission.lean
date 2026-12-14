import Vav.SubstitutionPreflight
import Vav.Checker.Canonical
import ByteVec

/-! The extracted emitter appends the exact canonical encoding within its byte bound. -/

namespace Vav.SubstitutionEmission

open Aeneas Aeneas.Std Result vav_core Indexed SubstitutionExecution SubstitutionPreflight

private def successorPrefix : List U8 := [40#u8, 102#u8, 115#u8, 117#u8, 99#u8, 32#u8]

private def successorPrefixes (count : Nat) : List U8 :=
  (List.replicate count successorPrefix).flatten

private theorem successorPrefixes_length (count : Nat) :
    (successorPrefixes count).length = 6 * count := by
  induction count with
  | zero => rfl
  | succ count ih =>
      simp only [successorPrefixes, List.replicate_succ, List.flatten_cons,
        List.length_append] at *
      change 6 + _ = _
      omega

private theorem indexBytes_split (count : Nat) :
    indexBytes count = successorPrefixes count ++ indexBytes 0 ++ List.replicate count 41#u8 := by
  induction count with
  | zero => rfl
  | succ count ih =>
      change successorPrefix ++ indexBytes count ++ [41#u8] = _
      rw [ih]
      have closing : 41#u8 :: List.replicate count 41#u8 =
          List.replicate count 41#u8 ++ [41#u8] := by
        rw [← List.replicate_succ, List.replicate_succ']
      simp only [successorPrefixes, List.replicate_succ, List.flatten_cons,
        closing, List.append_assoc]

private theorem emit_prefix (bytes : alloc.vec.Vec U8) (remaining : Usize)
    (room : bytes.val.length + 6 * remaining.val ≤ Usize.max) :
    ∃ output, substitution.emit_loop0 bytes remaining = ok output ∧
      output.val = bytes.val ++ successorPrefixes remaining.val := by
  generalize remainingValue : remaining.val = count at *
  induction count generalizing bytes remaining with
  | zero =>
      refine ⟨bytes, ?_, by simp [successorPrefixes]⟩
      rw [substitution.emit_loop0, loop.eq_1]
      simp [substitution.emit_loop0.body, remainingValue]
  | succ count ih =>
      let suffix := Array.to_slice (Array.make 6#usize successorPrefix (by rfl))
      obtain ⟨extended, appended, exactBytes⟩ := WP.spec_imp_exists
        (MinervaExtract.ByteVec.extendFromSlice_exact bytes suffix (by
          change bytes.val.length + 6 ≤ Usize.max
          omega))
      obtain ⟨next, subtracted, nextValue⟩ := WP.spec_imp_exists
        (Usize.sub_spec (x := remaining) (y := 1#usize) (by scalar_tac))
      have nextCount : next.val = count := by scalar_tac
      obtain ⟨output, emitted, exactOutput⟩ := ih extended next nextCount (by
        rw [exactBytes, List.length_append]
        change bytes.val.length + 6 + 6 * count ≤ Usize.max
        omega)
      refine ⟨output, ?_, ?_⟩
      · dsimp only [suffix, successorPrefix] at appended
        rw [substitution.emit_loop0, loop.eq_1]
        dsimp only
        rw [substitution.emit_loop0.body]
        simp only [show remaining > 0#usize by scalar_tac, ↓reduceIte, lift, bind_tc_ok,
          appended, subtracted]
        exact emitted
      · rw [exactOutput, exactBytes]
        simp only [successorPrefixes, List.replicate_succ, List.flatten_cons,
          List.append_assoc]
        rfl

private theorem emit_suffix (bytes : alloc.vec.Vec U8) (remaining : Usize)
    (room : bytes.val.length + remaining.val ≤ Usize.max) :
    ∃ output, substitution.emit_loop1 bytes remaining = ok output ∧
      output.val = bytes.val ++ List.replicate remaining.val 41#u8 := by
  generalize remainingValue : remaining.val = count at *
  induction count generalizing bytes remaining with
  | zero =>
      refine ⟨bytes, ?_, by simp⟩
      rw [substitution.emit_loop1, loop.eq_1]
      simp [substitution.emit_loop1.body, remainingValue]
  | succ count ih =>
      obtain ⟨extended, appended, exactBytes⟩ := WP.spec_imp_exists
        (alloc.vec.Vec.push_spec bytes 41#u8 (by omega))
      obtain ⟨next, subtracted, nextValue⟩ := WP.spec_imp_exists
        (Usize.sub_spec (x := remaining) (y := 1#usize) (by scalar_tac))
      have nextCount : next.val = count := by scalar_tac
      obtain ⟨output, emitted, exactOutput⟩ := ih extended next nextCount (by
        rw [exactBytes, List.length_append]
        simp only [List.length_cons, List.length_nil]
        omega)
      refine ⟨output, ?_, ?_⟩
      · rw [substitution.emit_loop1, loop.eq_1]
        simp only [substitution.emit_loop1.body,
          show remaining > 0#usize by scalar_tac, ↓reduceIte,
          appended, subtracted, bind_tc_ok]
        exact emitted
      · rw [exactOutput, exactBytes]
        simp only [List.replicate_succ, List.append_assoc, List.singleton_append]

/-- Every intermediate append fits whenever the complete canonical output fits. -/
theorem emit (lowered : core.Term) (bytes : alloc.vec.Vec U8)
    (room : bytes.val.length + (targetCanonicalBytes lowered).length ≤ Usize.max) :
    ∃ output, substitution.emit lowered bytes = ok output ∧
      output.val = bytes.val ++ targetCanonicalBytes lowered := by
  induction lowered generalizing bytes with
  | Literal value =>
      cases value
      · rw [substitution.emit]
        simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_tc_ok]
        exact WP.spec_imp_exists (MinervaExtract.ByteVec.extendFromSlice_exact bytes
            (Array.to_slice (Array.make 11#usize
              [40#u8, 108#u8, 105#u8, 116#u8, 32#u8, 102#u8, 97#u8, 108#u8,
               115#u8, 101#u8, 41#u8])) room)
      · rw [substitution.emit]
        simp only [↓reduceIte, lift, bind_tc_ok]
        exact WP.spec_imp_exists (MinervaExtract.ByteVec.extendFromSlice_exact bytes
            (Array.to_slice (Array.make 10#usize
              [40#u8, 108#u8, 105#u8, 116#u8, 32#u8, 116#u8, 114#u8, 117#u8,
               101#u8, 41#u8])) room)
  | Parameter index =>
      have total : bytes.val.length + 13 + 7 * index.val ≤ Usize.max := by
        simp only [targetCanonicalBytes, List.length_append, List.length_cons,
          List.length_nil, indexBytes_length] at room
        omega
      obtain ⟨header, headerRun, headerBytes⟩ := WP.spec_imp_exists
        (MinervaExtract.ByteVec.extendFromSlice_exact bytes
          (Array.to_slice (Array.make 7#usize
            [40#u8, 112#u8, 97#u8, 114#u8, 97#u8, 109#u8, 32#u8])) (by
          change bytes.val.length + 7 ≤ Usize.max
          omega))
      have headerLength : header.val.length = bytes.val.length + 7 := by
        rw [headerBytes, List.length_append]; rfl
      obtain ⟨opened, openedRun, openedBytes⟩ := emit_prefix header index (by omega)
      have openedLength : opened.val.length = bytes.val.length + 7 + 6 * index.val := by
        rw [openedBytes, List.length_append, headerLength, successorPrefixes_length]
      obtain ⟨zero, zeroRun, zeroBytes⟩ := WP.spec_imp_exists
        (MinervaExtract.ByteVec.extendFromSlice_exact opened
          (Array.to_slice (Array.make 5#usize [102#u8, 122#u8, 101#u8, 114#u8, 111#u8])) (by
          change opened.val.length + 5 ≤ Usize.max
          omega))
      have zeroLength : zero.val.length = bytes.val.length + 12 + 6 * index.val := by
        rw [zeroBytes, List.length_append]
        change opened.val.length + 5 = _
        omega
      obtain ⟨closed, closedRun, closedBytes⟩ := emit_suffix zero index (by omega)
      have closedLength : closed.val.length = bytes.val.length + 12 + 7 * index.val := by
        rw [closedBytes, List.length_append, List.length_replicate, zeroLength]
        omega
      obtain ⟨output, outputRun, outputBytes⟩ := WP.spec_imp_exists
        (alloc.vec.Vec.push_spec closed 41#u8 (by omega))
      refine ⟨output, ?_, ?_⟩
      · simp only [substitution.emit, lift, bind_tc_ok, headerRun, openedRun,
          zeroRun, closedRun, outputRun]
      · rw [outputBytes, closedBytes, zeroBytes, openedBytes, headerBytes]
        conv_rhs => unfold targetCanonicalBytes; rw [indexBytes_split]
        simp only [Array.to_slice, Array.make, List.append_assoc]
        rfl
  | Choose condition yes no ihc ihy ihn =>
      have total : bytes.val.length + 11 + (targetCanonicalBytes condition).length +
          (targetCanonicalBytes yes).length + (targetCanonicalBytes no).length ≤ Usize.max := by
        simp only [targetCanonicalBytes, List.length_append, List.length_cons,
          List.length_nil] at room
        omega
      obtain ⟨header, headerRun, headerBytes⟩ := WP.spec_imp_exists
        (MinervaExtract.ByteVec.extendFromSlice_exact bytes
          (Array.to_slice (Array.make 8#usize
            [40#u8, 98#u8, 114#u8, 97#u8, 110#u8, 99#u8, 104#u8, 32#u8])) (by
          change bytes.val.length + 8 ≤ Usize.max
          omega))
      have headerLength : header.val.length = bytes.val.length + 8 := by
        rw [headerBytes, List.length_append]; rfl
      obtain ⟨conditionOut, conditionRun, conditionBytes⟩ := ihc header (by omega)
      have conditionLength : conditionOut.val.length = bytes.val.length + 8 +
          (targetCanonicalBytes condition).length := by
        rw [conditionBytes, List.length_append, headerLength]
      obtain ⟨first, firstRun, firstBytes⟩ := WP.spec_imp_exists
        (alloc.vec.Vec.push_spec conditionOut 32#u8 (by omega))
      have firstLength : first.val.length = conditionOut.val.length + 1 := by
        rw [firstBytes, List.length_append]; rfl
      obtain ⟨yesOut, yesRun, yesBytes⟩ := ihy first (by omega)
      have yesLength : yesOut.val.length = first.val.length +
          (targetCanonicalBytes yes).length := by
        rw [yesBytes, List.length_append]
      obtain ⟨second, secondRun, secondBytes⟩ := WP.spec_imp_exists
        (alloc.vec.Vec.push_spec yesOut 32#u8 (by omega))
      have secondLength : second.val.length = yesOut.val.length + 1 := by
        rw [secondBytes, List.length_append]; rfl
      obtain ⟨noOut, noRun, noBytes⟩ := ihn second (by omega)
      have noLength : noOut.val.length = second.val.length +
          (targetCanonicalBytes no).length := by
        rw [noBytes, List.length_append]
      obtain ⟨output, outputRun, outputBytes⟩ := WP.spec_imp_exists
        (alloc.vec.Vec.push_spec noOut 41#u8 (by omega))
      refine ⟨output, ?_, ?_⟩
      · simp only [substitution.emit, lift, bind_tc_ok, headerRun, conditionRun, firstRun,
          yesRun, secondRun, noRun, outputRun]
      · rw [outputBytes, noBytes, secondBytes, yesBytes, firstBytes, conditionBytes, headerBytes]
        simp only [targetCanonicalBytes, Array.to_slice, Array.make, List.append_assoc]

/-- Emission from an empty vector produces bytes accepted by the target checker. -/
theorem emit_validated (lowered : core.Term) (scope : Usize)
    (budget : (targetCanonicalBytes lowered).length ≤ 262144) :
    ∃ bytes, substitution.emit lowered (alloc.vec.Vec.new U8) = ok bytes ∧
      bytes.val = targetCanonicalBytes lowered ∧
      check.validate lowered scope scope (alloc.vec.Vec.deref bytes) = ok (.Ok ()) := by
  obtain ⟨bytes, emitted, canonical⟩ := emit lowered (alloc.vec.Vec.new U8)
    (by change 0 + (targetCanonicalBytes lowered).length ≤ Usize.max; scalar_tac)
  have exactBytes : bytes.val = targetCanonicalBytes lowered := canonical
  refine ⟨bytes, emitted, exactBytes, Checker.validate_canonical lowered scope _ exactBytes ?_⟩
  change bytes.val.length ≤ 262144
  rw [exactBytes]
  exact budget

/-- Measurement and expansion determine the bytes produced by the actual emitter. -/
theorem preflight_emission {source target : Nat} {lowered : core.Term}
    {indexed : Indexed.Term (source + 1)} (encodes : Encodes lowered indexed)
    (σ : Substitution source target) (replacements : Slice term.Term)
    (entries : Replacements σ replacements) (targetBound : target ≤ 7)
    (budgets : ∀ slot, WithinBudget ((σ slot).substitute (fun index => .param index.succ)))
    (budget : WithinBudget (indexed.substitute σ.lift)) :
    ∃ sizes size output bytes,
      substitution.measure_replacements replacements = ok (.Ok sizes) ∧
      substitution.measure_substituted lowered (alloc.vec.Vec.deref sizes) = ok (.Ok size) ∧
      substitution.expand lowered replacements = ok (.Ok output) ∧
      Encodes output (indexed.substitute σ.lift) ∧
      substitution.emit output (alloc.vec.Vec.with_capacity U8 size.bytes) = ok bytes ∧
      bytes.val = targetCanonicalBytes output ∧
      size.nodes.val = targetNodes output ∧ size.depth.val = targetDepth output ∧
      size.bytes.val = bytes.val.length ∧ bytes.val.length ≤ 262144 := by
  obtain ⟨sizes, size, output, measured, outputMeasured, expanded, outputEncoding,
    exactNodes, exactDepth, exactLength⟩ :=
    preflight_expansion encodes σ replacements entries targetBound budgets budget
  have lengthBound : (targetCanonicalBytes output).length ≤ 262144 := by
    rw [outputEncoding.encodingBytes_eq]
    exact budget.2.2
  obtain ⟨bytes, emitted, exactBytes⟩ := emit output
    (alloc.vec.Vec.with_capacity U8 size.bytes) (by
      change 0 + (targetCanonicalBytes output).length ≤ Usize.max
      scalar_tac)
  have canonical : bytes.val = targetCanonicalBytes output := exactBytes
  exact ⟨sizes, size, output, bytes, measured, outputMeasured, expanded, outputEncoding,
    emitted, canonical, exactNodes, exactDepth, by rw [canonical]; exact exactLength,
    by rw [canonical]; exact lengthBound⟩

end Vav.SubstitutionEmission

/-- info: 'Vav.SubstitutionEmission.emit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SubstitutionEmission.emit

/-- info: 'Vav.SubstitutionEmission.emit_validated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SubstitutionEmission.emit_validated

/-- info: 'Vav.SubstitutionEmission.preflight_emission' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.SubstitutionEmission.preflight_emission
