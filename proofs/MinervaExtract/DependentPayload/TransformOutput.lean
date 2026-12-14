import DependentPayload.TransformAccounting
import DependentPayload.TransformEvaluation

namespace DependentPayload.Transform

open Aeneas Aeneas.Std Result dependent_payload

private theorem zero_val : (0#usize).val = 0 := rfl

private theorem overwrite_zero_prefix {A : Type} (buffer values : List A)
    (space : values.length ≤ buffer.length) :
    (overwrite buffer 0 values).take values.length = values := by
  simpa only [Nat.zero_add, List.take_zero, List.nil_append] using
    overwrite_prefix buffer 0 values (by simpa only [Nat.zero_add] using space)

def decodeFrom : ℕ → List ℕ → List Std.Usize → List (List Std.Usize)
  | _, [], _ => []
  | start, stop :: rest, atoms =>
    atoms.take (stop - start) :: decodeFrom stop rest (atoms.drop (stop - start))

theorem decodeFrom_length (start : ℕ) (ends : List ℕ) (atoms : List Std.Usize) :
    (decodeFrom start ends atoms).length = ends.length := by
  induction ends generalizing start atoms with
  | nil => rfl
  | cons stop rest ih => simp only [decodeFrom, List.length_cons, ih]

theorem decodeFrom_bounded (start : ℕ) (ends : List ℕ) (atoms : List Std.Usize) :
    ∀ clause ∈ decodeFrom start ends atoms, clause.length ≤ atoms.length := by
  induction ends generalizing start atoms with
  | nil => simp [decodeFrom]
  | cons stop rest ih =>
    intro clause member
    simp only [decodeFrom, List.mem_cons] at member
    rcases member with rfl | member
    · simp only [List.length_take]; omega
    · have := ih stop (atoms.drop (stop - start)) clause member
      simp only [List.length_drop] at this
      omega

theorem decode_serialized (start : ℕ) (clauses : List (List Std.Usize)) (suffix : List Std.Usize) :
    decodeFrom start (clauseEnds start clauses) (clauses.flatten ++ suffix) = clauses := by
  induction clauses generalizing start with
  | nil => rfl
  | cons clause rest ih =>
    simp only [clauseEnds, decodeFrom, Nat.add_sub_cancel_left, List.flatten_cons, List.append_assoc,
      List.take_left, List.drop_left, ih]

def decodedClauses (value : transform.Transformed) : List (List Std.Usize) :=
  decodeFrom 0 ((value.ends.val.map (fun n => n.val)).take value.written.clauses.val)
    (value.atoms.val.take value.written.atoms.val)

theorem decodedClauses_bounded (value : transform.Transformed) :
    ∀ clause ∈ decodedClauses value, clause.length ≤ Std.Usize.max := by
  intro clause member
  have h := decodeFrom_bounded 0 _ _ clause member
  have bound := value.atoms.property
  simp only [List.length_take] at h
  omega

def decodedRegion (value : transform.Transformed) : Region where
  clauses := ⟨(decodedClauses value).pmap
    (fun atoms bound => (⟨⟨atoms, bound⟩⟩ : Clause)) (decodedClauses_bounded value), by
      have bound := value.ends.property
      simp only [List.length_pmap, decodedClauses, decodeFrom_length, List.length_take, List.length_map]
      omega⟩

theorem decodedRegion_contents (value : transform.Transformed) :
    Materialization.contents (decodedRegion value).clauses.val = decodedClauses value := by
  unfold decodedRegion Materialization.contents
  rw [List.map_pmap]
  simp [List.pmap_eq_map]

def viewState (value : transform.Transformed) (remaining : Std.Usize) : State :=
  state value.ends value.atoms value.bits value.written remaining

theorem initial_bounded (ends atoms : Slice Std.Usize) (bits : Slice Bool) (remaining : Std.Usize) :
    Bounded (state ends atoms bits ⟨0#usize, 0#usize, 0#usize⟩ remaining) := by
  constructor <;> simp [state]

theorem returned_success {source : Record} {ends atoms : Slice Std.Usize} {bits : Slice Bool}
    {remaining rest : Std.Usize} {value : transform.Transformed}
    {buffers : Slice Std.Usize × Slice Std.Usize × Slice Bool}
    (returned : transform.transform source ends atoms bits remaining = ok (.Ok value, buffers, rest)) :
    value.world = source.world ∧ value.index = source.index ∧ value.tag = source.tag ∧
      value.ends = buffers.1 ∧ value.atoms = buffers.2.1 ∧ value.bits = buffers.2.2 ∧
      viewState value rest = fillResult source (state ends atoms bits ⟨0#usize, 0#usize, 0#usize⟩ remaining) ∧
      Accounting (state ends atoms bits ⟨0#usize, 0#usize, 0#usize⟩ remaining) (viewState value rest)
        (Materialization.output source.index source.payload).length
        (Materialization.output source.index source.payload).flatten.length source.payload.bits.val.length
        (transformCost source) := by
  obtain ⟨model, bound⟩ := returned_model returned
  rcases bound with ⟨hw, hi, ht, he, ha, hb⟩
  have success : fillModel source (state ends atoms bits ⟨0#usize, 0#usize, 0#usize⟩ remaining) =
      (.Ok (), viewState value rest) := by
    simpa only [observe, viewState, he, ha, hb] using model.symm
  exact ⟨hw, hi, ht, he, ha, hb, fill_success (initial_bounded _ _ _ _) success,
    fill_accounting (initial_bounded _ _ _ _) success⟩

theorem returned_clauses {source : Record} {ends atoms : Slice Std.Usize} {bits : Slice Bool}
    {remaining rest : Std.Usize} {value : transform.Transformed}
    {buffers : Slice Std.Usize × Slice Std.Usize × Slice Bool}
    (returned : transform.transform source ends atoms bits remaining = ok (.Ok value, buffers, rest)) :
    decodedClauses value = Materialization.output source.index source.payload := by
  obtain ⟨_, _, _, _, _, _, hs, ac⟩ := returned_success returned
  have es : (Materialization.output source.index source.payload).length ≤ ends.val.length := by
    have := ac.bounded.clauses
    rw [ac.endsLength, ac.clauses_eq] at this
    simpa only [state, List.length_map, zero_val, Nat.zero_add] using this
  have ats : (Materialization.output source.index source.payload).flatten.length ≤ atoms.val.length := by
    have := ac.bounded.atoms
    rw [ac.atomsLength, ac.atoms_eq] at this
    simpa only [state, zero_val, Nat.zero_add] using this
  change decodeFrom 0 ((viewState value rest).ends.take (viewState value rest).clauses)
    ((viewState value rest).atoms.take (viewState value rest).usedAtoms) = _
  rw [hs]
  simp only [fillResult, spend, flipResult, regionResult, state, zero_val, Nat.zero_add]
  rw [show (Materialization.output source.index source.payload).length =
    (clauseEnds 0 (Materialization.output source.index source.payload)).length by rw [clauseEnds_length]]
  erw [overwrite_zero_prefix _ _ (by simpa only [clauseEnds_length, List.length_map] using es),
    overwrite_zero_prefix _ _ ats]
  simpa only [List.append_nil] using decode_serialized 0 (Materialization.output source.index source.payload) []

theorem returned_bits {source : Record} {ends atoms : Slice Std.Usize} {bits : Slice Bool}
    {remaining rest : Std.Usize} {value : transform.Transformed}
    {buffers : Slice Std.Usize × Slice Std.Usize × Slice Bool}
    (returned : transform.transform source ends atoms bits remaining = ok (.Ok value, buffers, rest)) :
    value.bits.val.take value.written.bits.val = source.payload.bits.val.map Bool.not := by
  obtain ⟨_, _, _, _, _, _, hs, ac⟩ := returned_success returned
  have space : source.payload.bits.val.length ≤ bits.val.length := by
    have := ac.bounded.bits
    rw [ac.bitsLength, ac.bits_eq] at this
    simpa only [state, zero_val, Nat.zero_add] using this
  change (viewState value rest).bits.take (viewState value rest).usedBits = _
  rw [hs]
  simp only [fillResult, spend, flipResult, regionResult, state, zero_val, Nat.zero_add]
  rw [show source.payload.bits.val.length = (source.payload.bits.val.map Bool.not).length by simp]
  exact overwrite_zero_prefix _ _ (by simpa only [List.length_map] using space)

theorem completes (source : Record) (ends atoms : Slice Std.Usize) (bits : Slice Bool) (remaining : Std.Usize)
    (endsSpace : (Materialization.output source.index source.payload).length ≤ ends.val.length)
    (atomSpace : (Materialization.output source.index source.payload).flatten.length ≤ atoms.val.length)
    (bitSpace : source.payload.bits.val.length ≤ bits.val.length)
    (work : transformCost source ≤ remaining.val) :
    ∃ value buffers rest, transform.transform source ends atoms bits remaining = ok (.Ok value, buffers, rest) := by
  obtain ⟨⟨result, buffers, rest⟩, he, hm, _⟩ := Transform.transform source ends atoms bits remaining
  rw [fill_complete _ _ (by simpa only [state, zero_val, List.length_map, Nat.zero_add] using endsSpace)
    (by simpa only [state, zero_val, Nat.zero_add] using atomSpace)
    (by simpa only [state, zero_val, Nat.zero_add] using bitSpace) work] at hm
  cases result with
  | Err error => simp [observe] at hm
  | Ok value => exact ⟨value, buffers, rest, he⟩

end DependentPayload.Transform

/-- info: 'DependentPayload.Transform.decodeFrom_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Transform.decodeFrom_length

/-- info: 'DependentPayload.Transform.decodeFrom_bounded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.decodeFrom_bounded

/-- info: 'DependentPayload.Transform.decode_serialized' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Transform.decode_serialized

/-- info: 'DependentPayload.Transform.decodedClauses_bounded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.decodedClauses_bounded

/-- info: 'DependentPayload.Transform.decodedRegion_contents' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.decodedRegion_contents

/-- info: 'DependentPayload.Transform.initial_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.initial_bounded

/-- info: 'DependentPayload.Transform.returned_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.returned_success

/-- info: 'DependentPayload.Transform.returned_clauses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.returned_clauses

/-- info: 'DependentPayload.Transform.returned_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.returned_bits

/-- info: 'DependentPayload.Transform.completes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.completes

/-- info: 'DependentPayload.Transform.decodedRegion' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Transform.decodedRegion
