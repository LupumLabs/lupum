/- Bounded consuming-codec view of the generated have-set parser. -/
import Pure.BoundedCodec
import Pure.Prefix.Decoder

open Aeneas Aeneas.Std

namespace pure

namespace HaveSetCodec

namespace Bounded

/-- A flat decoded value whose canonical spelling fits in one Rust slice. -/
structure Value where
  decoded : PureDecoded
  encodable : (encodedFrameBytes decoded).length ≤ Std.Usize.max

namespace Value

/-- The generated flat value represents one canonical frame and records its
    exact encoded prefix length. -/
def Canonical (value : Value) : Prop :=
  ∃ frame : CanonicalFrame,
    ∃ wire : WireFrame,
      flatStationValues value.decoded.stations.val = frame.headers ∧
        flatRunValues value.decoded.runs.val = frame.flatRuns ∧
        value.decoded.consumed.val =
          (encodedFrameBytes value.decoded).length ∧
        value.decoded.stations.val = wire.headers ∧
        value.decoded.runs.val = wire.runs ∧
        value.decoded.consumed.val = 5 + wire.bytes.length ∧
        wire.CountAdmissible

end Value

/-- Package a successful decoded value once its proved spelling is bounded. -/
private def valueOfSuccess (success : PureDecodeSuccess) : Option Value :=
  if within : (encodedFrameBytes success.decoded).length ≤ Std.Usize.max then
    some ⟨success.decoded, within⟩
  else
    none

/-- Packaging a bounded value preserves its decoded fields exactly. -/
theorem valueOfSuccess_exact (value : Value) (remainder : Std.U64) :
    valueOfSuccess
        { decoded := value.decoded, remaining_budget := remainder } =
      some value := by
  unfold valueOfSuccess
  split
  · apply congrArg some
    cases value
    rfl
  · rename_i outside
    exact (outside value.encodable).elim

private theorem valueOfSuccess_decoded {success : PureDecodeSuccess}
    {value : Value} (packaged : valueOfSuccess success = some value) :
    value.decoded = success.decoded := by
  unfold valueOfSuccess at packaged
  split at packaged
  · simpa using
      (congrArg (fun packaged => packaged.map Value.decoded) packaged).symm
  · contradiction

/-- Normalize the generated Aeneas result into the bounded codec result. -/
def decode (budget : Std.U64) (input : Slice Std.U8) :
    Option (Value × Slice Std.U8 × Std.U64) :=
  match decode_prefix_with_budget input budget with
  | .ok (.Ok success) =>
      match valueOfSuccess success with
      | some value =>
          some (value, input.drop success.decoded.consumed,
            success.remaining_budget)
      | none => none
  | _ => none

/-- The generated parser as a consuming codec on its actual Rust domains. -/
def codec : MinervaExtract.SliceConsumingPrefixCodec.Codec Std.U8 Value where
  encode value := ⟨encodedFrameBytes value.decoded, value.encodable⟩
  decode := decode
  static := Value.Canonical
  cost value := blockCost value.decoded.runs.val

private theorem generated_success
    {budget : Std.U64} {input : Slice Std.U8}
    {success : PureDecodeSuccess}
    (decoded : decode_prefix_with_budget input budget =
      .ok (.Ok success)) :
    success.decoded.consumed.val ≤ input.length ∧
      CanonicalDecoded budget success ∧
      input.val.take success.decoded.consumed.val =
        encodedFrameBytes success.decoded := by
  have specification := decode_prefix_with_budget_frame input budget
  rw [decoded] at specification
  exact specification

private theorem success_encoding_length
    {budget : Std.U64} {input : Slice Std.U8}
    {success : PureDecodeSuccess}
    (decoded : decode_prefix_with_budget input budget =
      .ok (.Ok success)) :
    (encodedFrameBytes success.decoded).length =
      success.decoded.consumed.val := by
  rcases generated_success decoded with ⟨withinInput, _, spelling⟩
  have lengths := congrArg List.length spelling
  simpa [List.length_take, Nat.min_eq_left withinInput] using lengths.symm

private theorem success_encodable
    {budget : Std.U64} {input : Slice Std.U8}
    {success : PureDecodeSuccess}
    (decoded : decode_prefix_with_budget input budget =
      .ok (.Ok success)) :
    (encodedFrameBytes success.decoded).length ≤ Std.Usize.max := by
  rw [success_encoding_length decoded]
  scalar_tac

/-- Every generated success enters the bounded codec with the same decoded
    value, tail, and remaining allowance. -/
theorem decode_of_generated_success
    {budget : Std.U64} {input : Slice Std.U8}
    {success : PureDecodeSuccess}
    (generated : decode_prefix_with_budget input budget =
      .ok (.Ok success)) :
    ∃ value : Value,
      codec.decode budget input =
          some (value, input.drop success.decoded.consumed,
            success.remaining_budget) ∧
        value.decoded = success.decoded := by
  let value : Value :=
    ⟨success.decoded, success_encodable generated⟩
  have packaged := valueOfSuccess_exact value success.remaining_budget
  have packagedExact : valueOfSuccess success = some value := by
    simpa [value] using packaged
  refine ⟨value, ?_, rfl⟩
  unfold codec decode
  simp [generated, packagedExact]

/-- Every bounded adapter success has the exact canonical prefix spelling. -/
theorem canonical {budget input value tail remainder}
    (success : codec.decode budget input =
      some (value, tail, remainder)) :
    input.val = (codec.encode value).val ++ tail.val := by
  unfold codec at success ⊢
  simp only at success ⊢
  unfold decode at success
  split at success <;> try contradiction
  rename_i generated generatedResult
  split at success <;> try contradiction
  rename_i bounded boundedEq
  simp only [Option.some.injEq, Prod.mk.injEq] at success
  rcases success with ⟨rfl, rfl, rfl⟩
  have decodedEq := valueOfSuccess_decoded boundedEq
  have boundedExact : bounded =
      ⟨generated.decoded, success_encodable generatedResult⟩ := by
    cases bounded
    simp_all
  subst bounded
  have state := generated_success generatedResult
  rcases state with ⟨_, _, spelling⟩
  rw [← spelling, Slice.getElem!_val_drop]
  exact (List.take_append_drop _ _).symm

/-- Every bounded adapter success carries canonical static validity. -/
theorem staticSound {budget input value tail remainder}
    (success : codec.decode budget input =
      some (value, tail, remainder)) :
    codec.static value := by
  unfold codec at success ⊢
  simp only at success ⊢
  unfold decode at success
  split at success <;> try contradiction
  rename_i generated generatedResult
  split at success <;> try contradiction
  rename_i bounded boundedEq
  simp only [Option.some.injEq, Prod.mk.injEq] at success
  rcases success with ⟨rfl, rfl, rfl⟩
  have decodedEq := valueOfSuccess_decoded boundedEq
  have boundedExact : bounded =
      ⟨generated.decoded, success_encodable generatedResult⟩ := by
    cases bounded
    simp_all
  subst bounded
  rcases (generated_success generatedResult).2.1 with
    ⟨frame, wire, stations, runs, _conservation, wireStations, wireRuns,
      consumed, admissible⟩
  exact ⟨frame, wire, stations, runs,
    (success_encoding_length generatedResult).symm, wireStations, wireRuns,
    consumed, admissible⟩

/-- Every bounded adapter success conserves the supplied `u64` allowance. -/
theorem conserve {budget input value tail remainder}
    (success : codec.decode budget input =
      some (value, tail, remainder)) :
    codec.cost value + remainder.val = budget.val := by
  unfold codec at success ⊢
  simp only at success ⊢
  unfold decode at success
  split at success <;> try contradiction
  rename_i generated generatedResult
  split at success <;> try contradiction
  rename_i bounded boundedEq
  simp only [Option.some.injEq, Prod.mk.injEq] at success
  rcases success with ⟨rfl, rfl, rfl⟩
  have decodedEq := valueOfSuccess_decoded boundedEq
  have boundedExact : bounded =
      ⟨generated.decoded, success_encodable generatedResult⟩ := by
    cases bounded
    simp_all
  subst bounded
  rcases (generated_success generatedResult).2.1 with
    ⟨frame, _, _, runs, conservation, _⟩
  have costEq := frame.blockCost_eq runs
  rw [costEq]
  exact conservation

end Bounded

end HaveSetCodec

end pure

/-! Adapter success reaches no additional generated external. -/

/-- info: 'pure.HaveSetCodec.Bounded.decode_of_generated_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pure.HaveSetCodec.Bounded.decode_of_generated_success

/-- info: 'pure.HaveSetCodec.Bounded.canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.HaveSetCodec.Bounded.canonical

/-- info: 'pure.HaveSetCodec.Bounded.staticSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.HaveSetCodec.Bounded.staticSound

/-- info: 'pure.HaveSetCodec.Bounded.conserve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pure.HaveSetCodec.Bounded.conserve

/-- info: 'pure.HaveSetCodec.Bounded.valueOfSuccess_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pure.HaveSetCodec.Bounded.valueOfSuccess_exact
