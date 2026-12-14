import MinervaOrder.FutureEvidenceCallablePayloadRecord

/-!
# Effective payload repacking along equality and world growth

Both operations return the actual packer output. Canonical seals make the
record laws strict while the decoder follows the native dependent family.
-/

namespace MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord

open CategoryTheory Seeds NativeCallable

universe u

variable {Atom : Type u} [DecidableEq Atom] {static fresh : Nat}
  {root target endpoint : Finset Atom}
  {layout : Layout Atom static fresh root} {scope : root ⟶ target}
  {left right third : CallablePair static fresh}

theorem transport_ready
    (same : (left.native layout).restrict scope = (right.native layout).restrict scope)
    (record : Record layout scope left) :
    (pack layout scope right record.input record.bits).isSome = true := by
  apply (pack_admitted _ _ _ _ _).mpr
  rw [← same]
  exact record.decode.admitted

def Record.transport
    (same : (left.native layout).restrict scope = (right.native layout).restrict scope)
    (record : Record layout scope left) : Record layout scope right :=
  (pack layout scope right record.input record.bits).get (transport_ready same record)

theorem transport_returned
    (same : (left.native layout).restrict scope = (right.native layout).restrict scope)
    (record : Record layout scope left) :
    pack layout scope right record.input record.bits = some (record.transport same) :=
  (Option.some_get (transport_ready same record)).symm

theorem transport_input
    (same : (left.native layout).restrict scope = (right.native layout).restrict scope)
    (record : Record layout scope left) : (record.transport same).input = record.input :=
  pack_input (transport_returned same record)

theorem transport_bits
    (same : (left.native layout).restrict scope = (right.native layout).restrict scope)
    (record : Record layout scope left) : (record.transport same).bits = record.bits :=
  pack_bits (transport_returned same record)

theorem transport_decode
    (same : (left.native layout).restrict scope = (right.native layout).restrict scope)
    (record : Record layout scope left) :
    (record.transport same).decode = record.decode.cast same := by
  apply Payload.ext
  · rw [Payload.cast_input, decode_input, decode_input, transport_input]
  · rw [Payload.cast_bits, decode_bits, decode_bits, transport_bits]

theorem transport_id (record : Record layout scope left) : record.transport rfl = record := by
  exact Record.ext (transport_input rfl record) (transport_bits rfl record)

theorem transport_comp
    (first : (left.native layout).restrict scope = (right.native layout).restrict scope)
    (second : (right.native layout).restrict scope = (third.native layout).restrict scope)
    (record : Record layout scope left) :
    (record.transport first).transport second = record.transport (first.trans second) := by
  apply Record.ext
  · simp only [transport_input]
  · simp only [transport_bits]

theorem transport_proof_irrel
    (first second : (left.native layout).restrict scope = (right.native layout).restrict scope)
    (record : Record layout scope left) : record.transport first = record.transport second := rfl

theorem grow_ready (record : Record layout scope left) (later : target ⟶ endpoint) :
    (pack layout (scope ≫ later) left record.input record.bits).isSome = true := by
  apply (pack_admitted _ _ _ _ _).mpr
  exact (record.decode.restrict later).admitted

def Record.grow (record : Record layout scope left) (later : target ⟶ endpoint) :
    Record layout (scope ≫ later) left :=
  (pack layout (scope ≫ later) left record.input record.bits).get (grow_ready record later)

theorem grow_returned (record : Record layout scope left) (later : target ⟶ endpoint) :
    pack layout (scope ≫ later) left record.input record.bits = some (record.grow later) :=
  (Option.some_get (grow_ready record later)).symm

theorem grow_input (record : Record layout scope left) (later : target ⟶ endpoint) :
    (record.grow later).input = record.input := pack_input (grow_returned record later)

theorem grow_bits (record : Record layout scope left) (later : target ⟶ endpoint) :
    (record.grow later).bits = record.bits := pack_bits (grow_returned record later)

theorem grow_id (record : Record layout scope left) : record.grow (𝟙 target) = record := by
  exact Record.ext (grow_input record _) (grow_bits record _)

theorem grow_comp (record : Record layout scope left) (first : target ⟶ endpoint)
    {last : Finset Atom} (second : endpoint ⟶ last) :
    (record.grow first).grow second = record.grow (first ≫ second) := by
  apply Record.ext
  · simp only [grow_input]
  · simp only [grow_bits]

theorem grow_decode (record : Record layout scope left) (later : target ⟶ endpoint) :
    (record.grow later).decode = (record.decode.restrict later).cast
      (NativeCallable.restrict_comp (left.native layout) scope later) := by
  apply Payload.ext
  · rw [Payload.cast_input, Payload.restrict_input, decode_input, decode_input, grow_input]
    rfl
  · rw [Payload.cast_bits, Payload.restrict_bits, decode_bits, decode_bits, grow_bits]

theorem equality_grow
    (same : (left.native layout).restrict scope = (right.native layout).restrict scope)
    (later : target ⟶ endpoint) :
    (left.native layout).restrict (scope ≫ later) =
      (right.native layout).restrict (scope ≫ later) :=
  (NativeCallable.restrict_comp (left.native layout) scope later).symm.trans
    ((congrArg (fun callable : NativeCallable Atom target => callable.restrict later) same).trans
      (NativeCallable.restrict_comp (right.native layout) scope later))

theorem transport_grow
    (same : (left.native layout).restrict scope = (right.native layout).restrict scope)
    (record : Record layout scope left) (later : target ⟶ endpoint) :
    (record.transport same).grow later = (record.grow later).transport (right := right)
      (equality_grow (layout := layout) (scope := scope) same later) := by
  apply Record.ext
  · simp only [transport_input, grow_input]
  · simp only [transport_bits, grow_bits]

end MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.transport_ready' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.transport_ready

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.Record.transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.Record.transport

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.transport_returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.transport_returned

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.transport_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.transport_input

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.transport_bits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.transport_bits

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.transport_decode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.transport_decode

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.transport_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.transport_id

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.transport_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.transport_comp

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.transport_proof_irrel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.transport_proof_irrel

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.grow_ready' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.grow_ready

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.Record.grow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.Record.grow

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.grow_returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.grow_returned

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.grow_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.grow_input

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.grow_bits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.grow_bits

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.grow_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.grow_id

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.grow_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.grow_comp

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.grow_decode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.grow_decode

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.equality_grow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.equality_grow

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.transport_grow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.PayloadRecord.transport_grow
