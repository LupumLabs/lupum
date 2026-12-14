import Mathlib.Data.List.Basic

/-!
The algebra of a canonical resource-indexed prefix codec.

The three laws separate completeness on canonical inputs, canonical
decomposition of every success, and admission soundness. Their normal form
derives the framing properties consumers need without promoting each one to
an independent axiom.
-/
namespace MinervaExtract.CanonicalPrefixCodec

universe u v w x y z

/-- A deterministic prefix codec with an explicit admission boundary. -/
structure Codec (Symbol : Type u) (Value : Type v) (Budget : Type w) where
  encode : Value → List Symbol
  decode : Budget → List Symbol → Option (Value × List Symbol)
  admissible : Budget → Value → Prop

/-- The success obligations of a canonical prefix codec. -/
structure Laws {Symbol : Type u} {Value : Type v} {Budget : Type w}
    (codec : Codec Symbol Value Budget) : Prop where
  /-- Every admissible canonical frame decodes before an arbitrary suffix. -/
  roundTrip : ∀ {q value tail}, codec.admissible q value →
    codec.decode q (codec.encode value ++ tail) = some (value, tail)
  /-- Every success consumed exactly the canonical encoding of its value. -/
  canonical : ∀ {q input value tail},
    codec.decode q input = some (value, tail) →
    input = codec.encode value ++ tail
  /-- Successful values respect the caller's admission budget. -/
  sound : ∀ {q input value tail},
    codec.decode q input = some (value, tail) → codec.admissible q value

variable {Symbol : Type u} {Value : Type v} {Budget : Type w}
variable {codec : Codec Symbol Value Budget}

/-- Success is exactly an admissible canonical frame followed by its tail. -/
theorem success_iff (laws : Laws codec) {q input value tail} :
    codec.decode q input = some (value, tail) ↔
      codec.admissible q value ∧ input = codec.encode value ++ tail := by
  constructor
  · intro h
    exact ⟨laws.sound h, laws.canonical h⟩
  · rintro ⟨hadmissible, rfl⟩
    exact laws.roundTrip hadmissible

/-- A successful parse is equivariant under appending an unrelated suffix. -/
theorem decode_append (laws : Laws codec) {q input value tail}
    (h : codec.decode q input = some (value, tail)) (suffix : List Symbol) :
    codec.decode q (input ++ suffix) = some (value, tail ++ suffix) := by
  rw [success_iff laws] at h ⊢
  refine ⟨h.1, ?_⟩
  rw [h.2, List.append_assoc]

/-- Admission is upward closed when a larger budget admits every smaller one. -/
def UpwardClosed [LE Budget] (admissible : Budget → Value → Prop) : Prop :=
  ∀ {q q' value}, q ≤ q' → admissible q value → admissible q' value

/-- Increasing an upward-closed budget preserves a successful result. -/
theorem decode_mono [LE Budget] (laws : Laws codec)
    (upward : UpwardClosed codec.admissible) {q q' input value tail}
    (hle : q ≤ q') (h : codec.decode q input = some (value, tail)) :
    codec.decode q' input = some (value, tail) := by
  rw [success_iff laws] at h ⊢
  exact ⟨upward hle h.1, h.2⟩

/-- Two values are jointly admissible when one decoder budget admits both. -/
def JointlyAdmissible (codec : Codec Symbol Value Budget) (a b : Value) : Prop :=
  ∃ q, codec.admissible q a ∧ codec.admissible q b

/-- Every pair of values is admitted together at some budget. -/
def CommonBudget (codec : Codec Symbol Value Budget) : Prop :=
  ∀ a b, JointlyAdmissible codec a b

/-- Canonical encodings are injective among jointly admissible values. -/
theorem encode_injective (laws : Laws codec) {a b : Value}
    (joint : JointlyAdmissible codec a b)
    (hencode : codec.encode a = codec.encode b) : a = b := by
  obtain ⟨q, ha, hb⟩ := joint
  have hda := laws.roundTrip (q := q) (tail := []) ha
  have hdb := laws.roundTrip (q := q) (tail := []) hb
  rw [hencode] at hda
  have hda' : codec.decode q (codec.encode b) = some (a, []) := by
    simpa using hda
  have hdb' : codec.decode q (codec.encode b) = some (b, []) := by
    simpa using hdb
  have hpairs : (a, []) = (b, []) :=
    Option.some.inj (hda'.symm.trans hdb')
  exact congrArg Prod.fst hpairs

/-- No jointly admissible canonical frame is a strict prefix of another. -/
theorem encode_suffix_eq_nil (laws : Laws codec) {a b : Value}
    (joint : JointlyAdmissible codec a b) {suffix : List Symbol}
    (hencode : codec.encode b = codec.encode a ++ suffix) :
    a = b ∧ suffix = [] := by
  obtain ⟨q, ha, hb⟩ := joint
  have hda := laws.roundTrip (q := q) (tail := suffix) ha
  have hdb := laws.roundTrip (q := q) (tail := []) hb
  rw [← hencode] at hda
  have hdb' : codec.decode q (codec.encode b) = some (b, []) := by
    simpa using hdb
  have hpairs : (a, suffix) = (b, []) :=
    Option.some.inj (hda.symm.trans hdb')
  exact ⟨congrArg Prod.fst hpairs, congrArg Prod.snd hpairs⟩

/-- A common budget makes the canonical encoder globally injective. -/
theorem encode_injective_of_common (laws : Laws codec)
    (common : CommonBudget codec) : Function.Injective codec.encode := by
  intro a b hencode
  exact encode_injective laws (common a b) hencode

/-- Under a common budget, no canonical encoding is a strict prefix of another. -/
theorem encode_prefix_free_of_common (laws : Laws codec)
    (common : CommonBudget codec) {a b : Value} {suffix : List Symbol}
    (hencode : codec.encode b = codec.encode a ++ suffix) :
    a = b ∧ suffix = [] :=
  encode_suffix_eq_nil laws (common a b) hencode

/-- Exact decoding is prefix decoding restricted to an empty tail. -/
def decodeExact (codec : Codec Symbol Value Budget) (q : Budget)
    (input : List Symbol) : Option Value :=
  match codec.decode q input with
  | some (value, []) => some value
  | _ => none

/-- Exact success is precisely an admissible canonical encoding. -/
theorem decodeExact_success_iff (laws : Laws codec) {q input value} :
    decodeExact codec q input = some value ↔
      codec.admissible q value ∧ input = codec.encode value := by
  constructor
  · intro h
    cases hdecode : codec.decode q input with
    | none => simp [decodeExact, hdecode] at h
    | some result =>
      rcases result with ⟨decoded, tail⟩
      cases tail with
      | nil =>
        simp [decodeExact, hdecode] at h
        subst decoded
        simpa using (success_iff laws).mp hdecode
      | cons head rest => simp [decodeExact, hdecode] at h
  · rintro ⟨hadmissible, rfl⟩
    have hdecode : codec.decode q (codec.encode value) = some (value, []) := by
      simpa using laws.roundTrip (q := q) (tail := []) hadmissible
    simp [decodeExact, hdecode]

/-! ## Sequential composition -/

variable {Left : Type x} {Right : Type v}
variable {LeftBudget : Type y} {RightBudget : Type z}

/-- Sequential codecs use independent budgets and preserve the final tail. -/
def sequential
    (left : Codec Symbol Left LeftBudget)
    (right : Codec Symbol Right RightBudget) :
    Codec Symbol (Left × Right) (LeftBudget × RightBudget) where
  encode value := left.encode value.1 ++ right.encode value.2
  decode budget input :=
    match left.decode budget.1 input with
    | none => none
    | some (a, rest) =>
      match right.decode budget.2 rest with
      | none => none
      | some (b, tail) => some ((a, b), tail)
  admissible budget value :=
    left.admissible budget.1 value.1 ∧ right.admissible budget.2 value.2

/-- The three canonical-prefix laws are closed under sequential composition. -/
theorem sequential_laws
    {left : Codec Symbol Left LeftBudget}
    {right : Codec Symbol Right RightBudget}
    (leftLaws : Laws left) (rightLaws : Laws right) :
    Laws (sequential left right) := by
  constructor
  · rintro budget ⟨leftValue, rightValue⟩ tail ⟨hleft, hright⟩
    simp only [sequential]
    rw [List.append_assoc, leftLaws.roundTrip hleft]
    simp only
    rw [rightLaws.roundTrip hright]
  · rintro budget input ⟨leftValue, rightValue⟩ tail h
    cases hleft : left.decode budget.1 input with
    | none => simp [sequential, hleft] at h
    | some leftResult =>
      rcases leftResult with ⟨decodedLeft, rest⟩
      cases hright : right.decode budget.2 rest with
      | none => simp [sequential, hleft, hright] at h
      | some rightResult =>
        rcases rightResult with ⟨decodedRight, decodedTail⟩
        simp only [sequential, hleft, hright, Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        rw [leftLaws.canonical hleft, rightLaws.canonical hright]
        simp only [sequential, List.append_assoc]
  · rintro budget input ⟨leftValue, rightValue⟩ tail h
    cases hleft : left.decode budget.1 input with
    | none => simp [sequential, hleft] at h
    | some leftResult =>
      rcases leftResult with ⟨decodedLeft, rest⟩
      cases hright : right.decode budget.2 rest with
      | none => simp [sequential, hleft, hright] at h
      | some rightResult =>
        rcases rightResult with ⟨decodedRight, decodedTail⟩
        simp only [sequential, hleft, hright, Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        exact ⟨leftLaws.sound hleft, rightLaws.sound hright⟩

end MinervaExtract.CanonicalPrefixCodec

/-! The generic algebra has no admitted domain axioms. `propext` enters only
through rewriting propositions; these guards make any footprint growth fail
the build. -/

/-- info: 'MinervaExtract.CanonicalPrefixCodec.success_iff' does not depend on any axioms -/
#guard_msgs in #print axioms MinervaExtract.CanonicalPrefixCodec.success_iff

/-- info: 'MinervaExtract.CanonicalPrefixCodec.decode_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms MinervaExtract.CanonicalPrefixCodec.decode_append

/-- info: 'MinervaExtract.CanonicalPrefixCodec.decode_mono' depends on axioms: [propext] -/
#guard_msgs in #print axioms MinervaExtract.CanonicalPrefixCodec.decode_mono

/-- info: 'MinervaExtract.CanonicalPrefixCodec.encode_injective' depends on axioms: [propext] -/
#guard_msgs in #print axioms MinervaExtract.CanonicalPrefixCodec.encode_injective

/-- info: 'MinervaExtract.CanonicalPrefixCodec.encode_suffix_eq_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms MinervaExtract.CanonicalPrefixCodec.encode_suffix_eq_nil

/-- info: 'MinervaExtract.CanonicalPrefixCodec.encode_injective_of_common' depends on axioms: [propext] -/
#guard_msgs in #print axioms MinervaExtract.CanonicalPrefixCodec.encode_injective_of_common

/-- info: 'MinervaExtract.CanonicalPrefixCodec.encode_prefix_free_of_common' depends on axioms: [propext] -/
#guard_msgs in #print axioms MinervaExtract.CanonicalPrefixCodec.encode_prefix_free_of_common

/-- info: 'MinervaExtract.CanonicalPrefixCodec.decodeExact_success_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms MinervaExtract.CanonicalPrefixCodec.decodeExact_success_iff

/-- info: 'MinervaExtract.CanonicalPrefixCodec.sequential_laws' depends on axioms: [propext] -/
#guard_msgs in #print axioms MinervaExtract.CanonicalPrefixCodec.sequential_laws
