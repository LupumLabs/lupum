import Mathlib.Algebra.Group.Nat.Defs
import Span.Codec

/-!
The algebra of a canonical prefix codec that spends a shared allowance.

The decoder returns the exact remainder of its budget as data, and
conservation is an equation, not a bound: `cost value + remainder = budget`.
Each theorem names the algebraic law it spends. The four codec laws need only
`Add`. Sequential threading spends associativity. The identity codec spends
the unit. Left cancellation enters exactly where the remainder must be the
one the algebra determines: the success normal form, budget extension, and
the composite round trip. Nothing here assumes subtraction, commutativity,
antisymmetry, or a primitive order.
-/
namespace MinervaExtract.ConsumingPrefixCodec

universe u v w x y

variable {Budget : Type w}

/-- `cost` fits under `budget` when some remainder completes it exactly. -/
def Fits [Add Budget] (cost budget : Budget) : Prop :=
  ∃ remainder, cost + remainder = budget

theorem fits_refl [AddZeroClass Budget] (budget : Budget) : Fits budget budget :=
  ⟨0, add_zero budget⟩

theorem zero_fits [AddZeroClass Budget] (budget : Budget) : Fits 0 budget :=
  ⟨budget, zero_add budget⟩

theorem Fits.trans [AddSemigroup Budget] {a b c : Budget}
    (hab : Fits a b) (hbc : Fits b c) : Fits a c := by
  obtain ⟨r, rfl⟩ := hab
  obtain ⟨s, rfl⟩ := hbc
  exact ⟨r + s, (add_assoc a r s).symm⟩

/-- Widening the budget preserves the fit. -/
theorem Fits.add_right [AddSemigroup Budget] {cost budget : Budget}
    (h : Fits cost budget) (extra : Budget) : Fits cost (budget + extra) := by
  obtain ⟨r, rfl⟩ := h
  exact ⟨r + extra, (add_assoc cost r extra).symm⟩

/-- Left cancellation determines the remainder from cost and budget alone. -/
theorem remainder_unique [Add Budget] [IsLeftCancelAdd Budget]
    {cost budget r r' : Budget} (h : cost + r = budget)
    (h' : cost + r' = budget) : r = r' :=
  add_left_cancel (h.trans h'.symm)

/-- A deterministic prefix codec that spends from a shared allowance and
returns the exact remainder as data. `static` is budget-independent
validity; `cost` is the exact semantic charge of an accepted value. -/
structure Codec (Symbol : Type u) (Value : Type v) (Budget : Type w) where
  encode : Value → List Symbol
  decode : Budget → List Symbol → Option (Value × List Symbol × Budget)
  static : Value → Prop
  cost : Value → Budget

variable {Symbol : Type u} {Value : Type v}

/-- Admission is a definition, not a law: validity plus an exact fit. -/
def Codec.admissible [Add Budget] (codec : Codec Symbol Value Budget)
    (budget : Budget) (value : Value) : Prop :=
  codec.static value ∧ Fits (codec.cost value) budget

/-- The success obligations of a consuming canonical prefix codec. -/
structure Laws [Add Budget] (codec : Codec Symbol Value Budget) : Prop where
  /-- Every admissible canonical frame decodes before an arbitrary suffix. -/
  roundTrip : ∀ {q value tail}, codec.admissible q value →
    ∃ remainder,
      codec.decode q (codec.encode value ++ tail) = some (value, tail, remainder)
  /-- Every success consumed exactly the canonical encoding of its value. -/
  canonical : ∀ {q input value tail remainder},
    codec.decode q input = some (value, tail, remainder) →
    input = codec.encode value ++ tail
  /-- Successful values carry their budget-independent validity. -/
  staticSound : ∀ {q input value tail remainder},
    codec.decode q input = some (value, tail, remainder) → codec.static value
  /-- Conservation is exact: the cost and the remainder rebuild the budget. -/
  conserve : ∀ {q input value tail remainder},
    codec.decode q input = some (value, tail, remainder) →
    codec.cost value + remainder = q

variable {codec : Codec Symbol Value Budget}

/-- Fit-soundness is derived: conservation already witnesses the fit. -/
theorem sound [Add Budget] (laws : Laws codec) {q input value tail remainder}
    (h : codec.decode q input = some (value, tail, remainder)) :
    codec.admissible q value :=
  ⟨laws.staticSound h, remainder, laws.conserve h⟩

/-- Success is exactly a valid canonical frame whose cost and remainder
rebuild the budget. The backward direction is where left cancellation pins
the decoder's remainder to the algebra's. -/
theorem success_iff [Add Budget] [IsLeftCancelAdd Budget] (laws : Laws codec)
    {q input value tail remainder} :
    codec.decode q input = some (value, tail, remainder) ↔
      codec.static value ∧ input = codec.encode value ++ tail ∧
        codec.cost value + remainder = q := by
  constructor
  · intro h
    exact ⟨laws.staticSound h, laws.canonical h, laws.conserve h⟩
  · rintro ⟨hstatic, rfl, hconserve⟩
    obtain ⟨r, hdecode⟩ := laws.roundTrip ⟨hstatic, remainder, hconserve⟩
    rw [remainder_unique hconserve (laws.conserve hdecode)]
    exact hdecode

/-- Left cancellation upgrades existential round trip to the caller's chosen
remainder. -/
theorem roundTrip_chosen [Add Budget] [IsLeftCancelAdd Budget]
    (laws : Laws codec) {value : Value} {tail : List Symbol}
    {remainder : Budget} (hstatic : codec.static value) :
    codec.decode (codec.cost value + remainder) (codec.encode value ++ tail) =
      some (value, tail, remainder) := by
  obtain ⟨returned, hdecode⟩ := laws.roundTrip
    ⟨hstatic, remainder, rfl⟩
  have hreturned : returned = remainder :=
    add_left_cancel (laws.conserve hdecode)
  subst returned
  exact hdecode

/-- A successful parse is equivariant under appending an unrelated suffix,
and the remainder does not move. -/
theorem decode_append [Add Budget] [IsLeftCancelAdd Budget] (laws : Laws codec)
    {q input value tail remainder}
    (h : codec.decode q input = some (value, tail, remainder))
    (suffix : List Symbol) :
    codec.decode q (input ++ suffix) = some (value, tail ++ suffix, remainder) := by
  rw [success_iff laws] at h ⊢
  exact ⟨h.1, by rw [h.2.1, List.append_assoc], h.2.2⟩

/-- A success survives budget extension, and the new remainder is exactly
the old remainder plus the extension. No slack can disappear. -/
theorem decode_extend [AddSemigroup Budget] [IsLeftCancelAdd Budget]
    (laws : Laws codec) {q extra : Budget} {input value tail remainder}
    (h : codec.decode q input = some (value, tail, remainder)) :
    codec.decode (q + extra) input = some (value, tail, remainder + extra) := by
  rw [success_iff laws] at h ⊢
  exact ⟨h.1, h.2.1, by rw [← add_assoc, h.2.2]⟩

/-! ## Erasure -/

/-- Forgetting the remainder yields a canonical resource-indexed prefix
codec over the same admission boundary. -/
def Codec.erase [Add Budget] (codec : Codec Symbol Value Budget) :
    CanonicalPrefixCodec.Codec Symbol Value Budget where
  encode := codec.encode
  decode q input := (codec.decode q input).map fun result => (result.1, result.2.1)
  admissible := codec.admissible

/-- The three canonical-prefix laws hold after erasure, over a bare `Add`. -/
theorem erase_laws [Add Budget] (laws : Laws codec) :
    CanonicalPrefixCodec.Laws codec.erase := by
  constructor
  · intro q value tail hadmissible
    obtain ⟨remainder, h⟩ := laws.roundTrip hadmissible
    show (codec.decode q (codec.encode value ++ tail)).map _ = _
    rw [h]
    rfl
  · intro q input value tail h
    cases hdecode : codec.decode q input with
    | none => simp [Codec.erase, hdecode] at h
    | some result =>
      obtain ⟨v, t, r⟩ := result
      simp only [Codec.erase, hdecode, Option.map_some, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact laws.canonical hdecode
  · intro q input value tail h
    cases hdecode : codec.decode q input with
    | none => simp [Codec.erase, hdecode] at h
    | some result =>
      obtain ⟨v, t, r⟩ := result
      simp only [Codec.erase, hdecode, Option.map_some, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact sound laws hdecode

/-- Injectivity transfers through erasure; one wrapper records the pattern.
Prefix-freeness, exact-buffer decoding, and the remaining framing theorems
transfer the same way. -/
theorem encode_injective [Add Budget] (laws : Laws codec) {a b : Value}
    (joint : CanonicalPrefixCodec.JointlyAdmissible codec.erase a b)
    (hencode : codec.encode a = codec.encode b) : a = b :=
  CanonicalPrefixCodec.encode_injective (erase_laws laws) joint hencode

/-! ## Sequential composition over one shared allowance -/

variable {Left : Type x} {Right : Type y}

/-- Sequential composition threads the first decoder's exact remainder into
the second decoder. One allowance pays for both frames, in decode order. -/
def Codec.sequential [Add Budget] (left : Codec Symbol Left Budget)
    (right : Codec Symbol Right Budget) :
    Codec Symbol (Left × Right) Budget where
  encode value := left.encode value.1 ++ right.encode value.2
  decode q input :=
    match left.decode q input with
    | none => none
    | some (a, rest, carried) =>
      match right.decode carried rest with
      | none => none
      | some (b, tail, remainder) => some ((a, b), tail, remainder)
  static value := left.static value.1 ∧ right.static value.2
  cost value := left.cost value.1 + right.cost value.2

/-- The four laws are closed under shared-allowance composition.
Conservation and canonicality spend associativity alone; the round trip
additionally spends left cancellation, which identifies the first decoder's
remainder with the allowance the second frame needs. -/
theorem sequential_laws [AddSemigroup Budget] [IsLeftCancelAdd Budget]
    {left : Codec Symbol Left Budget} {right : Codec Symbol Right Budget}
    (leftLaws : Laws left) (rightLaws : Laws right) :
    Laws (left.sequential right) := by
  constructor
  · rintro q ⟨a, b⟩ tail ⟨⟨hstaticLeft, hstaticRight⟩, r, hfit⟩
    have hfit' : left.cost a + (right.cost b + r) = q := by
      rw [← add_assoc]; exact hfit
    obtain ⟨carried, hleft⟩ :=
      leftLaws.roundTrip (tail := right.encode b ++ tail)
        ⟨hstaticLeft, right.cost b + r, hfit'⟩
    have hcarried : carried = right.cost b + r :=
      remainder_unique (leftLaws.conserve hleft) hfit'
    obtain ⟨remainder, hright⟩ :=
      rightLaws.roundTrip (q := carried) (tail := tail)
        ⟨hstaticRight, r, hcarried.symm⟩
    refine ⟨remainder, ?_⟩
    simp only [Codec.sequential]
    rw [List.append_assoc, hleft]
    simp only
    rw [hright]
  · rintro q input ⟨a, b⟩ tail remainder h
    cases hleft : left.decode q input with
    | none => simp [Codec.sequential, hleft] at h
    | some leftResult =>
      obtain ⟨decodedLeft, rest, carried⟩ := leftResult
      cases hright : right.decode carried rest with
      | none => simp [Codec.sequential, hleft, hright] at h
      | some rightResult =>
        obtain ⟨decodedRight, decodedTail, r⟩ := rightResult
        simp only [Codec.sequential, hleft, hright, Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h
        rw [leftLaws.canonical hleft, rightLaws.canonical hright]
        simp only [Codec.sequential, List.append_assoc]
  · rintro q input ⟨a, b⟩ tail remainder h
    cases hleft : left.decode q input with
    | none => simp [Codec.sequential, hleft] at h
    | some leftResult =>
      obtain ⟨decodedLeft, rest, carried⟩ := leftResult
      cases hright : right.decode carried rest with
      | none => simp [Codec.sequential, hleft, hright] at h
      | some rightResult =>
        obtain ⟨decodedRight, decodedTail, r⟩ := rightResult
        simp only [Codec.sequential, hleft, hright, Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h
        exact ⟨leftLaws.staticSound hleft, rightLaws.staticSound hright⟩
  · rintro q input ⟨a, b⟩ tail remainder h
    cases hleft : left.decode q input with
    | none => simp [Codec.sequential, hleft] at h
    | some leftResult =>
      obtain ⟨decodedLeft, rest, carried⟩ := leftResult
      cases hright : right.decode carried rest with
      | none => simp [Codec.sequential, hleft, hright] at h
      | some rightResult =>
        obtain ⟨decodedRight, decodedTail, r⟩ := rightResult
        simp only [Codec.sequential, hleft, hright, Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h
        simp only [Codec.sequential]
        rw [add_assoc, rightLaws.conserve hright, leftLaws.conserve hleft]

/-! ## Associativity and identity -/

variable {Middle : Type v}

/-- Composition of decoders is associative as pure state threading: both
groupings run the same three decodes over the same intermediate remainders.
No algebraic law is spent. -/
theorem sequential_decode_assoc [Add Budget]
    (first : Codec Symbol Left Budget) (middle : Codec Symbol Middle Budget)
    (last : Codec Symbol Right Budget) (q : Budget) (input : List Symbol) :
    ((first.sequential middle).sequential last).decode q input =
      ((first.sequential (middle.sequential last)).decode q input).map
        fun result =>
          (((result.1.1, result.1.2.1), result.1.2.2), result.2.1, result.2.2) := by
  cases hfirst : first.decode q input with
  | none => simp [Codec.sequential, hfirst]
  | some firstResult =>
    obtain ⟨a, rest, carried⟩ := firstResult
    cases hmiddle : middle.decode carried rest with
    | none => simp [Codec.sequential, hfirst, hmiddle]
    | some middleResult =>
      obtain ⟨b, rest', carried'⟩ := middleResult
      cases hlast : last.decode carried' rest' with
      | none => simp [Codec.sequential, hfirst, hmiddle, hlast]
      | some lastResult => simp [Codec.sequential, hfirst, hmiddle, hlast]

/-- Composite encodings agree up to reassociation of concatenation. -/
theorem sequential_encode_assoc [Add Budget]
    (first : Codec Symbol Left Budget) (middle : Codec Symbol Middle Budget)
    (last : Codec Symbol Right Budget) (a : Left) (b : Middle) (c : Right) :
    ((first.sequential middle).sequential last).encode ((a, b), c) =
      (first.sequential (middle.sequential last)).encode (a, (b, c)) :=
  List.append_assoc _ _ _

/-- Composite costs agree up to reassociation of the sum. -/
theorem sequential_cost_assoc [AddSemigroup Budget]
    (first : Codec Symbol Left Budget) (middle : Codec Symbol Middle Budget)
    (last : Codec Symbol Right Budget) (a : Left) (b : Middle) (c : Right) :
    ((first.sequential middle).sequential last).cost ((a, b), c) =
      (first.sequential (middle.sequential last)).cost (a, (b, c)) :=
  add_assoc _ _ _

/-- The identity codec: empty encoding, zero cost, untouched allowance. -/
def identity (Symbol : Type u) (Budget : Type w) [Zero Budget] :
    Codec Symbol Unit Budget where
  encode _ := []
  decode q input := some ((), input, q)
  static _ := True
  cost _ := 0

/-- The identity codec satisfies the laws; the unit is all it spends. -/
theorem identity_laws [AddZeroClass Budget] :
    Laws (identity Symbol Budget) := by
  constructor
  · intro q value tail _
    exact ⟨q, by simp [identity]⟩
  · intro q input value tail remainder h
    simp only [identity, Option.some.injEq, Prod.mk.injEq] at h
    show input = [] ++ tail
    rw [List.nil_append]
    exact h.2.1
  · intro _ _ _ _ _ _
    trivial
  · intro q input value tail remainder h
    simp only [identity, Option.some.injEq, Prod.mk.injEq] at h
    rw [show (identity Symbol Budget).cost value = 0 from rfl, zero_add]
    exact h.2.2.symm

/-! ## Frame runs and the conversation corollary (R-170)

A run is the trace form of sequential composition: successive
decodes from one stream, each success handing its exact remainder to
the next decode as its allowance. Folding the costs onto the final
remainder rebuilds the initial allowance. This is the frame layer's half of
the whole-conversation ledger. The session half and the composed
statement live with the amortization ledger in the order layer; the
corollary here quantifies over every lawful codec, which is the
assumed-codec reading: nothing claims the shipped decoder until a
`Laws` instance for it exists. -/

/-- Successive decodes from one allowance and one stream, each
handing its exact remainder forward. -/
inductive Run [Add Budget] (codec : Codec Symbol Value Budget) :
    Budget → List Symbol → List Value → Budget → List Symbol → Prop
  | nil (q : Budget) (input : List Symbol) : Run codec q input [] q input
  | cons {q input value rest carried values remainder tail} :
      codec.decode q input = some (value, rest, carried) →
      Run codec carried rest values remainder tail →
      Run codec q input (value :: values) remainder tail

/-- The frame trace law: the run's costs folded onto its final
remainder rebuild the allowance exactly. Conservation per decode,
composed; nothing beyond the laws' own `Add` is spent. -/
theorem Run.trace_exact [Add Budget] {codec : Codec Symbol Value Budget}
    (laws : Laws codec) {q : Budget} {input : List Symbol}
    {values : List Value} {remainder : Budget} {tail : List Symbol}
    (run : Run codec q input values remainder tail) :
    values.foldr (fun value acc => codec.cost value + acc) remainder
      = q := by
  induction run with
  | nil q input => rfl
  | cons h hrun ih =>
    simpa only [List.foldr_cons, ih] using laws.conserve h

/-! ## The scalar instance -/

/-- Over `ℕ`, the fit relation is the ordinary order. -/
theorem nat_fits_iff {cost budget : ℕ} : Fits cost budget ↔ cost ≤ budget :=
  ⟨fun ⟨r, h⟩ => h ▸ Nat.le_add_right cost r,
    fun h => ⟨budget - cost, Nat.add_sub_cancel' h⟩⟩

/-- Truncated subtraction computes the unique remainder on the fit domain;
off that domain it is meaningless rather than wrong. -/
theorem nat_remainder_eq {cost budget remainder : ℕ}
    (h : cost + remainder = budget) : remainder = budget - cost :=
  remainder_unique h (Nat.add_sub_cancel' (nat_fits_iff.mp ⟨remainder, h⟩))

/-- The whole-conversation law over `ℕ`, for every lawful codec: a
lawful frame run, a session ledger whose charge total is exactly the
run's cost total, and the conversation conserves with no external
charge term. Whatever the session charged was paid out of the
initial allowance. This is the assumed-codec reading of R-170; the
shipped decoder enters only through a future `Laws` instance, and
nothing here claims one. -/
theorem nat_conversation {codec : Codec Symbol Value ℕ}
    (laws : Laws codec) {q : ℕ} {input : List Symbol}
    {values : List Value} {remainder : ℕ} {tail : List Symbol}
    (run : Run codec q input values remainder tail)
    (work pFinal release pInitial : ℕ)
    (hsession : work + pFinal + release
      = pInitial + (values.map codec.cost).sum) :
    work + pFinal + release + remainder = pInitial + q := by
  have htrace := run.trace_exact laws
  have hsum : ∀ (l : List Value) (r : ℕ),
      l.foldr (fun value acc => codec.cost value + acc) r
        = (l.map codec.cost).sum + r := by
    intro l r
    induction l with
    | nil => simp
    | cons v rest ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons, ih]
      omega
  rw [hsum] at htrace
  omega

end MinervaExtract.ConsumingPrefixCodec

/-! The consuming algebra admits no domain axioms. `propext` enters only
through rewriting propositions; these guards make any footprint growth fail
the build. -/

/-- info: 'MinervaExtract.ConsumingPrefixCodec.fits_refl' does not depend on any axioms -/
#guard_msgs in #print axioms MinervaExtract.ConsumingPrefixCodec.fits_refl

/-- info: 'MinervaExtract.ConsumingPrefixCodec.zero_fits' does not depend on any axioms -/
#guard_msgs in #print axioms MinervaExtract.ConsumingPrefixCodec.zero_fits

/-- info: 'MinervaExtract.ConsumingPrefixCodec.Fits.trans' does not depend on any axioms -/
#guard_msgs in #print axioms MinervaExtract.ConsumingPrefixCodec.Fits.trans

/-- info: 'MinervaExtract.ConsumingPrefixCodec.Fits.add_right' does not depend on any axioms -/
#guard_msgs in #print axioms MinervaExtract.ConsumingPrefixCodec.Fits.add_right

/-- info: 'MinervaExtract.ConsumingPrefixCodec.remainder_unique' does not depend on any axioms -/
#guard_msgs in #print axioms MinervaExtract.ConsumingPrefixCodec.remainder_unique

/-- info: 'MinervaExtract.ConsumingPrefixCodec.sound' does not depend on any axioms -/
#guard_msgs in #print axioms MinervaExtract.ConsumingPrefixCodec.sound

/-- info: 'MinervaExtract.ConsumingPrefixCodec.success_iff' does not depend on any axioms -/
#guard_msgs in #print axioms MinervaExtract.ConsumingPrefixCodec.success_iff

/-- info: 'MinervaExtract.ConsumingPrefixCodec.roundTrip_chosen' does not depend on any axioms -/
#guard_msgs in #print axioms MinervaExtract.ConsumingPrefixCodec.roundTrip_chosen

/-- info: 'MinervaExtract.ConsumingPrefixCodec.decode_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms MinervaExtract.ConsumingPrefixCodec.decode_append

/-- info: 'MinervaExtract.ConsumingPrefixCodec.decode_extend' depends on axioms: [propext] -/
#guard_msgs in #print axioms MinervaExtract.ConsumingPrefixCodec.decode_extend

/-- info: 'MinervaExtract.ConsumingPrefixCodec.erase_laws' depends on axioms: [propext] -/
#guard_msgs in #print axioms MinervaExtract.ConsumingPrefixCodec.erase_laws

/-- info: 'MinervaExtract.ConsumingPrefixCodec.encode_injective' depends on axioms: [propext] -/
#guard_msgs in #print axioms MinervaExtract.ConsumingPrefixCodec.encode_injective

/-- info: 'MinervaExtract.ConsumingPrefixCodec.sequential_laws' depends on axioms: [propext] -/
#guard_msgs in #print axioms MinervaExtract.ConsumingPrefixCodec.sequential_laws

/-- info: 'MinervaExtract.ConsumingPrefixCodec.sequential_decode_assoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MinervaExtract.ConsumingPrefixCodec.sequential_decode_assoc

/-- info: 'MinervaExtract.ConsumingPrefixCodec.sequential_encode_assoc' depends on axioms: [propext] -/
#guard_msgs in #print axioms MinervaExtract.ConsumingPrefixCodec.sequential_encode_assoc

/-- info: 'MinervaExtract.ConsumingPrefixCodec.sequential_cost_assoc' does not depend on any axioms -/
#guard_msgs in #print axioms MinervaExtract.ConsumingPrefixCodec.sequential_cost_assoc

/-- info: 'MinervaExtract.ConsumingPrefixCodec.identity_laws' depends on axioms: [propext] -/
#guard_msgs in #print axioms MinervaExtract.ConsumingPrefixCodec.identity_laws

/-- info: 'MinervaExtract.ConsumingPrefixCodec.nat_fits_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms MinervaExtract.ConsumingPrefixCodec.nat_fits_iff

/-- info: 'MinervaExtract.ConsumingPrefixCodec.nat_remainder_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms MinervaExtract.ConsumingPrefixCodec.nat_remainder_eq

/-- info: 'MinervaExtract.ConsumingPrefixCodec.Run.trace_exact' does not depend on any axioms -/
#guard_msgs in #print axioms MinervaExtract.ConsumingPrefixCodec.Run.trace_exact

/-- info: 'MinervaExtract.ConsumingPrefixCodec.nat_conversation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MinervaExtract.ConsumingPrefixCodec.nat_conversation
