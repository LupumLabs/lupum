import Mathlib.Data.List.Forall2
import Span.Consume

/-!
The orchestra: lawful wiring of budget-gated prefix codecs.

Where a stage gets its budget is typed wiring, not algebra. Each stage
records a local accounting fact in its own carrier; there is no global
conservation equation across currencies, because a minted budget is issued
from a decoded value, never carved from the outer stock. Three disciplines
compose under one score: a threaded allowance (the consuming codec,
embedded), a budget minted from a decoded value (`minted`, which spends no
algebraic law on the mint), and a cap re-issued per item (`reissued`, whose
cap is never decremented). Tail safety is structural: a mint's domain is the
decoded value, so the unread suffix cannot fund admission.
-/
namespace MinervaExtract.Orchestra

universe u v v' w w' x x'

/-! ## Tail-invariant issuance -/

/-- A raw suffix-aware issuer is tail-invariant when appending unread input
never changes the issued budget. -/
def TailInvariant {Value : Type v} {Symbol : Type u} {Budget : Type w}
    (issue : Value → List Symbol → Budget) : Prop :=
  ∀ value t u, issue value (t ++ u) = issue value t

/-- Tail invariance is exactly factorization through the decoded value. A
mint typed `Value → Budget` is therefore tail-safe by construction. -/
theorem tailInvariant_iff_factors {Value : Type v} {Symbol : Type u}
    {Budget : Type w} (issue : Value → List Symbol → Budget) :
    TailInvariant issue ↔
      ∃ mint : Value → Budget, ∀ value t, issue value t = mint value := by
  constructor
  · intro h
    refine ⟨fun value => issue value [], fun value t => ?_⟩
    simpa using h value [] t
  · rintro ⟨mint, hmint⟩ value t u
    rw [hmint, hmint]

/-! ## The orchestrated codec -/

/-- A deterministic prefix codec gated by an external context and returning
a discipline-specific audit. `admits` is the admission gate; `account` is
the successful accounting fact, local to this stage's own carriers. -/
structure Codec (Symbol : Type u) (Value : Type v) (Context : Type w)
    (Audit : Type x) where
  encode : Value → List Symbol
  decode : Context → List Symbol → Option (Value × List Symbol × Audit)
  static : Value → Prop
  admits : Context → Value → Prop
  account : Context → Value → Audit → Prop

variable {Symbol : Type u} {Value : Type v} {Context : Type w} {Audit : Type x}

/-- The success obligations of an orchestrated codec. Admission soundness is
not primitive: `admitsOfAccount` is a decoder-free coherence fact, and the
decoder-quantified form is derived. -/
structure Laws (codec : Codec Symbol Value Context Audit) : Prop where
  /-- Every admissible canonical frame decodes before an arbitrary suffix. -/
  roundTrip : ∀ {i value tail}, codec.static value → codec.admits i value →
    ∃ audit, codec.decode i (codec.encode value ++ tail) = some (value, tail, audit)
  /-- Every success consumed exactly the canonical encoding of its value. -/
  canonical : ∀ {i input value tail audit},
    codec.decode i input = some (value, tail, audit) →
    input = codec.encode value ++ tail
  /-- Successful values carry their context-independent validity. -/
  staticSound : ∀ {i input value tail audit},
    codec.decode i input = some (value, tail, audit) → codec.static value
  /-- Every success records its discipline's accounting fact. -/
  accountSound : ∀ {i input value tail audit},
    codec.decode i input = some (value, tail, audit) →
    codec.account i value audit
  /-- The accounting fact witnesses admission, with no decoder involved. -/
  admitsOfAccount : ∀ {i value audit},
    codec.account i value audit → codec.admits i value

variable {codec : Codec Symbol Value Context Audit}

/-- Admission soundness is derived: the recorded account already admits. -/
theorem admitsSound (laws : Laws codec) {i input value tail audit}
    (h : codec.decode i input = some (value, tail, audit)) :
    codec.admits i value :=
  laws.admitsOfAccount (laws.accountSound h)

/-! ## Erasure and dependent canonicity -/

/-- Forgetting the audit yields a canonical resource-indexed prefix codec
whose admission is the joint gate. -/
def Codec.erase (codec : Codec Symbol Value Context Audit) :
    CanonicalPrefixCodec.Codec Symbol Value Context where
  encode := codec.encode
  decode i input := (codec.decode i input).map fun result => (result.1, result.2.1)
  admissible i value := codec.static value ∧ codec.admits i value

/-- The three canonical-prefix laws hold after erasure. -/
theorem erase_laws (laws : Laws codec) :
    CanonicalPrefixCodec.Laws codec.erase := by
  constructor
  · rintro i value tail ⟨hstatic, hadmits⟩
    obtain ⟨audit, h⟩ := laws.roundTrip hstatic hadmits
    show (codec.decode i (codec.encode value ++ tail)).map _ = _
    rw [h]
    rfl
  · intro i input value tail h
    cases hdecode : codec.decode i input with
    | none => simp [Codec.erase, hdecode] at h
    | some result =>
      obtain ⟨v, t, a⟩ := result
      simp only [Codec.erase, hdecode, Option.map_some, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact laws.canonical hdecode
  · intro i input value tail h
    cases hdecode : codec.decode i input with
    | none => simp [Codec.erase, hdecode] at h
    | some result =>
      obtain ⟨v, t, a⟩ := result
      simp only [Codec.erase, hdecode, Option.map_some, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨laws.staticSound hdecode, admitsSound laws hdecode⟩

/-- Injectivity on a common admission fiber. Unrestricted injectivity over
every value pair is false in general: a value the decoder never admits owes
no round trip, so it constrains nothing. -/
theorem encode_injective (laws : Laws codec) {a b : Value}
    (i : Context) (ha : codec.static a ∧ codec.admits i a)
    (hb : codec.static b ∧ codec.admits i b)
    (hencode : codec.encode a = codec.encode b) : a = b :=
  CanonicalPrefixCodec.encode_injective (erase_laws laws) ⟨i, ha, hb⟩ hencode

/-- Prefix-freeness on a common admission fiber. -/
theorem encode_prefix_free (laws : Laws codec) {a b : Value}
    (i : Context) (ha : codec.static a ∧ codec.admits i a)
    (hb : codec.static b ∧ codec.admits i b) {suffix : List Symbol}
    (hencode : codec.encode b = codec.encode a ++ suffix) :
    a = b ∧ suffix = [] :=
  CanonicalPrefixCodec.encode_suffix_eq_nil (erase_laws laws) ⟨i, ha, hb⟩ hencode

/-! ## The threaded voice: embedding the consuming codec -/

/-- A consuming codec joins the orchestra with its budget as context and its
exact remainder as audit. -/
def _root_.MinervaExtract.ConsumingPrefixCodec.Codec.orchestrated
    {Budget : Type w} [Add Budget]
    (codec : ConsumingPrefixCodec.Codec Symbol Value Budget) :
    Codec Symbol Value Budget Budget where
  encode := codec.encode
  decode := codec.decode
  static := codec.static
  admits budget value := ConsumingPrefixCodec.Fits (codec.cost value) budget
  account budget value remainder := codec.cost value + remainder = budget

/-- The consuming laws embed literally; conservation is the account. -/
theorem orchestrated_laws {Budget : Type w} [Add Budget]
    {codec : ConsumingPrefixCodec.Codec Symbol Value Budget}
    (laws : ConsumingPrefixCodec.Laws codec) : Laws codec.orchestrated := by
  constructor
  · intro q value tail hstatic hfits
    exact laws.roundTrip ⟨hstatic, hfits⟩
  · intro q input value tail remainder h
    exact laws.canonical h
  · intro q input value tail remainder h
    exact laws.staticSound h
  · intro q input value tail remainder h
    exact laws.conserve h
  · intro q value remainder h
    exact ⟨remainder, h⟩

/-! ## The minted voice -/

variable {Left : Type v} {Right : Type v'}
variable {LeftContext : Type w} {RightContext : Type w'}
variable {LeftAudit : Type x} {RightAudit : Type x'}

/-- Sequential composition where the second stage's context is minted from
the first stage's decoded value. The mint is an ordinary function: no
homomorphism, injectivity, or order law is imposed on it, and its domain
makes tail-dependent issuance unrepresentable. -/
def minted (left : Codec Symbol Left LeftContext LeftAudit)
    (right : Codec Symbol Right RightContext RightAudit)
    (mint : Left → RightContext) :
    Codec Symbol (Left × Right) LeftContext (LeftAudit × RightAudit) where
  encode value := left.encode value.1 ++ right.encode value.2
  decode i input :=
    match left.decode i input with
    | none => none
    | some (a, rest, leftAudit) =>
      match right.decode (mint a) rest with
      | none => none
      | some (b, tail, rightAudit) => some ((a, b), tail, (leftAudit, rightAudit))
  static value := left.static value.1 ∧ right.static value.2
  admits i value := left.admits i value.1 ∧ right.admits (mint value.1) value.2
  account i value audit :=
    left.account i value.1 audit.1 ∧ right.account (mint value.1) value.2 audit.2

/-- The laws are closed under minting, and the composite spends no algebraic
law at all: the intermediate context is computed from the decoded value, so
nothing needs identifying. Accounting stays a conjunction of local facts,
never one cross-currency equation. -/
theorem minted_laws {left : Codec Symbol Left LeftContext LeftAudit}
    {right : Codec Symbol Right RightContext RightAudit}
    {mint : Left → RightContext}
    (leftLaws : Laws left) (rightLaws : Laws right) :
    Laws (minted left right mint) := by
  constructor
  · rintro i ⟨a, b⟩ tail ⟨hstaticLeft, hstaticRight⟩ ⟨hadmitsLeft, hadmitsRight⟩
    obtain ⟨leftAudit, hleft⟩ :=
      leftLaws.roundTrip (tail := right.encode b ++ tail) hstaticLeft hadmitsLeft
    obtain ⟨rightAudit, hright⟩ :=
      rightLaws.roundTrip (tail := tail) hstaticRight hadmitsRight
    refine ⟨(leftAudit, rightAudit), ?_⟩
    simp only [minted]
    rw [List.append_assoc, hleft]
    simp only
    rw [hright]
  · rintro i input ⟨a, b⟩ tail audit h
    cases hleft : left.decode i input with
    | none => simp [minted, hleft] at h
    | some leftResult =>
      obtain ⟨decodedLeft, rest, leftAudit⟩ := leftResult
      cases hright : right.decode (mint decodedLeft) rest with
      | none => simp [minted, hleft, hright] at h
      | some rightResult =>
        obtain ⟨decodedRight, decodedTail, rightAudit⟩ := rightResult
        simp only [minted, hleft, hright, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h
        rw [leftLaws.canonical hleft, rightLaws.canonical hright]
        simp only [minted, List.append_assoc]
  · rintro i input ⟨a, b⟩ tail audit h
    cases hleft : left.decode i input with
    | none => simp [minted, hleft] at h
    | some leftResult =>
      obtain ⟨decodedLeft, rest, leftAudit⟩ := leftResult
      cases hright : right.decode (mint decodedLeft) rest with
      | none => simp [minted, hleft, hright] at h
      | some rightResult =>
        obtain ⟨decodedRight, decodedTail, rightAudit⟩ := rightResult
        simp only [minted, hleft, hright, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h
        exact ⟨leftLaws.staticSound hleft, rightLaws.staticSound hright⟩
  · rintro i input ⟨a, b⟩ tail audit h
    cases hleft : left.decode i input with
    | none => simp [minted, hleft] at h
    | some leftResult =>
      obtain ⟨decodedLeft, rest, leftAudit⟩ := leftResult
      cases hright : right.decode (mint decodedLeft) rest with
      | none => simp [minted, hleft, hright] at h
      | some rightResult =>
        obtain ⟨decodedRight, decodedTail, rightAudit⟩ := rightResult
        simp only [minted, hleft, hright, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h
        exact ⟨leftLaws.accountSound hleft, rightLaws.accountSound hright⟩
  · rintro i ⟨a, b⟩ audit ⟨hleft, hright⟩
    exact ⟨leftLaws.admitsOfAccount hleft, rightLaws.admitsOfAccount hright⟩

/-- Extending a threaded outer budget leaves a minted inner stage literally
untouched: the decoded value is unchanged, so the mint issues the same
context and the inner invocation is the same invocation. -/
theorem minted_extend {Budget : Type w} [AddSemigroup Budget]
    [IsLeftCancelAdd Budget]
    {left : ConsumingPrefixCodec.Codec Symbol Left Budget}
    {right : Codec Symbol Right RightContext RightAudit}
    {mint : Left → RightContext}
    (leftLaws : ConsumingPrefixCodec.Laws left)
    {q extra : Budget} {input : List Symbol} {a : Left} {b : Right}
    {tail : List Symbol} {remainder : Budget} {rightAudit : RightAudit}
    (h : (minted left.orchestrated right mint).decode q input =
      some ((a, b), tail, (remainder, rightAudit))) :
    (minted left.orchestrated right mint).decode (q + extra) input =
      some ((a, b), tail, (remainder + extra, rightAudit)) := by
  cases hleft : left.decode q input with
  | none => simp [minted, ConsumingPrefixCodec.Codec.orchestrated, hleft] at h
  | some leftResult =>
    obtain ⟨decodedLeft, rest, innerRemainder⟩ := leftResult
    cases hright : right.decode (mint decodedLeft) rest with
    | none =>
      simp [minted, ConsumingPrefixCodec.Codec.orchestrated, hleft, hright] at h
    | some rightResult =>
      obtain ⟨decodedRight, decodedTail, audit⟩ := rightResult
      simp only [minted, ConsumingPrefixCodec.Codec.orchestrated, hleft, hright,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := h
      have hextended := ConsumingPrefixCodec.decode_extend
        (extra := extra) leftLaws hleft
      simp only [minted, ConsumingPrefixCodec.Codec.orchestrated, hextended,
        hright]

/-! ## The filtered voice -/

/-- Restriction by a semantic guard, the home of cross-stage coupling laws:
compose with `minted`, then filter the pair. -/
def filtered (codec : Codec Symbol Value Context Audit) (keep : Value → Bool) :
    Codec Symbol Value Context Audit where
  encode := codec.encode
  decode i input :=
    match codec.decode i input with
    | none => none
    | some (value, tail, audit) =>
      if keep value then some (value, tail, audit) else none
  static value := codec.static value ∧ keep value = true
  admits := codec.admits
  account := codec.account

/-- The laws are closed under filtering. -/
theorem filtered_laws {keep : Value → Bool} (laws : Laws codec) :
    Laws (filtered codec keep) := by
  constructor
  · rintro i value tail ⟨hstatic, hkeep⟩ hadmits
    obtain ⟨audit, h⟩ := laws.roundTrip hstatic hadmits
    refine ⟨audit, ?_⟩
    simp only [filtered]
    rw [h]
    simp only
    rw [if_pos hkeep]
  · intro i input value tail audit h
    cases hdecode : codec.decode i input with
    | none => simp [filtered, hdecode] at h
    | some result =>
      obtain ⟨v, t, a⟩ := result
      simp only [filtered, hdecode] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact laws.canonical hdecode
      · simp at h
  · intro i input value tail audit h
    cases hdecode : codec.decode i input with
    | none => simp [filtered, hdecode] at h
    | some result =>
      obtain ⟨v, t, a⟩ := result
      simp only [filtered, hdecode] at h
      split at h
      case isTrue hkeep =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨laws.staticSound hdecode, hkeep⟩
      case isFalse => simp at h
  · intro i input value tail audit h
    cases hdecode : codec.decode i input with
    | none => simp [filtered, hdecode] at h
    | some result =>
      obtain ⟨v, t, a⟩ := result
      simp only [filtered, hdecode] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact laws.accountSound hdecode
      · simp at h
  · intro i value audit h
    exact laws.admitsOfAccount h

/-! ## The re-issued voice -/

/-- Decodes exactly `count` frames, each under the same context. The cap is
intentionally never decremented: a re-issued cap is a repeated
specification, not a depleted stock. -/
def decodeCount (codec : Codec Symbol Value Context Audit) (i : Context) :
    ℕ → List Symbol → Option (List Value × List Symbol × List Audit)
  | 0, input => some ([], input, [])
  | count + 1, input =>
    match codec.decode i input with
    | none => none
    | some (value, rest, audit) =>
      match decodeCount codec i count rest with
      | none => none
      | some (values, tail, audits) => some (value :: values, tail, audit :: audits)

/-- One inversion covers every law: a counted success decomposes into the
canonical concatenation, per-item validity, and per-item accounting against
the one un-decremented context. -/
theorem decodeCount_sound (laws : Laws codec) :
    ∀ {count : ℕ} {i input values tail audits},
      decodeCount codec i count input = some (values, tail, audits) →
      values.length = count ∧
        input = values.flatMap codec.encode ++ tail ∧
        (∀ value ∈ values, codec.static value) ∧
        List.Forall₂ (codec.account i) values audits := by
  intro count
  induction count with
  | zero =>
    intro i input values tail audits h
    simp only [decodeCount, Option.some.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp
  | succ count ih =>
    intro i input values tail audits h
    cases hhead : codec.decode i input with
    | none => simp [decodeCount, hhead] at h
    | some headResult =>
      obtain ⟨value, rest, audit⟩ := headResult
      cases hrest : decodeCount codec i count rest with
      | none => simp [decodeCount, hhead, hrest] at h
      | some restResult =>
        obtain ⟨restValues, restTail, restAudits⟩ := restResult
        simp only [decodeCount, hhead, hrest, Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨hlen, hcanon, hstatic, haccount⟩ := ih hrest
        refine ⟨by simp [hlen], ?_, ?_, ?_⟩
        · rw [laws.canonical hhead, hcanon]
          simp [List.append_assoc]
        · intro v hv
          rcases List.mem_cons.mp hv with rfl | hmem
          · exact laws.staticSound hhead
          · exact hstatic v hmem
        · exact List.Forall₂.cons (laws.accountSound hhead) haccount

/-- The count-and-cap voice: a value is the item list, the context supplies
the count and the single re-issued item context, and the audit is the item
audits in order. Compose behind `minted` to let a decoded frame choose the
count. -/
def reissued (item : Codec Symbol Value Context Audit) :
    Codec Symbol (List Value) (ℕ × Context) (List Audit) where
  encode values := values.flatMap item.encode
  decode i input := decodeCount item i.2 i.1 input
  static values := ∀ value ∈ values, item.static value
  admits i values :=
    values.length = i.1 ∧ ∀ value ∈ values, item.admits i.2 value
  account i values audits :=
    values.length = i.1 ∧ List.Forall₂ (item.account i.2) values audits

/-- The counted round trip, by induction on the item list. -/
theorem decodeCount_roundTrip (laws : Laws codec) :
    ∀ (values : List Value) (i : Context) (tail : List Symbol),
      (∀ value ∈ values, codec.static value) →
      (∀ value ∈ values, codec.admits i value) →
      ∃ audits,
        decodeCount codec i values.length (values.flatMap codec.encode ++ tail)
          = some (values, tail, audits) := by
  intro values
  induction values with
  | nil => exact fun i tail _ _ => ⟨[], rfl⟩
  | cons value rest ih =>
    intro i tail hstatic hadmits
    obtain ⟨audit, hhead⟩ :=
      laws.roundTrip (tail := rest.flatMap codec.encode ++ tail)
        (hstatic value List.mem_cons_self)
        (hadmits value List.mem_cons_self)
    obtain ⟨audits, hrest⟩ :=
      ih i tail (fun v hv => hstatic v (List.mem_cons_of_mem value hv))
        (fun v hv => hadmits v (List.mem_cons_of_mem value hv))
    refine ⟨audit :: audits, ?_⟩
    show decodeCount codec i (rest.length + 1)
      ((value :: rest).flatMap codec.encode ++ tail) = _
    rw [List.flatMap_cons, List.append_assoc]
    simp only [decodeCount, hhead, hrest]

/-- The laws are closed under re-issue. Accounting is a family of local
facts, one per item, each against the same cap; nothing is conserved across
items. -/
theorem reissued_laws {item : Codec Symbol Value Context Audit}
    (laws : Laws item) : Laws (reissued item) := by
  constructor
  · rintro ⟨count, i⟩ values tail hstatic ⟨hlen, hadmits⟩
    subst hlen
    exact decodeCount_roundTrip laws values i tail hstatic hadmits
  · intro i input values tail audits h
    exact (decodeCount_sound laws h).2.1
  · intro i input values tail audits h
    exact (decodeCount_sound laws h).2.2.1
  · intro i input values tail audits h
    obtain ⟨hlen, _, _, haccount⟩ := decodeCount_sound laws h
    exact ⟨hlen, haccount⟩
  · rintro ⟨count, i⟩ values audits ⟨hlen, haccount⟩
    refine ⟨hlen, ?_⟩
    intro value hmem
    clear hlen
    induction haccount with
    | nil => cases hmem
    | cons hrel _ ih =>
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact laws.admitsOfAccount hrel
      · exact ih hmem'

/-! ## Why the dependent wiring is lawful -/

/-- The branchwise dependent Kleisli extension for `Option`: a dependent
continuation is owed only on the success branch, and refusal propagates
into every fiber. This is the type-level structure `minted` instantiates
degenerately; it exists for exception-shaped effects with no condition on
the producer. -/
def depExtend {A : Type v} {B : Option A → Type x}
    (k : ∀ a : A, Option (B (some a))) : ∀ t : Option A, Option (B t)
  | none => none
  | some a => k a

/-- On a constant family the dependent extension is ordinary bind: the
agreement law of a dependent Kleisli extension. -/
theorem depExtend_agree {A : Type v} {C : Type x} (k : A → Option C) :
    ∀ t : Option A, depExtend (B := fun _ => C) k t = t.bind k
  | none => rfl
  | some _ => rfl

/-- The two defining equations determine the extension: branch guarding is
canonical, not a choice. -/
theorem depExtend_unique {A : Type v} {B : Option A → Type x}
    (k : ∀ a : A, Option (B (some a))) (h : ∀ t : Option A, Option (B t))
    (hnone : h none = none) (hsome : ∀ a, h (some a) = k a) :
    h = depExtend k :=
  funext fun t => match t with
    | none => hnone
    | some a => hsome a

/-- Führmann's thunkability equation, specialized to `Option`. -/
def Thunkable {A : Type v} {C : Type x} (f : A → Option C) : Prop :=
  ∀ a, (f a).map some = some (f a)

/-- Over `Option`, thunkable is exactly never-refusing. Thunkability is
therefore the wrong guard for fallible decoders: it excludes every producer
that can actually refuse, while the dependent extension above handles
refusal with no guard at all. -/
theorem thunkable_iff_total {A : Type v} {C : Type x} (f : A → Option C) :
    Thunkable f ↔ ∀ a, ∃ c, f a = some c := by
  constructor
  · intro h a
    cases hfa : f a with
    | none =>
      have hthunk := h a
      rw [hfa] at hthunk
      simp at hthunk
    | some c => exact ⟨c, rfl⟩
  · intro h a
    obtain ⟨c, hc⟩ := h a
    rw [hc]
    rfl

/-- Centrality is vacuous over `Option`: independent computations commute
for every pair, so commuting distinguishes nothing and cannot be the
licensing condition either. -/
theorem central_vacuous {A : Type v} {C : Type x}
    (t : Option A) (u : Option C) :
    (t.bind fun a => u.map fun c => (a, c)) =
      (u.bind fun c => t.map fun a => (a, c)) := by
  cases t <;> cases u <;> rfl

/-! ## Refusals, kernel-checked -/

/-- An absorbing element destroys left cancellation, so an unbounded budget
must be a tagged absence of a gate, never a fake quantity inside the exact
algebra. -/
theorem absorbing_defeats_cancellation {Q : Type w} [Add Q] {top a b : Q}
    (habsorbing : ∀ q, top + q = top) (hne : a ≠ b) :
    ¬ ∀ x y z : Q, x + y = x + z → y = z :=
  fun cancel => hne (cancel top a b ((habsorbing a).trans (habsorbing b).symm))

/-- There is no lax passage from spent totals to cap envelopes: additive
combination is not dominated by the join. Total spend and required cap are
two summaries, never one. -/
theorem additive_not_dominated_by_join :
    ¬ ∀ x y : ℕ, x + y ≤ max x y :=
  fun h => absurd (h 1 1) (by decide)

/-! ## Amplification envelopes -/

/-- The composed envelope of a mint chain: the base bound, then one
monotone stage bound per level. -/
def envelope (base : ℕ) (step : ℕ → ℕ → ℕ) : ℕ → ℕ
  | 0 => base
  | depth + 1 => step depth (envelope base step depth)

/-- Semantic sizes through a mint chain stay under the composed envelope.
Monotonicity is exactly what lets each actual size be replaced by its
established bound. -/
theorem size_le_envelope {size : ℕ → ℕ} {base : ℕ} {step : ℕ → ℕ → ℕ}
    (hbase : size 0 ≤ base)
    (hstep : ∀ depth, size (depth + 1) ≤ step depth (size depth))
    (hmono : ∀ depth low high, low ≤ high → step depth low ≤ step depth high) :
    ∀ depth, size depth ≤ envelope base step depth := by
  intro depth
  induction depth with
  | zero => exact hbase
  | succ depth ih =>
    exact Nat.le_trans (hstep depth) (hmono depth _ _ ih)

/-- One parent's re-issued children cost at most count times the cap: the
linear total is a theorem of order and multiplication, never of the codec
algebra. -/
theorem reissue_total_le {costs : List ℕ} {cap : ℕ}
    (hbound : ∀ cost ∈ costs, cost ≤ cap) :
    costs.sum ≤ costs.length * cap := by
  induction costs with
  | nil => simp
  | cons cost rest ih =>
    have hrest : rest.sum ≤ rest.length * cap :=
      ih fun c hc => hbound c (List.mem_cons_of_mem cost hc)
    calc (cost :: rest).sum
        = cost + rest.sum := List.sum_cons
      _ ≤ cap + rest.length * cap :=
          Nat.add_le_add (hbound cost List.mem_cons_self) hrest
      _ = (rest.length + 1) * cap := by rw [Nat.succ_mul, Nat.add_comm]
      _ = (cost :: rest).length * cap := by simp

/-- A superadditive per-parent envelope aggregates across one level: the
levelwise recurrence follows, and `size_le_envelope` composes the levels. -/
theorem superadditive_sum_le {F : ℕ → ℕ} {sizes : List ℕ}
    (hsuper : ∀ x y, F x + F y ≤ F (x + y)) :
    (sizes.map F).sum ≤ F sizes.sum := by
  induction sizes with
  | nil => exact Nat.zero_le _
  | cons size rest ih =>
    calc ((size :: rest).map F).sum
        = F size + (rest.map F).sum := by simp
      _ ≤ F size + F rest.sum := Nat.add_le_add_left ih _
      _ ≤ F (size + rest.sum) := hsuper _ _
      _ = F (size :: rest).sum := by simp

end MinervaExtract.Orchestra

/-! The orchestration layer admits no domain axioms. These guards make any
footprint growth fail the build. -/

/-- info: 'MinervaExtract.Orchestra.tailInvariant_iff_factors' does not depend on any axioms -/
#guard_msgs in #print axioms MinervaExtract.Orchestra.tailInvariant_iff_factors

/-- info: 'MinervaExtract.Orchestra.admitsSound' does not depend on any axioms -/
#guard_msgs in #print axioms MinervaExtract.Orchestra.admitsSound

/-- info: 'MinervaExtract.Orchestra.erase_laws' depends on axioms: [propext] -/
#guard_msgs in #print axioms MinervaExtract.Orchestra.erase_laws

/-- info: 'MinervaExtract.Orchestra.encode_injective' depends on axioms: [propext] -/
#guard_msgs in #print axioms MinervaExtract.Orchestra.encode_injective

/-- info: 'MinervaExtract.Orchestra.encode_prefix_free' depends on axioms: [propext] -/
#guard_msgs in #print axioms MinervaExtract.Orchestra.encode_prefix_free

/-- info: 'MinervaExtract.Orchestra.orchestrated_laws' does not depend on any axioms -/
#guard_msgs in #print axioms MinervaExtract.Orchestra.orchestrated_laws

/-- info: 'MinervaExtract.Orchestra.minted_laws' depends on axioms: [propext] -/
#guard_msgs in #print axioms MinervaExtract.Orchestra.minted_laws

/-- info: 'MinervaExtract.Orchestra.minted_extend' depends on axioms: [propext] -/
#guard_msgs in #print axioms MinervaExtract.Orchestra.minted_extend

/-- info: 'MinervaExtract.Orchestra.filtered_laws' depends on axioms: [propext] -/
#guard_msgs in #print axioms MinervaExtract.Orchestra.filtered_laws

/-- info: 'MinervaExtract.Orchestra.decodeCount_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MinervaExtract.Orchestra.decodeCount_sound

/-- info: 'MinervaExtract.Orchestra.decodeCount_roundTrip' depends on axioms: [propext] -/
#guard_msgs in #print axioms MinervaExtract.Orchestra.decodeCount_roundTrip

/-- info: 'MinervaExtract.Orchestra.reissued_laws' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MinervaExtract.Orchestra.reissued_laws

/-- info: 'MinervaExtract.Orchestra.depExtend_agree' does not depend on any axioms -/
#guard_msgs in #print axioms MinervaExtract.Orchestra.depExtend_agree

/-- info: 'MinervaExtract.Orchestra.depExtend_unique' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms MinervaExtract.Orchestra.depExtend_unique

/-- info: 'MinervaExtract.Orchestra.thunkable_iff_total' depends on axioms: [propext] -/
#guard_msgs in #print axioms MinervaExtract.Orchestra.thunkable_iff_total

/-- info: 'MinervaExtract.Orchestra.central_vacuous' does not depend on any axioms -/
#guard_msgs in #print axioms MinervaExtract.Orchestra.central_vacuous

/-- info: 'MinervaExtract.Orchestra.absorbing_defeats_cancellation' does not depend on any axioms -/
#guard_msgs in #print axioms MinervaExtract.Orchestra.absorbing_defeats_cancellation

/-- info: 'MinervaExtract.Orchestra.additive_not_dominated_by_join' does not depend on any axioms -/
#guard_msgs in #print axioms MinervaExtract.Orchestra.additive_not_dominated_by_join

/-- info: 'MinervaExtract.Orchestra.size_le_envelope' does not depend on any axioms -/
#guard_msgs in #print axioms MinervaExtract.Orchestra.size_le_envelope

/-- info: 'MinervaExtract.Orchestra.reissue_total_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MinervaExtract.Orchestra.reissue_total_le

/-- info: 'MinervaExtract.Orchestra.superadditive_sum_le' depends on axioms: [propext] -/
#guard_msgs in #print axioms MinervaExtract.Orchestra.superadditive_sum_le
