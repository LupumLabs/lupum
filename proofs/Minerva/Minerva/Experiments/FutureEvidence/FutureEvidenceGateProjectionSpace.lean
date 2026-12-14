import Mathlib.Data.Fintype.BigOperators

/-! Finite state counting for late scalar observations of signed receipts.
The counted state is the full varying representation available to decoding.
Fixed configuration and side information are separate inputs. The concrete
encoder materializes a `BitVec`. Its normalized width counts payload bits.
Lean machine storage and construction scratch have separate costs. The ownership
examples account for one indivisible backing block, independently of the bit
bound and of any native allocator. -/

namespace Minerva.Experiments.FutureEvidence.GateProjectionSpace

universe u v w r

abbrev Bits (n : Nat) := Fin n → Bool
abbrev Displays (n : Nat) := Fin n → Bool × Bool

structure Selector (n : Nat) where
  slot : Fin n
  last : Bool

def Selector.firstAt {n : Nat} (slot : Fin n) : Selector n := ⟨slot, false⟩

def Selector.read {n : Nat} (selector : Selector n) (receipts : Displays n) : Bool :=
  if selector.last then (receipts selector.slot).2 else (receipts selector.slot).1

def Selector.readPacked {n : Nat} (selector : Selector n) (payload : BitVec n) : Bool :=
  let bit := payload.getLsbD selector.slot.val
  if selector.last then !bit else bit

def Selector.widen {n k : Nat} (fits : n ≤ k) (selector : Selector n) : Selector k :=
  ⟨selector.slot.castLE fits, selector.last⟩

def signedDisplays {n : Nat} (bits : Bits n) : Displays n :=
  fun slot => (bits slot, !(bits slot))

example (bit : Bool) :
    let display := signedDisplays (fun _ : Fin 1 => bit)
    (Selector.firstAt 0).read display = bit ∧ (⟨0, true⟩ : Selector 1).read display = !bit :=
  ⟨rfl, rfl⟩

/-- A supplied realization of every independent input at an abstract source cut.
`receipts` exposes the ordered field values of those actual returns. -/
structure CutFamily (n : Nat) (Prefix : Type u) (Configuration : Type v) (SideInfo : Type w) where
  realize : Bits n → Prefix
  configuration : Prefix → Configuration
  sideInfo : Prefix → SideInfo
  receipts : Prefix → Displays n
  signed : ∀ bits slot, receipts (realize bits) slot = (bits slot, !(bits slot))

namespace CutFamily

variable {n k : Nat} {Prefix : Type u} {Configuration : Type v} {SideInfo : Type w}
variable {Representation : Type r}

def Fixed (family : CutFamily n Prefix Configuration SideInfo)
    (configuration : Configuration) (sideInfo : SideInfo) : Prop :=
  ∀ bits, family.configuration (family.realize bits) = configuration ∧
    family.sideInfo (family.realize bits) = sideInfo

/-- The encoder precedes the selector. The decoder has only its counted state,
the stated configuration and side information, and the late query. -/
def Exact (family : CutFamily n Prefix Configuration SideInfo) (encode : Prefix → Representation)
    (decode : Configuration → SideInfo → Representation → Selector n → Bool) : Prop :=
  ∀ bits selector,
    decode (family.configuration (family.realize bits)) (family.sideInfo (family.realize bits))
      (encode (family.realize bits)) selector = selector.read (family.receipts (family.realize bits))

theorem firstAt_separates (family : CutFamily n Prefix Configuration SideInfo)
    {left right : Bits n} (different : left ≠ right) :
    ∃ slot : Fin n,
      (Selector.firstAt slot).read (family.receipts (family.realize left)) ≠
        (Selector.firstAt slot).read (family.receipts (family.realize right)) := by
  classical
  have apart : ¬ ∀ slot, left slot = right slot := fun same => different (funext same)
  obtain ⟨slot, distinct⟩ := Classical.not_forall.mp apart
  exact ⟨slot, by simpa [Selector.firstAt, Selector.read, family.signed] using distinct⟩

theorem encoding_injective {family : CutFamily n Prefix Configuration SideInfo}
    {configuration : Configuration} {sideInfo : SideInfo} {encode : Prefix → Representation}
    {decode : Configuration → SideInfo → Representation → Selector n → Bool}
    (fixed : family.Fixed configuration sideInfo) (exactness : family.Exact encode decode) :
    Function.Injective (fun bits => encode (family.realize bits)) := by
  intro left right saved
  change encode (family.realize left) = encode (family.realize right) at saved
  by_contra different
  obtain ⟨slot, separated⟩ := family.firstAt_separates different
  have leftAnswer := exactness left (Selector.firstAt slot)
  have rightAnswer := exactness right (Selector.firstAt slot)
  rw [(fixed left).1, (fixed left).2, saved] at leftAnswer
  rw [(fixed right).1, (fixed right).2] at rightAnswer
  exact separated (leftAnswer.symm.trans rightAnswer)

theorem normalized_states [Fintype Representation] {family : CutFamily n Prefix Configuration SideInfo}
    {configuration : Configuration} {sideInfo : SideInfo} {encode : Prefix → Representation}
    {decode : Configuration → SideInfo → Representation → Selector n → Bool}
    (fixed : family.Fixed configuration sideInfo) (exactness : family.Exact encode decode) :
    2 ^ n ≤ Fintype.card Representation := by
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ (family.encoding_injective fixed exactness)

theorem normalized_bits [Fintype Representation] {family : CutFamily n Prefix Configuration SideInfo}
    {configuration : Configuration} {sideInfo : SideInfo} {encode : Prefix → Representation}
    {decode : Configuration → SideInfo → Representation → Selector n → Bool}
    (fixed : family.Fixed configuration sideInfo) (exactness : family.Exact encode decode)
    (capacity : Fintype.card Representation ≤ 2 ^ k) : n ≤ k :=
  (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : Nat))).mp
    ((family.normalized_states fixed exactness).trans capacity)

private def materialize (fields : Bits n) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn fields)).cast List.length_ofFn

private theorem materialize_at (fields : Bits n) (slot : Fin n) :
    (materialize fields).getLsbD slot.val = fields slot := by
  have within : slot.val < (List.ofFn fields).length := by simp
  rw [materialize, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem within]
  simp

/-- Collect actual first fields in slot order, then store them as one bitvector.
Slot zero is the least significant bit. -/
def pack (family : CutFamily n Prefix Configuration SideInfo) (cut : Prefix) : BitVec n :=
  materialize fun slot => (family.receipts cut slot).1

def packPadded (family : CutFamily n Prefix Configuration SideInfo) (fits : n ≤ k) (cut : Prefix) : BitVec k :=
  BitVec.setWidth' fits (family.pack cut)

theorem packed_exact (family : CutFamily n Prefix Configuration SideInfo) :
    family.Exact family.pack (fun _ _ payload selector => selector.readPacked payload) ∧
      Nonempty (BitVec n ≃ Fin (2 ^ n)) := by
  constructor
  · intro bits selector
    simp only [Selector.read, Selector.readPacked, pack, materialize_at, family.signed]
  · exact ⟨⟨BitVec.toFin, BitVec.ofFin, BitVec.ofFin_toFin, BitVec.toFin_ofFin⟩⟩

theorem padded_exact (family : CutFamily n Prefix Configuration SideInfo) (fits : n ≤ k) :
    family.Exact (family.packPadded fits) (fun _ _ payload selector => (selector.widen fits).readPacked payload) := by
  intro bits selector
  simp only [Selector.read, Selector.readPacked, Selector.widen, packPadded, Fin.val_castLE,
    BitVec.getLsbD_setWidth', pack, materialize_at, family.signed]

/-- The fixed-width bound is sharp, including when the representation is padded. -/
theorem fixed_width_iff {family : CutFamily n Prefix Configuration SideInfo}
    {configuration : Configuration} {sideInfo : SideInfo} (fixed : family.Fixed configuration sideInfo) :
    (∃ (encode : Prefix → BitVec k) (decode : Configuration → SideInfo → BitVec k → Selector n → Bool),
      family.Exact encode decode) ↔ n ≤ k := by
  constructor
  · rintro ⟨encode, decode, exactness⟩
    have normalized : family.Exact (fun cut => (encode cut).toFin)
        (fun configuration sideInfo index selector => decode configuration sideInfo (BitVec.ofFin index) selector) := by
      intro bits selector
      simpa only [BitVec.ofFin_toFin] using exactness bits selector
    exact family.normalized_bits fixed normalized (Nat.le_of_eq (Fintype.card_fin _))
  · intro fits
    exact ⟨family.packPadded fits, _, family.padded_exact fits⟩

end CutFamily

/-- Concrete signed observations with genuinely fixed public context. -/
def closedFamily (n : Nat) : CutFamily n (Displays n) Unit Unit where
  realize := signedDisplays
  configuration := fun _ => ()
  sideInfo := fun _ => ()
  receipts := id
  signed := fun _ _ => rfl

example :
    let displays := signedDisplays (fun slot : Fin 2 => decide (slot.val = 1))
    let first := Selector.firstAt (1 : Fin 2)
    let last : Selector 2 := ⟨1, true⟩
    let packed := (closedFamily 2).pack displays
    let padded := (closedFamily 2).packPadded (k := 4) (by decide) displays
    first.read displays = true ∧ last.read displays = false ∧
      first.readPacked packed = true ∧ last.readPacked packed = false ∧
      (first.widen (k := 4) (by decide)).readPacked padded = true ∧
      (last.widen (k := 4) (by decide)).readPacked padded = false ∧
      packed.toNat = 2 ∧ padded.toNat = 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def readableSide (n : Nat) : CutFamily n (Bits n) Unit (Bits n) where
  realize := id
  configuration := fun _ => ()
  sideInfo := id
  receipts := signedDisplays
  signed := fun _ _ => rfl

private def readableConfiguration (n : Nat) : CutFamily n (Bits n) (Bits n) Unit where
  realize := id
  configuration := id
  sideInfo := fun _ => ()
  receipts := signedDisplays
  signed := fun _ _ => rfl

/-- Either varying external input alone can supply the entire payload, with a
single counted representation state. Each example keeps the other input fixed. -/
theorem varying_context_zero_bits (n : Nat) :
    (readableSide n).Exact (fun _ => ()) (fun _ bits _ selector => selector.read (signedDisplays bits)) ∧
      (readableConfiguration n).Exact (fun _ => ()) (fun bits _ _ selector => selector.read (signedDisplays bits)) ∧
      Fintype.card Unit = 1 := by
  exact ⟨fun _ _ => rfl, fun _ _ => rfl, Fintype.card_unique⟩

/-- The aggregate traverses every first field, then exposes only the parity. -/
def parity : {n : Nat} → Displays n → Bool
  | 0, _ => false
  | n + 1, displays => (displays 0).1 ^^ parity (fun slot : Fin n => displays slot.succ)

private theorem parity_all_false (n : Nat) : parity (signedDisplays (fun _ : Fin n => false)) = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change (false ^^ parity (signedDisplays (fun _ : Fin n => false))) = false
      rw [ih]
      rfl

/-- With a parity-only future observation, one bit from the actual recorded
fields suffices, and both bit values occur whenever there is at least one receipt. -/
theorem parity_one_bit (n : Nat) :
    ∃ encode : Displays (n + 1) → Bool,
      (∀ displays, encode displays = parity displays) ∧
      (∃ bits : Bits (n + 1), encode (signedDisplays bits) = false) ∧
      ∃ bits : Bits (n + 1), encode (signedDisplays bits) = true := by
  refine ⟨parity, fun _ => rfl,
    ⟨fun _ => false, parity_all_false (n + 1)⟩, ⟨fun slot => decide (slot.val = 0), ?_⟩⟩
  change (true ^^ parity (signedDisplays (fun _ : Fin n => false))) = true
  rw [parity_all_false]
  rfl

private def zeroPair : Bits 2 := fun _ => false
private def onePair : Bits 2 := fun _ => true
private def lastOnly : Bits 2 := fun slot => decide (slot.val = 1)

/-- Two equal parity states disagree on the second receipt's first field. -/
theorem parity_collision :
    parity (signedDisplays zeroPair) = parity (signedDisplays onePair) ∧
      (Selector.firstAt (1 : Fin 2)).read (signedDisplays zeroPair) ≠
        (Selector.firstAt (1 : Fin 2)).read (signedDisplays onePair) ∧
      ¬ ∃ decode : Unit → Unit → Bool → Selector 2 → Bool,
        (closedFamily 2).Exact parity decode := by
  refine ⟨rfl, by decide, ?_⟩
  rintro ⟨decode, exactness⟩
  have same := (closedFamily 2).encoding_injective (configuration := ()) (sideInfo := ())
    (fun _ => ⟨rfl, rfl⟩) exactness (show parity (signedDisplays zeroPair) = parity (signedDisplays onePair) from rfl)
  exact Bool.false_ne_true (congrFun same 1)

/-- Retaining only the first receipt answers a fixed projection. It fails when
the requested first field can instead be chosen at the other receipt. -/
theorem fixed_selector_collision :
    (Selector.firstAt (0 : Fin 2)).read (signedDisplays zeroPair) =
      (Selector.firstAt (0 : Fin 2)).read (signedDisplays lastOnly) ∧
    (Selector.firstAt (1 : Fin 2)).read (signedDisplays zeroPair) ≠
      (Selector.firstAt (1 : Fin 2)).read (signedDisplays lastOnly) ∧
    ¬ ∃ decode : Unit → Unit → Bool → Selector 2 → Bool,
      (closedFamily 2).Exact ((Selector.firstAt (0 : Fin 2)).read) decode := by
  refine ⟨rfl, by decide, ?_⟩
  rintro ⟨decode, exactness⟩
  have same := (closedFamily 2).encoding_injective (configuration := ()) (sideInfo := ())
    (fun _ => ⟨rfl, rfl⟩) exactness (show (Selector.firstAt (0 : Fin 2)).read (signedDisplays zeroPair) =
      (Selector.firstAt (0 : Fin 2)).read (signedDisplays lastOnly) from rfl)
  exact Bool.false_ne_true (congrFun same 1)

/-- Backing bytes of one indivisible block. The two flags record whether the
original borrow and another independent owner, respectively, keep it live. -/
def backingBytes (size : Nat) (borrow otherOwner : Bool) : Nat :=
  if borrow || otherOwner then size else 0

/-- An original borrow can pin arbitrarily many backing bytes, even with a
scalar observer implemented by one packed bit. -/
theorem one_borrow_unbounded (limit : Nat) :
    (closedFamily 1).Exact (closedFamily 1).pack
      (fun _ _ payload selector => selector.readPacked payload) ∧
      ∃ bytes, limit < backingBytes bytes true false ∧ backingBytes bytes false false = 0 :=
  ⟨(closedFamily 1).packed_exact.1, limit + 1, Nat.lt_succ_self limit, rfl⟩

/-- A shared owner keeps the block resident after dropping the borrow. Positive
shared backing rules out additive weights assigned to the two roots. -/
theorem alias_marginal_zero (size : Nat) (positive : 0 < size) :
    backingBytes size true true - backingBytes size false true = 0 ∧
      ¬ ∃ left right : Nat,
        backingBytes size true false = left ∧ backingBytes size false true = right ∧
          backingBytes size true true = left + right := by
  simp only [backingBytes, Bool.or_true, Bool.or_false, if_true, Nat.sub_self, true_and]
  rintro ⟨left, right, rfl, rfl, impossible⟩
  omega

end Minerva.Experiments.FutureEvidence.GateProjectionSpace

/-- info: 'Minerva.Experiments.FutureEvidence.GateProjectionSpace.CutFamily.firstAt_separates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateProjectionSpace.CutFamily.firstAt_separates

/-- info: 'Minerva.Experiments.FutureEvidence.GateProjectionSpace.CutFamily.encoding_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateProjectionSpace.CutFamily.encoding_injective

/-- info: 'Minerva.Experiments.FutureEvidence.GateProjectionSpace.CutFamily.normalized_states' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateProjectionSpace.CutFamily.normalized_states

/-- info: 'Minerva.Experiments.FutureEvidence.GateProjectionSpace.CutFamily.normalized_bits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateProjectionSpace.CutFamily.normalized_bits

/-- info: 'Minerva.Experiments.FutureEvidence.GateProjectionSpace.CutFamily.packed_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateProjectionSpace.CutFamily.packed_exact

/-- info: 'Minerva.Experiments.FutureEvidence.GateProjectionSpace.CutFamily.padded_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateProjectionSpace.CutFamily.padded_exact

/-- info: 'Minerva.Experiments.FutureEvidence.GateProjectionSpace.CutFamily.fixed_width_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateProjectionSpace.CutFamily.fixed_width_iff

/-- info: 'Minerva.Experiments.FutureEvidence.GateProjectionSpace.varying_context_zero_bits' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateProjectionSpace.varying_context_zero_bits

/-- info: 'Minerva.Experiments.FutureEvidence.GateProjectionSpace.parity_one_bit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateProjectionSpace.parity_one_bit

/-- info: 'Minerva.Experiments.FutureEvidence.GateProjectionSpace.parity_collision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateProjectionSpace.parity_collision

/-- info: 'Minerva.Experiments.FutureEvidence.GateProjectionSpace.fixed_selector_collision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateProjectionSpace.fixed_selector_collision

/-- info: 'Minerva.Experiments.FutureEvidence.GateProjectionSpace.one_borrow_unbounded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateProjectionSpace.one_borrow_unbounded

/-- info: 'Minerva.Experiments.FutureEvidence.GateProjectionSpace.alias_marginal_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateProjectionSpace.alias_marginal_zero
