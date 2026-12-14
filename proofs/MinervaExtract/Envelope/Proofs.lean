/- Contract-relative proofs for the extracted signed envelope (S834 and
   intake).

   `MinervaOrder.SignedEnvelope` proves, over any finite station type and any positive
   heights, that every inflationary network whose raw signed arcs lie inside a declared
   envelope is fork-free from every seed under unit updates exactly when no station with
   an allowed positive self-arc has an allowed negative arc from another station. This
   module states what the generated code computes: a well-formed `SignedEnvelope`
   denotes a signed graph on `Fin n`; the generated arc admissions add one arc; the
   generated queries decide the arcs; the generated `inhibited` and `retaining` denote
   the heads with a negative cross in-arc and the stations with a positive self-arc; the
   generated `admits` decides that the two sets are disjoint; the generated `refusal`
   answers `none` exactly then and otherwise names a negative cross arc into a retaining
   head; the generated `union` denotes the union; the generated `is_monotone` decides the
   absence of negative arcs. The claims are relative to translation adequacy only: no
   collection model and no external function enters this slice. -/
import Envelope.Funs
import Influence.Proofs
import Influence.Declared
import MinervaOrder.SignedEnvelope

open Aeneas Aeneas.Std Result ControlFlow Error WP
open minerva

namespace Envelope

abbrev Env := minerva.metis.envelope.SignedEnvelope
abbrev Ref := minerva.metis.envelope.Refusal

/-! ## Denotation -/

/-- Row `head` of the raises: the tails whose raise may raise the head's target. -/
def raiseRow (E : Env) (head : ℕ) : Std.U64 := Influence.arow E.raises head

/-- Row `head` of the lowerings: the tails whose raise may lower the head's target. -/
def lowerRow (E : Env) (head : ℕ) : Std.U64 := Influence.arow E.lowers head

/-- The positive arc `tail → head` is allowed. -/
def allowsPos (E : Env) (tail head : ℕ) : Prop := (raiseRow E head).val.testBit tail = true

/-- The negative arc `tail → head` is allowed. -/
def allowsNeg (E : Env) (tail head : ℕ) : Prop := (lowerRow E head).val.testBit tail = true

instance (E : Env) (t h : ℕ) : Decidable (allowsPos E t h) := inferInstanceAs (Decidable (_ = true))
instance (E : Env) (t h : ℕ) : Decidable (allowsNeg E t h) := inferInstanceAs (Decidable (_ = true))

/-- A well-formed envelope over `n` stations: the station count is `n`, in range, and no arc
lies at or beyond `n`. -/
structure WF (n : ℕ) (E : Env) : Prop where
  stations : E.stations.val = n
  pos : 0 < n
  le : n ≤ 64
  boundedPos : ∀ t h, allowsPos E t h → t < n ∧ h < n
  boundedNeg : ∀ t h, allowsNeg E t h → t < n ∧ h < n

/-- The signed graph a well-formed envelope denotes on `Fin n`. -/
def envelopeOf {n : ℕ} (E : Env) (_ : WF n E) : MinervaOrder.SignedEnvelope.Envelope (Fin n) :=
  fun j i s => (s = 1 ∧ allowsPos E j.val i.val) ∨ (s = -1 ∧ allowsNeg E j.val i.val)

theorem envelopeOf_pos {n : ℕ} (E : Env) (h : WF n E) (j i : Fin n) :
    envelopeOf E h j i 1 ↔ allowsPos E j.val i.val := by
  simp only [envelopeOf, true_and]
  constructor
  · rintro (h | ⟨h1, _⟩)
    · exact h
    · exact absurd h1 (by decide)
  · exact Or.inl

theorem envelopeOf_neg {n : ℕ} (E : Env) (h : WF n E) (j i : Fin n) :
    envelopeOf E h j i (-1) ↔ allowsNeg E j.val i.val := by
  simp only [envelopeOf, true_and]
  constructor
  · rintro (⟨h1, _⟩ | h)
    · exact absurd h1 (by decide)
    · exact h
  · exact Or.inr

/-- Safety of the denoted envelope in number form: no retaining station is inhibited. -/
theorem safe_iff_numbers {n : ℕ} (E : Env) (h : WF n E) :
    MinervaOrder.SignedEnvelope.Safe (envelopeOf E h) ↔
      ∀ u, u < n → allowsPos E u u → ¬∃ t, t ≠ u ∧ allowsNeg E t u := by
  constructor
  · intro hs u hu hp ⟨t, htu, hneg⟩
    have ht : t < n := (h.boundedNeg t u hneg).1
    exact hs ⟨t, ht⟩ ⟨u, hu⟩ (fun heq => htu (congrArg Fin.val heq))
      ((envelopeOf_neg E h _ _).mpr hneg) ((envelopeOf_pos E h _ _).mpr hp)
  · intro hs j i hji hneg hpos
    exact hs i.val i.2 ((envelopeOf_pos E h _ _).mp hpos)
      ⟨j.val, fun heq => hji (Fin.ext heq), (envelopeOf_neg E h _ _).mp hneg⟩

/-! ## Scalar facts -/

theorem raiseRow_eq (E : Env) (w : ℕ) : raiseRow E w = Influence.arow E.raises w := rfl
theorem lowerRow_eq (E : Env) (w : ℕ) : lowerRow E w = Influence.arow E.lowers w := rfl

/-- The mask of `n` stations. -/
theorem mask_eq {n : ℕ} (hpos : 0 < n) (hle : n ≤ 64) (stations : Std.Usize)
    (hs : stations.val = n) :
    ∃ m : Std.U64, minerva.metis.envelope.SignedEnvelope.mask stations = ok (some m) ∧
      m.val = 2 ^ n - 1 := by
  unfold minerva.metis.envelope.SignedEnvelope.mask
  have h0 : ¬stations = 0#usize := by
    intro h; rw [UScalar.eq_equiv] at h; simp at h; omega
  have hmax : ¬stations > minerva.metis.envelope.ENVELOPE_MAX_STATIONS := by
    simp only [minerva.metis.envelope.ENVELOPE_MAX_STATIONS, gt_iff_lt, UScalar.lt_equiv]
    simp; omega
  simp only [h0, hmax, ↓reduceIte]
  by_cases h64 : stations = minerva.metis.envelope.ENVELOPE_MAX_STATIONS
  · rw [if_pos h64]
    refine ⟨_, rfl, ?_⟩
    have : n = 64 := by
      rw [UScalar.eq_equiv] at h64
      simp [minerva.metis.envelope.ENVELOPE_MAX_STATIONS] at h64; omega
    rw [Influence.u64_max_val, this]
  · rw [if_neg h64]
    have hn64 : n ≠ 64 := by
      intro h; apply h64; rw [UScalar.eq_equiv]
      simp [minerva.metis.envelope.ENVELOPE_MAX_STATIONS]; omega
    have hlt : n < 64 := lt_of_le_of_ne hle hn64
    obtain ⟨z, hz, hzv⟩ := Influence.shift_one_val stations (by omega)
    have hsub := Std.U64.sub_spec (x := z) (y := 1#u64) (by simp [hzv])
    obtain ⟨w, hw, hwval, _⟩ := spec_imp_exists hsub
    refine ⟨w, ?_, ?_⟩
    · simp only [bind_tc_ok, hz, hw]
    · rw [hwval, hzv, hs]; simp

/-- A bit of the complement: set below the width exactly when clear in the argument. -/
theorem testBit_not (y : Std.U64) (t : ℕ) :
    (~~~y).val.testBit t = (decide (t < 64) && !y.val.testBit t) := by
  show (~~~y).bv.toNat.testBit t = (decide (t < 64) && !y.bv.toNat.testBit t)
  rw [BitVec.testBit_toNat, show (~~~y).bv = ~~~y.bv from rfl, BitVec.getLsbD_not,
    BitVec.testBit_toNat]

/-- Every set bit of a word lies below the width. -/
theorem testBit_lt (x : Std.U64) {t : ℕ} (h : x.val.testBit t = true) : t < 64 := by
  by_contra hge
  have hb : x.val < 2 ^ 64 := by have := x.hBounds; simpa using this
  have := Influence.testBit_of_lt_two_pow (x := x.val) (n := 64) (i := t) hb (by omega)
  simp [this] at h

/-- `x &&& ~~~(2 ^ h)` is nonzero exactly when `x` has a set bit other than `h`. -/
theorem and_not_pow_ne_zero_iff (x y : Std.U64) {h : ℕ} (hy : y.val = 2 ^ h) :
    (x &&& ~~~y).val ≠ 0 ↔ ∃ t, t ≠ h ∧ x.val.testBit t = true := by
  rw [UScalar.val_and, Influence.Declared.land_ne_zero_iff]
  constructor
  · rintro ⟨t, hx, hn⟩
    refine ⟨t, ?_, hx⟩
    rw [testBit_not, hy, Influence.testBit_two_pow'] at hn
    intro heq
    subst heq
    simp at hn
  · rintro ⟨t, hth, hx⟩
    refine ⟨t, hx, ?_⟩
    rw [testBit_not, hy, Influence.testBit_two_pow']
    have := testBit_lt x hx
    simp [this, Ne.symm hth]

/-- `x &&& 2 ^ h` is nonzero exactly when bit `h` of `x` is set. -/
theorem and_pow_ne_zero_iff (x y : Std.U64) {h : ℕ} (hy : y.val = 2 ^ h) :
    (x &&& y).val ≠ 0 ↔ x.val.testBit h = true := by
  rw [UScalar.val_and, Influence.Declared.land_ne_zero_iff]
  constructor
  · rintro ⟨t, hx, ht⟩
    rw [hy, Influence.testBit_two_pow'] at ht
    simp at ht
    subst ht
    exact hx
  · intro hx
    refine ⟨h, hx, ?_⟩
    rw [hy, Influence.testBit_two_pow']
    simp

theorem ne_zero_of_val_ne {x : Std.U64} (h : x.val ≠ 0) : (x != 0#u64) = true := by
  rw [bne_iff_ne, Ne, UScalar.eq_equiv]; simpa using h

theorem eq_zero_of_val_eq {x : Std.U64} (h : x.val = 0) : (x != 0#u64) = false := by
  simp only [bne_eq_false_iff_eq, UScalar.eq_equiv, h]; simp

/-! ## The empty envelope -/

/-- The generated `empty`: a well-formed envelope allowing no arc. -/
theorem empty_eq {n : ℕ} (hpos : 0 < n) (hle : n ≤ 64) (stations : Std.Usize)
    (hs : stations.val = n) :
    ∃ E : Env, minerva.metis.envelope.SignedEnvelope.empty stations = ok (some E) ∧ WF n E ∧
      ∀ t h, ¬allowsPos E t h ∧ ¬allowsNeg E t h := by
  unfold minerva.metis.envelope.SignedEnvelope.empty
  obtain ⟨m, hm, _⟩ := mask_eq hpos hle stations hs
  rw [hm]
  simp only [bind_tc_ok, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true,
    ↓reduceIte]
  have hrow : ∀ w, Influence.arow (Array.repeat 64#usize 0#u64) w = 0#u64 := by
    intro w; rw [Influence.arow_repeat]; split_ifs <;> rfl
  have hnone : ∀ t h,
      ¬allowsPos ⟨stations, Array.repeat 64#usize 0#u64, Array.repeat 64#usize 0#u64⟩ t h ∧
      ¬allowsNeg ⟨stations, Array.repeat 64#usize 0#u64, Array.repeat 64#usize 0#u64⟩ t h := by
    intro t h
    simp only [allowsPos, allowsNeg, raiseRow, lowerRow]
    simp [hrow]
  exact ⟨_, rfl, ⟨hs, hpos, hle, fun t h hp => absurd hp (hnone t h).1,
    fun t h hn => absurd hn (hnone t h).2⟩, hnone⟩

/-! ## Arc admissions -/

theorem allow_positive_in_range {n : ℕ} {E : Env} (hE : WF n E) (tail head : Std.Usize)
    (ht : tail.val < n) (hh : head.val < n) :
    ∃ E' : Env, minerva.metis.envelope.SignedEnvelope.allow_positive E tail head = ok (true, E') ∧
      WF n E' ∧ (∀ t h, allowsPos E' t h ↔ allowsPos E t h ∨ (t = tail.val ∧ h = head.val)) ∧
      ∀ t h, allowsNeg E' t h ↔ allowsNeg E t h := by
  unfold minerva.metis.envelope.SignedEnvelope.allow_positive
  have hlt1 : tail < E.stations := by rw [Influence.usize_lt_iff, hE.stations]; exact ht
  have hlt2 : head < E.stations := by rw [Influence.usize_lt_iff, hE.stations]; exact hh
  rw [if_pos hlt1, if_pos hlt2]
  have hle := hE.le
  obtain ⟨i, hi, hiv⟩ := Influence.shift_one_val tail (by omega)
  obtain ⟨x, hx, hxa⟩ := Influence.index_eq_arow E.raises head (by omega)
  obtain ⟨a, ha, hav⟩ := spec_imp_exists (Array.update_spec E.raises head (x ||| i) (by simp; omega))
  refine ⟨{ E with raises := a }, ?_, ?_, ?_, ?_⟩
  · simp only [bind_tc_ok, hi, hx, lift, ha, hav]
  · refine ⟨hE.stations, hE.pos, hE.le, fun t h hp => ?_, fun t h hn => hE.boundedNeg t h hn⟩
    simp only [allowsPos, raiseRow, hav, Influence.arow_set E.raises head (x ||| i) (by omega)] at hp
    split_ifs at hp with hhead
    · rw [UScalar.val_or, Nat.testBit_lor, hxa, hiv, Influence.testBit_two_pow', Bool.or_eq_true,
        decide_eq_true_iff] at hp
      rcases hp with hp | hp
      · exact ⟨(hE.boundedPos t head.val hp).1, by omega⟩
      · exact ⟨by omega, by omega⟩
    · exact hE.boundedPos t h hp
  · intro t h
    simp only [allowsPos, raiseRow, hav, Influence.arow_set E.raises head (x ||| i) (by omega)]
    split_ifs with hhead
    · rw [UScalar.val_or, Nat.testBit_lor, hxa, hiv, Influence.testBit_two_pow', Bool.or_eq_true,
        decide_eq_true_iff]
      subst hhead
      constructor
      · rintro (hp | hp)
        · exact Or.inl hp
        · exact Or.inr ⟨hp.symm, rfl⟩
      · rintro (hp | ⟨hp, _⟩)
        · exact Or.inl hp
        · exact Or.inr hp.symm
    · constructor
      · exact Or.inl
      · rintro (hp | ⟨_, hp⟩)
        · exact hp
        · exact absurd hp hhead
  · intro t h
    rfl

theorem allow_negative_in_range {n : ℕ} {E : Env} (hE : WF n E) (tail head : Std.Usize)
    (ht : tail.val < n) (hh : head.val < n) :
    ∃ E' : Env, minerva.metis.envelope.SignedEnvelope.allow_negative E tail head = ok (true, E') ∧
      WF n E' ∧ (∀ t h, allowsNeg E' t h ↔ allowsNeg E t h ∨ (t = tail.val ∧ h = head.val)) ∧
      ∀ t h, allowsPos E' t h ↔ allowsPos E t h := by
  unfold minerva.metis.envelope.SignedEnvelope.allow_negative
  have hlt1 : tail < E.stations := by rw [Influence.usize_lt_iff, hE.stations]; exact ht
  have hlt2 : head < E.stations := by rw [Influence.usize_lt_iff, hE.stations]; exact hh
  rw [if_pos hlt1, if_pos hlt2]
  have hle := hE.le
  obtain ⟨i, hi, hiv⟩ := Influence.shift_one_val tail (by omega)
  obtain ⟨x, hx, hxa⟩ := Influence.index_eq_arow E.lowers head (by omega)
  obtain ⟨a, ha, hav⟩ := spec_imp_exists (Array.update_spec E.lowers head (x ||| i) (by simp; omega))
  refine ⟨{ E with lowers := a }, ?_, ?_, ?_, ?_⟩
  · simp only [bind_tc_ok, hi, hx, lift, ha, hav]
  · refine ⟨hE.stations, hE.pos, hE.le, fun t h hp => hE.boundedPos t h hp, fun t h hn => ?_⟩
    simp only [allowsNeg, lowerRow, hav, Influence.arow_set E.lowers head (x ||| i) (by omega)] at hn
    split_ifs at hn with hhead
    · rw [UScalar.val_or, Nat.testBit_lor, hxa, hiv, Influence.testBit_two_pow', Bool.or_eq_true,
        decide_eq_true_iff] at hn
      rcases hn with hn | hn
      · exact ⟨(hE.boundedNeg t head.val hn).1, by omega⟩
      · exact ⟨by omega, by omega⟩
    · exact hE.boundedNeg t h hn
  · intro t h
    simp only [allowsNeg, lowerRow, hav, Influence.arow_set E.lowers head (x ||| i) (by omega)]
    split_ifs with hhead
    · rw [UScalar.val_or, Nat.testBit_lor, hxa, hiv, Influence.testBit_two_pow', Bool.or_eq_true,
        decide_eq_true_iff]
      subst hhead
      constructor
      · rintro (hp | hp)
        · exact Or.inl hp
        · exact Or.inr ⟨hp.symm, rfl⟩
      · rintro (hp | ⟨hp, _⟩)
        · exact Or.inl hp
        · exact Or.inr hp.symm
    · constructor
      · exact Or.inl
      · rintro (hp | ⟨_, hp⟩)
        · exact hp
        · exact absurd hp hhead
  · intro t h
    rfl

theorem allow_positive_out_of_range {n : ℕ} {E : Env} (hE : WF n E) (tail head : Std.Usize)
    (h : ¬(tail.val < n ∧ head.val < n)) :
    minerva.metis.envelope.SignedEnvelope.allow_positive E tail head = ok (false, E) := by
  unfold minerva.metis.envelope.SignedEnvelope.allow_positive
  by_cases ht : tail.val < n
  · have hh : ¬head < E.stations := by rw [Influence.usize_lt_iff, hE.stations]; tauto
    have ht' : tail < E.stations := by rw [Influence.usize_lt_iff, hE.stations]; exact ht
    rw [if_pos ht', if_neg hh]
  · have ht' : ¬tail < E.stations := by rw [Influence.usize_lt_iff, hE.stations]; exact ht
    rw [if_neg ht']

theorem allow_negative_out_of_range {n : ℕ} {E : Env} (hE : WF n E) (tail head : Std.Usize)
    (h : ¬(tail.val < n ∧ head.val < n)) :
    minerva.metis.envelope.SignedEnvelope.allow_negative E tail head = ok (false, E) := by
  unfold minerva.metis.envelope.SignedEnvelope.allow_negative
  by_cases ht : tail.val < n
  · have hh : ¬head < E.stations := by rw [Influence.usize_lt_iff, hE.stations]; tauto
    have ht' : tail < E.stations := by rw [Influence.usize_lt_iff, hE.stations]; exact ht
    rw [if_pos ht', if_neg hh]
  · have ht' : ¬tail < E.stations := by rw [Influence.usize_lt_iff, hE.stations]; exact ht
    rw [if_neg ht']

/-! ## Arc queries -/

/-- The generated `positive` decides the allowed positive arc. -/
theorem positive_eq {n : ℕ} {E : Env} (hE : WF n E) (tail head : Std.Usize) :
    ∃ b : Bool, minerva.metis.envelope.SignedEnvelope.positive E tail head = ok b ∧
      (b = true ↔ allowsPos E tail.val head.val) := by
  unfold minerva.metis.envelope.SignedEnvelope.positive
  by_cases hin : tail.val < n ∧ head.val < n
  · obtain ⟨ht, hh⟩ := hin
    have hlt1 : tail < E.stations := by rw [Influence.usize_lt_iff, hE.stations]; exact ht
    have hlt2 : head < E.stations := by rw [Influence.usize_lt_iff, hE.stations]; exact hh
    rw [if_pos hlt1, if_pos hlt2]
    have hle := hE.le
    obtain ⟨x, hx, hxa⟩ := Influence.index_eq_arow E.raises head (by omega)
    obtain ⟨i, hi, hiv⟩ := Influence.shift_one_val tail (by omega)
    refine ⟨(x &&& i) != 0#u64, by simp only [bind_tc_ok, hx, hi, lift], ?_⟩
    rw [bne_iff_ne, Ne, UScalar.eq_equiv]
    simp only [allowsPos, raiseRow, ← hxa]
    have := and_pow_ne_zero_iff x i hiv
    simpa using this
  · refine ⟨false, ?_, ?_⟩
    · by_cases ht : tail.val < n
      · have hh : ¬head < E.stations := by rw [Influence.usize_lt_iff, hE.stations]; tauto
        have ht' : tail < E.stations := by rw [Influence.usize_lt_iff, hE.stations]; exact ht
        rw [if_pos ht', if_neg hh]
      · have ht' : ¬tail < E.stations := by rw [Influence.usize_lt_iff, hE.stations]; exact ht
        rw [if_neg ht']
    · simp only [Bool.false_eq_true, false_iff]
      intro hp
      exact hin (hE.boundedPos _ _ hp)

/-- The generated `negative` decides the allowed negative arc. -/
theorem negative_eq {n : ℕ} {E : Env} (hE : WF n E) (tail head : Std.Usize) :
    ∃ b : Bool, minerva.metis.envelope.SignedEnvelope.negative E tail head = ok b ∧
      (b = true ↔ allowsNeg E tail.val head.val) := by
  unfold minerva.metis.envelope.SignedEnvelope.negative
  by_cases hin : tail.val < n ∧ head.val < n
  · obtain ⟨ht, hh⟩ := hin
    have hlt1 : tail < E.stations := by rw [Influence.usize_lt_iff, hE.stations]; exact ht
    have hlt2 : head < E.stations := by rw [Influence.usize_lt_iff, hE.stations]; exact hh
    rw [if_pos hlt1, if_pos hlt2]
    have hle := hE.le
    obtain ⟨x, hx, hxa⟩ := Influence.index_eq_arow E.lowers head (by omega)
    obtain ⟨i, hi, hiv⟩ := Influence.shift_one_val tail (by omega)
    refine ⟨(x &&& i) != 0#u64, by simp only [bind_tc_ok, hx, hi, lift], ?_⟩
    rw [bne_iff_ne, Ne, UScalar.eq_equiv]
    simp only [allowsNeg, lowerRow, ← hxa]
    have := and_pow_ne_zero_iff x i hiv
    simpa using this
  · refine ⟨false, ?_, ?_⟩
    · by_cases ht : tail.val < n
      · have hh : ¬head < E.stations := by rw [Influence.usize_lt_iff, hE.stations]; tauto
        have ht' : tail < E.stations := by rw [Influence.usize_lt_iff, hE.stations]; exact ht
        rw [if_pos ht', if_neg hh]
      · have ht' : ¬tail < E.stations := by rw [Influence.usize_lt_iff, hE.stations]; exact ht
        rw [if_neg ht']
    · simp only [Bool.false_eq_true, false_iff]
      intro hp
      exact hin (hE.boundedNeg _ _ hp)

/-! ## The inhibited heads -/

theorem inhibited_body_step {n : ℕ} {E : Env} (hE : WF n E) (out : Std.U64) (head : Std.Usize)
    (hh : head.val < n) :
    ∃ out1 : Std.U64, (∀ u, out1.val.testBit u = true ↔
        out.val.testBit u = true ∨ (u = head.val ∧ ∃ t, t ≠ head.val ∧ allowsNeg E t head.val)) ∧
      ∃ head1 : Std.Usize, head1.val = head.val + 1 ∧
        minerva.metis.envelope.SignedEnvelope.inhibited_loop.body E out head = ok (cont (out1, head1)) := by
  unfold minerva.metis.envelope.SignedEnvelope.inhibited_loop.body
  have hle := hE.le
  have hlt : head < E.stations := by rw [Influence.usize_lt_iff, hE.stations]; exact hh
  rw [if_pos hlt]
  obtain ⟨x, hx, hxa⟩ := Influence.index_eq_arow E.lowers head (by omega)
  obtain ⟨i, hi, hiv⟩ := Influence.shift_one_val head (by omega)
  obtain ⟨head1, hhead1, hhead1v⟩ :=
    spec_imp_exists (Std.Usize.add_spec (x := head) (y := 1#usize) (by scalar_tac))
  have hcross : (x &&& ~~~i).val ≠ 0 ↔ ∃ t, t ≠ head.val ∧ allowsNeg E t head.val := by
    rw [and_not_pow_ne_zero_iff x i hiv]
    simp only [allowsNeg, lowerRow, ← hxa]
  by_cases hz : (x &&& ~~~i).val = 0
  · have hne := eq_zero_of_val_eq hz
    refine ⟨out, fun u => ?_, head1, by simp [hhead1v], ?_⟩
    · have : ¬∃ t, t ≠ head.val ∧ allowsNeg E t head.val := by rw [← hcross]; exact not_not.mpr hz
      constructor
      · exact Or.inl
      · rintro (h | ⟨_, h⟩)
        · exact h
        · exact absurd h this
    · simp only [bind_tc_ok, hx, hi, lift, hne, Bool.false_eq_true, ↓reduceIte, hhead1]
  · have hne := ne_zero_of_val_ne hz
    refine ⟨out ||| i, fun u => ?_, head1, by simp [hhead1v], ?_⟩
    · rw [UScalar.val_or, Nat.testBit_lor, hiv, Influence.testBit_two_pow', Bool.or_eq_true,
        decide_eq_true_iff]
      have := hcross.mp hz
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr ⟨h.symm, this⟩
      · rintro (h | ⟨h, _⟩)
        · exact Or.inl h
        · exact Or.inr h.symm
    · simp only [bind_tc_ok, hx, hi, lift, hne, ↓reduceIte, hhead1]

theorem inhibited_body_done {n : ℕ} {E : Env} (hE : WF n E) (out : Std.U64) (head : Std.Usize)
    (hh : n ≤ head.val) :
    minerva.metis.envelope.SignedEnvelope.inhibited_loop.body E out head = ok (done out) := by
  unfold minerva.metis.envelope.SignedEnvelope.inhibited_loop.body
  have hlt : ¬head < E.stations := by rw [Influence.usize_lt_iff, hE.stations]; omega
  rw [if_neg hlt]

theorem inhibited_loop_spec {n : ℕ} {E : Env} (hE : WF n E) (out : Std.U64) (head : Std.Usize)
    (hh : head.val ≤ n)
    (hinv : ∀ u, out.val.testBit u = true ↔ u < head.val ∧ ∃ t, t ≠ u ∧ allowsNeg E t u) :
    minerva.metis.envelope.SignedEnvelope.inhibited_loop E out head ⦃ m =>
      ∀ u, m.val.testBit u = true ↔ u < n ∧ ∃ t, t ≠ u ∧ allowsNeg E t u ⦄ := by
  unfold minerva.metis.envelope.SignedEnvelope.inhibited_loop
  apply loop.spec_decr_nat
    (measure := fun (state : Std.U64 × Std.Usize) => n - state.2.val)
    (inv := fun state => state.2.val ≤ n ∧ ∀ u, state.1.val.testBit u = true ↔
      u < state.2.val ∧ ∃ t, t ≠ u ∧ allowsNeg E t u)
    (post := fun m => ∀ u, m.val.testBit u = true ↔ u < n ∧ ∃ t, t ≠ u ∧ allowsNeg E t u)
    (body := fun state => minerva.metis.envelope.SignedEnvelope.inhibited_loop.body E state.1 state.2)
    (x := (out, head))
  · intro state hInv
    rcases state with ⟨out', head'⟩
    simp only at hInv
    obtain ⟨hh', hinv'⟩ := hInv
    by_cases hlt : head'.val < n
    · obtain ⟨out1, hout1, head1, hhead1, hbody⟩ := inhibited_body_step hE out' head' hlt
      rw [hbody]
      simp only [spec_ok]
      refine ⟨⟨by omega, fun u => ?_⟩, by omega⟩
      rw [hout1 u, hinv' u, hhead1]
      constructor
      · rintro (⟨hu, hw⟩ | ⟨huv, hw⟩)
        · exact ⟨by omega, hw⟩
        · rw [huv]; exact ⟨by omega, hw⟩
      · rintro ⟨hu, hw⟩
        by_cases huv : u = head'.val
        · exact Or.inr ⟨huv, huv ▸ hw⟩
        · exact Or.inl ⟨by omega, hw⟩
    · rw [inhibited_body_done hE out' head' (by omega)]
      simp only [spec_ok]
      intro u
      rw [hinv' u]
      have : head'.val = n := by omega
      rw [this]
  · exact ⟨hh, hinv⟩

/-- The generated `inhibited` sets bit `u` exactly when `u` is in range and some other station
may lower its target. -/
theorem inhibited_eq {n : ℕ} {E : Env} (hE : WF n E) :
    ∃ m : Std.U64, minerva.metis.envelope.SignedEnvelope.inhibited E = ok m ∧
      ∀ u, m.val.testBit u = true ↔ u < n ∧ ∃ t, t ≠ u ∧ allowsNeg E t u := by
  unfold minerva.metis.envelope.SignedEnvelope.inhibited
  have hloop := inhibited_loop_spec hE 0#u64 0#usize (by simp) (fun u => by simp)
  obtain ⟨m, hm, hbits⟩ := spec_imp_exists hloop
  exact ⟨m, hm, hbits⟩

/-! ## The retaining stations -/

theorem retaining_body_step {n : ℕ} {E : Env} (hE : WF n E) (out : Std.U64) (head : Std.Usize)
    (hh : head.val < n) :
    ∃ out1 : Std.U64, (∀ u, out1.val.testBit u = true ↔
        out.val.testBit u = true ∨ (u = head.val ∧ allowsPos E head.val head.val)) ∧
      ∃ head1 : Std.Usize, head1.val = head.val + 1 ∧
        minerva.metis.envelope.SignedEnvelope.retaining_loop.body E out head = ok (cont (out1, head1)) := by
  unfold minerva.metis.envelope.SignedEnvelope.retaining_loop.body
  have hle := hE.le
  have hlt : head < E.stations := by rw [Influence.usize_lt_iff, hE.stations]; exact hh
  rw [if_pos hlt]
  obtain ⟨x, hx, hxa⟩ := Influence.index_eq_arow E.raises head (by omega)
  obtain ⟨i, hi, hiv⟩ := Influence.shift_one_val head (by omega)
  obtain ⟨head1, hhead1, hhead1v⟩ :=
    spec_imp_exists (Std.Usize.add_spec (x := head) (y := 1#usize) (by scalar_tac))
  have hself : (x &&& i).val ≠ 0 ↔ allowsPos E head.val head.val := by
    rw [and_pow_ne_zero_iff x i hiv]
    simp only [allowsPos, raiseRow, ← hxa]
  by_cases hz : (x &&& i).val = 0
  · have hne := eq_zero_of_val_eq hz
    refine ⟨out, fun u => ?_, head1, by simp [hhead1v], ?_⟩
    · have : ¬allowsPos E head.val head.val := by rw [← hself]; exact not_not.mpr hz
      constructor
      · exact Or.inl
      · rintro (h | ⟨_, h⟩)
        · exact h
        · exact absurd h this
    · simp only [bind_tc_ok, hx, hi, lift, hne, Bool.false_eq_true, ↓reduceIte, hhead1]
  · have hne := ne_zero_of_val_ne hz
    refine ⟨out ||| i, fun u => ?_, head1, by simp [hhead1v], ?_⟩
    · rw [UScalar.val_or, Nat.testBit_lor, hiv, Influence.testBit_two_pow', Bool.or_eq_true,
        decide_eq_true_iff]
      have := hself.mp hz
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr ⟨h.symm, this⟩
      · rintro (h | ⟨h, _⟩)
        · exact Or.inl h
        · exact Or.inr h.symm
    · simp only [bind_tc_ok, hx, hi, lift, hne, ↓reduceIte, hhead1]

theorem retaining_body_done {n : ℕ} {E : Env} (hE : WF n E) (out : Std.U64) (head : Std.Usize)
    (hh : n ≤ head.val) :
    minerva.metis.envelope.SignedEnvelope.retaining_loop.body E out head = ok (done out) := by
  unfold minerva.metis.envelope.SignedEnvelope.retaining_loop.body
  have hlt : ¬head < E.stations := by rw [Influence.usize_lt_iff, hE.stations]; omega
  rw [if_neg hlt]

theorem retaining_loop_spec {n : ℕ} {E : Env} (hE : WF n E) (out : Std.U64) (head : Std.Usize)
    (hh : head.val ≤ n)
    (hinv : ∀ u, out.val.testBit u = true ↔ u < head.val ∧ allowsPos E u u) :
    minerva.metis.envelope.SignedEnvelope.retaining_loop E out head ⦃ m =>
      ∀ u, m.val.testBit u = true ↔ u < n ∧ allowsPos E u u ⦄ := by
  unfold minerva.metis.envelope.SignedEnvelope.retaining_loop
  apply loop.spec_decr_nat
    (measure := fun (state : Std.U64 × Std.Usize) => n - state.2.val)
    (inv := fun state => state.2.val ≤ n ∧ ∀ u, state.1.val.testBit u = true ↔
      u < state.2.val ∧ allowsPos E u u)
    (post := fun m => ∀ u, m.val.testBit u = true ↔ u < n ∧ allowsPos E u u)
    (body := fun state => minerva.metis.envelope.SignedEnvelope.retaining_loop.body E state.1 state.2)
    (x := (out, head))
  · intro state hInv
    rcases state with ⟨out', head'⟩
    simp only at hInv
    obtain ⟨hh', hinv'⟩ := hInv
    by_cases hlt : head'.val < n
    · obtain ⟨out1, hout1, head1, hhead1, hbody⟩ := retaining_body_step hE out' head' hlt
      rw [hbody]
      simp only [spec_ok]
      refine ⟨⟨by omega, fun u => ?_⟩, by omega⟩
      rw [hout1 u, hinv' u, hhead1]
      constructor
      · rintro (⟨hu, hw⟩ | ⟨huv, hw⟩)
        · exact ⟨by omega, hw⟩
        · rw [huv]; exact ⟨by omega, hw⟩
      · rintro ⟨hu, hw⟩
        by_cases huv : u = head'.val
        · exact Or.inr ⟨huv, huv ▸ hw⟩
        · exact Or.inl ⟨by omega, hw⟩
    · rw [retaining_body_done hE out' head' (by omega)]
      simp only [spec_ok]
      intro u
      rw [hinv' u]
      have : head'.val = n := by omega
      rw [this]
  · exact ⟨hh, hinv⟩

/-- The generated `retaining` sets bit `u` exactly when `u` is in range and may raise its own
target. -/
theorem retaining_eq {n : ℕ} {E : Env} (hE : WF n E) :
    ∃ m : Std.U64, minerva.metis.envelope.SignedEnvelope.retaining E = ok m ∧
      ∀ u, m.val.testBit u = true ↔ u < n ∧ allowsPos E u u := by
  unfold minerva.metis.envelope.SignedEnvelope.retaining
  have hloop := retaining_loop_spec hE 0#u64 0#usize (by simp) (fun u => by simp)
  obtain ⟨m, hm, hbits⟩ := spec_imp_exists hloop
  exact ⟨m, hm, hbits⟩

/-! ## The decision -/

/-- The generated `admits` decides safety of the denoted envelope. -/
theorem admits_eq {n : ℕ} {E : Env} (hE : WF n E) :
    ∃ b : Bool, minerva.metis.envelope.SignedEnvelope.admits E = ok b ∧
      (b = true ↔ MinervaOrder.SignedEnvelope.Safe (envelopeOf E hE)) := by
  unfold minerva.metis.envelope.SignedEnvelope.admits
  obtain ⟨m1, hm1, hb1⟩ := inhibited_eq hE
  obtain ⟨m2, hm2, hb2⟩ := retaining_eq hE
  rw [hm1, hm2]
  simp only [bind_tc_ok, lift]
  refine ⟨_, rfl, ?_⟩
  rw [safe_iff_numbers, decide_eq_true_iff, UScalar.eq_equiv, UScalar.val_and]
  constructor
  · intro hz u hu hp ⟨t, htu, hneg⟩
    have h1 : m1.val.testBit u = true := (hb1 u).mpr ⟨hu, t, htu, hneg⟩
    have h2 : m2.val.testBit u = true := (hb2 u).mpr ⟨hu, hp⟩
    have : m1.val &&& m2.val ≠ 0 := (Influence.Declared.land_ne_zero_iff _ _).mpr ⟨u, h1, h2⟩
    exact this hz
  · intro hs
    by_contra hz
    obtain ⟨u, h1, h2⟩ := (Influence.Declared.land_ne_zero_iff _ _).mp hz
    obtain ⟨hu, t, htu, hneg⟩ := (hb1 u).mp h1
    obtain ⟨_, hp⟩ := (hb2 u).mp h2
    exact hs u hu hp ⟨t, htu, hneg⟩

/-! ## The refusal -/

theorem least_bit_body_step (mask : Std.U64) (stations bit : Std.Usize) (hb : bit.val < stations.val)
    (hlt : bit.val < 64) :
    (mask.val.testBit bit.val = true ∧
        minerva.metis.envelope.SignedEnvelope.least_bit_loop.body mask stations bit = ok (done bit)) ∨
      (mask.val.testBit bit.val = false ∧ ∃ bit1 : Std.Usize, bit1.val = bit.val + 1 ∧
        minerva.metis.envelope.SignedEnvelope.least_bit_loop.body mask stations bit = ok (cont bit1)) := by
  unfold minerva.metis.envelope.SignedEnvelope.least_bit_loop.body
  have hlt' : bit < stations := by rw [Influence.usize_lt_iff]; exact hb
  rw [if_pos hlt']
  obtain ⟨i, hi, hiv⟩ := Influence.shift_one_val bit hlt
  by_cases hset : mask.val.testBit bit.val = true
  · left
    refine ⟨hset, ?_⟩
    have hne := ne_zero_of_val_ne ((and_pow_ne_zero_iff mask i hiv).mpr hset)
    simp only [bind_tc_ok, hi, lift, hne, ↓reduceIte]
  · right
    refine ⟨by simpa using hset, ?_⟩
    obtain ⟨bit1, hbit1, hbit1v⟩ :=
      spec_imp_exists (Std.Usize.add_spec (x := bit) (y := 1#usize) (by scalar_tac))
    have hz : (mask &&& i).val = 0 := by
      by_contra hnz
      exact hset ((and_pow_ne_zero_iff mask i hiv).mp hnz)
    have hne := eq_zero_of_val_eq hz
    refine ⟨bit1, by simp [hbit1v], ?_⟩
    simp only [bind_tc_ok, hi, lift, hne, Bool.false_eq_true, ↓reduceIte, hbit1]

theorem least_bit_body_done (mask : Std.U64) (stations bit : Std.Usize) (hb : stations.val ≤ bit.val) :
    minerva.metis.envelope.SignedEnvelope.least_bit_loop.body mask stations bit = ok (done stations) := by
  unfold minerva.metis.envelope.SignedEnvelope.least_bit_loop.body
  have hlt : ¬bit < stations := by rw [Influence.usize_lt_iff]; omega
  rw [if_neg hlt]

/-- The least-bit loop returns the least set bit below the count, or the count. -/
theorem least_bit_loop_spec {n : ℕ} (mask : Std.U64) (stations : Std.Usize) (hs : stations.val = n)
    (hle : n ≤ 64) (bit : Std.Usize) (hb : bit.val ≤ n)
    (hbelow : ∀ w, w < bit.val → mask.val.testBit w = false) :
    minerva.metis.envelope.SignedEnvelope.least_bit_loop mask stations bit ⦃ r =>
      (r.val < n → mask.val.testBit r.val = true) ∧ (∀ w, w < r.val → mask.val.testBit w = false) ∧
        r.val ≤ n ⦄ := by
  unfold minerva.metis.envelope.SignedEnvelope.least_bit_loop
  apply loop.spec_decr_nat
    (measure := fun (bit : Std.Usize) => n - bit.val)
    (inv := fun bit => bit.val ≤ n ∧ ∀ w, w < bit.val → mask.val.testBit w = false)
    (post := fun r => (r.val < n → mask.val.testBit r.val = true) ∧
      (∀ w, w < r.val → mask.val.testBit w = false) ∧ r.val ≤ n)
    (body := fun bit => minerva.metis.envelope.SignedEnvelope.least_bit_loop.body mask stations bit)
    (x := bit)
  · intro bit' hInv
    obtain ⟨hb', hbelow'⟩ := hInv
    by_cases hlt : bit'.val < n
    · rcases least_bit_body_step mask stations bit' (by omega) (by omega) with
        ⟨hset, hbody⟩ | ⟨hclear, bit1, hbit1, hbody⟩
      · rw [hbody]
        simp only [spec_ok]
        exact ⟨fun _ => hset, hbelow', by omega⟩
      · rw [hbody]
        simp only [spec_ok]
        refine ⟨⟨by omega, fun w hw => ?_⟩, by omega⟩
        by_cases hwb : w = bit'.val
        · rw [hwb]; exact hclear
        · exact hbelow' w (by omega)
    · rw [least_bit_body_done mask stations bit' (by omega)]
      simp only [spec_ok]
      exact ⟨fun h => absurd h (by omega), fun w hw => hbelow' w (by omega), by omega⟩
  · exact ⟨hb, hbelow⟩

theorem least_bit_eq {n : ℕ} (mask : Std.U64) (stations : Std.Usize) (hs : stations.val = n)
    (hle : n ≤ 64) :
    ∃ r : Std.Usize, minerva.metis.envelope.SignedEnvelope.least_bit mask stations = ok r ∧
      (r.val < n → mask.val.testBit r.val = true) ∧ (∀ w, w < r.val → mask.val.testBit w = false) ∧
        r.val ≤ n := by
  unfold minerva.metis.envelope.SignedEnvelope.least_bit
  have hloop := least_bit_loop_spec mask stations hs hle 0#usize (by simp) (fun w hw => by simp at hw)
  obtain ⟨r, hr, hpost⟩ := spec_imp_exists hloop
  exact ⟨r, hr, hpost⟩

/-- An offending head: retaining and inhibited. -/
def Offending (E : Env) (u : ℕ) : Prop := allowsPos E u u ∧ ∃ t, t ≠ u ∧ allowsNeg E t u

/-- What a refusal record proves: a negative cross arc into a retaining head, in range. -/
def Names {n : ℕ} (E : Env) (R : Ref) : Prop :=
  R.tail.val ≠ R.head.val ∧ R.tail.val < n ∧ R.head.val < n ∧
    allowsNeg E R.tail.val R.head.val ∧ allowsPos E R.head.val R.head.val

theorem refusal_body_step {n : ℕ} {E : Env} (hE : WF n E) (head : Std.Usize) (hh : head.val < n) :
    (¬Offending E head.val ∧ ∃ head1 : Std.Usize, head1.val = head.val + 1 ∧
        minerva.metis.envelope.SignedEnvelope.refusal_loop.body E head = ok (cont head1)) ∨
      (Offending E head.val ∧ ∃ R : Ref, Names (n := n) E R ∧
        minerva.metis.envelope.SignedEnvelope.refusal_loop.body E head = ok (done (some R))) := by
  unfold minerva.metis.envelope.SignedEnvelope.refusal_loop.body
  have hle := hE.le
  have hlt : head < E.stations := by rw [Influence.usize_lt_iff, hE.stations]; exact hh
  rw [if_pos hlt]
  obtain ⟨x, hx, hxa⟩ := Influence.index_eq_arow E.lowers head (by omega)
  obtain ⟨i, hi, hiv⟩ := Influence.shift_one_val head (by omega)
  obtain ⟨y, hy, hya⟩ := Influence.index_eq_arow E.raises head (by omega)
  obtain ⟨head1, hhead1, hhead1v⟩ :=
    spec_imp_exists (Std.Usize.add_spec (x := head) (y := 1#usize) (by scalar_tac))
  have hcross : (x &&& ~~~i).val ≠ 0 ↔ ∃ t, t ≠ head.val ∧ allowsNeg E t head.val := by
    rw [and_not_pow_ne_zero_iff x i hiv]
    simp only [allowsNeg, lowerRow, ← hxa]
  have hself : (y &&& i).val ≠ 0 ↔ allowsPos E head.val head.val := by
    rw [and_pow_ne_zero_iff y i hiv]
    simp only [allowsPos, raiseRow, ← hya]
  by_cases hp : allowsPos E head.val head.val
  · have hne1 := ne_zero_of_val_ne (hself.mpr hp)
    by_cases hc : ∃ t, t ≠ head.val ∧ allowsNeg E t head.val
    · right
      have hne2 := ne_zero_of_val_ne (hcross.mpr hc)
      obtain ⟨r, hr, hrset, hrbelow, hrle⟩ :=
        least_bit_eq (n := n) (x &&& ~~~i) E.stations hE.stations hle
      have hrlt : r.val < n := by
        by_contra hge
        have hzero : (x &&& ~~~i).val = 0 := by
          apply Nat.eq_of_testBit_eq
          intro w
          rw [Nat.zero_testBit]
          by_cases hw : w < r.val
          · exact hrbelow w hw
          · by_contra hset'
            have hset : (x &&& ~~~i).val.testBit w = true := by simpa using hset'
            rw [UScalar.val_and, Nat.testBit_land, Bool.and_eq_true, hxa] at hset
            have hw' : allowsNeg E w head.val := hset.1
            have := (hE.boundedNeg w head.val hw').1
            omega
        exact (hcross.mpr hc) hzero
      have hrbit := hrset hrlt
      have hrneg : r.val ≠ head.val ∧ allowsNeg E r.val head.val := by
        rw [UScalar.val_and, Nat.testBit_land, Bool.and_eq_true, testBit_not, hiv,
          Influence.testBit_two_pow', hxa] at hrbit
        obtain ⟨h1, h2⟩ := hrbit
        refine ⟨?_, h1⟩
        intro heq
        rw [heq] at h2
        simp at h2
      refine ⟨⟨hp, hc⟩, { tail := r, head := head }, ⟨hrneg.1, hrlt, hh, hrneg.2, hp⟩, ?_⟩
      simp only [bind_tc_ok, hx, hi, lift, hy, hne1, ↓reduceIte, hne2, hr]
    · left
      have hz : (x &&& ~~~i).val = 0 := by
        by_contra hnz
        exact hc (hcross.mp hnz)
      have hne2 := eq_zero_of_val_eq hz
      refine ⟨fun ⟨_, h⟩ => hc h, head1, by simp [hhead1v], ?_⟩
      simp only [bind_tc_ok, hx, hi, lift, hy, hne1, ↓reduceIte, hne2, Bool.false_eq_true, hhead1]
  · left
    have hz : (y &&& i).val = 0 := by
      by_contra hnz
      exact hp (hself.mp hnz)
    have hne1 := eq_zero_of_val_eq hz
    refine ⟨fun ⟨h, _⟩ => hp h, head1, by simp [hhead1v], ?_⟩
    simp only [bind_tc_ok, hx, hi, lift, hy, hne1, Bool.false_eq_true, ↓reduceIte, hhead1]

theorem refusal_body_done {n : ℕ} {E : Env} (hE : WF n E) (head : Std.Usize) (hh : n ≤ head.val) :
    minerva.metis.envelope.SignedEnvelope.refusal_loop.body E head = ok (done none) := by
  unfold minerva.metis.envelope.SignedEnvelope.refusal_loop.body
  have hlt : ¬head < E.stations := by rw [Influence.usize_lt_iff, hE.stations]; omega
  rw [if_neg hlt]

theorem refusal_loop_spec {n : ℕ} {E : Env} (hE : WF n E) (head : Std.Usize) (hh : head.val ≤ n)
    (hbelow : ∀ u, u < head.val → ¬Offending E u) :
    minerva.metis.envelope.SignedEnvelope.refusal_loop E head ⦃ r =>
      (r = none → ∀ u, u < n → ¬Offending E u) ∧ ∀ R, r = some R → Names (n := n) E R ⦄ := by
  unfold minerva.metis.envelope.SignedEnvelope.refusal_loop
  apply loop.spec_decr_nat
    (measure := fun (head : Std.Usize) => n - head.val)
    (inv := fun head => head.val ≤ n ∧ ∀ u, u < head.val → ¬Offending E u)
    (post := fun r => (r = none → ∀ u, u < n → ¬Offending E u) ∧ ∀ R, r = some R → Names (n := n) E R)
    (body := fun head => minerva.metis.envelope.SignedEnvelope.refusal_loop.body E head)
    (x := head)
  · intro head' hInv
    obtain ⟨hh', hbelow'⟩ := hInv
    by_cases hlt : head'.val < n
    · rcases refusal_body_step hE head' hlt with
        ⟨hno, head1, hhead1, hbody⟩ | ⟨_, R, hR, hbody⟩
      · rw [hbody]
        simp only [spec_ok]
        refine ⟨⟨by omega, fun u hu => ?_⟩, by omega⟩
        by_cases huh : u = head'.val
        · rw [huh]; exact hno
        · exact hbelow' u (by omega)
      · rw [hbody]
        simp only [spec_ok]
        exact ⟨fun h => absurd h (by simp), fun R' hR' => by cases Option.some.inj hR'; exact hR⟩
    · rw [refusal_body_done hE head' (by omega)]
      simp only [spec_ok]
      exact ⟨fun _ u hu => hbelow' u (by omega), fun R h => absurd h (by simp)⟩
  · exact ⟨hh, hbelow⟩

/-- The generated `refusal` answers `none` exactly when the denoted envelope is safe, and
otherwise names a negative cross arc into a retaining head. -/
theorem refusal_eq {n : ℕ} {E : Env} (hE : WF n E) :
    ∃ r : Option Ref, minerva.metis.envelope.SignedEnvelope.refusal E = ok r ∧
      (r = none ↔ MinervaOrder.SignedEnvelope.Safe (envelopeOf E hE)) ∧
      ∀ R, r = some R → Names (n := n) E R := by
  unfold minerva.metis.envelope.SignedEnvelope.refusal
  have hloop := refusal_loop_spec hE 0#usize (by simp) (fun u hu => by simp at hu)
  obtain ⟨r, hr, hnone, hsome⟩ := spec_imp_exists hloop
  refine ⟨r, hr, ?_, hsome⟩
  rw [safe_iff_numbers]
  constructor
  · intro h u hu hp hc
    exact hnone h u hu ⟨hp, hc⟩
  · intro hs
    cases r with
    | none => rfl
    | some R =>
      obtain ⟨hne, ht, hh, hneg, hpos⟩ := hsome R rfl
      exact absurd ⟨R.tail.val, hne, hneg⟩ (hs R.head.val hh hpos)

/-! ## The union -/

theorem union_body_step {n : ℕ} (i : Std.Usize) (hi : i.val = n) (hle : n ≤ 64)
    (a a1 a2 a3 raises lowers : Array Std.U64 64#usize) (head : Std.Usize) (hh : head.val < n) :
    ∃ r l : Std.U64, r.val = (Influence.arow a head.val).val ||| (Influence.arow a2 head.val).val ∧
      l.val = (Influence.arow a1 head.val).val ||| (Influence.arow a3 head.val).val ∧
      ∃ head1 : Std.Usize, head1.val = head.val + 1 ∧
        minerva.metis.envelope.SignedEnvelope.union_loop.body i a a1 a2 a3 raises lowers head =
          ok (cont (raises.set head r, lowers.set head l, head1)) := by
  unfold minerva.metis.envelope.SignedEnvelope.union_loop.body
  have hlt : head < i := by rw [Influence.usize_lt_iff]; omega
  rw [if_pos hlt]
  obtain ⟨x, hx, hxa⟩ := Influence.index_eq_arow a head (by omega)
  obtain ⟨y, hy, hya⟩ := Influence.index_eq_arow a2 head (by omega)
  obtain ⟨u, hu, hua⟩ := spec_imp_exists (Array.update_spec raises head (x ||| y) (by simp; omega))
  obtain ⟨x1, hx1, hx1a⟩ := Influence.index_eq_arow a1 head (by omega)
  obtain ⟨y1, hy1, hy1a⟩ := Influence.index_eq_arow a3 head (by omega)
  obtain ⟨u1, hu1, hu1a⟩ := spec_imp_exists (Array.update_spec lowers head (x1 ||| y1) (by simp; omega))
  obtain ⟨head1, hhead1, hhead1v⟩ :=
    spec_imp_exists (Std.Usize.add_spec (x := head) (y := 1#usize) (by scalar_tac))
  refine ⟨x ||| y, x1 ||| y1, by rw [UScalar.val_or, hxa, hya], by rw [UScalar.val_or, hx1a, hy1a],
    head1, by simp [hhead1v], ?_⟩
  simp only [bind_tc_ok, hx, hy, lift, hu, hua, hx1, hy1, hu1, hu1a, hhead1]

theorem union_body_done (i : Std.Usize) (a a1 a2 a3 raises lowers : Array Std.U64 64#usize)
    (head : Std.Usize) (hh : i.val ≤ head.val) :
    minerva.metis.envelope.SignedEnvelope.union_loop.body i a a1 a2 a3 raises lowers head =
      ok (done (raises, lowers)) := by
  unfold minerva.metis.envelope.SignedEnvelope.union_loop.body
  have hlt : ¬head < i := by rw [Influence.usize_lt_iff]; omega
  rw [if_neg hlt]

theorem union_loop_spec {n : ℕ} (i : Std.Usize) (hi : i.val = n) (hle : n ≤ 64)
    (a a1 a2 a3 raises lowers : Array Std.U64 64#usize) (head : Std.Usize) (hh : head.val ≤ n)
    (hbelow : ∀ w, w < head.val →
      (Influence.arow raises w).val = (Influence.arow a w).val ||| (Influence.arow a2 w).val ∧
      (Influence.arow lowers w).val = (Influence.arow a1 w).val ||| (Influence.arow a3 w).val)
    (habove : ∀ w, head.val ≤ w → Influence.arow raises w = 0#u64 ∧ Influence.arow lowers w = 0#u64) :
    minerva.metis.envelope.SignedEnvelope.union_loop i a a1 a2 a3 raises lowers head ⦃ out =>
      (∀ w, w < n →
        (Influence.arow out.1 w).val = (Influence.arow a w).val ||| (Influence.arow a2 w).val ∧
        (Influence.arow out.2 w).val = (Influence.arow a1 w).val ||| (Influence.arow a3 w).val) ∧
      ∀ w, n ≤ w → Influence.arow out.1 w = 0#u64 ∧ Influence.arow out.2 w = 0#u64 ⦄ := by
  unfold minerva.metis.envelope.SignedEnvelope.union_loop
  apply loop.spec_decr_nat
    (measure := fun (state : Array Std.U64 64#usize × Array Std.U64 64#usize × Std.Usize) =>
      n - state.2.2.val)
    (inv := fun state => state.2.2.val ≤ n ∧
      (∀ w, w < state.2.2.val →
        (Influence.arow state.1 w).val = (Influence.arow a w).val ||| (Influence.arow a2 w).val ∧
        (Influence.arow state.2.1 w).val = (Influence.arow a1 w).val ||| (Influence.arow a3 w).val) ∧
      ∀ w, state.2.2.val ≤ w → Influence.arow state.1 w = 0#u64 ∧ Influence.arow state.2.1 w = 0#u64)
    (post := fun out => (∀ w, w < n →
        (Influence.arow out.1 w).val = (Influence.arow a w).val ||| (Influence.arow a2 w).val ∧
        (Influence.arow out.2 w).val = (Influence.arow a1 w).val ||| (Influence.arow a3 w).val) ∧
      ∀ w, n ≤ w → Influence.arow out.1 w = 0#u64 ∧ Influence.arow out.2 w = 0#u64)
    (body := fun state => minerva.metis.envelope.SignedEnvelope.union_loop.body i a a1 a2 a3
      state.1 state.2.1 state.2.2)
    (x := (raises, lowers, head))
  · intro state hInv
    rcases state with ⟨raises', lowers', head'⟩
    simp only at hInv
    obtain ⟨hh', hbelow', habove'⟩ := hInv
    by_cases hlt : head'.val < n
    · obtain ⟨r, l, hr, hl, head1, hhead1, hbody⟩ :=
        union_body_step i hi hle a a1 a2 a3 raises' lowers' head' hlt
      rw [hbody]
      simp only [spec_ok]
      refine ⟨⟨by omega, fun w hw => ?_, fun w hw => ?_⟩, by omega⟩
      · rw [Influence.arow_set _ _ _ (by omega), Influence.arow_set _ _ _ (by omega)]
        by_cases hwh : w = head'.val
        · rw [if_pos hwh, if_pos hwh, hwh]; exact ⟨hr, hl⟩
        · rw [if_neg hwh, if_neg hwh]; exact hbelow' w (by omega)
      · rw [Influence.arow_set _ _ _ (by omega), Influence.arow_set _ _ _ (by omega),
          if_neg (by omega), if_neg (by omega)]
        exact habove' w (by omega)
    · rw [union_body_done i a a1 a2 a3 raises' lowers' head' (by omega)]
      simp only [spec_ok]
      have : head'.val = n := by omega
      exact ⟨fun w hw => hbelow' w (by omega), fun w hw => habove' w (by omega)⟩
  · exact ⟨hh, hbelow, habove⟩

/-- The generated `union` denotes the union of two well-formed envelopes over one count. -/
theorem union_eq {n : ℕ} {E F : Env} (hE : WF n E) (hF : WF n F) :
    ∃ U : Env, minerva.metis.envelope.SignedEnvelope.union E F = ok (some U) ∧ WF n U ∧
      (∀ t h, allowsPos U t h ↔ allowsPos E t h ∨ allowsPos F t h) ∧
      ∀ t h, allowsNeg U t h ↔ allowsNeg E t h ∨ allowsNeg F t h := by
  unfold minerva.metis.envelope.SignedEnvelope.union
  have hsame : (E.stations != F.stations) = false := by
    simp only [bne_eq_false_iff_eq, UScalar.eq_equiv, hE.stations, hF.stations]
  rw [hsame]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hzero : ∀ w, Influence.arow (Array.repeat 64#usize 0#u64) w = 0#u64 := by
    intro w; rw [Influence.arow_repeat]; split_ifs <;> rfl
  have hloop := union_loop_spec E.stations hE.stations hE.le E.raises E.lowers F.raises F.lowers
    (Array.repeat 64#usize 0#u64) (Array.repeat 64#usize 0#u64) 0#usize (by simp)
    (fun w hw => by simp at hw) (fun w _ => ⟨hzero w, hzero w⟩)
  obtain ⟨out, hout, hbelow, habove⟩ := spec_imp_exists hloop
  rcases out with ⟨raises1, lowers1⟩
  simp only at hbelow habove
  have keyPos : ∀ t h, allowsPos { E with raises := raises1, lowers := lowers1 } t h ↔
      allowsPos E t h ∨ allowsPos F t h := by
    intro t h
    simp only [allowsPos, raiseRow]
    by_cases hh : h < n
    · rw [(hbelow h hh).1, Nat.testBit_lor, Bool.or_eq_true]
    · rw [(habove h (by omega)).1]
      constructor
      · intro hz; simp at hz
      · rintro (hp | hp)
        · exact absurd (hE.boundedPos t h hp).2 hh
        · exact absurd (hF.boundedPos t h hp).2 hh
  have keyNeg : ∀ t h, allowsNeg { E with raises := raises1, lowers := lowers1 } t h ↔
      allowsNeg E t h ∨ allowsNeg F t h := by
    intro t h
    simp only [allowsNeg, lowerRow]
    by_cases hh : h < n
    · rw [(hbelow h hh).2, Nat.testBit_lor, Bool.or_eq_true]
    · rw [(habove h (by omega)).2]
      constructor
      · intro hz; simp at hz
      · rintro (hp | hp)
        · exact absurd (hE.boundedNeg t h hp).2 hh
        · exact absurd (hF.boundedNeg t h hp).2 hh
  refine ⟨{ E with raises := raises1, lowers := lowers1 }, by simp only [bind_tc_ok, hout]; rfl, ?_, keyPos, keyNeg⟩
  refine ⟨hE.stations, hE.pos, hE.le, fun t h hp => ?_, fun t h hn => ?_⟩
  · rcases (keyPos t h).mp hp with hp | hp
    · exact hE.boundedPos t h hp
    · exact hF.boundedPos t h hp
  · rcases (keyNeg t h).mp hn with hn | hn
    · exact hE.boundedNeg t h hn
    · exact hF.boundedNeg t h hn

/-- The generated `union` refuses two envelopes over different counts. -/
theorem union_ne {E F : Env} (h : E.stations.val ≠ F.stations.val) :
    minerva.metis.envelope.SignedEnvelope.union E F = ok none := by
  unfold minerva.metis.envelope.SignedEnvelope.union
  have hne : (E.stations != F.stations) = true := by
    rw [bne_iff_ne, Ne, UScalar.eq_equiv]; exact h
  rw [hne]
  rfl

/-! ## Monotonicity -/

theorem is_monotone_body_step {n : ℕ} {E : Env} (hE : WF n E) (head : Std.Usize) (hh : head.val < n) :
    (lowerRow E head.val ≠ 0#u64 ∧
        minerva.metis.envelope.SignedEnvelope.is_monotone_loop.body E head = ok (done false)) ∨
      (lowerRow E head.val = 0#u64 ∧ ∃ head1 : Std.Usize, head1.val = head.val + 1 ∧
        minerva.metis.envelope.SignedEnvelope.is_monotone_loop.body E head = ok (cont head1)) := by
  unfold minerva.metis.envelope.SignedEnvelope.is_monotone_loop.body
  have hle := hE.le
  have hlt : head < E.stations := by rw [Influence.usize_lt_iff, hE.stations]; exact hh
  rw [if_pos hlt]
  obtain ⟨x, hx, hxa⟩ := Influence.index_eq_arow E.lowers head (by omega)
  by_cases hz : lowerRow E head.val = 0#u64
  · right
    obtain ⟨head1, hhead1, hhead1v⟩ :=
      spec_imp_exists (Std.Usize.add_spec (x := head) (y := 1#usize) (by scalar_tac))
    refine ⟨hz, head1, by simp [hhead1v], ?_⟩
    have hne : (x != 0#u64) = false := by
      simp only [bne_eq_false_iff_eq, hxa]; exact hz
    simp only [bind_tc_ok, hx, hne, Bool.false_eq_true, ↓reduceIte, hhead1]
  · left
    refine ⟨hz, ?_⟩
    have hne : (x != 0#u64) = true := by rw [bne_iff_ne, hxa]; exact hz
    simp only [bind_tc_ok, hx, hne, ↓reduceIte]

theorem is_monotone_body_done {n : ℕ} {E : Env} (hE : WF n E) (head : Std.Usize) (hh : n ≤ head.val) :
    minerva.metis.envelope.SignedEnvelope.is_monotone_loop.body E head = ok (done true) := by
  unfold minerva.metis.envelope.SignedEnvelope.is_monotone_loop.body
  have hlt : ¬head < E.stations := by rw [Influence.usize_lt_iff, hE.stations]; omega
  rw [if_neg hlt]

theorem is_monotone_loop_spec {n : ℕ} {E : Env} (hE : WF n E) (head : Std.Usize) (hh : head.val ≤ n)
    (hbelow : ∀ w, w < head.val → lowerRow E w = 0#u64) :
    minerva.metis.envelope.SignedEnvelope.is_monotone_loop E head ⦃ b =>
      b = true ↔ ∀ w, w < n → lowerRow E w = 0#u64 ⦄ := by
  unfold minerva.metis.envelope.SignedEnvelope.is_monotone_loop
  apply loop.spec_decr_nat
    (measure := fun (head : Std.Usize) => n - head.val)
    (inv := fun head => head.val ≤ n ∧ ∀ w, w < head.val → lowerRow E w = 0#u64)
    (post := fun b => b = true ↔ ∀ w, w < n → lowerRow E w = 0#u64)
    (body := fun head => minerva.metis.envelope.SignedEnvelope.is_monotone_loop.body E head)
    (x := head)
  · intro head' hInv
    obtain ⟨hh', hbelow'⟩ := hInv
    by_cases hlt : head'.val < n
    · rcases is_monotone_body_step hE head' hlt with ⟨hne, hbody⟩ | ⟨heq, head1, hhead1, hbody⟩
      · rw [hbody]
        simp only [spec_ok, Bool.false_eq_true, false_iff, not_forall]
        exact ⟨head'.val, hlt, hne⟩
      · rw [hbody]
        simp only [spec_ok]
        refine ⟨⟨by omega, fun w hw => ?_⟩, by omega⟩
        by_cases hwh : w = head'.val
        · rw [hwh]; exact heq
        · exact hbelow' w (by omega)
    · rw [is_monotone_body_done hE head' (by omega)]
      simp only [spec_ok, true_iff]
      exact fun w hw => hbelow' w (by omega)
  · exact ⟨hh, hbelow⟩

/-- The generated `is_monotone` decides the absence of negative arcs. -/
theorem is_monotone_eq {n : ℕ} {E : Env} (hE : WF n E) :
    ∃ b : Bool, minerva.metis.envelope.SignedEnvelope.is_monotone E = ok b ∧
      (b = true ↔ ∀ t h, ¬allowsNeg E t h) := by
  unfold minerva.metis.envelope.SignedEnvelope.is_monotone
  have hloop := is_monotone_loop_spec hE 0#usize (by simp) (fun w hw => by simp at hw)
  obtain ⟨b, hb, hbiff⟩ := spec_imp_exists hloop
  refine ⟨b, hb, ?_⟩
  rw [hbiff]
  constructor
  · intro hall t h hn
    have hh : h < n := (hE.boundedNeg t h hn).2
    have := hall h hh
    simp only [allowsNeg] at hn
    rw [this] at hn
    simp at hn
  · intro hnone w _
    rw [UScalar.eq_equiv]
    have h0 : (0#u64 : Std.U64).val = 0 := by simp
    rw [h0]
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.zero_testBit]
    by_contra hset
    have : allowsNeg E t w := by
      simp only [allowsNeg]
      cases h : (lowerRow E w).val.testBit t
      · exact absurd h hset
      · rfl
    exact hnone t w this

/-! ## Axiom footprints -/

/-- info: 'Envelope.envelopeOf_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.envelopeOf_pos

/-- info: 'Envelope.envelopeOf_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.envelopeOf_neg

/-- info: 'Envelope.safe_iff_numbers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.safe_iff_numbers

/-- info: 'Envelope.raiseRow_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.raiseRow_eq

/-- info: 'Envelope.lowerRow_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.lowerRow_eq

/-- info: 'Envelope.mask_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.mask_eq

/-- info: 'Envelope.testBit_not' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.testBit_not

/-- info: 'Envelope.testBit_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.testBit_lt

/-- info: 'Envelope.and_not_pow_ne_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.and_not_pow_ne_zero_iff

/-- info: 'Envelope.and_pow_ne_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.and_pow_ne_zero_iff

/-- info: 'Envelope.ne_zero_of_val_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.ne_zero_of_val_ne

/-- info: 'Envelope.eq_zero_of_val_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.eq_zero_of_val_eq

/-- info: 'Envelope.empty_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.empty_eq

/-- info: 'Envelope.allow_positive_in_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.allow_positive_in_range

/-- info: 'Envelope.allow_negative_in_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.allow_negative_in_range

/-- info: 'Envelope.allow_positive_out_of_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.allow_positive_out_of_range

/-- info: 'Envelope.allow_negative_out_of_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.allow_negative_out_of_range

/-- info: 'Envelope.positive_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.positive_eq

/-- info: 'Envelope.negative_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.negative_eq

/-- info: 'Envelope.inhibited_body_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.inhibited_body_step

/-- info: 'Envelope.inhibited_body_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.inhibited_body_done

/-- info: 'Envelope.inhibited_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.inhibited_loop_spec

/-- info: 'Envelope.inhibited_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.inhibited_eq

/-- info: 'Envelope.retaining_body_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.retaining_body_step

/-- info: 'Envelope.retaining_body_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.retaining_body_done

/-- info: 'Envelope.retaining_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.retaining_loop_spec

/-- info: 'Envelope.retaining_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.retaining_eq

/-- info: 'Envelope.admits_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.admits_eq

/-- info: 'Envelope.least_bit_body_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.least_bit_body_step

/-- info: 'Envelope.least_bit_body_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.least_bit_body_done

/-- info: 'Envelope.least_bit_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.least_bit_loop_spec

/-- info: 'Envelope.least_bit_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.least_bit_eq

/-- info: 'Envelope.refusal_body_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.refusal_body_step

/-- info: 'Envelope.refusal_body_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.refusal_body_done

/-- info: 'Envelope.refusal_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.refusal_loop_spec

/-- info: 'Envelope.refusal_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.refusal_eq

/-- info: 'Envelope.union_body_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.union_body_step

/-- info: 'Envelope.union_body_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.union_body_done

/-- info: 'Envelope.union_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.union_loop_spec

/-- info: 'Envelope.union_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.union_eq

/-- info: 'Envelope.union_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.union_ne

/-- info: 'Envelope.is_monotone_body_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.is_monotone_body_step

/-- info: 'Envelope.is_monotone_body_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.is_monotone_body_done

/-- info: 'Envelope.is_monotone_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.is_monotone_loop_spec

/-- info: 'Envelope.is_monotone_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.is_monotone_eq

end Envelope
