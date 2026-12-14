/- Kernel-checked bit layout of the generated 128-bit stamp packer.

   `packWord` is the closed form of the shipped `Kairos::new` word:
   physical in bits 64..127, logical in bits 48..63, kairotic in bits
   32..47, station in bits 0..31. `new_eq_packWord` proves the generated
   packer total with exactly this value. `packWord_inj` and `new_inj`
   prove the word determines all four fields. Injectivity in the physical
   component is the fact that makes the mint bridge's packing conjunct
   contentful and a reading-quantified mint capability inconsistent; the
   consumers are in `Producer/Calculus.lean`. -/
import Hlc.Funs

open Aeneas Aeneas.Std Result ControlFlow Error
open minerva

namespace Hlc.StampWord

/-- The stamp word layout at the bit level. -/
def packBits (physical : BitVec 64) (logical kairotic : BitVec 16)
    (station : BitVec 32) : BitVec 128 :=
  (physical.setWidth 128 <<< 64) ||| (logical.setWidth 128 <<< 48) |||
    (kairotic.setWidth 128 <<< 32) ||| station.setWidth 128

/-- The closed-form 128-bit stamp word. -/
def packWord (physical : Std.U64) (logical : Std.U16) (kairotic : Std.U16)
    (station : Std.U32) : Std.U128 :=
  ⟨packBits physical.bv logical.bv kairotic.bv station.bv⟩

private theorem shl_i32 (x : Std.U128) (s : Std.I32) (h0 : s.val ≥ 0)
    (h1 : s.toNat < 128) : x <<< s = ok ⟨x.bv <<< s.toNat⟩ := by
  simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_IScalar, h0, ↓reduceIte,
    UScalar.shiftLeft, show UScalarTy.U128.numBits = 128 from rfl, h1]

private theorem or_mk (a b : BitVec 128) :
    (⟨a⟩ ||| ⟨b⟩ : Std.U128) = ⟨a ||| b⟩ := rfl

/-- The generated packer is total, with the closed-form word as its value.
This is also the image fact for the mint observable: every target tuple is
packed by some stamp word. -/
theorem new_eq_packWord (physical : Std.U64) (logical : Std.U16)
    (station : Std.U32) (kairotic : Std.U16) :
    minerva.kairos.stamp.Kairos.new
      minerva.U16.Insts.MinervaKairosStampToU16
      physical logical station kairotic =
      ok (packWord physical logical kairotic station) := by
  simp [minerva.kairos.stamp.Kairos.new,
    minerva.U16.Insts.MinervaKairosStampToU16.to_u16,
    core.convert.num.FromU128U64.from,
    core.convert.num.FromU128U16.from,
    core.convert.num.FromU128U32.from,
    shl_i32 _ 64#i32 (by decide) (by decide),
    shl_i32 _ 48#i32 (by decide) (by decide),
    shl_i32 _ 32#i32 (by decide) (by decide),
    or_mk, lift, packWord, packBits]

private theorem packBits_reading (physical : BitVec 64)
    (logical kairotic : BitVec 16) (station : BitVec 32) :
    ((packBits physical logical kairotic station) >>> 64).setWidth 64 =
      physical := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hl : logical.getLsbD (64 + i - 48) = false :=
    BitVec.getLsbD_of_ge _ _ (by omega)
  have hk : kairotic.getLsbD (64 + i - 32) = false :=
    BitVec.getLsbD_of_ge _ _ (by omega)
  have hs : station.getLsbD (64 + i) = false :=
    BitVec.getLsbD_of_ge _ _ (by omega)
  simp only [packBits, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hl, hk, hs,
    show 64 + i - 64 = i from by omega]
  simp [hi, show 64 + i < 128 from by omega, show ¬ 64 + i < 64 from by omega,
    show ¬ 64 + i < 48 from by omega, show ¬ 64 + i < 32 from by omega]
  exact fun _ => by omega

private theorem packBits_logical (physical : BitVec 64)
    (logical kairotic : BitVec 16) (station : BitVec 32) :
    ((packBits physical logical kairotic station) >>> 48).setWidth 16 =
      logical := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hk : kairotic.getLsbD (48 + i - 32) = false :=
    BitVec.getLsbD_of_ge _ _ (by omega)
  have hs : station.getLsbD (48 + i) = false :=
    BitVec.getLsbD_of_ge _ _ (by omega)
  simp only [packBits, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hk, hs,
    show 48 + i - 48 = i from by omega]
  simp [hi, show 48 + i < 128 from by omega, show 48 + i < 64 from by omega,
    show ¬ 48 + i < 48 from by omega, show ¬ 48 + i < 32 from by omega]
  exact fun _ => by omega

private theorem packBits_kairotic (physical : BitVec 64)
    (logical kairotic : BitVec 16) (station : BitVec 32) :
    ((packBits physical logical kairotic station) >>> 32).setWidth 16 =
      kairotic := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hs : station.getLsbD (32 + i) = false :=
    BitVec.getLsbD_of_ge _ _ (by omega)
  simp only [packBits, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hs,
    show 32 + i - 32 = i from by omega]
  simp [hi, show 32 + i < 128 from by omega, show 32 + i < 64 from by omega,
    show 32 + i < 48 from by omega, show ¬ 32 + i < 32 from by omega]
  exact fun _ => by omega

private theorem packBits_station (physical : BitVec 64)
    (logical kairotic : BitVec 16) (station : BitVec 32) :
    (packBits physical logical kairotic station).setWidth 32 = station := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  replace hi : i < 32 := hi
  simp only [packBits, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft]
  simp [hi, show i < 128 from by omega, show i < 64 from by omega,
    show i < 48 from by omega]

/-- One stamp word determines all four packed fields. -/
theorem packWord_inj {p p' : Std.U64} {l l' k k' : Std.U16}
    {s s' : Std.U32}
    (equal : packWord p l k s = packWord p' l' k' s') :
    p = p' ∧ l = l' ∧ k = k' ∧ s = s' := by
  have bits : packBits p.bv l.bv k.bv s.bv = packBits p'.bv l'.bv k'.bv s'.bv :=
    congrArg UScalar.bv equal
  refine ⟨?_, ?_, ?_, ?_⟩
  · have projected := congrArg (fun w : BitVec 128 => (w >>> 64).setWidth 64) bits
    rw [packBits_reading, packBits_reading] at projected
    exact Std.U64.bv_eq_imp_eq _ _ projected
  · have projected := congrArg (fun w : BitVec 128 => (w >>> 48).setWidth 16) bits
    rw [packBits_logical, packBits_logical] at projected
    exact Std.U16.bv_eq_imp_eq _ _ projected
  · have projected := congrArg (fun w : BitVec 128 => (w >>> 32).setWidth 16) bits
    rw [packBits_kairotic, packBits_kairotic] at projected
    exact Std.U16.bv_eq_imp_eq _ _ projected
  · have projected := congrArg (fun w : BitVec 128 => w.setWidth 32) bits
    rw [packBits_station, packBits_station] at projected
    exact Std.U32.bv_eq_imp_eq _ _ projected

/-- Two successful generated packs of one stamp agree on every field. -/
theorem new_inj {p p' : Std.U64} {l l' : Std.U16} {st st' : Std.U32}
    {k k' : Std.U16} {stamp : Std.U128}
    (left : minerva.kairos.stamp.Kairos.new
      minerva.U16.Insts.MinervaKairosStampToU16 p l st k = ok stamp)
    (right : minerva.kairos.stamp.Kairos.new
      minerva.U16.Insts.MinervaKairosStampToU16 p' l' st' k' = ok stamp) :
    p = p' ∧ l = l' ∧ k = k' ∧ st = st' := by
  rw [new_eq_packWord] at left right
  simp only [Result.ok.injEq] at left right
  exact packWord_inj (left.trans right.symm)

/-! The layout layer adds no assumptions beyond the generated packer. -/

/-- info: 'Hlc.StampWord.new_eq_packWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms new_eq_packWord

/-- info: 'Hlc.StampWord.packWord_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms packWord_inj

/-- info: 'Hlc.StampWord.new_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms new_inj

end Hlc.StampWord
