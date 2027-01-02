import Anna.FrameLocate
import Anna.FrameEnd

/-! A torn tail needs one completion satisfying both the reader's
    geometry and the shape, including the reader's payload ceiling. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP
open anna.prefix anna.geometry anna.position anna.control
open Anna.FrameSpot Anna.FrameLocate Anna.Construct Anna.Geometry

namespace Anna.FramingBridge

variable {S : Type} {src : Source S} {s : S} {d : Nat}
  {l : Paths.Layout} {size : Size} {count : Std.U32} {g : Layout}

def Aligned (g : Layout) (spot : Spot) : Prop :=
  (Encodings.width spot.word).val = Geometry.width g.length_width ∧
  Encodings.little spot.word = Wire.little g.endian ∧
  spot.header = g.header_bytes.val - g.length_offset.val ∧ spot.trailer = g.trailer_bytes.val

def Matches (src : Source S) (d : Nat) (s : S) (g : Layout) : Prop :=
  ∃ spot, locate src d s g.length_offset.val = some spot ∧ Aligned g spot

theorem same_frame (built : Built src d s l size count) (valid : Valid g)
    (match_ : Matches src d s g) {ys : Paths.Bytes}
    (value : Search.Values l (total g g.max_payload.val) ys) : Frames.Frame g ys := by
  obtain ⟨spot, at_, width, endian, header, end_⟩ := match_
  obtain ⟨p, encoded, bound⟩ := value
  obtain ⟨pre, head, payload, tail, h, rfl, start, word, span, trailer, hdr⟩ :=
    located built at_ p ys encoded
  have field : Wire.declared g (pre ++ (head ++ (payload ++ tail))) = payload.length := by
    obtain ⟨wire, len, rfl, amount⟩ := hdr
    rw [← word] at width endian
    unfold Wire.declared Wire.field
    rw [← start, List.drop_left, List.append_assoc, ← width, List.take_left' len, ← endian]
    exact amount
  have off := valid.1
  unfold total at bound
  unfold Frames.Frame Frames.Permitted Frames.size total
  simp only [List.length_append] at bound ⊢
  rw [field]
  omega

/-- info: 'Anna.FramingBridge.same_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms same_frame

def check (src : Source S) (d : Nat) (s : S) (g : Layout) (buf : Slice Std.U8) :=
  anna.bridge.accepts (BuiltinFnOnce _ _) (BuiltinFnOnce _ _) g (framing src d s)
    (fun cap => anna.paths.within src.ops s buf cap)

private theorem reads (built : Built src d s l size count) (valid : Valid g) (buf : Slice Std.U8) :
    ∃ yes, check src d s g buf = ok yes ∧
      (yes = true ↔ Matches src d s g ∧
        Search.Strict (Search.Values l (total g g.max_payload.val)) buf.val) := by
  obtain ⟨o, call, found⟩ := locate_exact built g.length_offset
  simp only [check, anna.bridge.accepts, BuiltinFnOnce, Layout.length_field, bind_tc_ok, uncurry, call,
    Matches, ← found]
  cases o with
  | none => exact ⟨false, rfl, by simp⟩
  | some triple =>
    obtain ⟨word, header, trailer⟩ := triple
    obtain ⟨width, little, _⟩ := Encodings.word word
    obtain ⟨bytes, length, len, _⟩ := width_exact g.length_width
    obtain ⟨h, subtract, hv, _⟩ := spec_imp_exists
      (UScalar.sub_spec (x := g.header_bytes) (y := g.length_offset) (by have := valid.1; omega))
    obtain ⟨_, cap, _, high, _, top, _⟩ := Geometry.bounds g valid
    obtain ⟨answer, read, _, cut, _⟩ := Construct.within built buf cap
    simp only [Option.map_some, Option.some.injEq, width, length, little,
      Layout.impl.header_bytes, Layout.impl.trailer_bytes, subtract, high, read, bind_tc_ok,
      UScalar.eq_equiv, len, hv, Aligned, view, ← top, ← cut]
    clear cut top
    cases g.endian <;> simp only [Wire.little, bind_tc_ok] <;>
      split_ifs <;> cases answer <;> simp [*]

theorem accepts_exact (built : Built src d s l size count) (valid : Valid g) (buf : Slice Std.U8) :
    ∃ yes, check src d s g buf = ok yes ∧
      (yes = true ↔ Matches src d s g ∧ Search.Strict
        (fun xs => Search.Values l (total g g.max_payload.val) xs ∧ Frames.Frame g xs) buf.val) := by
  obtain ⟨yes, run, iff⟩ := reads built valid buf
  refine ⟨yes, run, iff.trans ?_⟩
  constructor
  · rintro ⟨matched, xs, value, pre, len⟩
    exact ⟨matched, xs, ⟨value, same_frame built valid matched value⟩, pre, len⟩
  · rintro ⟨matched, xs, ⟨value, _⟩, pre, len⟩
    exact ⟨matched, xs, value, pre, len⟩

/-- info: 'Anna.FramingBridge.accepts_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms accepts_exact

theorem torn_iff (built : Built src d s l size count) (valid : Valid g)
    (state : State) (p : Position) (buf : Slice Std.U8) (keep : Std.U64) :
    FrameEnd.close state p g buf (check src d s g) = ok (.Ok (.Torn keep)) ↔
      FrameEnd.Eligible state g buf ∧
      (Matches src d s g ∧ Search.Strict
        (fun xs => Search.Values l (total g g.max_payload.val) xs ∧ Frames.Frame g xs) buf.val) ∧
      p.start = keep := by
  obtain ⟨yes, run, iff⟩ := accepts_exact built valid buf
  rw [FrameEnd.torn_iff, run, Result.ok.injEq, iff]

/-- info: 'Anna.FramingBridge.torn_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms torn_iff

end Anna.FramingBridge
