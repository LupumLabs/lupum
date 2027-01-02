import Anna.FrameBounds

/-! Leaf widths, word ranges and payload admission at construction. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open anna.prefix anna.wire anna.summary
open Anna.Nodes Anna.Construct Anna.Encodings Anna.FrameBounds
open Anna.Limits (Checked)

namespace Anna.LeafBounds

def leaf (size : Size) : Summary := ⟨size, anna.limits.Limits.LEAF⟩

theorem fixed_exact (n : Std.Usize) :
    Checked (Summary.fixed n) (n.val ≤ Routes.sliceMax.val)
      (fun out => out = leaf (fixed n)) := by
  by_cases fit : n.val ≤ Routes.sliceMax.val
  · simp only [Summary.fixed, fixed_eq fit, bind_tc_ok]
    exact .inl ⟨fit, _, rfl, rfl⟩
  · refine .inr ⟨fit, ?_⟩
    unfold Routes.sliceMax at fit
    simp only [Summary.fixed, Size.fixed, lift, bind_tc_ok, massert, UScalar.le_equiv,
      fit, ite_false]
    rfl

/-- info: 'Anna.LeafBounds.fixed_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fixed_exact

private theorem small (w : Word) : (width w).val ≤ Routes.sliceMax.val := by
  apply (word w).2.2.2.trans
  rw [Routes.slice_max]
  rcases System.Platform.numBits_eq with hw | hw <;> rw [hw] <;> decide

private theorem fixed_word (w : Word) :
    Summary.fixed (width w) = ok (leaf (fixed (width w))) := by
  simp only [Summary.fixed, fixed_eq (small w), bind_tc_ok]
  rfl

theorem uint_exact (w : Word) (lo hi : Std.U64) :
    Checked (Summary.uint w lo hi)
      (lo.val ≤ hi.val ∧ hi.val < 256 ^ (width w).val)
      (fun out => out = leaf (fixed (width w))) := by
  obtain ⟨limit, run, top⟩ := capacity w
  simp only [Summary.uint, massert, run, (word w).1, UScalar.le_equiv, bind_tc_ok,
    fixed_word]
  split_ifs <;> first | exact .inl ⟨by omega, _, rfl, rfl⟩ | exact .inr ⟨by omega, rfl⟩

/-- info: 'Anna.LeafBounds.uint_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms uint_exact

theorem flags_exact (w : Word) (mask : Std.U64) :
    Checked (Summary.flags w mask) (mask.val < 256 ^ (width w).val)
      (fun out => out = leaf (fixed (width w))) := by
  obtain ⟨limit, run, top⟩ := capacity w
  simp only [Summary.flags, massert, run, (word w).1, UScalar.le_equiv, bind_tc_ok,
    fixed_word]
  split
  · exact .inl ⟨by omega, _, rfl, rfl⟩
  · exact .inr ⟨by omega, rfl⟩

/-- info: 'Anna.LeafBounds.flags_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms flags_exact

/-- The public content selection exposes just these payloads. -/
inductive Content : Payload → Prop
  | bytes : Content (.Run (.Range 0#u8 255#u8))
  | ascii : Content (.Run (.Range 0#u8 127#u8))
  | utf8 : Content .Utf8
  | alphabet (xs : Slice Std.U8) : Content (.Run (.Set xs))

def Alphabet : Payload → Prop
  | .Run (.Set xs) => 0 < xs.val.length ∧ xs.val.length ≤ 256
  | _ => True

theorem live {p : Payload} (origin : Content p) (alphabet : Alphabet p) : Payloads.Live p := by
  cases origin with
  | bytes | ascii => exact ⟨0#u8, by unfold Classes.Allows; decide⟩
  | utf8 => exact trivial
  | alphabet xs =>
    have pos : 0 < xs.val.length := alphabet.1
    exact ⟨xs.val[0], List.getElem_mem pos⟩

/-- info: 'Anna.LeafBounds.live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms live

theorem count_range (w : Word) (size : Size) :
    Checked (ByteCount.new w size.min size.max)
      (size.min.val ≤ size.max.val ∧ size.max.val < 256 ^ (width w).val)
      (fun count => count = ⟨w, size⟩) := by
  obtain ⟨limit, run, top⟩ := capacity w
  simp only [ByteCount.new, run, lift, massert, UScalar.le_equiv, Geometry.widen, bind_tc_ok]
  split_ifs <;> first | exact .inl ⟨by omega, _, rfl, rfl⟩ | exact .inr ⟨by omega, rfl⟩

/-- info: 'Anna.LeafBounds.count_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms count_range

def counted (w : Word) (p : Payload) (size : Size) : Result Summary := do
  let count ← ByteCount.new w size.min size.max
  count.summarize p

def CountFits (w : Word) (p : Payload) (size : Size) : Prop :=
  size.min.val ≤ size.max.val ∧ size.max.val < 256 ^ (width w).val ∧
    Alphabet p ∧ (width w).val + size.max.val ≤ Routes.sliceMax.val

structure CountedBy (w : Word) (p : Payload) (size : Size) (out : Summary) : Prop where
  live : Payloads.Live p
  bounded : Routes.Bounded out.size
  raised : Selectors.Raised (width w).val size out.size
  limits : out.limits = anna.limits.Limits.LEAF

theorem counted_exact (w : Word) {p : Payload} (origin : Content p) (size : Size) :
    Checked (counted w p size) (CountFits w p size) (CountedBy w p size) := by
  unfold counted
  rcases count_range w size with ⟨⟨order, room⟩, _, run, rfl⟩ | ⟨bad, fail⟩
  case inr =>
    rw [fail]
    exact .inr ⟨fun h => bad ⟨h.1, h.2.1⟩, rfl⟩
  have finish (alphabet : Alphabet p) :
      Checked (do
        let first ← Size.fixed (width w)
        let total ← first.plus size
        ok (leaf total)) (CountFits w p size) (CountedBy w p size) := by
    rw [fixed_eq (small w), bind_tc_ok]
    rcases add_exact (a := fixed (width w)) ⟨le_rfl, small w⟩ order with
      ⟨fit, total, add, bounded, lo, hi⟩ | ⟨bad, fail⟩
    · rw [add]
      exact .inl ⟨⟨order, room, alphabet, fit⟩, _, rfl,
        ⟨live origin alphabet, bounded, ⟨lo, hi⟩, rfl⟩⟩
    · rw [fail]
      exact .inr ⟨fun h => bad h.2.2.2, rfl⟩
  simp only [run, bind_tc_ok, ByteCount.summarize, (word w).1, massert, UScalar.le_equiv]
  cases origin with
  | bytes | ascii | utf8 => exact finish trivial
  | alphabet xs =>
    simp only [core.slice.Slice.is_empty, bind_tc_ok, decide_eq_true_eq,
      Slice.length, Slice.len_val, show (256#usize).val = 256 by rfl]
    split
    · split
      · exact finish ⟨by omega, by omega⟩
      · exact .inr ⟨fun h => by have := h.2.2.1.2; omega, rfl⟩
    · exact .inr ⟨fun h => by have := h.2.2.1.1; omega, rfl⟩

/-- info: 'Anna.LeafBounds.counted_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms counted_exact

variable {S : Type} {src : Source S} {s : S} {out : Summary}

/-- Only the chosen public arguments, successful checks and stored
    projections cross the boundary. -/
inductive Made (src : Source S) (s : S) (out : Summary) : Prop
  | bytes {n : Std.Usize} (entry : Entry src s .Bytes out.size out.limits.paths)
      (run : Summary.fixed n = ok out)
  | literal {xs : Slice Std.U8} (entry : Entry src s (.Literal xs) out.size out.limits.paths)
      (run : Summary.fixed xs.len = ok out)
  | uint {w : Word} {lo hi : Std.U64}
      (entry : Entry src s (.Uint w lo hi) out.size out.limits.paths)
      (run : Summary.uint w lo hi = ok out)
  | flags {w : Word} {mask : Std.U64}
      (entry : Entry src s (.Flags w mask) out.size out.limits.paths)
      (run : Summary.flags w mask = ok out)
  | counted {w : Word} {p : Payload} {size : Size}
      (entry : Entry src s (.Counted w p) out.size out.limits.paths)
      (content : Content p) (run : counted w p size = ok out)

theorem built (made : Made src s out) (d : Nat) :
    Valid out ∧ ∃ l, Built src (d + 1) s l out.size out.limits.paths := by
  have valid := Limits.initial.2.1
  have one : anna.limits.Limits.LEAF.paths = 1#u32 := congrArg _ Limits.initial.1
  cases made with
  | @bytes n entry run =>
    obtain ⟨fit, rfl⟩ := (fixed_exact n).accepted run
    simp only [leaf, one] at entry ⊢
    exact ⟨⟨⟨le_rfl, fit⟩, valid⟩, _, Layer.bytes entry fit⟩
  | @literal xs entry run =>
    obtain ⟨fit, rfl⟩ := (fixed_exact xs.len).accepted run
    simp only [leaf, one] at entry ⊢
    exact ⟨⟨⟨le_rfl, fit⟩, valid⟩, _, Layer.literal entry fit⟩
  | @uint w lo hi entry run =>
    obtain ⟨⟨ord, fit⟩, rfl⟩ := (uint_exact w lo hi).accepted run
    simp only [leaf, one] at entry ⊢
    exact ⟨⟨⟨le_rfl, small w⟩, valid⟩, _, Layer.uint entry ord fit⟩
  | @flags w mask entry run =>
    obtain ⟨_, rfl⟩ := (flags_exact w mask).accepted run
    simp only [leaf, one] at entry ⊢
    exact ⟨⟨⟨le_rfl, small w⟩, valid⟩, _, Layer.flags entry⟩
  | @counted w p size entry content run =>
    obtain ⟨⟨ord, fit, _⟩, existsByte, bounded, raised, leafLimits⟩ :=
      (counted_exact w content size).accepted run
    refine ⟨⟨bounded, leafLimits.symm ▸ valid⟩, ?_⟩
    rw [leafLimits, one] at entry ⊢
    exact ⟨_, Layer.counted entry existsByte ord raised fit bounded.2⟩

/-- info: 'Anna.LeafBounds.built' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms built

end Anna.LeafBounds
