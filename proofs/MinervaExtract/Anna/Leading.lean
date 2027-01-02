import Anna.Marks
import Anna.Construct

/-! A marked entry is witnessed by a sequence of actual field bytes. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP
open anna.prefix anna.wire
open Anna.Paths Anna.Starts Anna.Nodes Anna.Encodings Anna.Budgets

namespace Anna.Leading

def empty : Table := Aeneas.Std.Array.repeat 256#usize false

def First (l : Layout) (b : Std.U8) : Prop := ∃ p xs, Encodes l true p (b :: xs)

def Exact (l : Layout) (t : Table) : Prop := ∀ b, Marked t b ↔ First l b

def Direct {S : Type} (kind : Kind S) (total : Size) (l : Layout) : Prop :=
  ∃ t, kind.mark_head total empty = ok (.Done, t) ∧ Exact l t

theorem clear (b : Std.U8) : ¬ Marked empty b := by
  rw [Marked, empty, Aeneas.Std.Array.repeat_val,
    List.getElem?_replicate_of_lt (show b.val < (256#usize).val from U8.lt_succ_max b)]
  simp

/-- info: 'Anna.Leading.clear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms clear

theorem opaque_word (S : Type) (n : Std.Usize) :
    Direct (S := S) .Bytes (fixed n) (.field (Leaves.opaqueBytes n.val)) := by
  unfold Direct
  simp only [Kind.mark_head]
  refine ⟨_, rfl, ?_⟩
  intro b
  rw [Marked, Aeneas.Std.Array.repeat_val,
    List.getElem?_replicate_of_lt (show b.val < (256#usize).val from U8.lt_succ_max b)]
  simp only [Option.some.injEq, bne_iff_ne, ne_eq, UScalar.eq_equiv, fixed,
    show (0#usize).val = 0 by rfl, First, Encodes, Leaves.opaqueBytes, List.length_cons]
  constructor
  · intro h
    exact ⟨0, List.replicate (n.val-1) b, rfl, by rw [List.length_replicate]; omega, trivial⟩
  · rintro ⟨_, _, _, len, _⟩
    omega

/-- info: 'Anna.Leading.opaque_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms opaque_word

theorem literal (S : Type) (xs : Slice Std.U8) :
    Direct (S := S) (.Literal xs) (fixed xs.len) (.field (Leaves.literal xs.val)) := by
  simp only [Direct, Kind.mark_head, core.slice.Slice.is_empty, bind_tc_ok, decide_eq_true_eq]
  cases eq : xs.val with
  | nil =>
    have zero : xs.length = 0 := by simp [Slice.length, eq]
    refine ⟨empty, by rw [if_pos zero], ?_⟩
    intro b
    simp [clear, First, Encodes, Leaves.literal]
  | cons b tail =>
    have pos : 0 < xs.val.length := by simp [eq]
    have ne : xs.length ≠ 0 := by simp [Slice.length, eq]
    obtain ⟨a, read, val⟩ := spec_imp_exists (xs.index_usize_spec 0#usize pos)
    have same : a = b := by simp [val, eq]
    rw [same] at read
    obtain ⟨t, step, cell⟩ := Heads.insert empty b
    refine ⟨t, by simp [ne, read, step], ?_⟩
    intro c
    rw [cell, or_iff_right (clear c)]
    constructor
    · rintro rfl
      exact ⟨0, tail, rfl, rfl, rfl⟩
    · rintro ⟨p, ys, _, _, h⟩
      exact (List.cons.inj (show c :: ys = b :: tail from h)).1.symm

/-- info: 'Anna.Leading.literal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms literal

theorem uint (S : Type) (w : Word) (lo hi : Std.U64) (ord : lo.val ≤ hi.val)
    (fit : hi.val < 256 ^ (width w).val) :
    Direct (S := S) (.Uint w lo hi) (fixed (width w)) (.field (Leaves.unsigned w lo hi ord fit)) := by
  obtain ⟨hw, hl, pos, small⟩ := word w
  obtain ⟨t, step, cell⟩ := mark_first_exact empty (little w) _ lo hi pos small ord fit
  refine ⟨t, by simp only [Kind.mark_head, Word.mark_first, hw, hl, step, bind_tc_ok], ?_⟩
  intro b
  rw [cell, or_iff_right (clear b)]
  simp [Begins, First, Encodes, Leaves.unsigned, amount, Nat.add_comm]

/-- info: 'Anna.Leading.uint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms uint

theorem flags (S : Type) (w : Word) (mask : Std.U64) :
    Direct (S := S) (.Flags w mask) (fixed (width w)) (.field (Leaves.flags w mask)) := by
  obtain ⟨hw, hl, pos, small⟩ := word w
  obtain ⟨r, t, step, run, cell⟩ := Heads.flag_table (little w) (width w) mask pos small
  refine ⟨t, by simp only [Kind.mark_head, hw, hl, step, run, bind_tc_ok], ?_⟩
  intro b
  rw [cell]
  constructor
  · rintro ⟨xs, len, valid⟩
    exact ⟨0, xs, rfl, by change (b :: xs).length = (width w).val; simp; omega, valid⟩
  · rintro ⟨p, xs, _, len, valid⟩
    change (b :: xs).length = (width w).val at len
    exact ⟨xs, by simp at len; omega, valid⟩

/-- info: 'Anna.Leading.flags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms flags

theorem initial (h : Length) (size : Size) (b : Std.U8) :
    Marks.Initial h.word size b ↔
      ∃ n ys, Contains size n ∧ Headers.Header h (b :: ys) n := by
  constructor
  · rintro ⟨xs, len, lo, hi⟩
    exact ⟨_, xs ++ Headers.echo h (b :: xs), ⟨lo, hi⟩, b :: xs, by
      simpa [Nat.add_comm] using len, rfl, rfl⟩
  · rintro ⟨_, _, ⟨lo, hi⟩, _ | ⟨c, xs⟩, len, eq, rfl⟩
    · have pos := (word h.word).2.2.1
      simp only [List.length_nil] at len
      omega
    · cases eq
      exact ⟨xs, by simpa [Nat.add_comm] using len, lo, hi⟩

/-- info: 'Anna.Leading.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms initial

/-- Headers are nonempty, even for a zero-length payload. -/
theorem front {h : Length} {head tail xs : Bytes} {b : Std.U8}
    (eq : b :: xs = head ++ tail) (valid : Headers.Header h head tail.length) :
    ∃ ys, head = b :: ys := by
  obtain ⟨_, _, len, pos, _⟩ := header h
  have size := (Headers.known valid).1
  cases head with
  | nil => simp only [List.length_nil] at size; omega
  | cons a ys => cases eq; exact ⟨_, rfl⟩

/-- info: 'Anna.Leading.front' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms front

private theorem payload {total size : Size} {n : Std.Usize}
    (bounds : Selectors.Raised n.val size total) : total.after n = ok size := by
  obtain ⟨lo, hi⟩ := bounds
  obtain ⟨rest, run, val, _⟩ := spec_imp_exists
    (UScalar.sub_spec (x := total.max) (y := n) (by omega))
  simp only [Size.after, lift, run, bind_tc_ok]
  congr 1
  apply interval_eq <;> simp only [saturated] <;> omega

theorem counted (S : Type) {total size : Size} (w : Word) (p : Payload)
    (live : Payloads.Live p) (bounds : Selectors.Raised (width w).val size total)
    (valid : Marks.Fits w size) :
    Direct (S := S) (.Counted w p) total (Counted.layout w p live size) := by
  obtain ⟨t, run, cells⟩ := Marks.interval w empty size valid
  refine ⟨t, by simp only [Kind.mark_head, (word w).1, payload bounds, lift, run, bind_tc_ok], ?_⟩
  intro b
  rw [cells, or_iff_right (clear b)]
  have heads := initial ⟨w, false⟩ size b
  constructor
  · intro marked
    obtain ⟨n, ys, fits, header⟩ := heads.mp marked
    obtain ⟨data, len, good⟩ := Payloads.inhabited live n
    refine ⟨0, ys ++ data, ?_⟩
    rw [Counted.language]
    exact ⟨b :: ys, data, rfl, len.symm ▸ header, by rwa [len], good⟩
  · rintro ⟨i, xs, writes⟩
    have zero : i = 0 := by
      simp only [Counted.layout, Encodes, Nat.zero_add] at writes
      obtain ⟨_, _, _, _, _, rfl, _, rfl, _⟩ := writes
      rfl
    subst i
    rw [Counted.language] at writes
    obtain ⟨head, tail, eq, header, fits, _⟩ := writes
    obtain ⟨ys, rfl⟩ := front eq header
    exact heads.mpr ⟨_, ys, fits, header⟩

/-- info: 'Anna.Leading.counted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms counted
end Anna.Leading
