import Anna.Nodes

/-! The selector of a counted field fixes its body length before
    exposing any body bytes. An optional complement is part of the selector. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open anna.prefix anna.wire Anna.Paths Anna.Encodings Anna.Budgets Anna.Search

namespace Anna.Headers

def echo (h : Length) (word : Bytes) : Bytes :=
  if h.complemented then word.map (~~~ ·) else []

def Header (h : Length) (head : Bytes) (n : Nat) : Prop :=
  ∃ word, word.length = (width h.word).val ∧ head = word ++ echo h word ∧ amount h.word word = n

def declared (h : Length) (head : Bytes) : Nat := amount h.word (head.take (width h.word).val)

theorem known {h : Length} {head : Bytes} {n : Nat} (valid : Header h head n) :
    head.length = bytes h ∧ declared h head = n := by
  obtain ⟨word, len, rfl, value⟩ := valid
  constructor
  · cases eq : h.complemented <;> simp [bytes, Lengths.header, echo, eq, len]
    omega
  · rw [declared, List.take_left' len, value]

/-- info: 'Anna.Headers.known' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms known

theorem available (h : Length) (n : Nat) (fit : n < 256 ^ (width h.word).val) :
    ∃ head, Header h head n := by
  obtain ⟨word, len, value⟩ := spell h.word n fit
  exact ⟨_, word, len, rfl, value⟩

/-- info: 'Anna.Headers.available' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms available

private theorem compared {h : Length} {word : Bytes} (len : word.length = (width h.word).val)
    (input : Bytes) :
    input.take (bytes h) <+: word ++ echo h word ↔
      input.take (width h.word).val <+: word ∧
      (h.complemented = true →
        (input.drop (width h.word).val).take (width h.word).val <+: word.map (~~~ ·)) := by
  cases comp : h.complemented with
  | false => simp [bytes, Lengths.header, echo, comp]
  | true =>
    let w := (width h.word).val
    have size : bytes h = w + w := by simp [bytes, Lengths.header, comp, w, Nat.mul_two]
    simp only [size, echo, comp, ite_true, true_implies]
    constructor
    · intro pre
      have first := pre.take w
      rw [List.take_take, min_eq_left (by omega), List.take_left' len] at first
      refine ⟨first, ?_⟩
      by_cases short : input.length ≤ w
      · rw [List.drop_eq_nil_of_le short, List.take_nil]
        exact List.nil_prefix
      have last := pre.drop w
      rw [List.drop_left' len, List.take_add,
        List.drop_left' (List.length_take_of_le (by omega : w ≤ input.length))] at last
      exact last
    · rintro ⟨first, last⟩
      by_cases short : input.length ≤ w
      · rw [List.take_of_length_le (by omega : input.length ≤ w + w)]
        rw [List.take_of_length_le short] at first
        exact first.trans (List.prefix_append _ _)
      have eq := first.eq_of_length ((List.length_take_of_le (by omega : w ≤ input.length)).trans len.symm)
      rw [List.take_add, eq]
      exact append_left _ last

/-- Bytes beyond the entire header do not constrain its completion. -/
theorem fits (h : Length) (input : Bytes) (size : Size) (n : Nat) :
    Lengths.Fits (little h.word) (width h.word).val h.complemented input size n ↔
      ∃ head, Header h head n ∧ Contains size n ∧ input.take (bytes h) <+: head := by
  constructor
  · rintro ⟨word, len, first, last, amount, good⟩
    exact ⟨_, ⟨word, len, rfl, amount⟩, good, (compared len input).mpr ⟨first, last⟩⟩
  · rintro ⟨_, ⟨word, len, rfl, amount⟩, good, pre⟩
    obtain ⟨first, last⟩ := (compared (h := h) len input).mp pre
    exact ⟨word, len, first, last, amount, good⟩

/-- info: 'Anna.Headers.fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fits


/-- Only a complete valid header hands its count to the body reader.
    A cut means an actual header can extend the current input. -/
def Report (h : Length) (size : Size) (input : Bytes) : Read → Prop
  | .Ok n => Contains size n.val ∧ ∃ head, Header h head n.val ∧ head <+: input
  | .Err .Cut => ∃ head n, Header h head n ∧ Contains size n ∧
      input <+: head ∧ input.length < head.length
  | .Err .Foreign => ∀ head n, Header h head n → Contains size n →
      ¬ input <+: head ∧ ¬ head <+: input

theorem report (h : Length) (size : Size) (input : Slice Std.U8)
    (ordered : size.min.val ≤ size.max.val) (fit : size.max.val < 256 ^ (width h.word).val) :
    ∃ r, h.read input size = ok r ∧ Report h size input.val r := by
  obtain ⟨_, _, pos, small⟩ := word h.word
  obtain ⟨r, run, whole, cut, bad⟩ := Lengths.length_exact (little h.word) (width h.word)
    h.complemented input size pos small ordered fit
  refine ⟨r, (read _ _ _).trans run, ?_⟩
  cases r with
  | Ok n =>
    obtain ⟨full, possible⟩ := (whole _).mp rfl
    obtain ⟨head, valid, bound, pre⟩ := (fits h _ _ _).mp possible
    have len := (known valid).1
    have eq : input.val.take (bytes h) = head := pre.eq_of_length
      ((List.length_take_of_le full).trans len.symm)
    exact ⟨bound, head, valid, eq ▸ List.take_prefix _ _⟩
  | Err e =>
    cases e with
    | Cut =>
      obtain ⟨short, n, possible⟩ := cut.mp rfl
      obtain ⟨head, valid, bound, pre⟩ := (fits h _ _ _).mp possible
      change input.val.length < bytes h at short
      rw [List.take_of_length_le short.le] at pre
      exact ⟨head, n, valid, bound, pre, short.trans_eq (known valid).1.symm⟩
    | Foreign =>
      intro head n valid bound
      have impossible : ¬ input.val.take (bytes h) <+: head :=
        fun pre => bad.mp rfl ⟨n, (fits h _ _ _).mpr ⟨head, valid, bound, pre⟩⟩
      refine ⟨fun pre => impossible ((List.take_prefix _ _).trans pre), ?_⟩
      intro pre
      have eq := List.prefix_iff_eq_take.mp pre
      rw [(known valid).1] at eq
      exact impossible (eq ▸ List.prefix_refl _)

/-- info: 'Anna.Headers.report' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms report
end Anna.Headers
