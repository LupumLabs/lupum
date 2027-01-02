import Anna.Selectors

/-! Compose the length decision with a reader for exactly the announced
    payload size. A header cut has a witness only if a body can follow. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open anna.prefix anna.wire Anna.Paths Anna.Nodes Anna.Encodings Anna.Headers
open Anna.Search Anna.Records Anna.Budgets Anna.Selectors

namespace Anna.Packets

def Enclosed (h : Length) (body : Language) : Language := fun xs =>
  ∃ head ys, xs = head ++ ys ∧ Header h head ys.length ∧ body ys

theorem span {h : Length} {a : Language} {s total : Size} (full : Spans a s)
    (raised : Raised (bytes h) s total) (fit : s.max.val < 256 ^ (width h.word).val) :
    Spans (Enclosed h a) total := by
  obtain ⟨lo, hi⟩ := raised
  have order := full.1
  refine ⟨by omega, ?_⟩
  intro k
  constructor
  · intro valid
    unfold Contains at valid
    have inside : Contains s (k - bytes h) := by unfold Contains; omega
    obtain ⟨ys, good, len⟩ := (full.2 _).mp inside
    obtain ⟨head, code⟩ := available h ys.length (by omega)
    have size := (known code).1
    exact ⟨_, ⟨head, ys, rfl, code, good⟩, by rw [List.length_append]; omega⟩
  · rintro ⟨_, ⟨head, ys, rfl, code, good⟩, rfl⟩
    have inside := (full.2 _).mpr ⟨ys, good, rfl⟩
    have size := (known code).1
    unfold Contains at *
    rw [List.length_append]
    omega

/-- info: 'Anna.Packets.span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms span

private theorem follows {h : Length} {head : Bytes} {n : Std.Usize}
    (valid : Header h head n.val) {a : Language} {budget : Size}
    (fits : Contains budget (bytes h + n.val)) (ys : Bytes) :
    Restrict (Enclosed h a) budget (head ++ ys) ↔ Restrict a (fixed n) ys := by
  have len := (known valid).1
  constructor
  · rintro ⟨⟨other, body, eq, code, good⟩, _⟩
    have eqHead : head = other := by
      have left := congrArg (List.take (bytes h)) eq
      rwa [List.take_left' len, List.take_left' (known code).1] at left
    subst other
    obtain rfl := List.append_cancel_left eq
    have same := (known valid).2.symm.trans (known code).2
    exact ⟨good, same.le, same.ge⟩
  · rintro ⟨good, lo, hi⟩
    have same : ys.length = n.val := Nat.le_antisymm hi lo
    exact ⟨⟨head, ys, rfl, same.symm ▸ valid, good⟩, by rw [List.length_append, len, same]; exact fits⟩

abbrev Suffix (input : Slice Std.U8) (n : Std.Usize) :=
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
    input { start := n }

/-- Both a counted run and a nested frame use this rule. An incomplete
    or inconsistent header stops the scan before any payload read. -/
theorem scan {h : Length} {a : Language} {s budget room : Size}
    {n : Std.Usize} {input : Slice Std.U8} {out : Result Read}
    (size : n.val = bytes h) (full : Spans a s)
    (lo : s.min.val ≤ room.min.val) (ord : room.min.val ≤ room.max.val)
    (hi : room.max.val ≤ s.max.val) (fit : s.max.val < 256 ^ (width h.word).val)
    (trim : ∀ k, Contains room k ↔ Contains budget (n.val + k))
    (stop : ∀ e, h.read input room = ok (.Err e) → out = ok (.Err e))
    (body : ∀ k, h.read input room = ok (.Ok k) → Contains room k.val →
      ∀ sub, Suffix input n = ok sub →
        ∃ r, Reads (Restrict a (fixed k)) sub.val r ∧ Moved n out r) :
    ∃ result, out = ok result ∧ Reads (Restrict (Enclosed h a) budget) input.val result := by
  obtain ⟨r, run, valid⟩ := report h room input ord (hi.trans_lt fit)
  cases r with
  | Ok k =>
    obtain ⟨inside, head, code, pre⟩ := valid
    have len := (known code).1.trans size.symm
    have bound := len.ge.trans pre.length_le
    obtain ⟨sub, get, val⟩ := remaining input n bound
    obtain ⟨r, reads, done⟩ := body k run inside sub get
    have split : input.val = head ++ sub.val := by
      obtain ⟨tail, eq⟩ := pre
      rw [val, ← eq, List.drop_left' len]
    refine after_head split len ?_ (follows code (by rw [← size]; exact (trim _).mp inside)) reads done
    rintro _ ⟨⟨other, ys, rfl, written, _⟩, _⟩
    rw [List.length_append, (known written).1, len, size]
    omega
  | Err e =>
    refine ⟨.Err e, stop e run, ?_⟩
    cases e with
    | Cut =>
      obtain ⟨head, k, code, inside, pre, short⟩ := valid
      have bound : Contains s k := ⟨lo.trans inside.1, inside.2.trans hi⟩
      obtain ⟨ys, good, rfl⟩ := (full.2 _).mp bound
      have length := (known code).1
      refine ⟨_, ⟨⟨head, ys, rfl, code, good⟩, ?_⟩, pre.trans (List.prefix_append _ _), ?_⟩
      · rw [List.length_append, length, ← size]
        exact (trim _).mp inside
      · rw [List.length_append]; omega
    | Foreign =>
      have conflict (head ys : Bytes) (code : Header h head ys.length)
          (allowed : Contains budget (head ++ ys).length) :
          ¬ input.val <+: head ∧ ¬ head <+: input.val := by
        rw [List.length_append, (known code).1, ← size] at allowed
        exact valid head ys.length code ((trim _).mpr allowed)
      constructor
      · rintro ⟨_, ⟨⟨head, ys, rfl, code, _⟩, allowed⟩, pre⟩
        have neither := conflict head ys code allowed
        exact (comparable pre (List.prefix_append _ _)).elim neither.1 neither.2
      · rintro ⟨_, ⟨⟨head, ys, rfl, code, _⟩, allowed⟩, pre⟩
        exact (conflict head ys code allowed).2 ((List.prefix_append _ _).trans pre)

/-- info: 'Anna.Packets.scan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms scan

end Anna.Packets
