import Anna.Heads
import Anna.Encodings
import Anna.Geometry

/-! Both const loops accumulate a union in the caller's 256-entry table. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP ControlFlow
open anna.prefix anna.wire
open Anna.Starts Anna.Encodings

namespace Anna.Marks

def Fits (w : Word) (size : Size) : Prop :=
  size.min.val ≤ size.max.val ∧ size.max.val < 256 ^ (width w).val

def Initial (w : Word) (size : Size) (b : Std.U8) : Prop :=
  Begins (little w) (width w).val size.min.val size.max.val b

theorem interval (w : Word) (set : Table) (size : Size) (valid : Fits w size) :
    ∃ out, w.mark_first set (UScalar.cast .U64 size.min) (UScalar.cast .U64 size.max) = ok out ∧
      ∀ b, Marked out b ↔ Marked set b ∨ Initial w size b := by
  obtain ⟨hw, hl, pos, small⟩ := word w
  simp only [Word.mark_first, hw, hl, bind_tc_ok]
  simpa only [Geometry.widen, Initial] using
    mark_first_exact set (little w) (width w) (UScalar.cast .U64 size.min)
      (UScalar.cast .U64 size.max) pos small (by simpa only [Geometry.widen] using valid.1)
        (by simpa only [Geometry.widen] using valid.2)

/-- info: 'Anna.Marks.interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms interval

private def collected (w : Word) (xs : List Size) (set : Table) (b : Std.U8) : Prop :=
  Marked set b ∨ ∃ s ∈ xs, Initial w s b

theorem lengths (w : Word) (set : Table) (paths : Slice Size)
    (valid : ∀ s ∈ paths.val, Fits w s) :
    ∃ out, w.mark_lengths set paths = ok out ∧
      ∀ b, Marked out b ↔ Marked set b ∨ ∃ s ∈ paths.val, Initial w s b := by
  let inv := fun state : Table × Std.Usize =>
    let (t, i) := state
    i.val ≤ paths.val.length ∧
      ∀ b, collected w (paths.val.drop i.val) t b ↔ collected w paths.val set b
  suffices run : w.mark_lengths set paths ⦃ out => ∀ b, Marked out b ↔ collected w paths.val set b ⦄
      from spec_imp_exists run
  unfold Word.mark_lengths Word.mark_lengths_loop
  apply loop.spec_decr_nat (inv := inv) (measure := fun s => paths.val.length - s.2.val)
  · rintro ⟨t, i⟩ ⟨le, same⟩
    simp only [Word.mark_lengths_loop.body]
    by_cases more : i < paths.len
    · have lt : i.val < paths.val.length := by simpa using more
      obtain ⟨s, at_, eq⟩ := spec_imp_exists (paths.index_usize_spec i lt)
      obtain ⟨next, step, cells⟩ := interval w t s (valid _ (eq.symm ▸ List.getElem_mem lt))
      obtain ⟨j, inc, val⟩ := spec_imp_exists
        (UScalar.add_spec (x := i) (y := 1#usize) (by
          rw [UScalar.max_USize_eq]; exact lt.trans_le paths.length_ineq))
      have succ : j.val = i.val + 1 := by simpa using val
      simp only [more, ite_true, at_, lift, bind_tc_ok, step, inc, spec_ok]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      intro b
      rw [← same b, List.drop_eq_getElem_cons lt, ← eq, succ]
      simp only [collected, cells, List.mem_cons]
      grind
    · have last : i.val = paths.val.length := by
        have : paths.val.length ≤ i.val := by simpa using more
        omega
      simp only [more, ite_false, spec_ok]
      intro b
      rw [← same b, last, List.drop_length]
      simp [collected]
  · simp [inv]

/-- info: 'Anna.Marks.lengths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lengths

private def tagged {S : Type} (xs : List (Std.U8 × S)) (set : Table) (b : Std.U8) : Prop :=
  Marked set b ∨ ∃ child, (b, child) ∈ xs

theorem tags {S : Type} (xs : Slice (Std.U8 × S)) (size : Size) (set : Table) :
    ∃ out, (Kind.Tagged xs).mark_head size set = ok (.Done, out) ∧
      ∀ b, Marked out b ↔ Marked set b ∨ ∃ child, (b, child) ∈ xs.val := by
  let inv := fun state : Table × Std.Usize =>
    let (t, i) := state
    i.val ≤ xs.val.length ∧ ∀ b, tagged (xs.val.drop i.val) t b ↔ tagged xs.val set b
  suffices run : Kind.mark_head_loop xs set 0#usize ⦃ out => ∀ b, Marked out b ↔ tagged xs.val set b ⦄ by
    obtain ⟨out, step, cells⟩ := spec_imp_exists run
    exact ⟨out, by simp [Kind.mark_head, step], cells⟩
  unfold Kind.mark_head_loop
  apply loop.spec_decr_nat (inv := inv) (measure := fun s => xs.val.length - s.2.val)
  · rintro ⟨t, i⟩ ⟨le, same⟩
    simp only [Kind.mark_head_loop.body]
    by_cases more : i < xs.len
    · have lt : i.val < xs.val.length := by simpa using more
      obtain ⟨⟨tag, value⟩, at_, eq⟩ := spec_imp_exists (xs.index_usize_spec i lt)
      obtain ⟨next, step, cells⟩ := Heads.insert t tag
      obtain ⟨j, inc, val⟩ := spec_imp_exists
        (UScalar.add_spec (x := i) (y := 1#usize) (by
          rw [UScalar.max_USize_eq]; exact lt.trans_le xs.length_ineq))
      have succ : j.val = i.val + 1 := by simpa using val
      simp only [more, ite_true, at_, bind_tc_ok, inc]
      conv => lhs; whnf
      simp only [step, spec_ok]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      intro b
      rw [← same b, List.drop_eq_getElem_cons lt, ← eq, succ]
      simp only [tagged, cells, List.mem_cons, Prod.mk.injEq]
      grind
    · have last : i.val = xs.val.length := by
        have : xs.val.length ≤ i.val := by simpa using more
        omega
      simp only [more, ite_false, spec_ok]
      intro b
      rw [← same b, last, List.drop_length]
      simp [tagged]
  · simp [inv]

/-- info: 'Anna.Marks.tags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tags

end Anna.Marks
