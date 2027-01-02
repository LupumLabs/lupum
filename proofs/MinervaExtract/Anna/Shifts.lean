import Anna.Reverse

/-! A tag byte or a length header shifts all intervals of one node.
    Its width is independent of the selected path. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open anna.paths anna.prefix anna.wire
open Anna.Paths Anna.Nodes Anna.Encodings Anna.Columns Anna.Routes
open Anna.Expansion Anna.Budgets

namespace Anna.Shifts

variable {S : Type} {ops : Scan S} {s : S} {l : Layout} {total : Size}
  {count : Std.U32} {a : Attains} {h : Std.Usize}

theorem frame (header : Length) (body : Certified ops s l total count)
    (fit : total.max.val < 256 ^ (width header.word).val) :
    Widths (Wrapped.frame header l) = Blocks.Add (bytes header) (Widths l) := by
  funext p k
  apply propext
  simp only [Widths, Wrapped.language]
  constructor
  · rintro ⟨_, ⟨head, ys, rfl, valid, hit⟩, rfl⟩
    exact ⟨_, ⟨ys, hit, rfl⟩, by rw [List.length_append, (Headers.known valid).1]⟩
  · rintro ⟨_, ⟨xs, hit, rfl⟩, rfl⟩
    obtain ⟨head, valid⟩ := Headers.available header xs.length
      ((Carriers.limit body hit).trans_lt fit)
    exact ⟨_, ⟨head, xs, rfl, valid, hit⟩, by rw [List.length_append, (Headers.known valid).1]⟩

/-- info: 'Anna.Shifts.frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms frame

private theorem bounded (good : Certified ops s l total count)
    (lang : Widths l = Blocks.Add h.val a) :
    h.val ≤ total.max.val ∧ Capped count.val (total.max.val - h.val) a := by
  have cap := capped good
  rw [lang] at cap
  obtain ⟨n, k, body, eq⟩ := (cap 0 good.positive).1
  have le := (cap 0 good.positive).2 n ⟨k, body, eq⟩
  refine ⟨by omega, ?_⟩
  intro p hp
  obtain ⟨⟨_, y, actual, _⟩, high⟩ := cap p hp
  refine ⟨⟨_, actual⟩, ?_⟩
  intro x part
  have top := high (h.val + x) ⟨x, part, rfl⟩
  omega

private theorem combine (good : Certified ops s l total count)
    (lang : Widths l = Blocks.Add h.val a) :
    recordSizes count.val 1 a (fun p n => p = 0 ∧ Contains (fixed h) n) = Widths l := by
  funext p k
  apply propext
  constructor
  · rintro ⟨i, _, x, y, _, _, rfl, hit, ⟨rfl, low, high⟩, rfl⟩
    have eq : y = h.val := Nat.le_antisymm high low
    rw [lang, Nat.mul_zero, Nat.add_zero]
    exact ⟨_, hit, by omega⟩
  · intro hit
    have exists_ := hit
    obtain ⟨xs, valid, _⟩ := exists_
    rw [lang] at hit
    obtain ⟨x, part, rfl⟩ := hit
    exact ⟨p, 0, x, h.val, good.complete _ _ valid, by decide, by simp,
      part, ⟨rfl, le_rfl, le_rfl⟩, Nat.add_comm _ _⟩

theorem add (good : Certified ops s l total count) (lang : Widths l = Blocks.Add h.val a)
    {buf mid : Sizes} {first stop inputs : Std.Usize}
    (endAt : stop.val = first.val + inputs.val * count.val) (space : stop.val ≤ buf.length)
    (safe : Ready buf first.val inputs.val total.max.val)
    (filled : Expanded buf mid first.val inputs.val count.val a) :
    ∃ out, add_common mid first stop (fixed h) = ok out ∧
      Expanded buf out first.val inputs.val count.val (Widths l) := by
  obtain ⟨le, cap⟩ := bounded good lang
  have margin : Ready buf first.val inputs.val ((total.max.val - h.val) + h.val) :=
    safe.less (by omega)
  have valid : Bounded (fixed h) := ⟨le_rfl, le.trans good.bounded.2⟩
  obtain ⟨out, step, shifted⟩ := (margin.next filled cap).shift valid le_rfl endAt
    (by rw [filled.1]; exact space)
  have result := product (by decide : 0 < 1) filled shifted
  rw [Nat.mul_one, combine good lang] at result
  exact ⟨_, step, result⟩

/-- info: 'Anna.Shifts.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms add

end Anna.Shifts
