import Anna.CoveredItems
import Anna.ShapeConstruction

/-! Treat each item as comma-prefixed. The initial state gets a
    virtual comma, removed once when computing actual bytes used. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open anna.shape_summary Anna.Paths Anna.Search Anna.Lists Anna.Overlap
open Anna.JsonSkip Anna.ShapeSummary Anna.CoveredItems

namespace Anna.ListSkip

variable {a : Language} {n : Nat} {xs trailer rest : Bytes}

def marked (a : Language) : Language := fun xs => ∃ x, a x ∧ xs = 44#u8 :: x

private theorem spelled : Rest a n xs ↔ ∃ ps, ps.length ≤ n ∧ Spells (marked a) ps ∧
    xs = ps.flatten ++ [93#u8] := by
  induction n generalizing xs with
  | zero =>
    constructor
    · rintro rfl
      exact ⟨[], by simp [Spells]⟩
    · rintro ⟨ps, len, _, rfl⟩
      have nil : ps = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst ps
      rfl
  | succ n ih =>
    rw [Rest, Branch]
    constructor
    · rintro (rfl | ⟨x, ys, val, body, rfl⟩)
      · exact ⟨[], by simp [Spells]⟩
      obtain ⟨ps, lim, ok, rfl⟩ := ih.mp body
      have first : marked a (44#u8 :: x) := ⟨_, val, rfl⟩
      exact ⟨(44#u8 :: x) :: ps, Nat.succ_le_succ lim, by simpa [Spells] using And.intro first ok,
        by simp⟩
    · rintro ⟨_ | ⟨x, ps⟩, len, ok, rfl⟩
      · exact .inl rfl
      · obtain ⟨v, item, rfl⟩ := ok x (by simp)
        exact .inr ⟨_, _, item, ih.mpr ⟨ps, Nat.le_of_succ_le_succ len,
          fun p mem => ok p (List.mem_cons_of_mem _ mem), rfl⟩, by simp⟩

def BodyPast (a : Language) (cap : Nat) (comma : Bool) (trailer : Bytes) (offset : Nat)
    (rest : Bytes) : Prop :=
  ∃ xs, (if comma then Rest a cap xs else ListOf a cap (91#u8 :: xs)) ∧
    Past (xs ++ trailer) offset rest

private theorem pending {offset : Nat} :
    BodyPast a n true trailer offset rest ↔ Beyond (marked a) n (93#u8 :: trailer) offset rest := by
  simp only [BodyPast, ite_true]
  constructor
  · rintro ⟨s, items, past⟩
    obtain ⟨ps, len, ok, rfl⟩ := spelled.mp items
    exact ⟨ps, len, ok, by simpa only [List.append_assoc, List.singleton_append] using past⟩
  · rintro ⟨ps, len, ok, past⟩
    exact ⟨_, spelled.mpr ⟨ps, len, ok, rfl⟩, by rwa [List.append_assoc]⟩

private theorem opening :
    ListOf a n (91#u8 :: xs) ↔ xs = [93#u8] ∨ Rest a n (44#u8 :: xs) := by
  cases n <;> simp [ListOf, Branch, Rest]

private theorem initial {offset : Nat} {comma : Bool} (reserved : trailer.length + 1 ≤ offset) :
    BodyPast a n comma trailer offset rest ↔
      Beyond (marked a) n (93#u8 :: trailer) (offset + discount comma) rest := by
  cases comma with
  | true => exact pending
  | false =>
    rw [← pending]
    simp only [BodyPast, discount, Bool.false_eq_true, ite_false, ite_true, opening]
    constructor
    · rintro ⟨xs, (rfl | items), past⟩
      · have := past.1
        simp at this
        omega
      · exact ⟨44#u8 :: xs, items, by simpa [Past] using past⟩
    · rintro ⟨ys, items, past⟩
      have cases_ : ys = [93#u8] ∨ ∃ xs, ys = 44#u8 :: xs := by
        cases n with
        | zero => exact .inl items
        | succ =>
          rcases items with h | ⟨x, tail, _, _, eq⟩
          · exact .inl h
          · exact .inr ⟨_, eq.symm⟩
      rcases cases_ with rfl | ⟨xs, rfl⟩
      · have := past.1
        simp at this
        omega
      · exact ⟨xs, .inr items, by simpa [Past] using past⟩

private theorem widths {w : Width} (valid : Measures w a)
    (exact_ : w.longest.val < UScalar.max .Usize) :
    Bounded (marked a) (w.longest.val + 1) ∧
    (∃ x, marked a x ∧ x.length = w.longest.val + 1) ∧
    (w.fixed = true → ∀ x, marked a x → x.length = w.longest.val + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x, h, rfl⟩
    have := valid.upper h
    unfold sat at this
    rw [List.length_cons]
    omega
  · obtain ⟨x, h, len⟩ := valid.peak
    unfold sat at len
    exact ⟨_, ⟨_, h, rfl⟩, by rw [List.length_cons]; omega⟩
  · rintro fixed _ ⟨x, h, rfl⟩
    have := valid.fixed fixed h
    unfold sat at this
    rw [List.length_cons]
    omega

private theorem room_for_slack :
    2 * Routes.sliceMax.val + 1 = UScalar.max .Usize := by
  rw [Routes.slice_max, UScalar.max, UScalarTy.Usize_numBits_eq]
  cases System.Platform.numBits_eq <;> simp [*]

/-- Match the order of saturation and comma removal in Emit::remaining. -/
def remaining (w : Width) (count : Nat) (comma : Bool) (reserve : Nat) :=
  sat (reserve + (sat (sat (w.longest.val + 1) * count) - discount comma))

theorem list_preserves {S F : Type} {src : Spellings.Source S F}
    {c : ShapeConstruction.Cache S} {s : S} (made : ShapeConstruction.Made src c s)
    (count room slack : Std.Usize)
    (comma : Bool) (trailer : Bytes) (offset reserve : Nat)
    (fit : offset ≤ Routes.sliceMax.val) (tail : sat (trailer.length + 1) ≤ reserve)
    (available : room.val = offset - reserve)
    (budget : slack.val = remaining (c.width s) count.val comma reserve - offset - 1) :
    let w := c.width s
    let a := src.writes s
    ∃ step after, anna.skip.list_skip count w.longest w.fixed comma room slack = ok (step, after) ∧
      step.bytes.val ≤ offset ∧ ∀ rest, BodyPast a count.val comma trailer offset rest ↔
        BodyPast a step.left.val after trailer (offset - step.bytes.val) rest := by
  intro w a
  have item : Measures w a := (ShapeConstruction.checked made).size
  change slack.val = remaining w count.val comma reserve - offset - 1 at budget
  obtain ⟨step, after, run, plan⟩ := list_exact count w.longest w.fixed comma room slack
  let stride := sat (w.longest.val + 1)
  let k := planned count.val stride room.val slack.val w.fixed
  let shorter := if w.fixed then 0 else slack.val
  obtain ⟨left, bytes, next, covered⟩ : step.left.val = count.val - k ∧
      step.bytes.val = k * stride - discount comma ∧ after = (if k = 0 then comma else true) ∧
      k * stride ≤ room.val := plan
  refine ⟨step, after, run, by omega, ?_⟩
  intro rest
  rw [left, bytes, next]
  by_cases zero : k = 0
  · simp [zero]
  have max := room_for_slack
  have le : k ≤ count.val := min_le_left _ _
  have before : stride ≤ room.val := le_trans
    (Nat.le_mul_of_pos_left stride (Nat.pos_of_ne_zero zero)) covered
  have small : w.longest.val + 1 < UScalar.max .Usize := by
    unfold stride sat at before
    omega
  have str : stride = w.longest.val + 1 := min_eq_right small.le
  have two : 2 ≤ stride := by have := item.positive; omega
  have fits : (k + shorter) * stride ≤ room.val := by
    have plan : k ≤ room.val / stride - shorter := min_le_right _ _
    exact (Nat.le_div_iff_mul_le (by omega : 0 < stride)).mp (by omega)
  have reserved : trailer.length + 1 ≤ reserve := by unfold sat at tail; omega
  have saved : discount comma ≤ 1 := by unfold discount; split <;> decide
  have virtual : offset - (k * stride - discount comma) = offset + discount comma - k * stride := by
    have := Nat.le_mul_of_pos_left stride (Nat.pos_of_ne_zero zero)
    omega
  obtain ⟨limit, peak, fixed⟩ := widths item (by omega)
  rw [← str] at limit peak fixed
  rw [if_neg zero, initial (by omega : trailer.length + 1 ≤ offset), pending, virtual]
  apply preserve (slack := shorter) limit peak le
  · rw [List.length_cons]
    omega
  · by_cases all : w.fixed = true
    · exact .inl (fixed all)
    · right
      have few := Nat.mul_le_mul_left (k + shorter) two
      have varies : shorter = slack.val := if_neg all
      have avoid : reserve + (count.val * stride - discount comma) ≤ offset + slack.val + 1 := by
        unfold remaining at budget
        change slack.val = sat (reserve + (sat (stride * count.val) - discount comma)) - offset - 1 at budget
        rw [Nat.mul_comm stride] at budget
        unfold sat at budget
        omega
      rw [List.length_cons]
      omega

/-- info: 'Anna.ListSkip.list_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms list_preserves

end Anna.ListSkip
