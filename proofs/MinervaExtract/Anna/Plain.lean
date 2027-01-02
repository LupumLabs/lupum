import Anna.Names

/-! Plain names are UTF-8 with no bytes requiring escapes. Counting
    leading bytes gives a scalar budget even inside a partial scan. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open Anna.Paths Anna.Quoted Anna.Characters Anna.Strings

namespace Anna.Names

def lead (b : Std.U8) : Bool := decide (b.val < 128 ∨ 191 < b.val)
abbrev chars (xs : Bytes) := xs.countP lead

inductive Plain : Bytes → Prop
  | empty : Plain []
  | more {a : Std.U8} {bs xs : Bytes} : Character (a :: bs) → lead a →
      (∀ b ∈ bs, ¬ lead b) → Plain xs → Plain ((a :: bs) ++ xs)

private theorem raw_character {a : Std.U8} {xs : Bytes} (h : Raw a)
    (valid : Utf8.Text (a :: xs)) (len : (a :: xs).length = Utf8.width a) :
    Character (a :: xs) := .inl ⟨h, valid, a, xs, rfl, len⟩

theorem plain_of_text {xs : Bytes} (valid : Utf8.Text xs) (raw : ∀ b ∈ xs, Raw b) :
    Plain xs := by
  induction valid with
  | empty => exact .empty
  | @one a xs lo _ ih =>
    refine .more (bs := []) (raw_character (raw _ (by simp)) (.one lo .empty)
      (by simp [Utf8.width, lo])) (by simp [lead]; omega) (by simp) ?_
    exact ih (fun b h => raw _ (by simp [h]))
  | @two a b xs hi t _ ih =>
    refine .more (bs := [b]) (raw_character (raw _ (by simp)) (.two hi t .empty) ?_)
      ?_ ?_ (ih fun d h => raw _ (by simp [h]))
    all_goals
      simp only [Utf8.Trail, Utf8.Between] at *
      simp [lead, Utf8.width]
      first | omega | split_ifs <;> omega
  | @three a b c xs hi t _ ih =>
    refine .more (bs := [b, c]) (raw_character (raw _ (by simp)) (.three hi t .empty) ?_)
      ?_ ?_ (ih fun d h => raw _ (by simp [h]))
    all_goals
      simp only [Utf8.Three, Utf8.Trail, Utf8.Between] at *
      simp [lead, Utf8.width]
      first | omega | split_ifs <;> omega
  | @four a b c d xs hi t u _ ih =>
    refine .more (bs := [b, c, d]) (raw_character (raw _ (by simp)) (.four hi t u .empty) ?_)
      ?_ ?_ (ih fun e h => raw _ (by simp [h]))
    all_goals
      simp only [Utf8.Four, Utf8.Trail, Utf8.Between] at *
      simp [lead, Utf8.width]
      first | omega | split_ifs <;> omega

/-- info: 'Anna.Names.plain_of_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms plain_of_text

private theorem one {a : Std.U8} {bs xs : Bytes} (first : lead a)
    (rest : ∀ b ∈ bs, ¬ lead b) : chars ((a :: bs) ++ xs) = chars xs + 1 := by
  unfold chars
  rw [List.countP_append, List.countP_cons_of_pos first, List.countP_eq_zero.mpr rest]
  omega

theorem Plain.boundary {xs : Bytes} (plain : Plain xs) {i : Nat}
    (lt : i < xs.length) (first : lead xs[i]) : Plain (xs.take i) := by
  induction plain generalizing i with
  | empty => cases lt
  | @more a bs xs c start rest _ ih =>
    by_cases zero : i = 0
    · rw [zero, List.take_zero]
      exact .empty
    have le : (a :: bs).length ≤ i := by
      by_contra! small
      rw [List.getElem_append_left small] at first
      cases i with
      | zero => contradiction
      | succ i => exact rest _ (List.getElem_mem (Nat.lt_of_succ_lt_succ small)) first
    rw [List.getElem_append_right le] at first
    rw [List.take_append, List.take_of_length_le le]
    exact .more c start rest (ih _ first)

/-- info: 'Anna.Names.Plain.boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Plain.boundary

theorem Plain.fits {xs : Bytes} (plain : Plain xs) {limit : Nat} (room : chars xs ≤ limit) :
    StringOf limit (wrap xs) := by
  refine ⟨rfl, ?_⟩
  induction plain generalizing limit with
  | empty => exact .close
  | @more a bs xs c start rest _ ih =>
    rw [one start rest] at room
    rw [List.append_assoc]
    cases limit with
    | zero => omega
    | succ limit =>
      exact .more (by simp) c (ih (Nat.le_of_succ_le_succ room))

/-- info: 'Anna.Names.Plain.fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Plain.fits

theorem Plain.exhausted {xs ys : Bytes} (plain : Plain xs)
    (body : Body (some (chars xs)) ys) (seen : xs <+: ys) : ys = xs ++ [quote] := by
  induction plain generalizing ys with
  | empty =>
    cases body with
    | close => rfl
    | more room => exact False.elim (room rfl)
  | @more a bs xs c start rest _ ih =>
    rw [one start rest] at body
    cases body with
    | close =>
      obtain ⟨_, _, eq, ne⟩ := starts c
      cases eq
      exact False.elim (ne (List.cons_prefix_cons.mp seen).1)
    | more _ d next =>
      obtain ⟨rfl, tail⟩ := Search.split_left (fun _ _ => Characters.prefix_free) c d seen
      rw [ih next tail, List.append_assoc]

/-- info: 'Anna.Names.Plain.exhausted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Plain.exhausted

end Anna.Names
