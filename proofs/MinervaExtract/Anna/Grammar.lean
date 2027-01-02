import Anna.Atoms
import Anna.Stack

/-! Finite derivations of compact JSON. A stack entry records a pending
    array or object and the root must be an object. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open anna.json Anna.Paths Anna.Search Anna.Stack Anna.Numbers Anna.Atoms Anna.Strings

namespace Anna.Grammar

def Endable (w : Want) : Prop := w = .Next ∨ w = .KeyOrEnd ∨ w = .ValueOrEnd

def Key (w : Want) : Prop := w = .Key ∨ w = .KeyOrEnd

def Value (w : Want) : Prop := w = .Value ∨ w = .ValueOrEnd

def first (array : Bool) : Want := if array then .ValueOrEnd else .KeyOrEnd

def following (array : Bool) : Want := if array then .Value else .Key

/-- After a comma another member is mandatory. A closer is legal only
    after a value or immediately inside an empty container. -/
inductive Rest : List Bool → Want → Language
  | done : Rest [] .Next []
  | close {a : Bool} {s : List Bool} {w : Want} {xs : Bytes} :
      Endable w → Rest s .Next xs → Rest (a :: s) w (closer a :: xs)
  | comma {a : Bool} {s : List Bool} {xs : Bytes} :
      Rest (a :: s) (following a) xs → Rest (a :: s) .Next (44#u8 :: xs)
  | colon {s : List Bool} {xs : Bytes} :
      Rest s .Value xs → Rest s .Colon (58#u8 :: xs)
  | key {s : List Bool} {w : Want} {k xs : Bytes} :
      Key w → Quoted none k → Rest s .Colon xs → Rest s w (k ++ xs)
  | scalar {s : List Bool} {w : Want} {x xs : Bytes} :
      Value w → Atom x → Rest s .Next xs → Rest s w (x ++ xs)
  | object {s : List Bool} {w : Want} {xs : Bytes} :
      Value w → s.length < 127 → Rest (false :: s) .KeyOrEnd xs → Rest s w (123#u8 :: xs)
  | array {s : List Bool} {w : Want} {xs : Bytes} :
      Value w → s.length < 127 → Rest (true :: s) .ValueOrEnd xs → Rest s w (91#u8 :: xs)

def Object : Language
  | [] => False
  | b :: xs => b = 123#u8 ∧ Rest [false] .KeyOrEnd xs

private theorem finish (s : List Bool) : ∃ xs, Rest s .Next xs := by
  induction s with
  | nil => exact ⟨_, .done⟩
  | cons a s ih =>
    obtain ⟨_, h⟩ := ih
    exact ⟨_, .close (.inl rfl) h⟩

/-- Every unfinished container can still be closed, including one at maximum depth. -/
theorem live (a : Bool) (s : List Bool) (w : Want) : Strict (Rest (a :: s) w) [] := by
  obtain ⟨xs, end_⟩ := finish s
  have tail : Rest (a :: s) .Next (closer a :: xs) := .close (.inl rfl) end_
  have word : Atom truth := .inr (.inl rfl)
  have v : Rest (a :: s) .Value (truth ++ closer a :: xs) := .scalar (.inl rfl) word tail
  have k := Rest.colon v
  rw [strict_iff]
  cases w with
  | Value => exact ⟨116#u8, _, v⟩
  | Colon => exact ⟨_, _, k⟩
  | Key => exact ⟨34#u8, _, .key (.inl rfl) (k := [34#u8, 34#u8]) ⟨rfl, .close⟩ k⟩
  | Next => exact ⟨_, _, tail⟩
  | KeyOrEnd => exact ⟨_, _, .close (.inr (.inl rfl)) end_⟩
  | ValueOrEnd => exact ⟨_, _, .close (.inr (.inr rfl)) end_⟩

/-- info: 'Anna.Grammar.live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms live

theorem done (xs : Bytes) : ¬Strict (Rest [] .Next) xs := by
  rintro ⟨_, h, _, lt⟩
  cases h with
  | done => simp at lt
  | key k => simp [Key] at k
  | scalar v | object v | array v => simp [Value] at v

/-- info: 'Anna.Grammar.done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms done

theorem delimited (s : List Bool) : Delimited (Rest s .Next) := by
  intro b xs h
  generalize eq : b :: xs = ys at h
  cases h with
  | done => cases eq
  | @close a _ _ _ _ _ => cases eq; cases a <;> simp [closer]
  | comma => cases eq; simp
  | key k => simp [Key] at k
  | scalar v | object v | array v => simp [Value] at v

/-- info: 'Anna.Grammar.delimited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms delimited

private theorem cons {a : Bool} {s : List Bool} {w : Want} {b : Std.U8} {xs : Bytes} :
    Rest (a :: s) w (b :: xs) ↔
      (Endable w ∧ b = closer a ∧ Rest s .Next xs) ∨
      (w = .Next ∧ b = 44#u8 ∧ Rest (a :: s) (following a) xs) ∨
      (w = .Colon ∧ b = 58#u8 ∧ Rest (a :: s) .Value xs) ∨
      (Key w ∧ Cat (Quoted none) (Rest (a :: s) .Colon) (b :: xs)) ∨
      (Value w ∧ ((b = 123#u8 ∧ (a :: s).length < 127 ∧ Rest (false :: a :: s) .KeyOrEnd xs) ∨
        (b = 91#u8 ∧ (a :: s).length < 127 ∧ Rest (true :: a :: s) .ValueOrEnd xs) ∨
        Cat Atom (Rest (a :: s) .Next) (b :: xs))) := by
  constructor
  · intro h
    generalize eq : b :: xs = ys at h
    cases h with
    | close allowed tail => cases eq; exact .inl ⟨allowed, rfl, tail⟩
    | comma tail => cases eq; exact .inr (.inl ⟨rfl, rfl, tail⟩)
    | colon tail => cases eq; exact .inr (.inr (.inl ⟨rfl, rfl, tail⟩))
    | key k word tail => exact .inr (.inr (.inr (.inl ⟨k, _, _, rfl, word, tail⟩)))
    | scalar v word tail =>
      exact .inr (.inr (.inr (.inr ⟨v, .inr (.inr ⟨_, _, rfl, word, tail⟩)⟩)))
    | object v room tail =>
      cases eq
      exact .inr (.inr (.inr (.inr ⟨v, .inl ⟨rfl, room, tail⟩⟩)))
    | array v room tail =>
      cases eq
      exact .inr (.inr (.inr (.inr ⟨v, .inr (.inl ⟨rfl, room, tail⟩)⟩)))
  · rintro (⟨h, rfl, tail⟩ | ⟨rfl, rfl, tail⟩ | ⟨rfl, rfl, tail⟩ |
      ⟨k, x, y, eq, word, tail⟩ | ⟨v, h⟩)
    · exact .close h tail
    · exact .comma tail
    · exact .colon tail
    · rw [eq]; exact .key k word tail
    · rcases h with ⟨rfl, room, tail⟩ | ⟨rfl, room, tail⟩ | ⟨x, y, eq, word, tail⟩
      · exact .object v room tail
      · exact .array v room tail
      · rw [eq]; exact .scalar v word tail

theorem expand {a : Bool} {s : List Bool} {w : Want} {b : Std.U8} {xs : Bytes} :
    Strict (Rest (a :: s) w) (b :: xs) ↔
      (Endable w ∧ b = closer a ∧ Strict (Rest s .Next) xs) ∨
      (w = .Next ∧ b = 44#u8 ∧ Strict (Rest (a :: s) (following a)) xs) ∨
      (w = .Colon ∧ b = 58#u8 ∧ Strict (Rest (a :: s) .Value) xs) ∨
      (Key w ∧ Strict (Cat (Quoted none) (Rest (a :: s) .Colon)) (b :: xs)) ∨
      (Value w ∧ ((b = 123#u8 ∧ (a :: s).length < 127 ∧
          Strict (Rest (false :: a :: s) .KeyOrEnd) xs) ∨
        (b = 91#u8 ∧ (a :: s).length < 127 ∧ Strict (Rest (true :: a :: s) .ValueOrEnd) xs) ∨
        Strict (Cat Atom (Rest (a :: s) .Next)) (b :: xs))) := by
  simp only [strict_iff, List.cons_append, cons, exists_or, exists_and_left]

/-- info: 'Anna.Grammar.expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms expand

def Ends (a : Bool) (w : Want) (b : Std.U8) := Endable w ∧ b = closer a

private theorem atom_start {k : Language} {b : Std.U8} {xs : Bytes}
    (bad : b.val = 123 ∨ b.val = 91 ∨ b.val = 93 ∨ b.val = 125) :
    ¬Strict (Cat Atom k) (b :: xs) := by
  rintro ⟨_, ⟨(_ | ⟨c, ys⟩), tail, rfl, h, _⟩, p, _⟩
  · exact Atoms.nonempty h
  obtain ⟨rfl, _⟩ := List.cons_prefix_cons.mp p
  have := Atoms.head h
  unfold Digit at this
  omega

private theorem key_start {k : Language} {b : Std.U8} {xs : Bytes} (ne : b ≠ 34#u8) :
    ¬Strict (Cat (Quoted none) k) (b :: xs) := by
  rintro ⟨_, ⟨(_ | ⟨c, ys⟩), tail, rfl, h, _⟩, p, _⟩
  · cases h
  exact ne ((List.cons_prefix_cons.mp p).1.trans h.1)

theorem closing {a : Bool} {w : Want} {s : List Bool} {b : Std.U8} {xs : Bytes}
    (h : Ends a w b) : Strict (Rest (a :: s) w) (b :: xs) ↔ Strict (Rest s .Next) xs := by
  obtain ⟨allowed, rfl⟩ := h
  have key := key_start (k := Rest (a :: s) .Colon) (xs := xs) (b := closer a)
    (by cases a <;> decide)
  have word := atom_start (k := Rest (a :: s) .Next) (xs := xs) (b := closer a)
    (by cases a <;> simp [closer])
  rw [expand]
  simp only [allowed, key, word]
  cases a <;> simp [closer]

/-- info: 'Anna.Grammar.closing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms closing

def Inside (a : Bool) (s : List Bool) (b : Std.U8) (xs : Bytes) : Want → Prop
  | .Colon => b = 58#u8 ∧ Strict (Rest (a :: s) .Value) xs
  | .Next => b = 44#u8 ∧ Strict (Rest (a :: s) (following a)) xs
  | .Key | .KeyOrEnd => Strict (Cat (Quoted none) (Rest (a :: s) .Colon)) (b :: xs)
  | .Value | .ValueOrEnd =>
      if b = 123#u8 then
        (a :: s).length < 127 ∧ Strict (Rest (false :: a :: s) .KeyOrEnd) xs
      else if b = 91#u8 then
        (a :: s).length < 127 ∧ Strict (Rest (true :: a :: s) .ValueOrEnd) xs
      else Strict (Cat Atom (Rest (a :: s) .Next)) (b :: xs)

theorem inside {a : Bool} {w : Want} {s : List Bool} {b : Std.U8} {xs : Bytes}
    (h : ¬ Ends a w b) :
    Strict (Rest (a :: s) w) (b :: xs) ↔ Inside a s b xs w := by
  have no : ¬ (Endable w ∧ b = closer a ∧ Strict (Rest s .Next) xs) :=
    fun p => h ⟨p.1, p.2.1⟩
  rw [expand, or_iff_right no]
  cases w <;> simp [Key, Value, Inside]
  all_goals
    by_cases obj : b = 123#u8
    · cases obj
      have bad := atom_start (k := Rest (a :: s) .Next) (b := 123#u8) (xs := xs) (.inl rfl)
      simp [bad]
    by_cases arr : b = 91#u8
    · cases arr
      have bad := atom_start (k := Rest (a :: s) .Next) (b := 91#u8) (xs := xs) (.inr (.inl rfl))
      simp [bad]
    simp [obj, arr]

/-- info: 'Anna.Grammar.inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms inside

end Anna.Grammar
