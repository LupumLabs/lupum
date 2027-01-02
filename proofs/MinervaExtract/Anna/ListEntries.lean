import Anna.Continuation

/-! The list tail either closes now or requires an item. After a
    complete item the comma is part of the next attempt. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP
open anna.read Anna.Paths Anna.Spellings Anna.FieldReads
open Anna.Search (Language Cat)
open Anna.Integers (Input Reply)

namespace Anna.ListEntries

def More (a : Language) : Nat → Language
  | 0 => fun _ => False
  | n + 1 => Cat a (Lists.Rest a n)

def Body (a : Language) (first : Bool) (n : Nat) : Language :=
  fun xs => xs = [93#u8] ∨
    if first then More a n xs else ∃ w, xs = 44#u8 :: w ∧ More a n w

theorem opened (a : Language) (n : Nat) :
    FlatReads.Ahead [91#u8] (Body a true n) = Lists.ListOf a n := by
  funext x
  apply propext
  cases n with
  | zero => simp [FlatReads.Ahead, Body, More, Lists.ListOf]
  | succ n =>
    constructor
    · rintro ⟨w, more, rfl⟩
      rcases more with rfl | more
      · exact .inl rfl
      change Cat a (Lists.Rest a n) w at more
      obtain ⟨v, y, rfl, h, p⟩ := more
      exact .inr ⟨v, y, h, p, rfl⟩
    · rintro (rfl | ⟨v, y, h, p, rfl⟩)
      · exact ⟨_, .inl rfl, rfl⟩
      · exact ⟨_, .inr ⟨v, y, rfl, h, p⟩, rfl⟩

/-- info: 'Anna.ListEntries.opened' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms opened

theorem later (a : Language) (n : Nat) : Body a false n = Lists.Rest a n := by
  funext x
  apply propext
  cases n with
  | zero => simp [Body, More, Lists.Rest]
  | succ n =>
    constructor
    · rintro (rfl | h)
      · exact .inl rfl
      change ∃ w, x = 44#u8 :: w ∧ Cat a (Lists.Rest a n) w at h
      obtain ⟨_, rfl, v, y, rfl, hv, p⟩ := h
      exact .inr ⟨v, y, hv, p, rfl⟩
    · rintro (rfl | ⟨v, y, h, p, rfl⟩)
      · exact .inl rfl
      · exact .inr ⟨_, rfl, v, y, rfl, h, p⟩

/-- info: 'Anna.ListEntries.later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms later

theorem delimited (a : Language) (n : Nat) : Continuation.Delimited (Lists.Rest a n) := by
  rw [← later]
  constructor
  · exact ⟨_, .inl rfl⟩
  · rintro _ (rfl | ⟨_, rfl, _⟩) <;> simp
  · rintro d ds (eq | ⟨_, eq, _⟩) <;> cases eq <;> simp [Numbers.Digit]

/-- info: 'Anna.ListEntries.delimited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms delimited

variable {S F : Type} {src : Source S F} {s : S}

private theorem no_close (built : Built src s) {xs : Bytes} (word : src.writes s (93#u8 :: xs)) :
    False := by
  obtain ⟨i, _, token⟩ := ((sound built).2 93#u8).mpr ⟨xs, word⟩
  simp [Heads.Token] at token

private theorem present (limits : Writers.Limits src) (built : Built src s) {n : Nat} {w : Bytes}
    (h : More (src.writes s) n w) : w ≠ [] ∧ ∀ xs, w ≠ 93#u8 :: xs := by
  cases n with
  | zero => cases h
  | succ n =>
    obtain ⟨x, y, rfl, item, tail⟩ := h
    have ne := (delimited _ n).nonempty tail
    refine ⟨by simp [ne], ?_⟩
    intro xs eq
    cases x with
    | nil =>
      cases Writers.elements limits built item
    | cons b bs =>
      cases eq
      exact no_close built item

private theorem close {a : Language} {n : Nat} {first : Bool} (v : Bytes) (t : Option Input)
    (positive : ∀ w, More a n w → w ≠ [] ∧ ∀ xs, w ≠ 93#u8 :: xs) :
    Hit (Body a first n) (93#u8 :: v) t ↔ ∃ r, t = some r ∧ r.val = v := by
  constructor
  · rintro ⟨w, rfl | h, fit⟩
    · cases t with
      | none => simp [Fits] at fit
      | some r => exact ⟨r, rfl, (List.cons.inj fit).2⟩
    have starts : ∃ xs, w = 93#u8 :: xs := by
      cases t with
      | some r =>
        cases w with
        | nil =>
          cases first with
          | true => exact ((positive _ h).1 rfl).elim
          | false => obtain ⟨_, eq, _⟩ := h; cases eq
        | cons b bs => cases fit; exact ⟨_, rfl⟩
      | none => obtain ⟨more, rfl⟩ := fit.1; exact ⟨_, rfl⟩
    obtain ⟨xs, rfl⟩ := starts
    cases first with
    | true => exact ((positive _ h).2 xs rfl).elim
    | false => obtain ⟨_, eq, _⟩ := h; cases eq
  · rintro ⟨r, rfl, rfl⟩
    exact ⟨_, .inl rfl, rfl⟩

private theorem item_iff {a : Language} (n : Nat) (first : Bool) {b : Std.U8} (notClose : b ≠ 93#u8)
    (xs : Bytes) (t : Option Input) :
    Hit (Body a first n) (b :: xs) t ↔
      if first then Hit (More a n) (b :: xs) t else b = 44#u8 ∧ Hit (More a n) xs t := by
  have notStop : ¬Fits (b :: xs) t [93#u8] := by
    cases t <;> simp [Fits, notClose, Ne.symm notClose]
  have comma (w : Bytes) :
      Fits (b :: xs) t (44#u8 :: w) ↔ b = 44#u8 ∧ Fits xs t w := by
    by_cases eq : b = 44#u8
    · subst b
      simpa using FieldReads.prepend (xs := xs) (w := w) [44#u8] t
    cases t <;> simp [Fits, eq, Ne.symm eq]
  cases first with
  | true =>
    constructor
    · rintro ⟨w, rfl | h, fit⟩
      · exact (notStop fit).elim
      · exact ⟨w, h, fit⟩
    · rintro ⟨w, h, fit⟩
      exact ⟨w, .inr h, fit⟩
  | false =>
    constructor
    · rintro ⟨w, rfl | ⟨y, rfl, h⟩, fit⟩
      · exact (notStop fit).elim
      · obtain ⟨eq, fits⟩ := (comma y).mp fit
        exact ⟨eq, y, h, fits⟩
    · rintro ⟨eq, w, h, fit⟩
      exact ⟨_, .inr ⟨w, rfl, h⟩, (comma w).mpr ⟨eq, fit⟩⟩

def Effect (a : Language) (first : Bool) (n : Nat) (xs : Bytes)
    (answer : core.result.Result Entry anna.prefix.Stop) : Prop :=
  ∀ t, Hit (Body a first n) xs t ↔
    match answer with
    | .Err .Cut => t = none
    | .Err .Foreign => False
    | .Ok (.End tail) => t = some tail
    | .Ok (.Item start) => Hit (More a n) start.val t

theorem entry_exact (limits : Writers.Limits src) (built : Built src s)
    (first : Bool) (n : Nat) (input : Input) :
    ∃ r, entry first input = ok r ∧ Effect (src.writes s) first n input.val r := by
  have positive := fun w h => present limits built (n := n) (w := w) h
  simp only [entry, core.slice.Slice.is_empty, bind_tc_ok, decide_eq_true_eq]
  cases eq : input.val with
  | nil =>
    have empty : input.length = 0 := by simp [Slice.length, eq]
    refine ⟨.Err .Cut, by simp [empty], ?_⟩
    rintro (_ | tail)
    · exact iff_of_true ⟨_, .inl rfl, List.nil_prefix, by simp⟩ rfl
    · refine iff_of_false ?_ (by simp)
      rintro ⟨w, h, fit⟩
      have zero := (List.append_eq_nil_iff.mp fit).1
      subst w
      cases first with
      | true => exact (positive _ (h.resolve_left (by simp))).1 rfl
      | false => simp [Body] at h
  | cons b xs =>
    have ne : input.length ≠ 0 := by simp [Slice.length, eq]
    have pos : 0 < input.val.length := by simp [eq]
    obtain ⟨d, get, val⟩ := spec_imp_exists (input.index_usize_spec 0#usize pos)
    have same : d = b := by simp [val, eq]
    clear val
    subst d
    obtain ⟨tail, drop, size⟩ := Search.remaining input 1#usize pos
    have suffix : tail.val = xs := by simpa [eq] using size
    simp only [ne, ite_false, get, drop, bind_tc_ok]
    by_cases end_ : b = 93#u8
    · subst b
      refine ⟨.Ok (.End tail), by simp, ?_⟩
      intro t
      rw [close xs t positive]
      constructor
      · rintro ⟨r, rfl, same⟩
        simp [Slice.eq_iff, same, suffix]
      · intro hit
        exact ⟨tail, hit, suffix⟩
    cases first with
    | true =>
      refine ⟨.Ok (.Item input), by simp [end_], ?_⟩
      intro t
      rw [item_iff n true end_]
      simp [eq]
    | false =>
      by_cases next : b = 44#u8
      · refine ⟨.Ok (.Item tail), by simp [next], ?_⟩
        intro t
        rw [item_iff n false end_]
        simp [next, suffix]
      · refine ⟨.Err .Foreign, by simp [end_, next], ?_⟩
        intro t
        rw [item_iff n false end_]
        simp [next]

/-- info: 'Anna.ListEntries.entry_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms entry_exact

end Anna.ListEntries
