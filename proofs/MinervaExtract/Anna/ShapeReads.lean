import Anna.Integers
import Anna.Writers

/-! A shape accepts a whole spelling with a remainder or a strict
    prefix. An unfinished integer has no digits yet. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open Anna.Paths Anna.Spellings Anna.Numerals
open Anna.Numbers (Digit)
open Anna.Integers (Input Reply Stopped)
open Anna.Search (Language comparable)

namespace Anna.ShapeReads

def Numeric : Language
  | [] => False
  | b :: _ => b.val = 45 ∨ Digit b

def Match (xs : Bytes) : Option Input → Language
  | none => fun word => xs <+: word ∧ xs.length < word.length ∧
      (Numeric word → xs = [] ∨ xs = [45#u8])
  | some tail => fun word => word ++ tail.val = xs ∧ (Numeric word → Stopped tail.val)

def Hit (a : Language) (xs : Bytes) (rest : Option Input) : Prop :=
  ∃ word, a word ∧ Match xs rest word

def Reads (a : Language) (xs : Bytes) (r : Reply) : Prop :=
  ∀ rest, r = .Ok rest ↔ Hit a xs rest

private theorem natural {limit : Nat} {ds : Bytes} (h : Natural limit ds) :
    ds ≠ [] ∧ ∀ d ∈ ds, Digit d := by
  rcases h with rfl | ⟨b, xs, rfl, lo, hi, digits, _⟩
  · simp [Digit]
  · exact ⟨by simp, List.forall_mem_cons.mpr ⟨⟨by omega, hi⟩, digits⟩⟩

private theorem decimal {signed : Bool} {ds : Bytes} (h : Integer signed ds) :
    Numeric ds ∧ ∀ d ∈ ds.tail, Digit d := by
  have pos {n : Nat} (valid : Natural n ds) :
      Numeric ds ∧ ∀ d ∈ ds.tail, Digit d := by
    obtain ⟨ne, digits⟩ := natural valid
    cases ds with
    | nil => exact (ne rfl).elim
    | cons b xs =>
      obtain ⟨lead, more⟩ := List.forall_mem_cons.mp digits
      exact ⟨Or.inr lead, more⟩
  cases signed with
  | false => exact pos h
  | true =>
    rcases h with whole | ⟨digits, rfl, good⟩
    · exact pos whole
    · exact ⟨Or.inl rfl, (natural (.inr good)).2⟩

private theorem short {signed : Bool} {xs : Bytes} :
    Hit (Integer signed) xs none ↔ xs = [] ∨ signed = true ∧ xs = [45#u8] := by
  constructor
  · rintro ⟨word, h, pre, _, permit⟩
    rcases permit (decimal h).1 with done | rfl
    · exact .inl done
    right
    cases signed with
    | true => exact ⟨rfl, rfl⟩
    | false =>
      obtain ⟨ys, rfl⟩ := pre
      have bad := (natural (limit := 2 ^ 64 - 1) h).2 45#u8 (by simp)
      simp [Digit] at bad
  · rintro (rfl | ⟨rfl, rfl⟩)
    · exact ⟨[48#u8], by cases signed <;> simp [Integer, Natural], by simp [Match]⟩
    · refine ⟨[45#u8, 49#u8], Or.inr ⟨_, rfl, _, [], rfl, ?_, ?_, ?_, ?_⟩, ?_⟩
      all_goals first | decide | simp [Match]

theorem integer {signed : Bool} {xs : Bytes} {r : Reply} (h : Integers.Reads signed xs r) :
    Reads (Integer signed) xs r := by
  intro rest
  cases rest with
  | none => exact h.cut_iff.trans short.symm
  | some tail =>
    rw [h.success_iff]
    constructor
    · rintro ⟨w, hw, eq, stop⟩
      exact ⟨w, hw, eq, fun _ => stop⟩
    · rintro ⟨w, hw, eq, stop⟩
      exact ⟨w, hw, eq, stop (decimal hw).1⟩

/-- info: 'Anna.ShapeReads.integer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms integer

variable {S F : Type} {src : Source S F} {s : S}

private theorem run {b : Std.U8} {xs : Bytes} (built : Built src s)
    (word : src.writes s (b :: xs)) (start : Numeric (b :: xs)) : ∀ d ∈ xs, Digit d := by
  induction built with
  | @node s k o shape stored fold spec live children ih =>
    have lead := ((sound (.node shape stored fold spec live children)).2 b).mpr ⟨xs, word⟩
    obtain ⟨_, get, eq⟩ := Tokens.opening src.cached k
    rw [stored] at get
    cases get
    rw [fold, eq] at lead
    rw [spec] at word
    cases k with
    | Count => exact (decimal (signed := false) word).2
    | Int => exact (decimal (signed := true) word).2
    | Nullable v =>
      rcases word with bad | ok
      · cases bad; simp [Numeric, Digit] at start
      exact ih v rfl ok
    | AnyOf vs =>
      obtain ⟨v, mem, good⟩ := word
      exact ih v mem good
    | Text | Hex | Bool | Name | Record | List =>
      simp only [Tokens.Starts] at lead
      simp only [Numeric, Digit] at start
      omega

/-- Only a digit can extend a complete writer spelling. -/
theorem extension (limits : Writers.Limits src) (built : Built src s)
    {x ds : Bytes} {d : Std.U8} (small : Syntax.Element x) (big : src.writes s (x ++ d :: ds)) :
    Numeric x ∧ Numeric (x ++ d :: ds) ∧ Digit d := by
  cases x with
  | nil => cases small
  | cons b xs =>
    have start := Syntax.extendible small (Writers.elements limits built big)
    exact ⟨start, start, run built big start _ (by simp)⟩

/-- info: 'Anna.ShapeReads.extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms extension

def Agrees (a : Language) (xs : Bytes) : Prop :=
  ∀ ⦃r t⦄, Hit a xs r → Hit a xs t → r = t

private theorem equal (limits : Writers.Limits src) (built : Built src s)
    {x y : Bytes} {a b : Input} (small : src.writes s x) (big : src.writes s y)
    (stop : Numeric x → Stopped a.val) (pre : x <+: y)
    (same : x ++ a.val = y ++ b.val) : a = b := by
  obtain ⟨(_ | ⟨d, ds⟩), rfl⟩ := pre
  · simp only [List.append_nil] at same
    exact Subtype.ext (List.append_cancel_left same)
  obtain ⟨num, _, digit⟩ := extension limits built (Writers.elements limits built small) big
  rw [List.append_assoc] at same
  have no := stop num
  rw [List.append_cancel_left same] at no
  exact ((show ¬ Digit d from no) digit).elim

private theorem no_cut (limits : Writers.Limits src) (built : Built src s)
    {xs : Bytes} {a : Input} (full : Hit (src.writes s) xs (some a))
    (cut : Hit (src.writes s) xs none) : False := by
  obtain ⟨x, whole, eq, _⟩ := full
  obtain ⟨y, more, pre, lt, sign⟩ := cut
  have elem := Writers.elements limits built whole
  have left : x <+: xs := ⟨a.val, eq⟩
  have start : Numeric y := by
    obtain ⟨(_ | ⟨d, ds⟩), rfl⟩ := left.trans pre
    · simp at lt
      exact (Nat.not_lt_of_ge left.length_le lt).elim
    · exact (extension limits built elem more).2.1
  rcases sign start with nil | minus
  · rw [nil] at left
    simp at left
    rw [left] at elem
    cases elem
  · rw [minus] at left
    cases x with
    | nil => cases elem
    | cons b bs =>
      obtain ⟨rfl, tail⟩ := List.cons_prefix_cons.mp left
      simp at tail
      subst bs
      simp [Syntax.Element, Atoms.Atom, Strings.Quoted, Atoms.truth, Atoms.falsity, Atoms.null_,
        Numbers.Decimal, Numbers.Optional, Numbers.Unsigned, Numbers.One] at elem

/-- The first match determines the result even if other alternatives
    also match the input. -/
theorem agreement (limits : Writers.Limits src) (built : Built src s) (xs : Bytes) :
    Agrees (src.writes s) xs := by
  rintro (_ | a) (_ | b) one two
  · rfl
  · exact (no_cut limits built two one).elim
  · exact (no_cut limits built one two).elim
  obtain ⟨x, left, eq, stop⟩ := one
  obtain ⟨y, right, eq', stop'⟩ := two
  apply congrArg some
  rcases comparable (show x <+: xs from ⟨_, eq⟩) (show y <+: xs from ⟨_, eq'⟩) with h | h
  · exact equal limits built left right stop h (eq.trans eq'.symm)
  · exact (equal limits built right left stop' h (eq'.trans eq.symm)).symm

/-- info: 'Anna.ShapeReads.agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms agreement

end Anna.ShapeReads
