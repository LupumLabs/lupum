import Anna.Tokens
import Anna.NameText
import Anna.ListGrammar
import Anna.Numerals

/-! Opening bytes of concrete compact JSON values. Object members occur
    in declaration order. Skipping a field emits no comma. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open anna.kind Anna.Paths Anna.Search Anna.Numerals Anna.Quoted

namespace Anna.Spellings

variable {S F : Type}

structure Source (S F : Type) where
  kind : S → Kind S F
  cached : S → Std.U8
  key : F → Str
  field : F → S
  required : F → Bool
  writes : S → Language

def raw (key : Str) : Bytes := (show Slice Std.U8 from key).val

def Members (src : Source S F) : List F → Bool → Language
  | [], _ => fun xs => xs = [125#u8]
  | f :: fs, comma => fun xs =>
    (src.required f = false ∧ Members src fs comma xs) ∨
    ∃ v rest, src.writes (src.field f) v ∧ Members src fs true rest ∧
      xs = (if comma then [44#u8] else []) ++ wrap (raw (src.key f)) ++ 58#u8 :: (v ++ rest)

def Values (src : Source S F) : Kind S F → Language
  | .Text n => StringOf n.val
  | .Hex n => Hex n.val
  | .Name names => fun xs => ∃ key ∈ names.val, Names.Name (raw key) xs
  | .Bool => BoolWord
  | .Count => Integer false
  | .Int => Integer true
  | .List n v => Lists.ListOf (src.writes v) n.val
  | .Record fs => fun xs => ∃ rest, xs = 123#u8 :: rest ∧ Members src fs.val false rest
  | .Nullable v => fun xs => xs = [110#u8, 117#u8, 108#u8, 108#u8] ∨ src.writes v xs
  | .AnyOf vs => fun xs => ∃ v ∈ vs.val, src.writes v xs

def Child (src : Source S F) : Kind S F → S → Prop
  | .Record fs, v => ∃ f ∈ fs.val, src.field f = v
  | .List _ x, v | .Nullable x, v => x = v
  | .AnyOf vs, v => v ∈ vs.val
  | _, _ => False

def Populated : Kind S F → Prop
  | .Name keys => keys.val ≠ []
  | .AnyOf vs => vs.val ≠ []
  | _ => True

/-- A finite shape with nonempty choices, the const fold of child masks
    and the writer language specified by its fields and children. -/
inductive Built (src : Source S F) : S → Prop
  | node {s : S} {k : Kind S F} {o : Opening S}
      (shape : src.kind s = k) (stored : k.opening = ok o)
      (fold : src.cached s = Tokens.resolve src.cached o)
      (spec : src.writes s = Values src k) (live : Populated k)
      (children : ∀ v, Child src k v → Built src v) : Built src s

def Leads (a : Language) (b : Std.U8) : Prop := ∃ xs, a (b :: xs)

def Sound (src : Source S F) (s : S) : Prop :=
  (∃ b, Leads (src.writes s) b) ∧ ∀ b, Tokens.Allows (src.cached s) b ↔ Leads (src.writes s) b

private theorem natural (n : Nat) (large : 9 ≤ n) (b : Std.U8) :
    Leads (Natural n) b ↔ 48 ≤ b.val ∧ b.val ≤ 57 := by
  constructor
  · rintro ⟨xs, eq | ⟨d, tail, eq, lo, hi, _⟩⟩
    · cases eq
      decide
    · cases eq
      exact ⟨by omega, hi⟩
  · rintro ⟨lo, hi⟩
    by_cases zero : b.val = 48
    · have eq : b = 48#u8 := by rw [UScalar.eq_equiv]; exact zero
      exact ⟨[], .inl (by rw [eq])⟩
    · refine ⟨[], .inr ⟨b, [], rfl, by omega, hi, by simp, ?_⟩⟩
      simp [value]
      omega

private theorem integer (b : Std.U8) :
    Leads (Integer true) b ↔ b.val = 45 ∨ 48 ≤ b.val ∧ b.val ≤ 57 := by
  have pos := natural (2 ^ 63 - 1) (by decide) b
  constructor
  · rintro ⟨xs, h⟩
    change Natural _ (b :: xs) ∨ _ at h
    rcases h with nonneg | ⟨ds, eq, _⟩
    · exact .inr (pos.mp ⟨xs, nonneg⟩)
    · cases eq
      exact .inl rfl
  · rintro (neg | digits)
    · have eq : b = 45#u8 := by rw [UScalar.eq_equiv]; exact neg
      subst b
      exact ⟨[49#u8], .inr ⟨_, rfl, 49#u8, [], rfl, by decide, by decide,
        by simp, by decide⟩⟩
    · obtain ⟨xs, h⟩ := pos.mpr digits
      exact ⟨xs, .inl h⟩

private theorem list (a : Language) (n : Nat) (b : Std.U8) :
    Leads (Lists.ListOf a n) b ↔ b.val = 91 := by
  cases n with
  | zero => simp [Leads, Lists.ListOf, UScalar.eq_equiv]
  | succ n =>
    constructor
    · rintro ⟨xs, eq | ⟨_, _, _, _, eq⟩⟩ <;> cases eq <;> rfl
    · intro h
      have eq : b = 91#u8 := by rw [UScalar.eq_equiv]; exact h
      exact ⟨[93#u8], .inl (by rw [eq])⟩

theorem members (src : Source S F) (fs : List F)
    (live : ∀ f ∈ fs, ∃ v, src.writes (src.field f) v) (comma : Bool) :
    ∃ xs, Members src fs comma xs := by
  induction fs generalizing comma with
  | nil => exact ⟨_, rfl⟩
  | cons f fs ih =>
    obtain ⟨v, hv⟩ := live f (by simp)
    obtain ⟨ys, hy⟩ := ih (fun g m => live g (by simp [m])) true
    exact ⟨_, .inr ⟨v, ys, hv, hy, rfl⟩⟩

/-- info: 'Anna.Spellings.members' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms members

private theorem starts {src : Source S F} {k : Kind S F}
    (live : Populated k) (ih : ∀ v, Child src k v → Sound src v) (b : Std.U8) :
    Tokens.Starts (fun v => Tokens.Allows (src.cached v)) k b ↔ Leads (Values src k) b := by
  cases k with
  | Text n =>
    constructor
    · intro eq
      exact ⟨[34#u8], (by rw [UScalar.eq_equiv]; exact eq), .close⟩
    · rintro ⟨xs, h, _⟩
      rw [h]
      rfl
  | Hex n =>
    constructor
    · intro eq
      have same : b = 34#u8 := by rw [UScalar.eq_equiv]; exact eq
      let ds := List.replicate n.val 48#u8
      refine ⟨ds ++ [34#u8], ds, ?_, List.length_replicate, by rw [same]; rfl⟩
      intro d mem
      have : d = 48#u8 := (List.mem_replicate.mp mem).2
      rw [this]
      exact .inl (by decide)
    · rintro ⟨xs, ds, _, _, eq⟩
      cases eq
      rfl
  | Name keys =>
    constructor
    · intro eq
      have same : b = 34#u8 := by rw [UScalar.eq_equiv]; exact eq
      obtain ⟨key, mem⟩ := List.exists_mem_of_ne_nil keys.val live
      exact ⟨raw key ++ [34#u8], key, mem, by rw [same]; rfl⟩
    · rintro ⟨xs, key, _, eq⟩
      cases eq
      rfl
  | Bool =>
    simp [Tokens.Starts, Values, Leads, BoolWord, exists_or, UScalar.eq_equiv, or_comm]
  | Count => exact (natural (2 ^ 64 - 1) (by decide) b).symm
  | Int => exact (integer b).symm
  | List n v => exact (list (src.writes v) n.val b).symm
  | Record fs =>
    constructor
    · intro eq
      have same : b = 123#u8 := by rw [UScalar.eq_equiv]; exact eq
      obtain ⟨tail, body⟩ := members src fs.val (by
        intro f mem
        obtain ⟨d, ys, w⟩ := (ih _ ⟨f, mem, rfl⟩).1
        exact ⟨d :: ys, w⟩) false
      exact ⟨tail, tail, by rw [same], body⟩
    · rintro ⟨xs, rest, eq, _⟩
      cases eq
      rfl
  | Nullable v =>
    rw [Tokens.Starts, (ih v rfl).2]
    simp [Values, Leads, exists_or, UScalar.eq_equiv]
  | AnyOf vs =>
    constructor
    · rintro ⟨v, mem, hit⟩
      obtain ⟨xs, h⟩ := (ih v mem).2 b |>.mp hit
      exact ⟨xs, v, mem, h⟩
    · rintro ⟨xs, v, mem, h⟩
      exact ⟨v, mem, ((ih v mem).2 b).mpr ⟨xs, h⟩⟩

private theorem inhabited {src : Source S F} {k : Kind S F}
    (live : Populated k) (ih : ∀ v, Child src k v → Sound src v) :
    ∃ b, Tokens.Starts (fun v => Tokens.Allows (src.cached v)) k b := by
  cases k with
  | Text _ | Hex _ | Name _ => exact ⟨34#u8, rfl⟩
  | Bool => exact ⟨102#u8, .inl rfl⟩
  | Count => exact ⟨48#u8, by simp [Tokens.Starts]⟩
  | Int => exact ⟨45#u8, .inl rfl⟩
  | List _ _ => exact ⟨91#u8, rfl⟩
  | Record _ => exact ⟨123#u8, rfl⟩
  | Nullable _ => exact ⟨110#u8, .inl rfl⟩
  | AnyOf vs =>
    obtain ⟨v, mem⟩ := List.exists_mem_of_ne_nil vs.val live
    obtain ⟨b, valid⟩ := (ih v mem).1
    exact ⟨b, v, mem, ((ih v mem).2 b).mpr valid⟩

theorem sound {src : Source S F} {s : S} (built : Built src s) : Sound src s := by
  induction built with
  | @node s k o _ stored fold spec live _ ih =>
    obtain ⟨p, run, iff⟩ := Tokens.opening src.cached k
    rw [stored] at run
    cases run
    obtain ⟨b, ok⟩ := inhabited live ih
    unfold Sound
    rw [spec, fold]
    exact ⟨⟨b, (starts live ih b).mp ok⟩, fun d => (iff d).trans (starts live ih d)⟩

/-- info: 'Anna.Spellings.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sound

/-- A true entry witnesses a concrete spelling, even for nested unions. -/
theorem first_bytes {src : Source S F} {s : S} (built : Built src s) :
    ∃ t, (anna.first.Rule.Json (src.cached s)).table = ok t ∧
      ∀ b, Starts.Marked t b ↔ Leads (src.writes s) b := by
  obtain ⟨t, run, cells⟩ := Heads.json_table (src.cached s)
  exact ⟨t, run, fun b => (cells b).trans ((sound built).2 b)⟩

/-- info: 'Anna.Spellings.first_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms first_bytes

end Anna.Spellings
