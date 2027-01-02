import Anna.Alternatives
import Anna.Spellings
import Anna.NameHex

/-! A finite name set denotes the union of its quoted spellings.
    Duplicate entries do not affect either maximum. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open anna.common Anna.Search Anna.Pairs Anna.Spellings Anna.Quoted Anna.Routes

namespace Anna.Alternatives

structure Plain (s : Str) : Prop where
  text : Utf8.Text (raw s)
  plain : ∀ b ∈ raw s, Characters.Raw b
  fits : (raw s).length ≤ sliceMax.val

private theorem Plain.unquoted {s : Str} (h : Plain s) : quote ∉ raw s :=
  fun mem => (h.plain _ mem).2.1 rfl

def Valid (keys : Slice Str) : Prop := keys.val ≠ [] ∧ ∀ k ∈ keys.val, Plain k

def Enum (keys : Slice Str) : Language := fun xs => ∃ k ∈ keys.val, Names.Name (raw k) xs

theorem swap {a b : Language} {c : Common} (valid : Implements (both a b) c) :
    Implements (both b a) c := by
  obtain ⟨n, stored, exact_⟩ := valid
  exact ⟨n, stored, exact_.symm.congr (by simp [both, and_comm])⟩

/-- info: 'Anna.Alternatives.swap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms swap

private theorem enumerate {keys : Slice Str} (valid : Valid keys) (a : Language)
    (compare : Str → Result Common)
    (each : ∀ k, Plain k → ∃ c, compare k = ok c ∧ Implements (both (Names.Name (raw k)) a) c) :
    ∃ c, fold keys compare = ok c ∧ Implements (both (Enum keys) a) c := by
  obtain ⟨c, run, n, store, exact_⟩ := best keys valid.1 (fun k => both (Names.Name (raw k)) a)
    compare (fun k mem => each k (valid.2 k mem))
  refine ⟨c, run, n, store, exact_.congr ?_⟩
  intro xs ys
  constructor
  · rintro ⟨⟨k, mem, same⟩, value⟩
    exact ⟨k, mem, same, value⟩
  · rintro ⟨k, mem, same, value⟩
    exact ⟨⟨k, mem, same⟩, value⟩

theorem text {keys : Slice Str} (valid : Valid keys) (n : Std.Usize) :
    ∃ c, fold keys (fun x => Common.name_text x n) = ok c ∧
      Implements (both (Enum keys) (StringOf n.val)) c := by
  apply enumerate valid
  intro k plain
  exact Names.name_text k n plain.text plain.plain plain.fits

/-- info: 'Anna.Alternatives.text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms text

theorem hex {keys : Slice Str} (valid : Valid keys) (n : Std.Usize) :
    ∃ c, fold keys (fun x => Common.name_hex x n) = ok c ∧
      Implements (both (Enum keys) (Hex n.val)) c := by
  apply enumerate valid
  intro k plain
  exact Names.name_hex k n plain.unquoted plain.fits

/-- info: 'Anna.Alternatives.hex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hex

theorem names {xs ys : Slice Str} (left : Valid xs) (right : Valid ys) :
    ∃ c, fold xs (fun x => fold ys (fun y => Common.quoted x y)) = ok c ∧
      Implements (both (Enum xs) (Enum ys)) c := by
  apply enumerate left
  intro x px
  obtain ⟨c, run, impl⟩ := enumerate right (Names.Name (raw x)) (fun y => Common.quoted x y)
    (by
      intro y py
      obtain ⟨v, call, h⟩ := Names.quoted x y px.unquoted py.unquoted px.fits
      exact ⟨v, call, swap h⟩)
  exact ⟨c, run, swap impl⟩

/-- info: 'Anna.Alternatives.names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms names

end Anna.Alternatives
