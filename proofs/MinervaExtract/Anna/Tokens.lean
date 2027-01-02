import Anna.Heads

/-! A shallow JSON shape either names its opening tokens outright or
    combines the cached classes of its children. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open anna.kind Anna.Heads

namespace Anna.Tokens

variable {S F : Type}

def Allows (mask b : Std.U8) : Prop := ∃ i, mask.val.testBit i ∧ Token b.val i

def resolve (stored : S → Std.U8) : Opening S → Std.U8
  | .Known mask => mask
  | .Nullable mask v => mask ||| stored v
  | .Alternatives vs => vs.val.foldl (fun m v => m ||| stored v) 0#u8

def Starts (child : S → Std.U8 → Prop) (k : Kind S F) (b : Std.U8) : Prop :=
  match k with
  | .Text _ | .Hex _ | .Name _ => b.val = 34
  | .Bool => b.val = 102 ∨ b.val = 116
  | .Count => 48 ≤ b.val ∧ b.val ≤ 57
  | .Int => b.val = 45 ∨ 48 ≤ b.val ∧ b.val ≤ 57
  | .List .. => b.val = 91
  | .Record _ => b.val = 123
  | .Nullable v => b.val = 110 ∨ child v b
  | .AnyOf vs => ∃ v ∈ vs.val, child v b

private theorem union (x y b : Std.U8) :
    Allows (x ||| y) b ↔ Allows x b ∨ Allows y b := by
  simp only [Allows, UScalar.val_or, Nat.testBit_or, Bool.or_eq_true, or_and_right, exists_or]

private theorem choices (stored : S → Std.U8) (vs : List S) (init b : Std.U8) :
    Allows (vs.foldl (fun m v => m ||| stored v) init) b ↔
      Allows init b ∨ ∃ v ∈ vs, Allows (stored v) b := by
  induction vs generalizing init with
  | nil => simp
  | cons v vs ih => simp [ih, union, or_assoc]

private theorem bit (m b : Std.U8) (i : Nat) (val : m.val = 2 ^ i) :
    Allows m b ↔ Token b.val i := by
  simp [Allows, val, Nat.testBit_two_pow]

theorem opening (stored : S → Std.U8) (k : Kind S F) :
    ∃ o, k.opening = ok o ∧
      ∀ b, Allows (resolve stored o) b ↔ Starts (fun v => Allows (stored v)) k b := by
  cases k with
  | Text _ | Hex _ | Name _ =>
    refine ⟨.Known 1#u8, rfl, fun b => ?_⟩
    simp [resolve, bit 1#u8 b 0 rfl, Starts, Token]
  | Bool =>
    refine ⟨.Known 2#u8, rfl, fun b => ?_⟩
    simp [resolve, bit 2#u8 b 1 rfl, Starts, Token]
  | Count =>
    refine ⟨.Known 4#u8, rfl, fun b => ?_⟩
    simp [resolve, bit 4#u8 b 2 rfl, Starts, Token]
  | Int =>
    refine ⟨.Known (8#u8 ||| 4#u8), rfl, fun b => ?_⟩
    rw [resolve, union, bit 8#u8 b 3 rfl, bit 4#u8 b 2 rfl]
    simp [Starts, Token]
  | List _ _ =>
    refine ⟨.Known 16#u8, rfl, fun b => ?_⟩
    simp [resolve, bit 16#u8 b 4 rfl, Starts, Token]
  | Record _ =>
    refine ⟨.Known 32#u8, rfl, fun b => ?_⟩
    simp [resolve, bit 32#u8 b 5 rfl, Starts, Token]
  | Nullable v =>
    refine ⟨.Nullable 64#u8 v, rfl, fun b => ?_⟩
    rw [resolve, union, bit 64#u8 b 6 rfl]
    simp [Starts, Token]
  | AnyOf vs =>
    refine ⟨.Alternatives vs, rfl, fun b => ?_⟩
    rw [resolve, choices]
    simp [Starts, Allows, show (0#u8).val = 0 by rfl]

/-- info: 'Anna.Tokens.opening' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms opening

end Anna.Tokens
