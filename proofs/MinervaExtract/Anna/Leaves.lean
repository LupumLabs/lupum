import Anna.Nodes
import Anna.Fields
import Anna.Prefixes

/-! The four fixed-width arms of the binary dispatch. Only a literal
    can defer a check until the verify pass. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open anna.paths anna.wire Anna.Paths Anna.Search Anna.Nodes Anna.Encodings

namespace Anna.Leaves

def opaqueBytes (n : Nat) : Field :=
  ⟨n, fun _ => True, fun _ => True, fun _ => id, List.replicate n 0#u8, List.length_replicate, trivial⟩

def literal (xs : Bytes) : Field :=
  ⟨xs.length, fun ys => ys = xs, fun _ => True, fun _ _ => trivial, xs, rfl, rfl⟩

def unsigned (w : Word) (lo hi : Std.U64) (ord : lo.val ≤ hi.val)
    (fits : hi.val < 256 ^ (width w).val) : Field where
  width := (width w).val
  verify := fun xs => lo.val ≤ amount w xs ∧ amount w xs ≤ hi.val
  locate := fun xs => lo.val ≤ amount w xs ∧ amount w xs ≤ hi.val
  erase _ := id
  inhabited := by
    obtain ⟨xs, size, value⟩ := spell w hi.val fits
    exact ⟨xs, size, by rw [value]; exact ⟨ord, le_rfl⟩⟩

def flags (w : Word) (mask : Std.U64) : Field where
  width := (width w).val
  verify := fun xs => Flags.Allowed (amount w xs) mask.val
  locate := fun xs => Flags.Allowed (amount w xs) mask.val
  erase _ := id
  inhabited := by
    obtain ⟨xs, size, value⟩ := spell w 0 (by positivity)
    exact ⟨xs, size, by rw [value, ← Flags.mask_eq]; simp⟩

private def WordsOf (f : Field) (pass : Pass) : Language :=
  Fields.Fixed f.width (if checks pass then f.verify else f.locate)

private theorem leaf {S : Type} {ops : Scan S} {s : S} {k : Kind S} {n : Std.Usize}
    (view : View ops s k (fixed n) 1#u32) (fit : n.val ≤ Routes.sliceMax.val)
    (f : Field) (len : f.width = n.val)
    (call : ∀ pass input, ∃ r, k.scan ops (fixed n) 1#u32 pass 0#u32 (fixed n) input = ok r ∧
      Reads (WordsOf f pass) input.val r) :
    Certified ops s (.field f) (fixed n) 1#u32 := by
  refine ⟨view.paths, by decide, ⟨le_rfl, fit⟩, ?_, ?_⟩
  · intro p xs good
    rw [Encodes] at good
    rw [good.1]
    decide
  intro p lt
  have zero : p = 0#u32 := by rw [UScalar.eq_equiv]; scalar_tac
  subst p
  refine ⟨fixed n, ?_, ⟨le_rfl, le_rfl, fun _ => rfl⟩, ⟨le_rfl, ?_⟩, ?_⟩
  · rw [view.sizes]
    simp [Kind.size_on]
  · intro m
    simp only [fixed, Budgets.Contains]
    constructor
    · intro h
      obtain ⟨xs, hw, valid⟩ := f.inhabited
      exact ⟨xs, ⟨rfl, hw, valid⟩, by omega⟩
    · rintro ⟨xs, ⟨_, hw, _⟩, rfl⟩
      omega
  · intro pass budget input a b c
    change n.val ≤ budget.min.val at a
    change budget.max.val ≤ n.val at c
    have eq : budget = fixed n := interval_eq (show budget.min.val = n.val by omega)
      (show budget.max.val = n.val by omega)
    subst budget
    rw [view.read]
    obtain ⟨r, run, valid⟩ := call pass input
    refine ⟨r, run, ?_⟩
    have same : WordsOf f pass = fun xs =>
        Encodes (.field f) (checks pass) (0#u32).val xs ∧ Budgets.Contains (fixed n) xs.length := by
      funext xs
      apply propext
      cases pass <;>
        simp only [WordsOf, Fields.Fixed, checks, Encodes, Budgets.Contains, fixed, len, ite_true,
          Bool.false_eq_true, ite_false] <;>
        exact ⟨fun h => ⟨⟨rfl, h⟩, by omega⟩, fun h => h.1.2⟩
    rwa [same] at valid

private theorem small (w : Word) : (width w).val ≤ Routes.sliceMax.val := by
  apply (word w).2.2.2.trans
  rw [Routes.slice_max]
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide

private theorem any_bytes (n : Nat) :
    Fields.Fixed n (fun _ => True) = fun xs => xs.length = n := by
  funext xs
  simp [Fields.Fixed]

theorem opaque_read {S : Type} {ops : Scan S} {s : S} {n : Std.Usize}
    (view : View ops s .Bytes (fixed n) 1#u32) (fit : n.val ≤ Routes.sliceMax.val) :
    Certified ops s (.field (opaqueBytes n.val)) (fixed n) 1#u32 := by
  apply leaf view fit _ rfl
  intro pass input
  simpa [Kind.scan, fixed, WordsOf, opaqueBytes, any_bytes] using Fields.take_read n input

/-- info: 'Anna.Leaves.opaque_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms opaque_read

theorem literal_read {S : Type} {ops : Scan S} {s : S} {xs : Slice Std.U8}
    (view : View ops s (.Literal xs) (fixed xs.len) 1#u32)
    (fit : xs.len.val ≤ Routes.sliceMax.val) :
    Certified ops s (.field (literal xs.val)) (fixed xs.len) 1#u32 := by
  apply leaf view fit _ rfl
  intro pass input
  cases pass with
  | Locate =>
    simpa [Kind.scan, fixed, WordsOf, literal, any_bytes, checks] using
      Fields.take_read xs.len input
  | Verify =>
    have eq : WordsOf (literal xs.val) .Verify = fun ys => ys = xs.val := by
      funext ys
      apply propext
      simp [WordsOf, Fields.Fixed, checks, literal]
      exact fun h => congrArg List.length h
    rw [eq]
    simpa [Kind.scan] using Prefixes.literal_read xs input

/-- info: 'Anna.Leaves.literal_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms literal_read

theorem uint_read {S : Type} {ops : Scan S} {s : S} {w : Word} {lo hi : Std.U64}
    (view : View ops s (.Uint w lo hi) (fixed (width w)) 1#u32)
    (ord : lo.val ≤ hi.val) (fits : hi.val < 256 ^ (width w).val) :
    Certified ops s (.field (unsigned w lo hi ord fits)) (fixed (width w)) 1#u32 := by
  apply leaf view (small w) _ rfl
  intro pass input
  obtain ⟨hw, hl, pos, upper⟩ := word w
  simpa [Kind.scan, hw, hl, WordsOf, unsigned, amount] using
    Fields.uint_read (little w) (width w) input lo hi pos upper ord fits

/-- info: 'Anna.Leaves.uint_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms uint_read

theorem flags_read {S : Type} {ops : Scan S} {s : S} {w : Word} {mask : Std.U64}
    (view : View ops s (.Flags w mask) (fixed (width w)) 1#u32) :
    Certified ops s (.field (flags w mask)) (fixed (width w)) 1#u32 := by
  apply leaf view (small w) _ rfl
  intro pass input
  obtain ⟨hw, hl, pos, upper⟩ := word w
  simpa [Kind.scan, hw, hl, WordsOf, flags, amount] using
    Fields.flag_read (little w) (width w) input mask pos upper

/-- info: 'Anna.Leaves.flags_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms flags_read

end Anna.Leaves
