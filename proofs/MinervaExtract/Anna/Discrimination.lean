import Anna.Admission
import Anna.Scratch

/-! Both format variants use a single first-byte table for every
    decision. Mixed separation needs no hypothesis on the JSON callback. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open anna.first anna.prefix
open Anna.Paths Anna.Construct Anna.Sizing Anna.Lookup Anna.Starts

namespace Anna.Discrimination

abbrev Accept := Slice Std.U8 → Prop

/-- The two arms of Format::first_bytes paired with Format::admits. -/
inductive Format : Result Table → Accept → Prop
  | binary {S : Type} {src : Source S} {s : S} {l : Layout} {n : Std.U32}
      {total : Size} {d : Nat} {driver : Driver src} {walk : Walk src}
      (view : Scratch.SliceView driver walk) (built : Built src d s l total n) :
      Format (walk.tables s) (Accepts src s)
  | json (mask : Std.U8) (limit : Std.Usize) (test : Admission.Callback) :
      Format (Rule.Json mask).table (fun input => Admission.check mask limit input test = ok true)

theorem first_bytes {table : Result Table} {accepts : Accept} (valid : Format table accepts) :
    ∃ t, table = ok t ∧ ∀ input, accepts input →
      ∀ b xs, input.val = b :: xs → Marked t b := by
  cases valid with
  | binary view built =>
    obtain ⟨t, run, sound, _⟩ := Lookup.first_bytes (Scratch.indexed view) built
    exact ⟨t, run, sound⟩
  | json mask limit test =>
    obtain ⟨t, run, cells⟩ := Heads.json_table mask
    refine ⟨t, run, ?_⟩
    intro input yes b xs eq
    have allowed := ((Admission.admits_iff mask limit input test).mp yes).1
    exact (cells b).mpr (allowed.2 b xs eq)

/-- info: 'Anna.Discrimination.first_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms first_bytes

theorem separate_at_first_byte {a b : Result Table} {p q : Accept}
    (left : Format a p) (right : Format b q) :
    ∃ r, (a >>= fun x => b >>= disjoint x) = ok r ∧
      (r = true → ∀ input, input.val ≠ [] → ¬ (p input ∧ q input)) := by
  obtain ⟨x, runX, xmarked⟩ := first_bytes left
  obtain ⟨y, runY, ymarked⟩ := first_bytes right
  obtain ⟨r, run, iff⟩ := disjoint_exact x y
  refine ⟨r, by simp [runX, runY, run], ?_⟩
  rintro yes input ne ⟨hp, hq⟩
  cases eq : input.val with
  | nil => exact ne eq
  | cons c xs => exact iff.mp yes c (xmarked input hp c xs eq) (ymarked input hq c xs eq)

/-- info: 'Anna.Discrimination.separate_at_first_byte' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms separate_at_first_byte

end Anna.Discrimination
