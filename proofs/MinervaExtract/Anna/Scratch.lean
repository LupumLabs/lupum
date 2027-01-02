import Anna.Sizing

/-! All 256 slots start at [0, 0]. Only populated slots are
    passed to the word projection. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open anna.prefix anna.paths
open Anna.Paths Anna.Nodes Anna.Routes Anna.Expansion Anna.Columns
open Anna.Construct Anna.Sizing Anna.Lookup

namespace Anna.Scratch

def blank : Sizes := ⟨List.replicate 256 (fixed 0#usize), by rw [List.length_replicate]; scalar_tac⟩

private theorem length_blank : blank.length = 256 := List.length_replicate

private theorem first : blank.val[0]? = some (fixed 0#usize) := rfl

private theorem ready {peak : Nat} (fit : peak ≤ sliceMax.val) :
    Ready blank 0 1 peak := by
  intro j small
  have zero : j = 0 := by omega
  exact ⟨fixed 0#usize, by rw [zero, Nat.zero_add]; exact first, by simp [Bounded, fixed], by simpa [fixed]⟩

variable {S : Type} {src : Source S} {s : S} {l : Layout} {total : Size}
  {n : Std.U32} {d : Nat}

/-- The slot at path p is precisely the result of the runtime size query.
    Outside the populated region the initial intervals are unchanged. -/
theorem expand (driver : Driver src) (built : Built src d s l total n) (fit : n.val ≤ 256) :
    ∃ out, driver.extend s blank 0#usize 1#usize = ok out ∧ out.length = 256 ∧
      (∀ i, n.val ≤ i → out.val[i]? = blank.val[i]?) ∧
      ∀ p : Std.U32, p.val < n.val →
        ∃ size, out.val[p.val]? = some size ∧ src.ops.size_on s p = ok (.Ok size) := by
  have good := certify built
  obtain ⟨out, run, full⟩ := correct driver built blank 0#usize 1#usize
    (by simpa [length_blank]) (ready good.bounded.2)
  change Expanded blank out 0 1 n.val (Widths l) at full
  refine ⟨out, run, full.1.trans length_blank, ?_, ?_⟩
  · intro i hi
    exact full.2.1 i (.inr (by simpa))
  intro p inside
  obtain ⟨r, call, bound, span, _⟩ := good.path p inside
  refine ⟨r, Expansion.unique ⟨span.1, bound.high.trans good.bounded.2⟩ ?_, call⟩
  intro k
  have empty (x : Nat) : Cell blank 0 x ↔ x = 0 := by
    simp [Cell, first, Budgets.Contains, fixed]
  have hit := full.2.2 p.val inside 0 (by decide) k
  rw [span.2 k]
  simpa [empty, Widths, eq_comm] using hit

/-- info: 'Anna.Scratch.expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms expand

/-- The only remaining buffer projections are the constructor's path
    limit and the driver's split at the path count. -/
structure SliceView {S : Type} {src : Source S} (driver : Driver src) (walk : Walk src) : Prop where
  capacity : ∀ s, (src.count s).val ≤ 256
  split : ∀ s out, driver.extend s blank 0#usize 1#usize = ok out →
    (UScalar.cast .Usize (src.count s)).val ≤ out.length →
    ∃ slots, walk.slots s = ok slots ∧
      slots.val = out.val.take (UScalar.cast .Usize (src.count s)).val

variable {driver : Driver src} {walk : Walk src}

theorem indexed (view : SliceView driver walk) : Indexed walk := by
  intro d s l total n built
  have count := (stored built).2
  have fit : n.val ≤ 256 := by rw [← count]; exact view.capacity s
  obtain ⟨out, run, length, _, exact_⟩ := expand driver built fit
  have cast : (UScalar.cast .Usize (src.count s)).val = n.val := by
    rw [count]
    exact UScalar.cast_val_mod_pow_greater_numBits_eq .Usize n (by simp)
  obtain ⟨slots, read, shape⟩ := view.split s out run (by omega)
  rw [cast] at shape
  refine ⟨slots, read, ⟨?_, ?_⟩⟩
  · rw [shape, List.length_take, min_eq_left (fit.trans_eq length.symm)]
  · intro p inside
    rw [shape, List.getElem?_take_of_lt inside]
    exact exact_ p inside

/-- info: 'Anna.Scratch.indexed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms indexed

/-- The two const tables and both runs of the bounded binary scanner
    use a common source. No hypothesis about their agreement is needed. -/
theorem separate_at_first_byte (view : SliceView driver walk)
    {v : S} {m : Layout} {body : Size} {count : Std.U32} {height : Nat}
    (left : Built src d s l total n) (right : Built src height v m body count) :
    ∃ r, (walk.tables s >>= fun a => walk.tables v >>= anna.first.disjoint a) = ok r ∧
      (r = true ↔ ∀ input : Slice Std.U8, input.val ≠ [] →
        ¬ (Accepts src s input ∧ Accepts src v input)) :=
  Lookup.separate (indexed view) left right

/-- info: 'Anna.Scratch.separate_at_first_byte' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms separate_at_first_byte

end Anna.Scratch
