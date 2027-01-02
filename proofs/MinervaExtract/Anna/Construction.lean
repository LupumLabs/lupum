import Anna.LeafBounds
import Anna.RecordBounds
import Anna.TagBounds
import Anna.Scratch

/-! Successful checks and matching stored nodes give the read and size
    certificates. Records and tags fold the extracted updates over lists.
    Rust supplies traversal, assembly and the recursive driver projections. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open anna.summary anna.wire
open Anna.Nodes Anna.Construct Anna.FrameBounds
open Anna.Paths Anna.Search

namespace Anna.Construction

variable {S : Type}

/-- One finite construction history. The same child may occur repeatedly. -/
inductive Made (src : Source S) (get : S → Summary) : S → Prop
  | leaf {s : S} (made : LeafBounds.Made src s (get s)) : Made src get s
  | frame {s v : S} {h : Length}
      (entry : Entry src s (.Frame h v) (get s).size (get s).limits.paths)
      (run : (get v).wrap h = ok (get s))
      (child : Made src get v) : Made src get s
  | record {s : S} {fields : Slice S}
      (entry : Entry src s (.Record fields) (get s).size (get s).limits.paths)
      (run : RecordBounds.record get fields.val = ok (get s))
      (children : ∀ f ∈ fields.val, Made src get f) : Made src get s
  | tagged {s : S} {cases : Slice (Std.U8 × S)}
      (entry : Entry src s (.Tagged cases) (get s).size (get s).limits.paths)
      (run : TagBounds.tagged get cases.val = ok (get s))
      (children : ∀ p ∈ cases.val, Made src get p.2) : Made src get s

variable {src : Source S} {get : S → Summary} {s : S}

theorem built (made : Made src get s) :
    Valid (get s) ∧ ∀ d, (get s).limits.wrappers.val < d →
      ∃ l, Built src d s l (get s).size (get s).limits.paths := by
  induction made with
  | leaf made =>
    refine ⟨(LeafBounds.built made 0).1, ?_⟩
    rintro (_ | d) height
    · omega
    · exact (LeafBounds.built made d).2
  | @frame s v h entry run _ ih =>
    obtain ⟨_, _, size, limits⟩ := (wrap_exact ih.1 h).accepted run
    refine ⟨⟨size, limits.valid⟩, ?_⟩
    rintro (_ | d) height
    · omega
    · have := limits.wrappers
      obtain ⟨l, child⟩ := ih.2 d (by omega)
      exact ⟨_, frame_built entry child ih.1.limits run⟩
  | @record s fs entry run _ ih =>
    have valid := fun f h => (ih f h).1
    have info := ((RecordBounds.record_exact valid).accepted run).2
    refine ⟨info.valid, ?_⟩
    rintro (_ | d) height
    · omega
    · apply RecordBounds.record_built entry _ valid run
      intro f mem
      have := info.above f mem
      exact (ih f mem).2 d (by omega)
  | @tagged s xs entry run _ ih =>
    have valid := fun p h => (ih p h).1
    have info := ((TagBounds.tagged_exact valid).accepted run).2
    refine ⟨info.valid, ?_⟩
    rintro (_ | d) height
    · omega
    · apply TagBounds.tagged_built entry _ valid run
      intro p mem
      have := info.above p mem
      exact (ih p mem).2 d (by omega)

/-- info: 'Anna.Construction.built' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms built

/-- At most 32 compound levels and one final leaf. -/
theorem certified (made : Made src get s) :
    ∃ l, Built src 33 s l (src.size s) (src.count s) ∧
      Certified src.ops s l (src.size s) (src.count s) ∧ (src.count s).val ≤ 256 := by
  obtain ⟨valid, all⟩ := built made
  obtain ⟨l, proof⟩ := all 33 (Nat.lt_succ_of_le valid.limits.wrappers)
  obtain ⟨size, count⟩ := stored proof
  rw [size, count]
  exact ⟨l, proof, certify proof, valid.limits.paths⟩

/-- info: 'Anna.Construction.certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms certified

theorem recognize (made : Made src get s) :
    ∃ l, Built src 33 s l (src.size s) (src.count s) ∧
      ∀ (input : Slice Std.U8) (cap : Std.Usize), ∃ answer,
      anna.paths.within src.ops s input cap = ok answer ∧ Exact (Values l cap.val) input.val answer := by
  obtain ⟨l, proof, _⟩ := certified made
  exact ⟨l, proof, Construct.within proof⟩

/-- info: 'Anna.Construction.recognize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms recognize

open Anna.Sizing Anna.Lookup

/-- On a single constructed root, every populated scratch slot agrees with runtime sizing. -/
theorem expand (driver : Driver src) (made : Made src get s) :
    ∃ out, driver.extend s Scratch.blank 0#usize 1#usize = ok out ∧ out.length = 256 ∧
      (∀ i, (src.count s).val ≤ i → out.val[i]? = Scratch.blank.val[i]?) ∧
      ∀ p : Std.U32, p.val < (src.count s).val →
        ∃ size, out.val[p.val]? = some size ∧ src.ops.size_on s p = ok (.Ok size) := by
  obtain ⟨_, proof, _, cap⟩ := certified made
  exact Scratch.expand driver proof cap

/-- info: 'Anna.Construction.expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms expand

/-- For a source of constructed nodes only the slot split remains in `Scratch.SliceView`. -/
theorem separate {driver : Driver src} {walk : Walk src}
    (made : ∀ v, Made src get v)
    (split : ∀ v out, driver.extend v Scratch.blank 0#usize 1#usize = ok out →
      (UScalar.cast .Usize (src.count v)).val ≤ out.length →
      ∃ slots, walk.slots v = ok slots ∧
        slots.val = out.val.take (UScalar.cast .Usize (src.count v)).val)
    (a b : S) :
    ∃ r, (walk.tables a >>= fun x => walk.tables b >>= anna.first.disjoint x) = ok r ∧
      (r = true ↔ ∀ input : Slice Std.U8, input.val ≠ [] →
        ¬ (Accepts src a input ∧ Accepts src b input)) := by
  have view : Scratch.SliceView driver walk := by
    refine ⟨?_, split⟩
    intro v
    obtain ⟨_, _, _, cap⟩ := certified (made v)
    exact cap
  obtain ⟨_, left, _⟩ := certified (made a)
  obtain ⟨_, right, _⟩ := certified (made b)
  exact Scratch.separate_at_first_byte view left right

/-- info: 'Anna.Construction.separate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms separate

end Anna.Construction
