import Anna.Counted
import Anna.Products
import Anna.Tags

/-! Close the scan and size contracts by induction on a finite layout.
    Recursion crosses the extraction boundary only at the three fields
    of View. The other premises are constructor invariants. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open anna.paths anna.prefix anna.wire
open Anna.Paths Anna.Search Anna.Nodes Anna.Encodings Anna.Selectors

namespace Anna.Construct

/-- The const walk and the runtime scanner see the same stored node. -/
structure Source (S : Type) where
  ops : Scan S
  kind : S → Kind S
  size : S → Size
  count : S → Std.U32
  delegates : ∀ s, View ops s (kind s) (size s) (count s)

structure Entry {S : Type} (src : Source S) (s : S) (k : Kind S) (t : Size)
    (n : Std.U32) : Prop where
  kind : src.kind s = k
  size : src.size s = t
  count : src.count s = n

theorem Entry.view {S : Type} {src : Source S} {s : S} {k : Kind S} {t : Size}
    {n : Std.U32} (entry : Entry src s k t n) : View src.ops s k t n := by
  rw [← entry.kind, ← entry.size, ← entry.count]
  exact src.delegates s

/-- info: 'Anna.Construct.Entry.view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Entry.view

/-- One shallow Rust dispatch, indexed by the grammar it implements. -/
inductive Layer {S : Type} (src : Source S) (child : Description S) : Description S where
  | bytes {s : S} {n : Std.Usize}
      (entry : Entry src s .Bytes (fixed n) 1#u32) (fit : n.val ≤ Routes.sliceMax.val) :
      Layer src child s (.field (Leaves.opaqueBytes n.val)) (fixed n) 1#u32
  | literal {s : S} {xs : Slice Std.U8}
      (entry : Entry src s (.Literal xs) (fixed xs.len) 1#u32)
      (fit : xs.len.val ≤ Routes.sliceMax.val) :
      Layer src child s (.field (Leaves.literal xs.val)) (fixed xs.len) 1#u32
  | uint {s : S} {w : Word} {lo hi : Std.U64}
      (entry : Entry src s (.Uint w lo hi) (fixed (width w)) 1#u32)
      (ord : lo.val ≤ hi.val) (fits : hi.val < 256 ^ (width w).val) :
      Layer src child s (.field (Leaves.unsigned w lo hi ord fits)) (fixed (width w)) 1#u32
  | flags {s : S} {w : Word} {mask : Std.U64}
      (entry : Entry src s (.Flags w mask) (fixed (width w)) 1#u32) :
      Layer src child s (.field (Leaves.flags w mask)) (fixed (width w)) 1#u32
  | counted {s : S} {w : Word} {p : Payload} {total size : Size}
      (entry : Entry src s (.Counted w p) total 1#u32) (live : Payloads.Live p)
      (ordered : size.min.val ≤ size.max.val) (bounds : Raised (width w).val size total)
      (fit : size.max.val < 256 ^ (width w).val) (bounded : total.max.val ≤ Routes.sliceMax.val) :
      Layer src child s (Counted.layout w p live size) total 1#u32
  | frame {h : Length} {s v : S} {l : Layout} {count : Std.U32} {total body : Size}
      (entry : Entry src s (.Frame h v) total count) (inner : child v l body count)
      (bounds : Raised (Encodings.bytes h) body total) (bounded : total.max.val ≤ Routes.sliceMax.val)
      (fit : body.max.val < 256 ^ (width h.word).val) :
      Layer src child s (Wrapped.frame h l) total count
  | record {s : S} {fields : Slice S} {l : Layout} {total : Size} {count : Std.U32}
      (entry : Entry src s (.Record fields) total count)
      (parts : Products.Chain child fields.val l total count.val)
      (fits : total.max.val ≤ Routes.sliceMax.val) :
      Layer src child s l total count
  | tagged {s : S} {xs : Slice (Std.U8 × S)} {label : Choices.Label} {ns : List Std.U32}
      {count : Std.U32} {total : Size}
      (entry : Entry src s (.Tagged xs) total count)
      (family : Choices.Family child xs.val label ns total count) :
      Layer src child s (Choices.layout (Choices.tags xs.val) ns label) total count

/-- Depth bounds the construction, independently of the size of any input. -/
def Built {S : Type} (src : Source S) : Nat → Description S
  | 0 => fun _ _ _ _ => False
  | d + 1 => Layer src (Built src d)

variable {S : Type} {src : Source S} {s : S} {l : Layout} {total : Size} {count : Std.U32}
  {d : Nat} {raw : Description S}

theorem fields {fs : List S} {n : Nat}
    (convert : ∀ v a b c, raw v a b c → Certified src.ops v a b c)
    (chain : Products.Chain raw fs l total n) :
    Products.Chain (Certified src.ops) fs l total n := by
  induction chain with
  | empty => exact .empty
  | cons x _ lo hi ih => exact .cons (convert _ _ _ _ x) ih lo hi

/-- info: 'Anna.Construct.fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fields

private theorem casesOf {xs : List (Std.U8 × S)} {label : Choices.Label} {ns : List Std.U32}
    (convert : ∀ v a b c, raw v a b c → Certified src.ops v a b c)
    (f : Choices.Family raw xs label ns total count) :
    Choices.Family (Certified src.ops) xs label ns total count := by
  refine ⟨f.unique, f.positive, f.sum, f.bounded, List.Forall₂.imp ?_ f.cases⟩
  rintro pair n ⟨size, child, bounds⟩
  exact ⟨size, convert _ _ _ _ child, bounds⟩

theorem stored (built : Built src d s l total count) :
    src.size s = total ∧ src.count s = count := by
  cases d with
  | zero => exact False.elim built
  | succ =>
    cases built <;> exact ⟨Entry.size (by assumption), Entry.count (by assumption)⟩

/-- info: 'Anna.Construct.stored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stored

theorem certify (built : Built src d s l total count) : Certified src.ops s l total count := by
  induction d generalizing s l total count with
  | zero => exact False.elim built
  | succ d ih =>
    cases built with
    | bytes entry fit => exact Leaves.opaque_read entry.view fit
    | literal entry fit => exact Leaves.literal_read entry.view fit
    | uint entry ord fit => exact Leaves.uint_read entry.view ord fit
    | flags entry => exact Leaves.flags_read entry.view
    | counted entry live ord bounds fit limit => exact Counted.certify entry.view live ord bounds fit limit
    | frame entry inner bounds limit fit => exact Wrapped.certify entry.view (ih inner) bounds limit fit
    | record entry parts fit => exact Products.certify entry.view (fields (fun _ _ _ _ => ih) parts) fit
    | tagged entry family => exact Tags.certify entry.view (casesOf (fun _ _ _ _ => ih) family)

/-- info: 'Anna.Construct.certify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms certify

theorem within (built : Built src d s l total count) (input : Slice Std.U8) (cap : Std.Usize) :
    ∃ answer, anna.paths.within src.ops s input cap = ok answer ∧
      Exact (Values l cap.val) input.val answer :=
  (certify built).within input cap

/-- info: 'Anna.Construct.within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms within

/-- No valid alternative can be lost by committing to the first hit. -/
theorem on_hit (built : Built src d s l total count) (input : Slice Std.U8) (cap : Std.Usize)
    {path : Std.U32} (inside : path.val < count.val)
    {size : Size} (sizeOn : src.ops.size_on s path = ok (.Ok size))
    (lo : size.min.val ≤ cap.val) {top : Std.Usize} (clip : top.val = min size.max.val cap.val) :
    ∃ loc, src.ops.scan s .Locate path { size with max := top } input = ok loc ∧
      (loc ≠ .Err .Foreign → ∃ check answer,
        src.ops.scan s .Verify path { size with max := top } input = ok check ∧
        finish check input.len = ok answer ∧ anna.paths.within src.ops s input cap = ok answer ∧
        Exact (Values l cap.val) input.val answer) :=
  Search.on_hit (certify built).search input cap inside sizeOn lo clip

/-- info: 'Anna.Construct.on_hit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms on_hit

end Anna.Construct
