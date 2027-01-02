import Anna.Slots

/-! Compose the const dispatch with size expansion and the bounded
    two-pass scanner. Both use the same stored kind and cached sizes. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open anna.prefix anna.wire
open Anna.Paths Anna.Nodes Anna.Construct Anna.Starts Anna.Leading

namespace Anna.Lookup

/-- The driver follows static references. A frame projects only the
    populated part of the scratch buffer. -/
structure Walk {S : Type} (src : Source S) where
  tables : S → Result Table
  slots : S → Result (Slice Size)
  follow : ∀ s, tables s = do
    let (next, set) ← (src.kind s).mark_head (src.size s) empty
    match next with
    | .Done => ok set
    | .Lengths w v => slots v >>= w.mark_lengths set
    | .Record fs => Carriers.firstField src tables fs.val

variable {S : Type} {src : Source S} {s : S} {l : Layout} {total : Size}
  {count : Std.U32} {d : Nat} {walk : Walk src}

def Indexed (walk : Walk src) : Prop :=
  ∀ ⦃d s l total count⦄, Built src d s l total count →
    ∃ slots, walk.slots s = ok slots ∧ Slots.Aligned src.ops s count slots

private theorem done (walk : Walk src) {kind : Kind S}
    (entry : Entry src s kind total count) (marks : Direct kind total l) :
    ∃ t, walk.tables s = ok t ∧ Exact l t := by
  obtain ⟨t, step, cells⟩ := marks
  refine ⟨t, ?_, cells⟩
  rw [walk.follow, entry.kind, entry.size, step]
  rfl

theorem table (sizes : Indexed walk) (built : Built src d s l total count) :
    ∃ t, walk.tables s = ok t ∧ Exact l t := by
  induction d generalizing s l total count with
  | zero => exact False.elim built
  | succ d ih =>
    cases built with
    | bytes entry _ => exact done walk entry (opaque_word S _)
    | literal entry _ => exact done walk entry (literal S _)
    | uint entry ord fit => exact done walk entry (uint S _ _ _ ord fit)
    | flags entry => exact done walk entry (flags S _ _)
    | counted entry live order bounds fit _ =>
      exact done walk entry (counted S _ _ live bounds ⟨order, fit⟩)
    | tagged entry family => exact done walk entry (Carriers.tagged family)
    | record entry parts _ =>
      obtain ⟨_, t, step, cells⟩ := Carriers.record (tables := walk.tables) parts
        (fun _ _ _ _ => ih)
      refine ⟨t, ?_, cells⟩
      rw [walk.follow, entry.kind, entry.size]
      exact step
    | @frame h _ v layout _ _ _ entry inner _ _ fit =>
      obtain ⟨slots, run, indexed⟩ := sizes inner
      obtain ⟨t, step, cells⟩ := Slots.frame h (certify inner) indexed fit
      refine ⟨t, ?_, cells⟩
      rw [walk.follow, entry.kind, entry.size]
      simp [Kind.mark_head, run, step]

/-- info: 'Anna.Lookup.table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms table

def Accepts (src : Source S) (s : S) (bytes : Slice Std.U8) : Prop :=
  ∃ answer, anna.paths.within src.ops s bytes (src.size s).max = ok answer ∧ answer ≠ .Foreign

theorem admits (built : Built src d s l total count) (input : Slice Std.U8) :
    Accepts src s input ↔ ∃ p xs, Encodes l true p xs ∧ input.val <+: xs := by
  obtain ⟨answer, run, whole, cut, bad⟩ := Construct.within built input (src.size s).max
  constructor
  · rintro ⟨other, call, ok⟩
    rw [run] at call
    cases call
    cases answer with
    | Whole =>
      obtain ⟨p, value, _⟩ := whole.mp rfl
      exact ⟨p, _, value, List.prefix_refl _⟩
    | Cut =>
      obtain ⟨xs, ⟨p, value, _⟩, pre, _⟩ := cut.mp rfl
      exact ⟨p, xs, value, pre⟩
    | Foreign => exact (ok rfl).elim
  · rintro ⟨p, xs, value, pre⟩
    have limit := Carriers.limit (certify built) value
    refine ⟨_, run, fun reject => bad.mp reject ?_⟩
    exact ⟨xs, ⟨p, value, by rw [(stored built).1]; exact limit⟩, pre⟩

/-- info: 'Anna.Lookup.admits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms admits

/-- A false bit rules out all nonempty inputs with that first byte.
    Every true bit supplies an actual one-byte whole value or strict cut. -/
theorem first_bytes (sizes : Indexed walk) (built : Built src d s l total count) :
    ∃ t, walk.tables s = ok t ∧
      (∀ input : Slice Std.U8, Accepts src s input →
        ∀ b xs, input.val = b :: xs → Marked t b) ∧
      ∀ b, Marked t b → ∀ input : Slice Std.U8, input.val = [b] → Accepts src s input := by
  obtain ⟨t, run, cells⟩ := table sizes built
  refine ⟨t, run, ?_, ?_⟩
  · intro input read b xs eq
    obtain ⟨p, _, value, ys, rfl⟩ := (admits built input).mp read
    rw [eq] at value
    exact (cells b).mpr ⟨p, xs ++ ys, value⟩
  · intro b bit input eq
    obtain ⟨p, ys, value⟩ := (cells b).mp bit
    exact (admits built input).mpr ⟨p, b :: ys, value, ys, by rw [eq]; rfl⟩

/-- info: 'Anna.Lookup.first_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms first_bytes

/-- Disjointness is both sound and complete for the first-byte test.
    A shared nonempty prefix can always be shortened to just its first byte. -/
theorem separate {v : S} {m : Layout} {body : Size} {n : Std.U32} {height : Nat}
    (sizes : Indexed walk) (left : Built src d s l total count) (right : Built src height v m body n) :
    ∃ r, (walk.tables s >>= fun a => walk.tables v >>= anna.first.disjoint a) = ok r ∧
      (r = true ↔ ∀ input : Slice Std.U8, input.val ≠ [] →
        ¬ (Accepts src s input ∧ Accepts src v input)) := by
  obtain ⟨a, readA, coverA, witnessA⟩ := first_bytes sizes left
  obtain ⟨b, readB, coverB, witnessB⟩ := first_bytes sizes right
  obtain ⟨r, run, exact_⟩ := disjoint_exact a b
  refine ⟨r, by simp [readA, readB, run], ?_⟩
  rw [exact_]
  constructor
  · rintro apart input ne ⟨x, y⟩
    cases eq : input.val with
    | nil => exact ne eq
    | cons c rest => exact apart c (coverA input x c rest eq) (coverB input y c rest eq)
  · intro exclusive c aHit bHit
    let input : Slice Std.U8 := ⟨[c], by simp; scalar_tac⟩
    exact exclusive input (by simp [input]) ⟨witnessA c aHit input rfl, witnessB c bHit input rfl⟩

/-- info: 'Anna.Lookup.separate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms separate
end Anna.Lookup
