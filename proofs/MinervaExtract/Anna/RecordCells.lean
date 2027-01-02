import Anna.RecordMembers

/-! Every pair of suffixes either writes both leading members,
    skips the left field, or skips the right field. Skips can
    overlap and preserve the comma state. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open anna.common Anna.Paths Anna.Pairs Anna.Spellings Anna.RecordMembers
open Anna.Overlap (sat_one)

namespace Anna.RecordCells

variable {S F : Type} {src : Source S F} {xs ys : List F}
    {r s : Bool → Outputs} {a : anna.table.Fields}

private def extra (r : Bool → Outputs) (enabled : Bool) (s : Bool → Outputs) :=
  fun flag x y => r flag x y ∨ enabled = true ∧ s flag x y

private theorem congr {c : Common} {u v : Outputs} (h : Implements u c)
    (iff : ∀ i j, v i j ↔ u i j) : Implements v c := by
  obtain ⟨_, stored, exact_⟩ := h
  exact ⟨_, stored, exact_.congr iff⟩

def Available (row : Slice anna.table.Fields) (index : Result Std.Usize)
    (r : Bool → Outputs) : Prop :=
  ∃ i v, index = ok i ∧ row.index_usize i = ok v ∧ Stores r v

private def attempt (start : anna.table.Fields) (flag : Bool)
    (row : Slice anna.table.Fields) (index : Result Std.Usize) :=
  if flag then do
    let i ← index
    let other ← row.index_usize i
    start.or other
  else ok start

private theorem skip (start : Stores r a) (opt : Bool)
    {row : Slice anna.table.Fields} {index : Result Std.Usize}
    (other : opt = true → Available row index s) :
    ∃ c, attempt a opt row index = ok c ∧ Stores (extra r opt s) c := by
  cases opt with
  | false =>
    refine ⟨a, rfl, congr start.first ?_, congr start.later ?_⟩ <;> simp [extra]
  | true =>
    obtain ⟨i, v, found, get, seen⟩ := other rfl
    obtain ⟨f, one, before⟩ := choice_exact start.first seen.first
    obtain ⟨l, two, after⟩ := choice_exact start.later seen.later
    refine ⟨⟨f, l⟩, ?_, congr before ?_, congr after ?_⟩
    · simp only [attempt, ite_true, found, get, anna.table.Fields.or, one, two, bind_tc_ok]
    · simp [extra]
    · simp [extra]

private def opt (src : Source S F) : List F → Bool
  | [] => false
  | f :: _ => !src.required f

private theorem some_field (h : opt src xs = true) : xs ≠ [] := by
  rintro rfl
  cases h

private theorem expanded (src : Source S F) (xs : List F) (flag : Bool) (w : Bytes) :
    Members src xs flag w ↔
      Start src xs flag w ∨ opt src xs = true ∧ Members src xs.tail flag w := by
  cases xs <;> simp [Members, Start, opt, or_comm]

private theorem alternatives (src : Source S F) (xs ys : List F) (flag : Bool) (u v : Bytes) :
    Remaining src xs ys flag u v ↔
      extra (extra (Present src xs ys) (opt src xs) (Remaining src xs.tail ys))
        (opt src ys) (Remaining src xs ys.tail) flag u v := by
  simp only [extra, Remaining, Present, both]
  rw [expanded src xs flag u, expanded src ys flag v]
  tauto

private theorem split {x : F} (h : Valid src (x :: xs)) (comma : Bool) :
    Exact (Present src [] (x :: xs) comma) (.different 0) := by
  have tail := h.subset (show xs ⊆ x :: xs from fun _ h => List.mem_cons_of_mem _ h)
  have live : ∃ b, Start src (x :: xs) comma b := by
    obtain ⟨v, w⟩ := h.live x List.mem_cons_self
    obtain ⟨u, last⟩ := members src xs tail.live true
    exact ⟨_, v, u, w, last, rfl⟩
  have first {b : Bytes} (word : Start src (x :: xs) comma b) :
      ∃ d rest, b = d :: rest ∧ d ≠ 125#u8 := by
    obtain ⟨_, _, _, _, rfl⟩ := word
    cases comma <;> exact ⟨_, _, rfl, by decide⟩
  apply Exact.different
  · rintro _ _ z ⟨rfl, right⟩ l r
    obtain ⟨_, _, rfl, ne⟩ := first right
    cases z with
    | nil => exact le_rfl
    | cons => exact (ne ((List.cons_prefix_cons.mp r).1.symm.trans
        (List.cons_prefix_cons.mp l).1)).elim
  · obtain ⟨b, right⟩ := live
    exact ⟨_, b, [], ⟨rfl, right⟩, List.nil_prefix, List.nil_prefix, rfl⟩
  · rintro _ ⟨rfl, right⟩
    obtain ⟨_, _, eq, ne⟩ := first right
    exact ne (List.cons.inj eq).1.symm

abbrev KeyOf (F : Type) := F → Result anna.table.Key

def copyKey (F : Type) : core.marker.Copy (KeyOf F) := ⟨{ clone := ok }⟩

private theorem optional (src : Source S F) (fs : List F) :
    anna.table.optional (BuiltinFn _ _) fs.head? (key src) = ok (opt src fs) := by
  cases fs <;> simp [anna.table.optional, key, BuiltinFn, opt]

private def finish (src : Source S F) (xs ys : List F)
    (base : anna.table.Fields) (row : Slice anna.table.Fields) (j : Std.Usize)
    (compare : Compare F) : Result (anna.table.Fields × Compare F) := do
  let out ← base.with_skips (BuiltinFn _ _) (copyKey F) xs.head? ys.head? row j (key src)
  ok (out, compare)

private theorem finish_exact (start : Stores (Present src xs ys) a)
    {row : Slice anna.table.Fields} {j : Std.Usize}
    (down : xs ≠ [] → Available row (ok j) (Remaining src xs.tail ys))
    (across : ys ≠ [] → Available row (j + 1#usize) (Remaining src xs ys.tail)) (compare : Compare F) :
    ∃ c, finish src xs ys a row j compare = ok (c, compare) ∧
      Stores (Remaining src xs ys) c := by
  obtain ⟨p, first, added⟩ := skip start (opt src xs) (fun h => down (some_field h))
  obtain ⟨q, second, pair⟩ := skip added (opt src ys) (fun h => across (some_field h))
  have run : a.with_skips (BuiltinFn _ _) (copyKey F) xs.head? ys.head? row j (key src) = ok q := by
    unfold attempt at first second
    simp only [bind_tc_ok] at first
    simp only [anna.table.Fields.with_skips, optional, first, bind_tc_ok]
    exact second
  exact ⟨q, by simp only [finish, run, bind_tc_ok],
    congr pair.first (alternatives _ _ _ _), congr pair.later (alternatives _ _ _ _)⟩

abbrev cell (src : Source S F) (x y : Option F) (row : Slice anna.table.Fields)
    (j : Std.Usize) (diagonal : Common)
    (compare : Compare F) :=
  anna.table.cell (BuiltinFn _ _) (copyKey F) (BuiltinFnMut _ _)
    x y row j diagonal (key src) compare

def Children (src : Source S F) (compare : Compare F) (xs ys : List F) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ ys, Reads src compare x y

theorem cell_exact (left : Valid src xs) (right : Valid src ys)
    {row : Slice anna.table.Fields} {j : Std.Usize} {diagonal : Common}
    (down : xs ≠ [] → Available row (ok j) (Remaining src xs.tail ys))
    (across : ys ≠ [] → Available row (j + 1#usize) (Remaining src xs ys.tail))
    (next : xs ≠ [] → ys ≠ [] →
      Implements (Remaining src xs.tail ys.tail true) diagonal)
    {compare : Compare F} (child : Children src compare xs ys) :
    ∃ c, cell src xs.head? ys.head? row j diagonal compare = ok (c, compare) ∧
      Stores (Remaining src xs ys) c := by
  have use (base : anna.table.Fields) (start : Stores (Present src xs ys) base)
      (run : cell src xs.head? ys.head? row j diagonal compare =
        finish src xs ys base row j compare) :
      ∃ c, cell src xs.head? ys.head? row j diagonal compare = ok (c, compare) ∧
        Stores (Remaining src xs ys) c := by
    rw [run]
    exact finish_exact start down across compare
  cases xs with
  | nil =>
    cases ys with
    | nil =>
      obtain ⟨c, run, stored⟩ := Overlap.equal_exact sat_one
      have close : Implements (fixed [125#u8]) c := ⟨_, stored, literal _⟩
      apply use ⟨c, c⟩ ⟨close, close⟩
      simp only [cell, anna.table.cell, uncurry, List.head?_nil, run,
        bind_tc_ok, finish]
    | cons y ys =>
      obtain ⟨c, run, stored⟩ := Overlap.diverge_exact (Overlap.sat_val 0#usize).symm
      apply use ⟨c, c⟩ ⟨⟨_, stored, split right false⟩, ⟨_, stored, split right true⟩⟩
      simp [cell, anna.table.cell, uncurry, run, finish]
  | cons x xs =>
    cases ys with
    | nil =>
      obtain ⟨c, run, stored⟩ := Overlap.diverge_exact (Overlap.sat_val 0#usize).symm
      have flip (flag : Bool) : Implements (Present src (x :: xs) [] flag) c :=
        ⟨_, stored, (split left flag).symm.congr (fun _ _ => and_comm)⟩
      apply use ⟨c, c⟩ ⟨flip false, flip true⟩
      simp [cell, anna.table.cell, uncurry, run, finish]
    | cons y ys =>
      obtain ⟨c, run, start⟩ := written_exact left right (next (by simp) (by simp))
        (child x List.mem_cons_self y List.mem_cons_self)
      apply use c start
      unfold written at run
      simp only [cell, anna.table.cell, List.head?_cons, run, uncurry, bind_tc_ok]
      rfl

/-- info: 'Anna.RecordCells.cell_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cell_exact

end Anna.RecordCells
