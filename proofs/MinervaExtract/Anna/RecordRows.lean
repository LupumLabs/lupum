import Anna.RecordCells

/-! Columns through j belong to the previous row. Larger indices
    hold this row. The last overwritten cell supplies the diagonal. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP
open anna.common Anna.Spellings Anna.RecordMembers Anna.RecordCells

namespace Anna.RecordRows

abbrev Entry := anna.table.Fields
abbrev Row := Slice Entry

variable {S F : Type} {src : Source S F} {xs ys : List F} {row : Row}
    {diagonal : Common} {j : Std.Usize}

def Cell (src : Source S F) (xs ys : List F) (row : Row) (k : Nat) : Prop :=
  ∀ c, row.val[k]? = some c → Stores (Remaining src xs (ys.drop k)) c

def Full (src : Source S F) (xs ys : List F) (row : Row) : Prop :=
  ∀ k, Cell src xs ys row k

private structure Partial (src : Source S F) (xs ys : List F) (row : Row)
    (j : Std.Usize) (diagonal : Common) : Prop where
  width : row.val.length = ys.length + 1
  bound : j.val ≤ ys.length
  old : xs ≠ [] → ∀ k ≤ j.val, Cell src xs.tail ys row k
  fresh : ∀ k > j.val, Cell src xs ys row k
  next : xs ≠ [] → j.val < ys.length →
    Pairs.Implements (Remaining src xs.tail (ys.drop (j.val + 1)) true) diagonal

theorem lookup (seq : Slice F) (i : Std.Usize) :
    anna.table.at seq i = ok (seq.val.drop i.val).head? := by
  simp only [anna.table.at]
  by_cases h : i < seq.len
  · have lt : i.val < seq.val.length := by simpa using h
    obtain ⟨x, read, val⟩ := spec_imp_exists (seq.index_usize_spec i lt)
    simp only [h, ite_true, read, bind_tc_ok, List.drop_eq_getElem_cons lt, val, List.head?_cons]
  · have done : seq.val.length ≤ i.val := by simpa using h
    simp only [h, ite_false, List.drop_eq_nil_of_le done, List.head?_nil]

/-- info: 'Anna.RecordRows.lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lookup

private theorem smaller (h : ys.drop j.val ≠ []) : j.val < ys.length :=
  Nat.lt_of_not_ge fun le => h (List.drop_eq_nil_of_le le)

theorem tail (ys : List F) (n : Nat) : (ys.drop n).tail = ys.drop (n + 1) := by
  rw [← List.drop_one, List.drop_drop]

/-- info: 'Anna.RecordRows.tail' depends on axioms: [propext] -/
#guard_msgs in
#print axioms tail

private theorem other {k : Nat} (ne : j.val ≠ k) (c : Entry)
    (ready : Cell src xs ys row k) : Cell src xs ys (row.set j c) k := by
  intro d get
  exact ready d (by simpa [List.getElem?_set, ne, Ne.symm ne] using get)

private theorem updated {c : Entry} (p : Partial src xs ys row j diagonal)
    (here : Stores (Remaining src xs (ys.drop j.val)) c) :
    ∀ k ≥ j.val, Cell src xs ys (row.set j c) k := by
  intro k le
  rcases le.eq_or_lt with rfl | lt
  · intro d get
    have inRange : j.val < row.val.length := by rw [p.width]; exact Nat.lt_succ_of_le p.bound
    simp [inRange] at get
    cases get
    exact here
  · exact other lt.ne _ (p.fresh _ lt)

abbrev fill (src : Source S F) (x : Option F) (ys : Slice F) (row : Row) (compare : Compare F) :=
  anna.table.fill (BuiltinFn _ _) (copyKey F) (BuiltinFnMut _ _) x ys row (key src) compare

theorem fill_exact {ys : Slice F} (left : Valid src xs) (right : Valid src ys.val)
    {compare : Compare F} (child : Children src compare xs ys.val)
    (width : row.val.length = ys.val.length + 1)
    (previous : xs ≠ [] → Full src xs.tail ys.val row) :
    ∃ out, fill src xs.head? ys row compare = ok (out, compare) ∧
      out.val.length = ys.val.length + 1 ∧ Full src xs ys.val out := by
  let inv := fun p : Row × Compare F × Std.Usize × Common =>
    p.2.1 = compare ∧ Partial src xs ys.val p.1 p.2.2.1 p.2.2.2
  suffices run : fill src xs.head? ys row compare ⦃ out cmp =>
      cmp = compare ∧ out.val.length = ys.val.length + 1 ∧ Full src xs ys.val out ⦄ by
    obtain ⟨⟨out, cmp⟩, call, rfl, size, done⟩ := spec_imp_exists run
    exact ⟨out, call, size, done⟩
  simp only [fill, anna.table.fill, anna.common.Common.diverge, bind_tc_ok,
    anna.table.fill_loop]
  apply loop.spec_decr_nat (inv := inv) (measure := fun p => p.2.2.1.val)
  · rintro ⟨now, cmp, j, diag⟩ ⟨rfl, p⟩
    change Partial src xs ys.val now j diag at p
    have room : j.val < now.val.length := by rw [p.width]; exact Nat.lt_succ_of_le p.bound
    obtain ⟨below, get, eq⟩ := spec_imp_exists (now.index_usize_spec j room)
    have old (ne : xs ≠ []) : Stores (Remaining src xs.tail (ys.val.drop j.val)) below :=
      p.old ne _ le_rfl below (by rw [List.getElem?_eq_getElem room, eq])
    have sub : ys.val.drop j.val ⊆ ys.val := (List.drop_sublist _ _).subset
    have across (ne : ys.val.drop j.val ≠ []) :
        Available now (j + 1#usize) (Remaining src xs (ys.val.drop j.val).tail) := by
      have pos := smaller ne
      obtain ⟨l, inc, step⟩ := spec_imp_exists
        (UScalar.add_spec (x := j) (y := 1#usize)
          (by rw [UScalar.max_USize_eq]; exact pos.trans_le ys.length_ineq))
      have succ : l.val = j.val + 1 := by simpa using step
      have fit : l.val < now.val.length := by rw [p.width]; omega
      obtain ⟨v, read, index⟩ := spec_imp_exists (now.index_usize_spec l fit)
      refine ⟨l, v, inc, read, ?_⟩
      rw [tail, ← succ]
      exact p.fresh _ (by omega) _ (by rw [List.getElem?_eq_getElem fit, index])
    obtain ⟨out, run, here⟩ := cell_exact left (right.subset sub)
      (diagonal := diag) (fun ne => ⟨j, below, rfl, get, old ne⟩) across
      (fun ne pos => by rw [tail]; exact p.next ne (smaller pos))
      (fun x hx y hy => child x hx y (sub hy))
    unfold cell at run
    have put := updated p here
    simp only [anna.table.fill_loop.body, get, lookup, run, Slice.index_mut_usize, bind_tc_ok, uncurry]
    by_cases zero : j = 0#usize
    · subst j
      simp only [ite_true, spec_ok]
      exact ⟨rfl, by simpa using p.width, fun k => put k (Nat.zero_le _)⟩
    obtain ⟨k, dec, val, _⟩ := spec_imp_exists
      (UScalar.sub_spec (x := j) (y := 1#usize) (by scalar_tac))
    have eq : k.val + 1 = j.val := by scalar_tac
    simp only [zero, ite_false, dec, bind_tc_ok, spec_ok]
    have bound : j.val ≤ ys.val.length := p.bound
    dsimp only [inv]
    refine ⟨⟨rfl, ?_, by omega, ?_, ?_, ?_⟩, by omega⟩
    · simpa using p.width
    · exact fun ne i le => other (by omega) _ (p.old ne i (by omega))
    · exact fun i gt => put i (by omega)
    · intro ne _
      rw [eq]
      exact (old ne).later
  · refine ⟨rfl, width, by simp, fun ne k _ => previous ne k, ?_, ?_⟩
    · intro k big c get
      have bad : row.val.length ≤ k := by rw [width]; simpa using big
      simp [List.getElem?_eq_none bad] at get
    · simp

/-- info: 'Anna.RecordRows.fill_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fill_exact

end Anna.RecordRows
