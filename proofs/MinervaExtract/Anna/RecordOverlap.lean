import Anna.RecordRows

/-! One mutable row suffices. Start with the empty suffix, move
    backwards once per field, and prepend the common opening brace. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP
open anna.common Anna.Paths Anna.Pairs Anna.Spellings
open Anna.RecordMembers Anna.RecordCells Anna.RecordRows

namespace Anna.RecordOverlap

variable {S F : Type} {src : Source S F} {xs ys : Slice F} {compare : Compare F}

private abbrev rows (src : Source S F) (xs ys : Slice F) (row : Row) (compare : Compare F) :=
  anna.table.records_loop (BuiltinFn _ _) (copyKey F) (BuiltinFnMut _ _)
    xs ys row (key src) compare xs.len

private theorem rows_exact (left : Valid src xs.val) (right : Valid src ys.val)
    (child : Children src compare xs.val ys.val)
    (row : Row) (width : row.val.length = ys.val.length + 1) :
    ∃ out, rows src xs ys row compare = ok out ∧ out.val.length = ys.val.length + 1 ∧
      Full src xs.val ys.val out := by
  let inv := fun p : Row × Compare F × Std.Usize =>
    p.2.1 = compare ∧ p.1.val.length = ys.val.length + 1 ∧ p.2.2.val ≤ xs.val.length ∧
      (p.2.2.val < xs.val.length → Full src (xs.val.drop (p.2.2.val + 1)) ys.val p.1)
  suffices run : rows src xs ys row compare
      ⦃ out => out.val.length = ys.val.length + 1 ∧ Full src xs.val ys.val out ⦄ from
    spec_imp_exists run
  unfold rows anna.table.records_loop
  apply loop.spec_decr_nat (inv := inv) (measure := fun p => p.2.2.val)
  · rintro ⟨now, cmp, i⟩ state
    dsimp only [inv] at state
    obtain ⟨rfl, size, bound, ready⟩ := state
    have sub : xs.val.drop i.val ⊆ xs.val := (List.drop_sublist _ _).subset
    obtain ⟨out, run, len, done⟩ := fill_exact (left.subset sub) right
      (fun x hx => child x (sub hx)) size (by
        intro ne
        rw [tail]
        exact ready (Nat.lt_of_not_ge fun le => ne (List.drop_eq_nil_of_le le)))
    unfold RecordRows.fill at run
    simp only [anna.table.records_loop.body, lookup, run, bind_tc_ok, uncurry]
    by_cases zero : i = 0#usize
    · subst i
      simp only [ite_true, spec_ok]
      exact ⟨len, by simpa using done⟩
    obtain ⟨k, dec, val, _⟩ := spec_imp_exists
      (UScalar.sub_spec (x := i) (y := 1#usize) (by scalar_tac))
    have eq : k.val + 1 = i.val := by scalar_tac
    simp only [zero, ite_false, dec, bind_tc_ok, spec_ok]
    dsimp only [inv]
    refine ⟨⟨rfl, len, by omega, ?_⟩, by omega⟩
    intro _
    rw [eq]
    exact done
  · exact ⟨rfl, width, by simp, by simp⟩

abbrev records (src : Source S F) (xs ys : Slice F) (row : Row) (compare : Compare F) :=
  anna.table.records (BuiltinFn _ _) (copyKey F) (BuiltinFnMut _ _)
    xs ys row (key src) compare

private theorem opened (a b : Bytes) :
    both (Values src (.Record xs)) (Values src (.Record ys)) a b ↔
      join (fixed [123#u8]) (Remaining src xs.val ys.val false) a b := by
  constructor
  · rintro ⟨⟨u, rfl, one⟩, ⟨v, rfl, two⟩⟩
    exact ⟨_, _, u, v, ⟨rfl, rfl⟩, ⟨one, two⟩, rfl, rfl⟩
  · rintro ⟨_, _, u, v, ⟨rfl, rfl⟩, ⟨one, two⟩, rfl, rfl⟩
    exact ⟨⟨u, rfl, one⟩, ⟨v, rfl, two⟩⟩

theorem records_exact (left : Valid src xs.val) (right : Valid src ys.val)
    (child : Children src compare xs.val ys.val)
    (row : Row) (width : row.val.length = ys.val.length + 1) :
    ∃ c out, records src xs ys row compare = ok (c, out) ∧
      Implements (both (Values src (.Record xs)) (Values src (.Record ys))) c := by
  obtain ⟨out, run, len, full⟩ := rows_exact left right child row width
  have fit : (0#usize).val < out.val.length := by simp [len]
  obtain ⟨first, read, eq⟩ := spec_imp_exists (out.index_usize_spec 0#usize fit)
  have start : Stores (Remaining src xs.val ys.val) first := by
    simpa using full (0#usize).val first (by rw [List.getElem?_eq_getElem fit, eq])
  obtain ⟨c, shift, x, stored, good⟩ :=
    prepend_exact start.first (w := [123#u8]) Overlap.sat_one
  unfold rows at run
  exact ⟨c, out, by simp only [records, anna.table.records, run, read, shift, bind_tc_ok],
    x, stored, good.congr opened⟩

/-- info: 'Anna.RecordOverlap.records_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms records_exact

end Anna.RecordOverlap
