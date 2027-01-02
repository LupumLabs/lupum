import Anna.Hex

/-! The prefix of two quoted names may end within a UTF-8 scalar.
    The shape constructors exclude raw quotes from every name and key. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP ControlFlow
open anna.common Anna.Paths Anna.Pairs Anna.Overlap Anna.Routes Anna.Quoted

namespace Anna.Names

def Name (key : Bytes) (xs : Bytes) : Prop := xs = wrap key

private theorem room (n : Std.Usize) (small : n.val ≤ sliceMax.val) :
    n.val + 2 ≤ UScalar.max .Usize := by
  rw [slice_max] at small
  rw [UScalar.max, UScalarTy.Usize_numBits_eq]
  cases System.Platform.numBits_eq <;> simp [*] at * <;> omega

theorem complete {xs : Bytes} {n : Std.Usize} (size : n.val = xs.length)
    (bound : xs.length ≤ sliceMax.val) {lang : Bytes → Prop} (valid : lang (wrap xs)) :
    ∃ c, Common.named n true = ok c ∧ Implements (both (Name xs) lang) c := by
  have enough := room n (size.trans_le bound)
  obtain ⟨k, run, width⟩ := spec_imp_exists
    (UScalar.add_spec (x := n) (y := 2#usize) (by simpa using enough))
  obtain ⟨c, call, stores⟩ := equal_exact (sat_val k).symm
  refine ⟨c, by simp [Common.named, run, call], _, stores, Exact.same _ ?_ ?_⟩
  · rintro a b z ⟨eq, _⟩ l _
    have same : a = wrap xs := eq
    exact l.length_le.trans (by simp [same, width, size, wrap])
  · exact ⟨wrap xs, ⟨rfl, valid⟩, by simp [width, size, wrap]⟩

/-- info: 'Anna.Names.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms complete

theorem cut {xs : Bytes} {n : Std.Usize} (le : n.val ≤ xs.length)
    (bound : xs.length ≤ sliceMax.val) {lang : Bytes → Prop}
    (witness : ∃ y, lang y ∧ quote :: xs.take n.val <+: y)
    (upper : ∀ y z, lang y → z <+: wrap xs → z <+: y → z.length ≤ n.val + 1) :
    ∃ c, Common.named n false = ok c ∧ Implements (both (Name xs) lang) c := by
  have enough := room n (le.trans bound)
  obtain ⟨k, run, width⟩ := spec_imp_exists
    (UScalar.add_spec (x := n) (y := 1#usize) (by rw [show (1#usize).val = 1 from rfl]; omega))
  have len : k.val = n.val + 1 := by simpa using width
  obtain ⟨c, call, stores⟩ := diverge_exact (sat_val k).symm
  refine ⟨c, by simp [Common.named, run, call], _, stores, Exact.different _ ?_ ?_ ?_⟩
  · rintro a b z ⟨eq, valid⟩ l r
    rw [show a = wrap xs from eq] at l
    rw [len]
    exact upper b z valid l r
  · obtain ⟨y, valid, right⟩ := witness
    exact ⟨wrap xs, y, quote :: xs.take n.val, ⟨rfl, valid⟩,
      List.cons_prefix_cons.mpr ⟨rfl, (List.take_prefix _ xs).trans (List.prefix_append _ _)⟩,
      right, by simp [min_eq_left le, len]⟩
  · rintro a ⟨eq, valid⟩
    rw [show a = wrap xs from eq] at valid
    have bad := upper _ _ valid (List.prefix_refl _) (List.prefix_refl _)
    simp only [wrap, List.length_cons, List.length_append] at bad
    omega

/-- info: 'Anna.Names.cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cut

theorem mismatch {a b : Bytes} {i : Nat} (different : a[i]? ≠ b[i]?)
    {z : Bytes} (l : z <+: a) (r : z <+: b) : z.length ≤ i := by
  apply Nat.le_of_not_gt
  intro longer
  exact different ((List.prefix_iff_getElem?.mp l i longer).trans
    (List.prefix_iff_getElem?.mp r i longer).symm)

/-- info: 'Anna.Names.mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mismatch

theorem inner {xs : Bytes} {i : Nat} (lt : i < xs.length) :
    (wrap xs)[i + 1]? = some xs[i] := by
  simp [wrap, List.getElem?_append_left lt, List.getElem?_eq_getElem lt]

/-- info: 'Anna.Names.inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms inner

private theorem earlier {a b : Bytes} (valid : quote ∉ b) (lt : a.length < b.length) :
    (wrap a)[a.length + 1]? ≠ (wrap b)[a.length + 1]? := by
  rw [inner lt]
  have ne : quote ≠ b[a.length] := fun eq => valid (eq ▸ List.getElem_mem lt)
  simp [wrap, ne]

theorem ends {a b : Bytes} (left : quote ∉ a) (right : quote ∉ b)
    (ne : a.length ≠ b.length) :
    (wrap a)[min a.length b.length + 1]? ≠ (wrap b)[min a.length b.length + 1]? := by
  rcases lt_or_gt_of_ne ne with lt | gt
  · rw [min_eq_left lt.le]
    exact earlier right lt
  · rw [min_eq_right gt.le]
    exact Ne.symm (earlier left gt)

/-- info: 'Anna.Names.ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ends

private theorem diverge {a b : Bytes} (n : Std.Usize) (le : n.val ≤ a.length)
    (bound : a.length ≤ sliceMax.val) (seen : a.take n.val = b.take n.val)
    (different : (wrap a)[n.val + 1]? ≠ (wrap b)[n.val + 1]?) :
    ∃ c, Common.named n false = ok c ∧ Implements (both (Name a) (Name b)) c := by
  apply cut le bound
  · exact ⟨wrap b, rfl, List.cons_prefix_cons.mpr ⟨rfl,
      by rw [seen]; exact (List.take_prefix _ _).trans (List.prefix_append _ _)⟩⟩
  · intro y z valid l r
    rw [show y = wrap b from valid] at r
    exact mismatch different l r

theorem quoted (x y : Slice Std.U8) (left : quote ∉ x.val) (right : quote ∉ y.val)
    (bound : x.val.length ≤ sliceMax.val) :
    ∃ c, Common.quoted x y = ok c ∧ Implements (both (Name x.val) (Name y.val)) c := by
  obtain ⟨last, run, size⟩ := spec_imp_exists
    (core.cmp.Ord.min.trait_default_Usize.spec x.len y.len)
  have stop : last.val = min x.val.length y.val.length := by simp [size]
  let inv := fun n : Std.Usize => n.val ≤ last.val ∧ x.val.take n.val = y.val.take n.val
  simp only [Common.quoted, run, bind_tc_ok]
  suffices result : Common.quoted_loop x y last 0#usize
      ⦃ c => Implements (both (Name x.val) (Name y.val)) c ⦄ from spec_imp_exists result
  unfold Common.quoted_loop
  apply loop.spec_decr_nat (inv := inv) (measure := fun n => last.val - n.val)
  · rintro n ⟨le, seen⟩
    simp only [Common.quoted_loop.body]
    by_cases more : n < last
    · have below := (UScalar.lt_equiv _ _).mp more
      have l : n.val < x.val.length := by omega
      have k : n.val < y.val.length := by omega
      obtain ⟨a, getA, av⟩ := spec_imp_exists (x.index_usize_spec n l)
      obtain ⟨b, getB, bv⟩ := spec_imp_exists (y.index_usize_spec n k)
      simp only [more, ite_true, getA, getB, bind_tc_ok, bne_iff_ne]
      by_cases same : a = b
      · obtain ⟨i, inc, size⟩ := spec_imp_exists
          (UScalar.add_spec (x := n) (y := 1#usize) (by scalar_tac))
        have next : i.val = n.val + 1 := by simpa using size
        simp only [same, ne_eq, not_true_eq_false, ite_false, inc, bind_tc_ok, spec_ok]
        exact ⟨⟨by omega, by rw [next, List.take_succ_eq_append_getElem l,
          List.take_succ_eq_append_getElem k, ← av, ← bv, same, seen]⟩, by omega⟩
      · obtain ⟨c, call, good⟩ := diverge n l.le bound seen
          (by rw [inner l, inner k, ← av, ← bv]; exact mt Option.some.inj same)
        simpa only [same, ne_eq, not_false_eq_true, ite_true, call, bind_tc_ok, spec_ok] using good
    · have done := mt (UScalar.lt_equiv _ _).mpr more
      have end_ : n.val = min x.val.length y.val.length := by omega
      simp only [more, ite_false, UScalar.eq_equiv, Slice.len_val, Slice.length]
      by_cases eq : x.val.length = y.val.length
      · have agree : x.val = y.val := by
          rwa [List.take_of_length_le (by omega : x.val.length ≤ n.val),
            List.take_of_length_le (by omega : y.val.length ≤ n.val)] at seen
        obtain ⟨c, call, good⟩ := complete (n := n) (by omega) bound
          (lang := Name y.val) (by rw [agree]; rfl)
        simpa only [eq, decide_true, call, bind_tc_ok, spec_ok] using good
      · obtain ⟨c, call, good⟩ := diverge n (by omega) bound seen
          (by rw [end_]; exact ends left right eq)
        simpa only [eq, decide_false, call, bind_tc_ok, spec_ok] using good
  · simp [inv]

/-- info: 'Anna.Names.quoted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms quoted

end Anna.Names
