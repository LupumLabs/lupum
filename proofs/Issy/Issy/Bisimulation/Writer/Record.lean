import Issy.Bisimulation.Writer.Code

/-! Correctness of one emitted challenge, including empty and shared windows. -/

namespace Issy.Bisimulation.Writer

open Aeneas Aeneas.Std Result ControlFlow WP MinervaOrder.Spine
open or.bisimulation (write_record write_record_loop)

private theorem increment (x : Std.Usize) (room : x.val < Std.Usize.max) :
    ∃ y, x + 1#usize = ok y ∧ y.val = x.val + 1 := by
  obtain ⟨y, h, eq⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := x) (y := 1#usize) (by scalar_tac))
  exact ⟨y, h, by simpa using eq⟩

private theorem placed (v : Buffer) (j : Std.Usize) (x : Node) (room : j.val < v.length) :
    (v.set j x).val[j.val]? = some x := by
  exact List.getElem?_set_self room

private theorem push_labels (v : Buffer) (j : Std.Usize) (x : Node) (room : j.val < v.length) :
    modalLabels (v.set j x) (j.val + 1) = modalLabels v j.val ++
      match x with
      | .Diamond l _ | .Box l _ => [l.val]
      | _ => [] := by
  unfold modalLabels
  rw [List.take_add_one, placed _ _ _ room, Slice.set_val_eq, List.take_set_of_le le_rfl,
    List.filterMap_append]
  cases x <;> rfl

private def negs (left : Bool) : ℕ := if left then 0 else 1

private theorem term_step (v : Buffer) (next term : Std.Usize) (left : Bool) (φ : Term)
    (okTerm : Represents v term.val φ) (prior : term.val < next.val)
    (room : next.val + negs left ≤ v.length) :
    ∃ w m j, (if left then ok (true, v, next, term) else do
      let s ← Slice.update v next (.Not term)
      let n ← next + 1#usize
      ok (false, s, n, next)) = ok (left, w, m, j) ∧
    Extends v next.val w m.val ∧ m.val = next.val + negs left ∧ j.val < m.val ∧
    Represents w j.val (orient left φ) ∧ modalLabels w m.val = modalLabels v next.val := by
  cases left with
  | true => exact ⟨v, next, term, rfl, .refl _ _, rfl, prior, okTerm, rfl⟩
  | false =>
    change next.val + 1 ≤ v.length at room
    obtain ⟨_, hu, rfl⟩ := spec_imp_exists (Slice.update_spec v next (.Not term) room)
    obtain ⟨m, hm, val⟩ := increment next (room.trans (Slice.length_ineq v))
    have rep : Represents (v.set next (.Not term)) next.val (.neg φ) :=
      .neg (placed _ _ _ room) prior (okTerm.keep _ prior _)
    exact ⟨_, m, next, by simp only [Bool.false_eq_true, if_false, hu, hm, bind_tc_ok],
      by rw [val]; exact .push rep, val, by omega, rep,
      by rw [val, push_labels _ _ _ room]; simp⟩

private theorem join_step (v : Buffer) (next term body offset : Std.Usize)
    (xs : List Term) (φ : Term) (length : xs.length = offset.val)
    (prev : body.val < next.val) (prior : term.val < next.val)
    (acc : Represents v body.val (.conj xs)) (item : Represents v term.val φ)
    (room : next.val + (if offset.val = 0 then 0 else 1) ≤ v.length) :
    ∃ w m j, (if offset = 0#usize then ok (v, next, term) else do
      let s ← Slice.update v next (.And body term)
      let n ← next + 1#usize
      ok (s, n, next)) = ok (w, m, j) ∧
    Extends v next.val w m.val ∧ m.val = next.val + (if offset.val = 0 then 0 else 1) ∧
    j.val < m.val ∧ Represents w j.val (.conj (xs ++ [φ])) ∧
    modalLabels w m.val = modalLabels v next.val := by
  by_cases h : offset = 0#usize
  · subst offset
    have hx : xs = [] := by simpa using length
    subst xs
    exact ⟨v, next, term, if_pos rfl, .refl _ _, rfl, prior, .equiv item (.single φ), rfl⟩
  have nz : offset.val ≠ 0 := by simpa [UScalar.eq_equiv] using h
  rw [if_neg nz] at room
  obtain ⟨_, hu, rfl⟩ := spec_imp_exists (Slice.update_spec v next (.And body term) room)
  obtain ⟨m, hm, val⟩ := increment next (room.trans (Slice.length_ineq v))
  have rep : Represents (v.set next (.And body term)) next.val (.and (.conj xs) φ) :=
    .and (placed _ _ _ room) prev prior (acc.keep _ prev _) (item.keep _ prior _)
  exact ⟨_, m, next, by simp only [if_neg h, hu, hm, bind_tc_ok],
    by rw [val]; exact .push rep, by rw [if_neg nz, val], by omega, .equiv rep (.snoc xs φ),
    by rw [val, push_labels _ _ _ room]; simp⟩

private def terms (c : Row) (children : ℕ → Term) (n : ℕ) :=
  (List.range n).map fun k => orient c.from_left (children k)

private def used (left : Bool) (n : ℕ) := n - 1 + if left then 0 else n

private theorem used_step (left : Bool) (n : ℕ) :
    used left (n + 1) = used left n + negs left + (if n = 0 then 0 else 1) := by
  cases left <;> simp [used, negs] <;> split <;> omega

private theorem cost_eq (c : Row) :
    cost c = used c.from_left c.replies_len.val + 1 + negs c.from_left := by
  unfold cost used negs
  split <;> omega

private structure Acc (c : Row) (children : ℕ → Term) (v : Buffer) (start : ℕ)
    (w : Buffer) (m body offset : ℕ) : Prop where
  growth : Extends v start w m
  count : m = start + used c.from_left offset
  prior : body < m
  term : Represents w body (.conj (terms c children offset))
  labels : modalLabels w m = modalLabels v start

private theorem fold_replies (c : Row) (replies roots : Slice Std.Usize) (v : Buffer)
    (next : Std.Usize) (children : ℕ → Term)
    (range : c.replies_start.val + c.replies_len.val ≤ replies.length)
    (room : next.val + cost c ≤ v.length)
    (pos : 0 < next.val) (truth : Represents v 0 .tt)
    (cached : ∀ k, k < c.replies_len.val →
      ∀ hk : c.replies_start.val + k < replies.length,
      let j := replies.val[c.replies_start.val + k].val
      ∃ hj : j < roots.length, roots.val[j].val < next.val ∧
        Represents v roots.val[j].val (children k)) :
    ∃ w m body, write_record_loop c replies roots v next 0#usize 0#usize =
      ok (c.label, c.from_left, w, m, body) ∧
      Acc c children v next.val w m.val body.val c.replies_len.val := by
  have spec : write_record_loop c replies roots v next 0#usize 0#usize
      ⦃ r => r.1 = c.label ∧ r.2.1 = c.from_left ∧
        Acc c children v next.val r.2.2.1 r.2.2.2.1.val r.2.2.2.2.val c.replies_len.val ⦄ := by
    unfold write_record_loop
    apply loop.spec_decr_nat
      (measure := fun st : Row × Buffer × Std.Usize × Std.Usize × Std.Usize =>
        c.replies_len.val - st.2.2.2.2.val)
      (inv := fun st => st.1 = c ∧ st.2.2.2.2.val ≤ c.replies_len.val ∧
        Acc c children v next.val st.2.1 st.2.2.1.val st.2.2.2.1.val st.2.2.2.2.val)
    · rintro ⟨rec, w, m, body, off⟩ ⟨rfl, le, inv⟩
      dsimp only at *
      unfold write_record_loop.body
      by_cases lt : off < rec.replies_len
      · rw [if_pos lt]
        have lt' := (UScalar.lt_equiv _ _).mp lt
        have inside : rec.replies_start.val + off.val < replies.length := by omega
        have limit := inside.trans_le (Slice.length_ineq _)
        obtain ⟨idx, hi, hv⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := rec.replies_start) (y := off) (by scalar_tac))
        obtain ⟨child, hc, hcv⟩ := spec_imp_exists
          (Slice.index_usize_spec replies idx (by omega))
        obtain ⟨hr, hp, rep⟩ := cached off.val lt' inside
        have eq : child = replies.val[rec.replies_start.val + off.val] := by
          simp [hcv, hv]
        clear hcv; subst child
        obtain ⟨term, ht, htv⟩ := spec_imp_exists (Slice.index_usize_spec roots _ hr)
        rw [← htv] at hp rep
        have enough : m.val + negs rec.from_left + (if off.val = 0 then 0 else 1) ≤ w.length := by
          rw [inv.growth.length, inv.count, Nat.add_assoc, Nat.add_assoc, ← Nat.add_assoc (used _ _),
            ← used_step]
          rw [cost_eq] at room
          unfold used at *
          by_cases l : rec.from_left = true <;> simp [l] at room ⊢ <;> omega
        obtain ⟨s, a, t, first, g, count, prior, termOk, noLabel⟩ := term_step w m term rec.from_left _
          (inv.growth.keep hp rep) (hp.trans_le inv.growth.mono) (by omega)
        obtain ⟨u, b, j, second, g', count', prior', termOk', noLabel'⟩ :=
          join_step s a t body off _ _ (by simp [terms]) (inv.prior.trans_le g.mono)
            prior (g.keep inv.prior inv.term) termOk (by rw [g.length]; omega)
        obtain ⟨off', ho, hval⟩ := increment off (lt'.trans_le (by scalar_tac))
        simp only [hi, hc, ht, bind_tc_ok, first, Aeneas.Std.uncurry, second, ho, spec_ok]
        refine ⟨⟨True.intro, by omega, ⟨(inv.growth.trans g).trans g', ?_, prior', ?_,
          noLabel'.trans (noLabel.trans inv.labels)⟩⟩, by omega⟩
        · rw [hval, used_step, count', count, inv.count]
          omega
        · rw [hval]
          simpa [terms, List.range_succ] using termOk'
      · rw [if_neg lt, spec_ok]
        rw [UScalar.lt_equiv] at lt
        exact ⟨rfl, rfl, by rwa [← show off.val = rec.replies_len.val by omega]⟩
    · exact ⟨rfl, by simp, .refl _ _, by cases h : c.from_left <;> simp [used], pos, truth, rfl⟩
  obtain ⟨⟨l, b, w, m, body⟩, run, el, eb, inv⟩ := spec_imp_exists spec
  dsimp only at el eb inv
  subst l b
  exact ⟨w, m, body, run, inv⟩

/-- Each reply consumes a cached subformula. At exit the final emitted
index represents the oriented challenge and the accounting is exact. -/
theorem write_record_spec : WritesRecord := by
  intro c replies roots v next children range room pos truth cached
  obtain ⟨w, m, body, run, inv⟩ := fold_replies c replies roots v next children
    range room pos truth cached
  rw [cost_eq] at room
  have count := inv.count
  have len := inv.growth.length
  have inside : m.val < w.length := by omega
  obtain ⟨⟨old, back⟩, hm, _, hb⟩ := spec_imp_exists (Slice.index_mut_usize_spec w m inside)
  subst back
  obtain ⟨j, hj, val⟩ := increment m (inside.trans_le (Slice.length_ineq w))
  let d := or.formula.Node.Diamond c.label body
  have dia : Represents (w.set m d) m.val
      (.dia c.label.val (.conj (terms c children c.replies_len.val))) :=
    .dia (placed _ _ _ inside) inv.prior (inv.term.keep _ inv.prior _)
  have ext := inv.growth.trans (Extends.push dia)
  have labels : modalLabels (w.set m d) j.val = modalLabels v next.val ++ [c.label.val] := by
    rw [val, push_labels _ _ _ inside, inv.labels]
  unfold write_record
  simp only [run, bind_tc_ok, Aeneas.Std.uncurry, hm, hj]
  rw [cost_eq]
  cases side : c.from_left with
  | true =>
    refine ⟨j, w.set m d, rfl, ?_, by rw [val]; exact ext, ?_, labels⟩
    · rw [side] at count
      simp [val, count, negs, Nat.add_assoc]
    · rw [show j.val - 1 = m.val by omega]
      simpa only [readRow, orient, terms, side, if_true] using dia
  | false =>
    rw [side] at room count
    simp only [negs, Bool.false_eq_true, if_false] at room
    have space : j.val < (w.set m d).length := by simpa using (show j.val < w.length by omega)
    obtain ⟨a, ha, ha'⟩ := spec_imp_exists
      (Std.Usize.sub_spec (x := j) (y := 1#usize) (by scalar_tac))
    have av : a.val = m.val := by simpa [val] using ha'
    obtain ⟨_, hu, rfl⟩ := spec_imp_exists (Slice.update_spec (w.set m d) j (.Not a) space)
    obtain ⟨z, hz, zv⟩ := increment j (space.trans_le (Slice.length_ineq _))
    have rep : Represents ((w.set m d).set j (.Not a)) j.val
        (.neg (.dia c.label.val (.conj (terms c children c.replies_len.val)))) := by
      apply Represents.neg (placed _ _ _ space) (by omega)
      rw [av]
      exact dia.keep _ (by omega) _
    refine ⟨z, (w.set m d).set j (.Not a), ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Bool.false_eq_true, if_false, ha, bind_tc_ok, d, hu, hz]
    · simp [zv, val, count, negs, Nat.add_assoc]
    · rw [zv]
      exact (show Extends _ _ _ j.val from val.symm ▸ ext).trans (.push rep)
    · rw [show z.val - 1 = j.val by omega]
      simpa only [readRow, orient, terms, side, Bool.false_eq_true, if_false] using rep
    · rw [zv, push_labels _ _ _ space, labels]; simp

end Issy.Bisimulation.Writer

/-- info: 'Issy.Bisimulation.Writer.write_record_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Writer.write_record_spec
