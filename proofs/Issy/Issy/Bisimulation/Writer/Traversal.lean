import Issy.Bisimulation.Writer.Code

/-! The forward traversal of the extracted writer. Before each row the scratch table
locates every earlier live formula in the initialized prefix of the node buffer. -/

namespace Issy.Bisimulation.Writer

open Aeneas Aeneas.Std Result ControlFlow WP

private structure Traversed (s : Graph) (live : ℕ → Bool) (cursor : ℕ → ℕ) (φ : ℕ → Term)
    (v : Buffer) (roots : Slice Std.Usize) (w : Buffer) (out : Slice Std.Usize)
    (next : Std.Usize) (i : ℕ) : Prop where
  position : next.val = cursor i
  labels : modalLabels w next.val = rowLabels s live i
  written : Extends v 1 w next.val
  length : out.length = roots.length
  address : ∀ j, j < i → live j = true →
    ∃ a : Std.Usize, out.val[j]? = some a ∧ a.val = cursor (j + 1) - 1 ∧
      a.val < next.val ∧ Represents w a.val (φ j)
  untouched : ∀ j, i ≤ j ∨ live j = false → out.val[j]? = roots.val[j]?

variable {live : ℕ → Bool} {cursor : ℕ → ℕ} {φ : ℕ → Term}
  {v w : Buffer} {roots out : Slice Std.Usize} {next : Std.Usize}

private theorem Traversed.skip {s : Graph} {i : ℕ} (h : Traversed s live cursor φ v roots w out next i)
    (dead : live i = false) (step : cursor (i + 1) = cursor i) :
    Traversed s live cursor φ v roots w out next (i + 1) := by
  refine ⟨h.position.trans step.symm, ?_, h.written, h.length, ?_, ?_⟩
  · rw [h.labels]
    simp [rowLabels, List.range_succ, dead]
  · intro j hj marked
    have ne : j ≠ i := by rintro rfl; rw [dead] at marked; contradiction
    exact h.address j (by omega) marked
  · intro j hj
    exact h.untouched j (hj.imp_left (Nat.le_trans (Nat.le_succ i)))

private theorem Traversed.write {s : Graph} {i : Std.Usize}
    (h : Traversed s live cursor φ v roots w out next i.val)
    (marked : live i.val = true) (room : i.val < out.length)
    {u : Buffer} {last a : Std.Usize} (step : last.val = cursor (i.val + 1))
    (extendsRows : Extends w next.val u last.val)
    (atEnd : Represents u (last.val - 1) (φ i.val)) (value : a.val = last.val - 1)
    (hi : i.val < s.challenges.length)
    (append : modalLabels u last.val = modalLabels w next.val ++ [s.challenges.val[i.val].label.val]) :
    Traversed s live cursor φ v roots u (out.set i a) last (i.val + 1) := by
  refine ⟨step, ?_, h.written.trans extendsRows, by simpa using h.length, ?_, ?_⟩
  · rw [append, h.labels]
    simp [rowLabels, List.range_succ, marked, List.getElem?_eq_getElem hi]
  · intro j hj selected
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | rfl
    · obtain ⟨b, atJ, pos, bound, rep⟩ := h.address j lt selected
      exact ⟨b, by simp [Slice.set_val_eq, lt.ne', atJ], pos,
        bound.trans_le extendsRows.mono, extendsRows.keep bound rep⟩
    · have positive := h.written.mono.trans extendsRows.mono
      exact ⟨a, by simp [Slice.set_val_eq, room], by rw [value, step],
        by omega, by rw [value]; exact atEnd⟩
  · intro j hj
    have ne : i.val ≠ j := by
      rintro rfl
      simp [marked] at hj
    rw [Slice.set_val_eq, List.getElem?_set, if_neg ne]
    exact h.untouched j (hj.imp_left (Nat.le_trans (Nat.le_succ i.val)))

private theorem cursor_le {s : Graph} {bits : Bits} {size : ℕ}
    (shape : Shape s) (layout : Layout s bits size live cursor)
    {i : ℕ} (hi : i ≤ s.root.val + 1) : cursor i ≤ size := by
  induction hi using Nat.decreasingInduction with
  | self => exact layout.finish.le
  | of_succ k hk ih =>
    have le : k ≤ s.root.val := Nat.le_of_lt_succ hk
    rw [layout.step k (le.trans_lt shape.root) le] at ih
    exact (Nat.le_add_right _ _).trans ih

private theorem traverse (record : WritesRecord) (s : Graph) (shape : Shape s)
    (bits : Bits) (size : ℕ) (live : ℕ → Bool) (cursor : ℕ → ℕ)
    (layout : Layout s bits size live cursor) (φ : ℕ → Term)
    (expand : ∀ i (hi : i < s.challenges.length), φ i = readRow s.challenges.val[i]
      (fun k => φ (s.replies.val.getD (s.challenges.val[i].replies_start.val + k) 0#usize).val))
    (v : Buffer) (roots : Slice Std.Usize) (len : v.length = size)
    (room : s.root.val < roots.length) (truth : v.val[0]? = some .True) :
    or.bisimulation.write_nodes s bits v roots ⦃ result =>
      Traversed s live cursor φ v roots result.2.1 result.2.2 result.1 (s.root.val + 1) ⦄ := by
  unfold or.bisimulation.write_nodes or.bisimulation.write_nodes_loop
  apply loop.spec_decr_nat
    (measure := fun st : Buffer × Slice Std.Usize × Std.Usize × Std.Usize =>
      s.root.val + 1 - st.2.2.2.val)
    (inv := fun st => st.2.2.2.val ≤ s.root.val + 1 ∧
      Traversed s live cursor φ v roots st.1 st.2.1 st.2.2.1 st.2.2.2.val)
    (post := fun result =>
      Traversed s live cursor φ v roots result.2.1 result.2.2 result.1 (s.root.val + 1))
    (body := fun st => or.bisimulation.write_nodes_loop.body s.challenges s.replies s.root bits
      st.1 st.2.1 st.2.2.1 st.2.2.2)
    (x := (v, roots, 1#usize, 0#usize))
  · rintro ⟨w, out, next, i⟩ inv
    simp only at inv
    obtain ⟨bound, doneRows⟩ := inv
    unfold or.bisimulation.write_nodes_loop.body
    by_cases le : i ≤ s.root
    · rw [if_pos le]
      rw [UScalar.le_equiv] at le
      have hi := le.trans_lt shape.root
      have fit : roots.length ≤ Usize.max := Slice.length_ineq roots
      have one : (1#usize : Std.Usize).val = 1 := by simp
      obtain ⟨succ, hs, hsv⟩ := spec_imp_exists
        (Usize.add_spec (x := i) (y := 1#usize) (by omega))
      rw [one] at hsv
      simp only [layout.contains i le, bind_tc_ok]
      have step := layout.step _ hi le
      cases selected : live i.val with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hs, bind_tc_ok, Aeneas.Std.uncurry, spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [hsv]
        exact doneRows.skip selected (by simpa [selected] using step)
      | true =>
        obtain ⟨c, hc, rfl⟩ := spec_imp_exists (Slice.index_usize_spec s.challenges i hi)
        let c := s.challenges.val[i.val]
        let children := fun k => φ (s.replies.val.getD (c.replies_start.val + k) 0#usize).val
        have pos : 0 < next.val := doneRows.written.mono
        have nextPos : cursor (i.val + 1) = next.val + cost c := by
          simpa only [selected, ↓reduceIte, doneRows.position] using step
        have capacity : next.val + cost c ≤ w.length := by
          rw [doneRows.written.length, len, ← nextPos]
          exact cursor_le shape layout (by omega)
        have childrenReady : ∀ k, k < c.replies_len.val →
            ∀ hk : c.replies_start.val + k < s.replies.length,
            let j := s.replies.val[c.replies_start.val + k].val
            ∃ hj : j < out.length, out.val[j].val < next.val ∧
              Represents w out.val[j].val (children k) := by
          intro k hk hlen
          have prior := shape.prior _ hi k hk hlen
          have marked := layout.closed _ hi le selected k hk hlen
          obtain ⟨a, atJ, _, earlier, rep⟩ := doneRows.address _ prior marked
          have inside := prior.trans_le le |>.trans room
          rw [← doneRows.length] at inside
          rw [List.getElem?_eq_getElem inside] at atJ
          cases Option.some.inj atJ
          exact ⟨inside, earlier,
            by simpa only [children, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen,
              Option.getD_some] using rep⟩
        obtain ⟨last, u, hw, hwv, extendsRows, atEnd, labels⟩ := record c s.replies out w next children
          (shape.range _ hi) capacity pos (doneRows.written.keep (by decide) (.tt truth))
          childrenReady
        have lastPos := hwv.trans nextPos.symm
        obtain ⟨a, ha, hav⟩ := spec_imp_exists
          (Usize.sub_spec (x := last) (y := 1#usize) (by omega))
        have here : i.val < out.length := by rw [doneRows.length]; omega
        obtain ⟨updated, hu, rfl⟩ := spec_imp_exists (Slice.update_spec out i a here)
        have formula : Represents u (last.val - 1) (φ i.val) := by
          rw [expand i.val hi]
          exact atEnd
        simp only [↓reduceIte, hc, hw, ha, hu, hs, bind_tc_ok, Aeneas.Std.uncurry, spec_ok, c]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [hsv]
        exact doneRows.write selected here lastPos extendsRows formula (by simpa using hav.1) hi labels
    · rw [if_neg le]
      rw [UScalar.le_equiv] at le
      have finish : i.val = s.root.val + 1 := by omega
      simp only [spec_ok]
      exact finish ▸ doneRows
  · simp only
    refine ⟨by simp, ?_, ?_, ?_, rfl, fun _ h _ => by simp at h, fun _ _ => rfl⟩
    · simp [layout.start]
    · simp only [modalLabels, rowLabels]
      cases head : v.val with
      | nil => simp [head] at truth
      | cons x xs =>
        simp [head] at truth
        simp [truth]
    · simpa using Extends.refl v 1

/-- The writer initializes the entire planned buffer. Its final node represents the
formula obtained by expanding the actual root, including its shared children. The
modal nodes carry exactly one label per live row, in traversal order. -/
theorem write_nodes_spec (record : WritesRecord) (s : Graph) (shape : Shape s)
    (bits : Bits) (size : ℕ) (live : ℕ → Bool) (cursor : ℕ → ℕ)
    (layout : Layout s bits size live cursor) (φ : ℕ → Term)
    (expand : ∀ i (hi : i < s.challenges.length), φ i = readRow s.challenges.val[i]
      (fun k => φ (s.replies.val.getD (s.challenges.val[i].replies_start.val + k) 0#usize).val))
    (v : Buffer) (roots : Slice Std.Usize) (len : v.length = size)
    (room : s.root.val < roots.length) (truth : v.val[0]? = some .True) :
    ∃ last w out, or.bisimulation.write_nodes s bits v roots = ok (last, w, out) ∧
      last.val = size ∧ w.length = size ∧ (∀ j, j < size → ∃ ψ, Represents w j ψ) ∧
      Represents w (size - 1) (φ s.root.val) ∧
      modalLabels w size = rowLabels s live (s.root.val + 1) := by
  obtain ⟨⟨last, w, out⟩, call, h⟩ := spec_imp_exists
    (traverse record s shape bits size live cursor layout φ expand v roots len room truth)
  simp only at h
  have endPos := h.position.trans layout.finish
  refine ⟨last, w, out, call, endPos, h.written.length.trans len, ?_, ?_, endPos ▸ h.labels⟩
  · intro j hj
    cases j with
    | zero => exact ⟨.tt, h.written.keep (by decide) (.tt truth)⟩
    | succ j => exact h.written.wrote _ (Nat.succ_pos _) (endPos.symm ▸ hj)
  · obtain ⟨a, _, atRoot, _, rep⟩ := h.address _ (Nat.lt_succ_self _) layout.root
    rw [layout.finish] at atRoot
    exact atRoot ▸ rep

/-- Scratch indices for unmarked records and all indices past the root are untouched.
Each marked row stores the address of its final node. -/
theorem write_nodes_scratch (record : WritesRecord) (s : Graph) (shape : Shape s)
    (bits : Bits) (size : ℕ) (live : ℕ → Bool) (cursor : ℕ → ℕ)
    (layout : Layout s bits size live cursor) (φ : ℕ → Term)
    (expand : ∀ i (hi : i < s.challenges.length), φ i = readRow s.challenges.val[i]
      (fun k => φ (s.replies.val.getD (s.challenges.val[i].replies_start.val + k) 0#usize).val))
    (v : Buffer) (roots : Slice Std.Usize) (len : v.length = size)
    (room : s.root.val < roots.length) (truth : v.val[0]? = some .True)
    {last : Std.Usize} {w : Buffer} {out : Slice Std.Usize}
    (call : or.bisimulation.write_nodes s bits v roots = ok (last, w, out)) :
    out.length = roots.length ∧
      (∀ j, s.root.val < j ∨ live j = false → out.val[j]? = roots.val[j]?) ∧
      (∀ j, j ≤ s.root.val → live j = true →
        ∃ a : Std.Usize, out.val[j]? = some a ∧ a.val = cursor (j + 1) - 1 ∧
          a.val < last.val ∧ Represents w a.val (φ j)) := by
  have spec := traverse record s shape bits size live cursor layout φ expand v roots len room truth
  rw [call, spec_ok] at spec
  exact ⟨spec.length, spec.untouched, fun j le => spec.address j (Nat.lt_succ_of_le le)⟩

end Issy.Bisimulation.Writer

/-- info: 'Issy.Bisimulation.Writer.write_nodes_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Writer.write_nodes_spec

/-- info: 'Issy.Bisimulation.Writer.write_nodes_scratch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Writer.write_nodes_scratch
