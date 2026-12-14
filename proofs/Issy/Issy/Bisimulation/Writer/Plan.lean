import Issy.Bisimulation.Writer.Layout
import Issy.Bisimulation.Native

/-! Correctness of the reverse size pass of the extracted modal DAG writer. -/

namespace Issy.Bisimulation.Writer

open Aeneas Aeneas.Std Result ControlFlow WP

/-- Starting at the root, follow any number of cited reply indices. -/
inductive Reach (s : Graph) : ℕ → Prop where
  | root : Reach s s.root.val
  | reply {i : ℕ} (hi : i < s.challenges.length) (parent : Reach s i)
      (k : ℕ) (hk : k < s.challenges.val[i].replies_len.val)
      (h : s.challenges.val[i].replies_start.val + k < s.replies.length) :
      Reach s s.replies.val[s.challenges.val[i].replies_start.val + k].val

private def marked (bits : Bits) (i : ℕ) : Bool :=
  (FixedBitRows.arow bits (i / 64)).val.testBit (i % 64)

private theorem mark_spec (bits : Bits) (i : Std.Usize) (hi : i.val < 4096) :
    ∃ out, or.bisimulation.Reachable.mark bits i = ok out ∧
      ∀ j, marked out j = true ↔ marked bits j = true ∨ j = i.val := by
  obtain ⟨r, hr, hrv⟩ := spec_imp_exists (Usize.rem_spec i (y := 64#usize) (by simp))
  obtain ⟨q, hq, hqv⟩ := spec_imp_exists (Usize.div_spec i (y := 64#usize) (by simp))
  have sixtyFour : (64#usize : Std.Usize).val = 64 := by simp
  rw [sixtyFour] at hrv hqv
  have hrow : q.val < 64 := by omega
  obtain ⟨mask, hm, hmv⟩ := FixedBitRows.shift_one_val r (by omega)
  obtain ⟨word, hw, hwv⟩ := FixedBitRows.index_eq_arow bits q hrow
  obtain ⟨out, ho, hov⟩ := spec_imp_exists
    (Array.update_spec bits q (word ||| mask) (by simp; omega))
  refine ⟨out, ?_, ?_⟩
  · simp only [or.bisimulation.Reachable.mark, hr, hm, hq, hw, ho, lift, bind_tc_ok]
  intro j
  rw [hov, marked, FixedBitRows.arow_set _ _ _ hrow]
  by_cases same : j / 64 = q.val
  · rw [if_pos same, Native.testBit_or_pow _ _ hmv, hwv, marked, same]
    exact or_congr Iff.rfl (by omega)
  · rw [if_neg same, marked, or_iff_left (by omega : j ≠ i.val)]

private theorem contains_spec (bits : Bits) (i : Std.Usize) (hi : i.val < 4096) :
    or.bisimulation.Reachable.contains bits i = ok (marked bits i.val) := by
  obtain ⟨r, hr, hrv⟩ := spec_imp_exists (Usize.rem_spec i (y := 64#usize) (by simp))
  obtain ⟨q, hq, hqv⟩ := spec_imp_exists (Usize.div_spec i (y := 64#usize) (by simp))
  have sixtyFour : (64#usize : Std.Usize).val = 64 := by simp
  rw [sixtyFour] at hrv hqv
  obtain ⟨mask, hm, hmv⟩ := FixedBitRows.shift_one_val r (by omega)
  obtain ⟨word, hw, hwv⟩ := FixedBitRows.index_eq_arow bits q (by omega)
  simp only [or.bisimulation.Reachable.contains, hr, hm, hq, hw, lift, bind_tc_ok]
  rw [marked, ← hqv, ← hrv, ← hwv]
  have clear := Native.and_pow_eq_zero word mask hmv
  cases state : word.val.testBit r.val <;> simp_all

/-- Every reply up to an offset in this row is marked. -/
private def Covered (s : Graph) (i : ℕ) (hi : i < s.challenges.length)
    (bits : Bits) (n : ℕ) : Prop :=
  ∀ k, k < n → ∀ h : s.challenges.val[i].replies_start.val + k < s.replies.length,
    marked bits s.replies.val[s.challenges.val[i].replies_start.val + k].val = true

private def Sound (s : Graph) (bits : Bits) : Prop :=
  ∀ j, marked bits j = true → Reach s j

private def Preserves (bits out : Bits) : Prop :=
  ∀ j, marked bits j = true → marked out j = true

private theorem replies_spec (s : Graph) (shape : Shape s) (i : ℕ)
    (hi : i < s.challenges.length) (parent : Reach s i) (bits : Bits) (sound : Sound s bits) :
    or.bisimulation.plan_loop0_loop0 s.replies bits s.challenges.val[i].replies_start
        s.challenges.val[i].replies_len 0#usize ⦃ out =>
      Preserves bits out ∧ Sound s out ∧
      Covered s i hi out s.challenges.val[i].replies_len.val ⦄ := by
  let c := s.challenges.val[i]
  have range : c.replies_start.val + c.replies_len.val ≤ s.replies.length := shape.range i hi
  unfold or.bisimulation.plan_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun st : Bits × Std.Usize => c.replies_len.val - st.2.val)
    (inv := fun st => st.2.val ≤ c.replies_len.val ∧ Preserves bits st.1 ∧ Sound s st.1 ∧
      Covered s i hi st.1 st.2.val)
    (post := fun out => Preserves bits out ∧ Sound s out ∧ Covered s i hi out c.replies_len.val)
    (body := fun st => or.bisimulation.plan_loop0_loop0.body s.replies
      c.replies_start c.replies_len st.1 st.2)
    (x := (bits, 0#usize))
  · rintro ⟨current, off⟩ inv
    simp only at inv
    obtain ⟨le, keep, soundNow, covered⟩ := inv
    unfold or.bisimulation.plan_loop0_loop0.body
    by_cases hlt : off < c.replies_len
    · rw [if_pos hlt]
      rw [UScalar.lt_equiv] at hlt
      have fit : s.replies.length ≤ Usize.max := Slice.length_ineq s.replies
      obtain ⟨p, hp, hpv⟩ := spec_imp_exists
        (Usize.add_spec (x := c.replies_start) (y := off) (by omega))
      have within : c.replies_start.val + off.val < s.replies.length := by omega
      obtain ⟨child, hc, hcv⟩ := spec_imp_exists
        (Slice.index_usize_spec s.replies p (by omega))
      have childEq : child = s.replies.val[c.replies_start.val + off.val] := by
        rw [hcv]
        exact getElem_congr rfl hpv _
      have childLt : child.val < i := by
        rw [childEq]
        exact shape.prior i hi off.val hlt within
      have childReach : Reach s child.val := by
        rw [childEq]
        exact Reach.reply hi parent off.val hlt within
      have size := shape.size
      obtain ⟨out, ho, markedOut⟩ := mark_spec current child (by omega)
      have one : (1#usize : Std.Usize).val = 1 := by simp
      obtain ⟨next, hn, hnv⟩ := spec_imp_exists
        (Usize.add_spec (x := off) (y := 1#usize) (by omega))
      rw [one] at hnv
      simp only [hp, hc, ho, hn, bind_tc_ok, spec_ok]
      refine ⟨⟨by omega, fun j hj => (markedOut j).mpr (.inl (keep j hj)), ?_, ?_⟩, by omega⟩
      · intro j hj
        rcases (markedOut j).mp hj with prev | rfl
        · exact soundNow j prev
        · exact childReach
      · intro k hk h
        apply (markedOut _).mpr
        rcases Nat.lt_or_ge k off.val with before | last
        · exact .inl (covered k before h)
        · have eq : k = off.val := by omega
          subst k
          exact .inr (congrArg UScalar.val childEq.symm)
    · rw [if_neg hlt]
      rw [UScalar.lt_equiv] at hlt
      have eq : off.val = c.replies_len.val := by omega
      simp only [spec_ok]
      exact ⟨keep, soundNow, eq ▸ covered⟩
  · exact ⟨by simp, fun _ h => h, sound, fun k hk => by simp at hk⟩

/-- A right challenge with 64 replies costs at most 129 nodes. The shared
truth node and 4096 such rows fit in the modeled machine word. -/
private theorem room : 528385 ≤ Usize.max := by scalar_tac

private theorem cost_spec (c : Row) (width : c.replies_len.val ≤ 64) (nodes : Std.Usize)
    (fit : nodes.val + 129 ≤ 528385) :
    ∃ neg pos inc total : Std.Usize,
      (if c.from_left then ok 0#usize else c.replies_len + 1#usize) = ok neg ∧
      (if c.replies_len = 0#usize then ok 1#usize else ok c.replies_len) = ok pos ∧
      (pos + neg : Result Std.Usize) = ok inc ∧
      Usize.checked_add nodes inc = some total ∧
      total.val = nodes.val + cost c ∧ cost c ≤ 129 := by
  have cap := room
  have one : (1#usize : Std.Usize).val = 1 := by simp
  have zero : (0#usize : Std.Usize).val = 0 := by simp
  have negSpec : ∃ neg : Std.Usize,
      (if c.from_left then ok 0#usize else c.replies_len + 1#usize) = ok neg ∧
      neg.val = (if c.from_left then 0 else c.replies_len.val + 1) := by
    split
    · exact ⟨_, rfl, zero⟩
    · obtain ⟨neg, hn, hnv⟩ := spec_imp_exists
        (Usize.add_spec (x := c.replies_len) (y := 1#usize) (by omega))
      exact ⟨neg, hn, by omega⟩
  have posSpec : ∃ pos : Std.Usize,
      (if c.replies_len = 0#usize then ok 1#usize else ok c.replies_len) = ok pos ∧
      pos.val = max c.replies_len.val 1 := by
    split <;> rename_i h <;> rw [UScalar.eq_equiv] at h <;> exact ⟨_, rfl, by omega⟩
  obtain ⟨neg, hn, hnv⟩ := negSpec
  obtain ⟨pos, hp, hpv⟩ := posSpec
  have amount : pos.val + neg.val = cost c := by rw [hpv, hnv, cost]
  have small : cost c ≤ 129 := by unfold cost; split <;> omega
  obtain ⟨inc, hi, hiv⟩ := spec_imp_exists
    (Usize.add_spec (x := pos) (y := neg) (by omega))
  have checked := Usize.checked_add_bv_spec nodes inc
  cases ht : Usize.checked_add nodes inc with
  | none => rw [ht] at checked; simp only at checked; omega
  | some total =>
    rw [ht] at checked
    exact ⟨neg, pos, inc, total, hn, hp, hi, ht, by rw [checked.2.1, hiv, amount], small⟩

private noncomputable def live (s : Graph) (i : ℕ) : Bool := by
  classical
  exact decide (Reach s i)

private theorem live_iff (s : Graph) (i : ℕ) : live s i = true ↔ Reach s i := by
  simp [live]

private noncomputable def cursor (s : Graph) : ℕ → ℕ
  | 0 => 1
  | i + 1 => cursor s i + if hi : i < s.challenges.length then
      (if live s i then cost s.challenges.val[i] else 0) else 0

private theorem cursor_step (s : Graph) (i : ℕ) (hi : i < s.challenges.length) :
    cursor s (i + 1) = cursor s i + if live s i then cost s.challenges.val[i] else 0 := by
  rw [cursor, dif_pos hi]

/-- A cut separates unvisited lower indices from the fully processed suffix.
The processed suffix has already marked every child of each reachable row. -/
private structure Scanned (s : Graph) (bits : Bits) (cut : ℕ) : Prop where
  root : marked bits s.root.val = true
  sound : Sound s bits
  covered : ∀ i (hi : i < s.challenges.length), cut ≤ i → Reach s i →
    Covered s i hi bits s.challenges.val[i].replies_len.val

private theorem Scanned.complete {s : Graph} {bits : Bits} {cut : ℕ}
    (scan : Scanned s bits cut) (shape : Shape s) {j : ℕ} (reach : Reach s j)
    (ready : cut ≤ j + 1) : marked bits j = true := by
  cases reach with
  | root => exact scan.root
  | @reply i hi parent k hk h =>
    have prior := shape.prior i hi k hk h
    exact scan.covered i hi (by omega) parent k hk h

private theorem Scanned.advance {s : Graph} {bits out : Bits} {i : ℕ}
    (scan : Scanned s bits (i + 1)) (hi : i < s.challenges.length)
    (keep : Preserves bits out) (sound : Sound s out)
    (current : Reach s i → Covered s i hi out s.challenges.val[i].replies_len.val) :
    Scanned s out i := by
  refine ⟨keep _ scan.root, sound, ?_⟩
  intro j hj h reach
  rcases Nat.eq_or_lt_of_le h with rfl | after
  · exact current reach
  · exact fun k hk pos => keep _ (scan.covered j hj after reach k hk pos)

/-- The reverse accumulator and the unprocessed forward prefix sum to a
constant. Both count the shared truth node, hence the extra one. -/
private structure Inv (s : Graph) (bits : Bits) (nodes cut : Std.Usize) : Prop where
  bound : cut.val ≤ s.root.val + 1
  fit : nodes.val + cut.val * 129 ≤ 528385
  balance : nodes.val + cursor s cut.val = 1 + cursor s (s.root.val + 1)
  scan : Scanned s bits cut.val

private theorem reverse_spec (s : Graph) (shape : Shape s)
    (bits : Bits) (nodes cut : Std.Usize) (start : Inv s bits nodes cut) :
    or.bisimulation.plan_loop0 s.challenges s.replies bits nodes cut ⦃ result =>
      ∃ out size, result = some (out, size) ∧ Scanned s out 0 ∧
        cursor s (s.root.val + 1) = size.val ⦄ := by
  unfold or.bisimulation.plan_loop0
  apply loop.spec_decr_nat
    (measure := fun st : Bits × Std.Usize × Std.Usize => st.2.2.val)
    (inv := fun st => Inv s st.1 st.2.1 st.2.2)
    (post := fun result => ∃ out size, result = some (out, size) ∧ Scanned s out 0 ∧
      cursor s (s.root.val + 1) = size.val)
    (body := fun st => or.bisimulation.plan_loop0.body s.challenges s.replies
      st.1 st.2.1 st.2.2)
    (x := (bits, nodes, cut))
  · rintro ⟨current, acc, stop⟩ state
    change Inv s current acc stop at state
    obtain ⟨bound, fit, balance, scan⟩ := state
    unfold or.bisimulation.plan_loop0.body
    have zero : (0#usize : Std.Usize).val = 0 := by simp
    have one : (1#usize : Std.Usize).val = 1 := by simp
    by_cases more : stop > 0#usize
    · rw [if_pos more]
      rw [gt_iff_lt, UScalar.lt_equiv] at more
      obtain ⟨i, minus, iv, _⟩ := spec_imp_exists
        (Usize.sub_spec (x := stop) (y := 1#usize) (by omega))
      have step : stop.val = i.val + 1 := by omega
      have root := shape.root
      have size := shape.size
      have hi : i.val < s.challenges.length := by omega
      have read := contains_spec current i (by omega)
      rw [step] at scan
      rw [step, cursor_step s i.val hi] at balance
      simp only [minus, read, bind_tc_ok]
      by_cases selected : marked current i.val = true
      · rw [if_pos selected]
        have reach := scan.sound _ selected
        rw [if_pos ((live_iff s _).mpr reach)] at balance
        obtain ⟨c, hc, hcv⟩ := spec_imp_exists (Slice.index_usize_spec s.challenges i hi)
        obtain ⟨out, run, keep, sound, covered⟩ := spec_imp_exists
          (replies_spec s shape i.val hi reach current scan.sound)
        obtain ⟨neg, pos, inc, total, hn, hp, hinc, ht, htotal, small⟩ :=
          cost_spec s.challenges.val[i.val] (shape.width i.val hi) acc (by omega)
        simp only [hc, hcv, run, hn, hp, hinc, ht, bind_tc_ok, lift, spec_ok]
        exact ⟨⟨by omega, by omega, by omega, scan.advance hi keep sound (fun _ => covered)⟩,
          by omega⟩
      · rw [if_neg selected]
        have missed : ¬ Reach s i.val := fun reach =>
          selected (scan.complete shape reach (by omega))
        rw [if_neg (mt (live_iff s _).mp missed)] at balance
        simp only [spec_ok]
        exact ⟨⟨by omega, by omega, by omega, scan.advance hi (fun _ h => h) scan.sound
          (fun h => (missed h).elim)⟩, by omega⟩
    · rw [if_neg more]
      rw [gt_iff_lt, UScalar.lt_equiv] at more
      have done : stop.val = 0 := by omega
      rw [done] at scan
      rw [done, cursor] at balance
      simp only [spec_ok]
      exact ⟨current, acc, rfl, scan, by omega⟩
  · exact start

private theorem atMostRoot {s : Graph} (shape : Shape s) {i : ℕ} (reach : Reach s i) :
    i ≤ s.root.val := by
  induction reach with
  | root => exact le_rfl
  | @reply j hj _ k hk h ih => exact (shape.prior j hj k hk h).le.trans ih

private theorem run_plan (s : Graph) (shape : Shape s) :
    ∃ out size, or.bisimulation.plan s = ok (some (out, size)) ∧ Scanned s out 0 ∧
      cursor s (s.root.val + 1) = size.val := by
  have root := shape.root
  have size := shape.size
  have cap := room
  have one : (1#usize : Std.Usize).val = 1 := by simp
  obtain ⟨bits, mark, initial⟩ := mark_spec (Array.repeat 64#usize 0#u64) s.root (by omega)
  obtain ⟨cut, add, cutv⟩ := spec_imp_exists
    (Usize.add_spec (x := s.root) (y := 1#usize) (by omega))
  rw [one] at cutv
  have start : Inv s bits 1#usize cut := by
    refine ⟨by omega, by omega, by rw [one, cutv], ?_⟩
    refine ⟨(initial _).mpr (.inr rfl), ?_, ?_⟩
    · intro i hi
      rcases (initial i).mp hi with empty | eq
      · simp [marked, FixedBitRows.arow_repeat] at empty
      · rw [eq]
        exact .root
    · intro i _ after reach
      have := atMostRoot shape reach
      omega
  obtain ⟨result, run, out, total, eq, scan, finish⟩ :=
    spec_imp_exists (reverse_spec s shape bits 1#usize cut start)
  refine ⟨out, total, ?_, scan, finish⟩
  simp only [or.bisimulation.plan, mark, add, bind_tc_ok, run, eq]

/-- The production planner marks precisely the indices reachable from the root,
including shared descendants only once in the size. All 4096 bitmap positions
agree with the logical selection, even beyond the prefix used by the writer. -/
theorem plan_exact (s : Graph) (shape : Shape s) :
    ∃ bits size live cursor, or.bisimulation.plan s = ok (some (bits, size)) ∧
      Layout s bits size.val live cursor ∧ (∀ i, live i = true ↔ Reach s i) ∧
      ∀ i : Std.Usize, i.val < 4096 →
        or.bisimulation.Reachable.contains bits i = ok (live i.val) := by
  obtain ⟨bits, size, run, scan, finish⟩ := run_plan s shape
  have reads : ∀ i : Std.Usize, i.val < 4096 →
      or.bisimulation.Reachable.contains bits i = ok (live s i.val) := by
    intro i hi
    rw [contains_spec bits i hi]
    congr 1
    apply Bool.eq_iff_iff.mpr
    rw [live_iff]
    exact ⟨scan.sound _, fun reach => scan.complete shape reach (Nat.zero_le _)⟩
  refine ⟨bits, size, live s, cursor s, run, ?_, live_iff s, reads⟩
  refine ⟨(live_iff s _).mpr .root, ?_, ?_, rfl, fun i hi _ => cursor_step s i hi, finish⟩
  · intro i bound
    exact reads i (lt_of_le_of_lt bound (lt_of_lt_of_le shape.root shape.size))
  · intro i hi _ selected k hk h
    exact (live_iff s _).mpr (.reply hi ((live_iff s _).mp selected) k hk h)

/-- The reverse pass succeeds and returns the layout consumed by the forward writer. -/
theorem plan_spec (s : Graph) (shape : Shape s) :
    ∃ bits size live cursor, or.bisimulation.plan s = ok (some (bits, size)) ∧
      Layout s bits size.val live cursor := by
  obtain ⟨bits, size, selected, next, run, layout, _⟩ := plan_exact s shape
  exact ⟨bits, size, selected, next, run, layout⟩

/-- info: 'Issy.Bisimulation.Writer.plan_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Writer.plan_exact

/-- info: 'Issy.Bisimulation.Writer.plan_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Writer.plan_spec

end Issy.Bisimulation.Writer
