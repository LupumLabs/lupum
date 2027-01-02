import Anna.Lines

/-! An overlong line consumes no further bytes without an explicit
    drain. A drain stops at the first LF, the end of the chunk or
    the budget limit, whichever comes first. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP
open anna.line Anna.Lines Anna.Routes

namespace Anna.Resync

def pending (s : State) (held : Std.Usize) : Std.Usize :=
  match s with
  | .Open => held
  | .Ended | .TooLong => 0#usize

def after (held : Nat) : Cut → State
  | .More => .Open
  | .Line _ => if 0 < held then .Ended else .Open
  | .Over _ => .TooLong

/-- Emitting a line assembled from pending bytes enters `Ended`.
    Those bytes contribute nothing to the next scan. -/
theorem next_exact (s : State) (held max : Std.Usize) (input : Slice Std.U8)
    (active : s ≠ .TooLong) (fits : (pending s held).val ≤ max.val)
    (bounded : max.val ≤ sliceMax.val) :
    ∃ cut, s.next held max input = ok (cut, after (pending s held).val cut) ∧
      Boundary (pending s held).val max.val input.val cut := by
  obtain ⟨cut, run, valid⟩ := read_exact (pending s held) max input fits bounded
  refine ⟨cut, ?_, valid⟩
  cases s <;> cases cut <;> simp [pending] at active run ⊢ <;>
    simp [State.next, run, after, gt_iff_lt]
  split <;> simp_all

/-- info: 'Anna.Resync.next_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms next_exact

theorem sticky (held max : Std.Usize) (input : Slice Std.U8) :
    State.next .TooLong held max input = ok (.Over 0#usize, .TooLong) := rfl

/-- info: 'Anna.Resync.sticky' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sticky

/-- The returned piece excludes LF. The caller keeps precisely the unread suffix. -/
def slices (x : Slice Std.U8) (s : State) : Cut → Piece × Slice Std.U8 × State
  | .More => (.More x, ⟨[], Nat.zero_le _⟩, s)
  | .Line i => (.Line ⟨x.val.take i.val, by rw [List.length_take]; scalar_tac⟩,
      ⟨x.val.drop (i.val + 1), by scalar_tac⟩, s)
  | .Over n => (.Over, x.drop n, s)

theorem split_exact (s : State) (held max : Std.Usize) (x : Slice Std.U8)
    (fits : (pending s held).val ≤ max.val) (bounded : max.val ≤ sliceMax.val) :
    ∃ cut t, s.next held max x = ok (cut, t) ∧ s.split held max x = ok (slices x t cut) := by
  by_cases active : s ≠ .TooLong
  · obtain ⟨cut, run, valid⟩ := next_exact s held max x active fits bounded
    refine ⟨_, _, run, ?_⟩
    cases valid with
    | more =>
      simp [State.split, run, slices, core.slice.index.SliceIndexRangeFromUsizeSlice.index]
      apply Subtype.ext
      simp
    | over n _ within _ =>
      simp [State.split, run, slices, core.slice.index.SliceIndexRangeFromUsizeSlice.index, within]
    | line i _ present _ _ =>
      obtain ⟨⟨a, b⟩, cut, _, size, front, back⟩ :=
        spec_imp_exists (core.slice.Slice.split_at.spec x i present.le)
      have room : (1#usize).val ≤ b.val.length := by
        change b.val.length = x.val.length - i.val at size
        change 1 ≤ _
        omega
      have skip : core.slice.index.SliceIndexRangeFromUsizeSlice.index
          { start := 1#usize } b = ok (b.drop 1#usize) := by
        rw [core.slice.index.SliceIndexRangeFromUsizeSlice.index, if_pos room]
      simp [State.split, run, cut, slices, skip]
      exact ⟨Subtype.ext front, Subtype.ext (by simp [back, List.drop_drop])⟩
  · rw [not_ne_iff.mp active]
    exact ⟨_, _, sticky held max x, by
      simp [State.split, sticky, slices, core.slice.index.SliceIndexRangeFromUsizeSlice.index]⟩

/-- info: 'Anna.Resync.split_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms split_exact

theorem idle (s : State) (input : Slice Std.U8) (limit : Std.Usize) (active : s ≠ .TooLong) :
    s.drain input limit = ok (.Done 0#usize, s) := by
  cases s with
  | TooLong => exact (active rfl).elim
  | _ => rfl

/-- info: 'Anna.Resync.idle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms idle

inductive Progress (xs : Bytes) (budget : Nat) : Nat → State → Prop where
  | wait (clear : Clear (xs.take budget)) : Progress xs budget (min xs.length budget) .TooLong
  | done (body : Bytes) (clear : Clear body) (first : body ++ [lf] <+: xs)
      (spent : body.length < budget) : Progress xs budget (body.length + 1) .Open

def report (n : Std.Usize) : State → Drain
  | .Open => .Done n
  | .TooLong | .Ended => .More n

theorem drain_exact (input : Slice Std.U8) (limit : Std.Usize) :
    ∃ n s, State.drain .TooLong input limit = ok (report n s, s) ∧
      (report n s).consumed = ok n ∧ Progress input.val limit.val n.val s ∧
      n.val ≤ input.val.length ∧ n.val ≤ limit.val := by
  obtain ⟨found, scan, first⟩ := newline_exact input limit
  simp only [State.drain, scan, bind_tc_ok]
  cases first with
  | hit i within present clear split =>
    obtain ⟨n, add, value⟩ := spec_imp_exists
      (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have inc : n.val = i.val + 1 := by simpa using value
    refine ⟨n, .Open, by simp [add, report], rfl, ?_, by omega, by omega⟩
    have len : (input.val.take i.val).length = i.val := by
      rw [List.length_take, min_eq_left present.le]
    rw [inc, ← len]
    exact .done _ clear ⟨input.val.drop (i.val + 1), by simpa using split⟩ (by omega)
  | miss clear =>
    obtain ⟨n, run, size⟩ := spec_imp_exists
      (core.cmp.Ord.min.trait_default_Usize.spec input.len limit)
    have len : n.val = min input.val.length limit.val := by simp [size]
    exact ⟨n, .TooLong, by simp [run, report], rfl, by rw [len]; exact .wait clear,
      by omega, by omega⟩

/-- info: 'Anna.Resync.drain_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms drain_exact

theorem recover (input : Slice Std.U8) (limit : Std.Usize) :
    ∃ n s, State.drain_overlong .TooLong input limit = ok (report n s, s, input.drop n) ∧
      Progress input.val limit.val n.val s ∧ n.val ≤ input.val.length ∧ n.val ≤ limit.val := by
  obtain ⟨n, s, step, consumed, good, within, bound⟩ := drain_exact input limit
  refine ⟨n, s, ?_, good, within, bound⟩
  simp [State.drain_overlong, step, consumed,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index, within]

/-- info: 'Anna.Resync.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms recover

theorem unchanged (s : State) (input : Slice Std.U8) (limit : Std.Usize) (active : s ≠ .TooLong) :
    s.drain_overlong input limit = ok (.Done 0#usize, s, input) := by
  simp [State.drain_overlong, idle s input limit active, Drain.consumed,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index]
  apply Subtype.ext
  change input.val.drop 0 = input.val
  simp

/-- info: 'Anna.Resync.unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms unchanged

theorem unique {xs : Bytes} {budget n m : Nat} {s t : State}
    (first : Progress xs budget n s) (second : Progress xs budget m t) : n = m ∧ s = t := by
  cases first with
  | wait clear =>
    cases second with
    | wait => exact ⟨rfl, rfl⟩
    | done body _ pre spent =>
      have le := before pre (List.take_prefix budget xs) clear
      have size := pre.length_le
      simp only [List.length_append, List.length_singleton, List.length_take] at le size
      omega
  | done a clean pre spend =>
    cases second with
    | wait clear =>
      have le := before pre (List.take_prefix budget xs) clear
      have size := pre.length_le
      simp only [List.length_append, List.length_singleton, List.length_take] at le size
      omega
    | done b clear other =>
      have ab := before pre ((List.prefix_append b [lf]).trans other) clear
      have ba := before other ((List.prefix_append a [lf]).trans pre) clean
      exact ⟨by omega, rfl⟩

/-- info: 'Anna.Resync.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms unique

/-- Keep the unused budget between chunks. A newline in the first
    chunk leaves the second entirely untouched. -/
theorem append {a b : Bytes} {budget n m : Nat} {s t : State}
    (first : Progress a budget n s) (second : Progress b (budget - n) m t) :
    match s with
    | .Open => Progress (a ++ b) budget n .Open
    | _ => Progress (a ++ b) budget (n + m) t := by
  cases first with
  | done body clear pre spent =>
    exact .done body clear (pre.trans (List.prefix_append a b)) spent
  | wait clear =>
    cases second with
    | wait clean =>
      simp only
      rw [show min a.length budget + min b.length (budget - min a.length budget) =
        min (a ++ b).length budget by rw [List.length_append]; omega]
      apply Progress.wait
      rw [List.take_append]
      rw [show budget - min a.length budget = budget - a.length by omega] at clean
      simp [Clear, show lf ∉ a.take budget from clear,
        show lf ∉ b.take (budget - a.length) from clean]
    | done body clean pre spent =>
      have enough : a.length ≤ budget := by omega
      rw [List.take_of_length_le enough] at clear
      simp only
      rw [min_eq_left enough,
        show a.length + (body.length + 1) = (a ++ body).length + 1 by simp [Nat.add_assoc]]
      apply Progress.done
      · simp [Clear, show lf ∉ a from clear, show lf ∉ body from clean]
      · obtain ⟨rest, rfl⟩ := pre
        exact ⟨rest, by simp [List.append_assoc]⟩
      · rw [List.length_append]; omega

/-- info: 'Anna.Resync.append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms append

/-- If the first chunk leaves recovery pending, draining the next
    chunk with the remaining allowance agrees with draining both. -/
theorem split (a b both : Slice Std.U8) (budget remaining used : Std.Usize)
    (joined : both.val = a.val ++ b.val)
    (left : State.drain .TooLong a budget = ok (.More used, .TooLong))
    (rest : remaining.val = budget.val - used.val) :
    ∃ m n s, State.drain .TooLong b remaining = ok (report m s, s) ∧
      State.drain .TooLong both budget = ok (report n s, s) ∧ n.val = used.val + m.val := by
  obtain ⟨u, first, run, _, spec, _⟩ := drain_exact a budget
  rw [left] at run
  have eq := Result.ok.inj run
  have state : first = .TooLong := (congrArg Prod.snd eq).symm
  subst first
  have count : used = u := Drain.More.inj (congrArg Prod.fst eq)
  subst u
  obtain ⟨m, s, right, _, second, _⟩ := drain_exact b remaining
  obtain ⟨n, t, total, _, whole, _⟩ := drain_exact both budget
  rw [rest] at second
  rw [joined] at whole
  obtain ⟨size, rfl⟩ := unique whole (append spec second)
  exact ⟨_, _, _, right, total, size⟩

/-- info: 'Anna.Resync.split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms split

/-- Reuse the unspent budget. The two returned slices together are
    the exact suffix of one drain, even if the budget ends inside a. -/
theorem recover_split (a b both : Slice Std.U8) (budget : Std.Usize)
    (joined : both.val = a.val ++ b.val) :
    ∃ u s remaining m n t,
      State.drain_overlong .TooLong a budget = ok (report u s, s, a.drop u) ∧
      budget - u = ok remaining ∧
      s.drain_overlong b remaining = ok (report m t, t, b.drop m) ∧
      State.drain_overlong .TooLong both budget = ok (report n t, t, both.drop n) ∧
      n.val = u.val + m.val ∧ (a.drop u).val ++ (b.drop m).val = (both.drop n).val := by
  obtain ⟨u, s, left, first, within, le⟩ := recover a budget
  obtain ⟨remaining, sub, value, _⟩ := spec_imp_exists (UScalar.sub_spec (x := budget) (y := u) le)
  obtain ⟨m, t, right, second, _, limit⟩ := recover b remaining
  obtain ⟨n, final, total, whole, _, _⟩ := recover both budget
  rw [value] at second
  rw [joined] at whole
  have combined := append first second
  have status : s = .Open ∨ s = .TooLong ∧ u.val = min a.val.length budget.val := by
    generalize u.val = k at first ⊢
    cases first with
    | done => exact .inl rfl
    | wait => exact .inr ⟨rfl, rfl⟩
  rcases status with rfl | ⟨rfl, spent⟩
  · obtain ⟨size, rfl⟩ := unique whole combined
    refine ⟨u, .Open, remaining, 0#usize, n, .Open, left, sub, ?_, total, ?_, ?_⟩
    · rw [unchanged _ _ _ (by simp)]
      rfl
    · exact size
    · simp [joined, size, List.drop_append_of_le_length within]
  · obtain ⟨size, rfl⟩ := unique whole combined
    refine ⟨u, .TooLong, remaining, m, n, _, left, sub, right, total, size, ?_⟩
    simp only [Slice.getElem!_val_drop, joined, size, List.drop_append]
    by_cases full : u.val = a.val.length
    · simp [full]
    · rw [show m.val = 0 by omega, Nat.add_zero, Nat.sub_eq_zero_of_le within]

/-- info: 'Anna.Resync.recover_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms recover_split

end Anna.Resync
