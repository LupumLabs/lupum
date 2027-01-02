import LupumKernel.Funs

/-! Exact contracts for the extracted integer transitions. -/

open Aeneas Aeneas.Std Result
open lupum.kernel

namespace LupumKernel.Proofs

set_option autoImplicit false

/-! ## Work and limits -/

private theorem max64_val : core.num.U64.MAX.val = Std.U64.max := by
  rw [Std.U64.max_eq]
  rfl

theorem charge_preserves_conservation (left units : Std.U64) :
    (units.val ≤ left.val → ∃ after,
      work_meter.charge left false units = ok (after, false) ∧
      after.val + units.val = left.val) ∧
    (left.val < units.val → work_meter.charge left false units = ok (left, true)) := by
  simp only [work_meter.charge, Bool.false_eq_true, ↓reduceIte, gt_iff_lt, UScalar.lt_equiv]
  constructor
  · intro fits
    obtain ⟨after, sub, amount, _⟩ :=
      WP.spec_imp_exists (UScalar.sub_spec (x := left) (y := units) fits)
    simp only [if_neg (Nat.not_lt.mpr fits), sub, bind_tc_ok]
    exact ⟨after, rfl, by omega⟩
  · intro over
    rw [if_pos over]

theorem poison_is_sticky (left reserved actual : Std.U64) :
    work_meter.charge left true reserved = ok (left, true) ∧
    work_meter.settle left true reserved actual = ok (left, true) := by
  exact ⟨rfl, rfl⟩

/-- A dropped reservation is a debit without a refund. -/
theorem forfeit_monotonicity (left units after : Std.U64) (poisoned next : Bool)
    (h : work_meter.charge left poisoned units = ok (after, next)) :
    after.val ≤ left.val := by
  cases poisoned
  · rcases le_or_gt units.val left.val with fits | over
    · obtain ⟨balance, debit, hbal⟩ := (charge_preserves_conservation left units).1 fits
      rw [debit] at h
      cases h
      omega
    · rw [(charge_preserves_conservation left units).2 over] at h
      cases h
      exact le_rfl
  · rw [(poison_is_sticky left units units).1] at h
    cases h
    exact le_rfl

theorem reserve_settle_exact_accounting (left reserved actual : Std.U64)
    (fits : reserved.val ≤ left.val) :
    ∃ balance, work_meter.charge left false reserved = ok (balance, false) ∧
      balance.val + reserved.val = left.val ∧
      (actual.val ≤ reserved.val → ∃ after,
        work_meter.settle balance false reserved actual = ok (after, false) ∧
        after.val + actual.val = left.val) ∧
      (reserved.val < actual.val →
        work_meter.settle balance false reserved actual = ok (balance, true)) := by
  obtain ⟨balance, debit, amount⟩ := (charge_preserves_conservation left reserved).1 fits
  refine ⟨balance, debit, amount, ?_, ?_⟩
  · intro le
    have cap := max64_val
    obtain ⟨room, hr, size, _⟩ := WP.spec_imp_exists (UScalar.sub_spec
      (x := core.num.U64.MAX) (y := balance) (by scalar_tac))
    have enough : reserved.val ≤ room.val := by scalar_tac
    obtain ⟨refund, hd, diff, _⟩ :=
      WP.spec_imp_exists (UScalar.sub_spec (x := reserved) (y := actual) le)
    obtain ⟨after, ha, sum⟩ := WP.spec_imp_exists
      (UScalar.add_spec (x := balance) (y := refund) (by scalar_tac))
    simp only [work_meter.settle, Bool.false_eq_true, ↓reduceIte, gt_iff_lt,
      UScalar.lt_equiv, if_neg (Nat.not_lt.mpr le), hr, bind_tc_ok,
      if_neg (Nat.not_lt.mpr enough), hd, ha]
    exact ⟨after, rfl, by omega⟩
  · intro over
    simp only [work_meter.settle, Bool.false_eq_true, ↓reduceIte,
      gt_iff_lt, UScalar.lt_equiv, over]

private theorem pick {ty : UScalarTy} (x y : UScalar ty) :
    (if x < y then ok x else ok y) = ok (x ⊓ y) := by
  split
  · rename_i h
    rw [inf_eq_left.mpr (le_of_lt h)]
  · rename_i h
    rw [inf_eq_right.mpr (le_of_not_gt h)]

/-- The meet bounds all three coordinates, including the target-sized byte limit. -/
theorem intersect_limits_attenuates (a b : Std.U64 × Std.U64 × Std.Usize) :
    work_meter.intersect a b = ok (a ⊓ b) ∧ (a ⊓ b) ≤ a ∧ (a ⊓ b) ≤ b := by
  refine ⟨?_, inf_le_left, inf_le_right⟩
  obtain ⟨x, y, z⟩ := a
  obtain ⟨d, e, f⟩ := b
  change (do
    let j ← if x < d then ok x else ok d
    let k ← if y < e then ok y else ok e
    if z < f then ok (j, k, z) else ok (j, k, f)) = ok (x ⊓ d, y ⊓ e, z ⊓ f)
  rw [pick x d, bind_tc_ok, pick y e, bind_tc_ok]
  split
  · rename_i h
    rw [inf_eq_left.mpr (le_of_lt h)]
  · rename_i h
    rw [inf_eq_right.mpr (le_of_not_gt h)]

theorem intersect_laws (a b c : Std.U64 × Std.U64 × Std.Usize) :
    work_meter.intersect a b = work_meter.intersect b a ∧
    work_meter.intersect a a = ok a ∧
    (work_meter.intersect a b >>= fun x => work_meter.intersect x c) =
      (work_meter.intersect b c >>= fun x => work_meter.intersect a x) := by
  simp only [(intersect_limits_attenuates _ _).1, bind_tc_ok]
  exact ⟨congrArg ok (inf_comm a b), congrArg ok (inf_idem a), congrArg ok (inf_assoc a b c)⟩

/-! ## Builder and episode decisions -/

/-- Rust consumes the builder, so no registration can follow a successful seal. -/
theorem schedule_poison_blocks_seal (poisoned : Bool) (depth : Std.U16) :
    step_fsm.can_seal poisoned depth =
      ok (decide (poisoned = false ∧ depth = 0#u16)) := by
  cases poisoned <;> simp [step_fsm.can_seal]

/-- Branch preflight uses the same guard but never installs the debit. -/
theorem terminal_blocks_step_and_branch (steps work : Std.U64) :
    step_fsm.begin true steps work = ok none ∧
    step_fsm.begin false 0#u64 work = ok none ∧
    step_fsm.begin false steps 0#u64 = ok none := by
  simp [step_fsm.begin]

theorem attempt_debits_once (steps work : Std.U64)
    (s : 0 < steps.val) (w : 0 < work.val) :
    ∃ n b, step_fsm.begin false steps work = ok (some (n, b)) ∧
      n.val + 1 = steps.val ∧ b.val + 1 = work.val := by
  have hs : steps ≠ 0#u64 := by scalar_tac
  have hw : work ≠ 0#u64 := by scalar_tac
  obtain ⟨n, hn, nval, _⟩ := WP.spec_imp_exists
    (UScalar.sub_spec (x := steps) (y := 1#u64) (by scalar_tac))
  obtain ⟨b, hb, bval, _⟩ := WP.spec_imp_exists
    (UScalar.sub_spec (x := work) (y := 1#u64) (by scalar_tac))
  simp only [step_fsm.begin, Bool.false_eq_true, ↓reduceIte, hs, hw, hn, hb, bind_tc_ok]
  exact ⟨n, b, rfl, by scalar_tac, by scalar_tac⟩

/-- Neither a refusal nor failed authorization can install a delta or a terminal flag. -/
theorem failed_attempt_preserves_committed_state (accepted authorized terminal : Bool) :
    step_fsm.publish accepted authorized terminal =
      ok (accepted && authorized, accepted && authorized && terminal) := by
  cases accepted <;> cases authorized <;> rfl

theorem evidence_fail_closed (required presented verified : Bool) :
    step_fsm.evidence_ready required presented verified =
      ok (verified && (!required || presented)) := by
  cases verified <;> cases required <;> rfl

/-- Cost equality is in natural numbers, so even a matching wrapped sum is rejected. -/
theorem verdict_hard_gate_soundness (passed : Bool) (failed spent verification cost : Std.U64) :
    step_fsm.valid_verdict passed failed spent verification cost =
      ok (decide ((passed = true → failed = 0#u64) ∧
        cost.val = spent.val + verification.val)) := by
  have cap := max64_val
  obtain ⟨room, sub, size, _⟩ := WP.spec_imp_exists
    (UScalar.sub_spec (x := core.num.U64.MAX) (y := spent) (by scalar_tac))
  have check : (do
      let i ← core.num.U64.MAX - spent
      if verification ≤ i then
        let total ← spent + verification
        ok (decide (cost = total))
      else ok false) = ok (decide (cost.val = spent.val + verification.val)) := by
    rw [sub, bind_tc_ok]
    split
    · obtain ⟨total, add, sum⟩ := WP.spec_imp_exists
        (UScalar.add_spec (x := spent) (y := verification) (by scalar_tac))
      rw [add, bind_tc_ok, ← sum]
      simp only [UScalar.eq_equiv]
    · have overflow : cost.val ≠ spent.val + verification.val := by scalar_tac
      simp [overflow]
  cases passed <;> by_cases h : failed = 0#u64 <;>
    simp only [step_fsm.valid_verdict, h, ↓reduceIte, Bool.false_eq_true, check,
      imp_self, true_implies, false_implies, true_and, false_and, decide_false]

theorem all_passed_iff (steps failed : Std.U64) :
    step_fsm.all_passed steps failed = ok (decide (steps.val ≠ 0 ∧ failed.val = 0)) := by
  by_cases h : steps = 0#u64
  · subst steps
    simp [step_fsm.all_passed]
  · have nonempty : steps.val ≠ 0 := by scalar_tac
    simp [step_fsm.all_passed, h, UScalar.eq_equiv, nonempty]

theorem episode_sticky_failure (steps failed : Std.U64) (passed : Bool)
    (room : steps.val < Std.U64.max) (valid : failed.val ≤ steps.val) :
    ∃ n f, step_fsm.record steps failed passed = ok (some (n, f)) ∧
      n.val = steps.val + 1 ∧ f.val = failed.val + (if passed then 0 else 1) ∧
      f.val ≤ n.val ∧ step_fsm.all_passed n f = ok (passed && decide (failed.val = 0)) := by
  have cap := max64_val
  have space : steps ≠ core.num.U64.MAX := by scalar_tac
  have bounded : ¬ failed > steps := by scalar_tac
  obtain ⟨n, hn, nval⟩ := WP.spec_imp_exists
    (UScalar.add_spec (x := steps) (y := 1#u64) (by scalar_tac))
  have npos : n.val ≠ 0 := by scalar_tac
  cases passed
  · obtain ⟨f, hf, fval⟩ := WP.spec_imp_exists
      (UScalar.add_spec (x := failed) (y := 1#u64) (by scalar_tac))
    have fpos : f.val ≠ 0 := by scalar_tac
    refine ⟨n, f, ?_, by scalar_tac, by scalar_tac, by scalar_tac, ?_⟩
    · simp [step_fsm.record, space, bounded, hn, hf]
    · simp [all_passed_iff, fpos]
  · refine ⟨n, failed, ?_, by scalar_tac, by simp, by scalar_tac, ?_⟩
    · simp [step_fsm.record, space, bounded, hn]
    · simp [all_passed_iff, npos]

theorem invalid_counters_rejected (steps failed : Std.U64) (passed : Bool)
    (invalid : steps = core.num.U64.MAX ∨ failed > steps) :
    step_fsm.record steps failed passed = ok none := by
  rcases invalid with full | bad
  · simp [step_fsm.record, full]
  · unfold step_fsm.record
    split <;> rfl

/-! ## Bounded rewards -/

def InRange (s : Int) : Prop := -10000 ≤ s ∧ s ≤ 10000

theorem score_admission (s : Std.I32) :
    score_gate.valid s = ok true ↔ InRange s.val := by
  unfold score_gate.valid InRange
  split_ifs <;> simp <;> scalar_tac

/-- `score_gate.adjust` never overflows on any `i32` input or `u64` tariff. -/
theorem adjust_total (s : Std.I32) (work unit : Std.U64) :
    ∃ y, score_gate.adjust s work unit = ok y ∧
      (unit.val = 0 → y = s) ∧
      (unit.val ≠ 0 →
        if 20000 ≤ work.val / unit.val then y.val = -10000
        else y.val = max (-10000) (s.val - (work.val / unit.val : Nat))) := by
  have cost := Std.U64.checked_div_bv_spec work unit
  unfold score_gate.adjust
  cases e : Std.U64.checked_div work unit with
  | none =>
    rw [e] at cost
    change unit.val = 0 at cost
    exact ⟨s, rfl, fun _ => rfl, fun h => absurd cost h⟩
  | some c =>
    rw [e] at cost
    obtain ⟨unitPos, amount, _⟩ := cost
    have unitNe : unit.val ≠ 0 := by omega
    rw [← amount]
    simp only [lift, bind_tc_ok]
    split
    · refine ⟨_, rfl, fun h => absurd h unitNe, fun _ => ?_⟩
      rw [if_pos (by scalar_tac)]
      scalar_tac
    · have sw : (IScalar.cast .I64 s).val = s.val :=
        IScalar.cast_inBounds_spec .I64 s (by scalar_tac)
      have cw : (UScalar.hcast .I64 c).val = c.val :=
        UScalar.hcast_inBounds_spec .I64 c (by scalar_tac)
      obtain ⟨net, sub, value⟩ := WP.spec_imp_exists
        (IScalar.sub_spec (x := IScalar.cast .I64 s) (y := UScalar.hcast .I64 c)
          (by scalar_tac) (by scalar_tac))
      rw [sub, bind_tc_ok]
      split
      · refine ⟨_, rfl, fun h => absurd h unitNe, fun _ => ?_⟩
        rw [if_neg (by scalar_tac)]
        scalar_tac
      · have nw : (IScalar.cast .I32 net).val = net.val :=
          IScalar.cast_inBounds_spec .I32 net (by scalar_tac)
        refine ⟨_, rfl, fun h => absurd h unitNe, fun _ => ?_⟩
        rw [if_neg (by scalar_tac)]
        scalar_tac

/-- The disabled tariff agrees with natural division by zero. -/
theorem adjusted_score (s : Std.I32) (work unit : Std.U64) (h : InRange s.val) :
    ∃ y, score_gate.adjust s work unit = ok y ∧ InRange y.val ∧
      y.val = max (-10000) (s.val - (work.val / unit.val : Nat)) := by
  obtain ⟨lo, hi⟩ := h
  obtain ⟨y, hy, hzero, hpos⟩ := adjust_total s work unit
  refine ⟨y, hy, ?_⟩
  by_cases hu : unit.val = 0
  · have hys := hzero hu
    subst hys
    exact ⟨⟨lo, hi⟩, by simp [hu, max_eq_right lo]⟩
  · have hv := hpos hu
    have hnn : (0 : Int) ≤ (work.val / unit.val : Nat) := Int.natCast_nonneg _
    split_ifs at hv with hbig
    · exact ⟨by unfold InRange; omega, by omega⟩
    · exact ⟨by unfold InRange; rw [hv]; exact ⟨le_max_left _ _, max_le (by omega) (by omega)⟩, hv⟩

/-- In a disjoint group, any boundary in the gap gives the identity. -/
def boundary (best worst : Int) : Int :=
  if best < worst then best + 1 else max (-9999) ((worst + best + 1) / 2)

def shaped (cut : Int) (passed : Bool) (s : Int) : Int :=
  if passed then max s cut else min s (cut - 1)

theorem disjoint_group_unchanged (best worst : Std.I32) (h : best.val < worst.val) :
    score_gate.floor best worst = ok none := by
  simp [score_gate.floor, h]

/-- `score_gate.floor` never overflows on any `i32` extrema and clamps overlapping midpoints. -/
theorem floor_total (best worst : Std.I32) :
    ∃ r, score_gate.floor best worst = ok r ∧
      (best.val < worst.val ↔ r = none) ∧
      ∀ k, r = some k → -9999 ≤ k.val ∧ k.val ≤ 10000 := by
  unfold score_gate.floor
  split
  · exact ⟨none, rfl, ⟨fun _ => rfl, fun _ => by scalar_tac⟩, fun _ h => by cases h⟩
  · have ww : (IScalar.cast .I64 worst).val = worst.val :=
      IScalar.cast_inBounds_spec .I64 worst (by scalar_tac)
    have bw : (IScalar.cast .I64 best).val = best.val :=
      IScalar.cast_inBounds_spec .I64 best (by scalar_tac)
    obtain ⟨total, add, ht⟩ := WP.spec_imp_exists
      (IScalar.add_spec (x := IScalar.cast .I64 worst) (y := IScalar.cast .I64 best)
        (by scalar_tac) (by scalar_tac))
    obtain ⟨shift, offset, hs⟩ := WP.spec_imp_exists
      (IScalar.add_spec (x := total) (y := 20001#i64) (by scalar_tac) (by scalar_tac))
    obtain ⟨half, div, hh⟩ := IScalar.div_spec
      (x := shift) (y := 2#i64) (by scalar_tac) (by scalar_tac)
    have hhalf : -2 ^ 32 ≤ half.val ∧ half.val ≤ 2 ^ 32 := by
      have h2 : (2#i64).val = 2 := rfl
      rw [h2] at hh
      rcases le_or_gt 0 shift.val with hpos | hneg
      · rw [Int.tdiv_eq_ediv_of_nonneg hpos] at hh
        scalar_tac
      · have hneg' : 0 ≤ -shift.val := by omega
        have htdiv : shift.val.tdiv 2 = -((-shift.val) / 2) := by
          rw [← Int.tdiv_eq_ediv_of_nonneg hneg', Int.neg_tdiv, neg_neg]
        rw [htdiv] at hh
        scalar_tac
    obtain ⟨mid, sub, hm⟩ := WP.spec_imp_exists
      (IScalar.sub_spec (x := half) (y := 10000#i64) (by scalar_tac) (by scalar_tac))
    simp only [lift, add, offset, div, sub, bind_tc_ok]
    split
    · refine ⟨some (-9999)#i32, rfl, ⟨fun h => by scalar_tac, fun h => by cases h⟩, ?_⟩
      rintro k ⟨rfl⟩
      scalar_tac
    · split
      · refine ⟨some 10000#i32, rfl, ⟨fun h => by scalar_tac, fun h => by cases h⟩, ?_⟩
        rintro k ⟨rfl⟩
        scalar_tac
      · have mw : (IScalar.cast .I32 mid).val = mid.val :=
          IScalar.cast_inBounds_spec .I32 mid (by scalar_tac)
        refine ⟨some (IScalar.cast .I32 mid), rfl,
          ⟨fun h => by scalar_tac, fun h => by cases h⟩, ?_⟩
        rintro k ⟨rfl⟩
        scalar_tac

private theorem overlap (b w : Std.I32)
    (lo : -10000 ≤ w.val) (hi : b.val ≤ 10000) (h : w.val ≤ b.val) :
    ∃ k, score_gate.floor b w = ok (some k) ∧ k.val = boundary b.val w.val ∧
      -9999 ≤ k.val ∧ k.val ≤ 10000 := by
  have ww : (IScalar.cast .I64 w).val = w.val :=
    IScalar.cast_inBounds_spec .I64 w (by scalar_tac)
  have bw : (IScalar.cast .I64 b).val = b.val :=
    IScalar.cast_inBounds_spec .I64 b (by scalar_tac)
  obtain ⟨total, add, ht⟩ := WP.spec_imp_exists
    (IScalar.add_spec (x := IScalar.cast .I64 w) (y := IScalar.cast .I64 b)
      (by scalar_tac) (by scalar_tac))
  obtain ⟨shift, offset, hs⟩ := WP.spec_imp_exists
    (IScalar.add_spec (x := total) (y := 20001#i64) (by scalar_tac) (by scalar_tac))
  obtain ⟨half, div, hh⟩ := IScalar.div_spec
    (x := shift) (y := 2#i64) (by scalar_tac) (by scalar_tac)
  have positive : 0 ≤ shift.val := by scalar_tac
  rw [Int.tdiv_eq_ediv_of_nonneg positive] at hh
  obtain ⟨mid, sub, hm⟩ := WP.spec_imp_exists
    (IScalar.sub_spec (x := half) (y := 10000#i64) (by scalar_tac) (by scalar_tac))
  have gap : ¬ b.val < w.val := by omega
  simp only [score_gate.floor, IScalar.lt_equiv, gap, ↓reduceIte, lift, add, offset,
    div, sub, bind_tc_ok, boundary]
  split
  · exact ⟨_, rfl, by scalar_tac, by scalar_tac, by scalar_tac⟩
  · split
    · exfalso; scalar_tac
    · have mw : (IScalar.cast .I32 mid).val = mid.val :=
        IScalar.cast_inBounds_spec .I32 mid (by scalar_tac)
      exact ⟨_, rfl, by scalar_tac, by scalar_tac, by scalar_tac⟩

/-- `score_gate.clip` never overflows on any `i32` score or boundary, saturating `i32::MIN - 1`. -/
theorem clip_total (passed : Bool) (score cut : Std.I32) :
    ∃ y, score_gate.clip passed score cut = ok y ∧
      y.val = if passed then max score.val cut.val
              else min score.val (max Std.I32.min (cut.val - 1)) := by
  have min32 : core.num.I32.MIN.val = Std.I32.min := by
    rw [Std.I32.min_eq]
    rfl
  cases passed
  · simp only [score_gate.clip, Bool.false_eq_true, ↓reduceIte]
    split
    · split
      · next _ heq =>
        refine ⟨core.num.I32.MIN, rfl, ?_⟩
        rw [heq, min32]
        scalar_tac
      · next _ hne =>
        have hgt : Std.I32.min < cut.val := by
          have : cut.val ≠ core.num.I32.MIN.val := fun hv => hne (by
            cases cut; cases hmin : core.num.I32.MIN
            simp only [IScalar.val, hmin] at hv
            congr 1
            exact BitVec.eq_of_toInt_eq hv)
          scalar_tac
        obtain ⟨f, sub, hf⟩ := WP.spec_imp_exists
          (IScalar.sub_spec (x := cut) (y := 1#i32) (by scalar_tac) (by scalar_tac))
        refine ⟨f, sub, by scalar_tac⟩
    · exact ⟨score, rfl, by scalar_tac⟩
  · simp only [score_gate.clip, ↓reduceIte]
    split
    · exact ⟨cut, rfl, by scalar_tac⟩
    · exact ⟨score, rfl, by scalar_tac⟩

/-- Compose the two extracted operations at the optional second pass. -/
def applyGate (b w : Std.I32) (passed : Bool) (s : Std.I32) : Result Std.I32 := do
  let gate ← score_gate.floor b w
  match gate with
  | none => ok s
  | some k => score_gate.clip passed s k

theorem shaped_score_in_range (b w : Std.I32) (passed : Bool) (s : Std.I32)
    (lo : -10000 ≤ w.val) (hi : b.val ≤ 10000) (valid : InRange s.val)
    (member : if passed then w.val ≤ s.val else s.val ≤ b.val) :
    ∃ y, applyGate b w passed s = ok y ∧ InRange y.val ∧
      y.val = shaped (boundary b.val w.val) passed s.val := by
  obtain ⟨low, high⟩ := valid
  rcases lt_or_ge b.val w.val with gap | crossed
  · refine ⟨s, ?_, ⟨low, high⟩, ?_⟩
    · simp only [applyGate, disjoint_group_unchanged b w gap, bind_tc_ok]
    · cases passed <;> simp [boundary, gap, shaped] at member ⊢ <;> omega
  obtain ⟨k, hk, val, lower, upper⟩ := overlap b w lo hi crossed
  obtain ⟨y, hy, yv⟩ := clip_total passed s k
  refine ⟨y, ?_, ?_, ?_⟩
  · simp only [applyGate, hk, bind_tc_ok, hy]
  · unfold InRange
    cases passed <;> simp only [Bool.false_eq_true, ↓reduceIte] at yv <;> scalar_tac
  · cases passed <;> simp only [shaped, Bool.false_eq_true, ↓reduceIte] at yv ⊢ <;> scalar_tac

theorem pass_strictly_beats_fail (b w p f : Std.I32)
    (lo : -10000 ≤ w.val) (hi : b.val ≤ 10000) (hp : InRange p.val) (hf : InRange f.val)
    (pass : w.val ≤ p.val) (fail : f.val ≤ b.val) :
    ∃ x y, applyGate b w true p = ok x ∧ applyGate b w false f = ok y ∧ y.val < x.val := by
  obtain ⟨x, hx, _, vx⟩ := shaped_score_in_range b w true p lo hi hp pass
  obtain ⟨y, hy, _, vy⟩ := shaped_score_in_range b w false f lo hi hf fail
  refine ⟨x, y, hx, hy, ?_⟩
  simp [shaped] at vx vy
  omega

/-- Recomputing the boundary can move it by at most the decrease in the charged score. -/
private theorem boundary_shift {b w b' w' d : Int}
    (lo : -10000 ≤ w') (hb : b - d ≤ b') (lb : b' ≤ b) (hw : w - d ≤ w') (lw : w' ≤ w) :
    boundary b w - d ≤ boundary b' w' ∧ boundary b' w' ≤ boundary b w := by
  unfold boundary
  split_ifs <;> omega

private theorem gap_decreases {x y k l : Int} (h : y ≤ x)
    (motion : k - (x - y) ≤ l ∧ l ≤ k) (mine other : Bool) (peer : Int) :
    shaped l mine y ≤ shaped k mine x ∧
    shaped l mine y - shaped l other peer ≤ shaped k mine x - shaped k other peer := by
  cases mine <;> cases other <;> simp [shaped] <;> omega

/-- Insert the charged lane into the fixed extrema of all other lanes. -/
def insertLane (b w : Std.I32) (passed : Bool) (s : Std.I32) : Result Std.I32 :=
  if passed then applyGate b (min w s) true s else applyGate (max b s) w false s

def laneCut (b w : Int) (passed : Bool) (s : Int) : Int :=
  if passed then boundary b (min w s) else boundary (max b s) w

private theorem insertion (b w : Std.I32) (p : Bool) (s : Std.I32)
    (lo : -10000 ≤ w.val) (hi : b.val ≤ 10000) (valid : InRange s.val) :
    ∃ y, insertLane b w p s = ok y ∧
      y.val = shaped (laneCut b.val w.val p s.val) p s.val := by
  have hs := valid
  obtain ⟨low, high⟩ := hs
  have minVal : (min w s).val = min w.val s.val := by
    simp only [min_def, IScalar.le_equiv]
    split <;> rfl
  have maxVal : (max b s).val = max b.val s.val := by
    simp only [max_def, IScalar.le_equiv]
    split <;> rfl
  cases p
  · obtain ⟨y, hy, _, h⟩ := shaped_score_in_range (max b s) w false s lo
      (by omega) valid (by change s.val ≤ (max b s).val; omega)
    exact ⟨y, hy, by simpa [laneCut, maxVal] using h⟩
  · obtain ⟨y, hy, _, h⟩ := shaped_score_in_range b (min w s) true s
      (by omega) hi valid (by change (min w s).val ≤ s.val; omega)
    exact ⟨y, hy, by simpa [laneCut, minVal] using h⟩

def peerSum (cut : Int) (peers : List (Bool × Int)) : Int :=
  (peers.map fun lane => shaped cut lane.1 lane.2).sum

private theorem sum_gaps {x y k l : Int}
    (le : ∀ p z, y - shaped l p z ≤ x - shaped k p z)
    (peers : List (Bool × Int)) :
    (peers.length : Int) * y - peerSum l peers ≤
    (peers.length : Int) * x - peerSum k peers := by
  induction peers with
  | nil => simp [peerSum]
  | cons a rest ih =>
    have := le a.1 a.2
    simp only [peerSum, List.map_cons, List.sum_cons, List.length_cons,
      Int.natCast_add, Int.natCast_one, add_mul, one_mul] at ih ⊢
    omega

/-- For any fixed peers and tariff, increasing one lane's cost cannot improve
its reward, its centered numerator or its leave-one-out numerator. Both
the boundary and all peer rewards are recomputed on each side. -/
theorem work_cost_monotone_for_lane (b w score : Std.I32) (passed : Bool)
    (unit before after : Std.U64) (peers : List (Bool × Int))
    (lo : -10000 ≤ w.val) (hi : b.val ≤ 10000) (valid : InRange score.val)
    (more : before.val ≤ after.val) :
    ∃ x y r t, score_gate.adjust score before unit = ok x ∧
      score_gate.adjust score after unit = ok y ∧
      insertLane b w passed x = ok r ∧ insertLane b w passed y = ok t ∧
      t.val ≤ r.val ∧
      let n := (peers.length : Int) + 1
      let old := peerSum (laneCut b.val w.val passed x.val) peers
      let new := peerSum (laneCut b.val w.val passed y.val) peers
      n * t.val - (t.val + new) ≤ n * r.val - (r.val + old) ∧
      (n - 1) * t.val - new ≤ (n - 1) * r.val - old := by
  obtain ⟨x, hx, vx, ax⟩ := adjusted_score score before unit valid
  obtain ⟨y, hy, vy, ay⟩ := adjusted_score score after unit valid
  obtain ⟨r, hr, vr⟩ := insertion b w passed x lo hi vx
  obtain ⟨t, ht, vt⟩ := insertion b w passed y lo hi vy
  have charge : y.val ≤ x.val := by
    have := Nat.div_le_div_right (c := unit.val) more
    omega
  have bound := vy.1
  have motion :
      laneCut b.val w.val passed x.val - (x.val - y.val) ≤ laneCut b.val w.val passed y.val ∧
      laneCut b.val w.val passed y.val ≤ laneCut b.val w.val passed x.val := by
    cases passed <;> simp only [laneCut, Bool.false_eq_true, ↓reduceIte] <;>
      apply boundary_shift <;> omega
  have gaps (p : Bool) (z : Int) : t.val - shaped (laneCut b.val w.val passed y.val) p z ≤
      r.val - shaped (laneCut b.val w.val passed x.val) p z := by
    rw [vt, vr]
    exact (gap_decreases charge motion passed p z).2
  refine ⟨x, y, r, t, hx, hy, hr, ht, ?_, ?_⟩
  · rw [vt, vr]
    exact (gap_decreases charge motion passed passed 0).1
  · have summed := sum_gaps gaps peers
    simp only [add_mul, one_mul, add_sub_cancel_right]
    omega

/-! ## Packed scene budgets -/

private theorem widen32 (n : Std.U32) : (UScalar.cast .U64 n).val = n.val :=
  UScalar.cast_inBounds_spec .U64 n (by scalar_tac)

private theorem widen8 (n : Std.U8) : (UScalar.cast .U32 n).val = n.val :=
  UScalar.cast_inBounds_spec .U32 n (by scalar_tac)

private theorem max32_val : core.num.U32.MAX.val = Std.U32.max := by
  rw [Std.U32.max_eq]
  rfl

private theorem widen64 (n : Std.U64) : (UScalar.cast .U128 n).val = n.val :=
  UScalar.cast_inBounds_spec .U128 n (by scalar_tac)

theorem charge_bounded_no_wrap (used count width limit : Std.U64) :
    let cost := used.val + count.val * width.val
    (cost ≤ limit.val → ∃ n, scene_budget.charge used count width limit = ok (some n) ∧
      n.val = cost ∧ used.val ≤ n.val ∧ n.val ≤ limit.val) ∧
    (limit.val < cost → scene_budget.charge used count width limit = ok none) := by
  have upper : count.val * width.val ≤ Std.U64.max * Std.U64.max :=
    Nat.mul_le_mul (by scalar_tac) (by scalar_tac)
  obtain ⟨product, mul, p⟩ := WP.spec_imp_exists (UScalar.mul_spec
    (x := UScalar.cast .U128 count) (y := UScalar.cast .U128 width)
    (by rw [widen64, widen64]; scalar_tac))
  rw [widen64, widen64] at p
  obtain ⟨n, add, total⟩ := WP.spec_imp_exists (UScalar.add_spec
    (x := UScalar.cast .U128 used) (y := product) (by rw [widen64]; scalar_tac))
  rw [widen64, p] at total
  simp only [scene_budget.charge, lift, bind_tc_ok, mul, add, UScalar.le_equiv, widen64]
  split
  · have exactCast : (UScalar.cast .U64 n).val = n.val :=
      UScalar.cast_inBounds_spec .U64 n (by scalar_tac)
    exact ⟨fun _ => ⟨_, rfl, by omega, by omega, by omega⟩, fun _ => by omega⟩
  · exact ⟨fun _ => by omega, fun _ => rfl⟩

private theorem product32 (a b : Std.U32) :
    ∃ z, UScalar.cast .U64 a * UScalar.cast .U64 b = ok z ∧
      z.val = a.val * b.val ∧ z.val ≤ Std.U32.max * Std.U32.max := by
  have bound : a.val * b.val ≤ Std.U32.max * Std.U32.max :=
    Nat.mul_le_mul (by scalar_tac) (by scalar_tac)
  obtain ⟨z, hz, hv⟩ := WP.spec_imp_exists (UScalar.mul_spec
    (x := UScalar.cast .U64 a) (y := UScalar.cast .U64 b)
    (by rw [widen32, widen32]; scalar_tac))
  rw [widen32, widen32] at hv
  exact ⟨z, hz, hv, by omega⟩

private theorem extend_exact (off n w : Std.U32) :
    ∃ r, scene_budget.extend off n w = ok r ∧
      ∀ e, r = some e → 0 < n.val ∧ 0 < w.val ∧ e.val = off.val + n.val * w.val := by
  obtain ⟨product, mul, p, bound⟩ := product32 n w
  obtain ⟨total, add, sum⟩ := WP.spec_imp_exists (UScalar.add_spec
    (x := UScalar.cast .U64 off) (y := product) (by rw [widen32]; scalar_tac))
  rw [widen32, p] at sum
  simp only [scene_budget.extend, lift, bind_tc_ok, mul, add, gt_iff_lt,
    UScalar.lt_equiv, widen32, max32_val]
  split
  · exact ⟨_, rfl, by simp⟩
  split
  · exact ⟨_, rfl, by simp⟩
  split
  · exact ⟨_, rfl, by simp⟩
  · have exactCast : (UScalar.cast .U32 total).val = total.val :=
      UScalar.cast_inBounds_spec .U32 total (by scalar_tac)
    refine ⟨_, rfl, fun e eq => ?_⟩
    cases eq
    exact ⟨by scalar_tac, by scalar_tac, exactCast.trans sum⟩

private theorem digit_exact (p n x : Std.U32) (inBounds : x.val < n.val)
    (fits : p.val * n.val + x.val ≤ Std.U32.max) :
    ∃ z, scene_budget.digit p n x = ok (some z) ∧ z.val = p.val * n.val + x.val := by
  obtain ⟨product, mul, v, bound⟩ := product32 p n
  obtain ⟨total, add, sum⟩ := WP.spec_imp_exists (UScalar.add_spec
    (x := product) (y := UScalar.cast .U64 x) (by rw [widen32]; scalar_tac))
  rw [widen32, v] at sum
  have exactCast : (UScalar.cast .U32 total).val = total.val :=
    UScalar.cast_inBounds_spec .U32 total (by scalar_tac)
  have safe : total.val ≤ Std.U32.max := by omega
  simp only [scene_budget.digit, lift, bind_tc_ok, mul, add, UScalar.lt_equiv,
    inBounds, ↓reduceIte, UScalar.le_equiv, widen32, max32_val, safe]
  exact ⟨_, rfl, exactCast.trans sum⟩

/-- Offsets and strides are measured in interleaved scalar samples. -/
theorem block_strides (off nx ny nz : Std.U32) (width : Std.U8)
    {row plane stop : Std.U32}
    (admitted : scene_budget.block off (nx, ny, nz) width = ok (some (row, plane, stop))) :
    row.val = nx.val * width.val ∧ plane.val = ny.val * row.val ∧
      stop.val = off.val + nz.val * plane.val ∧ off.val < stop.val := by
  obtain ⟨a, first, ra⟩ := extend_exact 0#u32 nx (UScalar.cast .U32 width)
  conv_lhs at admitted => whnf
  simp only [first] at admitted
  cases a with
  | none => cases admitted
  | some r =>
    obtain ⟨b, second, rb⟩ := extend_exact 0#u32 ny r
    simp only [second, bind_tc_ok] at admitted
    cases b with
    | none => cases admitted
    | some p =>
      obtain ⟨c, third, rc⟩ := extend_exact off nz p
      simp only [third, bind_tc_ok] at admitted
      cases c with
      | none => cases admitted
      | some e =>
        cases admitted
        obtain ⟨_, _, hrow⟩ := ra _ rfl
        obtain ⟨_, _, hplane⟩ := rb _ rfl
        obtain ⟨zpos, ppos, endVal⟩ := rc _ rfl
        rw [widen8] at hrow
        refine ⟨by simpa using hrow, by simpa using hplane, endVal, ?_⟩
        rw [endVal]
        exact Nat.lt_add_of_pos_right (Nat.mul_pos zpos ppos)

/-- Appending a legal digit stays in the corresponding packed interval. -/
private theorem append_bound {p x n count : Nat} (hp : p < count) (hx : x < n) :
    p * n + x < count * n := by
  have h := Nat.mul_le_mul_right n hp
  rw [Nat.succ_mul] at h
  omega

private theorem split_digit {p q x y n : Nat} (hx : x < n) (hy : y < n)
    (h : p * n + x = q * n + y) : p = q ∧ x = y := by
  rcases lt_trichotomy p q with lt | eq | gt
  · have := append_bound lt hx
    omega
  · subst q
    omega
  · have := append_bound gt hy
    omega

def linear (off nx ny w x y z c : Nat) : Nat :=
  off + (((z * ny + y) * nx + x) * w + c)

private theorem checked_offset (offset sample : Std.U32)
    (fits : offset.val + sample.val ≤ Std.U32.max) :
    ∃ i, Std.U32.checked_add offset sample = some i ∧ i.val = offset.val + sample.val := by
  have spec := Std.U32.checked_add_bv_spec offset sample
  cases h : Std.U32.checked_add offset sample with
  | none =>
    rw [h] at spec
    exact False.elim ((Nat.not_lt.mpr fits) spec)
  | some i =>
    rw [h] at spec
    exact ⟨i, rfl, spec.2.1⟩


/-- Every legal component has an address in the admitted block, including on 32-bit hosts. -/
theorem index_in_block (off nx ny nz : Std.U32) (w : Std.U8)
    {row plane stop : Std.U32}
    (admitted : scene_budget.block off (nx, ny, nz) w = ok (some (row, plane, stop)))
    (x y z : Std.U32) (c : Std.U8)
    (hx : x.val < nx.val) (hy : y.val < ny.val) (hz : z.val < nz.val) (hc : c.val < w.val) :
    ∃ i, scene_budget.index off (nx, ny, nz) (x,y,z) w c = ok (some i) ∧
      i.val = linear off.val nx.val ny.val w.val x.val y.val z.val c.val ∧
      off.val ≤ i.val ∧ i.val < stop.val ∧ i.val ≤ Std.Usize.max := by
  obtain ⟨r, p, span, _⟩ := block_strides _ _ _ _ _ admitted
  rw [p, r, ← Nat.mul_assoc, ← Nat.mul_assoc] at span
  have rows := append_bound hz hy
  have sites := append_bound rows hx
  have samples := append_bound sites hc
  have a := Nat.le_mul_of_pos_right (nz.val * ny.val) (Nat.zero_lt_of_lt hx)
  have b := Nat.le_mul_of_pos_right (nz.val * ny.val * nx.val) (Nat.zero_lt_of_lt hc)
  have stopBound : stop.val ≤ Std.U32.max := by scalar_tac
  obtain ⟨u, hu, uv⟩ := digit_exact z ny y hy (by omega)
  obtain ⟨v, hv, vv⟩ := digit_exact u nx x hx (by rw [uv]; omega)
  rw [uv] at vv
  obtain ⟨s, hs, sv⟩ := digit_exact v (UScalar.cast .U32 w) (UScalar.cast .U32 c)
    (by rwa [widen8, widen8]) (by rw [vv, widen8, widen8]; omega)
  rw [widen8, widen8, vv] at sv
  obtain ⟨i, hi, iv⟩ := checked_offset off s (by omega)
  refine ⟨i, ?_, by unfold linear; omega, by omega, by omega, ?_⟩
  · conv_lhs => whnf
    simp only [lift, bind_tc_ok, hu, hv, hs, hi]
    change (if z < nz then ok (some i) else ok none) = ok (some i)
    rw [if_pos ((UScalar.lt_equiv z nz).mpr hz)]
  · rcases Std.Usize.bounds_eq with bound | bound <;> rw [bound] <;> scalar_tac

private theorem digit_checked (p n x : Std.U32) :
    ∃ d, scene_budget.digit p n x = ok d ∧ (d ≠ none → x.val < n.val) := by
  obtain ⟨product, mul, _, bound⟩ := product32 p n
  obtain ⟨total, add, _⟩ := WP.spec_imp_exists (UScalar.add_spec
    (x := product) (y := UScalar.cast .U64 x) (by rw [widen32]; scalar_tac))
  simp only [scene_budget.digit, lift, bind_tc_ok, mul, add, UScalar.lt_equiv]
  split
  · split <;> exact ⟨_, rfl, fun _ => by assumption⟩
  · exact ⟨_, rfl, fun h => False.elim (h rfl)⟩

/-- Illegal coordinates cannot alias the next row or component, even when
    the offset and every intermediate address would fit. -/
theorem index_out_of_bounds (off nx ny nz : Std.U32) (w : Std.U8)
    (x y z : Std.U32) (c : Std.U8)
    (bad : nx.val ≤ x.val ∨ ny.val ≤ y.val ∨ nz.val ≤ z.val ∨ w.val ≤ c.val) :
    scene_budget.index off (nx, ny, nz) (x,y,z) w c = ok none := by
  conv_lhs => whnf
  cases dec : UScalar.decLt z nz with
  | isFalse _ => rfl
  | isTrue lt =>
    have hz := (UScalar.lt_equiv z nz).mp lt
    obtain ⟨a, first, ax⟩ := digit_checked z ny y
    simp only [first, bind_tc_ok]
    cases a with
    | none => rfl
    | some r =>
      have hy := ax (by simp)
      obtain ⟨b, second, bx⟩ := digit_checked r nx x
      simp only [second, bind_tc_ok]
      cases b with
      | none => rfl
      | some site =>
        have hx := bx (by simp)
        obtain ⟨d, third, dx⟩ := digit_checked site (UScalar.cast .U32 w) (UScalar.cast .U32 c)
        rw [widen8, widen8] at dx
        have empty : d = none := by
          by_contra ne
          have := dx ne
          omega
        simp only [lift, bind_tc_ok, third, empty]

theorem index_injective (off nx ny nz : Std.U32) (w : Std.U8)
    {row plane stop : Std.U32}
    (admitted : scene_budget.block off (nx, ny, nz) w = ok (some (row, plane, stop)))
    (x y z a b d : Std.U32) (c e : Std.U8)
    (hx : x.val < nx.val) (hy : y.val < ny.val) (hz : z.val < nz.val) (hc : c.val < w.val)
    (ha : a.val < nx.val) (hb : b.val < ny.val) (hd : d.val < nz.val) (he : e.val < w.val)
    (same : scene_budget.index off (nx, ny, nz) (x,y,z) w c =
      scene_budget.index off (nx, ny, nz) (a,b,d) w e) :
    x = a ∧ y = b ∧ z = d ∧ c = e := by
  obtain ⟨i, hi, iv, _⟩ := index_in_block _ _ _ _ _ admitted x y z c hx hy hz hc
  obtain ⟨j, hj, jv, _⟩ := index_in_block _ _ _ _ _ admitted a b d e ha hb hd he
  rw [hi, hj] at same
  cases same
  have eq := Nat.add_left_cancel (iv.symm.trans jv)
  obtain ⟨sites, ce⟩ := split_digit hc he eq
  obtain ⟨rows, xa⟩ := split_digit hx ha sites
  obtain ⟨zd, yb⟩ := split_digit hy hb rows
  simp only [UScalar.eq_equiv, xa, yb, zd, ce, and_self]


private theorem bounded_scalar {ty} (r : UScalar ty) {n : Nat} (h : n < r.val) :
    ∃ x : UScalar ty, x.val = n :=
  ⟨UScalar.ofNatCore n (Nat.lt_trans h r.bv.isLt), rfl⟩

private theorem unpack {ty} (r : UScalar ty) {total i : Nat} (h : i < total * r.val) :
    ∃ (p : Nat) (x : UScalar ty), p < total ∧ x.val < r.val ∧ p * r.val + x.val = i := by
  have pos : 0 < r.val := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt h)
  have rem := Nat.mod_lt i pos
  obtain ⟨x, hx⟩ := bounded_scalar r rem
  refine ⟨i / r.val, x, (Nat.div_lt_iff_lt_mul pos).mpr h, hx ▸ rem, ?_⟩
  rw [hx, Nat.add_comm, Nat.mul_comm, Nat.mod_add_div]

/-- Every address in an admitted block is reachable. Together with injectivity
    this rules out holes as well as aliases inside each orientation. -/
theorem block_no_holes (off nx ny nz : Std.U32) (w : Std.U8)
    {row plane stop : Std.U32}
    (admitted : scene_budget.block off (nx, ny, nz) w = ok (some (row, plane, stop)))
    (i : Std.U32) (lo : off.val ≤ i.val) (hi : i.val < stop.val) :
    ∃ (x y z : Std.U32) (c : Std.U8), x.val < nx.val ∧ y.val < ny.val ∧ z.val < nz.val ∧ c.val < w.val ∧
      scene_budget.index off (nx, ny, nz) (x,y,z) w c = ok (some i) := by
  obtain ⟨r, p, span, _⟩ := block_strides _ _ _ _ _ admitted
  rw [p, r, ← Nat.mul_assoc, ← Nat.mul_assoc] at span
  have bound : i.val - off.val < nz.val * ny.val * nx.val * w.val := by omega
  obtain ⟨site, c, hs, hc, sc⟩ := unpack w bound
  obtain ⟨line, x, hl, hx, lx⟩ := unpack nx hs
  obtain ⟨digit, y, hf, hy, fy⟩ := unpack ny hl
  obtain ⟨z, hz⟩ := bounded_scalar nz hf
  have lt : z.val < nz.val := by omega
  obtain ⟨j, hj, jv, _⟩ := index_in_block _ _ _ _ _ admitted x y z c hx hy lt hc
  unfold linear at jv
  rw [hz, fy, lx, sc] at jv
  have eq : j = i := by rw [UScalar.eq_equiv]; omega
  exact ⟨x, y, z, c, hx, hy, lt, hc, eq ▸ hj⟩

/-- Multiplicity at a scalar address in the sequence of orientation blocks. -/
def covers (off stop i : Nat) : Nat := if off ≤ i ∧ i < stop then 1 else 0

private theorem append_span {a b : Nat} (lt : a < b) (i : Nat) :
    covers 0 a i + covers a b i = covers 0 b i := by
  unfold covers
  split_ifs <;> omega

private theorem admitted_span {off row plane stop : Std.U32}
    {dims : Std.U32 × Std.U32 × Std.U32} {width : Std.U8}
    (h : scene_budget.block off dims width = ok (some (row, plane, stop))) :
    off.val < stop.val := by
  obtain ⟨nx, ny, nz⟩ := dims
  exact (block_strides _ _ _ _ _ h).2.2.2

/-- The planar case is independent of any third orientation. An address is
    covered exactly once below the final end and never at or above it. -/
theorem staggered_partition (d₁ d₂ : Std.U32 × Std.U32 × Std.U32) (w : Std.U8)
    {r₁ p₁ a r₂ p₂ b : Std.U32}
    (h₁ : scene_budget.block 0#u32 d₁ w = ok (some (r₁, p₁, a)))
    (h₂ : scene_budget.block a d₂ w = ok (some (r₂, p₂, b))) :
    0 < a.val ∧ a.val < b.val ∧
    (∀ i, covers 0 a.val i + covers a.val b.val i = covers 0 b.val i) ∧
    ∀ d₃ r₃ p₃ c, scene_budget.block b d₃ w = ok (some (r₃, p₃, c)) →
      b.val < c.val ∧ ∀ i, covers 0 a.val i + covers a.val b.val i + covers b.val c.val i =
        covers 0 c.val i := by
  have ab := admitted_span h₂
  refine ⟨admitted_span h₁, ab, append_span ab, ?_⟩
  intro d₃ r₃ p₃ c h₃
  have bc := admitted_span h₃
  refine ⟨bc, fun i => ?_⟩
  rw [append_span ab, append_span bc]

theorem lane_channel_bounds (start stop slot : Std.U8) :
    let fits := start.val + slot.val < stop.val
    (fits → ∃ i, scene_budget.rebase start stop slot = ok (some i) ∧
      i.val = start.val + slot.val ∧ start.val ≤ i.val ∧ i.val < stop.val) ∧
    (¬fits → scene_budget.rebase start stop slot = ok none) := by
  simp only [scene_budget.rebase, UScalar.lt_equiv]
  split
  · obtain ⟨len, sub, diff, _⟩ := WP.spec_imp_exists
      (UScalar.sub_spec (x := stop) (y := start) (by omega))
    simp only [sub, bind_tc_ok]
    split
    · obtain ⟨i, add, sum⟩ := WP.spec_imp_exists
        (UScalar.add_spec (x := start) (y := slot) (by scalar_tac))
      simp only [add, bind_tc_ok]
      exact ⟨fun _ => ⟨i, rfl, sum, by omega, by omega⟩, fun _ => by omega⟩
    · exact ⟨fun _ => by omega, fun _ => rfl⟩
  · exact ⟨fun _ => by omega, fun _ => rfl⟩

theorem disjoint_lanes_preserve_order (a b c d x y : Std.U8)
    (disjoint : b.val ≤ c.val)
    (left : a.val + x.val < b.val) (right : c.val + y.val < d.val) :
    ∃ i j, scene_budget.rebase a b x = ok (some i) ∧
      scene_budget.rebase c d y = ok (some j) ∧ i.val < j.val := by
  obtain ⟨i, hi, _, _, lt⟩ := (lane_channel_bounds a b x).1 left
  obtain ⟨j, hj, _, le, _⟩ := (lane_channel_bounds c d y).1 right
  exact ⟨i, j, hi, hj, by omega⟩

theorem crop_keeps_interior (full origin extent : Std.U32) (rim : Std.U16) :
    scene_budget.crop full origin extent rim =
      ok (decide (origin.val + extent.val ≤ full.val ∧ 2 * rim.val < extent.val)) := by
  simp only [scene_budget.crop, UScalar.le_equiv, lift, bind_tc_ok]
  split
  · obtain ⟨available, sub, diff, _⟩ := WP.spec_imp_exists
      (UScalar.sub_spec (x := full) (y := origin) (by omega))
    simp only [sub, bind_tc_ok]
    split
    · have castRim : (UScalar.cast .U32 rim).val = rim.val :=
        UScalar.cast_inBounds_spec .U32 rim (by scalar_tac)
      obtain ⟨both, mul, size⟩ := WP.spec_imp_exists (UScalar.mul_spec
        (x := 2#u32) (y := UScalar.cast .U32 rim) (by rw [castRim]; scalar_tac))
      have fits : origin.val + extent.val ≤ full.val := by omega
      simp [mul, UScalar.lt_equiv, size, castRim, fits]
    · have out : ¬origin.val + extent.val ≤ full.val := by omega
      simp [out]
  · have out : ¬origin.val + extent.val ≤ full.val := by omega
    simp [out]


def padded (row align : Nat) : Nat := ((row - 1) / align + 1) * align

private theorem padding_spec {row align : Nat} (r : 0 < row) (a : 0 < align) :
    row ≤ padded row align ∧ padded row align < row + align ∧ align ∣ padded row align := by
  have split := Nat.mod_add_div (row - 1) align
  rw [Nat.mul_comm align] at split
  have rem := Nat.mod_lt (row - 1) a
  refine ⟨?_, ?_, dvd_mul_left _ _⟩ <;> unfold padded <;> rw [Nat.succ_mul] <;> omega

theorem padded_row_empty (w px align : Std.U32)
    (empty : w = 0#u32 ∨ px = 0#u32 ∨ align = 0#u32) :
    scene_budget.padded_row w px align = ok none := by
  unfold scene_budget.padded_row
  split_ifs <;> first | rfl | tauto

/-- Minimal aligned pitch with no power-of-two premise. Both products and the
    intermediate round-up fit u64, including a rejected u32 result. -/
theorem padded_row_safe (w px align : Std.U32)
    (hw : 0 < w.val) (hp : 0 < px.val) (ha : 0 < align.val) :
    let row := w.val * px.val
    let size := padded row align.val
    row ≤ size ∧ size < row + align.val ∧ align.val ∣ size ∧ size ≤ Std.U64.max ∧
    (size ≤ Std.U32.max → ∃ n, scene_budget.padded_row w px align = ok (some n) ∧
      n.val = size) ∧
    (Std.U32.max < size → scene_budget.padded_row w px align = ok none) := by
  have pos := Nat.mul_pos hw hp
  obtain ⟨low, high, multiple⟩ := padding_spec pos ha
  obtain ⟨row, mul, rv, bound⟩ := product32 w px
  have wide : padded (w.val * px.val) align.val ≤ Std.U64.max := by scalar_tac
  obtain ⟨last, sub, lv, _⟩ := WP.spec_imp_exists (UScalar.sub_spec
    (x := row) (y := 1#u64) (by scalar_tac))
  obtain ⟨blocks, div, bv⟩ := UScalar.div_spec last (y := UScalar.cast .U64 align)
    (by rw [widen32]; omega)
  have small := Nat.div_le_self last.val (UScalar.cast .U64 align).val
  obtain ⟨ceil, add, cv⟩ := WP.spec_imp_exists (UScalar.add_spec
    (x := blocks) (y := 1#u64) (by scalar_tac))
  have exactSize : ceil.val * (UScalar.cast .U64 align).val =
      padded (w.val * px.val) align.val := by
    rw [cv, bv, lv, rv, widen32]
    rfl
  obtain ⟨size, product, sv⟩ := WP.spec_imp_exists (UScalar.mul_spec
    (x := ceil) (y := UScalar.cast .U64 align) (by rw [exactSize]; scalar_tac))
  rw [exactSize] at sv
  have nw : w ≠ 0#u32 := by scalar_tac
  have np : px ≠ 0#u32 := by scalar_tac
  have na : align ≠ 0#u32 := by scalar_tac
  refine ⟨low, high, multiple, wide, ?_⟩
  simp only [scene_budget.padded_row, nw, np, na, ↓reduceIte, lift, bind_tc_ok, mul, sub,
    div, add, product, gt_iff_lt, UScalar.lt_equiv, widen32, max32_val, sv]
  split
  · exact ⟨fun _ => by omega, fun _ => rfl⟩
  · have castSize : (UScalar.cast .U32 size).val = size.val :=
      UScalar.cast_inBounds_spec .U32 size (by scalar_tac)
    exact ⟨fun _ => ⟨_, rfl, castSize.trans sv⟩, fun _ => by omega⟩

/-! ## Recording clocks -/

private theorem wide_product (a b : Std.U64) :
    ∃ z, UScalar.cast .U128 a * UScalar.cast .U128 b = ok z ∧ z.val = a.val * b.val := by
  have wide (x : Std.U64) : (UScalar.cast .U128 x).val = x.val :=
    UScalar.cast_inBounds_spec .U128 x (by scalar_tac)
  have bound : a.val * b.val ≤ Std.U64.max * Std.U64.max :=
    Nat.mul_le_mul (by scalar_tac) (by scalar_tac)
  obtain ⟨z, hz, hv⟩ := WP.spec_imp_exists (UScalar.mul_spec
    (x := UScalar.cast .U128 a) (y := UScalar.cast .U128 b)
    (by rw [wide, wide]; scalar_tac))
  exact ⟨z, hz, by rw [hv, wide, wide]⟩

def positivePeriod (p : Std.U64 × Std.U64) : Prop := p.1.val ≠ 0 ∧ p.2.val ≠ 0

theorem period_cross_products (a b : Std.U64 × Std.U64) :
    clock_grid.same_period a b = ok true ↔
      positivePeriod a ∧ positivePeriod b ∧ a.1.val * b.2.val = b.1.val * a.2.val := by
  obtain ⟨x, y⟩ := a
  obtain ⟨u, v⟩ := b
  obtain ⟨p, hp, vp⟩ := wide_product x v
  obtain ⟨q, hq, vq⟩ := wide_product u y
  unfold clock_grid.same_period
  dsimp only
  simp [positivePeriod, lift, hp, hq, UScalar.eq_equiv, vp, vq]
  split_ifs <;> simp_all

theorem same_tick_period_equiv :
    Equivalence (fun a b : { p : Std.U64 × Std.U64 // positivePeriod p } =>
      clock_grid.same_period a.val b.val = ok true) := by
  refine ⟨fun a => ?_, fun {a b} h => ?_, fun {a b c} ab bc => ?_⟩
  · exact (period_cross_products _ _).2 ⟨a.property, a.property, rfl⟩
  · exact (period_cross_products _ _).2
      ⟨b.property, a.property, ((period_cross_products _ _).1 h).2.2.symm⟩
  · have left := ((period_cross_products _ _).1 ab).2.2
    have right := ((period_cross_products _ _).1 bc).2.2
    refine (period_cross_products _ _).2 ⟨a.property, c.property, ?_⟩
    apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero b.property.2)
    calc
      _ = a.val.1.val * b.val.2.val * c.val.2.val := by ac_rfl
      _ = b.val.1.val * a.val.2.val * c.val.2.val := by rw [left]
      _ = b.val.1.val * c.val.2.val * a.val.2.val := by ac_rfl
      _ = c.val.1.val * b.val.2.val * a.val.2.val := by rw [right]
      _ = _ := by ac_rfl

/-- Coordinates are half-open. If the adjusted end cannot fit, no tick is admitted. -/
theorem held_tail_strictly_excluded (a b : Std.I64) (held : Std.U32) :
    (a.val < b.val - held.val → ∃ stop,
      clock_grid.finalized a b held = ok (some (a, stop)) ∧ stop.val = b.val - held.val) ∧
    (b.val - held.val ≤ a.val → clock_grid.finalized a b held = ok none) := by
  have min64 : core.num.I64.MIN.val = Std.I64.min := by
    rw [Std.I64.min_eq]
    rfl
  obtain ⟨ticks, cast, exactCast⟩ := WP.spec_imp_exists
    (UScalar.hcast_inBounds_spec .I64 held (by scalar_tac))
  obtain ⟨least, add, leastVal⟩ := WP.spec_imp_exists
    (IScalar.add_spec (x := core.num.I64.MIN) (y := ticks) (by scalar_tac) (by scalar_tac))
  simp only [clock_grid.finalized, cast, add, bind_tc_ok]
  split
  · exact ⟨fun impossible => by scalar_tac, fun _ => rfl⟩
  · obtain ⟨stop, sub, stopVal⟩ := WP.spec_imp_exists
      (IScalar.sub_spec (x := b) (y := ticks) (by scalar_tac) (by scalar_tac))
    rw [sub, bind_tc_ok]
    split
    · exact ⟨fun _ => ⟨_, rfl, by omega⟩, fun impossible => by scalar_tac⟩
    · exact ⟨fun impossible => by scalar_tac, fun _ => rfl⟩

/-- Only ticks in both finalized spans survive. This includes negative
origins, disjoint spans and a single shared endpoint. -/
theorem common_finalized_intersection (a b c d : Std.I64) :
    ∃ span, clock_grid.common (a, b) (c, d) = ok span ∧
      ∀ t : Int, (∃ x y, span = some (x, y) ∧ x.val ≤ t ∧ t < y.val) ↔
        (a.val ≤ t ∧ t < b.val) ∧ (c.val ≤ t ∧ t < d.val) := by
  have combined : clock_grid.common (a, b) (c, d) =
      clock_grid.finalized (max a c) (min b d) 0#u32 := by
    change ((if a > c then ok a else ok c) >>= fun x =>
      (if b < d then ok b else ok d) >>= fun y =>
      clock_grid.finalized x y 0#u32) = clock_grid.finalized (max a c) (min b d) 0#u32
    have first : (if a > c then ok a else ok c) = ok (max a c) := by
      split
      · rename_i h
        rw [max_eq_left h.le]
      · rename_i h
        rw [max_eq_right (le_of_not_gt h)]
    have last : (if b < d then ok b else ok d) = ok (min b d) := by
      split
      · rename_i h
        rw [min_eq_left h.le]
      · rename_i h
        rw [min_eq_right (le_of_not_gt h)]
    rw [first, bind_tc_ok, last, bind_tc_ok]
  rw [combined]
  have start : (max a c).val = max a.val c.val := by
    simp only [max_def, IScalar.le_equiv]
    split <;> rfl
  have stop : (min b d).val = min b.val d.val := by
    simp only [min_def, IScalar.le_equiv]
    split <;> rfl
  obtain ⟨nonempty, empty⟩ := held_tail_strictly_excluded (max a c) (min b d) 0#u32
  simp only [show (0#u32).val = 0 by rfl, Int.natCast_zero, sub_zero] at nonempty empty
  by_cases h : (max a c).val < (min b d).val
  · obtain ⟨y, eq, val⟩ := nonempty h
    refine ⟨_, eq, fun t => ?_⟩
    simp [start, val, stop]
    omega
  · refine ⟨none, empty (le_of_not_gt h), fun t => ?_⟩
    simp
    omega

end LupumKernel.Proofs

/-! ## Axiom guards -/

/-- info: 'LupumKernel.Proofs.charge_preserves_conservation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LupumKernel.Proofs.charge_preserves_conservation

/-- info: 'LupumKernel.Proofs.poison_is_sticky' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LupumKernel.Proofs.poison_is_sticky

/-- info: 'LupumKernel.Proofs.forfeit_monotonicity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LupumKernel.Proofs.forfeit_monotonicity

/-- info: 'LupumKernel.Proofs.reserve_settle_exact_accounting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LupumKernel.Proofs.reserve_settle_exact_accounting

/-- info: 'LupumKernel.Proofs.intersect_limits_attenuates' depends on axioms: [propext] -/
#guard_msgs in
#print axioms LupumKernel.Proofs.intersect_limits_attenuates

/-- info: 'LupumKernel.Proofs.intersect_laws' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LupumKernel.Proofs.intersect_laws

/-- info: 'LupumKernel.Proofs.schedule_poison_blocks_seal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LupumKernel.Proofs.schedule_poison_blocks_seal

/-- info: 'LupumKernel.Proofs.terminal_blocks_step_and_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LupumKernel.Proofs.terminal_blocks_step_and_branch

/-- info: 'LupumKernel.Proofs.attempt_debits_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LupumKernel.Proofs.attempt_debits_once

/-- info: 'LupumKernel.Proofs.failed_attempt_preserves_committed_state' does not depend on any axioms -/
#guard_msgs in
#print axioms LupumKernel.Proofs.failed_attempt_preserves_committed_state

/-- info: 'LupumKernel.Proofs.evidence_fail_closed' does not depend on any axioms -/
#guard_msgs in
#print axioms LupumKernel.Proofs.evidence_fail_closed

/-- info: 'LupumKernel.Proofs.verdict_hard_gate_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LupumKernel.Proofs.verdict_hard_gate_soundness

/-- info: 'LupumKernel.Proofs.all_passed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LupumKernel.Proofs.all_passed_iff

/-- info: 'LupumKernel.Proofs.episode_sticky_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LupumKernel.Proofs.episode_sticky_failure

/-- info: 'LupumKernel.Proofs.invalid_counters_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LupumKernel.Proofs.invalid_counters_rejected

/-- info: 'LupumKernel.Proofs.score_admission' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LupumKernel.Proofs.score_admission

/-- info: 'LupumKernel.Proofs.adjust_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LupumKernel.Proofs.adjust_total

/-- info: 'LupumKernel.Proofs.adjusted_score' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LupumKernel.Proofs.adjusted_score

/-- info: 'LupumKernel.Proofs.disjoint_group_unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LupumKernel.Proofs.disjoint_group_unchanged

/-- info: 'LupumKernel.Proofs.floor_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LupumKernel.Proofs.floor_total

/-- info: 'LupumKernel.Proofs.clip_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LupumKernel.Proofs.clip_total

/-- info: 'LupumKernel.Proofs.shaped_score_in_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LupumKernel.Proofs.shaped_score_in_range

/-- info: 'LupumKernel.Proofs.pass_strictly_beats_fail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LupumKernel.Proofs.pass_strictly_beats_fail

/-- info: 'LupumKernel.Proofs.work_cost_monotone_for_lane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LupumKernel.Proofs.work_cost_monotone_for_lane

/-- info: 'LupumKernel.Proofs.charge_bounded_no_wrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LupumKernel.Proofs.charge_bounded_no_wrap

/-- info: 'LupumKernel.Proofs.block_strides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LupumKernel.Proofs.block_strides

/-- info: 'LupumKernel.Proofs.index_in_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LupumKernel.Proofs.index_in_block

/-- info: 'LupumKernel.Proofs.index_out_of_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LupumKernel.Proofs.index_out_of_bounds

/-- info: 'LupumKernel.Proofs.index_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LupumKernel.Proofs.index_injective

/-- info: 'LupumKernel.Proofs.block_no_holes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LupumKernel.Proofs.block_no_holes

/-- info: 'LupumKernel.Proofs.staggered_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LupumKernel.Proofs.staggered_partition

/-- info: 'LupumKernel.Proofs.lane_channel_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LupumKernel.Proofs.lane_channel_bounds

/-- info: 'LupumKernel.Proofs.disjoint_lanes_preserve_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LupumKernel.Proofs.disjoint_lanes_preserve_order

/-- info: 'LupumKernel.Proofs.crop_keeps_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LupumKernel.Proofs.crop_keeps_interior

/-- info: 'LupumKernel.Proofs.padded_row_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LupumKernel.Proofs.padded_row_empty

/-- info: 'LupumKernel.Proofs.padded_row_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LupumKernel.Proofs.padded_row_safe

/-- info: 'LupumKernel.Proofs.period_cross_products' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LupumKernel.Proofs.period_cross_products

/-- info: 'LupumKernel.Proofs.same_tick_period_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LupumKernel.Proofs.same_tick_period_equiv

/-- info: 'LupumKernel.Proofs.held_tail_strictly_excluded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LupumKernel.Proofs.held_tail_strictly_excluded

/-- info: 'LupumKernel.Proofs.common_finalized_intersection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LupumKernel.Proofs.common_finalized_intersection
