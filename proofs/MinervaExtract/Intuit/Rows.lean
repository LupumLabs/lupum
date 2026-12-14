import Intuit.Validation
import MinervaOrder.IntuitionisticPresentation

/-! Generated validation of finite row partitions. Exhaustion remains a declaration. -/

namespace Intuit.Rows

open Aeneas Aeneas.Std Result ControlFlow WP
open intuit Validation

abbrev header (R : rows.Rows) (i : ℕ) : rows.RowPrefix :=
  R.prefixes.val.getD i ⟨0#usize, false⟩

abbrev boundary (R : rows.Rows) (i : ℕ) : Std.Usize :=
  if i = 0 then 0#usize else (header R (i - 1)).«end»

def PrefixAt (R : rows.Rows) (i : ℕ) : Prop :=
  (boundary R i).val ≤ (header R i).«end».val ∧
    (header R i).«end».val ≤ R.entries.val.length

def TargetAt (R : rows.Rows) (i : ℕ) : Prop :=
  ∀ target, R.entries.val.getD i none = some target → target.val < R.prefixes.val.length

def Valid (R : rows.Rows) : Prop :=
  (∀ i, i < R.prefixes.val.length → PrefixAt R i) ∧
    (boundary R R.prefixes.val.length).val = R.entries.val.length ∧
    ∀ i, i < R.entries.val.length → TargetAt R i

theorem boundary_succ (R : rows.Rows) (i : ℕ) :
    boundary R (i + 1) = (header R i).«end» := by
  simp [boundary]

theorem boundary_le (R : rows.Rows) (valid : Valid R) (i : ℕ)
    (hi : i ≤ R.prefixes.val.length) :
    (boundary R i).val ≤ R.entries.val.length := by
  by_cases last : i = R.prefixes.val.length
  · rw [last, valid.2.1]
  · have bounds := valid.1 i (by omega)
    exact bounds.1.trans bounds.2

def work (R : rows.Rows) : ℕ := R.prefixes.val.length + R.entries.val.length

theorem start (R : rows.Rows) (i : Std.Usize) (hi : i.val ≤ R.prefixes.val.length) :
    rows.Rows.start R i = ok (boundary R i.val) := by
  rw [rows.Rows.start]
  by_cases hz : i = 0#usize
  · simp [hz, boundary]
  · have hn : i.val ≠ 0 := by simpa using hz
    simp only [hz, ite_false]
    obtain ⟨previous, hp, hv⟩ := spec_imp_exists
      (Std.Usize.sub_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hv' : previous.val = i.val - 1 := by simpa using hv.1
    rw [hp]
    simp only [bind_tc_ok]
    rw [slice_index R.prefixes previous ⟨0#usize, false⟩ (by omega)]
    simp [bind_tc_ok, boundary, hn, header, hv']

private def prefixTest (R : rows.Rows) (i : Std.Usize) (budget : error.Budget) :
    Result (core.result.Result error.Budget error.Error) := do
  let start ← rows.Rows.start R i
  let row ← Slice.index_usize R.prefixes i
  if row.«end» < start ∨ row.«end» > Slice.len R.entries then
    ok (.Err (.Rejected (.RowEnd i start row.«end» (Slice.len R.entries))))
  else ok (.Ok budget)

private theorem prefix_checked (R : rows.Rows) (i : Std.Usize)
    (hi : i.val < R.prefixes.val.length) (budget : error.Budget) :
    ∃ r, prefixTest R i budget = ok r ∧
      Outcome (PrefixAt R i.val) budget.remaining.val 0 id r := by
  rw [prefixTest, start R i (by omega)]
  simp only [bind_tc_ok]
  rw [slice_index R.prefixes i ⟨0#usize, false⟩ hi]
  simp only [bind_tc_ok]
  split
  · rename_i bad
    refine ⟨_, rfl, Or.inr ⟨⟨_, rfl⟩, ?_⟩⟩
    intro valid
    rcases bad with bad | bad <;> simp only [PrefixAt, header] at valid <;> scalar_tac
  · rename_i good
    exact ⟨_, rfl, budget, rfl, by simp, by simpa [PrefixAt, header, not_or, not_lt] using good⟩

private def targetTest (R : rows.Rows) (i : Std.Usize) (budget : error.Budget) :
    Result (core.result.Result error.Budget error.Error) := do
  let entry ← Slice.index_usize R.entries i
  let result ← rows.Rows.check_slot R i entry
  match result with
  | .Err e => ok (.Err e)
  | .Ok _ => ok (.Ok budget)

private theorem target_checked (R : rows.Rows) (i : Std.Usize)
    (hi : i.val < R.entries.val.length) (budget : error.Budget) :
    ∃ r, targetTest R i budget = ok r ∧
      Outcome (TargetAt R i.val) budget.remaining.val 0 id r := by
  rw [targetTest, slice_index R.entries i none hi]
  simp only [bind_tc_ok]
  unfold rows.Rows.check_slot
  cases entry : R.entries.val.getD i.val none with
  | none =>
    simp only [bind_tc_ok]
    refine ⟨_, rfl, budget, rfl, by simp, ?_⟩
    simp only [TargetAt, entry, reduceCtorEq, false_implies, implies_true]
  | some target =>
    by_cases bad : target ≥ Slice.len R.prefixes
    · simp only [bad, ite_true, bind_tc_ok]
      refine ⟨_, rfl, Or.inr ⟨⟨_, rfl⟩, ?_⟩⟩
      simp only [TargetAt, entry, Option.some.injEq]
      intro valid
      exact Nat.not_lt_of_ge bad (valid target rfl)
    · simp only [bad, ite_false, bind_tc_ok]
      refine ⟨_, rfl, budget, rfl, by simp, ?_⟩
      simp only [TargetAt, entry, Option.some.injEq]
      rintro other rfl
      exact Nat.lt_of_not_ge bad

theorem check_prefixes (R : rows.Rows) (budget : error.Budget) :
    ∃ r, rows.Rows.check_prefixes R budget = ok r ∧
      Outcome (∀ i, i < R.prefixes.val.length → PrefixAt R i)
        budget.remaining.val R.prefixes.val.length id r := by
  unfold rows.Rows.check_prefixes rows.Rows.check_prefixes_loop
  simpa only [Nat.mul_one, Slice.len_val] using scan (Slice.len R.prefixes) 1
    (PrefixAt R) (fun i => charge (prefixTest R i)) id _
    (by
      intro remaining i
      simp only [rows.Rows.check_prefixes_loop.body, charge, prefixTest]
      split
      · cases hr : error.Budget.spend remaining with
        | fail e => simp
        | div => simp
        | ok result =>
          cases result with
          | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              error.Error.Insts.CoreConvertFromRefusal.from]
          | Ok rest =>
            simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, bind_assoc]
            congr 1
            funext start
            congr 1
            funext row
            by_cases first : row.«end» < start
            · simp [first]
            · by_cases second : row.«end» > Slice.len R.entries
              · simp [first, second]
              · simp [first, second]
      · rfl)
    (fun i hi remaining => charged _ 0 _ (prefix_checked R i hi) remaining) budget

theorem check_targets (R : rows.Rows) (budget : error.Budget) :
    ∃ r, rows.Rows.check_targets R budget = ok r ∧
      Outcome (∀ i, i < R.entries.val.length → TargetAt R i)
        budget.remaining.val R.entries.val.length id r := by
  unfold rows.Rows.check_targets rows.Rows.check_targets_loop
  simpa only [Nat.mul_one, Slice.len_val] using scan (Slice.len R.entries) 1
    (TargetAt R) (fun i => charge (targetTest R i)) id _
    (by
      intro remaining i
      simp only [rows.Rows.check_targets_loop.body, charge, targetTest]
      split
      · cases hr : error.Budget.spend remaining with
        | fail e => simp
        | div => simp
        | ok result =>
          cases result with
          | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              core.convert.FromSame.from, error.Error.Insts.CoreConvertFromRefusal.from]
          | Ok rest =>
            simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, bind_assoc]
            congr 1
            funext entry
            congr 1
            funext result
            cases result <;> simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
              core.convert.FromSame.from]
      · rfl)
    (fun i hi remaining => charged _ 0 _ (target_checked R i hi) remaining) budget

theorem check (R : rows.Rows) (budget : error.Budget) :
    ∃ r, rows.Rows.check R budget = ok r ∧
      Outcome (Valid R) budget.remaining.val (work R) (fun _ => ()) r := by
  obtain ⟨result, hr, hp⟩ := check_prefixes R budget
  rw [rows.Rows.check, hr]
  simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
  cases result with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
    refine ⟨_, rfl, ?_⟩
    rcases hp with ⟨he, hb⟩ | ⟨he, bad⟩
    · exact Or.inl ⟨he, by dsimp [work]; omega⟩
    · exact Or.inr ⟨he, fun valid => bad valid.1⟩
  | Ok rest =>
    obtain ⟨remaining, he, hb, prefixes⟩ := hp
    change rest = remaining at he
    subst remaining
    rw [start R (Slice.len R.prefixes) (by simp)]
    simp only [bind_tc_ok, Slice.len_val]
    by_cases tail : boundary R R.prefixes.val.length = Slice.len R.entries
    · simp only [tail, bne_self_eq_false, Bool.false_eq_true, ite_false]
      obtain ⟨result, hr, ht⟩ := check_targets R rest
      rw [hr]
      simp only [bind_tc_ok]
      cases result with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from]
        refine ⟨_, rfl, ?_⟩
        rcases ht with ⟨he, short⟩ | ⟨he, bad⟩
        · exact Or.inl ⟨he, by dsimp [work]; omega⟩
        · exact Or.inr ⟨he, fun valid => bad valid.2.2⟩
      | Ok final =>
        obtain ⟨remaining, _, spent, targets⟩ := ht
        refine ⟨_, rfl, remaining, rfl, ?_, prefixes, ?_, targets⟩
        · dsimp [work]; omega
        · exact congrArg UScalar.val tail
    · have different : (boundary R R.prefixes.val.length != Slice.len R.entries) = true :=
        bne_iff_ne.mpr tail
      simp only [different, ite_true]
      refine ⟨_, rfl, Or.inr ⟨⟨_, rfl⟩, ?_⟩⟩
      intro valid
      apply tail
      exact UScalar.eq_of_val_eq valid.2.1

def Ready (prefixes : Slice rows.RowPrefix) (entries : Slice (Option Std.Usize))
    (limits : error.Limits) : Prop :=
  prefixes.val.length ≤ limits.worlds.val ∧ entries.val.length ≤ limits.cells.val ∧
    Valid ⟨prefixes, entries⟩ ∧ work ⟨prefixes, entries⟩ ≤ limits.work.val

theorem construct (prefixes : Slice rows.RowPrefix) (entries : Slice (Option Std.Usize))
    (limits : error.Limits) :
    ∃ r, rows.Rows.new prefixes entries limits = ok r ∧
      match r with
      | .Err _ => ¬Ready prefixes entries limits
      | .Ok R => R = ⟨prefixes, entries⟩ ∧ Ready prefixes entries limits := by
  rw [rows.Rows.new, error.bound]
  by_cases hw : Slice.len prefixes > limits.worlds
  · simp only [hw, ite_true, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from, error.Error.Insts.CoreConvertFromRefusal.from]
    exact ⟨_, rfl, fun ready => (Nat.not_le_of_gt hw) ready.1⟩
  · simp only [hw, ite_false, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, error.bound]
    by_cases hs : Slice.len entries > limits.cells
    · simp only [hs, ite_true, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from, error.Error.Insts.CoreConvertFromRefusal.from]
      exact ⟨_, rfl, fun ready => (Nat.not_le_of_gt hs) ready.2.1⟩
    · simp only [hs, ite_false, bind_tc_ok]
      obtain ⟨result, hr, hp⟩ := check ⟨prefixes, entries⟩ ⟨limits.work⟩
      rw [hr]
      simp only [bind_tc_ok]
      have accepted := unit_accepted hp
      cases result with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from]
        refine ⟨_, rfl, fun ready => ?_⟩
        have impossible := accepted.mpr ready.2.2
        cases impossible
      | Ok value =>
        cases value
        exact ⟨_, rfl, rfl, Nat.le_of_not_gt hw, Nat.le_of_not_gt hs, accepted.mp rfl⟩

theorem new_eq_ok_iff (prefixes : Slice rows.RowPrefix) (entries : Slice (Option Std.Usize))
    (limits : error.Limits) (R : rows.Rows) :
    rows.Rows.new prefixes entries limits = ok (.Ok R) ↔
      R = ⟨prefixes, entries⟩ ∧ Ready prefixes entries limits := by
  obtain ⟨result, hr, hp⟩ := construct prefixes entries limits
  rw [hr]
  cases result with
  | Err e =>
    constructor
    · intro impossible; cases impossible
    · intro ready; exact False.elim (hp ready.2)
  | Ok current =>
    constructor
    · intro equal
      have same : current = R := core.result.Result.Ok.inj (Result.ok.inj equal)
      exact same ▸ hp
    · rintro ⟨rfl, _⟩
      rw [hp.1]

def indexedSlot (R : rows.Rows) (valid : Valid R) (i : Fin R.entries.val.length) :
    Option (Fin R.prefixes.val.length) :=
  match entry : R.entries.val.getD i.val none with
  | none => none
  | some target => some ⟨target.val, valid.2.2 i.val i.isLt target entry⟩

theorem indexedSlot_value (R : rows.Rows) (valid : Valid R) (i : Fin R.entries.val.length) :
    (indexedSlot R valid i).map Fin.val = (R.entries.val.getD i.val none).map UScalar.val := by
  unfold indexedSlot
  split <;> rename_i equal <;> exact (congrArg (Option.map UScalar.val) equal).symm

def length (R : rows.Rows) (world : ℕ) : ℕ :=
  (header R world).«end».val - (boundary R world).val

private theorem slot_bound (R : rows.Rows) (valid : Valid R)
    (w : Fin R.prefixes.val.length) (i : Fin (length R w.val)) :
    (boundary R w.val).val + i.val < R.entries.val.length := by
  have bounds := valid.1 w.val w.isLt
  have within := i.isLt
  dsimp [PrefixAt] at bounds
  dsimp [length] at within
  omega

def semantic (R : rows.Rows) (valid : Valid R) (w : Fin R.prefixes.val.length) :
    MinervaOrder.Intuitionistic.Finite.Row R.prefixes.val.length where
  slots := List.ofFn fun i : Fin (length R w.val) =>
    indexedSlot R valid ⟨(boundary R w.val).val + i.val, slot_bound R valid w i⟩
  closed := (header R w.val).exhausted

theorem semantic_length (R : rows.Rows) (valid : Valid R) (w : Fin R.prefixes.val.length) :
    (semantic R valid w).slots.length = length R w.val := by
  simp [semantic]

theorem semantic_slot (R : rows.Rows) (valid : Valid R) (w : Fin R.prefixes.val.length)
    (i : Fin (length R w.val)) :
    ((semantic R valid w).slots[i.val]'(by rw [semantic_length]; exact i.isLt)).map Fin.val =
      (R.entries.val.getD ((boundary R w.val).val + i.val) none).map UScalar.val := by
  simp only [semantic, List.getElem_ofFn]
  exact indexedSlot_value R valid _

theorem semantic_closed (R : rows.Rows) (valid : Valid R) (w : Fin R.prefixes.val.length) :
    (semantic R valid w).closed = (header R w.val).exhausted := rfl

theorem semantic_mem_iff (R : rows.Rows) (valid : Valid R)
    (w target : Fin R.prefixes.val.length) :
    some target ∈ (semantic R valid w).slots ↔
      ∃ (i : ℕ) (raw : Std.Usize), (boundary R w.val).val ≤ i ∧
        i < (header R w.val).«end».val ∧ R.entries.val.getD i none = some raw ∧
        raw.val = target.val := by
  simp only [semantic, List.mem_ofFn]
  constructor
  · rintro ⟨j, slot⟩
    have mapped := indexedSlot_value R valid
      ⟨(boundary R w.val).val + j.val, slot_bound R valid w j⟩
    rw [slot] at mapped
    obtain ⟨raw, entry, value⟩ := Option.map_eq_some_iff.mp mapped.symm
    refine ⟨(boundary R w.val).val + j.val, raw, by omega, ?_, entry, value⟩
    have bound := j.isLt
    dsimp [length] at bound
    omega
  · rintro ⟨i, raw, lower, upper, entry, value⟩
    let j : Fin (length R w.val) := ⟨i - (boundary R w.val).val, by dsimp [length]; omega⟩
    have position : (boundary R w.val).val + j.val = i := by dsimp [j]; omega
    refine ⟨j, ?_⟩
    unfold indexedSlot
    split <;> rename_i found
    · simp only [position, entry] at found
      cases found
    · have same := Option.some.inj (found.symm.trans (by simpa only [position] using entry))
      subst raw
      exact congrArg some (Fin.ext value)

end Intuit.Rows

/-- info: 'Intuit.Rows.start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rows.start

/-- info: 'Intuit.Rows.check_prefixes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rows.check_prefixes

/-- info: 'Intuit.Rows.check_targets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rows.check_targets

/-- info: 'Intuit.Rows.check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rows.check

/-- info: 'Intuit.Rows.construct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rows.construct

/-- info: 'Intuit.Rows.new_eq_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rows.new_eq_ok_iff

/-- info: 'Intuit.Rows.indexedSlot_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rows.indexedSlot_value

/-- info: 'Intuit.Rows.semantic_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rows.semantic_length

/-- info: 'Intuit.Rows.semantic_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rows.semantic_slot

/-- info: 'Intuit.Rows.semantic_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rows.semantic_closed

/-- info: 'Intuit.Rows.boundary_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rows.boundary_succ

/-- info: 'Intuit.Rows.boundary_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rows.boundary_le

/-- info: 'Intuit.Rows.semantic_mem_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rows.semantic_mem_iff
