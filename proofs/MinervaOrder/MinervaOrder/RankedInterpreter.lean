import MinervaOrder.RankedChecked

/-!
# Flat ranked reference interpreter

One table refresh observes one pre-step state. Only a released deficit can
raise the selected coordinate. Theorems concern this Lean evaluator; Rust
source validation, scratch mutation, and machine arithmetic remain separate.
-/

namespace MinervaOrder.RankedChecked

open MinervaOrder.RankedForest MinervaOrder.RankedProgram
open MinervaOrder.SignedEnvelope MinervaOrder.FairClosure

variable {n : ℕ}

abbrev Syntax.State (raw : Syntax n) := Box (fun i => (raw.rows i).height)

structure Snapshot (raw : Syntax n) where
  demand : raw.State
  guards : Fin n → Bool

/-- Root fallbacks are unreachable for a checked program, as `snapshot_eq` proves. -/
def snapshot (raw : Syntax n) (s : raw.State) : Option (Snapshot raw) := do
  let numeric ← scan (Numeric.eval s.1) raw.numeric []
  let guards ← scan (Boolean.eval numeric) raw.guards []
  return ⟨⟨fun i => min (raw.rows i).height (numeric[(raw.rows i).demand]?.getD 0),
    fun _ => min_le_left _ _⟩, fun i => guards[(raw.rows i).guard]?.getD false⟩

theorem Checked.snapshot_eq {raw : Syntax n} (checked : Checked raw) (s : raw.State) :
    snapshot raw s = some ⟨demand checked.program s,
      fun i => (checked.program i).guard.eval s.1⟩ := by
  simp only [snapshot, numeric_eval_decode, checked.numericDecoded, Option.map_some,
    bind, Option.bind, boolean_eval_decode, checked.guardsDecoded, pure]
  congr 1
  apply congrArg₂ Snapshot.mk
  · apply Subtype.ext
    funext i
    simp [List.getElem?_map, List.getElem?_eq_getElem (checked.roots i).1,
      demand, Checked.program]
  · funext i
    simp [List.getElem?_map, List.getElem?_eq_getElem (checked.roots i).2,
      Checked.program]

/-- Blocker deficits use the globally resolved snapshot, preserving duplicate occurrences. -/
def release (raw : Syntax n) (table : Snapshot raw) (s : raw.State) (i : Fin n) : Bool :=
  table.guards i || (raw.blockersAt i).all (fun j =>
    if h : j < n then decide (table.demand.1 ⟨j, h⟩ ≤ s.1 ⟨j, h⟩) else false)

private theorem blocker_all {raw : Syntax n} (checked : Checked raw)
    (f : Fin n → Prop) [DecidablePred f] (i : Fin n) :
    (raw.blockersAt i).all (fun j => if h : j < n then decide (f ⟨j, h⟩) else false) =
      decide (∀ j ∈ raw.blockerSet i, f j) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro hall j hj
    have edge : j.val ∈ raw.blockersAt i := by simpa [Syntax.blockerSet] using hj
    simpa only [dif_pos j.isLt, Fin.eta, decide_eq_true_eq] using hall j.val edge
  · intro hall j hj
    have valid : j < n := by
      have hb := List.all_eq_true.mp checked.references
      have mem : j ∈ raw.blockers := List.mem_of_mem_drop (List.mem_of_mem_take hj)
      simpa using hb j mem
    simp only [dif_pos valid, decide_eq_true_eq]
    exact hall ⟨j, valid⟩ (by simpa [Syntax.blockerSet] using hj)

theorem Checked.release_eq {raw : Syntax n} (checked : Checked raw)
    (s : raw.State) (i : Fin n) :
    release raw ⟨demand checked.program s, fun j => (checked.program j).guard.eval s.1⟩ s i =
      released checked.program s i := by
  unfold release released
  congr 1
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq, Checked.program] using Bool.eq_iff_iff.mp
    (blocker_all checked (fun j => (demand checked.program s).1 j ≤ s.1 j) i)

/-- The strict deficit and the clamped snapshot justify exactly one bounded increment. -/
def select (raw : Syntax n) (i : Fin n) (s : raw.State) : Option raw.State := do
  let table ← snapshot raw s
  if enabled : s.1 i < table.demand.1 i ∧ release raw table s i = true then
    return raise s i (lt_of_lt_of_le enabled.1 (table.demand.2 i))
  else return s

theorem Checked.select_eq {raw : Syntax n} (checked : Checked raw)
    (i : Fin n) (s : raw.State) :
    select raw i s = some (unit (target checked.program) i s) := by
  have he := MinervaOrder.RankedProgram.enabled_iff checked.program s i
  simp only [MinervaOrder.RankedDemand.Deficit] at he
  simp only [select, checked.snapshot_eq, bind, Option.bind, checked.release_eq, ← he, unit]
  split <;> rfl

/-- A negative observation retains its state without issuing completion evidence. -/
def completion (raw : Syntax n) (s : raw.State) : Option Bool := do
  let table ← snapshot raw s
  return decide (table.demand ≤ s)

theorem Checked.completion_eq {raw : Syntax n} (checked : Checked raw) (s : raw.State) :
    completion raw s = some (decide (demand checked.program s ≤ s)) := by
  simp [completion, checked.snapshot_eq]

end MinervaOrder.RankedChecked

/-- info: 'MinervaOrder.RankedChecked.Checked.snapshot_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RankedChecked.Checked.snapshot_eq

/-- info: 'MinervaOrder.RankedChecked.Checked.release_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RankedChecked.Checked.release_eq

/-- info: 'MinervaOrder.RankedChecked.Checked.select_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RankedChecked.Checked.select_eq

/-- info: 'MinervaOrder.RankedChecked.Checked.completion_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RankedChecked.Checked.completion_eq
