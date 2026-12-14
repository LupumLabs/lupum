import Intuit.Rows
import Intuit.Reachability.Closure

/-! Generated initialization retains exactly the recorded immediate edges. -/

namespace Intuit.Reachability.Seed

open Aeneas Aeneas.Std Result ControlFlow WP
open intuit

def Seen (R : rows.Rows) (world stop target : ℕ) : Prop :=
  ∃ i raw, (Intuit.Rows.boundary R world).val ≤ i ∧ i < stop ∧
    R.entries.val.getD i none = some raw ∧ raw.val = target

theorem seen_succ (R : rows.Rows) (world stop target : ℕ)
    (lower : (Intuit.Rows.boundary R world).val ≤ stop) :
    Seen R world (stop + 1) target ↔ Seen R world stop target ∨
      ∃ raw, R.entries.val.getD stop none = some raw ∧ raw.val = target := by
  constructor
  · rintro ⟨i, raw, lo, hi, entry, value⟩
    by_cases before : i < stop
    · exact Or.inl ⟨i, raw, lo, before, entry, value⟩
    · have same : i = stop := by omega
      exact Or.inr ⟨raw, same ▸ entry, value⟩
  · rintro (⟨i, raw, lo, hi, entry, value⟩ | ⟨raw, entry, value⟩)
    · exact ⟨i, raw, lo, by omega, entry, value⟩
    · exact ⟨stop, raw, lower, by omega, entry, value⟩

def RowContent (before current : Slice Bool) (R : rows.Rows) (world stop : ℕ) : Prop :=
  ∀ a b : Fin R.prefixes.val.length,
    current.val.getD (a.val * R.prefixes.val.length + b.val) false = true ↔
      before.val.getD (a.val * R.prefixes.val.length + b.val) false = true ∨
        (a.val = world ∧ Seen R world stop b.val)

def insert (table : Slice Bool) (worlds world : ℕ) : Option Std.Usize → Slice Bool
  | none => table
  | some target => table.setAtNat (world * worlds + target.val) true

theorem row_content_insert (R : rows.Rows) (valid : Intuit.Rows.Valid R)
    (before current : Slice Bool) (world : Fin R.prefixes.val.length) (slot : ℕ)
    (capacity : R.prefixes.val.length * R.prefixes.val.length ≤ current.val.length)
    (lower : (Intuit.Rows.boundary R world.val).val ≤ slot)
    (upper : slot < R.entries.val.length)
    (content : RowContent before current R world.val slot) :
    RowContent before (insert current R.prefixes.val.length world.val (R.entries.val.getD slot none))
      R world.val (slot + 1) := by
  intro a b
  cases entry : R.entries.val.getD slot none with
  | none =>
    simp only [insert, seen_succ R world.val slot b.val lower, entry,
      reduceCtorEq, false_and, exists_false, or_false]
    exact content a b
  | some target =>
    have ht := valid.2.2 slot upper target entry
    have bound : world.val * R.prefixes.val.length + target.val < current.val.length := by
      have := world.isLt
      nlinarith
    simp only [insert, updated_value current _ _ true bound]
    by_cases same : world.val * R.prefixes.val.length + target.val =
        a.val * R.prefixes.val.length + b.val
    · simp only [same, ite_true, true_iff]
      have coords := MinervaOrder.Intuitionistic.Finite.Reachability.index_injective
        world ⟨target.val, ht⟩ a b same
      exact Or.inr ⟨congrArg Fin.val coords.1.symm,
        slot, target, lower, by omega, entry, congrArg Fin.val coords.2⟩
    · simp only [same, ite_false]
      have equal : (a.val = world.val ∧ Seen R world.val (slot + 1) b.val) ↔
          (a.val = world.val ∧ Seen R world.val slot b.val) := by
        rw [seen_succ R world.val slot b.val lower]
        constructor
        · rintro ⟨ha, old | ⟨raw, found, value⟩⟩
          · exact ⟨ha, old⟩
          · have rawEq : raw = target := Option.some.inj (found.symm.trans entry)
            subst raw
            exact False.elim (same (by rw [← ha, value]))
        · rintro ⟨ha, old⟩
          exact ⟨ha, Or.inl old⟩
      rw [equal]
      exact content a b

def RowOutcome (R : rows.Rows) (world : Std.Usize) (before : Slice Bool)
    (budget : error.Budget) (pair : core.result.Result error.Budget error.Refusal × Slice Bool) : Prop :=
  Preserves before pair.2 0 (R.prefixes.val.length * R.prefixes.val.length) ∧
    match pair.1 with
    | .Err e => e = workRefusal ∧ budget.remaining.val < Intuit.Rows.length R world.val
    | .Ok rest => rest.remaining.val + Intuit.Rows.length R world.val = budget.remaining.val ∧
        RowContent before pair.2 R world.val (Intuit.Rows.header R world.val).«end».val

theorem row (R : rows.Rows) (valid : Intuit.Rows.Valid R) (world : Std.Usize)
    (table : Slice Bool) (budget : error.Budget) (hw : world.val < R.prefixes.val.length)
    (capacity : R.prefixes.val.length * R.prefixes.val.length ≤ table.val.length) :
    ∃ pair, reachability.seed_row R world table budget = ok pair ∧ RowOutcome R world table budget pair := by
  have bounds := valid.1 world.val hw
  dsimp [Intuit.Rows.PrefixAt] at bounds
  rw [reachability.seed_row, Intuit.Rows.start R world (by omega)]
  simp only [bind_tc_ok]
  let inv := fun p : Slice Bool × error.Budget × Std.Usize =>
    (Intuit.Rows.boundary R world.val).val ≤ p.2.2.val ∧
      p.2.2.val ≤ (Intuit.Rows.header R world.val).«end».val ∧
      p.2.1.remaining.val + (p.2.2.val - (Intuit.Rows.boundary R world.val).val) = budget.remaining.val ∧
      Preserves table p.1 0 (R.prefixes.val.length * R.prefixes.val.length) ∧
      RowContent table p.1 R world.val p.2.2.val
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv)
    (measure := fun p => (Intuit.Rows.header R world.val).«end».val - p.2.2.val)
  · rintro ⟨current, remaining, slot⟩ ⟨lower, upper, hb, preserved, contents⟩
    dsimp at lower upper hb preserved contents ⊢
    rw [reachability.seed_row_loop.body]
    simp only [rows.Rows.impl.prefixes, bind_tc_ok,
      slice_index R.prefixes world ⟨0#usize, false⟩ hw]
    by_cases within : slot < (Intuit.Rows.header R world.val).«end»
    · simp only [within, ite_true]
      obtain ⟨result, run, spent⟩ := spend remaining
      rw [run]
      simp only [bind_tc_ok]
      cases result with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, spec_ok]
        exact ⟨preserved, spent.1, by dsimp [Intuit.Rows.length]; scalar_tac⟩
      | Ok rest =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
          rows.Rows.impl.entries, slice_index R.entries slot none (by scalar_tac)]
        have space : R.prefixes.val.length * R.prefixes.val.length ≤ current.val.length := by
          rw [preserved.1]; exact capacity
        have step := row_content_insert R valid table current ⟨world.val, hw⟩ slot.val
          space lower (by scalar_tac) contents
        obtain ⟨next, hn, nextValue⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := slot) (y := 1#usize) (by scalar_tac))
        have nextValue' : next.val = slot.val + 1 := by simpa using nextValue
        cases entry : R.entries.val.getD slot.val none with
        | none =>
          simp only [bind_tc_ok, hn, spec_ok]
          change ((Intuit.Rows.boundary R world.val).val ≤ next.val ∧
            next.val ≤ (Intuit.Rows.header R world.val).«end».val ∧
            rest.remaining.val + (next.val - (Intuit.Rows.boundary R world.val).val) = budget.remaining.val ∧
            Preserves table current 0 (R.prefixes.val.length * R.prefixes.val.length) ∧
            RowContent table current R world.val next.val) ∧
            (Intuit.Rows.header R world.val).«end».val - next.val <
              (Intuit.Rows.header R world.val).«end».val - slot.val
          refine ⟨⟨by scalar_tac, by scalar_tac, by scalar_tac, preserved, ?_⟩, by scalar_tac⟩
          simpa only [entry, insert, nextValue'] using step
        | some target =>
          have ht := valid.2.2 slot.val (by scalar_tac) target entry
          have bound : world.val * R.prefixes.val.length + target.val < current.val.length := by nlinarith
          simp only [rows.Rows.worlds, bind_tc_ok,
            matrix_update current (Slice.len R.prefixes) world target true bound, hn, spec_ok]
          let updated := current.setAtNat (world.val * R.prefixes.val.length + target.val) true
          change ((Intuit.Rows.boundary R world.val).val ≤ next.val ∧
            next.val ≤ (Intuit.Rows.header R world.val).«end».val ∧
            rest.remaining.val + (next.val - (Intuit.Rows.boundary R world.val).val) = budget.remaining.val ∧
            Preserves table updated 0 (R.prefixes.val.length * R.prefixes.val.length) ∧
            RowContent table updated R world.val next.val) ∧
            (Intuit.Rows.header R world.val).«end».val - next.val <
              (Intuit.Rows.header R world.val).«end».val - slot.val
          refine ⟨⟨by scalar_tac, by scalar_tac, by scalar_tac,
            preserves_update _ preserved (by omega) (by nlinarith) bound, ?_⟩, by scalar_tac⟩
          simpa only [entry, insert, nextValue'] using step
    · have last : slot.val = (Intuit.Rows.header R world.val).«end».val := by scalar_tac
      simp only [within, ite_false, spec_ok]
      exact ⟨preserved, by simpa only [last, Intuit.Rows.length] using hb,
        by simpa only [last] using contents⟩
  · refine ⟨le_rfl, bounds.1, by simp, preserves_refl _ _ _, ?_⟩
    intro a b
    simp only [Seen]
    have empty : ¬∃ i raw, (Intuit.Rows.boundary R world.val).val ≤ i ∧
        i < (Intuit.Rows.boundary R world.val).val ∧
        R.entries.val.getD i none = some raw ∧ raw.val = b.val := by omega
    simp only [empty, and_false, or_false]

open MinervaOrder.Intuitionistic.Finite.Reachability

def completed (R : rows.Rows) (valid : Intuit.Rows.Valid R) (count : ℕ)
    (a b : Fin R.prefixes.val.length) : Bool :=
  decide (a.val < count) && stage (edges (Intuit.Rows.semantic R valid)) 0 a b

theorem content_row (R : rows.Rows) (valid : Intuit.Rows.Valid R)
    (current updated : Slice Bool) (world : Fin R.prefixes.val.length)
    (capacity : R.prefixes.val.length * R.prefixes.val.length ≤ current.val.length)
    (content : Closure.Content current R.prefixes.val.length (completed R valid world.val))
    (seeded : RowContent
      (current.setAtNat (world.val * R.prefixes.val.length + world.val) true)
      updated R world.val (Intuit.Rows.header R world.val).«end».val) :
    Closure.Content updated R.prefixes.val.length (completed R valid (world.val + 1)) := by
  intro a b
  apply Bool.eq_iff_iff.mpr
  rw [seeded a b, updated_value current _ _ true (by have := world.isLt; nlinarith)]
  have seen : Seen R world.val (Intuit.Rows.header R world.val).«end».val b.val ↔
      some b ∈ (Intuit.Rows.semantic R valid world).slots :=
    (Intuit.Rows.semantic_mem_iff R valid world b).symm
  have same : world.val * R.prefixes.val.length + world.val =
      a.val * R.prefixes.val.length + b.val ↔ a = world ∧ b = world := by
    constructor
    · intro equal
      have pair := index_injective world world a b equal
      exact ⟨pair.1.symm, pair.2.symm⟩
    · rintro ⟨rfl, rfl⟩; rfl
  simp only [same, seen]
  by_cases source : a = world
  · subst a
    simp only [true_and, content world b, completed, stage, Nat.lt_irrefl,
      decide_false, Bool.false_and, show world.val < world.val + 1 by omega,
      decide_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq,
      edges]
    by_cases target : b = world
    · simp [target]
    · simp [target, Ne.symm target]
  · have values : a.val ≠ world.val := fun equal => source (Fin.ext equal)
    have lt : a.val < world.val + 1 ↔ a.val < world.val := by omega
    simp only [source, false_and, ite_false, values, content a b, completed, lt, or_false]

theorem seed (R : rows.Rows) (valid : Intuit.Rows.Valid R) (table : Slice Bool)
    (budget : error.Budget)
    (capacity : R.prefixes.val.length * R.prefixes.val.length ≤ table.val.length)
    (cleared : Closure.Content table R.prefixes.val.length (fun _ _ => false)) :
    ∃ pair, reachability.seed R table budget = ok pair ∧
      Closure.Outcome R.prefixes.val.length table budget
        (R.prefixes.val.length + R.entries.val.length)
        (stage (edges (Intuit.Rows.semantic R valid)) 0) pair := by
  let inv := fun p : Slice Bool × error.Budget × Std.Usize =>
    p.2.2.val ≤ R.prefixes.val.length ∧
      p.2.1.remaining.val + p.2.2.val + (Intuit.Rows.boundary R p.2.2.val).val = budget.remaining.val ∧
      Preserves table p.1 0 (R.prefixes.val.length * R.prefixes.val.length) ∧
      Closure.Content p.1 R.prefixes.val.length (completed R valid p.2.2.val)
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun p => R.prefixes.val.length - p.2.2.val)
  · rintro ⟨current, remaining, world⟩ ⟨hw, hb, preserved, contents⟩
    dsimp at hw hb preserved contents ⊢
    rw [reachability.seed_loop.body]
    simp only [rows.Rows.worlds, bind_tc_ok]
    by_cases within : world < Slice.len R.prefixes
    · simp only [within, ite_true]
      have hw' : world.val < R.prefixes.val.length := within
      have rowBounds := valid.1 world.val hw'
      dsimp only [Intuit.Rows.PrefixAt] at rowBounds
      have lower := Intuit.Rows.boundary_le R valid world.val hw
      obtain ⟨result, run, spent⟩ := spend remaining
      rw [run]
      simp only [bind_tc_ok]
      cases result with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from, spec_ok]
        exact ⟨preserved, spent.1, by omega⟩
      | Ok rest =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
        have space : R.prefixes.val.length * R.prefixes.val.length ≤ current.val.length := by
          rw [preserved.1]; exact capacity
        have bound : world.val * R.prefixes.val.length + world.val < current.val.length := by nlinarith
        rw [matrix_update_bind current (Slice.len R.prefixes) world world true bound]
        let diagonal := current.setAtNat (world.val * R.prefixes.val.length + world.val) true
        have diagonalSpace : R.prefixes.val.length * R.prefixes.val.length ≤ diagonal.val.length := by
          simpa [diagonal, Slice.setAtNat, List.length_set] using space
        obtain ⟨⟨result, updated⟩, runRow, kept, checked⟩ :=
          row R valid world diagonal rest hw' diagonalSpace
        erw [runRow]
        simp only [bind_tc_ok]
        have keeps := preserves_trans
          (preserves_update true preserved (by omega) (by nlinarith) bound) kept
        cases result with
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame.from]
          exact ⟨keeps, checked.1, by dsimp [Intuit.Rows.length] at checked; omega⟩
        | Ok after =>
          obtain ⟨next, hn, nextValue⟩ := spec_imp_exists
            (Std.Usize.add_spec (x := world) (y := 1#usize) (by scalar_tac))
          have nextValue' : next.val = world.val + 1 := by simpa using nextValue
          rw [hn]
          simp only [bind_tc_ok]
          change (next.val ≤ R.prefixes.val.length ∧
            after.remaining.val + next.val + (Intuit.Rows.boundary R next.val).val = budget.remaining.val ∧
            Preserves table updated 0 (R.prefixes.val.length * R.prefixes.val.length) ∧
            Closure.Content updated R.prefixes.val.length (completed R valid next.val)) ∧
            R.prefixes.val.length - next.val < R.prefixes.val.length - world.val
          refine ⟨⟨by omega, ?_, keeps, ?_⟩, by omega⟩
          · rw [nextValue', Intuit.Rows.boundary_succ]
            have cost := checked.1
            dsimp [Intuit.Rows.length] at cost
            omega
          · rw [nextValue']
            exact content_row R valid current updated ⟨world.val, hw'⟩ space contents checked.2
    · have last : world.val = R.prefixes.val.length := by scalar_tac
      simp only [within, ite_false, spec_ok]
      refine ⟨preserved, ?_, ?_⟩
      · rw [last, valid.2.1] at hb
        omega
      · intro a b
        simpa only [last, completed, a.isLt, decide_true, Bool.true_and] using contents a b
  · refine ⟨by simp, by simp [Intuit.Rows.boundary], preserves_refl _ _ _, ?_⟩
    intro a b
    simpa [completed] using cleared a b

end Intuit.Reachability.Seed

/-- info: 'Intuit.Reachability.Seed.seen_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Reachability.Seed.seen_succ

/-- info: 'Intuit.Reachability.Seed.row_content_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Reachability.Seed.row_content_insert

/-- info: 'Intuit.Reachability.Seed.row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Reachability.Seed.row

/-- info: 'Intuit.Reachability.Seed.content_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Reachability.Seed.content_row

/-- info: 'Intuit.Reachability.Seed.seed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Reachability.Seed.seed
