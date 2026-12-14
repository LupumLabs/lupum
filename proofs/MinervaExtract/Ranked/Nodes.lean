import Ranked.Funs
import ScalarSaturation
import MinervaOrder.RankedForest

/-! Generated node evaluation against the flat natural-number reference. -/

namespace Ranked

open Aeneas Aeneas.Std Result WP
open minerva.metis.ranked
open MinervaOrder.RankedForest

abbrev Numeric := RankedNumeric
abbrev Guard := RankedGuard

def numericOf : Numeric → MinervaOrder.RankedForest.Numeric
  | .Constant value => .constant value.val
  | .Coordinate i => .coordinate i.val
  | .Min a b => .min a.val b.val
  | .Max a b => .max a.val b.val
  | .SaturatedAdd a b cap => .satAdd a.val b.val cap.val

def guardOf : Guard → Boolean
  | .Constant value => .constant value
  | .Le a b => .le a.val b.val
  | .Eq a b => .eq a.val b.val
  | .Not a => .not a.val
  | .And a b => .and a.val b.val
  | .Or a b => .or a.val b.val

def values (table : Slice Std.U64) : List ℕ := table.val.map (·.val)
def state (table : Slice Std.U64) : Fin table.val.length → ℕ := fun i => table.val[i.val].val

private theorem index_some {α : Type*} (table : Slice α) (i : Std.Usize) (value : α)
    (h : table.val[i.val]? = some value) : Slice.index_usize table i = ok value := by
  unfold Slice.index_usize
  change (match table.val[i.val]? with
    | none => fail .arrayOutOfBounds | some v => ok v) = ok value
  rw [h]


private theorem min_eq (a b : Std.U64) :
    core.cmp.Ord.min.trait_default core.cmp.OrdU64 a b =
      ok (core.cmp.impls.OrdU64.min a b) := by
  obtain ⟨r, hr, rfl⟩ := spec_imp_exists (core.cmp.Ord.min.trait_default_U64.spec a b)
  exact hr

private theorem max_eq (a b : Std.U64) :
    core.cmp.Ord.max.default (liftFun2 core.cmp.impls.PartialOrdU64.lt) a b =
      ok (core.cmp.impls.OrdU64.max a b) := by
  simp [core.cmp.Ord.max.default, core.cmp.Ord.max_body, core.cmp.impls.OrdU64.max,
    core.cmp.impls.PartialOrdU64.lt]
  split <;> rfl

/-- Capping removes any difference between machine saturation and natural addition. -/
theorem capped_add (a b cap : Std.U64) :
    (core.cmp.impls.OrdU64.min (core.num.U64.saturating_add a b) cap).val =
      min cap.val (a.val + b.val) := by
  rw [core.cmp.impls.OrdU64.min_val, MinervaExtract.ScalarSaturation.u64_saturating_add_val]
  have hc := cap.hBounds
  simp only [UScalarTy.numBits] at hc
  omega

/-- Every successful reference node is realized by the generated machine operation. -/
theorem evaluate_numeric (node : Numeric) (seed prior : Slice Std.U64) (value : ℕ)
    (h : (numericOf node).eval (state seed) (values prior) = some value) :
    ∃ result, execution.evaluate_numeric node seed prior = ok result ∧ result.val = value := by
  cases node with
  | Constant v =>
    exact ⟨v, rfl, by simpa [numericOf, MinervaOrder.RankedForest.Numeric.eval] using h⟩
  | Coordinate i =>
    simp only [numericOf, MinervaOrder.RankedForest.Numeric.eval] at h
    split at h
    next hi =>
      refine ⟨seed.val[i.val], ?_, ?_⟩
      · exact index_some seed i _ (List.getElem?_eq_getElem hi)
      · simpa [state] using h
    next => simp at h
  | Min a b =>
    cases ha : prior.val[a.val]? with
    | none => simp [numericOf, MinervaOrder.RankedForest.Numeric.eval, values, ha] at h
    | some av =>
      cases hb : prior.val[b.val]? with
      | none => simp [numericOf, MinervaOrder.RankedForest.Numeric.eval, values, hb] at h
      | some bv =>
        refine ⟨core.cmp.impls.OrdU64.min av bv, ?_, ?_⟩
        · simp only [execution.evaluate_numeric, index_some prior a av ha, index_some prior b bv hb, bind_tc_ok, min_eq]
        · simpa [numericOf, MinervaOrder.RankedForest.Numeric.eval, values, ha, hb] using h
  | Max a b =>
    cases ha : prior.val[a.val]? with
    | none => simp [numericOf, MinervaOrder.RankedForest.Numeric.eval, values, ha] at h
    | some av =>
      cases hb : prior.val[b.val]? with
      | none => simp [numericOf, MinervaOrder.RankedForest.Numeric.eval, values, hb] at h
      | some bv =>
        refine ⟨core.cmp.impls.OrdU64.max av bv, ?_, ?_⟩
        · simp only [execution.evaluate_numeric, index_some prior a av ha, index_some prior b bv hb, bind_tc_ok, max_eq]
        · simpa [numericOf, MinervaOrder.RankedForest.Numeric.eval, values, ha, hb] using h
  | SaturatedAdd a b cap =>
    cases ha : prior.val[a.val]? with
    | none => simp [numericOf, MinervaOrder.RankedForest.Numeric.eval, values, ha] at h
    | some av =>
      cases hb : prior.val[b.val]? with
      | none => simp [numericOf, MinervaOrder.RankedForest.Numeric.eval, values, hb] at h
      | some bv =>
        refine ⟨core.cmp.impls.OrdU64.min (core.num.U64.saturating_add av bv) cap, ?_, ?_⟩
        · simp only [execution.evaluate_numeric, index_some prior a av ha, index_some prior b bv hb, bind_tc_ok, lift, min_eq]
        · rw [capped_add]
          simpa [numericOf, MinervaOrder.RankedForest.Numeric.eval, values, ha, hb] using h

/-- Boolean evaluation reads the same numeric and guard tables as the reference. -/
theorem evaluate_guard (node : Guard) (numeric : Slice Std.U64) (prior : Slice Bool)
    (value : Bool) (h : (guardOf node).eval (values numeric) prior.val = some value) :
    execution.evaluate_guard node numeric prior = ok value := by
  cases node with
  | Constant v =>
    simpa [guardOf, Boolean.eval, execution.evaluate_guard] using congrArg Result.ok (Option.some.inj h)
  | Le a b | Eq a b =>
    cases ha : numeric.val[a.val]? with
    | none => simp [guardOf, Boolean.eval, values, ha] at h
    | some av =>
      cases hb : numeric.val[b.val]? with
      | none => simp [guardOf, Boolean.eval, values, hb] at h
      | some bv =>
        simp only [execution.evaluate_guard, index_some numeric a av ha,
          index_some numeric b bv hb, bind_tc_ok]
        simp [guardOf, Boolean.eval, values, ha, hb] at h
        first
        | simpa using h
        | have he : (av = bv) ↔ av.val = bv.val := by scalar_tac
          simpa only [he, Result.ok.injEq] using h
  | Not a =>
    cases ha : prior.val[a.val]? with
    | none => simp [guardOf, Boolean.eval, ha] at h
    | some av =>
      simp only [execution.evaluate_guard, index_some prior a av ha, bind_tc_ok]
      simp [guardOf, Boolean.eval, ha] at h
      simpa using h
  | And a b | Or a b =>
    cases ha : prior.val[a.val]? with
    | none => simp [guardOf, Boolean.eval, ha] at h
    | some av =>
      cases hb : prior.val[b.val]? with
      | none => simp [guardOf, Boolean.eval, hb] at h
      | some bv =>
        simp only [execution.evaluate_guard, index_some prior a av ha,
          index_some prior b bv hb, bind_tc_ok]
        simp [guardOf, Boolean.eval, ha, hb] at h
        cases av <;> simpa using h

end Ranked

/-- info: 'Ranked.capped_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Ranked.capped_add

/-- info: 'Ranked.evaluate_numeric' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Ranked.evaluate_numeric

/-- info: 'Ranked.evaluate_guard' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Ranked.evaluate_guard
