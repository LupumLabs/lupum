import Ranked.Demand
import Mathlib.Data.List.Forall2

/-!
# Generated terminal observations

Completion refreshes demand before comparing every coordinate. The result is
conditional on the exact source tables and their dimensions; queue emptiness,
selection counts, and stale scratch supply no terminal evidence.
-/

namespace Ranked

open Aeneas Aeneas.Std Result ControlFlow WP
open minerva.metis.ranked
open MinervaOrder.RankedForest

private theorem vector_index (v : alloc.vec.Vec Std.U64) (i : Std.Usize)
    (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v i = ok v.val[i.val] := by
  obtain ⟨value, hv, rfl⟩ := spec_imp_exists
    (Slice.index_usize_spec (alloc.vec.Vec.deref v) i h)
  exact hv

/-- The lowered loop decides the complete coordinatewise comparison, without stutter assumptions. -/
theorem completion_loop (state demand : alloc.vec.Vec Std.U64)
    (same_length : demand.val.length = state.val.length) :
    ∃ result, execution.RankedExecution.completion_loop state demand 0#usize = ok result ∧
      (result = execution.RankedCompletion.Complete ↔
        List.Forall₂ (fun d s : Std.U64 => d.val ≤ s.val) demand.val state.val) := by
  let inv := fun index : Std.Usize => index.val ≤ state.val.length ∧
    ∀ i, i < index.val → ∀ hd : i < demand.val.length, ∀ hs : i < state.val.length,
      demand.val[i].val ≤ state.val[i].val
  apply spec_imp_exists
  apply loop.spec_decr_nat (measure := fun index => state.val.length - index.val) (inv := inv)
  · intro index hinv
    rcases hinv with ⟨hindex, hprefix⟩
    unfold execution.RankedExecution.completion_loop.body
    by_cases hlt : index.val < state.val.length
    · have hi : index < alloc.vec.Vec.len state := by simpa using hlt
      have hd : index.val < demand.val.length := by omega
      simp only [hi, if_pos]
      rw [vector_index demand index hd]
      simp only [bind_tc_ok]
      erw [vector_index state index hlt]
      simp only [bind_tc_ok]
      by_cases hgt : demand.val[index.val].val > state.val[index.val].val
      · have hmachine : demand.val[index.val] > state.val[index.val] := by simpa using hgt
        erw [if_pos hmachine]
        simp only [spec_ok]
        have hn : ¬List.Forall₂ (fun d s : Std.U64 => d.val ≤ s.val) demand.val state.val :=
          fun h => Nat.not_le_of_gt hgt (h.get hd hlt)
        simp [hn]
      · have hmachine : ¬demand.val[index.val] > state.val[index.val] := by simpa using hgt
        erw [if_neg hmachine]
        have bound := state.property
        obtain ⟨next, hnext, hval⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
        rw [hnext]
        simp only [bind_tc_ok, spec_ok]
        have hval' : next.val = index.val + 1 := by simpa using hval
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro i hi hd hs
        by_cases he : i = index.val
        · subst i
          exact Nat.le_of_not_gt hgt
        · exact hprefix i (by omega) hd hs
    · have hi : ¬index < alloc.vec.Vec.len state := by simpa using hlt
      simp only [hi, ite_false, spec_ok]
      have full : List.Forall₂ (fun d s : Std.U64 => d.val ≤ s.val) demand.val state.val :=
        List.forall₂_of_length_eq_of_get same_length (fun i hd hs => hprefix i (by omega) hd hs)
      simp [full]
  · exact ⟨by simp, fun _ h => False.elim (by simp at h)⟩

/-- A refreshed snapshot is the only demand table consumed by the generated observation. -/
theorem completion_of_refresh (self next : execution.RankedExecution)
    (refresh : execution.RankedExecution.refresh_demand self = ok next)
    (same_length : next.demand.val.length = next.values.val.length) :
    ∃ result, execution.RankedExecution.completion self = ok (result, next) ∧
      (result = execution.RankedCompletion.Complete ↔
        List.Forall₂ (fun d s : Std.U64 => d.val ≤ s.val) next.demand.val next.values.val) := by
  obtain ⟨result, hr, hiff⟩ := completion_loop next.values next.demand same_length
  exact ⟨result, by simp only [execution.RankedExecution.completion, refresh, bind_tc_ok, hr], hiff⟩

/-- Exact generated input/output behavior from successful expression evaluation and lawful roots. -/
theorem completion (self : execution.RankedExecution) (numeric : List ℕ)
    (numeric_length : self.numeric.val.length = self.program.«syntax».numeric.val.length)
    (demand_length : self.demand.val.length = self.program.«syntax».rows.val.length)
    (state_length : self.values.val.length = self.program.«syntax».rows.val.length)
    (checked : scan (MinervaOrder.RankedForest.Numeric.eval (state (alloc.vec.Vec.deref self.values)))
      (self.program.«syntax».numeric.val.map numericOf) [] = some numeric)
    (references : ∀ row ∈ self.program.«syntax».rows.val, row.demand.val < numeric.length) :
    ∃ result next, execution.RankedExecution.completion self = ok (result, next) ∧
      next.program = self.program ∧ next.values = self.values ∧ next.guards = self.guards ∧
      next.numeric.val.map (·.val) = numeric ∧
      next.demand.val.map (·.val) = self.program.«syntax».rows.val.map (demandValue numeric) ∧
      (result = execution.RankedCompletion.Complete ↔ List.Forall₂ (· ≤ ·)
        (self.program.«syntax».rows.val.map (demandValue numeric)) (self.values.val.map (·.val))) := by
  obtain ⟨next, hrefresh, hp, hs, hg, hn, hd⟩ :=
    refresh_demand self numeric numeric_length demand_length checked references
  have hlength : next.demand.val.length = next.values.val.length := by
    have h := congrArg List.length hd
    simpa [hs, state_length] using h
  obtain ⟨result, hresult, hiff⟩ := completion_of_refresh self next hrefresh hlength
  refine ⟨result, next, hresult, hp, hs, hg, hn, hd, ?_⟩
  rw [← hd, ← hs]
  simpa only [List.forall₂_map_left_iff, List.forall₂_map_right_iff] using hiff

end Ranked

/-- info: 'Ranked.completion_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ranked.completion_loop

/-- info: 'Ranked.completion_of_refresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ranked.completion_of_refresh

/-- info: 'Ranked.completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ranked.completion
