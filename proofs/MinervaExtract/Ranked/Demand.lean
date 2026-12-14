import Ranked.Forest

/-!
# Generated demand snapshots

Every row reads its numeric root from one evaluated snapshot and caps it by
its own height. Refresh preserves the program and physical state; arbitrary
old numeric and demand scratch is overwritten within the checked dimensions.
-/

namespace Ranked

open Aeneas Aeneas.Std Result ControlFlow WP
open minerva.metis.ranked
open MinervaOrder.RankedForest

def demandValue (numeric : List ℕ) (row : RankedRow) : ℕ :=
  min row.height.val (numeric[row.demand.val]?.getD 0)

/-- The generated demand loop checks every row against the same numeric table. -/
theorem demand_forest (rows : Slice RankedRow) (numeric initial : Slice Std.U64)
    (same_length : initial.val.length = rows.val.length)
    (references : ∀ row ∈ rows.val, row.demand.val < numeric.val.length) :
    ∃ table, execution.evaluate_demands rows numeric initial = ok table ∧
      values table = rows.val.map (demandValue (values numeric)) := by
  let expected := rows.val.map (demandValue (values numeric))
  let inv := fun (p : Slice Std.U64 × Std.Usize) =>
    p.1.val.length = rows.val.length ∧ p.2.val ≤ rows.val.length ∧
    (values p.1).take p.2.val = expected.take p.2.val
  apply spec_imp_exists
  apply loop.spec_decr_nat
    (measure := fun p => rows.val.length - p.2.val) (inv := inv)
  · rintro ⟨table, index⟩ ⟨hlen, hindex, hprefix⟩
    dsimp at hlen hindex hprefix
    unfold execution.evaluate_demands_loop.body
    by_cases hlt : index.val < rows.val.length
    · have hi : index < Slice.len rows := by simpa using hlt
      simp only [hi, if_pos]
      obtain ⟨row, hrow, rfl⟩ := spec_imp_exists (Slice.index_usize_spec rows index hlt)
      have href := references rows.val[index.val] (List.getElem_mem hlt)
      obtain ⟨value, hvalue, rfl⟩ := spec_imp_exists
        (Slice.index_usize_spec numeric rows.val[index.val].demand href)
      obtain ⟨v, hv, rfl⟩ := spec_imp_exists
        (core.cmp.Ord.min.trait_default_U64.spec
          numeric.val[rows.val[index.val].demand.val] rows.val[index.val].height)
      obtain ⟨next, hnext, rfl⟩ := spec_imp_exists
        (Slice.update_spec table index
          (core.cmp.impls.OrdU64.min numeric.val[rows.val[index.val].demand.val]
            rows.val[index.val].height) (by simpa [Slice.length, hlen] using hlt))
      have hbound := Slice.length_ineq rows
      obtain ⟨index1, hindex1, hival⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
      have hival' : index1.val = index.val + 1 := by simpa using hival
      rw [hrow]
      simp only [bind_tc_ok]
      erw [hvalue]
      simp only [bind_tc_ok]
      erw [hv]
      simp only [bind_tc_ok]
      erw [hnext]
      simp only [bind_tc_ok]
      rw [hindex1]
      simp only [bind_tc_ok, spec_ok]
      refine ⟨⟨by simpa [Slice.set_val_eq] using hlen, by dsimp; omega, ?_⟩, by scalar_tac⟩
      dsimp
      rw [hival']
      simp only [values, Slice.set_val_eq, List.map_set]
      rw [List.take_add_one, List.take_set_of_le (by omega),
        List.getElem?_set_self (by simpa [hlen] using hlt)]
      erw [hprefix]
      rw [List.take_add_one]
      simp [expected, demandValue, values, List.getElem?_eq_getElem hlt,
        Nat.min_comm]
      erw [List.getElem?_eq_getElem href]
      rfl
    · have hi : ¬index < Slice.len rows := by simpa using hlt
      simp only [hi, ite_false, spec_ok]
      have hk : index.val = rows.val.length := by omega
      have ht : (values table).take rows.val.length = values table :=
        List.take_of_length_le (by simp [values, hlen])
      have he : expected.take rows.val.length = expected :=
        List.take_of_length_le (by simp [expected])
      simpa only [hk, ht, he] using hprefix
  · exact ⟨same_length, by simp, by simp [values]⟩

/-- This describes the lowered mutation, including the fields it leaves unchanged. -/
theorem refresh_demand (self : execution.RankedExecution) (result : List ℕ)
    (numeric_length : self.numeric.val.length = self.program.«syntax».numeric.val.length)
    (demand_length : self.demand.val.length = self.program.«syntax».rows.val.length)
    (checked : scan (MinervaOrder.RankedForest.Numeric.eval (state (alloc.vec.Vec.deref self.values)))
      (self.program.«syntax».numeric.val.map numericOf) [] = some result)
    (references : ∀ row ∈ self.program.«syntax».rows.val, row.demand.val < result.length) :
    ∃ next, execution.RankedExecution.refresh_demand self = ok next ∧
      next.program = self.program ∧ next.values = self.values ∧ next.guards = self.guards ∧
      next.numeric.val.map (·.val) = result ∧
      next.demand.val.map (·.val) = self.program.«syntax».rows.val.map (demandValue result) := by
  obtain ⟨numeric, hnumeric, hvalues⟩ := numeric_forest self.program.«syntax».numeric
    (alloc.vec.Vec.deref self.values) (alloc.vec.Vec.deref self.numeric) numeric_length result checked
  have hlen : numeric.val.length = result.length := by
    have := congrArg List.length hvalues
    simpa [values] using this
  obtain ⟨demand, hdemand, hdemands⟩ := demand_forest self.program.«syntax».rows numeric
    (alloc.vec.Vec.deref self.demand) demand_length (fun row hr => hlen ▸ references row hr)
  refine ⟨{ self with
    numeric := ⟨numeric.val, numeric.property⟩
    demand := ⟨demand.val, demand.property⟩ }, ?_, rfl, rfl, rfl, hvalues, ?_⟩
  · unfold execution.RankedExecution.refresh_demand
    simp only [alloc.vec.Vec.deref_mut, bind_tc_ok, lift]
    change (do
      let numeric ← execution.evaluate_numeric_forest self.program.«syntax».numeric
        (alloc.vec.Vec.deref self.values) (alloc.vec.Vec.deref self.numeric)
      let demand ← execution.evaluate_demands self.program.«syntax».rows numeric
        (alloc.vec.Vec.deref self.demand)
      ok { self with
        numeric := ⟨numeric.val, numeric.property⟩
        demand := ⟨demand.val, demand.property⟩ }) = _
    rw [hnumeric]
    simp only [bind_tc_ok]
    rw [hdemand]
    rfl
  · change values demand = _
    simpa only [hvalues] using hdemands

end Ranked

/-- info: 'Ranked.demand_forest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ranked.demand_forest

/-- info: 'Ranked.refresh_demand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ranked.refresh_demand
