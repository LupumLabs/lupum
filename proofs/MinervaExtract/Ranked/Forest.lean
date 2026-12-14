import Ranked.Nodes

/-! In-place table evaluation preserves the decoded prefix and consumes one node per iteration. -/

namespace Ranked

open Aeneas Aeneas.Std Result ControlFlow WP
open MinervaOrder.RankedForest
open minerva.metis.ranked

private theorem lookup_extend {α : Type*} {prior : List α} {i : ℕ} {v : α}
    (h : prior[i]? = some v) (tail : List α) : (prior ++ tail)[i]? = some v := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
  exact h

private theorem numeric_extend {n : ℕ} (seed : Fin n → ℕ)
    (node : MinervaOrder.RankedForest.Numeric) (prior tail : List ℕ) (v : ℕ)
    (h : node.eval seed prior = some v) : node.eval seed (prior ++ tail) = some v := by
  cases node with
  | constant _ | coordinate _ => exact h
  | min a b | max a b | satAdd a b cap =>
    cases ha : prior[a]? with
    | none => simp [MinervaOrder.RankedForest.Numeric.eval, ha] at h
    | some av =>
      cases hb : prior[b]? with
      | none => simp [MinervaOrder.RankedForest.Numeric.eval, hb] at h
      | some bv =>
        simpa only [MinervaOrder.RankedForest.Numeric.eval, ha, hb, lookup_extend ha tail,
          lookup_extend hb tail] using h

private theorem guard_extend (numeric : List ℕ) (node : Boolean)
    (prior tail : List Bool) (v : Bool) (h : node.eval numeric prior = some v) :
    node.eval numeric (prior ++ tail) = some v := by
  cases node with
  | constant _ | le _ _ | eq _ _ => exact h
  | not a =>
    cases ha : prior[a]? with
    | none => simp [Boolean.eval, ha] at h
    | some av => simpa only [Boolean.eval, ha, lookup_extend ha tail] using h
  | and a b | or a b =>
    cases ha : prior[a]? with
    | none => simp [Boolean.eval, ha] at h
    | some av =>
      cases hb : prior[b]? with
      | none => simp [Boolean.eval, hb] at h
      | some bv => simpa only [Boolean.eval, ha, hb, lookup_extend ha tail, lookup_extend hb tail] using h


private theorem forest_loop {α β γ : Type} (nodes : Slice α) (initial : Slice β)
    (denote : β → γ) (eval : α → Slice β → Result β)
    (reference : α → List γ → Option γ)
    (body : Slice β → Std.Usize → Result (ControlFlow (Slice β × Std.Usize) (Slice β)))
    (body_eq : ∀ table index, body table index = do
      if index < Slice.len nodes then
        let node ← Slice.index_usize nodes index
        let value ← eval node table
        let next ← Slice.update table index value
        let index1 ← index + 1#usize
        ok (cont (next, index1))
      else ok (done table))
    (realizes : ∀ node table count value,
      reference node ((table.val.map denote).take count) = some value →
      ∃ result, eval node table = ok result ∧ denote result = value)
    (same_length : initial.val.length = nodes.val.length)
    (result : List γ) (checked : scan reference nodes.val [] = some result) :
    ∃ table, loop (fun p => body p.1 p.2) (initial, 0#usize) = ok table ∧
      table.val.map denote = result := by
  let inv := fun (p : Slice β × Std.Usize) =>
    p.1.val.length = nodes.val.length ∧ p.2.val ≤ nodes.val.length ∧
    scan reference (nodes.val.drop p.2.val) ((p.1.val.map denote).take p.2.val) = some result
  apply spec_imp_exists
  apply loop.spec_decr_nat
    (measure := fun p => nodes.val.length - p.2.val) (inv := inv)
  · rintro ⟨table, index⟩ ⟨hlen, hindex, hscan⟩
    dsimp at hlen hindex hscan
    rw [body_eq]
    by_cases hlt : index.val < nodes.val.length
    · have hi : index < Slice.len nodes := by simpa using hlt
      simp only [hi, if_pos]
      rw [List.drop_eq_getElem_cons hlt, scan] at hscan
      cases he : reference nodes.val[index.val] ((table.val.map denote).take index.val) with
      | none => erw [he] at hscan; contradiction
      | some value =>
        have hrest : scan reference (nodes.val.drop (index.val + 1))
            ((table.val.map denote).take index.val ++ [value]) = some result := by
          erw [he] at hscan
          exact hscan
        obtain ⟨v, hv, hval⟩ := realizes _ table index.val value he
        obtain ⟨node, hnode, rfl⟩ := spec_imp_exists (Slice.index_usize_spec nodes index hlt)
        obtain ⟨next, hnext, rfl⟩ := spec_imp_exists
          (Slice.update_spec table index v (by simpa [Slice.length, hlen] using hlt))
        have bound := Slice.length_ineq nodes
        obtain ⟨index1, hindex1, hival⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
        have hival' : index1.val = index.val + 1 := by simpa using hival
        rw [hnode]
        simp only [bind_tc_ok]
        erw [hv]
        simp only [bind_tc_ok]
        rw [hnext]
        simp only [bind_tc_ok]
        rw [hindex1]
        simp only [bind_tc_ok, spec_ok]
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · simpa [Slice.set_val_eq] using hlen
        · dsimp
          scalar_tac
        · dsimp
          rw [hival']
          simp only [Slice.set_val_eq, List.map_set]
          rw [List.take_add_one, List.take_set_of_le (by omega),
            List.getElem?_set_self (by simpa [hlen] using hlt)]
          simpa only [hval, Option.toList_some] using hrest
        · scalar_tac
    · have hi : ¬ index < Slice.len nodes := by simpa using hlt
      simp only [hi, ite_false, spec_ok]
      have hk : index.val = nodes.val.length := by omega
      have ht : (table.val.map denote).take nodes.val.length = table.val.map denote :=
        List.take_of_length_le (by simp [hlen])
      simpa only [hk, List.drop_length, scan, ht, Option.some.injEq] using hscan
  · exact ⟨same_length, by simp, by simpa using checked⟩

private theorem scan_input {α β γ : Type*} (f : α → β)
    (eval : β → List γ → Option γ) (nodes : List α) (prior : List γ) :
    scan (fun node => eval (f node)) nodes prior = scan eval (nodes.map f) prior := by
  induction nodes generalizing prior with
  | nil => rfl
  | cons head tail ih => simp [scan, ih]

/-- The generated numeric loop realizes the checked prefix scan, regardless of scratch contents. -/
theorem numeric_forest (nodes : Slice Numeric) (seed initial : Slice Std.U64)
    (same_length : initial.val.length = nodes.val.length) (result : List ℕ)
    (checked : scan (MinervaOrder.RankedForest.Numeric.eval (state seed))
      (nodes.val.map numericOf) [] = some result) :
    ∃ table, execution.evaluate_numeric_forest nodes seed initial = ok table ∧ values table = result := by
  apply forest_loop nodes initial (·.val) (fun node table => execution.evaluate_numeric node seed table)
    (fun node => (numericOf node).eval (state seed))
    (execution.evaluate_numeric_forest_loop.body nodes seed) (fun _ _ => rfl)
  · intro node table count value h
    apply evaluate_numeric node seed table value
    have he := numeric_extend (state seed) (numericOf node)
      ((values table).take count) ((values table).drop count) value h
    simpa only [List.take_append_drop] using he
  · exact same_length
  · simpa only [scan_input] using checked

/-- Guards use the numeric snapshot and overwrite only their evaluated prefix. -/
theorem guard_forest (nodes : Slice Guard) (numeric : Slice Std.U64) (initial : Slice Bool)
    (same_length : initial.val.length = nodes.val.length) (result : List Bool)
    (checked : scan (Boolean.eval (values numeric)) (nodes.val.map guardOf) [] = some result) :
    ∃ table, execution.evaluate_guard_forest nodes numeric initial = ok table ∧ table.val = result := by
  have h := forest_loop nodes initial id (fun node table => execution.evaluate_guard node numeric table)
    (fun node => (guardOf node).eval (values numeric))
    (execution.evaluate_guard_forest_loop.body nodes numeric) (fun _ _ => rfl) ?_
    same_length result (by simpa only [scan_input] using checked)
  · simpa only [execution.evaluate_guard_forest, execution.evaluate_guard_forest_loop, List.map_id] using h
  · intro node table count value he
    refine ⟨value, evaluate_guard node numeric table value ?_, rfl⟩
    have extended := guard_extend (values numeric) (guardOf node)
      (table.val.take count) (table.val.drop count) value (by simpa only [List.map_id] using he)
    simpa only [List.take_append_drop] using extended

/-- Decoding the machine nodes fixes the tree meaning of every numeric result. -/
theorem numeric_forest_decode (nodes : Slice Numeric) (seed initial : Slice Std.U64)
    (same_length : initial.val.length = nodes.val.length)
    (trees : List (MinervaOrder.EnvelopeExpr.Expr (Fin seed.val.length)))
    (decoded : scan (MinervaOrder.RankedForest.Numeric.decode seed.val.length)
      (nodes.val.map numericOf) [] = some trees) :
    ∃ table, execution.evaluate_numeric_forest nodes seed initial = ok table ∧
      values table = trees.map (·.eval (state seed)) := by
  apply numeric_forest nodes seed initial same_length
  rw [numeric_eval_decode, decoded]
  rfl

/-- Generated guard evaluation agrees with decoded trees over the same numeric snapshot. -/
theorem guard_forest_decode (nodes : Slice Guard) (seed numeric : Slice Std.U64)
    (initial : Slice Bool) (same_length : initial.val.length = nodes.val.length)
    (numbers : List (MinervaOrder.EnvelopeExpr.Expr (Fin seed.val.length)))
    (snapshot : values numeric = numbers.map (·.eval (state seed)))
    (trees : List (MinervaOrder.RankedProgram.Guard (Fin seed.val.length)))
    (decoded : scan (Boolean.decode numbers) (nodes.val.map guardOf) [] = some trees) :
    ∃ table, execution.evaluate_guard_forest nodes numeric initial = ok table ∧
      table.val = trees.map (·.eval (state seed)) := by
  apply guard_forest nodes numeric initial same_length
  rw [snapshot, boolean_eval_decode, decoded]
  rfl

end Ranked

/-- info: 'Ranked.numeric_forest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ranked.numeric_forest

/-- info: 'Ranked.guard_forest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ranked.guard_forest

/-- info: 'Ranked.numeric_forest_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ranked.numeric_forest_decode

/-- info: 'Ranked.guard_forest_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Ranked.guard_forest_decode
