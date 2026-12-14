import Vav.IndexedSubstitution
import Vav.Proofs

/-! The extracted evaluator reads exactly the retained label/capture context. -/

namespace Vav.Evaluation

open Aeneas Aeneas.Std Result vav_core Indexed

structure Captures {arity : Nat} (values : Env arity) (captures : Slice Bool) : Prop where
  count : captures.val.length = arity
  entry : ∀ slot : Fin arity, captures.val[slot.val]? = some (lookup slot values)

theorem Captures.unique {arity : Nat} {values other : Indexed.Env arity} {captures : Slice Bool}
    (left : Captures values captures) (right : Captures other captures) : values = other := by
  apply Indexed.Env.ext
  intro slot
  exact Option.some.inj ((left.entry slot).symm.trans (right.entry slot))

theorem evaluate {arity : Nat} {term : core.Term} {indexed : Indexed.Term (arity + 1)}
    (encoding : Encodes term indexed) (values : Env arity) (captures : Slice Bool)
    (agree : Captures values captures) (head : Bool) :
    core.evaluate term head captures = ok (Indexed.eval indexed (head, values)) := by
  induction encoding with
  | literal value => rw [core.evaluate]; rfl
  | parameter index bound =>
      rcases Nat.eq_zero_or_pos index.val with zero | positive
      · have slot : (⟨index.val, bound⟩ : Fin (arity + 1)) = 0 := Fin.ext zero
        simp only [Indexed.eval, slot, lookup, Fin.cases_zero]
        simp only [core.evaluate, zero]
      · let previous := index.val - 1
        have successor : index.val = Nat.succ previous := by omega
        let slot : Fin arity := ⟨previous, by omega⟩
        obtain ⟨offset, subtracted, offsetValue⟩ := WP.spec_imp_exists
          (Usize.sub_spec (x := index) (y := 1#usize) (by scalar_tac))
        have offsetEq : offset.val = previous := by scalar_tac
        have inBounds : offset.val < captures.length := by
          change offset.val < captures.val.length
          rw [agree.count, offsetEq]
          exact slot.isLt
        obtain ⟨value, fetched, valueEq⟩ := WP.spec_imp_exists
          (Slice.index_usize_spec captures offset inBounds)
        have entry := agree.entry slot
        have valueLookup : value = lookup slot values := by
          rw [valueEq]
          have fetchedEntry : captures.val[offset.val]? = some (lookup slot values) := by
            simpa only [offsetEq] using entry
          simpa only [List.getElem?_eq_getElem inBounds, Option.some.injEq] using fetchedEntry
        have slotEq : (⟨index.val, bound⟩ : Fin (arity + 1)) = slot.succ :=
          Fin.ext successor
        simp only [Indexed.eval, slotEq, lookup, Fin.cases_succ]
        simp only [core.evaluate, successor, subtracted, bind_tc_ok, fetched, valueLookup]
  | conditional _ _ _ ihc ihy ihn =>
      simp only [core.evaluate, ihc, bind_tc_ok, Indexed.eval]
      split <;> assumption

private theorem evaluate_closed (term : core.Term) (scope : targetScoped 0 term) (head : Bool)
    (captures : Slice Bool) (inputs : Nat → Bool) :
    core.evaluate term head captures = ok (targetMeaning term inputs) := by
  induction term with
  | Literal value => rw [core.evaluate]; rfl
  | Parameter index => simp [targetScoped] at scope
  | Choose condition yes no ihc ihy ihn =>
      simp only [core.evaluate, ihc scope.1, bind_tc_ok, targetMeaning]
      split <;> [exact ihy scope.2.1; exact ihn scope.2.2]

private theorem evaluate_captures (term : core.Term) (head : Bool) (captures : Slice Bool)
    (scope : targetScoped (captures.val.length + 1) term) :
    core.evaluate term head captures = ok (targetMeaning term
      (fun index => if index = 0 then head else (captures.val[index - 1]?).getD false)) := by
  let numbered := fun (index : Nat) => (captures.val[index]?).getD false
  let values := Env.ofInputs captures.val.length numbered
  have agree : Vav.Evaluation.Captures values captures := by
    constructor
    · rfl
    · intro slot
      simp only [values, lookup_ofInputs, numbered]
      simp
  have run := Vav.Evaluation.evaluate (ofScoped_encodes term scope) values captures agree head
  rw [run]
  congr 1
  apply (meaning_corresponds (ofScoped_encodes term scope) ?_).symm
  intro slot
  refine Fin.cases ?_ (fun tail => ?_) slot
  · rfl
  · simp [lookup, values, lookup_ofInputs, numbered]

/-- Arity refusal precedes evaluation, including for arbitrary generated terms. -/
theorem apply_refusal (lowered : term.Term) (inputs : Slice Bool)
    (mismatch : Slice.len inputs ≠ lowered.arity) :
    apply_term lowered inputs = ok (.Err ⟨lowered.arity, Slice.len inputs⟩) := by
  simp [apply_term, term.Term.apply, mismatch]

/-- The runtime argument slice supplies every slot of the admitted term. -/
theorem apply_meaning (lowered : term.Term) (inputs : Slice Bool)
    (scope : targetScoped lowered.arity.val lowered.body) (count : Slice.len inputs = lowered.arity) :
    apply_term lowered inputs =
      ok (.Ok (targetMeaning lowered.body (fun index => (inputs.val[index]?).getD false))) := by
  cases inputs with
  | mk values bounded =>
    cases values with
    | nil =>
      have empty : lowered.arity.val = 0 := by
        have := congrArg UScalar.val count
        simpa [Slice.len] using this.symm
      simp only [apply_term, term.Term.apply, term.Term.evaluate, count, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte,
        core.slice.Slice.is_empty, Slice.length, List.length_nil, decide_true, bind_tc_ok]
      rw [evaluate_closed lowered.body (empty ▸ scope) false _ (fun index => ([] : List Bool)[index]?.getD false)]
      rfl
    | cons head tail =>
      have countVal : tail.length + 1 = lowered.arity.val := by
        simpa using congrArg UScalar.val count
      let captures : Slice Bool := ⟨tail, by simp only [List.length_cons] at bounded; omega⟩
      have run := evaluate_captures lowered.body head captures (by simpa [captures, countVal] using scope)
      have meaning : (fun index => if index = 0 then head else (tail[index - 1]?).getD false) =
          (fun index => ((head :: tail)[index]?).getD false) := by
        funext index
        cases index <;> simp
      simp only [apply_term, term.Term.apply, term.Term.evaluate, count, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte,
        core.slice.Slice.is_empty, Slice.length, List.length_cons, Nat.add_eq_zero_iff,
        Nat.one_ne_zero, and_false, decide_false, bind_tc_ok]
      simp only [Slice.index_usize, Slice.getElem?_Usize_eq,
        UScalar.ofNatCore_val_eq, List.getElem?_cons_zero, bind_tc_ok]
      simp only [Slice.index_SliceIndexRangeFromUsizeSliceInst,
        core.slice.index.SliceIndexRangeFromUsizeSlice.index, UScalar.ofNatCore_val_eq,
        Slice.length, List.length_cons, Nat.le_add_left, ↓reduceIte, Slice.drop,
        List.drop_succ_cons, List.drop_zero, bind_tc_ok]
      change (do let value ← core.evaluate lowered.body head captures
                 ok (.Ok value : core.result.Result Bool term.ArityError)) = _
      rw [run]
      simp only [captures, meaning, bind_tc_ok]

/-- Lowering and application preserve the admitted source's meaning. -/
theorem lower_apply_source (source : program.Program) (inputs : Slice Bool)
    (scope : sourceScoped source.arity.val source.body) (count : Slice.len inputs = source.arity) :
    (do let lowered ← lower_source source; apply_term lowered inputs) =
      ok (.Ok (sourceMeaning source.body (fun index => (inputs.val[index]?).getD false))) := by
  obtain ⟨body, lowered, ⟨scopePreserved, _⟩, meaning⟩ := WP.spec_imp_exists (lower_spec source.body)
  simp only [lower_source, program.Program.lower, term.Term.lower, lowered, bind_tc_ok]
  rw [apply_meaning ⟨source.arity, body⟩ inputs (scopePreserved source.arity.val scope) count, meaning]

end Vav.Evaluation

/-- info: 'Vav.Evaluation.Captures' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Evaluation.Captures

/-- info: 'Vav.Evaluation.evaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Evaluation.evaluate

/-- info: 'Vav.Evaluation.Captures.unique' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Evaluation.Captures.unique

/-- info: 'Vav.Evaluation.apply_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Evaluation.apply_refusal

/-- info: 'Vav.Evaluation.apply_meaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Evaluation.apply_meaning

/-- info: 'Vav.Evaluation.lower_apply_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Evaluation.lower_apply_source
