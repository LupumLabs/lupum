import NameWorld.Validation

/-! The generated loops refine finite scans, including typed refusal and remaining work. -/

namespace NameWorld

open Aeneas Aeneas.Std Result ControlFlow WP
open name_world
open MinervaOrder.NameConstraints

def decoded (n : ℕ) : name_world.Atom → Except EvaluationError (MinervaOrder.NameConstraints.Atom (Fin n))
  | .Equal a b =>
    if ha : a.val < n then
      if hb : b.val < n then .ok (.equal ⟨a.val, ha⟩ ⟨b.val, hb⟩) else .error (.Name b)
    else .error (.Name a)
  | .Distinct a b =>
    if ha : a.val < n then
      if hb : b.val < n then .ok (.distinct ⟨a.val, ha⟩ ⟨b.val, hb⟩) else .error (.Name b)
    else .error (.Name a)

def erase {α β E : Type} (f : α → β) : core.result.Result α E → Except E β
  | .Ok a => .ok (f a)
  | .Err e => .error e

def atomValue (rows : Rows) (valid : Validated rows) (a : name_world.Atom) : Except EvaluationError Bool :=
  (decoded rows.val.length a).map (table rows valid).atom

theorem atom (rows : Rows) (valid : Validated rows) (a : name_world.Atom) :
    ∃ r, World.atom rows a = ok r ∧ erase id r = atomValue rows valid a := by
  cases a with
  | Equal left right | Distinct left right =>
    simp only [World.atom, bind_tc_ok]
    dsimp!
    by_cases hl : left.val < rows.val.length
    · by_cases hr : right.val < rows.val.length
      · have hrv : right.val < rows.val[left.val].val.length := by
          rw [valid.shape ⟨_, hl⟩]; exact hr
        have hl' : ¬left ≥ Slice.len rows := by simpa using hl
        have hr' : ¬right ≥ Slice.len rows := by simpa using hr
        simp only [hl', hr', ite_false, slice_index rows left hl, bind_tc_ok,
          vec_index _ right hrv, relation_eq]
        exact ⟨_, rfl, by simp [erase, atomValue, decoded, Except.map, hl, hr, Table.atom, table, cell, comparison]⟩
      · have hl' : ¬left ≥ Slice.len rows := by simpa using hl
        have hr' : right ≥ Slice.len rows := by simpa using hr
        simp only [hl', hr', ite_false, ite_true]
        exact ⟨_, rfl, by simp [erase, atomValue, decoded, Except.map, hl, hr]⟩
    · have hl' : left ≥ Slice.len rows := by simpa using hl
      simp only [hl', ite_true]
      exact ⟨_, rfl, by simp [erase, atomValue, decoded, Except.map, hl]⟩

def clauseModel (value : name_world.Atom → Except EvaluationError Bool) :
    List name_world.Atom → ℕ → Bool → Except EvaluationError (Bool × ℕ)
  | [], remaining, enabled => .ok (enabled, remaining)
  | a :: rest, remaining, enabled =>
    if remaining = 0 then .error .WorkBudget else
      match value a with
      | .error e => .error e
      | .ok forced => clauseModel value rest (remaining - 1) (enabled && forced)

def guardModel (value : name_world.Atom → Except EvaluationError Bool) :
    List name_world.Clause → ℕ → Bool → Except EvaluationError Bool
  | [], _, enabled => .ok enabled
  | c :: rest, remaining, enabled =>
    if remaining = 0 then .error .WorkBudget else
      match clauseModel value c.atoms.val (remaining - 1) true with
      | .error e => .error e
      | .ok (forced, remaining') => guardModel value rest remaining' (enabled || forced)

theorem clause (rows : Rows) (valid : Validated rows) (atoms : Slice name_world.Atom)
    (remaining : Std.Usize) :
    ∃ r, World.clause rows atoms remaining = ok r ∧
      erase (fun p => (p.1, p.2.val)) r = clauseModel (atomValue rows valid) atoms.val remaining.val true := by
  let target := clauseModel (atomValue rows valid) atoms.val remaining.val true
  let inv := fun p : Std.Usize × Bool × Std.Usize => p.2.2.val ≤ atoms.val.length ∧
    clauseModel (atomValue rows valid) (atoms.val.drop p.2.2.val) p.1.val p.2.1 = target
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun p => atoms.val.length - p.2.2.val)
  · rintro ⟨remaining, enabled, i⟩ ⟨hi, hm⟩
    dsimp at hi hm ⊢
    rw [World.clause_loop.body]
    by_cases hlt : i.val < atoms.val.length
    · have hi' : i < Slice.len atoms := by simpa using hlt
      simp only [hi', ite_true]
      rw [List.drop_eq_getElem_cons hlt, clauseModel] at hm
      by_cases hz : remaining = 0#usize
      · simp only [hz, ite_true, spec_ok]
        simpa [hz, erase] using hm
      · have hz' : remaining.val ≠ 0 := by simpa using hz
        simp only [hz, ite_false]
        simp only [hz', ite_false] at hm
        obtain ⟨rem, hrem, hv⟩ := spec_imp_exists
          (Std.Usize.sub_spec (x := remaining) (y := 1#usize) (by scalar_tac))
        have hv' : rem.val = remaining.val - 1 := by simpa using hv.1
        obtain ⟨r, hr, hp⟩ := atom rows valid atoms.val[i.val]
        rw [hrem]
        simp only [bind_tc_ok, slice_index atoms i hlt]
        erw [hr]
        simp only [bind_tc_ok]
        cases r with
        | Err e =>
          simp only [erase] at hp
          erw [← hp] at hm
          simpa only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame, core.convert.FromSame.from, spec_ok, erase] using hm
        | Ok forced =>
          simp only [erase, id_eq] at hp
          erw [← hp] at hm
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
          obtain ⟨next, hnext, hn⟩ := spec_imp_exists
            (Std.Usize.add_spec (x := i) (y := 1#usize) (by have := Slice.length_ineq atoms; scalar_tac))
          have hn' : next.val = i.val + 1 := by simpa using hn
          rw [hnext]
          simp only [bind_tc_ok, spec_ok]
          dsimp! only [inv]
          exact ⟨⟨by omega, by simpa only [hn', hv'] using hm⟩, by omega⟩
    · have hi' : ¬i < Slice.len atoms := by simpa using hlt
      simp only [hi', ite_false, spec_ok]
      have he : i.val = atoms.val.length := by omega
      simpa only [he, List.drop_length, clauseModel, erase] using hm
  · exact ⟨by simp, by simp [target]⟩

theorem evaluate (rows : Rows) (valid : Validated rows) (clauses : Slice name_world.Clause)
    (remaining : Std.Usize) :
    ∃ r, World.evaluate ⟨rows⟩ clauses remaining = ok r ∧
      erase id r = guardModel (atomValue rows valid) clauses.val remaining.val false := by
  let target := guardModel (atomValue rows valid) clauses.val remaining.val false
  let inv := fun p : Std.Usize × Bool × Std.Usize => p.2.2.val ≤ clauses.val.length ∧
    guardModel (atomValue rows valid) (clauses.val.drop p.2.2.val) p.1.val p.2.1 = target
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun p => clauses.val.length - p.2.2.val)
  · rintro ⟨remaining, enabled, i⟩ ⟨hi, hm⟩
    dsimp at hi hm ⊢
    rw [World.guard_loop.body]
    by_cases hlt : i.val < clauses.val.length
    · have hi' : i < Slice.len clauses := by simpa using hlt
      simp only [hi', ite_true]
      rw [List.drop_eq_getElem_cons hlt, guardModel] at hm
      by_cases hz : remaining = 0#usize
      · simp only [hz, ite_true, spec_ok]
        simpa [hz, erase] using hm
      · have hz' : remaining.val ≠ 0 := by simpa using hz
        simp only [hz, ite_false]
        simp only [hz', ite_false] at hm
        obtain ⟨rem, hrem, hv⟩ := spec_imp_exists
          (Std.Usize.sub_spec (x := remaining) (y := 1#usize) (by scalar_tac))
        have hv' : rem.val = remaining.val - 1 := by simpa using hv.1
        obtain ⟨r, hr, hp⟩ := clause rows valid (alloc.vec.Vec.deref clauses.val[i.val].atoms) rem
        rw [hrem]
        simp only [bind_tc_ok, slice_index clauses i hlt]
        erw [hr]
        simp only [bind_tc_ok]
        have hp' : erase (fun p => (p.1, p.2.val)) r =
            clauseModel (atomValue rows valid) clauses.val[i.val].atoms.val (remaining.val - 1) true := by
          simpa only [hv', alloc.vec.Vec.deref] using hp
        erw [← hp'] at hm
        cases r with
        | Err e =>
          simpa only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            core.convert.FromSame, core.convert.FromSame.from, spec_ok, erase] using hm
        | Ok pair =>
          rcases pair with ⟨forced, rest⟩
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
          dsimp!
          obtain ⟨next, hnext, hn⟩ := spec_imp_exists
            (Std.Usize.add_spec (x := i) (y := 1#usize) (by have := Slice.length_ineq clauses; scalar_tac))
          have hn' : next.val = i.val + 1 := by simpa using hn
          rw [hnext]
          simp only [bind_tc_ok, spec_ok]
          dsimp! only [inv]
          exact ⟨⟨by omega, by simpa only [hn', erase] using hm⟩, by omega⟩
    · have hi' : ¬i < Slice.len clauses := by simpa using hlt
      simp only [hi', ite_false, spec_ok]
      have he : i.val = clauses.val.length := by omega
      simpa only [he, List.drop_length, guardModel, erase, id_eq] using hm
  · exact ⟨by simp, by simp [target]⟩

end NameWorld

/-- info: 'NameWorld.atom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NameWorld.atom

/-- info: 'NameWorld.clause' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NameWorld.clause

/-- info: 'NameWorld.evaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NameWorld.evaluate
