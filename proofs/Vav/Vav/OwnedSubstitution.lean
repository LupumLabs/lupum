import Vav.Owned

open Aeneas Aeneas.Std Result ControlFlow WP vav_core

namespace Vav.Owned

/-- Cartesian replacements cannot refer to an owned binder or returned support. -/
structure Substitution (source target : Std.U8) (sigma : Slice owned.Pure) : Prop where
  bound : source.val ≤ 8
  arity : sigma.val.length = target.val
  coordinates : ∀ term ∈ sigma.val, PureScoped source.val term

def mapPure (sigma : Slice owned.Pure) (term : owned.Pure) : owned.Pure :=
  match term with
  | .Constant _ => term
  | .Parameter index => sigma.val[index.val]?.getD term

def mapBody (sigma : Slice owned.Pure) : owned.Body → owned.Body
  | .Pure term => .Pure (mapPure sigma term)
  | .CursorParity => .CursorParity

def mapProgram (source : Std.U8) (sigma : Slice owned.Pure) (program : owned.Program) : owned.Program :=
  { program with
    arity := source
    argument := mapPure sigma program.argument
    body := mapBody sigma program.body }

theorem pure_reindex {target : Std.U8} {sigma : Slice owned.Pure}
    (arity : sigma.val.length = target.val) (term : owned.Pure)
    (scope : PureScoped target.val term) :
    owned.reindex_pure term sigma = ok (.Ok (mapPure sigma term)) := by
  cases term with
  | Constant bit => rfl
  | Parameter index =>
    have hi : index.val < sigma.val.length := by simpa [arity, PureScoped] using scope
    simp [owned.reindex_pure, lift, core.slice.Slice.get,
      mapPure, List.getElem?_eq_getElem hi]

theorem substitution_loop (source : Std.U8) (sigma : Slice owned.Pure) :
    ∃ result, owned.check_substitution_loop source sigma 0#usize = ok result ∧
      (result = .Ok () ↔ ∀ term ∈ sigma.val, PureScoped source.val term) := by
  unfold owned.check_substitution_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat
    (inv := fun index => index.val ≤ sigma.val.length ∧
      ∀ j (hj : j < sigma.val.length), j < index.val → PureScoped source.val sigma.val[j])
    (measure := fun index => sigma.val.length - index.val)
  · intro index ⟨hi, prior⟩
    rw [owned.check_substitution_loop.body]
    by_cases hlt : index.val < sigma.val.length
    · have hn : index < Slice.len sigma := by simpa using hlt
      obtain ⟨term, ht, hv⟩ := spec_imp_exists (Slice.index_usize_spec sigma index hlt)
      simp only [if_pos hn, ht, bind_tc_ok]
      subst term
      have advance (valid : PureScoped source.val sigma.val[index.val]) :
          ((do let next ← index + 1#usize; ok (cont next)) :
            Result (ControlFlow Std.Usize (core.result.Result Unit owned.ReindexError))) ⦃
            fun r => match r with
              | .done result => result = .Ok () ↔ ∀ term ∈ sigma.val, PureScoped source.val term
              | .cont next => (next.val ≤ sigma.val.length ∧
                  ∀ j (hj : j < sigma.val.length), j < next.val → PureScoped source.val sigma.val[j]) ∧
                  sigma.val.length - next.val < sigma.val.length - index.val ⦄ := by
        obtain ⟨next, hn, hnv⟩ := spec_imp_exists
          (Usize.add_spec (x := index) (y := 1#usize) (by have := sigma.property; scalar_tac))
        rw [hn, bind_tc_ok]
        have hval : next.val = index.val + 1 := by simpa using hnv
        simp only [spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro j hj hjn
        by_cases old : j < index.val
        · exact prior j hj old
        · have same : j = index.val := by omega
          subst j
          exact valid
      cases he : sigma.val[index.val] with
      | Constant bit =>
        apply spec_mono (advance (by simp [he, PureScoped]))
        intro result h
        cases result <;> exact h
      | Parameter parameter =>
        by_cases bad : parameter ≥ source
        · simp only [if_pos bad, spec_ok]
          simp only [reduceCtorEq, false_iff]
          intro all
          have scope := all (.Parameter parameter) (by rw [← he]; exact List.getElem_mem hlt)
          exact (Nat.not_lt.mpr (by simpa using bad)) scope
        · simp only [if_neg bad]
          apply spec_mono (advance (by simpa [he, PureScoped] using bad))
          intro result h
          cases result <;> exact h
    · have hn : ¬ index < Slice.len sigma := by simpa using hlt
      simp only [if_neg hn, spec_ok, true_iff]
      intro term member
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp member
      exact prior j hj (by omega)
  · exact ⟨by simp, by simp⟩

theorem substitution_check (source target : Std.U8) (sigma : Slice owned.Pure) :
    ∃ result, owned.check_substitution source target sigma = ok result ∧
      (result = .Ok () ↔ Substitution source target sigma) := by
  by_cases bound : source.val ≤ 8
  · have hb : ¬ source > 8#u8 := by simpa using Nat.not_lt.mpr bound
    by_cases arity : sigma.val.length = target.val
    · have same : Slice.len sigma = UScalar.cast .Usize target :=
        UScalar.eq_of_val_eq (by simpa using arity)
      obtain ⟨result, hr, hs⟩ := substitution_loop source sigma
      refine ⟨result, by simp [owned.check_substitution, hb, lift, same, hr], ?_⟩
      exact hs.trans ⟨fun coordinates => ⟨bound, arity, coordinates⟩, fun h => h.coordinates⟩
    · refine ⟨.Err .TargetArity, by simp [owned.check_substitution, hb, lift, arity], ?_⟩
      simp only [reduceCtorEq, false_iff]
      exact fun h => arity h.arity
  · have hb : source > 8#u8 := by simpa using Nat.lt_of_not_ge bound
    refine ⟨.Err .SourceArity, by simp [owned.check_substitution, hb], ?_⟩
    simp only [reduceCtorEq, false_iff]
    exact fun h => bound h.bound

theorem mapPure_scoped {source target : Std.U8} {sigma : Slice owned.Pure}
    (substitution : Substitution source target sigma) {term : owned.Pure}
    (scope : PureScoped target.val term) : PureScoped source.val (mapPure sigma term) := by
  cases term with
  | Constant bit => trivial
  | Parameter index =>
    have hi : index.val < sigma.val.length := by simpa [substitution.arity, PureScoped] using scope
    simp only [mapPure, List.getElem?_eq_getElem hi, Option.getD_some]
    exact substitution.coordinates _ (List.getElem_mem hi)

theorem mapProgram_scoped {source : Std.U8} {sigma : Slice owned.Pure} {program : owned.Program}
    (substitution : Substitution source program.arity sigma) (scope : Scoped program) :
    Scoped (mapProgram source sigma program) := by
  refine ⟨substitution.bound, mapPure_scoped substitution scope.2.1, ?_⟩
  cases h : program.body with
  | Pure term => simpa [mapProgram, mapBody, h, BodyScoped] using
      mapPure_scoped substitution (by simpa [BodyScoped, h] using scope.2.2)
  | CursorParity => simp [mapProgram, mapBody, h, BodyScoped]

/-- The generated operation terminates and accepts exactly the scoped Cartesian maps. -/
theorem program_reindex (program : owned.Program) (scope : Scoped program)
    (source : Std.U8) (sigma : Slice owned.Pure) :
    ∃ result, owned.Program.reindex program source sigma = ok result ∧
      match result with
      | .Ok mapped => Substitution source program.arity sigma ∧ mapped = mapProgram source sigma program
      | .Err _ => ¬ Substitution source program.arity sigma := by
  obtain ⟨result, hr, hs⟩ := substitution_check source program.arity sigma
  cases result with
  | Ok value =>
    cases value
    have substitution := hs.mp rfl
    have first := pure_reindex substitution.arity program.argument scope.2.1
    refine ⟨.Ok (mapProgram source sigma program), ?_, substitution, rfl⟩
    unfold owned.Program.reindex
    simp only [hr, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, first]
    cases h : program.body with
    | Pure term =>
      have second := pure_reindex substitution.arity term (by simpa [BodyScoped, h] using scope.2.2)
      simp [h, second, mapProgram, mapBody]
    | CursorParity => simp [h, mapProgram, mapBody]
  | Err error =>
    refine ⟨.Err error, ?_, fun h => by have := hs.mpr h; cases this⟩
    simp [owned.Program.reindex, hr, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

theorem reindex_iff {program mapped : owned.Program} (scope : Scoped program)
    {source : Std.U8} {sigma : Slice owned.Pure} :
    owned.Program.reindex program source sigma = ok (.Ok mapped) ↔
      Substitution source program.arity sigma ∧ mapped = mapProgram source sigma program := by
  obtain ⟨result, hr, hs⟩ := program_reindex program scope source sigma
  cases result with
  | Ok output => simp only [hr, Result.ok.injEq, core.result.Result.Ok.injEq]; exact ⟨fun h => h ▸ hs,
      fun h => hs.2.trans h.2.symm⟩
  | Err error => simp only [hr, Result.ok.injEq, reduceCtorEq, false_iff]; exact fun h => hs h.1

theorem reindex_admitted {program mapped : owned.Program} (scope : Scoped program)
    {source : Std.U8} {sigma : Slice owned.Pure}
    (accepted : owned.Program.reindex program source sigma = ok (.Ok mapped)) :
    owned.Program.admit (quote mapped) = ok (.Ok mapped) := by
  obtain ⟨substitution, rfl⟩ := (reindex_iff scope).mp accepted
  exact admit_quote _ (mapProgram_scoped substitution scope)

end Vav.Owned

/-- info: 'Vav.Owned.Substitution' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Owned.Substitution

/-- info: 'Vav.Owned.mapPure' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Owned.mapPure

/-- info: 'Vav.Owned.mapBody' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Owned.mapBody

/-- info: 'Vav.Owned.mapProgram' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Owned.mapProgram

/-- info: 'Vav.Owned.pure_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Owned.pure_reindex

/-- info: 'Vav.Owned.substitution_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Owned.substitution_loop

/-- info: 'Vav.Owned.substitution_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Owned.substitution_check

/-- info: 'Vav.Owned.mapPure_scoped' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Owned.mapPure_scoped

/-- info: 'Vav.Owned.mapProgram_scoped' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Owned.mapProgram_scoped

/-- info: 'Vav.Owned.program_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Owned.program_reindex

/-- info: 'Vav.Owned.reindex_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Owned.reindex_iff

/-- info: 'Vav.Owned.reindex_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Owned.reindex_admitted
