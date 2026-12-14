import Desc.Admission

open Aeneas Aeneas.Std Result ControlFlow Error WP
open affectio

namespace Desc

def coordinateFits (arity : Nat) : desc.Term → Bool
  | .Constant _ => true
  | .Axis axis => axis.val < arity
  | .Last | .Witness | .Allowance => false

/-- One pure source coordinate per target coordinate. -/
structure Substitution (source target : Std.Usize) (sigma : Slice desc.Term) : Prop where
  arity : sigma.val.length = target.val
  coordinates : ∀ term ∈ sigma.val, coordinateFits source.val term = true

def reindexTerm (sigma : Slice desc.Term) (term : desc.Term) : desc.Term :=
  match term with
  | .Axis axis => sigma.val[axis.val]?.getD term
  | _ => term

def reindexStep (sigma : Slice desc.Term) (step : desc.Step) : desc.Step :=
  { step with term := reindexTerm sigma step.term }

theorem term_reindex (term : desc.Term) (sigma : Slice desc.Term) :
    desc.Term.reindex term sigma = ok (reindexTerm sigma term) := by
  cases term <;> simp [desc.Term.reindex, reindexTerm, slice_get]
  split <;> simp_all

theorem substitution_body (source : Std.Usize) (sigma : Slice desc.Term)
    (index : Std.Usize) (hi : index.val < sigma.val.length) :
    desc.substitution_fits_loop.body source sigma true index = (do
      let next ← index + 1#usize
      ok (cont (coordinateFits source.val sigma.val[index.val], next))) := by
  have hn : index < Slice.len sigma := by simpa using hi
  obtain ⟨term, ht, rfl⟩ := spec_imp_exists (Slice.index_usize_spec sigma index hi)
  simp only [desc.substitution_fits_loop.body, if_pos hn, if_true, ht, bind_tc_ok]
  cases sigma.val[index.val] <;> simp [coordinateFits]

theorem substitution_loop (source : Std.Usize) (sigma : Slice desc.Term)
    (fits : Bool) (index : Std.Usize) (hi : index.val ≤ sigma.val.length) :
    desc.substitution_fits_loop source sigma fits index =
      ok (fits && (sigma.val.drop index.val).all (coordinateFits source.val)) := by
  suffices ∃ result, desc.substitution_fits_loop source sigma fits index = ok result ∧
      result = (fits && (sigma.val.drop index.val).all (coordinateFits source.val)) by
    obtain ⟨_, h, rfl⟩ := this
    exact h
  unfold desc.substitution_fits_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat
    (inv := fun (fit, pos) => pos.val ≤ sigma.val.length ∧
      (fit && (sigma.val.drop pos.val).all (coordinateFits source.val)) =
        (fits && (sigma.val.drop index.val).all (coordinateFits source.val)))
    (measure := fun (_, pos) => sigma.val.length - pos.val)
  · rintro ⟨fit, pos⟩ ⟨hpos, hfit⟩
    dsimp only at hpos hfit ⊢
    by_cases hlt : pos.val < sigma.val.length
    · cases fit with
      | false =>
        have hn : pos < Slice.len sigma := by simpa using hlt
        simpa [desc.substitution_fits_loop.body, hn, spec_ok] using hfit
      | true =>
        rw [substitution_body source sigma pos hlt]
        obtain ⟨next, hn, hnv⟩ := spec_imp_exists
          (Usize.add_spec (x := pos) (y := 1#usize) (by have := sigma.property; scalar_tac))
        rw [hn, bind_tc_ok]
        have hval : next.val = pos.val + 1 := by simpa using hnv
        change (next.val ≤ sigma.val.length ∧ _ = _) ∧
          sigma.val.length - next.val < sigma.val.length - pos.val
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [Bool.true_and, List.drop_eq_getElem_cons hlt, List.all_cons] at hfit
        rw [hval]
        exact hfit
    · have hn : ¬ pos < Slice.len sigma := by simpa using hlt
      simpa [desc.substitution_fits_loop.body, hn, spec_ok,
        List.drop_of_length_le (by omega : sigma.val.length ≤ pos.val)] using hfit
  · exact ⟨hi, rfl⟩

/-- Generated validation decides exactly the pure, in-scope substitution relation. -/
theorem substitution_fits (source target : Std.Usize) (sigma : Slice desc.Term) :
    ∃ fits, desc.substitution_fits target source sigma = ok fits ∧
      (fits = true ↔ Substitution source target sigma) := by
  refine ⟨_, substitution_loop source sigma _ 0#usize (by simp), ?_⟩
  simp only [UScalar.ofNatCore_val_eq, List.drop_zero, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨h, hp⟩
    exact ⟨by simpa using congrArg UScalar.val h, hp⟩
  · rintro ⟨h, hp⟩
    exact ⟨UScalar.eq_of_val_eq (by simpa using h), hp⟩

theorem reindex_loop (steps : alloc.vec.Vec desc.Step) (sigma : Slice desc.Term) :
    ∃ mapped, desc.Program.reindex_loop steps sigma (alloc.vec.Vec.new desc.Step) 0#usize =
      ok mapped ∧ mapped.val = steps.val.map (reindexStep sigma) := by
  unfold desc.Program.reindex_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat
    (inv := fun (mapped, index) => index.val ≤ steps.val.length ∧
      mapped.val = (steps.val.take index.val).map (reindexStep sigma))
    (measure := fun (_, index) => steps.val.length - index.val)
  · rintro ⟨mapped, index⟩ ⟨hi, hm⟩
    dsimp only at hi hm ⊢
    rw [desc.Program.reindex_loop.body]
    by_cases hlt : index.val < steps.val.length
    · have hn : index < alloc.vec.Vec.len steps := by simpa using hlt
      simp only [if_pos hn, vec_index _ _ hlt, bind_tc_ok, term_reindex]
      obtain ⟨next, hnxt, hnval⟩ := spec_imp_exists
        (Usize.add_spec (x := index) (y := 1#usize) (by have := steps.property; scalar_tac))
      obtain ⟨mapped', hpush, hpval⟩ := vec_push mapped
        (reindexStep sigma steps.val[index.val])
        (by rw [hm]; simp only [List.length_map, List.length_take]; have := steps.property; omega)
      dsimp only [reindexStep] at hpush
      erw [hpush, bind_tc_ok, hnxt, bind_tc_ok]
      have hnext : next.val = index.val + 1 := by simpa using hnval
      change (next.val ≤ steps.val.length ∧ mapped'.val = _) ∧
        steps.val.length - next.val < steps.val.length - index.val
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [hpval, hm, hnext, List.take_add_one, List.getElem?_eq_getElem hlt]
      simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil]
      rfl
    · have hn : ¬ index < alloc.vec.Vec.len steps := by simpa using hlt
      simpa [hn, spec_ok, List.take_of_length_le (by omega : steps.val.length ≤ index.val)] using hm
  · exact ⟨by simp, by simp⟩

/-- The constructed program changes only its arity and coordinate terms. -/
def Reindexed (source : Std.Usize) (sigma : Slice desc.Term)
    (program mapped : desc.Program) : Prop :=
  mapped.arity = source ∧ mapped.steps.val = program.steps.val.map (reindexStep sigma)

theorem program_reindex (program : desc.Program) (source : Std.Usize) (sigma : Slice desc.Term) :
    ∃ result, desc.Program.reindex program source sigma = ok result ∧
      match result with
      | .Ok mapped => Substitution source program.arity sigma ∧ Reindexed source sigma program mapped
      | .Err error => error = .Substitution ∧ ¬ Substitution source program.arity sigma := by
  obtain ⟨fits, hf, hs⟩ := substitution_fits source program.arity sigma
  cases fits with
  | false =>
    exact ⟨.Err .Substitution, by simp [desc.Program.reindex, hf], rfl, by simpa using hs⟩
  | true =>
    obtain ⟨mapped, hm, hv⟩ := reindex_loop program.steps sigma
    exact ⟨.Ok { arity := source, steps := mapped }, by simp [desc.Program.reindex, hf, hm],
      hs.mp rfl, rfl, hv⟩

theorem reindex_ok {program : desc.Program} {source : Std.Usize} {sigma : Slice desc.Term}
    (hs : Substitution source program.arity sigma) :
    ∃ mapped, desc.Program.reindex program source sigma = ok (.Ok mapped) ∧
      Reindexed source sigma program mapped := by
  obtain ⟨result, hr, hp⟩ := program_reindex program source sigma
  cases result with
  | Ok mapped => exact ⟨mapped, hr, hp.2⟩
  | Err error => exact (hp.2 hs).elim

theorem reindex_refused {program : desc.Program} {source : Std.Usize} {sigma : Slice desc.Term}
    (hs : ¬ Substitution source program.arity sigma) :
    desc.Program.reindex program source sigma = ok (.Err .Substitution) := by
  obtain ⟨result, hr, hp⟩ := program_reindex program source sigma
  cases result with
  | Ok mapped => exact (hs hp.1).elim
  | Err error => simpa [hp.1] using hr

theorem reindex_output {program mapped : desc.Program} {source : Std.Usize}
    {sigma : Slice desc.Term}
    (h : desc.Program.reindex program source sigma = ok (.Ok mapped)) :
    Substitution source program.arity sigma ∧ Reindexed source sigma program mapped := by
  obtain ⟨result, hr, hp⟩ := program_reindex program source sigma
  rw [h] at hr
  cases hr
  exact hp

theorem coordinate_scoped {arity : Nat} {term : desc.Term}
    (h : coordinateFits arity term = true) : ScopedTerm arity term := by
  cases term <;> simp_all [coordinateFits, ScopedTerm]

theorem reindex_term_scoped {source target : Std.Usize} {sigma : Slice desc.Term}
    (hs : Substitution source target sigma) {term : desc.Term} (ht : ScopedTerm target.val term) :
    ScopedTerm source.val (reindexTerm sigma term) := by
  cases term with
  | Axis axis =>
    have hi : axis.val < sigma.val.length := by simpa [hs.arity, ScopedTerm] using ht
    simp only [reindexTerm, List.getElem?_eq_getElem hi, Option.getD_some]
    exact coordinate_scoped (hs.coordinates _ (List.getElem_mem hi))
  | _ => trivial

theorem reindex_scoped {program mapped : desc.Program} {source : Std.Usize}
    {sigma : Slice desc.Term} (hs : Substitution source program.arity sigma)
    (hr : Reindexed source sigma program mapped) (hp : Scoped program) : Scoped mapped := by
  intro step hm
  rw [hr.2, List.mem_map] at hm
  obtain ⟨original, ho, rfl⟩ := hm
  rw [hr.1]
  exact reindex_term_scoped hs (hp original ho)

theorem coordinate_scopeError {arity : Std.Usize} {term : desc.Term}
    (h : coordinateFits arity.val term = true) (index : Std.Usize) :
    scopeError arity index term = none := by
  cases term <;> simp_all [coordinateFits, scopeError]

theorem scopeError_reindex {source target : Std.Usize} {sigma : Slice desc.Term}
    (hs : Substitution source target sigma) (term : desc.Term) (ht : ScopedTerm target.val term)
    (index : Std.Usize) :
    scopeError source index (reindexTerm sigma term) = scopeError target index term := by
  cases term with
  | Axis axis =>
    have hi : axis.val < sigma.val.length := by simpa [hs.arity, ScopedTerm] using ht
    simp only [reindexTerm, List.getElem?_eq_getElem hi, Option.getD_some]
    rw [coordinate_scopeError (hs.coordinates _ (List.getElem_mem hi))]
    simp [scopeError, ScopedTerm] at ht ⊢
    exact ht
  | Constant | Last | Witness | Allowance => rfl

theorem new_loop_reindex {program mapped : desc.Program} {source : Std.Usize}
    {sigma : Slice desc.Term} (hs : Substitution source program.arity sigma)
    (hp : Scoped program) (hm : Reindexed source sigma program mapped) :
    desc.Program.new_loop source mapped.steps = desc.Program.new_loop program.arity program.steps := by
  funext index error
  unfold desc.Program.new_loop
  congr 1
  funext q
  rcases q with ⟨index, error⟩
  dsimp only
  have hlength : mapped.steps.val.length = program.steps.val.length := by simp [hm.2]
  have hlen_steps : alloc.vec.Vec.len mapped.steps = alloc.vec.Vec.len program.steps :=
    UScalar.eq_of_val_eq (by simpa using hlength)
  by_cases hlt : index.val < program.steps.val.length
  · have hn : index < alloc.vec.Vec.len program.steps := by simpa using hlt
    cases error with
    | some error => simp [desc.Program.new_loop.body, hlen_steps, hn, core.option.Option.is_none]
    | none =>
      rw [new_body source mapped.steps index (by omega), new_body program.arity program.steps index hlt]
      have hstep : mapped.steps.val[index.val] = reindexStep sigma program.steps.val[index.val] := by
        simp only [hm.2, List.getElem_map]
        rfl
      simp only [hstep, reindexStep]
      erw [scopeError_reindex hs _ (hp _ (List.getElem_mem hlt))]
  · have hn : ¬ index < alloc.vec.Vec.len program.steps := by simpa using hlt
    simp [desc.Program.new_loop.body, hlen_steps, hn]

/-- Rechecking the generated output preserves both axis scope and the initial dependent-read restriction. -/
theorem reindex_admitted {arity source : Std.Usize} {steps : alloc.vec.Vec desc.Step}
    {program mapped : desc.Program} (ha : desc.Program.new arity steps = ok (.Ok program))
    {sigma : Slice desc.Term} (hs : Substitution source program.arity sigma)
    (hm : Reindexed source sigma program mapped) :
    desc.Program.new mapped.arity mapped.steps = ok (.Ok mapped) := by
  obtain ⟨error, he, hscope⟩ := new_loop_total arity steps
  cases error with
  | some error => simp [desc.Program.new, he] at ha
  | none =>
    simp only [desc.Program.new, he, bind_tc_ok] at ha
    cases ha
    have hp : Scoped ({ arity, steps } : desc.Program) := hscope rfl
    simp only [desc.Program.new, hm.1, new_loop_reindex hs hp hm, he, bind_tc_ok]
    rw [← hm.1]

end Desc

/-- info: 'Desc.coordinateFits' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.coordinateFits

/-- info: 'Desc.Substitution' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Substitution

/-- info: 'Desc.reindexTerm' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.reindexTerm

/-- info: 'Desc.reindexStep' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.reindexStep

/-- info: 'Desc.term_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.term_reindex

/-- info: 'Desc.substitution_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.substitution_body

/-- info: 'Desc.substitution_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.substitution_loop

/-- info: 'Desc.substitution_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.substitution_fits

/-- info: 'Desc.reindex_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.reindex_loop

/-- info: 'Desc.Reindexed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Reindexed

/-- info: 'Desc.program_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.program_reindex

/-- info: 'Desc.reindex_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.reindex_ok

/-- info: 'Desc.reindex_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.reindex_refused

/-- info: 'Desc.reindex_output' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.reindex_output

/-- info: 'Desc.coordinate_scoped' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.coordinate_scoped

/-- info: 'Desc.reindex_term_scoped' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.reindex_term_scoped

/-- info: 'Desc.reindex_scoped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.reindex_scoped

/-- info: 'Desc.coordinate_scopeError' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.coordinate_scopeError

/-- info: 'Desc.scopeError_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.scopeError_reindex

/-- info: 'Desc.new_loop_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.new_loop_reindex

/-- info: 'Desc.reindex_admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.reindex_admitted
