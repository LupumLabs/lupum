import Desc.Store

open Aeneas Aeneas.Std Result ControlFlow Error WP
open affectio

namespace Desc

/-- Axis reads stay inside the supplied environment. -/
def ScopedTerm (arity : Nat) : desc.Term → Prop
  | .Axis axis => axis.val < arity
  | _ => True

def Scoped (program : desc.Program) : Prop :=
  ∀ step ∈ program.steps.val, ScopedTerm program.arity.val step.term

def scopeError (arity index : Std.Usize) (term : desc.Term) : Option desc.ScopeError :=
  match term with
  | .Constant _ => none
  | .Axis axis => if axis.val < arity.val then none else some .Axis
  | .Last | .Witness | .Allowance => if index = 0#usize then some .Dependent else none

theorem scopeError_scoped {arity index : Std.Usize} {term : desc.Term}
    (h : scopeError arity index term = none) : ScopedTerm arity.val term := by
  cases term <;> simp_all [scopeError, ScopedTerm]

theorem new_body (arity : Std.Usize) (steps : alloc.vec.Vec desc.Step) (index : Std.Usize)
    (hlt : index.val < steps.val.length) :
    desc.Program.new_loop.body arity steps index none = (do
      let next ← index + 1#usize
      ok (cont (next, scopeError arity index steps.val[index.val].term))) := by
  have hn : index < alloc.vec.Vec.len steps := by simpa using hlt
  rw [desc.Program.new_loop.body]
  simp only [if_pos hn,
    show core.option.Option.is_none (none : Option desc.ScopeError) = true from rfl, ↓reduceIte]
  rw [vec_index _ _ hlt, bind_tc_ok]
  cases ht : steps.val[index.val].term <;>
    simp [desc.Term.is_dependent, scopeError]
  all_goals split <;> simp_all

theorem new_loop_total (arity : Std.Usize) (steps : alloc.vec.Vec desc.Step) :
    ∃ error, desc.Program.new_loop arity steps 0#usize none = ok error ∧
      (error = none → ∀ step ∈ steps.val, ScopedTerm arity.val step.term) := by
  unfold desc.Program.new_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat
    (inv := fun (index, error) => index.val ≤ steps.val.length ∧
      (error = none → ∀ j (hj : j < steps.val.length), j < index.val →
        ScopedTerm arity.val steps.val[j].term))
    (measure := fun (index, _) => steps.val.length - index.val)
  · rintro ⟨index, error⟩ ⟨hi, hs⟩
    dsimp only at hi hs ⊢
    by_cases hlt : index.val < steps.val.length
    · cases error with
      | some error =>
        have hn : index < alloc.vec.Vec.len steps := by simpa using hlt
        simp [desc.Program.new_loop.body, hn, core.option.Option.is_none, spec_ok]
      | none =>
        rw [new_body arity steps index hlt]
        obtain ⟨next, hn, hnv⟩ := spec_imp_exists
          (Usize.add_spec (x := index) (y := 1#usize) (by have := steps.property; scalar_tac))
        rw [hn, bind_tc_ok]
        change (next.val ≤ steps.val.length ∧
          (scopeError arity index steps.val[index.val].term = none →
            ∀ j (hj : j < steps.val.length), j < next.val →
              ScopedTerm arity.val steps.val[j].term)) ∧
          steps.val.length - next.val < steps.val.length - index.val
        have hval : next.val = index.val + 1 := by simpa using hnv
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro he j hj hjn
        by_cases hji : j < index.val
        · exact hs rfl j hj hji
        · have hji : j = index.val := by omega
          subst j
          exact scopeError_scoped he
    · have hn : ¬ index < alloc.vec.Vec.len steps := by simpa using hlt
      simp only [desc.Program.new_loop.body, if_neg hn, spec_ok]
      intro he step hm
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
      exact hs he j hj (by omega)
  · exact ⟨by simp, by intro _ j _ hj; simp at hj⟩

/-- Successful generated admission supplies the evaluator's scope premise. -/
theorem new_total (arity : Std.Usize) (steps : alloc.vec.Vec desc.Step) :
    ∃ result, desc.Program.new arity steps = ok result ∧
      ∀ program, result = .Ok program → Scoped program := by
  obtain ⟨error, he, hs⟩ := new_loop_total arity steps
  cases error with
  | none =>
    refine ⟨.Ok { arity, steps }, by simp [desc.Program.new, he], ?_⟩
    intro program hp
    cases hp
    exact hs rfl
  | some error =>
    exact ⟨.Err error, by simp [desc.Program.new, he], by intro _ h; cases h⟩

theorem admitted_scoped {arity : Std.Usize} {steps : alloc.vec.Vec desc.Step}
    {program : desc.Program} (h : desc.Program.new arity steps = ok (.Ok program)) :
    Scoped program := by
  obtain ⟨result, hr, hs⟩ := new_total arity steps
  rw [h] at hr
  cases hr
  exact hs program rfl

end Desc

/-- info: 'Desc.ScopedTerm' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.ScopedTerm

/-- info: 'Desc.Scoped' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Scoped

/-- info: 'Desc.scopeError' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.scopeError

/-- info: 'Desc.scopeError_scoped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.scopeError_scoped

/-- info: 'Desc.new_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.new_body

/-- info: 'Desc.new_loop_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.new_loop_total

/-- info: 'Desc.new_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.new_total

/-- info: 'Desc.admitted_scoped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.admitted_scoped
