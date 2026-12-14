import Vav.Indexed

/-! Intrinsic substitution is a specification operation, not a second Rust lowerer. -/

namespace Vav.Indexed

abbrev Substitution (source target : Nat) := Fin source → Term target

def Term.substitute {source target : Nat} (σ : Substitution source target) :
    Term source → Term target
  | .lit value => .lit value
  | .param slot => σ slot
  | .branch condition yes no =>
      .branch (condition.substitute σ) (yes.substitute σ) (no.substitute σ)

def Env.tabulate : {arity : Nat} → (Fin arity → Bool) → Env arity
  | 0, _ => ()
  | _ + 1, inputs => (inputs 0, tabulate (fun slot => inputs slot.succ))

theorem lookup_tabulate {arity : Nat} (inputs : Fin arity → Bool) (slot : Fin arity) :
    lookup slot (Env.tabulate inputs) = inputs slot := by
  induction arity with
  | zero => exact Fin.elim0 slot
  | succ arity ih =>
      refine Fin.cases rfl (fun tail => ?_) slot
      exact ih (fun slot => inputs slot.succ) tail

@[ext]
theorem Env.ext {arity : Nat} {left right : Env arity}
    (same : ∀ slot, lookup slot left = lookup slot right) : left = right := by
  induction arity with
  | zero => exact Unit.ext _ _
  | succ arity ih =>
      exact Prod.ext (same 0) (ih (fun slot => same slot.succ))

def Env.numbered {arity : Nat} (inputs : Env arity) (index : Nat) : Bool :=
  if bound : index < arity then lookup ⟨index, bound⟩ inputs else false

theorem Env.numbered_agree {arity : Nat} (inputs : Env arity) :
    InputsAgree inputs.numbered inputs := by
  intro slot
  exact dif_pos slot.isLt

def Substitution.inputs {source target : Nat} (σ : Substitution source target)
    (inputs : Env target) : Env source :=
  Env.tabulate (fun slot => eval (σ slot) inputs)

theorem eval_substitute {source target : Nat} (σ : Substitution source target)
    (term : Term source) (inputs : Env target) :
    eval (term.substitute σ) inputs = eval term (σ.inputs inputs) := by
  induction term with
  | lit => rfl
  | param slot =>
      exact (lookup_tabulate (fun i => eval (σ i) inputs) slot).symm
  | branch condition yes no ihc ihy ihn =>
      simp only [Term.substitute, eval, ihc, ihy, ihn]

theorem substitute_id {arity : Nat} (term : Term arity) :
    term.substitute Term.param = term := by
  induction term with
  | lit | param => rfl
  | branch condition yes no ihc ihy ihn =>
      simp only [Term.substitute, ihc, ihy, ihn]

theorem substitute_comp {source middle target : Nat} (σ : Substitution source middle)
    (τ : Substitution middle target) (term : Term source) :
    (term.substitute σ).substitute τ =
      term.substitute (fun slot => (σ slot).substitute τ) := by
  induction term with
  | lit | param => rfl
  | branch condition yes no ihc ihy ihn =>
      simp only [Term.substitute, ihc, ihy, ihn]

/-- Preserve the newly bound first slot and shift every replacement input. -/
def Substitution.lift {source target : Nat} (σ : Substitution source target) :
    Substitution (source + 1) (target + 1) :=
  Fin.cases (.param 0) (fun slot => (σ slot).substitute (fun i => .param i.succ))

theorem lift_zero {source target : Nat} (σ : Substitution source target) :
    σ.lift 0 = .param 0 := rfl

theorem lift_succ {source target : Nat} (σ : Substitution source target) (slot : Fin source) :
    σ.lift slot.succ = (σ slot).substitute (fun i => .param i.succ) := rfl

theorem lift_id (arity : Nat) :
    Substitution.lift (Term.param : Substitution arity arity) = Term.param := by
  funext slot
  exact Fin.cases rfl (fun _ => rfl) slot

theorem lift_comp {source middle target : Nat} (σ : Substitution source middle)
    (τ : Substitution middle target) :
    Substitution.lift (fun slot => (σ slot).substitute τ) =
      fun slot => (σ.lift slot).substitute τ.lift := by
  funext slot
  refine Fin.cases rfl (fun tail => ?_) slot
  simp only [lift_succ, substitute_comp, Term.substitute]

theorem inputs_lift {source target : Nat} (σ : Substitution source target)
    (witness : Bool) (inputs : Env target) :
    σ.lift.inputs (witness, inputs) = (witness, σ.inputs inputs) := by
  apply Env.ext
  intro slot
  refine Fin.cases ?_ (fun tail => ?_) slot
  · exact lookup_tabulate _ _
  · change lookup tail.succ (Env.tabulate _) = lookup tail (Env.tabulate _)
    rw [lookup_tabulate, lookup_tabulate]
    change eval ((σ tail).substitute (fun i => .param i.succ)) (witness, inputs) = _
    rw [eval_substitute]
    congr 1
    apply Env.ext
    intro i
    exact lookup_tabulate _ _

end Vav.Indexed

/-- info: 'Vav.Indexed.Substitution' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.Indexed.Substitution

/-- info: 'Vav.Indexed.Term.substitute' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.Indexed.Term.substitute

/-- info: 'Vav.Indexed.Env.tabulate' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Indexed.Env.tabulate

/-- info: 'Vav.Indexed.lookup_tabulate' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Indexed.lookup_tabulate

/-- info: 'Vav.Indexed.Env.ext' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Indexed.Env.ext

/-- info: 'Vav.Indexed.Env.numbered' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Indexed.Env.numbered

/-- info: 'Vav.Indexed.Env.numbered_agree' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Indexed.Env.numbered_agree

/-- info: 'Vav.Indexed.Substitution.inputs' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Indexed.Substitution.inputs

/-- info: 'Vav.Indexed.eval_substitute' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Indexed.eval_substitute

/-- info: 'Vav.Indexed.substitute_id' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Indexed.substitute_id

/-- info: 'Vav.Indexed.substitute_comp' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Indexed.substitute_comp

/-- info: 'Vav.Indexed.Substitution.lift' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Indexed.Substitution.lift

/-- info: 'Vav.Indexed.lift_zero' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Indexed.lift_zero

/-- info: 'Vav.Indexed.lift_succ' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Indexed.lift_succ

/-- info: 'Vav.Indexed.lift_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Indexed.lift_id

/-- info: 'Vav.Indexed.lift_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Indexed.lift_comp

/-- info: 'Vav.Indexed.inputs_lift' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Indexed.inputs_lift
