import DependentPayload.Collection
import Vav.IndexedRewrite

/-! Pure administrative reductions around atomic extracted collection calls. -/

namespace DependentPayload.Collection.Rewrite

open Aeneas Aeneas.Std Result dependent_payload.collection
open Vav.Indexed

deriving instance DecidableEq for Input

/-- Guards cannot contain collector calls or other effectful computations. -/
inductive Program (arity : Nat) where
  | collect : Input → Program arity
  | branch : Term arity → Program arity → Program arity → Program arity
  deriving DecidableEq

variable {arity : Nat}

inductive Step : Program arity → Program arity → Prop where
  | yes (y n) : Step (.branch (.lit true) y n) y
  | no (y n) : Step (.branch (.lit false) y n) n
  | same (c t) : Step (.branch c t t) t
  | condition {c c'} (y n) : Vav.Indexed.Rewrite.Step c c' →
      Step (.branch c y n) (.branch c' y n)
  | left (c) {y y'} (n) : Step y y' → Step (.branch c y n) (.branch c y' n)
  | right (c y) {n n'} : Step n n' → Step (.branch c y n) (.branch c y n')

abbrev Steps := Relation.ReflTransGen (Step (arity := arity))

def select (c : Term arity) (y n : Program arity) : Program arity :=
  match c with
  | .lit true => y
  | .lit false => n
  | _ => if y = n then y else .branch c y n

def normal : Program arity → Program arity
  | .collect input => .collect input
  | .branch c y n => select (Vav.Indexed.Rewrite.normal c) (normal y) (normal n)

private theorem select_same (c : Term arity) (t : Program arity) : select c t t = t := by
  cases c with
  | lit b => cases b <;> rfl
  | param | branch => simp [select]

theorem Step.normal {a b : Program arity} (h : Step a b) : normal a = normal b := by
  induction h with
  | yes | no => rfl
  | same => exact select_same _ _
  | condition _ _ h => simp only [Rewrite.normal, h.normal]
  | left _ _ _ ih | right _ _ _ ih => simp only [Rewrite.normal, ih]

theorem Steps.normal {a b : Program arity} (h : Steps a b) : normal a = normal b := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans h.normal

private theorem select_reachable (c : Term arity) (y n : Program arity) :
    Steps (.branch c y n) (select c y n) := by
  cases c with
  | lit b => cases b <;> exact .single (by constructor)
  | param i =>
      by_cases h : y = n
      · subst n; simpa [select] using (Relation.ReflTransGen.single (Step.same (.param i) y))
      · simp only [select, h, if_false]; exact .refl
  | branch a b d =>
      by_cases h : y = n
      · subst n; simpa [select] using (Relation.ReflTransGen.single (Step.same (.branch a b d) y))
      · simp only [select, h, if_false]; exact .refl

theorem normal_reachable (t : Program arity) : Steps t (normal t) := by
  induction t with
  | collect => exact .refl
  | branch c y n ihy ihn =>
      exact ((Vav.Indexed.Rewrite.normal_reachable c).lift
        (fun c => Program.branch c y n) (fun _ _ h => .condition _ _ h)).trans
        ((ihy.lift (fun y => Program.branch (Vav.Indexed.Rewrite.normal c) y n)
          (fun _ _ h => .left _ _ h)).trans
        ((ihn.lift (fun n => Program.branch (Vav.Indexed.Rewrite.normal c) (normal y) n)
          (fun _ _ h => .right _ _ h)).trans (select_reachable _ _ _)))

theorem confluent {a b c : Program arity} (left : Steps a b) (right : Steps a c) :
    ∃ d, Steps b d ∧ Steps c d := by
  refine ⟨normal a, ?_, ?_⟩
  · rw [left.normal]; exact normal_reachable b
  · rw [right.normal]; exact normal_reachable c

theorem local_join {a b c : Program arity} (left : Step a b) (right : Step a c) :
    ∃ d, Steps b d ∧ Steps c d := confluent (.single left) (.single right)

def nodes : Program arity → Nat
  | .collect _ => 1
  | .branch c y n => 1 + Vav.Indexed.nodes c + nodes y + nodes n

theorem Step.decreases {a b : Program arity} (h : Step a b) : nodes b < nodes a := by
  induction h with
  | condition _ _ h => simp only [nodes]; have := h.decreases; omega
  | yes | no | same => simp only [nodes]; omega
  | left _ _ _ ih | right _ _ _ ih => simp only [nodes]; omega

theorem terminating : WellFounded (fun b a : Program arity => Step a b) :=
  (measure nodes).wf.mono (fun _ _ h => h.decreases)

private theorem normal_select (c : Term arity) (y n : Program arity) :
    normal (select c y n) = select (Vav.Indexed.Rewrite.normal c) (normal y) (normal n) := by
  cases c with
  | lit b => cases b <;> rfl
  | param i =>
      by_cases h : y = n
      · subst n; simp [select, Vav.Indexed.Rewrite.normal]
      · simp [select, normal, Vav.Indexed.Rewrite.normal, h]
  | branch a b d =>
      by_cases h : y = n
      · subst n; rw [select_same, select_same]
      · simp only [select, h, if_false, normal]

theorem normal_idempotent (t : Program arity) : normal (normal t) = normal t := by
  induction t with
  | collect => rfl
  | branch c y n ihy ihn =>
      rw [normal, normal_select, Vav.Indexed.Rewrite.normal_idempotent, ihy, ihn]

theorem Steps.nodes_le {a b : Program arity} (h : Steps a b) : nodes b ≤ nodes a := by
  induction h with
  | refl => exact Nat.le_refl _
  | tail _ h ih => exact (Nat.le_of_lt h.decreases).trans ih

theorem normal_irreducible (t : Program arity) (u : Program arity) : ¬ Step (normal t) u := by
  intro h
  have bound := (normal_reachable u).nodes_le
  rw [← h.normal, normal_idempotent] at bound
  have := h.decreases
  omega

def Program.substitute {source target : Nat} (σ : Substitution source target) :
    Program source → Program target
  | .collect input => .collect input
  | .branch c y n => .branch (c.substitute σ) (y.substitute σ) (n.substitute σ)

theorem substitute_id (t : Program arity) : t.substitute Term.param = t := by
  induction t with
  | collect => rfl
  | branch c y n ihy ihn => simp [Program.substitute, Vav.Indexed.substitute_id, ihy, ihn]

theorem substitute_comp {source middle target : Nat} (σ : Substitution source middle)
    (τ : Substitution middle target) (t : Program source) :
    (t.substitute σ).substitute τ = t.substitute (fun i => (σ i).substitute τ) := by
  induction t with
  | collect => rfl
  | branch c y n ihy ihn => simp [Program.substitute, Vav.Indexed.substitute_comp, ihy, ihn]

theorem Step.substitute {source target : Nat} {a b : Program source}
    (h : Step a b) (σ : Substitution source target) :
    Step (a.substitute σ) (b.substitute σ) := by
  induction h with
  | yes => exact .yes _ _
  | no => exact .no _ _
  | same => exact .same _ _
  | condition _ _ h => exact .condition _ _ (h.substitute σ)
  | left _ _ _ ih => exact .left _ _ ih
  | right _ _ _ ih => exact .right _ _ ih

theorem Steps.substitute {source target : Nat} {a b : Program source}
    (h : Steps a b) (σ : Substitution source target) :
    Steps (a.substitute σ) (b.substitute σ) :=
  h.lift (fun t => t.substitute σ) (fun _ _ h => h.substitute σ)

/-- The dispatcher is a specification; its leaves are actual generated calls. -/
def run (t : Program arity) (env : Env arity) (capacity remaining : Usize) :
    Result ((core.result.Result dependent_payload.collection.Collection Refusal) × Usize) :=
  match t with
  | .collect input => collect input capacity remaining
  | .branch c y n => if eval c env then run y env capacity remaining else run n env capacity remaining

theorem Step.run {a b : Program arity} (h : Step a b) (env : Env arity)
    (capacity remaining : Usize) : run a env capacity remaining = run b env capacity remaining := by
  induction h with
  | yes | no | same => simp [Rewrite.run, eval]
  | condition _ _ h => simp only [Rewrite.run, h.eval env]
  | left _ _ _ ih | right _ _ _ ih => simp only [Rewrite.run, ih]

theorem Steps.run {a b : Program arity} (h : Steps a b) (env : Env arity)
    (capacity remaining : Usize) : run a env capacity remaining = run b env capacity remaining := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans (h.run env capacity remaining)

theorem run_substitute {source target : Nat} (σ : Substitution source target)
    (t : Program source) (env : Env target) (capacity remaining : Usize) :
    run (t.substitute σ) env capacity remaining = run t (σ.inputs env) capacity remaining := by
  induction t with
  | collect => rfl
  | branch c y n ihy ihn => simp only [Program.substitute, run, eval_substitute, ihy, ihn]

end DependentPayload.Collection.Rewrite

/-- info: 'DependentPayload.Collection.Rewrite.Program' does not depend on any axioms -/
#guard_msgs in
#print axioms DependentPayload.Collection.Rewrite.Program

/-- info: 'DependentPayload.Collection.Rewrite.Step' does not depend on any axioms -/
#guard_msgs in
#print axioms DependentPayload.Collection.Rewrite.Step

/-- info: 'DependentPayload.Collection.Rewrite.Steps' does not depend on any axioms -/
#guard_msgs in
#print axioms DependentPayload.Collection.Rewrite.Steps

/-- info: 'DependentPayload.Collection.Rewrite.select' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Collection.Rewrite.select

/-- info: 'DependentPayload.Collection.Rewrite.normal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Collection.Rewrite.normal

/-- info: 'DependentPayload.Collection.Rewrite.Step.normal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Collection.Rewrite.Step.normal

/-- info: 'DependentPayload.Collection.Rewrite.Steps.normal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Collection.Rewrite.Steps.normal

/-- info: 'DependentPayload.Collection.Rewrite.normal_reachable' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Collection.Rewrite.normal_reachable

/-- info: 'DependentPayload.Collection.Rewrite.confluent' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Collection.Rewrite.confluent

/-- info: 'DependentPayload.Collection.Rewrite.local_join' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Collection.Rewrite.local_join

/-- info: 'DependentPayload.Collection.Rewrite.nodes' does not depend on any axioms -/
#guard_msgs in
#print axioms DependentPayload.Collection.Rewrite.nodes

/-- info: 'DependentPayload.Collection.Rewrite.Step.decreases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Collection.Rewrite.Step.decreases

/-- info: 'DependentPayload.Collection.Rewrite.terminating' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Collection.Rewrite.terminating

/-- info: 'DependentPayload.Collection.Rewrite.normal_idempotent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Collection.Rewrite.normal_idempotent

/-- info: 'DependentPayload.Collection.Rewrite.Steps.nodes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Collection.Rewrite.Steps.nodes_le

/-- info: 'DependentPayload.Collection.Rewrite.normal_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Collection.Rewrite.normal_irreducible

/-- info: 'DependentPayload.Collection.Rewrite.Program.substitute' does not depend on any axioms -/
#guard_msgs in
#print axioms DependentPayload.Collection.Rewrite.Program.substitute

/-- info: 'DependentPayload.Collection.Rewrite.substitute_id' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Collection.Rewrite.substitute_id

/-- info: 'DependentPayload.Collection.Rewrite.substitute_comp' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Collection.Rewrite.substitute_comp

/-- info: 'DependentPayload.Collection.Rewrite.Step.substitute' does not depend on any axioms -/
#guard_msgs in
#print axioms DependentPayload.Collection.Rewrite.Step.substitute

/-- info: 'DependentPayload.Collection.Rewrite.Steps.substitute' does not depend on any axioms -/
#guard_msgs in
#print axioms DependentPayload.Collection.Rewrite.Steps.substitute

/-- info: 'DependentPayload.Collection.Rewrite.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Collection.Rewrite.run

/-- info: 'DependentPayload.Collection.Rewrite.Step.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Collection.Rewrite.Step.run

/-- info: 'DependentPayload.Collection.Rewrite.Steps.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Collection.Rewrite.Steps.run

/-- info: 'DependentPayload.Collection.Rewrite.run_substitute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Collection.Rewrite.run_substitute
