import Vav.IndexedSubstitution
import Mathlib.Logic.Relation

/-! Context-closed pure reductions with constructive joins and substitution stability. -/

namespace Vav.Indexed

deriving instance DecidableEq for Term

namespace Rewrite

variable {arity : Nat}

inductive Step : Term arity → Term arity → Prop where
  | yes (y n) : Step (.branch (.lit true) y n) y
  | no (y n) : Step (.branch (.lit false) y n) n
  | same (c t) : Step (.branch c t t) t
  | condition {c c'} (y n) : Step c c' → Step (.branch c y n) (.branch c' y n)
  | left (c) {y y'} (n) : Step y y' → Step (.branch c y n) (.branch c y' n)
  | right (c y) {n n'} : Step n n' → Step (.branch c y n) (.branch c y n')

abbrev Steps := Relation.ReflTransGen (Step (arity := arity))

def select (c y n : Term arity) : Term arity :=
  match c with
  | .lit true => y
  | .lit false => n
  | _ => if y = n then y else .branch c y n

def normal : Term arity → Term arity
  | .lit b => .lit b
  | .param i => .param i
  | .branch c y n => select (normal c) (normal y) (normal n)

private theorem select_same (c t : Term arity) : select c t t = t := by
  cases c with
  | lit b => cases b <;> rfl
  | param | branch => simp [select]

theorem Step.normal {a b : Term arity} (h : Step a b) : normal a = normal b := by
  induction h with
  | yes | no => rfl
  | same => exact select_same _ _
  | condition _ _ _ ih | left _ _ _ ih | right _ _ _ ih => simp only [Rewrite.normal, ih]

theorem Steps.normal {a b : Term arity} (h : Steps a b) : normal a = normal b := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans h.normal

private theorem select_reachable (c y n : Term arity) : Steps (.branch c y n) (select c y n) := by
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

theorem normal_reachable (t : Term arity) : Steps t (normal t) := by
  induction t with
  | lit | param => exact .refl
  | branch c y n ihc ihy ihn =>
      exact (ihc.lift (fun c => Term.branch c y n) (fun _ _ h => .condition _ _ h)).trans
        ((ihy.lift (fun y => Term.branch (normal c) y n) (fun _ _ h => .left _ _ h)).trans
        ((ihn.lift (fun n => Term.branch (normal c) (normal y) n) (fun _ _ h => .right _ _ h)).trans
          (select_reachable _ _ _)))

theorem confluent {a b c : Term arity} (left : Steps a b) (right : Steps a c) :
    ∃ d, Steps b d ∧ Steps c d := by
  refine ⟨normal a, ?_, ?_⟩
  · rw [left.normal]; exact normal_reachable b
  · rw [right.normal]; exact normal_reachable c

theorem local_join {a b c : Term arity} (left : Step a b) (right : Step a c) :
    ∃ d, Steps b d ∧ Steps c d := confluent (.single left) (.single right)

theorem Step.decreases {a b : Term arity} (h : Step a b) : nodes b < nodes a := by
  induction h <;> simp_all [nodes]
  omega

theorem terminating : WellFounded (fun b a : Term arity => Step a b) :=
  (measure nodes).wf.mono (fun _ _ h => h.decreases)

private theorem normal_select (c y n : Term arity) :
    normal (select c y n) = select (normal c) (normal y) (normal n) := by
  cases c with
  | lit b => cases b <;> rfl
  | param i =>
      by_cases h : y = n
      · subst n; simp [select, normal]
      · simp [select, normal, h]
  | branch a b d =>
      by_cases h : y = n
      · subst n; rw [select_same, select_same]
      · simp only [select, h, if_false, normal]

theorem normal_idempotent (t : Term arity) : normal (normal t) = normal t := by
  induction t with
  | lit | param => rfl
  | branch c y n ihc ihy ihn =>
      rw [normal, normal_select, ihc, ihy, ihn]

theorem Steps.nodes_le {a b : Term arity} (h : Steps a b) : nodes b ≤ nodes a := by
  induction h with
  | refl => exact Nat.le_refl _
  | tail _ h ih => exact (Nat.le_of_lt h.decreases).trans ih

theorem normal_irreducible (t : Term arity) (u : Term arity) : ¬ Step (normal t) u := by
  intro h
  have bound := (normal_reachable u).nodes_le
  rw [← h.normal, normal_idempotent] at bound
  have := h.decreases
  omega

theorem Step.eval {a b : Term arity} (h : Step a b) (env : Env arity) :
    eval a env = eval b env := by
  induction h <;> simp_all [Indexed.eval]

theorem Steps.eval {a b : Term arity} (h : Steps a b) (env : Env arity) :
    eval a env = eval b env := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans (h.eval env)

theorem Step.substitute {source target : Nat} {a b : Term source}
    (h : Step a b) (σ : Substitution source target) :
    Step (a.substitute σ) (b.substitute σ) := by
  induction h with
  | yes => exact .yes _ _
  | no => exact .no _ _
  | same => exact .same _ _
  | condition _ _ _ ih => exact .condition _ _ ih
  | left _ _ _ ih => exact .left _ _ ih
  | right _ _ _ ih => exact .right _ _ ih

theorem Steps.substitute {source target : Nat} {a b : Term source}
    (h : Steps a b) (σ : Substitution source target) :
    Steps (a.substitute σ) (b.substitute σ) :=
  h.lift (fun t => t.substitute σ) (fun _ _ h => h.substitute σ)

/-- Reductions reuse representable indices; no new machine-width premise is needed. -/
theorem Step.realize {a b : Term arity} (h : Step a b) {raw : vav_core.core.Term}
    (rep : Encodes raw a) : ∃ result, Encodes result b := by
  induction h generalizing raw with
  | yes | no | same =>
      cases rep with
      | conditional hc hy hn => first | exact ⟨_, hy⟩ | exact ⟨_, hn⟩
  | condition _ _ _ ih =>
      cases rep with
      | conditional hc hy hn =>
          obtain ⟨result, encoded⟩ := ih hc
          exact ⟨_, .conditional encoded hy hn⟩
  | left _ _ _ ih =>
      cases rep with
      | conditional hc hy hn =>
          obtain ⟨result, encoded⟩ := ih hy
          exact ⟨_, .conditional hc encoded hn⟩
  | right _ _ _ ih =>
      cases rep with
      | conditional hc hy hn =>
          obtain ⟨result, encoded⟩ := ih hn
          exact ⟨_, .conditional hc hy encoded⟩

theorem Steps.realize {a b : Term arity} (h : Steps a b) {raw : vav_core.core.Term}
    (rep : Encodes raw a) : ∃ result, Encodes result b := by
  induction h with
  | refl => exact ⟨raw, rep⟩
  | tail _ step ih => obtain ⟨result, encoded⟩ := ih; exact step.realize encoded

end Rewrite
end Vav.Indexed

/-- info: 'Vav.Indexed.Rewrite.Step' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.Indexed.Rewrite.Step

/-- info: 'Vav.Indexed.Rewrite.Steps' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.Indexed.Rewrite.Steps

/-- info: 'Vav.Indexed.Rewrite.select' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Indexed.Rewrite.select

/-- info: 'Vav.Indexed.Rewrite.normal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Indexed.Rewrite.normal

/-- info: 'Vav.Indexed.Rewrite.Step.normal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Indexed.Rewrite.Step.normal

/-- info: 'Vav.Indexed.Rewrite.Steps.normal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Indexed.Rewrite.Steps.normal

/-- info: 'Vav.Indexed.Rewrite.normal_reachable' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Indexed.Rewrite.normal_reachable

/-- info: 'Vav.Indexed.Rewrite.confluent' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Indexed.Rewrite.confluent

/-- info: 'Vav.Indexed.Rewrite.local_join' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Indexed.Rewrite.local_join

/-- info: 'Vav.Indexed.Rewrite.Step.decreases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Indexed.Rewrite.Step.decreases

/-- info: 'Vav.Indexed.Rewrite.terminating' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Indexed.Rewrite.terminating

/-- info: 'Vav.Indexed.Rewrite.normal_idempotent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Indexed.Rewrite.normal_idempotent

/-- info: 'Vav.Indexed.Rewrite.Steps.nodes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Indexed.Rewrite.Steps.nodes_le

/-- info: 'Vav.Indexed.Rewrite.normal_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Indexed.Rewrite.normal_irreducible

/-- info: 'Vav.Indexed.Rewrite.Step.eval' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Indexed.Rewrite.Step.eval

/-- info: 'Vav.Indexed.Rewrite.Steps.eval' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Indexed.Rewrite.Steps.eval

/-- info: 'Vav.Indexed.Rewrite.Step.substitute' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.Indexed.Rewrite.Step.substitute

/-- info: 'Vav.Indexed.Rewrite.Steps.substitute' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.Indexed.Rewrite.Steps.substitute

/-- info: 'Vav.Indexed.Rewrite.Step.realize' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.Indexed.Rewrite.Step.realize

/-- info: 'Vav.Indexed.Rewrite.Steps.realize' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.Indexed.Rewrite.Steps.realize
