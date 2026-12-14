import Vav.IndexedRewrite

/-! First-order commands compose only at matching history interfaces. -/

namespace Vav.Sequential

open Indexed

inductive Program {I : Type} (Op : I → I → Type) (arity : Nat) : I → I → Type where
  | identity {i} : Program Op arity i i
  | atom {i j} : Op i j → Program Op arity i j
  | seq {i j k} : Program Op arity i j → Program Op arity j k → Program Op arity i k
  | branch {i j} : Term arity → Program Op arity i j → Program Op arity i j → Program Op arity i j

variable {I : Type} {Op : I → I → Type} {arity : Nat} {i j k : I}

def Program.substitute {source target : Nat} (σ : Substitution source target) :
    {i j : I} → Program Op source i j → Program Op target i j
  | _, _, .identity => .identity
  | _, _, .atom op => .atom op
  | _, _, .seq p q => .seq (p.substitute σ) (q.substitute σ)
  | _, _, .branch g p q => .branch (g.substitute σ) (p.substitute σ) (q.substitute σ)

theorem substitute_id (p : Program Op arity i j) : p.substitute Term.param = p := by
  induction p with
  | identity | atom => rfl
  | seq p q ihp ihq => simp only [Program.substitute, ihp, ihq]
  | branch g p q ihp ihq => simp only [Program.substitute, Indexed.substitute_id, ihp, ihq]

theorem substitute_comp {source middle target : Nat} (σ : Substitution source middle)
    (τ : Substitution middle target) (p : Program Op source i j) :
    (p.substitute σ).substitute τ = p.substitute (fun n => (σ n).substitute τ) := by
  induction p with
  | identity | atom => rfl
  | seq p q ihp ihq => simp only [Program.substitute, ihp, ihq]
  | branch g p q ihp ihq => simp only [Program.substitute, Indexed.substitute_comp, ihp, ihq]

inductive Step : {i j : I} → Program Op arity i j → Program Op arity i j → Prop where
  | identity_left (p) : Step (.seq .identity p) p
  | identity_right (p) : Step (.seq p .identity) p
  | associate {a b c d} (p : Program Op arity a b) (q : Program Op arity b c)
      (r : Program Op arity c d) : Step (.seq (.seq p q) r) (.seq p (.seq q r))
  | yes (p q) : Step (.branch (.lit true) p q) p
  | no (p q) : Step (.branch (.lit false) p q) q
  | same (g p) : Step (.branch g p p) p
  | guard {g g'} (p q) : Indexed.Rewrite.Step g g' → Step (.branch g p q) (.branch g' p q)
  | branch_left (g) {p p'} (q) : Step p p' → Step (.branch g p q) (.branch g p' q)
  | branch_right (g p) {q q'} : Step q q' → Step (.branch g p q) (.branch g p q')
  | seq_left {a b c} {p p' : Program Op arity a b} (q : Program Op arity b c) :
      Step p p' → Step (.seq p q) (.seq p' q)
  | seq_right {a b c} (p : Program Op arity a b) {q q' : Program Op arity b c} :
      Step q q' → Step (.seq p q) (.seq p q')

abbrev Steps := Relation.ReflTransGen (Step (Op := Op) (arity := arity) (i := i) (j := j))

theorem Step.substitute {source target : Nat} {p q : Program Op source i j}
    (step : Step p q) (σ : Substitution source target) : Step (p.substitute σ) (q.substitute σ) := by
  induction step with
  | identity_left => exact .identity_left _
  | identity_right => exact .identity_right _
  | associate => exact .associate _ _ _
  | yes => exact .yes _ _
  | no => exact .no _ _
  | same => exact .same _ _
  | guard _ _ h => exact .guard _ _ (h.substitute σ)
  | branch_left _ _ _ ih => exact .branch_left _ _ ih
  | branch_right _ _ _ ih => exact .branch_right _ _ ih
  | seq_left _ _ ih => exact .seq_left _ ih
  | seq_right _ _ ih => exact .seq_right _ ih

theorem Steps.substitute {source target : Nat} {p q : Program Op source i j}
    (steps : Steps p q) (σ : Substitution source target) : Steps (p.substitute σ) (q.substitute σ) :=
  steps.lift (fun p => p.substitute σ) (fun _ _ h => h.substitute σ)

def nodes : {i j : I} → Program Op arity i j → Nat
  | _, _, .identity | _, _, .atom _ => 1
  | _, _, .seq p q => 1 + nodes p + nodes q
  | _, _, .branch g p q => 1 + Indexed.nodes g + nodes p + nodes q

/-- Reassociation preserves nodes but decreases the weight of left sequence subtrees. -/
def leftWeight : {i j : I} → Program Op arity i j → Nat
  | _, _, .identity | _, _, .atom _ => 0
  | _, _, .seq p q => nodes p + leftWeight p + leftWeight q
  | _, _, .branch _ p q => leftWeight p + leftWeight q

theorem Step.measure {p q : Program Op arity i j} (h : Step p q) :
    nodes q ≤ nodes p ∧ leftWeight q ≤ leftWeight p ∧
      nodes q + leftWeight q < nodes p + leftWeight p := by
  induction h with
  | identity_left | identity_right | yes | no | same | associate =>
    simp only [nodes, leftWeight]
    omega
  | guard _ _ h =>
    have := h.decreases
    simp only [nodes, leftWeight]
    omega
  | branch_left _ _ _ ih | branch_right _ _ _ ih | seq_left _ _ ih | seq_right _ _ ih =>
    simp only [nodes, leftWeight]
    omega

theorem terminating : WellFounded (fun q p : Program Op arity i j => Step p q) :=
  (measure (fun p => nodes p + leftWeight p)).wf.mono (fun _ _ h => h.measure.2.2)

end Vav.Sequential

/-- info: 'Vav.Sequential.Program' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.Sequential.Program

/-- info: 'Vav.Sequential.Program.substitute' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.Sequential.Program.substitute

/-- info: 'Vav.Sequential.substitute_id' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Sequential.substitute_id

/-- info: 'Vav.Sequential.substitute_comp' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Sequential.substitute_comp

/-- info: 'Vav.Sequential.Step' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.Sequential.Step

/-- info: 'Vav.Sequential.Steps' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.Sequential.Steps

/-- info: 'Vav.Sequential.Step.substitute' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.Sequential.Step.substitute

/-- info: 'Vav.Sequential.Steps.substitute' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.Sequential.Steps.substitute

/-- info: 'Vav.Sequential.nodes' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.Sequential.nodes

/-- info: 'Vav.Sequential.leftWeight' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.Sequential.leftWeight

/-- info: 'Vav.Sequential.Step.measure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Sequential.Step.measure

/-- info: 'Vav.Sequential.terminating' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Sequential.terminating
