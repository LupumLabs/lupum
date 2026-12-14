import MinervaOrder.FutureEvidencePolynomial

/-!
# Selected witnesses for finite endpoint observations

Graph references point only to earlier nodes. Pruning removes identities from
native input rows while retaining selected identities with their entire masks.
It makes no assumption about births outside the observed endpoint.
-/

namespace MinervaOrder.FutureEvidence.Polynomial

open CategoryTheory

universe w

variable {arity : Nat} {Constant Callable : Type*}

def Expr.evalRows [DecidableEq Callable] (constant : Constant → Finset Callable)
    (input : Fin arity → Finset Callable) : Expr arity Constant → Finset Callable
  | .var i => input i
  | .empty => ∅
  | .const c => constant c
  | .union p q => p.evalRows constant input ∪ q.evalRows constant input
  | .inter p q => p.evalRows constant input ∩ q.evalRows constant input

theorem Expr.mem_evalRows [DecidableEq Callable] (p : Expr arity Constant)
    (constant : Constant → Finset Callable) (input : Fin arity → Finset Callable)
    (f : Callable) :
    f ∈ p.evalRows constant input ↔
      p.truth (fun c => decide (f ∈ constant c)) (fun i => decide (f ∈ input i)) = true := by
  induction p <;> simp_all [evalRows, truth]

theorem Expr.evalRows_native {W : Type w} [Preorder W] {B : W ⥤ Type w}
    {root target : W} (p : Expr arity Constant) (constant : Constant → Behavior B root)
    (input : Fin arity → Behavior B root) (arrow : root ⟶ target) :
    letI := Classical.decEq (B.obj target)
    p.evalRows (fun c => (constant c).app arrow) (fun i => (input i).app arrow) =
      (p.eval constant input).app arrow := by
  classical
  apply Finset.ext
  intro f
  rw [mem_evalRows, mem_eval]

theorem Expr.evalRows_prune_subset [DecidableEq Callable] (p : Expr arity Constant)
    (constant : Constant → Finset Callable) (input : Fin arity → Finset Callable)
    (keep : Finset Callable) :
    p.evalRows constant (fun i => input i ∩ keep) ⊆ p.evalRows constant input := by
  induction p with
  | var i => exact Finset.inter_subset_left
  | empty | const _ => exact Finset.Subset.refl _
  | union p q hp hq => exact Finset.union_subset_union hp hq
  | inter p q hp hq => exact Finset.inter_subset_inter hp hq

theorem Expr.mem_evalRows_prune [DecidableEq Callable] (p : Expr arity Constant)
    (constant : Constant → Finset Callable) (input : Fin arity → Finset Callable)
    {keep : Finset Callable} {f : Callable} (retained : f ∈ keep) :
    f ∈ p.evalRows constant (fun i => input i ∩ keep) ↔ f ∈ p.evalRows constant input := by
  induction p <;> simp_all [evalRows]

namespace Endpoint

variable {inputs masks size : Nat}

structure Environment (Callable : Type*) (inputs masks : Nat) where
  data : Fin inputs → Bool
  rows : Fin masks → Finset Callable
  call : Callable → Bool → Bool

def Environment.prune [DecidableEq Callable]
    (env : Environment Callable inputs masks) (keep : Finset Callable) :
    Environment Callable inputs masks := { env with rows := fun i => env.rows i ∩ keep }

inductive Node (Callable : Type*) (inputs masks previous : Nat) where
  | constant (value : Bool)
  | input (index : Fin inputs)
  | union (left right : Fin previous)
  | inter (left right : Fin previous)
  | call (value : Callable) (argument : Fin previous)
  | app (evidence : Expr masks (Finset Callable)) (argument : Fin previous)

def Node.eval [DecidableEq Callable] (env : Environment Callable inputs masks)
    (previous : Fin size → Bool) : Node Callable inputs masks size → Bool
  | .constant value => value
  | .input index => env.data index
  | .union left right => previous left || previous right
  | .inter left right => previous left && previous right
  | .call value argument => env.call value (previous argument)
  | .app evidence argument =>
      decide (∃ f ∈ evidence.evalRows id env.rows, env.call f (previous argument) = true)

def Node.appCount : Node Callable inputs masks size → Nat
  | .app _ _ => 1
  | _ => 0

theorem Node.exists_support [DecidableEq Callable] (node : Node Callable inputs masks size)
    (env : Environment Callable inputs masks) (previous : Fin size → Bool)
    (named : Finset Callable) (top_named : ∀ f, env.call f false = true → f ∈ named) :
    ∃ selected : Finset Callable, selected.card ≤ node.appCount ∧
      (∀ f ∈ selected, f ∉ named ∧ env.call f = id) ∧
      ∀ keep, named ∪ selected ⊆ keep → node.eval (env.prune keep) previous = node.eval env previous := by
  classical
  cases node with
  | constant value | input index | union left right | inter left right | call value argument =>
    exact ⟨∅, Nat.le_refl _, by simp, by intros; rfl⟩
  | app evidence argument =>
    by_cases active : ∃ f ∈ evidence.evalRows id env.rows, env.call f (previous argument) = true
    · obtain ⟨f, member, supplies⟩ := active
      by_cases is_named : f ∈ named
      · refine ⟨∅, by simp [Node.appCount], by simp, ?_⟩
        intro keep includes
        have retained : f ∈ keep := includes (Finset.mem_union_left _ is_named)
        have member' := (evidence.mem_evalRows_prune id env.rows retained).mpr member
        simp only [Node.eval, Environment.prune]
        rw [decide_eq_true (show ∃ f ∈ evidence.evalRows id env.rows, env.call f (previous argument) = true
          from ⟨f, member, supplies⟩)]
        exact decide_eq_true ⟨f, member', supplies⟩
      · have at_false : env.call f false = false := by
          cases value : env.call f false
          · rfl
          · exact False.elim (is_named (top_named f value))
        have at_true : env.call f true = true := by
          cases input : previous argument
          · rw [input, at_false] at supplies
            contradiction
          · simpa [input] using supplies
        have identity : env.call f = id := by
          funext bit
          cases bit <;> assumption
        refine ⟨{f}, by simp [Node.appCount], ?_, ?_⟩
        · intro g member
          obtain rfl := Finset.mem_singleton.mp member
          exact ⟨is_named, identity⟩
        · intro keep includes
          have retained : f ∈ keep := includes (Finset.mem_union_right _ (Finset.mem_singleton_self _))
          have member' := (evidence.mem_evalRows_prune id env.rows retained).mpr member
          simp only [Node.eval, Environment.prune]
          rw [decide_eq_true (show ∃ f ∈ evidence.evalRows id env.rows, env.call f (previous argument) = true
            from ⟨f, member, supplies⟩)]
          exact decide_eq_true ⟨f, member', supplies⟩
    · refine ⟨∅, by simp [Node.appCount], by simp, ?_⟩
      intro keep _
      have inactive : ¬ ∃ f ∈ evidence.evalRows id (fun i => env.rows i ∩ keep),
          env.call f (previous argument) = true := by
        rintro ⟨f, member, supplies⟩
        exact active ⟨f, evidence.evalRows_prune_subset id env.rows keep member, supplies⟩
      simp [Node.eval, Environment.prune, active, inactive]

inductive Graph (Callable : Type*) (inputs masks : Nat) : Nat → Type _ where
  | empty : Graph Callable inputs masks 0
  | snoc {size : Nat} (previous : Graph Callable inputs masks size)
      (node : Node Callable inputs masks size) : Graph Callable inputs masks (size + 1)

def Graph.eval [DecidableEq Callable] (env : Environment Callable inputs masks) :
    {size : Nat} → Graph Callable inputs masks size → Fin size → Bool
  | _, .empty => Fin.elim0
  | _, .snoc previous node => Fin.lastCases (node.eval env (previous.eval env)) (previous.eval env)

def Graph.appCount : {size : Nat} → Graph Callable inputs masks size → Nat
  | _, .empty => 0
  | _, .snoc previous node => previous.appCount + node.appCount

theorem Graph.exists_support [DecidableEq Callable] (graph : Graph Callable inputs masks size)
    (env : Environment Callable inputs masks) (named : Finset Callable)
    (top_named : ∀ f, env.call f false = true → f ∈ named) :
    ∃ selected : Finset Callable, selected.card ≤ graph.appCount ∧
      (∀ f ∈ selected, f ∉ named ∧ env.call f = id) ∧
      ∀ keep, named ∪ selected ⊆ keep → graph.eval (env.prune keep) = graph.eval env := by
  classical
  induction graph with
  | empty => exact ⟨∅, Nat.le_refl _, by simp, by intros; rfl⟩
  | snoc previous node ih =>
    obtain ⟨old, old_bound, old_identity, old_preserves⟩ := ih
    obtain ⟨new, new_bound, new_identity, new_preserves⟩ :=
      node.exists_support env (previous.eval env) named top_named
    refine ⟨old ∪ new, ?_, ?_, ?_⟩
    · exact (Finset.card_union_le _ _).trans (Nat.add_le_add old_bound new_bound)
    · intro f member
      rcases Finset.mem_union.mp member with member | member
      · exact old_identity f member
      · exact new_identity f member
    · intro keep includes
      have old_included : named ∪ old ⊆ keep := by
        intro f member
        apply includes
        rcases Finset.mem_union.mp member with member | member
        · exact Finset.mem_union_left _ member
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ member)
      have new_included : named ∪ new ⊆ keep := by
        intro f member
        apply includes
        rcases Finset.mem_union.mp member with member | member
        · exact Finset.mem_union_left _ member
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ member)
      simp only [Graph.eval, old_preserves keep old_included, new_preserves keep new_included]

theorem Graph.prune_endpoint [DecidableEq Callable] (graph : Graph Callable inputs masks size)
    (env : Environment Callable inputs masks) (named : Finset Callable)
    (top_named : ∀ f, env.call f false = true → f ∈ named) :
    ∃ selected : Finset Callable, selected.card ≤ graph.appCount ∧
      (∀ f ∈ selected, f ∉ named ∧ env.call f = id) ∧
      graph.eval (env.prune (named ∪ selected)) = graph.eval env ∧
      ∀ i, (env.prune (named ∪ selected)).rows i \ named ⊆ selected := by
  obtain ⟨selected, bound, identity, preserves⟩ := graph.exists_support env named top_named
  refine ⟨selected, bound, identity, preserves _ (Finset.Subset.refl _), ?_⟩
  intro i f member
  change f ∈ (env.rows i ∩ (named ∪ selected)) \ named at member
  have parts := Finset.mem_sdiff.mp member
  exact (Finset.mem_union.mp (Finset.mem_inter.mp parts.1).2).resolve_left parts.2

end Endpoint
end MinervaOrder.FutureEvidence.Polynomial

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Expr.mem_evalRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Expr.mem_evalRows

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Expr.evalRows_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Expr.evalRows_native

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Expr.evalRows_prune_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Expr.evalRows_prune_subset

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Expr.mem_evalRows_prune' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Expr.mem_evalRows_prune

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Endpoint.Node.exists_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Endpoint.Node.exists_support

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Endpoint.Graph.exists_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Endpoint.Graph.exists_support

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Endpoint.Graph.prune_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Endpoint.Graph.prune_endpoint
