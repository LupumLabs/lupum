import Vav.IndexedSubstitution

/-! Substitution costs can be measured without constructing the substituted tree. -/

namespace Vav.Indexed

/-- Every term has a root, and each path visits distinct nodes. -/
structure Size where
  nodes : Nat
  depth : Nat
  depth_pos : 0 < depth
  depth_le_nodes : depth ≤ nodes

def Size.leaf : Size := ⟨1, 1, by decide, Nat.le_refl _⟩

def Size.branch (condition yes no : Size) : Size where
  nodes := 1 + condition.nodes + yes.nodes + no.nodes
  depth := 1 + max condition.depth (max yes.depth no.depth)
  depth_pos := by omega
  depth_le_nodes := by
    have := condition.depth_le_nodes
    have := yes.depth_le_nodes
    have := no.depth_le_nodes
    omega

/-- A parameter contributes its replacement's complete size. -/
def Term.measureWith {arity : Nat} (weights : Fin arity → Size) : Term arity → Size
  | .lit _ => .leaf
  | .param slot => weights slot
  | .branch condition yes no =>
      .branch (condition.measureWith weights) (yes.measureWith weights) (no.measureWith weights)

def Term.measure {arity : Nat} (term : Term arity) : Size :=
  term.measureWith (fun _ => .leaf)

theorem measure_nodes {arity : Nat} (term : Term arity) :
    term.measure.nodes = nodes term := by
  induction term with
  | lit | param => rfl
  | branch condition yes no ihc ihy ihn =>
      simp only [Term.measure, Term.measureWith, Size.branch] at *
      simp only [nodes, ← ihc, ← ihy, ← ihn]

theorem measureWith_substitute {source target : Nat} (σ : Substitution source target)
    (weights : Fin target → Size) (term : Term source) :
    (term.substitute σ).measureWith weights =
      term.measureWith (fun slot => (σ slot).measureWith weights) := by
  induction term with
  | lit | param => rfl
  | branch condition yes no ihc ihy ihn =>
      simp only [Term.substitute, Term.measureWith, ihc, ihy, ihn]

theorem measure_substitute {source target : Nat} (σ : Substitution source target)
    (term : Term source) :
    (term.substitute σ).measure = term.measureWith (fun slot => (σ slot).measure) :=
  measureWith_substitute σ (fun _ => .leaf) term

theorem measure_rename {source target : Nat} (ρ : Fin source → Fin target)
    (term : Term source) :
    (term.substitute (fun slot => .param (ρ slot))).measure = term.measure := by
  rw [measure_substitute]
  rfl

theorem measureWith_nodes_le {arity : Nat} (weights : Fin arity → Size)
    (term : Term arity) (bound : Nat) (positive : 0 < bound)
    (bounded : ∀ slot, (weights slot).nodes ≤ bound) :
    (term.measureWith weights).nodes ≤ nodes term * bound := by
  induction term with
  | lit => simpa [Term.measureWith, Size.leaf, nodes] using Nat.succ_le_of_lt positive
  | param slot => simpa [Term.measureWith, nodes] using bounded slot
  | branch condition yes no ihc ihy ihn =>
      simp only [Term.measureWith, Size.branch, nodes, Nat.add_mul, Nat.one_mul]
      omega

theorem measureWith_depth_le {arity : Nat} (weights : Fin arity → Size)
    (term : Term arity) (bound : Nat) (positive : 0 < bound)
    (bounded : ∀ slot, (weights slot).depth ≤ bound) :
    (term.measureWith weights).depth + 1 ≤ term.measure.depth + bound := by
  induction term with
  | lit => simp [Term.measureWith, Term.measure, Size.leaf]; omega
  | param slot =>
      have := bounded slot
      simp [Term.measureWith, Term.measure, Size.leaf]
      omega
  | branch condition yes no ihc ihy ihn =>
      simp only [Term.measureWith, Term.measure, Size.branch] at *
      omega

theorem measure_lift {source target : Nat} (σ : Substitution source target) :
    (fun slot => (σ.lift slot).measure) =
      Fin.cases Size.leaf (fun slot => (σ slot).measure) := by
  funext slot
  refine Fin.cases rfl (fun tail => ?_) slot
  exact measure_rename Fin.succ (σ tail)

theorem measure_lifted_substitute {source target : Nat} (σ : Substitution source target)
    (condition : Term (source + 1)) :
    (condition.substitute σ.lift).measure =
      condition.measureWith (Fin.cases Size.leaf (fun slot => (σ slot).measure)) := by
  rw [measure_substitute, measure_lift]

theorem lifted_nodes_le {source target : Nat} (σ : Substitution source target)
    (condition : Term (source + 1)) (bound : Nat) (positive : 0 < bound)
    (bounded : ∀ slot, nodes (σ slot) ≤ bound) :
    nodes (condition.substitute σ.lift) ≤ nodes condition * bound := by
  rw [← measure_nodes, measure_lifted_substitute]
  apply measureWith_nodes_le _ _ bound positive
  intro slot
  refine Fin.cases (by simpa [Size.leaf] using Nat.succ_le_of_lt positive) (fun tail => ?_) slot
  simpa only [Fin.cases_succ, measure_nodes] using bounded tail

theorem lifted_depth_le {source target : Nat} (σ : Substitution source target)
    (condition : Term (source + 1)) (bound : Nat) (positive : 0 < bound)
    (bounded : ∀ slot, (σ slot).measure.depth ≤ bound) :
    (condition.substitute σ.lift).measure.depth + 1 ≤ condition.measure.depth + bound := by
  rw [measure_lifted_substitute]
  apply measureWith_depth_le _ _ bound positive
  intro slot
  exact Fin.cases (by simpa [Size.leaf] using Nat.succ_le_of_lt positive) bounded slot

end Vav.Indexed

/-- info: 'Vav.Indexed.Size' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.Indexed.Size

/-- info: 'Vav.Indexed.Size.leaf' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.Indexed.Size.leaf

/-- info: 'Vav.Indexed.Size.branch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Indexed.Size.branch

/-- info: 'Vav.Indexed.Term.measureWith' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Indexed.Term.measureWith

/-- info: 'Vav.Indexed.Term.measure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Indexed.Term.measure

/-- info: 'Vav.Indexed.measure_nodes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Indexed.measure_nodes

/-- info: 'Vav.Indexed.measureWith_substitute' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Indexed.measureWith_substitute

/-- info: 'Vav.Indexed.measure_substitute' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Indexed.measure_substitute

/-- info: 'Vav.Indexed.measure_rename' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Indexed.measure_rename

/-- info: 'Vav.Indexed.measureWith_nodes_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Indexed.measureWith_nodes_le

/-- info: 'Vav.Indexed.measureWith_depth_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Indexed.measureWith_depth_le

/-- info: 'Vav.Indexed.measure_lift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Indexed.measure_lift

/-- info: 'Vav.Indexed.measure_lifted_substitute' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Indexed.measure_lifted_substitute

/-- info: 'Vav.Indexed.lifted_nodes_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Indexed.lifted_nodes_le

/-- info: 'Vav.Indexed.lifted_depth_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Indexed.lifted_depth_le
