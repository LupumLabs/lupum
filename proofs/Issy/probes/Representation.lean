import ScopedProbe.Formula
import Minerva.Issy.Interpretation

/-! Every cached conclusion and occurrence belongs to the retained derivation. -/

namespace ScopedProbe

open Aeneas Aeneas.Std Result issy_scoped_probe Minerva.Issy

def position {Γ : List (Minerva.Issy.Formula String)} {p} : Variable Γ p → Nat
  | .here => 0
  | .there prior => position prior + 1

def proofNodes {Γ : List (Minerva.Issy.Formula String)} {p} : Derivation Γ p → Nat
  | .hypothesis _ => 1
  | .introduce body => proofNodes body + 1
  | .eliminate function argument => proofNodes function + proofNodes argument + 1

def proofDepth {Γ : List (Minerva.Issy.Formula String)} {p} : Derivation Γ p → Nat
  | .hypothesis _ => 1
  | .introduce body => proofDepth body + 1
  | .eliminate function argument => 1 + max (proofDepth function) (proofDepth argument)

inductive TreeRep : {Γ : List (Minerva.Issy.Formula String)} → {p : Minerva.Issy.Formula String} →
    scoped.Tree → Derivation Γ p → Prop where
  | hypothesis {Γ p} {slot : Variable Γ p} {index : Usize} {conclusion : formula.Formula}
      (valid : ResourceValid conclusion) (meaning : decode conclusion = p)
      (offset : index.val = position slot) :
      TreeRep (.mk (.Variable index) conclusion 1#usize 1#usize) (.hypothesis slot)
  | introduce {Γ p q} {body : scoped.Tree} {derivation : Derivation (p :: Γ) q}
      {domain conclusion : formula.Formula} {nodes depth : Usize}
      (bodyRep : TreeRep body derivation)
      (domainValid : ResourceValid domain) (domainMeaning : decode domain = p)
      (conclusionValid : ResourceValid conclusion)
      (meaning : decode conclusion = .imp p q)
      (nodeCount : nodes.val = body.nodes.val + 1)
      (treeDepth : depth.val = body.depth.val + 1)
      (nodeBound : nodes.val ≤ 255) (depthBound : depth.val ≤ 32) :
      TreeRep (.mk (.Introduce domain body) conclusion nodes depth) (.introduce derivation)
  | eliminate {Γ p q} {function argument : scoped.Tree}
      {functionProof : Derivation Γ (.imp p q)} {argumentProof : Derivation Γ p}
      {conclusion : formula.Formula} {nodes depth : Usize}
      (functionRep : TreeRep function functionProof) (argumentRep : TreeRep argument argumentProof)
      (conclusionValid : ResourceValid conclusion) (meaning : decode conclusion = q)
      (nodeCount : nodes.val = function.nodes.val + argument.nodes.val + 1)
      (treeDepth : depth.val = 1 + max function.depth.val argument.depth.val)
      (nodeBound : nodes.val ≤ 255) (depthBound : depth.val ≤ 32) :
      TreeRep (.mk (.Eliminate function argument) conclusion nodes depth)
        (.eliminate functionProof argumentProof)

structure ScopedRep {Γ : List (Minerva.Issy.Formula String)} {p : Minerva.Issy.Formula String}
    (term : scoped.Term) (derivation : Derivation Γ p) : Prop where
  scope : term.scope.val.map decode = Γ
  formulas : ∀ proposition ∈ term.scope.val, ResourceValid proposition
  bounded : term.scope.val.length ≤ 32
  tree : TreeRep term.tree derivation

namespace TreeRep

theorem conclusion_valid {Γ p} {tree : scoped.Tree} {derivation : Derivation Γ p}
    (represented : TreeRep tree derivation) : ResourceValid tree.conclusion := by
  cases represented <;> assumption

theorem conclusion_meaning {Γ p} {tree : scoped.Tree} {derivation : Derivation Γ p}
    (represented : TreeRep tree derivation) : decode tree.conclusion = p := by
  cases represented <;> assumption

theorem bounds {Γ p} {tree : scoped.Tree} {derivation : Derivation Γ p}
    (represented : TreeRep tree derivation) : tree.nodes.val ≤ 255 ∧ tree.depth.val ≤ 32 := by
  cases represented with
  | hypothesis => simp [scoped.Tree.nodes, scoped.Tree.depth]
  | introduce _ _ _ _ _ _ _ hn hd => exact ⟨hn, hd⟩
  | eliminate _ _ _ _ _ _ hn hd => exact ⟨hn, hd⟩

theorem measures {Γ p} {tree : scoped.Tree} {derivation : Derivation Γ p}
    (represented : TreeRep tree derivation) :
    tree.nodes.val = proofNodes derivation ∧ tree.depth.val = proofDepth derivation := by
  induction represented with
  | hypothesis => exact ⟨rfl, rfl⟩
  | introduce _ _ _ _ _ hn hd _ _ ih =>
      simp only [proofNodes, proofDepth, scoped.Tree.nodes, scoped.Tree.depth]
      exact ⟨hn.trans (congrArg (· + 1) ih.1), hd.trans (congrArg (· + 1) ih.2)⟩
  | eliminate _ _ _ _ hn hd _ _ ihf iha =>
      simp only [proofNodes, proofDepth, scoped.Tree.nodes, scoped.Tree.depth]
      simpa only [← ihf.1, ← ihf.2, ← iha.1, ← iha.2] using And.intro hn hd

end TreeRep

theorem position_lookup {Γ : List (Minerva.Issy.Formula String)} {p} (slot : Variable Γ p) :
    Γ[position slot]? = some p := by
  induction slot with
  | here => rfl
  | there _ ih => simpa [position] using ih

theorem position_bound {Γ : List (Minerva.Issy.Formula String)} {p} (slot : Variable Γ p) :
    position slot < Γ.length := by
  have lookup := position_lookup slot
  by_contra outside
  rw [List.getElem?_eq_none (by omega)] at lookup
  cases lookup

theorem scope_injective {left right : List formula.Formula}
    (hl : ∀ proposition ∈ left, ResourceValid proposition)
    (hr : ∀ proposition ∈ right, ResourceValid proposition)
    (same : left.map decode = right.map decode) : left = right := by
  induction left generalizing right with
  | nil => simpa using same
  | cons head rest ih =>
    cases right with
    | nil => simp at same
    | cons other tail =>
      simp only [List.map_cons, List.cons.injEq] at same
      have heads := ResourceValid.decode_injective
        (hl head List.mem_cons_self) (hr other List.mem_cons_self) same.1
      have tails := ih (fun p hp => hl p (List.mem_cons_of_mem _ hp))
        (fun p hp => hr p (List.mem_cons_of_mem _ hp)) same.2
      simp only [heads, tails]

theorem ScopedRep.same_scope {Γ p q} {left right : scoped.Term}
    {dl : Derivation Γ p} {dr : Derivation Γ q}
    (hl : ScopedRep left dl) (hr : ScopedRep right dr) : left.scope.val = right.scope.val :=
  scope_injective hl.formulas hr.formulas (hl.scope.trans hr.scope.symm)

theorem TreeRep.variable_lookup {Γ p} {index nodes depth : Usize}
    {conclusion : formula.Formula} {derivation : Derivation Γ p}
    (represented : TreeRep (.mk (.Variable index) conclusion nodes depth) derivation)
    (scope : List formula.Formula) (context : scope.map decode = Γ)
    (valid : ∀ proposition ∈ scope, ResourceValid proposition) :
    scope[index.val]? = some conclusion := by
  cases represented with
  | @hypothesis _ _ slot _ _ conclusionValid meaning offset =>
    have bound := position_bound slot
    have lookup := position_lookup slot
    rw [← offset] at bound lookup
    rw [← context, List.length_map] at bound
    rw [← context, List.getElem?_map, List.getElem?_eq_getElem bound] at lookup
    simp only [Option.map_some, Option.some.injEq] at lookup
    have same := ResourceValid.decode_injective
      (valid scope[index.val] (List.getElem_mem bound)) conclusionValid (lookup.trans meaning.symm)
    rw [List.getElem?_eq_getElem bound, same]

theorem TreeRep.introduction_cache {Γ p} {domain conclusion : formula.Formula}
    {body : scoped.Tree} {nodes depth : Usize} {derivation : Derivation Γ p}
    (represented : TreeRep (.mk (.Introduce domain body) conclusion nodes depth) derivation) :
    domain.implies body.conclusion = ok (.Ok conclusion) := by
  cases represented with
  | introduce bodyRep domainValid domainMeaning conclusionValid meaning _ _ _ _ =>
    apply ResourceValid.implies_returns domainValid bodyRep.conclusion_valid conclusionValid
    rw [domainMeaning, bodyRep.conclusion_meaning]
    exact meaning

theorem TreeRep.elimination_cache {Γ p} {conclusion : formula.Formula}
    {function argument : scoped.Tree} {nodes depth : Usize} {derivation : Derivation Γ p}
    (represented : TreeRep (.mk (.Eliminate function argument) conclusion nodes depth) derivation) :
    function.conclusion.apply argument.conclusion = ok (.Ok conclusion) := by
  cases represented with
  | eliminate functionRep argumentRep conclusionValid meaning _ _ _ _ =>
    apply ResourceValid.apply_returns functionRep.conclusion_valid argumentRep.conclusion_valid conclusionValid
    rw [functionRep.conclusion_meaning, argumentRep.conclusion_meaning, meaning]

end ScopedProbe

/-- info: 'ScopedProbe.position' does not depend on any axioms -/
#guard_msgs in
#print axioms ScopedProbe.position

/-- info: 'ScopedProbe.proofNodes' does not depend on any axioms -/
#guard_msgs in
#print axioms ScopedProbe.proofNodes

/-- info: 'ScopedProbe.proofDepth' does not depend on any axioms -/
#guard_msgs in
#print axioms ScopedProbe.proofDepth

/-- info: 'ScopedProbe.TreeRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.TreeRep

/-- info: 'ScopedProbe.ScopedRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.ScopedRep

/-- info: 'ScopedProbe.TreeRep.conclusion_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.TreeRep.conclusion_valid

/-- info: 'ScopedProbe.TreeRep.conclusion_meaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.TreeRep.conclusion_meaning

/-- info: 'ScopedProbe.TreeRep.bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.TreeRep.bounds

/-- info: 'ScopedProbe.TreeRep.measures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.TreeRep.measures

/-- info: 'ScopedProbe.position_lookup' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ScopedProbe.position_lookup

/-- info: 'ScopedProbe.position_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.position_bound

/-- info: 'ScopedProbe.scope_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.scope_injective

/-- info: 'ScopedProbe.ScopedRep.same_scope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.ScopedRep.same_scope

/-- info: 'ScopedProbe.TreeRep.variable_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.TreeRep.variable_lookup

/-- info: 'ScopedProbe.TreeRep.introduction_cache' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.TreeRep.introduction_cache

/-- info: 'ScopedProbe.TreeRep.elimination_cache' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.TreeRep.elimination_cache
