import ScopedProbe.Operations

namespace ScopedProbe

open Aeneas Aeneas.Std Result issy_scoped_probe Minerva.Issy

def introductionError (domain : formula.Formula) (body : scoped.Tree) : Option scoped.Error :=
  if 255 < body.nodes.val + 1 then some .Nodes
  else if 32 < body.depth.val + 1 then some .Depth
  else if 255 < 1 + domain.nodes.val + body.conclusion.nodes.val then some (.TypeLimit .Nodes)
  else if 32 < 1 + max domain.depth.val body.conclusion.depth.val then some (.TypeLimit .Depth)
  else none

theorem tree_introduce_exact (domain : formula.Formula) (body : scoped.Tree)
    (bounded : body.nodes.val ≤ 255 ∧ body.depth.val ≤ 32) :
    ∃ nodes depth : Usize,
      nodes.val = body.nodes.val + 1 ∧ depth.val = body.depth.val + 1 ∧
      scoped.Tree.introduce domain body =
        (if 255 < nodes.val then ok (.Err .Nodes)
        else if 32 < depth.val then ok (.Err .Depth)
        else (do
          let result ← domain.implies body.conclusion
          match result with
          | .Ok conclusion => ok (.Ok (.mk (.Introduce domain body) conclusion nodes depth))
          | .Err error => ok (.Err (.TypeLimit error))) :
          Result (core.result.Result scoped.Tree scoped.Error)) := by
  obtain ⟨nodes, nodesRun, nodesValue⟩ := WP.spec_imp_exists
    (Usize.add_spec (x := body.nodes) (y := 1#usize) (by scalar_tac))
  obtain ⟨depth, depthRun, depthValue⟩ := WP.spec_imp_exists
    (Usize.add_spec (x := body.depth) (y := 1#usize) (by scalar_tac))
  refine ⟨nodes, depth, by simpa using nodesValue, by simpa using depthValue, ?_⟩
  by_cases hn : 255 < nodes.val <;> by_cases hd : 32 < depth.val
  all_goals cases returned : domain.implies body.conclusion with
    | fail error => simp [scoped.Tree.introduce, nodesRun, depthRun, scoped.check_size,
        scoped.MAX_NODES, scoped.MAX_DEPTH, hn, hd, returned]; rfl
    | div => simp [scoped.Tree.introduce, nodesRun, depthRun, scoped.check_size,
        scoped.MAX_NODES, scoped.MAX_DEPTH, hn, hd, returned]; rfl
    | ok result => cases result <;>
        simp [scoped.Tree.introduce, nodesRun, depthRun, scoped.check_size,
          scoped.MAX_NODES, scoped.MAX_DEPTH, hn, hd, returned,
          formula.Formula.Insts.CoreCloneClone.clone, copy_tree_exact] <;> rfl

theorem tree_introduce_total {Γ p q} (domain : formula.Formula) (body : scoped.Tree)
    (derivation : Derivation (p :: Γ) q) (represented : TreeRep body derivation)
    (domainValid : ResourceValid domain) (domainMeaning : decode domain = p) :
    ∃ outcome, scoped.Tree.introduce domain body = ok outcome ∧
      match outcome with
      | .Ok output => TreeRep output (.introduce derivation) ∧ introductionError domain body = none
      | .Err error => introductionError domain body = some error := by
  obtain ⟨nodes, depth, hn, hd, run⟩ := tree_introduce_exact domain body represented.bounds
  obtain ⟨fnodes, fdepth, hfn, hfd, formulaRun⟩ :=
    ResourceValid.implies_exact domainValid represented.conclusion_valid
  have classified : introductionError domain body =
      if 255 < nodes.val then some .Nodes
      else if 32 < depth.val then some .Depth
      else if 255 < fnodes.val then some (.TypeLimit .Nodes)
      else if 32 < fdepth.val then some (.TypeLimit .Depth) else none := by
    simp only [introductionError, ← hn, ← hd, ← hfn, ← hfd]
  rw [run]
  split
  next nodeExceeded =>
    exact ⟨.Err .Nodes, rfl, by simp only [classified, if_pos nodeExceeded]⟩
  next nodeWithin =>
    split
    next depthExceeded =>
      exact ⟨.Err .Depth, rfl, by simp only [classified, if_neg nodeWithin, if_pos depthExceeded]⟩
    next depthWithin =>
      rw [formulaRun]
      split
      next formulaNodesExceeded =>
        exact ⟨.Err (.TypeLimit .Nodes), rfl,
          by simp only [classified, if_neg nodeWithin, if_neg depthWithin, if_pos formulaNodesExceeded]⟩
      next formulaNodesWithin =>
        split
        next formulaDepthExceeded =>
          exact ⟨.Err (.TypeLimit .Depth), rfl,
            by simp only [classified, if_neg nodeWithin, if_neg depthWithin,
              if_neg formulaNodesWithin, if_pos formulaDepthExceeded]⟩
        next formulaDepthWithin =>
          refine ⟨.Ok (.mk (.Introduce domain body)
            (.mk (.Implication domain body.conclusion) fnodes fdepth) nodes depth), rfl, ?_, ?_⟩
          · apply TreeRep.introduce represented domainValid domainMeaning
            · exact Issy.ResourceValid.implication domainValid represented.conclusion_valid
                (by simpa using hfn) (by simpa using hfd) (by omega) (by omega)
            · simp only [decode, toCore, Issy.decode]
              exact congrArg₂ Minerva.Issy.Formula.imp domainMeaning represented.conclusion_meaning
            · exact hn
            · exact hd
            · omega
            · omega
          · simp only [classified, if_neg nodeWithin, if_neg depthWithin,
              if_neg formulaNodesWithin, if_neg formulaDepthWithin]

theorem introduce_empty (body : scoped.Term) (empty : body.scope.val = []) :
    issy_scoped_probe.introduce body = ok (.Err .ExpectedBinder) := by
  simp [issy_scoped_probe.introduce, scoped.Term.introduce, core.slice.Slice.is_empty,
    Slice.length, alloc.vec.Vec.deref, empty]

theorem introduce_nonempty_exact (body : scoped.Term) (domain : formula.Formula)
    (tail : List formula.Formula) (context : body.scope.val = domain :: tail)
    (bounded : body.scope.val.length ≤ 32) :
    ∃ copied : alloc.vec.Vec formula.Formula, copied.val = tail ∧
      issy_scoped_probe.introduce body = (do
        let outcome ← scoped.Tree.introduce domain body.tree
        match outcome with
        | .Ok tree => ok (.Ok ⟨copied, tree⟩)
        | .Err error => ok (.Err error) : Result (core.result.Result scoped.Term scoped.Error)) := by
  obtain ⟨head, indexed, headValue⟩ := WP.spec_imp_exists
    (alloc.vec.Vec.index_usize_spec body.scope 0#usize (by simp [context]))
  have headEqual : head = domain := by simpa [context] using headValue
  subst head
  obtain ⟨rest, sliced, restValue, restLength⟩ := WP.spec_imp_exists
    (alloc.vec.Vec.index_RangeFrom_spec body.scope ⟨1#usize⟩ (by
      change 1 ≤ body.scope.val.length
      simp [context]))
  have restEqual : rest.val = tail := by simpa [context] using restValue
  obtain ⟨copied, copyRun, copiedValue⟩ := copy_scope_exact rest (by
    rw [restEqual]
    rw [context] at bounded
    simpa using Nat.le_trans (Nat.le_succ tail.length) bounded)
  refine ⟨copied, copiedValue.trans restEqual, ?_⟩
  cases returned : scoped.Tree.introduce domain body.tree with
  | fail error => simp [issy_scoped_probe.introduce, scoped.Term.introduce, core.slice.Slice.is_empty,
      Slice.length, alloc.vec.Vec.deref, context, indexed, copy_exact, returned]
  | div => simp [issy_scoped_probe.introduce, scoped.Term.introduce, core.slice.Slice.is_empty,
      Slice.length, alloc.vec.Vec.deref, context, indexed, copy_exact, returned]
  | ok outcome => cases outcome <;>
      simp [issy_scoped_probe.introduce, scoped.Term.introduce, core.slice.Slice.is_empty,
        Slice.length, alloc.vec.Vec.deref, context, indexed, copy_exact, returned, sliced, copyRun] <;> rfl

theorem introduce_rep {Γ p q} (body : scoped.Term) (derivation : Derivation (p :: Γ) q)
    (represented : ScopedRep body derivation) :
    ∃ domain outcome, body.scope.val.head? = some domain ∧
      issy_scoped_probe.introduce body = ok outcome ∧
      match outcome with
      | .Ok output => ScopedRep output (.introduce derivation) ∧ introductionError domain body.tree = none
      | .Err error => introductionError domain body.tree = some error := by
  have context := represented.scope
  cases raw : body.scope.val with
  | nil => simp [raw] at context
  | cons domain tail =>
    rw [raw] at context
    obtain ⟨domainMeaning, tailContext⟩ := List.cons.inj context
    obtain ⟨copied, copiedValue, run⟩ :=
      introduce_nonempty_exact body domain tail raw represented.bounded
    have domainValid : ResourceValid domain := represented.formulas domain (by simp [raw])
    obtain ⟨outcome, returned, contract⟩ :=
      tree_introduce_total domain body.tree derivation represented.tree domainValid domainMeaning
    rw [run, returned]
    cases outcome with
    | Err error => exact ⟨domain, .Err error, rfl, rfl, contract⟩
    | Ok tree =>
      refine ⟨domain, .Ok ⟨copied, tree⟩, rfl, rfl, ?_, contract.2⟩
      exact {
        scope := by simpa only [copiedValue] using tailContext
        formulas := by
          intro proposition member
          rw [copiedValue] at member
          exact represented.formulas proposition (by simp [raw, member])
        bounded := by
          have bound := represented.bounded
          rw [raw] at bound
          simpa only [copiedValue] using Nat.le_trans (Nat.le_succ tail.length) bound
        tree := contract.1
      }

def introduceError (body : scoped.Term) : Option scoped.Error :=
  match body.scope.val.head? with
  | none => some .ExpectedBinder
  | some domain => introductionError domain body.tree

theorem introduce_classified {Γ p} (body : scoped.Term) (derivation : Derivation Γ p)
    (represented : ScopedRep body derivation) :
    ∃ outcome, issy_scoped_probe.introduce body = ok outcome ∧
      introduceError body = match outcome with | .Ok _ => none | .Err error => some error := by
  cases Γ with
  | nil =>
    have empty : body.scope.val = [] := List.map_eq_nil_iff.mp represented.scope
    exact ⟨.Err .ExpectedBinder, introduce_empty body empty, by simp [introduceError, empty]⟩
  | cons domain tail =>
    obtain ⟨raw, outcome, head, returned, contract⟩ := introduce_rep body derivation represented
    refine ⟨outcome, returned, ?_⟩
    simp only [introduceError, head]
    cases outcome with
    | Ok output => exact contract.2
    | Err error => exact contract

theorem introduce_refused_iff {Γ p} (body : scoped.Term) (derivation : Derivation Γ p)
    (represented : ScopedRep body derivation) (error : scoped.Error) :
    issy_scoped_probe.introduce body = ok (.Err error) ↔ introduceError body = some error := by
  obtain ⟨outcome, returned, classified⟩ := introduce_classified body derivation represented
  rw [returned, classified]
  cases outcome <;> simp

theorem introduce_accepts_iff {Γ p} (body : scoped.Term) (derivation : Derivation Γ p)
    (represented : ScopedRep body derivation) :
    (∃ output, issy_scoped_probe.introduce body = ok (.Ok output)) ↔ introduceError body = none := by
  obtain ⟨outcome, returned, classified⟩ := introduce_classified body derivation represented
  rw [returned, classified]
  cases outcome <;> simp

end ScopedProbe

/-- info: 'ScopedProbe.introductionError' does not depend on any axioms -/
#guard_msgs in
#print axioms ScopedProbe.introductionError

/-- info: 'ScopedProbe.tree_introduce_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.tree_introduce_exact

/-- info: 'ScopedProbe.tree_introduce_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.tree_introduce_total

/-- info: 'ScopedProbe.introduce_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.introduce_empty

/-- info: 'ScopedProbe.introduce_nonempty_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.introduce_nonempty_exact

/-- info: 'ScopedProbe.introduce_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.introduce_rep

/-- info: 'ScopedProbe.introduceError' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ScopedProbe.introduceError

/-- info: 'ScopedProbe.introduce_classified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.introduce_classified

/-- info: 'ScopedProbe.introduce_refused_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.introduce_refused_iff

/-- info: 'ScopedProbe.introduce_accepts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.introduce_accepts_iff
