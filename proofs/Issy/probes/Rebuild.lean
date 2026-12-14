import ScopedProbe.Introduction
import ScopedProbe.Elimination

namespace ScopedProbe

open Aeneas Aeneas.Std Result issy_scoped_probe Minerva.Issy

theorem TreeRep.introduce_run {Γ p} {domain conclusion : formula.Formula}
    {body : scoped.Tree} {nodes depth : Usize} {derivation : Derivation Γ p}
    (represented : TreeRep (.mk (.Introduce domain body) conclusion nodes depth) derivation) :
    scoped.Tree.introduce domain body = ok (.Ok (.mk (.Introduce domain body) conclusion nodes depth)) := by
  have cache := represented.introduction_cache
  cases represented with
  | introduce bodyRep _ _ _ _ hn hd nodeBound depthBound =>
    obtain ⟨actualNodes, actualDepth, nodesValue, depthValue, run⟩ :=
      tree_introduce_exact domain body bodyRep.bounds
    have nodesSame : actualNodes = nodes := UScalar.eq_of_val_eq (nodesValue.trans hn.symm)
    have depthSame : actualDepth = depth := UScalar.eq_of_val_eq (depthValue.trans hd.symm)
    subst actualNodes actualDepth
    rw [run, if_neg (by omega), if_neg (by omega), cache]
    rfl

theorem TreeRep.eliminate_run {Γ p} {function argument : scoped.Tree}
    {conclusion : formula.Formula} {nodes depth : Usize} {derivation : Derivation Γ p}
    (represented : TreeRep (.mk (.Eliminate function argument) conclusion nodes depth) derivation) :
    scoped.Tree.eliminate function argument =
      ok (.Ok (.mk (.Eliminate function argument) conclusion nodes depth)) := by
  have cache := represented.elimination_cache
  cases represented with
  | eliminate functionRep argumentRep _ _ hn hd nodeBound depthBound =>
    obtain ⟨actualNodes, actualDepth, nodesValue, depthValue, run⟩ :=
      tree_eliminate_exact function argument functionRep.bounds argumentRep.bounds
    have nodesSame : actualNodes = nodes := UScalar.eq_of_val_eq (nodesValue.trans hn.symm)
    have depthSame : actualDepth = depth := UScalar.eq_of_val_eq (depthValue.trans hd.symm)
    subst actualNodes actualDepth
    rw [run, cache]
    simp only [bind_tc_ok, if_neg (by omega : ¬255 < nodes.val), if_neg (by omega : ¬32 < depth.val)]

end ScopedProbe

/-- info: 'ScopedProbe.TreeRep.introduce_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.TreeRep.introduce_run

/-- info: 'ScopedProbe.TreeRep.eliminate_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ScopedProbe.TreeRep.eliminate_run
