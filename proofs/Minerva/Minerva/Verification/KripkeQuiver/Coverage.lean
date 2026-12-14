import Minerva.Verification.KripkeQuiver.Admission

/-! Complete admitted rows lift every finite enumerated path from a represented state.
    Coverage of all enumerated roots is an additional premise. Neither result
    asserts success of a bounded interpreter call or native realization. -/

namespace Minerva.Verification.KripkeQuiver

open Aeneas Aeneas.Std Result
open minerva MinervaOrder.Spine

variable {M S Action E : Type} {V A : Std.Usize}

private theorem cached_rechecked (MI : kripke.Model M S Action E)
    (view : View M S Action E V A) (inspections : Std.Usize)
    (witness : AdmissionWitness MI view inspections) (arrow : Std.Usize) (action : Action)
    (cached : view.actions.val[arrow.val]? = some action) :
    Rechecked MI view.model view.quiver view.slots (alloc.vec.Vec.deref view.actions)
      arrow action := by
  obtain ⟨incidence, source, target, slot, arrowBound, sourceBound, targetBound,
    incidenceRead, sourceRead, targetRead, slotRead, queried, _, _⟩ :=
    witness.occurrences arrow action cached
  have cacheBound : arrow.val < (alloc.vec.Vec.deref view.actions).val.length := by
    change arrow.val < view.actions.val.length
    simpa only [witness.actions_length] using arrowBound
  exact ⟨incidence, source, target, slot, action, arrowBound, sourceBound, targetBound,
    cacheBound, incidenceRead, sourceRead, targetRead, slotRead, cached, queried, rfl⟩

/-- Every enumerated action path has an exact occurrence path and cached action word. -/
theorem lift_path (MI : kripke.Model M S Action E)
    (view : View M S Action E V A) (inspections : Std.Usize)
    (witness : AdmissionWitness MI view inspections) (source : Std.Usize)
    (start final : S) (actions : List Action)
    (sourceRead : view.quiver.vertices.val[source.val]? = some start)
    (path : (Kripke.enumerated MI view.model).Path actions start final) :
    ∃ (target : Std.Usize) (word : List Std.Usize),
      view.quiver.vertices.val[target.val]? = some final ∧
      (incidenceSystem view.quiver.arrows.val).Path word source target ∧
      List.Forall₂
        (Rechecked MI view.model view.quiver view.slots (alloc.vec.Vec.deref view.actions))
        word actions ∧ word.length = actions.length ∧ WordOpen MI view word := by
  induction path generalizing source with
  | nil start =>
    exact ⟨source, [], sourceRead, LTS.Path.nil source, List.Forall₂.nil, rfl,
      witness.word_open MI view inspections []⟩
  | @cons action start next final actions step tail ih =>
    have sourceBound : source.val < V.val := by
      obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp sourceRead
      simpa only [view.quiver.vertices.property] using bound
    obtain ⟨slot, queried, opened⟩ := step
    obtain ⟨arrow, incidence, arrowBound, incidenceRead, incidenceSource, _, _,
      targetRead, cached, _⟩ :=
      witness.coverage MI view inspections source start slot action next sourceBound
        sourceRead queried opened
    obtain ⟨target, word, finalRead, restPath, restActions, restLength, _⟩ :=
      ih incidence.target targetRead
    have arrowListBound : arrow.val < view.quiver.arrows.val.length := by
      simpa only [view.quiver.arrows.property] using arrowBound
    have incidenceValue : view.quiver.arrows.val[arrow.val] = incidence :=
      Option.some.inj ((List.getElem?_eq_getElem arrowListBound).symm.trans incidenceRead)
    have incidenceStep : (incidenceSystem view.quiver.arrows.val).step source arrow incidence.target := by
      refine ⟨arrowListBound, ?_, ?_⟩
      · simpa only [incidenceValue] using incidenceSource
      · simp only [incidenceValue]
    refine ⟨target, arrow :: word, finalRead, LTS.Path.cons incidenceStep restPath,
      List.Forall₂.cons (cached_rechecked MI view inspections witness arrow action cached)
        restActions, ?_, witness.word_open MI view inspections (arrow :: word)⟩
    simpa only [List.length_cons] using congrArg Nat.succ restLength

/-- Every state reachable from a represented start is itself represented. -/
theorem reach_covered (MI : kripke.Model M S Action E)
    (view : View M S Action E V A) (inspections : Std.Usize)
    (witness : AdmissionWitness MI view inspections) (source : Std.Usize) (start final : S)
    (sourceRead : view.quiver.vertices.val[source.val]? = some start)
    (reachable : (Kripke.enumerated MI view.model).Reach start final) :
    ∃ target : Std.Usize, view.quiver.vertices.val[target.val]? = some final := by
  induction reachable with
  | refl => exact ⟨source, sourceRead⟩
  | @tail next final before step ih =>
    obtain ⟨represented, representedRead⟩ := ih
    obtain ⟨action, stepped⟩ := step
    obtain ⟨target, _, targetRead, _⟩ :=
      lift_path MI view inspections witness represented next final [action] representedRead
        (LTS.Path.cons stepped (LTS.Path.nil final))
    exact ⟨target, targetRead⟩

/-- Whole-model reachable coverage requires representation of every enumerated root. -/
def RootsRepresented (MI : kripke.Model M S Action E) (view : View M S Action E V A) : Prop :=
  ∀ start, Kripke.Root MI view.model start →
    ∃ source : Std.Usize, view.quiver.vertices.val[source.val]? = some start

/-- Complete rows and complete root coverage represent every enumerated reachable state. -/
theorem all_reachable_covered (MI : kripke.Model M S Action E)
    (view : View M S Action E V A) (inspections : Std.Usize)
    (witness : AdmissionWitness MI view inspections) (roots : RootsRepresented MI view)
    (final : S) (reachable : Kripke.Reachable MI view.model final) :
    ∃ target : Std.Usize, view.quiver.vertices.val[target.val]? = some final := by
  obtain ⟨start, rooted, path⟩ := reachable
  obtain ⟨source, sourceRead⟩ := roots start rooted
  exact reach_covered MI view inspections witness source start final sourceRead path

end Minerva.Verification.KripkeQuiver

/-- info: 'Minerva.Verification.KripkeQuiver.lift_path' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.lift_path

/-- info: 'Minerva.Verification.KripkeQuiver.reach_covered' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.reach_covered

/-- info: 'Minerva.Verification.KripkeQuiver.all_reachable_covered' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.all_reachable_covered
