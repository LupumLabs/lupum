import Minerva.Verification.KripkeQuiver.Path
import Minerva.Verification.KripkeQuiver.Recheck
import Kripke.Semantics
import ResultModel.Dependent

/-! The actual word interpreter produces a dependent witness. Enumerated-step
    semantics additionally require the selected slots to precede their row end. -/

namespace Minerva.Verification.KripkeQuiver

open Aeneas Aeneas.Std Result
open minerva MinervaOrder.Spine

variable {M S Action E : Type} {V A CAP : Std.Usize}

abbrev View (M S Action E : Type) (V A : Std.Usize) := kripke_quiver.ClosedView M S Action E V A
abbrev Execution (M S Action E : Type) (V A CAP : Std.Usize) := kripke_quiver.Execution M S Action E V A CAP

/-- Successful admission and rechecking, without a claim of initiality or native execution. -/
structure WordWitness (MI : kripke.Model M S Action E) (view : View M S Action E V A)
    (source : Std.Usize) (word : Slice Std.Usize) (execution : Execution M S Action E V A CAP) : Prop where
  carrier : execution.path.quiv = view.quiver
  start : execution.path.source = source
  source_bound : source.val < V.val
  length : execution.path.length = Slice.len word
  capacity : execution.path.length.val ≤ CAP.val
  occurrences : execution.path.word.val.take execution.path.length.val = word.val
  path : (incidenceSystem view.quiver.arrows.val).Path word.val source execution.path.target
  actions : List.Forall₂
    (Rechecked MI view.model view.quiver view.slots (alloc.vec.Vec.deref view.actions))
    word.val execution.actions.val

/-- A successful call derives every witness field from the generated operations. -/
theorem interpret_word_success (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (view : View M S Action E V A) (source : Std.Usize) (word : Slice Std.Usize)
    (stateSound : Kripke.EqSound MI)
    (actionSound : ∀ x y, AE.partialEqInst.eq x y = ok true → x = y)
    (execution : Execution M S Action E V A CAP)
    (returned : kripke_quiver.ClosedView.interpret_word CAP MI AE view source word =
      ok (.Ok execution)) : WordWitness MI view source word execution := by
  unfold kripke_quiver.ClosedView.interpret_word at returned
  cases pathRun : kripke_quiver.ClosedView.path CAP MI AE view source word with
  | fail error => simp [pathRun] at returned
  | div => simp [pathRun] at returned
  | ok result =>
    cases result with
    | Err error => simp [pathRun] at returned
    | Ok path =>
      simp only [pathRun, bind_tc_ok] at returned
      have admitted := path_new_success CAP view.quiver source word path
        (by simpa [kripke_quiver.ClosedView.path, potentia.quiver.Quiv.path] using pathRun)
      rcases admitted with ⟨carrier, start, sourceBound, length, capacity, retained, walk⟩
      cases read : potentia.path.Path.arrow_indices path with
      | fail error => simp [read] at returned
      | div => simp [read] at returned
      | ok indices =>
        simp only [read, bind_tc_ok] at returned
        have indicesWord : indices.val = word.val :=
          (arrow_indices_success path indices read).trans retained
        cases checked : kripke_quiver.ClosedView.recheck_actions MI AE view.model view.quiver
            view.slots (alloc.vec.Vec.deref view.actions) indices with
        | fail error => simp [checked] at returned
        | div => simp [checked] at returned
        | ok result =>
          cases result with
          | Err error => simp [checked] at returned
          | Ok actions =>
            simp only [checked, bind_tc_ok, Result.ok.injEq, core.result.Result.Ok.injEq] at returned
            subst execution
            refine ⟨carrier, start, sourceBound, length, capacity, retained, walk, ?_⟩
            simpa only [indicesWord] using recheck_actions_success MI AE view.model view.quiver
              view.slots (alloc.vec.Vec.deref view.actions) indices stateSound actionSound actions checked

/-- Each selected occurrence is before the first end marker of its source row. -/
def WordOpen (MI : kripke.Model M S Action E) (view : View M S Action E V A) (word : List Std.Usize) : Prop :=
  ∀ arrow ∈ word, ∀ incidence source slot,
    view.quiver.arrows.val[arrow.val]? = some incidence →
    view.quiver.vertices.val[incidence.source.val]? = some source →
    view.slots.val[arrow.val]? = some slot → Kripke.Open MI view.model source slot

private theorem rechecked_path (MI : kripke.Model M S Action E) (view : View M S Action E V A)
    {word : List Std.Usize} {actions : List Action} {source target : Std.Usize}
    (path : (incidenceSystem view.quiver.arrows.val).Path word source target)
    (pairs : List.Forall₂
      (Rechecked MI view.model view.quiver view.slots (alloc.vec.Vec.deref view.actions)) word actions)
    (openSlots : WordOpen MI view word) (state : S)
    (label : view.quiver.vertices.val[source.val]? = some state) :
    ∃ final, view.quiver.vertices.val[target.val]? = some final ∧
      (Kripke.enumerated MI view.model).Path actions state final := by
  induction path generalizing actions state with
  | nil source =>
    cases pairs
    exact ⟨state, label, LTS.Path.nil state⟩
  | @cons arrow source next target word step tail ih =>
    cases pairs with
    | @cons _ action _ actions occurrence pairs =>
      obtain ⟨incidence, before, after, slot, cached, _, _, _, _, incidenceRead,
        sourceRead, targetRead, slotRead, _, queried, _⟩ := occurrence
      obtain ⟨bound, sourceEq, targetEq⟩ := step
      have sameIncidence : incidence = view.quiver.arrows.val[arrow.val] :=
        Option.some.inj (incidenceRead.symm.trans (List.getElem?_eq_getElem bound))
      rw [← sameIncidence] at sourceEq targetEq
      rw [sourceEq] at sourceRead
      rw [targetEq] at targetRead
      have sameState : before = state := Option.some.inj (sourceRead.symm.trans label)
      subst before
      have opened := openSlots arrow (by simp) incidence state slot incidenceRead
        (by simpa [sourceEq] using label) slotRead
      have openTail : WordOpen MI view word := by
        intro index member
        exact openSlots index (by simp [member])
      obtain ⟨final, finalLabel, rest⟩ := ih pairs openTail after targetRead
      exact ⟨final, finalLabel, LTS.Path.cons ⟨slot, queried, opened⟩ rest⟩

/-- With row openness, the owned actions form the exact enumerated execution word. -/
theorem WordWitness.enumerated_path (MI : kripke.Model M S Action E) (view : View M S Action E V A)
    (source : Std.Usize) (word : Slice Std.Usize) (execution : Execution M S Action E V A CAP)
    (witness : WordWitness MI view source word execution) (openSlots : WordOpen MI view word.val) :
    ∃ (start final : S), view.quiver.vertices.val[source.val]? = some start ∧
      view.quiver.vertices.val[execution.path.target.val]? = some final ∧
      (Kripke.enumerated MI view.model).Path execution.actions.val start final := by
  have bound : source.val < view.quiver.vertices.val.length := by
    simpa only [view.quiver.vertices.property] using witness.source_bound
  have label := List.getElem?_eq_getElem bound
  obtain ⟨final, finalLabel, path⟩ :=
    rechecked_path MI view witness.path witness.actions openSlots _ label
  exact ⟨_, final, label, finalLabel, path⟩

/-- Proof attachment preserves the generated Rust refusal, failure, and divergence channels. -/
noncomputable def certify_word (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (view : View M S Action E V A) (source : Std.Usize) (word : Slice Std.Usize)
    (stateSound : Kripke.EqSound MI)
    (actionSound : ∀ x y, AE.partialEqInst.eq x y = ok true → x = y) :
    Result (core.result.Result { execution : Execution M S Action E V A CAP // WordWitness MI view source word execution }
      (kripke_quiver.WordError E)) :=
  MinervaExtract.ResultModel.Dependent.certify (WordWitness MI view source word)
    (kripke_quiver.ClosedView.interpret_word CAP MI AE view source word)
    (interpret_word_success MI AE view source word stateSound actionSound)

theorem certify_word_erases (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (view : View M S Action E V A) (source : Std.Usize) (word : Slice Std.Usize)
    (stateSound : Kripke.EqSound MI)
    (actionSound : ∀ x y, AE.partialEqInst.eq x y = ok true → x = y) :
    MinervaExtract.ResultModel.Dependent.chain (certify_word (CAP := CAP) MI AE view source word
      stateSound actionSound) (fun execution => ok (.Ok execution.val)) =
      kripke_quiver.ClosedView.interpret_word CAP MI AE view source word :=
  MinervaExtract.ResultModel.Dependent.certify_erases _ _ _

end Minerva.Verification.KripkeQuiver

/-- info: 'Minerva.Verification.KripkeQuiver.interpret_word_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.interpret_word_success
/-- info: 'Minerva.Verification.KripkeQuiver.WordWitness.enumerated_path' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.WordWitness.enumerated_path
/-- info: 'Minerva.Verification.KripkeQuiver.certify_word_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.certify_word_erases
