import Kripke.Completion
import Intuit.Completion

/-!
# Finite row data bound to the generated enumerator

Indexing is a bijection of known state values, not discovery records. Slot
agreement retains disabled positions and duplicates. Closure refers to the
actual end marker of the same callback instance and model value.
-/

namespace Kripke

open Aeneas Aeneas.Std Result
open minerva MinervaOrder.Intuitionistic

variable {M S A E : Type} {MI : kripke.Model M S A E} {model : M}
  {nodes : List (kripke.search.Node S A)} {n : ℕ}

def FiniteSlot (world : Fin n ≃ Known nodes) (w : Fin n) (i : Std.Usize) :
    Option (Fin n) → Prop
  | none => Slot MI model (world w).val i .Disabled
  | some v => ∃ a, Slot MI model (world w).val i (.Step a (world v).val)

structure FiniteRows (R : ReadRows MI model nodes) {F : Finite.Frame n}
    (P : Finite.Presentation F) where
  world : Fin n ≃ Known nodes
  length : ∀ w, (P.rows w).slots.length = (R.next (world w)).val
  slot : ∀ w (i : Std.Usize) (hi : i.val < (P.rows w).slots.length),
    FiniteSlot (MI := MI) (model := model) world w i (P.rows w).slots[i.val]
  closed : ∀ w, (P.rows w).closed = true → R.closed (world w)

namespace FiniteRows

variable {R : ReadRows MI model nodes} {F : Finite.Frame n} {P : Finite.Presentation F}

theorem step_iff (B : FiniteRows R P) (w v : Fin n) :
    P.system.step w () v ↔ R.system.step (B.world w) () (B.world v) := by
  constructor
  · intro step
    obtain ⟨k, hk, entry⟩ := List.mem_iff_getElem.mp step
    have knext : k < (R.next (B.world w)).val := by rw [← B.length]; exact hk
    let i : Std.Usize := Usize.ofNatCore k (by scalar_tac)
    have iv : i.val = k := by simp [i]
    have hi : i.val < (P.rows w).slots.length := by simpa [iv] using hk
    have agrees : FiniteSlot (MI := MI) (model := model) B.world w i (some v) := by
      simpa only [iv, entry] using B.slot w i hi
    obtain ⟨a, slot⟩ := agrees
    exact ⟨i, by simpa [iv] using knext, a, slot⟩
  · rintro ⟨i, hi, a, step⟩
    have bound : i.val < (P.rows w).slots.length := by rw [B.length]; exact hi
    have agrees := B.slot w i bound
    cases entry : (P.rows w).slots[i.val] with
    | none =>
      rw [entry] at agrees
      cases Slot.unique MI model agrees step
    | some target =>
      rw [entry] at agrees
      obtain ⟨label, slot⟩ := agrees
      have equal := Slot.unique MI model slot step
      have states : (B.world target).val = (B.world v).val := (kripke.Successor.Step.inj equal).2
      have same : target = v := B.world.injective (Subtype.ext states)
      subst target
      exact List.mem_iff_getElem.mpr ⟨i.val, bound, entry⟩

def completion (B : FiniteRows R P) {Atom : Type} (L : Finite.Model F Atom)
    (T : MinervaOrder.Spine.LTS S A) (presents : Presents MI model T)
    (N : Model (SpineFrame.World T) Atom)
    (atoms : ∀ w a, N.Forces ⟨(B.world w).val⟩ (.atom a) ↔ L.value a w = true) :
    Completion (P.exploration L) where
  World := S
  system := unlabelled T
  model := N.pullback (unlabelledMap T)
  embed := ⟨fun w => (B.world w).val, fun _ _ h => B.world.injective (Subtype.ext h)⟩
  steps h := (R.completion T presents N).steps ((B.step_iff _ _).mp h)
  atoms w a := atoms w a
  closed w hw z step := by
    obtain ⟨k, edge, same⟩ := (R.completion T presents N).closed
      (B.world w) (B.closed w hw) z step
    refine ⟨B.world.symm k, (B.step_iff _ _).mpr ?_, ?_⟩
    · change R.system.step (B.world w) () k at edge
      simpa using edge
    · change k.val = z at same
      simpa using same

theorem forcing_iff (B : FiniteRows R P) {Atom : Type} (L : Finite.Model F Atom)
    (T : MinervaOrder.Spine.LTS S A) (presents : Presents MI model T)
    (N : Model (SpineFrame.World T) Atom)
    (atoms : ∀ w a, N.Forces ⟨(B.world w).val⟩ (.atom a) ↔ L.value a w = true)
    {w : Fin n} (closed : P.closedCone w = true) (φ : Formula Atom) :
    L.evaluate φ w = true ↔ N.Forces ⟨(B.world w).val⟩ φ :=
  (P.completion_evaluate_iff L (B.completion L T presents N atoms) closed φ).trans
    (unlabelled_forces T N (B.world w).val φ)

theorem evaluate_closed
    (Q : intuit.query.Query) (valid : Intuit.Model.Valid Q.model)
    (checked : Intuit.Query.Valid Q)
    {P : Intuit.Completion.Presentation Q.model valid} (B : FiniteRows R P)
    (closed : P.closedCone ⟨Q.world.val, checked.subject.world⟩ = true)
    (T : MinervaOrder.Spine.LTS S A) (presents : Presents MI model T)
    (N : Model (SpineFrame.World T) (Fin Q.model.atoms.val))
    (atoms : ∀ v a, N.Forces ⟨(B.world v).val⟩ (.atom a) ↔
      (Intuit.Model.semantic Q.model valid).value a v = true)
    (scratch : Slice Bool) (limits : intuit.error.Limits)
    (judgement : intuit.evaluate.Judgement) (updated : Slice Bool)
    (evaluated : intuit.evaluate.Query.evaluate Q scratch limits = ok (.Ok judgement, updated)) :
    judgement.query = Q ∧
      judgement.work.val = Intuit.Evaluation.work Q valid checked ∧
      Intuit.Preserves scratch updated 0 Q.cells.val ∧
      Intuit.ForcesTruth N ⟨(B.world ⟨Q.world.val, checked.subject.world⟩).val⟩
        (Intuit.Evaluation.rootFormula checked.subject) judgement.truth := by
  obtain ⟨sameQuery, work, preserved, truth⟩ :=
    Intuit.Completion.evaluate_closed Q valid checked P closed scratch limits judgement
      updated evaluated
  refine ⟨sameQuery, work, preserved, ?_⟩
  have result := truth (B.completion (Intuit.Model.semantic Q.model valid) T presents N atoms)
  change Intuit.ForcesTruth (N.pullback (unlabelledMap T))
    ⟨(B.world ⟨Q.world.val, checked.subject.world⟩).val⟩ (Intuit.Evaluation.rootFormula checked.subject) judgement.truth at result
  have transfer := unlabelled_forces T N (B.world ⟨Q.world.val, checked.subject.world⟩).val
  cases ht : judgement.truth with
  | Forced => exact (transfer _).mp (by simpa only [ht, Intuit.ForcesTruth] using result)
  | Neither =>
    have h := (show Intuit.ForcesTruth _ _ _ .Neither from by simpa only [ht] using result)
    exact ⟨fun hf => h.1 ((transfer _).mpr hf), fun hn => h.2 ((transfer _).mpr hn)⟩
  | NegationForced => exact (transfer _).mp (by simpa only [ht, Intuit.ForcesTruth] using result)

end FiniteRows

end Kripke

/-- info: 'Kripke.FiniteRows.step_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.FiniteRows.step_iff
/-- info: 'Kripke.FiniteRows.forcing_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.FiniteRows.forcing_iff
/-- info: 'Kripke.FiniteRows.evaluate_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.FiniteRows.evaluate_closed
