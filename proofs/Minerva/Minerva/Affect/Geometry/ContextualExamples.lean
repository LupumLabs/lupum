import Minerva.Affect.Geometry.Contextual
import MinervaOrder.RestrictedEvidenceExamples

/-! Delayed equality and information loss under existential image. -/

namespace Minerva.Affect.Geometry.Contextual.Examples

open CategoryTheory MinervaOrder.FutureEvidence
open MinervaOrder.RestrictedEvidence.Examples

def selectTrue : stable ⟶ merging :=
  ComposableArrows.homMk₁ (↾fun _ => true) (↾fun _ => ()) rfl

def delayedEquality : Phase stable := equality selectFalse selectTrue

def root : stable.Elements := ⟨0, ()⟩
def future : stable.Elements := ⟨1, ()⟩
def advance : root ⟶ future := CategoryOfElements.homMk _ _ step rfl

theorem equality_absent_now : ¬ delayedEquality.holds root := by
  change ¬ (false : Bool) = true
  decide

theorem equality_holds_later : delayedEquality.holds future := rfl

abbrev UnitValues : stable.Elements ⥤ Type := (Functor.const _).obj Unit

noncomputable def delayed : Behavior UnitValues root :=
  ((delayedEquality.cutHom (monad.free.obj UnitValues)).f.app root) (Behavior.pure ())

theorem delayed_current_empty : delayed.app (𝟙 root) = ∅ := by
  change (cut (monad.free.obj UnitValues) (delayedEquality.cosieve root)
    (Behavior.pure ())).app (𝟙 root) = ∅
  rw [Cut.free]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x member
  exact equality_absent_now ((Behavior.mem_mask _ _ _ x).mp member).1

theorem delayed_future_member : () ∈ delayed.app advance := by
  change () ∈ (cut (monad.free.obj UnitValues) (delayedEquality.cosieve root)
    (Behavior.pure ())).app advance
  rw [Cut.free]
  apply (Behavior.mem_mask (Behavior.pure (B := UnitValues) (c := root) ())
    (delayedEquality.cosieve root) advance ()).mpr
  exact ⟨equality_holds_later, Finset.mem_singleton_self ()⟩

theorem delayed_ne_empty : delayed ≠ Behavior.empty := by
  intro same
  have member := delayed_future_member
  rw [same] at member
  exact Finset.notMem_empty _ member

abbrev Tags : World ⥤ Type := (Functor.const _).obj Bool

def forgetTag : Tags ⟶ stable where
  app _ := ↾fun _ => ()
  naturality _ _ _ := rfl

def trueTag : Phase Tags where
  holds c := c.2 = true
  up f member := f.property ▸ member

theorem forgetTag_noninjective : ¬ Function.Injective (forgetTag.app 0) := by
  intro injective
  have impossible : false = true := injective rfl
  cases impossible

theorem exists_trueTag : existsAlong forgetTag trueTag = Tope.top stable.Elements := by
  apply Tope.ext
  rintro ⟨c, x⟩
  constructor
  · intro _
    trivial
  · intro _
    exact ⟨true, rfl, Unit.ext _ _⟩

theorem reindex_exists_loses_tag :
    ¬ (reindex forgetTag (existsAlong forgetTag trueTag)).Le trueTag := by
  rw [exists_trueTag, reindex_top]
  intro below
  have impossible : false = true := below ⟨0, false⟩ trivial
  cases impossible

theorem noninjective_reindex_cut (X : Algebra stable.Elements)
    (c : Tags.Elements) (x : X.A.obj ((CategoryOfElements.map forgetTag).obj c)) :
    ((reindex forgetTag delayedEquality).cutHom ((Algebra.reindex forgetTag).obj X)).f.app c x =
      (delayedEquality.cutHom X).f.app ((CategoryOfElements.map forgetTag).obj c) x :=
  reindex_cut _ _ _ _ _

def growingProjection : growing ⟶ stable where
  app _ := ↾fun _ => ()
  naturality _ _ _ := rfl

theorem current_universal_test_vacuous :
    ∀ x : growing.obj 0, (Tope.bot growing.Elements).holds ⟨0, x⟩ :=
  fun x => x.elim

theorem universal_detects_future_value :
    ¬ (forallAlong growingProjection (Tope.bot growing.Elements)).holds root := by
  intro all
  exact all 1 step () rfl

end Minerva.Affect.Geometry.Contextual.Examples

/-- info: 'Minerva.Affect.Geometry.Contextual.Examples.selectTrue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.Examples.selectTrue

/-- info: 'Minerva.Affect.Geometry.Contextual.Examples.delayedEquality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.Examples.delayedEquality

/-- info: 'Minerva.Affect.Geometry.Contextual.Examples.root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.Examples.root

/-- info: 'Minerva.Affect.Geometry.Contextual.Examples.future' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.Examples.future

/-- info: 'Minerva.Affect.Geometry.Contextual.Examples.advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.Examples.advance

/-- info: 'Minerva.Affect.Geometry.Contextual.Examples.equality_absent_now' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.Examples.equality_absent_now

/-- info: 'Minerva.Affect.Geometry.Contextual.Examples.equality_holds_later' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.Examples.equality_holds_later

/-- info: 'Minerva.Affect.Geometry.Contextual.Examples.UnitValues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.Examples.UnitValues

/-- info: 'Minerva.Affect.Geometry.Contextual.Examples.delayed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.Examples.delayed

/-- info: 'Minerva.Affect.Geometry.Contextual.Examples.delayed_current_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.Examples.delayed_current_empty

/-- info: 'Minerva.Affect.Geometry.Contextual.Examples.delayed_future_member' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.Examples.delayed_future_member

/-- info: 'Minerva.Affect.Geometry.Contextual.Examples.delayed_ne_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.Examples.delayed_ne_empty

/-- info: 'Minerva.Affect.Geometry.Contextual.Examples.Tags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.Examples.Tags

/-- info: 'Minerva.Affect.Geometry.Contextual.Examples.forgetTag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.Examples.forgetTag

/-- info: 'Minerva.Affect.Geometry.Contextual.Examples.trueTag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.Examples.trueTag

/-- info: 'Minerva.Affect.Geometry.Contextual.Examples.forgetTag_noninjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.Examples.forgetTag_noninjective

/-- info: 'Minerva.Affect.Geometry.Contextual.Examples.exists_trueTag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.Examples.exists_trueTag

/-- info: 'Minerva.Affect.Geometry.Contextual.Examples.reindex_exists_loses_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.Examples.reindex_exists_loses_tag

/-- info: 'Minerva.Affect.Geometry.Contextual.Examples.noninjective_reindex_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.Examples.noninjective_reindex_cut

/-- info: 'Minerva.Affect.Geometry.Contextual.Examples.growingProjection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.Examples.growingProjection

/-- info: 'Minerva.Affect.Geometry.Contextual.Examples.current_universal_test_vacuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.Examples.current_universal_test_vacuous

/-- info: 'Minerva.Affect.Geometry.Contextual.Examples.universal_detects_future_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Contextual.Examples.universal_detects_future_value
