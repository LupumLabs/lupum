import MinervaOrder.SpineReduction

/-!
# Transition occurrences and passive observation

Occurrences may share a label and target. Forgetting them recovers the existing
spine; a successor relates coinitial occurrences to one at the executed target.
The observer cannot disable a step or change its physical successor relation.
An outgoing occurrence is not a globally fresh execution identifier.
-/

namespace MinervaOrder.Spine

universe u v w q

structure OccurrenceSystem (S : Type u) (A : Type v) where
  Step : S → Type w
  target : {s : S} → Step s → S
  label : {s : S} → Step s → A

namespace OccurrenceSystem

variable {S : Type u} {A : Type v} {Q : Type q}

def system (T : OccurrenceSystem.{u, v, w} S A) : LTS S A where
  step s a t := ∃ e : T.Step s, T.label e = a ∧ T.target e = t

/-- The residual's source is the executed target, not a supplied state. -/
structure Successors (T : OccurrenceSystem.{u, v, w} S A) where
  after : {s : S} → (pending executed : T.Step s) → T.Step (T.target executed) → Prop

/-- The update sees the occurrence before any label quotient. -/
def withMonitor (T : OccurrenceSystem.{u, v, w} S A)
    (update : (s : S) → Q → T.Step s → Q) : OccurrenceSystem.{max u q, v, w} (S × Q) A where
  Step z := T.Step z.1
  target := fun {z} e => (T.target e, update z.1 z.2 e)
  label e := T.label e

theorem withMonitor_bisimulation (T : OccurrenceSystem.{u, v, w} S A)
    (update : (s : S) → Q → T.Step s → Q) :
    Bisimulation (T.withMonitor update).system T.system (fun z s => z.1 = s) := by
  constructor
  · rintro z s rfl a z' ⟨e, he, ht⟩
    exact ⟨z'.1, ⟨e, he, congrArg Prod.fst ht⟩, rfl⟩
  · rintro s z rfl a s' ⟨e, he, ht⟩
    exact ⟨(T.target e, update z.1 z.2 e), ⟨e, he, rfl⟩, ht⟩

theorem withMonitor_system (T : OccurrenceSystem.{u, v, w} S A)
    (update : Q → S → A → S → Q) :
    (T.withMonitor (fun s q e => update q s (T.label e) (T.target e))).system =
      T.system.withMonitor update := by
  apply congrArg LTS.mk
  funext z a z'
  apply propext
  constructor
  · rintro ⟨e, he, ht⟩
    obtain rfl := ht
    exact ⟨⟨e, he, rfl⟩, by simp only [← he, withMonitor]⟩
  · rintro ⟨⟨e, he, ht⟩, hq⟩
    refine ⟨e, he, Prod.ext ht ?_⟩
    simpa only [withMonitor, he, ht] using hq.symm

namespace Successors

variable {T : OccurrenceSystem.{u, v, w} S A}

def withMonitor (R : T.Successors) (update : (s : S) → Q → T.Step s → Q) :
    (T.withMonitor update).Successors where
  after pending executed residual := R.after pending executed residual

theorem withMonitor_after_iff (R : T.Successors)
    (update : (s : S) → Q → T.Step s → Q) (z : S × Q)
    (pending executed : T.Step z.1) (residual : T.Step (T.target executed)) :
    (R.withMonitor update).after (s := z) pending executed residual ↔
      R.after pending executed residual := Iff.rfl

end Successors

end OccurrenceSystem

end MinervaOrder.Spine

/-- info: 'MinervaOrder.Spine.OccurrenceSystem.withMonitor_bisimulation' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.OccurrenceSystem.withMonitor_bisimulation

/-- info: 'MinervaOrder.Spine.OccurrenceSystem.withMonitor_system' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.OccurrenceSystem.withMonitor_system

/-- info: 'MinervaOrder.Spine.OccurrenceSystem.Successors.withMonitor_after_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.OccurrenceSystem.Successors.withMonitor_after_iff
