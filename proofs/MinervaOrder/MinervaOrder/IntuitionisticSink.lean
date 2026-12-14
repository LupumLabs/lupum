import MinervaOrder.IntuitionisticTerminalCompletion
import Mathlib.Data.Fintype.Option

/-! A compatible fresh sink extends only one pending immediate row. -/

namespace MinervaOrder.Intuitionistic.Completion.Sink

universe u v

variable {Known : Type u} {Atom : Type v} (P : Exploration Known Atom)

def Compatible (source : Known) (values : Atom → Bool) : Prop :=
  ∀ atom, P.model.Forces ⟨source⟩ (.atom atom) → values atom = true

def system (source : Known) : Spine.LTS (Option Known) Unit where
  step
    | some w, _, some z => P.system.step w () z
    | some w, _, none => w = source
    | none, _, _ => False

def value (values : Atom → Bool) (atom : Atom) : Option Known → Prop
  | some w => P.model.Forces ⟨w⟩ (.atom atom)
  | none => values atom = true

theorem persistent (source : Known) (values : Atom → Bool)
    (compatible : Compatible P source values) (atom : Atom) :
    (system P source).Persistent (value P values atom) := by
  intro w z reachable present
  induction reachable with
  | refl => exact present
  | @tail next last _ move ih =>
    obtain ⟨label, step⟩ := move
    cases next with
    | none => exact False.elim step
    | some next =>
      cases last with
      | none =>
        change next = source at step
        subst next
        exact compatible atom ih
      | some last =>
        exact P.model.forces_mono (.atom atom) (Spine.LTS.Reach.single (a := ()) step) ih

def completion (source : Known) (pending : ¬P.closed source) (values : Atom → Bool)
    (compatible : Compatible P source values) : Completion P where
  World := Option Known
  system := system P source
  model := SpineFrame.model (system P source) (value P values)
    (persistent P source values compatible)
  embed := ⟨some, Option.some_injective Known⟩
  steps step := step
  atoms _ _ := Iff.rfl
  closed w closed z step := by
    cases z with
    | none => exact False.elim (pending (step ▸ closed))
    | some z => exact ⟨z, step, rfl⟩

theorem reach_from_known (source root : Known) (reachable : P.system.Reach root source) :
    (system P source).Reach (some root) none := by
  have recorded : ∀ {w z}, P.system.Reach w z → (system P source).Reach (some w) (some z) := by
    intro w z path
    induction path with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ move ih =>
      obtain ⟨label, step⟩ := move
      cases label
      exact Spine.LTS.Reach.tail (a := ()) ih step
  exact Spine.LTS.Reach.tail (a := ()) (recorded reachable) rfl

theorem terminal (source : Known) : Terminal (⟨none⟩ : SpineFrame.World (system P source)) := by
  intro ⟨future⟩ reachable
  change (system P source).Reach none future at reachable
  have same : future = none := by
    induction reachable with
    | refl => rfl
    | tail _ move ih =>
      obtain ⟨label, step⟩ := move
      subst ih
      exact False.elim step
  subst future
  exact Relation.ReflTransGen.refl

theorem forces_iff_classical (source : Known) (pending : ¬P.closed source)
    (values : Atom → Bool) (compatible : Compatible P source values) (φ : Formula Atom) :
    (completion P source pending values compatible).model.Forces ⟨none⟩ φ ↔
      φ.classicalValue values = true :=
  (completion P source pending values compatible).model.forces_iff_classical
    ⟨none⟩ (terminal P source) values (fun _ => Iff.rfl) φ

theorem refutes_negation (source root : Known) (reachable : P.system.Reach root source)
    (pending : ¬P.closed source) (values : Atom → Bool)
    (compatible : Compatible P source values) (φ : Formula Atom)
    (satisfied : φ.classicalValue values = true) :
    ¬(completion P source pending values compatible).Forces root φ.neg :=
  fun negation => negation ⟨none⟩ (reach_from_known P source root reachable)
    ((forces_iff_classical P source pending values compatible φ).mpr satisfied)

abbrev finite [Fintype Known] (source : Known) (pending : ¬P.closed source)
    (values : Atom → Bool) (compatible : Compatible P source values) :
    Fintype (completion P source pending values compatible).World :=
  inferInstanceAs (Fintype (Option Known))

theorem cardinal [Fintype Known] (source : Known) (pending : ¬P.closed source)
    (values : Atom → Bool) (compatible : Compatible P source values) :
    @Fintype.card (completion P source pending values compatible).World
      (finite P source pending values compatible) = Fintype.card Known + 1 :=
  Fintype.card_option

end MinervaOrder.Intuitionistic.Completion.Sink

/-- info: 'MinervaOrder.Intuitionistic.Completion.Sink.Compatible' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Completion.Sink.Compatible

/-- info: 'MinervaOrder.Intuitionistic.Completion.Sink.system' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Completion.Sink.system

/-- info: 'MinervaOrder.Intuitionistic.Completion.Sink.value' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Completion.Sink.value

/-- info: 'MinervaOrder.Intuitionistic.Completion.Sink.persistent' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Completion.Sink.persistent

/-- info: 'MinervaOrder.Intuitionistic.Completion.Sink.completion' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Completion.Sink.completion

/-- info: 'MinervaOrder.Intuitionistic.Completion.Sink.reach_from_known' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Completion.Sink.reach_from_known

/-- info: 'MinervaOrder.Intuitionistic.Completion.Sink.terminal' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Completion.Sink.terminal

/-- info: 'MinervaOrder.Intuitionistic.Completion.Sink.forces_iff_classical' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Completion.Sink.forces_iff_classical

/-- info: 'MinervaOrder.Intuitionistic.Completion.Sink.refutes_negation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Completion.Sink.refutes_negation

/-- info: 'MinervaOrder.Intuitionistic.Completion.Sink.finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Completion.Sink.finite

/-- info: 'MinervaOrder.Intuitionistic.Completion.Sink.cardinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Completion.Sink.cardinal
