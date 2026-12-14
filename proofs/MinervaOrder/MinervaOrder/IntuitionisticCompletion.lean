import MinervaOrder.IntuitionisticTransport
import MinervaOrder.IntuitionisticSpine

/-!
# Completions of partial exploration

Known identities and atomic values are fixed. Closed rows constrain immediate
steps; only closure of the whole reachable cone constrains every future.
-/

namespace MinervaOrder.Intuitionistic

universe u v

structure Exploration (Known : Type u) (Atom : Type v) where
  system : Spine.LTS Known Unit
  model : Model (SpineFrame.World system) Atom
  closed : Known → Prop

structure Completion {Known : Type u} {Atom : Type v} (P : Exploration Known Atom) where
  World : Type u
  system : Spine.LTS World Unit
  model : Model (SpineFrame.World system) Atom
  embed : Known ↪ World
  steps : ∀ {w v}, P.system.step w () v → system.step (embed w) () (embed v)
  atoms : ∀ w a, model.Forces ⟨embed w⟩ (.atom a) ↔ P.model.Forces ⟨w⟩ (.atom a)
  closed : ∀ w, P.closed w → ∀ v, system.step (embed w) () v →
    ∃ k, P.system.step w () k ∧ embed k = v

namespace Exploration

variable {Known : Type u} {Atom : Type v}

/-- Pending rows may acquire no further edges. -/
def minimal (P : Exploration Known Atom) : Completion P where
  World := Known
  system := P.system
  model := P.model
  embed := Function.Embedding.refl Known
  steps h := h
  atoms _ _ := Iff.rfl
  closed _ _ v h := ⟨v, h, rfl⟩

theorem completions_nonempty (P : Exploration Known Atom) : Nonempty (Completion P) :=
  ⟨P.minimal⟩

def ClosedCone (P : Exploration Known Atom) (w : Known) : Prop :=
  ∀ v, P.system.Reach w v → P.closed v

theorem ClosedCone.future {P : Exploration Known Atom} {w v : Known}
    (closed : P.ClosedCone w) (reachable : P.system.Reach w v) : P.ClosedCone v :=
  fun z hz => closed z (reachable.trans hz)

end Exploration

namespace Completion

variable {Known : Type u} {Atom : Type v} {P : Exploration Known Atom}

abbrev Forces (C : Completion P) (w : Known) (φ : Formula Atom) : Prop :=
  C.model.Forces ⟨C.embed w⟩ φ

theorem reach (C : Completion P) {w v : Known} (h : P.system.Reach w v) :
    C.system.Reach (C.embed w) (C.embed v) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ move ih =>
    obtain ⟨label, step⟩ := move
    cases label
    exact Spine.LTS.Reach.tail ih (C.steps step)

theorem forces_positive_iff (C : Completion P) {φ : Formula Atom} (positive : φ.Positive)
    (w : Known) : C.Forces w φ ↔ P.model.Forces ⟨w⟩ φ :=
  C.model.forces_positive_iff P.model positive ⟨C.embed w⟩ ⟨w⟩ (C.atoms w)

theorem lift_future (C : Completion P) {w : Known} (closed : P.ClosedCone w)
    {v : C.World} (reachable : C.system.Reach (C.embed w) v) :
    ∃ k, P.system.Reach w k ∧ C.embed k = v := by
  induction reachable with
  | refl => exact ⟨w, Relation.ReflTransGen.refl, rfl⟩
  | @tail v z _ move ih =>
    obtain ⟨k, hk, rfl⟩ := ih
    obtain ⟨label, step⟩ := move
    cases label
    obtain ⟨next, edge, equal⟩ := C.closed k (closed k hk) z step
    exact ⟨next, Spine.LTS.Reach.tail hk edge, equal⟩

theorem forces_iff_of_closed_cone (C : Completion P) {w : Known}
    (closed : P.ClosedCone w) (φ : Formula Atom) :
    C.Forces w φ ↔ P.model.Forces ⟨w⟩ φ := by
  induction φ generalizing w with
  | atom a => exact C.atoms w a
  | bot => exact Iff.rfl
  | and φ ψ ihφ ihψ => exact and_congr (ihφ closed) (ihψ closed)
  | or φ ψ ihφ ihψ => exact or_congr (ihφ closed) (ihψ closed)
  | imp φ ψ ihφ ihψ =>
    constructor
    · intro h ⟨v⟩ reachable antecedent
      exact (ihψ (closed.future reachable)).mp
        (h ⟨C.embed v⟩ (C.reach reachable) ((ihφ (closed.future reachable)).mpr antecedent))
    · intro h ⟨v⟩ reachable antecedent
      obtain ⟨k, hk, rfl⟩ := C.lift_future closed reachable
      exact (ihψ (closed.future hk)).mpr
        (h ⟨k⟩ hk ((ihφ (closed.future hk)).mp antecedent))

end Completion

namespace Exploration

variable {Known : Type u} {Atom : Type v}

def Forces (P : Exploration Known Atom) (w : Known) (φ : Formula Atom) : Prop :=
  ∀ C : Completion P, C.Forces w φ

def NotForces (P : Exploration Known Atom) (w : Known) (φ : Formula Atom) : Prop :=
  ∀ C : Completion P, ¬C.Forces w φ

theorem forces_positive_iff (P : Exploration Known Atom) {φ : Formula Atom}
    (positive : φ.Positive) (w : Known) : P.Forces w φ ↔ P.model.Forces ⟨w⟩ φ :=
  ⟨fun h => h P.minimal, fun h C => (C.forces_positive_iff positive w).mpr h⟩

theorem not_forces_positive_iff (P : Exploration Known Atom) {φ : Formula Atom}
    (positive : φ.Positive) (w : Known) : P.NotForces w φ ↔ ¬P.model.Forces ⟨w⟩ φ :=
  ⟨fun h => h P.minimal, fun h C hc => h ((C.forces_positive_iff positive w).mp hc)⟩

theorem forces_iff_of_closed_cone (P : Exploration Known Atom) {w : Known}
    (closed : P.ClosedCone w) (φ : Formula Atom) : P.Forces w φ ↔ P.model.Forces ⟨w⟩ φ :=
  ⟨fun h => h P.minimal, fun h C => (C.forces_iff_of_closed_cone closed φ).mpr h⟩

theorem not_forces_iff_of_closed_cone (P : Exploration Known Atom) {w : Known}
    (closed : P.ClosedCone w) (φ : Formula Atom) : P.NotForces w φ ↔ ¬P.model.Forces ⟨w⟩ φ :=
  ⟨fun h => h P.minimal, fun h C hc => h ((C.forces_iff_of_closed_cone closed φ).mp hc)⟩

theorem forces_not_forces_incompatible (P : Exploration Known Atom) (w : Known)
    (φ : Formula Atom) : ¬(P.Forces w φ ∧ P.NotForces w φ) :=
  fun h => h.2 P.minimal (h.1 P.minimal)

end Exploration

end MinervaOrder.Intuitionistic

/-- info: 'MinervaOrder.Intuitionistic.Exploration.completions_nonempty' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Exploration.completions_nonempty

/-- info: 'MinervaOrder.Intuitionistic.Exploration.ClosedCone.future' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Exploration.ClosedCone.future

/-- info: 'MinervaOrder.Intuitionistic.Completion.reach' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Completion.reach

/-- info: 'MinervaOrder.Intuitionistic.Completion.forces_positive_iff' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Completion.forces_positive_iff

/-- info: 'MinervaOrder.Intuitionistic.Completion.lift_future' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Completion.lift_future

/-- info: 'MinervaOrder.Intuitionistic.Completion.forces_iff_of_closed_cone' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Completion.forces_iff_of_closed_cone

/-- info: 'MinervaOrder.Intuitionistic.Exploration.forces_positive_iff' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Exploration.forces_positive_iff

/-- info: 'MinervaOrder.Intuitionistic.Exploration.not_forces_positive_iff' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Exploration.not_forces_positive_iff

/-- info: 'MinervaOrder.Intuitionistic.Exploration.forces_iff_of_closed_cone' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Exploration.forces_iff_of_closed_cone

/-- info: 'MinervaOrder.Intuitionistic.Exploration.not_forces_iff_of_closed_cone' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Exploration.not_forces_iff_of_closed_cone

/-- info: 'MinervaOrder.Intuitionistic.Exploration.forces_not_forces_incompatible' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Exploration.forces_not_forces_incompatible
