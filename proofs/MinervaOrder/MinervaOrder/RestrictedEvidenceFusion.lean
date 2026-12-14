import MinervaOrder.RestrictedEvidenceSequencing

namespace MinervaOrder.RestrictedEvidence

open CategoryTheory FunctorToTypesSlice

/-- Independent finite supports have a common origin exactly when origins do not merge. -/
theorem injective_iff_sharedOrigin {O X : Type*} [DecidableEq O] [DecidableEq X]
    (origin : O → X) : Function.Injective origin ↔ ∀ first second : Finset O,
      first.image origin ∩ second.image origin = (first ∩ second).image origin := by
  constructor
  · intro injective first second
    ext x
    constructor
    · intro h
      obtain ⟨ha, hb⟩ := Finset.mem_inter.mp h
      obtain ⟨a, ha, ea⟩ := Finset.mem_image.mp ha
      obtain ⟨b, hb, eb⟩ := Finset.mem_image.mp hb
      have same := injective (ea.trans eb.symm)
      subst b
      exact Finset.mem_image.mpr ⟨a, Finset.mem_inter.mpr ⟨ha, hb⟩, ea⟩
    · rintro h
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨a, (Finset.mem_inter.mp ha).1, rfl⟩,
        Finset.mem_image.mpr ⟨a, (Finset.mem_inter.mp ha).2, rfl⟩⟩
  · intro fusion a b same
    have member : origin a ∈ (({a} : Finset O).image origin ∩ ({b} : Finset O).image origin) := by
      simp [same]
    rw [fusion {a} {b}] at member
    obtain ⟨x, hx, _⟩ := Finset.mem_image.mp member
    exact (Finset.mem_singleton.mp (Finset.mem_inter.mp hx).1).symm.trans
      (Finset.mem_singleton.mp (Finset.mem_inter.mp hx).2)

namespace FusionExample

abbrev context : Finset Bool ⥤ Type := (Functor.const _).obj Unit

abbrev evidence : context.Elements ⥤ Type := (Functor.const _).obj Unit

abbrev continuation : (totalFunctor evidence).Elements ⥤ Type := (Functor.const _).obj Unit

def first (a : Bool) (_ : context.obj {a}) : Finset (evidence.obj ⟨{a}, ()⟩) :=
  if a then ∅ else {()}

def second (a : Bool) (_ : (totalFunctor evidence).obj {a}) :
    Finset (continuation.obj ⟨{a}, ⟨(), ()⟩⟩) := if a then {()} else ∅

noncomputable def aggregatedFirst : Computation evidence :=
  Worlds.aggregateComputation (finite_constant Unit) evidence first

noncomputable def aggregatedSecond : Computation continuation :=
  Worlds.aggregateComputation (finite_total (finite_constant Unit) evidence (finite_constant Unit))
    continuation second

noncomputable def fused : Computation (sigmaDisplay evidence continuation) :=
  Worlds.aggregateComputation (finite_constant Unit) (sigmaDisplay evidence continuation)
    (fun a d => (first a d).sigma (fun b => second a ⟨d, b⟩))

theorem separate_origins :
    (aggregatedFirst.bindExtended aggregatedSecond).app ⟨{false, true}, ()⟩ = {⟨(), ()⟩} ∧
      fused.app ⟨{false, true}, ()⟩ = ∅ := by
  constructor
  · rw [Computation.bindExtended_app]
    change (Worlds.aggregate (finite_constant Unit) evidence first {false, true} ()).sigma
      (fun b => Worlds.aggregate (finite_constant (Σ _ : Unit, Unit)) continuation second
        {false, true} ⟨(), b⟩) = _
    rw [Worlds.aggregate_constant Unit Unit first]
    have later (b : Unit) : Worlds.aggregate (finite_constant (Σ _ : Unit, Unit))
        continuation second {false, true} ⟨(), b⟩ = {()} := by
      change Worlds.aggregate (finite_constant (Σ _ : Unit, Unit)) ((Functor.const _).obj Unit)
        (fun a (_ : Σ _ : Unit, Unit) => if a then {()} else ∅) {false, true} ⟨(), b⟩ =
          ({()} : Finset Unit)
      rw [Worlds.aggregate_constant]
      change ({false, true} : Finset Bool).biUnion
        (fun a => if a then ({()} : Finset Unit) else ∅) = {()}
      simp
    simp_rw [later]
    change ((({false, true} : Finset Bool).biUnion
      (fun a => if a then (∅ : Finset Unit) else {()})).sigma
      (fun _ => ({()} : Finset Unit))) = ({⟨(), ()⟩} : Finset (Σ _ : Unit, Unit))
    ext ⟨b, c⟩
    cases b
    cases c
    simp [Finset.mem_sigma]
  · change Worlds.aggregate (finite_constant Unit)
      ((Functor.const _).obj (Σ _ : Unit, Unit))
      (fun a d => (first a d).sigma (fun b => second a ⟨d, b⟩)) {false, true} () = _
    rw [Worlds.aggregate_constant]
    change ({false, true} : Finset Bool).biUnion
      (fun a => ((if a then ∅ else {()}) : Finset Unit).sigma
        (fun _ => ((if a then {()} else ∅) : Finset Unit))) = (∅ : Finset (Σ _ : Unit, Unit))
    ext ⟨b, c⟩
    simp [Finset.mem_sigma]

theorem rejects_fusion :
    (aggregatedFirst.bindExtended aggregatedSecond).app ⟨{false, true}, ()⟩ ≠
      fused.app ⟨{false, true}, ()⟩ := by
  rw [separate_origins.1, separate_origins.2]
  exact Finset.singleton_ne_empty _

end FusionExample

end MinervaOrder.RestrictedEvidence

/-- info: 'MinervaOrder.RestrictedEvidence.injective_iff_sharedOrigin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.injective_iff_sharedOrigin

/-- info: 'MinervaOrder.RestrictedEvidence.FusionExample.separate_origins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.FusionExample.separate_origins

/-- info: 'MinervaOrder.RestrictedEvidence.FusionExample.rejects_fusion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.FusionExample.rejects_fusion
