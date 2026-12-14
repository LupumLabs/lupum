import MinervaOrder.FutureEvidenceTransportChoice
import MinervaOrder.FutureEvidenceTransportObstruction
import MinervaOrder.FutureEvidencePreparation

/-!
# The full action is more than binary joins

A `PositiveFamily` carries an Eilenberg-Moore morphism. Its transport must
commute with the whole native action, not only with the binary union of two
behaviors. This module separates the two requirements.

The countermodel reuses the one-world Boolean setting of
`FutureEvidenceTransportChoice`. The motive is the constant free Boolean
algebra. The candidate carrier map is strict-true: it is the identity at an
equal refinement pair, and it adds the value `true` on every strict inclusion.

Strict-true obeys the identity law and the chain composition law, and it
preserves binary unions at every pair. It is still not a positive transport.
The empty inner behavior detects the failure. An algebra morphism sends
`Algebra.bottom` to `Algebra.bottom`, while strict-true sends the empty
behavior to the singleton `true`.

`Preparation.rejection_not_admissible` pins the same phenomenon for free
transports. There a natural transformation that reports semantic zero as a
successful rejection cannot be a free-algebra map. This module pins it one
level up, for the positive transports of a refinement family.
-/

namespace MinervaOrder.FutureEvidence.FullActionPin

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement
open MinervaOrder.FutureEvidence.TransportChoice

/-- The value carrier of the constant motive at one world. -/
abbrev Carrier (c : World) : Type := Behavior Booleans (basePoint c)

/-- Add the value `true` to a Boolean behavior. -/
noncomputable def addTrue {c : World} (q : Carrier c) : Carrier c :=
  q.union (Behavior.pure (B := Booleans) (c := basePoint c) true)

open scoped Classical in
/-- The candidate carrier map. It is the identity exactly at an equal pair. -/
noncomputable def strictTrue (c : World) (p : Refinement Values c) (q : Carrier c) : Carrier c :=
  if p.lower = p.upper then q else addTrue q

/-- An equal refinement pair carries the identity map. -/
theorem strictTrue_equal (c : World) (p : Refinement Values c) (same : p.lower = p.upper)
    (q : Carrier c) : strictTrue c p q = q := by
  classical
  simp only [strictTrue, if_pos same]

/-- A strict refinement pair carries the map that adds `true`. -/
theorem strictTrue_strict (c : World) (p : Refinement Values c) (different : p.lower ≠ p.upper)
    (q : Carrier c) : strictTrue c p q = addTrue q := by
  classical
  simp only [strictTrue, if_neg different]

/-- Identity law: the diagonal pair carries the identity map. -/
theorem strictTrue_identity (c : World) (R : Behavior Values c) (q : Carrier c) :
    strictTrue c ⟨R, R, .refl R⟩ q = q :=
  strictTrue_equal c _ rfl q

/-- Adding `true` twice is adding it once. -/
theorem addTrue_idempotent (c : World) (q : Carrier c) : addTrue (addTrue q) = addTrue q := by
  classical
  apply Behavior.ext
  intro d f
  change (q.app f ∪ _) ∪ _ = q.app f ∪ _
  rw [Finset.union_assoc, Finset.union_idempotent]

/-- A strict first step keeps the composite pair strict. -/
theorem chain_strict (c : World) (p : Chain Values c) (different : p.first ≠ p.middle) :
    p.first ≠ p.last := by
  intro same
  exact different (p.firstIncluded.antisymm (same ▸ p.lastIncluded))

/-- Composition law on chains: the two strict-true steps compose to the direct one. -/
theorem strictTrue_composition (c : World) (p : Chain Values c) (q : Carrier c) :
    strictTrue c ⟨p.first, p.middle, p.firstIncluded⟩
        (strictTrue c ⟨p.middle, p.last, p.lastIncluded⟩ q) =
      strictTrue c ⟨p.first, p.last, p.firstIncluded.trans p.lastIncluded⟩ q := by
  classical
  by_cases first : p.first = p.middle
  · rw [strictTrue_equal c ⟨p.first, p.middle, p.firstIncluded⟩ first]
    by_cases last : p.middle = p.last
    · rw [strictTrue_equal c ⟨p.middle, p.last, p.lastIncluded⟩ last,
        strictTrue_equal c ⟨p.first, p.last, p.firstIncluded.trans p.lastIncluded⟩
          (first.trans last)]
    · rw [strictTrue_strict c ⟨p.middle, p.last, p.lastIncluded⟩ last,
        strictTrue_strict c ⟨p.first, p.last, p.firstIncluded.trans p.lastIncluded⟩
          (fun same => last (first.symm.trans same))]
  · rw [strictTrue_strict c ⟨p.first, p.middle, p.firstIncluded⟩ first,
      strictTrue_strict c ⟨p.first, p.last, p.firstIncluded.trans p.lastIncluded⟩
        (chain_strict c p first)]
    by_cases last : p.middle = p.last
    · rw [strictTrue_equal c ⟨p.middle, p.last, p.lastIncluded⟩ last]
    · rw [strictTrue_strict c ⟨p.middle, p.last, p.lastIncluded⟩ last]
      exact addTrue_idempotent c q

/-- Strict-true preserves binary unions at every refinement pair. -/
theorem strictTrue_union (c : World) (p : Refinement Values c) (q r : Carrier c) :
    strictTrue c p (q.union r) = (strictTrue c p q).union (strictTrue c p r) := by
  classical
  by_cases same : p.lower = p.upper
  · rw [strictTrue_equal c p same, strictTrue_equal c p same, strictTrue_equal c p same]
  · rw [strictTrue_strict c p same, strictTrue_strict c p same, strictTrue_strict c p same]
    apply Behavior.ext
    intro d f
    change (q.app f ∪ r.app f) ∪ _ = (q.app f ∪ _) ∪ (r.app f ∪ _)
    ext b
    simp only [Finset.mem_union]
    tauto

section Bottom

universe u

variable {C : Type u} [Category.{u} C] {D E : C ⥤ Type u}

/-- Extending the context of the empty behavior gives the empty behavior. -/
theorem extendContext_empty (θ : D ⟶ E) {B : E.Elements ⥤ Type u} (c : D.Elements) :
    (Behavior.empty : Behavior (CategoryOfElements.map θ ⋙ B) c).extendContext θ =
      Behavior.empty := by
  classical
  apply Behavior.ext
  intro d f
  exact Finset.image_empty _

/-- Reindexing an algebra along a context map preserves its bottom element. -/
theorem bottom_reindex (θ : D ⟶ E) (X : Algebra E.Elements) (c : D.Elements) :
    Algebra.bottom ((Algebra.reindex θ).obj X) c =
      Algebra.bottom X ((CategoryOfElements.map θ).obj c) := by
  change X.a.app _ ((Behavior.empty : Behavior _ c).extendContext θ) = X.a.app _ Behavior.empty
  rw [extendContext_empty]

end Bottom

/-- Every reindexed copy of the constant free Boolean motive has the empty bottom. -/
theorem bottom_result (θ : tailContext Tail ⟶ totalFunctor Tail)
    (x : (tailContext Tail).Elements) :
    Algebra.bottom ((Algebra.reindex θ).obj result) x = (Behavior.empty : Carrier x.1) :=
  (bottom_reindex θ result x).trans
    ((bottom_reindex (baseProjection Tail) (monad.free.obj Booleans)
      ((CategoryOfElements.map θ).obj x)).trans (Algebra.free_bottom Booleans _))

/-- The empty lower bound inside the full upper bound is a strict refinement pair. -/
noncomputable def strictPair (c : World) : Refinement Values c :=
  ⟨Behavior.empty, full c, fun _ _ => Finset.empty_subset _⟩

/-- The two bounds of that pair differ, so the inclusion is strict. -/
theorem strictPair_different (c : World) : (strictPair c).lower ≠ (strictPair c).upper := by
  intro same
  have current := congrArg (fun R : Behavior Values c => R.app (𝟙 c)) same
  change (∅ : Finset Bool) = (full c).app (𝟙 c) at current
  rw [full_current] at current
  exact (by decide : (∅ : Finset Bool) ≠ {false, true}) current

/-- Strict-true adds `true` to the empty behavior, so it does not preserve bottom. -/
theorem strictTrue_empty (c : World) :
    strictTrue c (strictPair c) Behavior.empty =
      Behavior.pure (B := Booleans) (c := basePoint c) true := by
  rw [strictTrue_strict c _ (strictPair_different c)]
  exact Preparation.empty_union _

/-- A tail-context point whose refinement pair is strict. -/
noncomputable def strictPoint (c : World) : (tailContext Tail).Elements :=
  ⟨c, ⟨strictPair c, true⟩⟩

/-- No negative tail has strict-true as the carrier map of a positive transport. The
identity law, the chain composition law, and binary-union preservation all hold, so the
obstruction is the remaining part of the Eilenberg-Moore action. -/
theorem strictTrue_not_transport (N : NegativeTail Tail) :
    ¬ ∃ ρ : PositiveTransport Tail N result,
      ∀ (x : (tailContext Tail).Elements) (q : Carrier x.1),
        ρ.f.app x q = strictTrue x.1 x.2.1 q := by
  rintro ⟨ρ, law⟩
  let c : World := ⟨PUnit.unit⟩
  have preserved := Algebra.hom_bottom ρ (strictPoint c)
  rw [bottom_result, bottom_result] at preserved
  have chosen : (Behavior.empty : Carrier c) =
      Behavior.pure (B := Booleans) (c := basePoint c) true :=
    preserved.symm.trans ((law (strictPoint c) Behavior.empty).trans (strictTrue_empty c))
  exact Safety.empty_ne_pure (D := Booleans) true chosen

/-- The same refusal for a full positive family, which packages such a transport. -/
theorem strictTrue_not_family (N : NegativeTail Tail) :
    ¬ ∃ F : PositiveFamily N result,
      ∀ (x : (tailContext Tail).Elements) (q : Carrier x.1),
        F.transport.f.app x q = strictTrue x.1 x.2.1 q := by
  rintro ⟨F, law⟩
  exact strictTrue_not_transport N ⟨F.transport, law⟩

/-- The companion boundary. The identity carrier map is a lawful positive family. It
agrees with strict-true at every equal refinement pair and differs on strict ones. -/
theorem identity_is_family (N : NegativeTail Tail) :
    ∃ F : PositiveFamily N result,
      ∀ (x : (tailContext Tail).Elements) (q : Carrier x.1),
        F.transport.f.app x q = q :=
  ⟨positive N, fun x q => constantTransport_apply N (monad.free.obj Booleans) x q⟩

end MinervaOrder.FutureEvidence.FullActionPin


/-- info: 'MinervaOrder.FutureEvidence.FullActionPin.Carrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FullActionPin.Carrier

/-- info: 'MinervaOrder.FutureEvidence.FullActionPin.addTrue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FullActionPin.addTrue

/-- info: 'MinervaOrder.FutureEvidence.FullActionPin.strictTrue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FullActionPin.strictTrue

/-- info: 'MinervaOrder.FutureEvidence.FullActionPin.strictTrue_equal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FullActionPin.strictTrue_equal

/-- info: 'MinervaOrder.FutureEvidence.FullActionPin.strictTrue_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FullActionPin.strictTrue_strict

/-- info: 'MinervaOrder.FutureEvidence.FullActionPin.strictTrue_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FullActionPin.strictTrue_identity

/-- info: 'MinervaOrder.FutureEvidence.FullActionPin.addTrue_idempotent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FullActionPin.addTrue_idempotent

/-- info: 'MinervaOrder.FutureEvidence.FullActionPin.chain_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FullActionPin.chain_strict

/-- info: 'MinervaOrder.FutureEvidence.FullActionPin.strictTrue_composition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FullActionPin.strictTrue_composition

/-- info: 'MinervaOrder.FutureEvidence.FullActionPin.strictTrue_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FullActionPin.strictTrue_union

/-- info: 'MinervaOrder.FutureEvidence.FullActionPin.extendContext_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FullActionPin.extendContext_empty

/-- info: 'MinervaOrder.FutureEvidence.FullActionPin.bottom_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FullActionPin.bottom_reindex

/-- info: 'MinervaOrder.FutureEvidence.FullActionPin.bottom_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FullActionPin.bottom_result

/-- info: 'MinervaOrder.FutureEvidence.FullActionPin.strictPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FullActionPin.strictPair

/-- info: 'MinervaOrder.FutureEvidence.FullActionPin.strictPair_different' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FullActionPin.strictPair_different

/-- info: 'MinervaOrder.FutureEvidence.FullActionPin.strictTrue_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FullActionPin.strictTrue_empty

/-- info: 'MinervaOrder.FutureEvidence.FullActionPin.strictPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FullActionPin.strictPoint

/-- info: 'MinervaOrder.FutureEvidence.FullActionPin.strictTrue_not_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FullActionPin.strictTrue_not_transport

/-- info: 'MinervaOrder.FutureEvidence.FullActionPin.strictTrue_not_family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FullActionPin.strictTrue_not_family

/-- info: 'MinervaOrder.FutureEvidence.FullActionPin.identity_is_family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FullActionPin.identity_is_family
