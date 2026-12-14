import MinervaOrder.FutureEvidenceTope
import MinervaOrder.FutureEvidenceDependentHandler

/-!
# Fullness is one inequality

A full algebra is an ordered diagram with stable least future upper bounds. In
that reading a full map is a natural monotone map that preserves those bounds,
and one half of the preservation is automatic. For a natural monotone carrier
map `k` and a profile `V`,

  `α (M k V) ≤ k (α V)`

always holds: every entry of the transported profile is the image of an entry
of `V`, which is below the transport of `α V`, and `k` is natural and monotone.
So `k` is a full map exactly when the converse inequality holds,

  `k (α V) ≤ α (M k V)`.

The same holds for a dependent handler. A natural map out of the total carrier
that is monotone on every fiber always satisfies
`α_Q (M j (tag R)) ≤ j (a, α_P R)`, and it is a dependent handler exactly when

  `j (a, α_P R) ≤ α_Q (M j (tag R))`.

The condition says that the image of a local least bound does not exceed the
least bound of the images. For a natural monotone map it is the only place where
fullness can fail. At the empty profile the condition is the bottom law
(`MonotoneMap.map_bottom`). `FutureEvidenceAlgebraOrder` records one refused
carrier map that is monotone (`strictTrue_monotone`) and that loses the bottom
law; this module does not re-prove that record.

The cut along a tope is a deflation that satisfies the inequality, which is a
second reading of `Tope.cutHom`.

Boundary: the base category has world arrows only.
-/

namespace MinervaOrder.FutureEvidence

open CategoryTheory FunctorToTypesSlice

universe u

variable {C : Type u} [Category.{u} C]

/-- A carrier map that is monotone for the algebra orders. -/
def MonotoneMap {X Y : Algebra C} (k : X.A ⟶ Y.A) : Prop :=
  ∀ (c : C) (x x' : X.A.obj c), AlgebraOrder.Le X x x' →
    AlgebraOrder.Le Y (k.app c x) (k.app c x')

namespace MonotoneMap

variable {X Y : Algebra C} {k : X.A ⟶ Y.A}

/-- The automatic half: the least bound of the images is below the image of the least
bound. -/
theorem action_le (monotone : MonotoneMap k) {c : C} (V : Behavior X.A c) :
    AlgebraOrder.Le Y (Y.a.app c (V.map k)) (k.app c (X.a.app c V)) := by
  apply AlgebraOrder.action_least
  intro d f q member
  obtain ⟨p, hp, rfl⟩ := (Behavior.mem_map k V f q).mp member
  have natural := k.naturality_apply f (X.a.app c V)
  change k.app d (X.A.map f (X.a.app c V)) = Y.A.map f (k.app c (X.a.app c V)) at natural
  rw [← natural]
  exact monotone d p _ (AlgebraOrder.action_upper_bound X V f p hp)

/-- Fullness from the one remaining inequality. -/
noncomputable def toHom (monotone : MonotoneMap k)
    (lax : ∀ (c : C) (V : Behavior X.A c),
      AlgebraOrder.Le Y (k.app c (X.a.app c V)) (Y.a.app c (V.map k))) : X ⟶ Y where
  f := k
  h := by
    ext c V
    change Behavior X.A c at V
    exact AlgebraOrder.Le.antisymm (monotone.action_le V) (lax c V)

end MonotoneMap

/-- Every full map is monotone. -/
theorem hom_monotoneMap {X Y : Algebra C} (h : X ⟶ Y) : MonotoneMap h.f :=
  fun _ _ _ below => AlgebraOrder.hom_monotone h below

/-- A carrier map is full exactly when it is monotone and satisfies the one inequality. -/
theorem full_iff {X Y : Algebra C} (k : X.A ⟶ Y.A) :
    (∃ h : X ⟶ Y, h.f = k) ↔
      MonotoneMap k ∧ ∀ (c : C) (V : Behavior X.A c),
        AlgebraOrder.Le Y (k.app c (X.a.app c V)) (Y.a.app c (V.map k)) := by
  constructor
  · rintro ⟨h, rfl⟩
    refine ⟨hom_monotoneMap h, fun c V => ?_⟩
    rw [Algebra.hom_action]
    exact AlgebraOrder.Le.refl Y _
  · rintro ⟨monotone, lax⟩
    exact ⟨monotone.toHom lax, rfl⟩

/-- The inequality at the empty profile is the bottom law. -/
theorem MonotoneMap.map_bottom {X Y : Algebra C} {k : X.A ⟶ Y.A} (c : C)
    (lax : AlgebraOrder.Le Y (k.app c (X.a.app c Behavior.empty))
      (Y.a.app c ((Behavior.empty : Behavior X.A c).map k))) :
    k.app c (Algebra.bottom X c) = Algebra.bottom Y c := by
  have emptied : (Behavior.empty : Behavior X.A c).map k = Behavior.empty := by
    apply Behavior.ext_mem
    intro d f y
    rw [Behavior.mem_map]
    constructor
    · rintro ⟨p, hp, -⟩
      exact absurd hp (Finset.notMem_empty p)
    · intro member
      exact absurd member (Finset.notMem_empty y)
  rw [emptied] at lax
  exact AlgebraOrder.Le.antisymm lax (AlgebraOrder.bottom_le Y _)

section Dependent

variable {A : C ⥤ Type u} {P : Algebra A.Elements} {Q : Algebra C}

/-- A map out of the total carrier that is monotone on every fiber. -/
def FiberMonotone (j : totalFunctor P.A ⟶ Q.A) : Prop :=
  ∀ (x : A.Elements) (p p' : P.A.obj x), AlgebraOrder.Le P p p' →
    AlgebraOrder.Le Q (j.app x.1 ⟨x.2, p⟩) (j.app x.1 ⟨x.2, p'⟩)

/-- The automatic half for dependent handlers. -/
theorem FiberMonotone.action_le {j : totalFunctor P.A ⟶ Q.A} (monotone : FiberMonotone j)
    (x : A.Elements) (R : Behavior P.A x) :
    AlgebraOrder.Le Q (Q.a.app x.1 ((tag R).map j)) (j.app x.1 ⟨x.2, P.a.app x R⟩) := by
  apply AlgebraOrder.action_least
  intro d f q member
  obtain ⟨w, hw, rfl⟩ := (Behavior.mem_map j (tag R) f q).mp member
  obtain ⟨p, hp, rfl⟩ := (mem_tag R f w).mp hw
  have natural := j.naturality_apply f (⟨x.2, P.a.app x R⟩ : (totalFunctor P.A).obj x.1)
  change j.app d ⟨A.map f x.2, P.A.map (liftArrow x f) (P.a.app x R)⟩ =
    Q.A.map f (j.app x.1 ⟨x.2, P.a.app x R⟩) at natural
  rw [← natural]
  exact monotone ⟨d, A.map f x.2⟩ p _
    (AlgebraOrder.action_upper_bound P R (liftArrow x f) p hp)

/-- A dependent handler from the one remaining inequality. -/
noncomputable def DependentHandler.ofLax (j : totalFunctor P.A ⟶ Q.A)
    (monotone : FiberMonotone j)
    (lax : ∀ (x : A.Elements) (R : Behavior P.A x),
      AlgebraOrder.Le Q (j.app x.1 ⟨x.2, P.a.app x R⟩) (Q.a.app x.1 ((tag R).map j))) :
    DependentHandler P Q where
  j := j
  full x R := AlgebraOrder.Le.antisymm (lax x R) (monotone.action_le x R)

/-- Every dependent handler is monotone on every fiber. -/
theorem DependentHandler.fiberMonotone (h : DependentHandler P Q) : FiberMonotone h.j := by
  intro x p p' below
  have joined := h.fiber_join x p p'
  have same := congrArg (fun q : P.A.obj x => h.j.app x.1 ⟨x.2, q⟩) below
  exact joined.symm.trans same

end Dependent

end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.MonotoneMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.MonotoneMap

/-- info: 'MinervaOrder.FutureEvidence.MonotoneMap.action_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.MonotoneMap.action_le

/-- info: 'MinervaOrder.FutureEvidence.MonotoneMap.toHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.MonotoneMap.toHom

/-- info: 'MinervaOrder.FutureEvidence.hom_monotoneMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.hom_monotoneMap

/-- info: 'MinervaOrder.FutureEvidence.full_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.full_iff

/-- info: 'MinervaOrder.FutureEvidence.MonotoneMap.map_bottom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.MonotoneMap.map_bottom

/-- info: 'MinervaOrder.FutureEvidence.FiberMonotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FiberMonotone

/-- info: 'MinervaOrder.FutureEvidence.FiberMonotone.action_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FiberMonotone.action_le

/-- info: 'MinervaOrder.FutureEvidence.DependentHandler.ofLax' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentHandler.ofLax

/-- info: 'MinervaOrder.FutureEvidence.DependentHandler.fiberMonotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentHandler.fiberMonotone
