import MinervaOrder.FutureEvidenceResolvedIndex
import MinervaOrder.FutureEvidenceAggregateSection

/-!
# The resolved-index motive coupling

An independent family receives a named total algebra over its index algebra.
The chosen action first resolves indices and then resolves only the payloads
on that trajectory. Full branch lifts refer to this action explicitly.
-/

namespace MinervaOrder.FutureEvidence.ResolvedIndex

open CategoryTheory FunctorToTypesSlice

universe u

variable {C : Type u} [Category.{u} C] (G : Algebra C)

noncomputable def action (K : Algebra G.A.Elements) :
    diagram (totalFunctor K.A) ⟶ totalFunctor K.A :=
  filter G ≫ totalNatTrans K.a

set_option backward.isDefEq.respectTransparency false in
noncomputable def coupling (K : Algebra G.A.Elements) : Algebra C where
  A := totalFunctor K.A
  a := action G K
  unit := by
    ext c w
    change (totalNatTrans K.a).app c ((filter G).app c (Behavior.pure w)) = w
    rw [filter_pure]
    rcases w with ⟨a, p⟩
    exact congrArg (fun q : K.A.obj ⟨c, a⟩ =>
      (⟨a, q⟩ : (totalFunctor K.A).obj c)) (Algebra.action_pure K ⟨c, a⟩ p)
  assoc := by
    ext c R
    change (totalNatTrans K.a).app c ((filter G).app c R.join) =
      (totalNatTrans K.a).app c ((filter G).app c (R.map (action G K)))
    rw [filter_join]
    have mapped : R.map (action G K) =
        (R.map (filter G (B := K.A))).map (totalNatTrans K.a) :=
      (Behavior.map_map _ _ R).symm
    rw [mapped, filter_map]
    generalize (filter G (B := diagram K.A)).app c (R.map (filter G (B := K.A))) = w
    rcases w with ⟨a, S⟩
    exact congrArg (fun q : K.A.obj ⟨c, a⟩ =>
      (⟨a, q⟩ : (totalFunctor K.A).obj c)) (Algebra.action_join K ⟨c, a⟩ S)

noncomputable def projection (K : Algebra G.A.Elements) : coupling G K ⟶ G where
  f := totalProjection K.A
  h := by
    ext c R
    rfl

set_option backward.isDefEq.respectTransparency false in
noncomputable def couplingMap {K L : Algebra G.A.Elements} (m : K ⟶ L) :
    coupling G K ⟶ coupling G L where
  f := totalNatTrans m.f
  h := by
    ext c R
    change (totalNatTrans L.a).app c ((filter G).app c (R.map (totalNatTrans m.f))) =
      (totalNatTrans m.f).app c ((totalNatTrans K.a).app c ((filter G).app c R))
    rw [filter_map]
    generalize (filter G (B := K.A)).app c R = w
    rcases w with ⟨a, S⟩
    exact congrArg (fun q : L.A.obj ⟨c, a⟩ =>
      (⟨a, q⟩ : (totalFunctor L.A).obj c)) (Algebra.hom_action m ⟨c, a⟩ S).symm

theorem couplingMap_projection {K L : Algebra G.A.Elements} (m : K ⟶ L) :
    couplingMap G m ≫ projection G L = projection G K := by
  apply Monad.Algebra.Hom.ext
  rfl

/-- The codomain records the chosen action and its full projection. -/
noncomputable def couplingFunctor : Algebra G.A.Elements ⥤ Over G where
  obj K := Over.mk (projection G K)
  map m := Over.homMk (couplingMap G m) (couplingMap_projection G m)
  map_id K := by
    apply Over.OverMorphism.ext
    apply Monad.Algebra.Hom.ext
    rfl
  map_comp m n := by
    apply Over.OverMorphism.ext
    apply Monad.Algebra.Hom.ext
    rfl

theorem couplingMap_injective {K L : Algebra G.A.Elements} :
    Function.Injective (couplingMap G (K := K) (L := L)) := by
  intro m n same
  apply Monad.Algebra.Hom.ext
  ext x p
  have values := congrArg (fun k : coupling G K ⟶ coupling G L =>
    k.f.app x.1 ⟨x.2, p⟩) same
  exact (Sigma.mk.inj values).2.eq

instance couplingFunctorFaithful : (couplingFunctor G).Faithful where
  map_injective same := couplingMap_injective G (congrArg Over.Hom.left same)

theorem coupling_action (K : Algebra G.A.Elements) {c : C}
    (R : Behavior (totalFunctor K.A) c) :
    (coupling G K).a.app c R =
      ⟨resolve G R, K.a.app ⟨c, resolve G R⟩ (selectProfile ⟨c, resolve G R⟩ R)⟩ := rfl

theorem resolve_section (K : Algebra G.A.Elements) (s : G.A ⟶ totalFunctor K.A)
    (over : s ≫ totalProjection K.A = 𝟙 G.A) {c : C} (R : Behavior G.A c) :
    resolve G (R.map s) = G.a.app c R := by
  change G.a.app c ((R.map s).map (totalProjection K.A)) = _
  rw [Behavior.map_map, over]
  exact congrArg (G.a.app c) (congrArg (fun m => m.app c R) (functor.map_id G.A))

/-- The full action equation for a section of this particular coupling. -/
def SectionLaw (K : Algebra G.A.Elements) (s : G.A ⟶ totalFunctor K.A) : Prop :=
  ∀ (c : C) (R : Behavior G.A c), s.app c (G.a.app c R) =
    ⟨G.a.app c R, K.a.app ⟨c, G.a.app c R⟩
      (selectProfile ⟨c, G.a.app c R⟩ (R.map s))⟩

set_option backward.isDefEq.respectTransparency false in
theorem action_section (K : Algebra G.A.Elements) (s : G.A ⟶ totalFunctor K.A)
    (over : s ≫ totalProjection K.A = 𝟙 G.A) {c : C} (R : Behavior G.A c) :
    (coupling G K).a.app c (R.map s) =
      ⟨G.a.app c R, K.a.app ⟨c, G.a.app c R⟩
        (selectProfile ⟨c, G.a.app c R⟩ (R.map s))⟩ :=
  congrArg ((totalNatTrans K.a).app c)
    (filter_eq G (R.map s) _ (resolve_section G K s over R))

set_option backward.isDefEq.respectTransparency false in
theorem section_law (K : Algebra G.A.Elements) (s : Algebra.FullSection (projection G K)) :
    SectionLaw G K s.val.f := by
  intro c R
  exact (Algebra.hom_action s.val c R).trans
    (action_section G K s.val.f (congrArg Monad.Algebra.Hom.f s.property) R)

noncomputable def sectionOfLaw (K : Algebra G.A.Elements) (s : G.A ⟶ totalFunctor K.A)
    (over : s ≫ totalProjection K.A = 𝟙 G.A) (law : SectionLaw G K s) :
    Algebra.FullSection (projection G K) :=
  ⟨{ f := s, h := by
       ext c R
       exact (action_section G K s over R).trans (law c R).symm },
    Monad.Algebra.Hom.ext over⟩

set_option backward.isDefEq.respectTransparency false in
/-- Absence is checked along the entire resolved trajectory, including delayed entries. -/
theorem section_bottom_of_absent (K : Algebra G.A.Elements)
    (s : Algebra.FullSection (projection G K)) {c : C} (R : Behavior G.A c)
    (absent : ∀ (d : C) (f : c ⟶ d) (a : G.A.obj d), a ∈ R.app f →
      a ≠ G.A.map f (G.a.app c R)) :
    s.val.f.app c (G.a.app c R) =
      ⟨G.a.app c R, Algebra.bottom K ⟨c, G.a.app c R⟩⟩ := by
  refine (section_law G K s c R).trans ?_
  have empty : selectProfile (⟨c, G.a.app c R⟩ : G.A.Elements) (R.map s.val.f) = Behavior.empty := by
    apply Behavior.ext_mem
    intro y f p
    rw [mem_selectProfile, Behavior.mem_map]
    constructor
    · rintro ⟨a, member, same⟩
      have projected := congrArg Sigma.fst same
      change (projection G K).f.app y.1 (s.val.f.app y.1 a) = y.2 at projected
      have sameIndex := (s.projection_apply y.1 a).symm.trans projected
      exact (absent y.1 f.1 a member (sameIndex.trans f.property.symm)).elim
    · intro member
      exact (Finset.notMem_empty _ member).elim
  exact congrArg (fun S : Behavior K.A ⟨c, G.a.app c R⟩ =>
    (⟨G.a.app c R, K.a.app ⟨c, G.a.app c R⟩ S⟩ : (totalFunctor K.A).obj c)) empty

end MinervaOrder.FutureEvidence.ResolvedIndex

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.action

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.coupling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.coupling

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.projection

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.couplingMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.couplingMap

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.couplingMap_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.couplingMap_projection

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.couplingFunctor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.couplingFunctor

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.couplingMap_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.couplingMap_injective

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.couplingFunctorFaithful' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.couplingFunctorFaithful

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.coupling_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.coupling_action

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.resolve_section' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.resolve_section

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.SectionLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.SectionLaw

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.action_section' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.action_section

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.section_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.section_law

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.sectionOfLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.sectionOfLaw

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.section_bottom_of_absent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.section_bottom_of_absent
