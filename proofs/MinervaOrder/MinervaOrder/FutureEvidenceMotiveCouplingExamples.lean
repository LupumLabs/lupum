import MinervaOrder.FutureEvidenceCoupledFree

/-!
# A nonzero coupled section and its mixed-index restriction

Both generators retain a nonbottom marker. Their join has neither input index,
so every full section of the coupling must return the local bottom there.
-/

namespace MinervaOrder.FutureEvidence.ResolvedIndex.Examples

open CategoryTheory FunctorToTypesSlice

abbrev World := Discrete PUnit
abbrev point : World := ⟨PUnit.unit⟩
abbrev values : World ⥤ Type := (Functor.const World).obj Bool
abbrev markers : (diagram values).Elements ⥤ Type := (Functor.const _).obj PUnit
noncomputable abbrev indexAlgebra := monad.free.obj values
noncomputable abbrev motive := monad.free.obj markers

def markedGenerators : values ⟶ totalFunctor motive.A where
  app c := ↾fun b => ⟨Behavior.pure b, Behavior.pure PUnit.unit⟩
  naturality c d f := by
    have same : c = d := Discrete.ext (Discrete.eq_of_hom f)
    subst d
    have same : f = 𝟙 c := Subsingleton.elim _ _
    subst f
    ext b
    rfl

theorem markedGenerators_over :
    markedGenerators ≫ totalProjection motive.A = unit values := rfl

noncomputable def markedSection : Algebra.FullSection (projection indexAlgebra motive) :=
  freeSection motive markedGenerators markedGenerators_over

theorem markedSection_pure (b : Bool) :
    markedSection.val.f.app point (Behavior.pure b) =
      (⟨Behavior.pure b, Behavior.pure PUnit.unit⟩ : (totalFunctor motive.A).obj point) :=
  freeSection_pure motive markedGenerators markedGenerators_over point b

theorem marker_nonbottom (g : Behavior values point) :
    (Behavior.pure (B := markers) (c := ⟨point, g⟩) PUnit.unit) ≠
      Algebra.bottom motive ⟨point, g⟩ := by
  intro same
  have current := congrArg (fun R : Behavior markers ⟨point, g⟩ => R.app (𝟙 _)) same
  have member : PUnit.unit ∈ (Behavior.pure (B := markers) (c := ⟨point, g⟩)
      PUnit.unit).app (𝟙 _) := by
    rw [Behavior.pure_current]
    exact Finset.mem_singleton_self _
  rw [current] at member
  exact Finset.notMem_empty _ member

noncomputable def mixed : Behavior values point := (Behavior.pure false).union (Behavior.pure true)

noncomputable def inputs : Behavior (diagram values) point :=
  (Behavior.pure (Behavior.pure false)).union (Behavior.pure (Behavior.pure true))

theorem resolve_inputs : indexAlgebra.a.app point inputs = mixed := by
  change inputs.join = mixed
  exact (Behavior.join_union _ _).trans (congrArg₂ Behavior.union (join_pure _) (join_pure _))

theorem inputs_omit_resolved (d : World) (f : point ⟶ d) (a : (diagram values).obj d)
    (member : a ∈ inputs.app f) :
    a ≠ (diagram values).map f (indexAlgebra.a.app point inputs) := by
  classical
  have world : d = point := Subsingleton.elim _ _
  subst d
  have arrow : f = 𝟙 point := Subsingleton.elim _ _
  subst f
  change Behavior values point at a
  rw [resolve_inputs]
  change a ≠ mixed
  change a ∈ ({Behavior.pure (B := values) (c := point) false} : Finset _) ∪ {Behavior.pure true} at member
  rw [Finset.mem_union, Finset.mem_singleton, Finset.mem_singleton] at member
  intro same
  have current := congrArg (fun R : Behavior values point => R.app (𝟙 point)) same
  rcases member with rfl | rfl
  · have present : true ∈ mixed.app (𝟙 point) :=
      (CurrentGenerated.mem_union_iff _ _ _ _).mpr (Or.inr (by
        rw [Behavior.pure_current]
        exact Finset.mem_singleton_self _))
    have missing := current.symm ▸ present
    rw [Behavior.pure_current] at missing
    have impossible := Finset.mem_singleton.mp missing
    cases impossible
  · have present : false ∈ mixed.app (𝟙 point) :=
      (CurrentGenerated.mem_union_iff _ _ _ _).mpr (Or.inl (by
        rw [Behavior.pure_current]
        exact Finset.mem_singleton_self _))
    have missing := current.symm ▸ present
    rw [Behavior.pure_current] at missing
    have impossible := Finset.mem_singleton.mp missing
    cases impossible

theorem every_section_mixed_bottom (s : Algebra.FullSection (projection indexAlgebra motive)) :
    s.val.f.app point mixed =
      (⟨mixed, Algebra.bottom motive ⟨point, mixed⟩⟩ : (totalFunctor motive.A).obj point) := by
  have law := section_bottom_of_absent indexAlgebra motive s inputs inputs_omit_resolved
  exact Eq.mp (congrArg (fun g : indexAlgebra.A.obj point =>
    s.val.f.app point g = (⟨g, Algebra.bottom motive ⟨point, g⟩⟩ :
      (totalFunctor motive.A).obj point)) resolve_inputs) law

theorem markedSection_mixed_bottom :
    markedSection.val.f.app point mixed =
      (⟨mixed, Algebra.bottom motive ⟨point, mixed⟩⟩ : (totalFunctor motive.A).obj point) :=
  every_section_mixed_bottom markedSection

theorem mixed_marker_refused :
    ¬∃ s : Algebra.FullSection (projection indexAlgebra motive),
      s.val.f.app point mixed =
        (⟨mixed, Behavior.pure PUnit.unit⟩ : (totalFunctor motive.A).obj point) := by
  rintro ⟨s, marked⟩
  have same := (every_section_mixed_bottom s).symm.trans marked
  exact marker_nonbottom mixed (Sigma.mk.inj same).2.eq.symm

end MinervaOrder.FutureEvidence.ResolvedIndex.Examples

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.Examples.World' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.Examples.World

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.Examples.point' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.Examples.point

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.Examples.values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.Examples.values

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.Examples.markers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.Examples.markers

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.Examples.indexAlgebra' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.Examples.indexAlgebra

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.Examples.motive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.Examples.motive

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.Examples.markedGenerators' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.Examples.markedGenerators

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.Examples.markedGenerators_over' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.Examples.markedGenerators_over

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.Examples.markedSection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.Examples.markedSection

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.Examples.markedSection_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.Examples.markedSection_pure

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.Examples.marker_nonbottom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.Examples.marker_nonbottom

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.Examples.mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.Examples.mixed

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.Examples.inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.Examples.inputs

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.Examples.resolve_inputs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.Examples.resolve_inputs

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.Examples.inputs_omit_resolved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.Examples.inputs_omit_resolved

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.Examples.every_section_mixed_bottom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.Examples.every_section_mixed_bottom

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.Examples.markedSection_mixed_bottom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.Examples.markedSection_mixed_bottom

/-- info: 'MinervaOrder.FutureEvidence.ResolvedIndex.Examples.mixed_marker_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ResolvedIndex.Examples.mixed_marker_refused
