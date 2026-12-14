import MinervaOrder.FutureEvidenceDependentFamily
import MinervaOrder.FutureEvidenceStableSuprema

/-!
# Full algebras of compatible future families

The action resolves one finite coordinate profile at a time. This construction
works for every world functor; identifying an adjunction to algebra restriction
requires additional hypotheses.
-/

namespace MinervaOrder.FutureEvidence.FamilyAlgebra

open CategoryTheory

universe u

variable {C D : Type u} [Category.{u} C] [Category.{u} D] (J : D ⥤ C)

abbrev diagram (B : D ⥤ Type u) := futureFamilyDiagram J B

set_option backward.isDefEq.respectTransparency false in
def evaluation (B : D ⥤ Type u) : J ⋙ diagram J B ⟶ B where
  app d := ↾fun q => q.app (𝟙 (J.obj d))
  naturality d e g := by
    ext q
    change q.app (J.map g ≫ 𝟙 (J.obj e)) = B.map g (q.app (𝟙 (J.obj d)))
    have h := (q.naturality (𝟙 (J.obj d)) g).symm
    change q.app (𝟙 (J.obj d) ≫ J.map g) = _ at h
    exact (congrArg (fun f => q.app (d := e) f) (Category.comp_id (J.map g))).trans
      ((congrArg (fun f => q.app (d := e) f) (Category.id_comp (J.map g))).symm.trans h)

variable {J} {B : D ⥤ Type u}

noncomputable def profile {c : C} (R : Behavior (diagram J B) c)
    {d : D} (f : c ⟶ J.obj d) : Behavior B d :=
  ((R.restrict f).precompose J).map (evaluation J B)

theorem mem_profile {c : C} (R : Behavior (diagram J B) c)
    {d e : D} (f : c ⟶ J.obj d) (g : d ⟶ e) (x : B.obj e) :
    x ∈ (profile R f).app g ↔
      ∃ q ∈ R.app (f ≫ J.map g), q.app (𝟙 (J.obj e)) = x :=
  CurrentGenerated.mem_map_iff _ _ _ _

theorem profile_restrict {c : C} (R : Behavior (diagram J B) c)
    {d e : D} (f : c ⟶ J.obj d) (g : d ⟶ e) :
    (profile R f).restrict g = profile R (f ≫ J.map g) := by
  ext k h x
  simp only [Behavior.restrict, mem_profile, Functor.map_comp, Category.assoc]

theorem profile_transport {c d : C} (R : Behavior (diagram J B) c)
    (f : c ⟶ d) {e : D} (g : d ⟶ J.obj e) :
    profile (R.restrict f) g = profile R (f ≫ g) := by
  ext k h x
  simp only [mem_profile, Behavior.restrict, Category.assoc]

variable (J) (X : Algebra D)

def ordered : OrderedDiagram C where
  P := diagram J X.A
  le q r := ∀ (d : D) (f : _ ⟶ J.obj d), AlgebraOrder.Le X (q.app f) (r.app f)
  refl q _ _ := AlgebraOrder.Le.refl X _
  trans h k d f := AlgebraOrder.Le.trans (h d f) (k d f)
  antisymm h k := FutureFamily.ext fun d f => AlgebraOrder.Le.antisymm (h d f) (k d f)
  map_mono := by
    intro c d f q r h e g
    exact h e (f ≫ g)

noncomputable def sup {c : C} (R : Behavior (diagram J X.A) c) :
    FutureFamily J X.A c where
  app f := X.a.app _ (profile R f)
  naturality f g := by
    exact (X.a.naturality_apply g (profile R f)).symm.trans
      (congrArg (X.a.app _) (profile_restrict R f g))

set_option backward.isDefEq.respectTransparency false in
noncomputable def suprema : (ordered J X).StableSuprema where
  sup := sup J X
  upper := by
    intro c R d f q member e g
    have moved : q.restrict g ∈ R.app (f ≫ g) := R.transport f g member
    have bound := AlgebraOrder.action_upper_bound X (profile R (f ≫ g)) (𝟙 e)
      (q.app g) ((mem_profile R (f ≫ g) (𝟙 e) _).mpr ⟨q.restrict g, by
        simpa only [J.map_id, Category.comp_id] using moved, by
        change q.app (g ≫ 𝟙 (J.obj e)) = q.app g
        rw [Category.comp_id]⟩)
    rw [X.A.map_id_apply] at bound
    exact bound
  least := by
    intro c R q bound d f
    apply AlgebraOrder.action_least
    intro e g x member
    obtain ⟨r, hr, rfl⟩ := (mem_profile R f g x).mp member
    have h := bound (J.obj e) (f ≫ J.map g) r hr e (𝟙 (J.obj e))
    change AlgebraOrder.Le X (r.app (𝟙 (J.obj e))) (q.app ((f ≫ J.map g) ≫ 𝟙 (J.obj e))) at h
    rw [q.naturality]
    change AlgebraOrder.Le X (r.app (𝟙 (J.obj e))) (q.app (f ≫ J.map g))
    rwa [Category.comp_id] at h
  stable := by
    intro c d f R
    apply FutureFamily.ext
    intro e g
    exact congrArg (X.a.app e) (profile_transport R f g).symm

noncomputable def algebra : Algebra C := (suprema J X).algebra

theorem algebra_action {c : C} (R : Behavior (diagram J X.A) c)
    {d : D} (f : c ⟶ J.obj d) :
    ((algebra J X).a.app c R).app f = X.a.app d (profile R f) := rfl

theorem algebra_le_iff {c : C} (q r : FutureFamily J X.A c) :
    AlgebraOrder.Le (algebra J X) q r ↔
      ∀ (d : D) (f : c ⟶ J.obj d), AlgebraOrder.Le X (q.app f) (r.app f) :=
  (suprema J X).le_iff q r

end MinervaOrder.FutureEvidence.FamilyAlgebra

/-- info: 'MinervaOrder.FutureEvidence.FamilyAlgebra.diagram' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FamilyAlgebra.diagram

/-- info: 'MinervaOrder.FutureEvidence.FamilyAlgebra.evaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FamilyAlgebra.evaluation

/-- info: 'MinervaOrder.FutureEvidence.FamilyAlgebra.profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FamilyAlgebra.profile

/-- info: 'MinervaOrder.FutureEvidence.FamilyAlgebra.mem_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FamilyAlgebra.mem_profile

/-- info: 'MinervaOrder.FutureEvidence.FamilyAlgebra.profile_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FamilyAlgebra.profile_restrict

/-- info: 'MinervaOrder.FutureEvidence.FamilyAlgebra.profile_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FamilyAlgebra.profile_transport

/-- info: 'MinervaOrder.FutureEvidence.FamilyAlgebra.ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FamilyAlgebra.ordered

/-- info: 'MinervaOrder.FutureEvidence.FamilyAlgebra.sup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FamilyAlgebra.sup

/-- info: 'MinervaOrder.FutureEvidence.FamilyAlgebra.suprema' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FamilyAlgebra.suprema

/-- info: 'MinervaOrder.FutureEvidence.FamilyAlgebra.algebra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FamilyAlgebra.algebra

/-- info: 'MinervaOrder.FutureEvidence.FamilyAlgebra.algebra_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FamilyAlgebra.algebra_action

/-- info: 'MinervaOrder.FutureEvidence.FamilyAlgebra.algebra_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FamilyAlgebra.algebra_le_iff
