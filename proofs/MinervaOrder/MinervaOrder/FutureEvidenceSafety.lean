import MinervaOrder.FutureEvidenceAlgebra

/-!
# Safety predicates on the complete native future

An endpoint predicate need not persist under evidence growth. Requiring it
at every future arrow produces a displayed subterminal family. Kleisli
pullback retains every endpoint, including delayed branch acquisitions.
-/

namespace MinervaOrder.FutureEvidence.Safety

open CategoryTheory

universe u

variable {C : Type u} [Category.{u} C] {A B : C ⥤ Type u}

abbrev Predicate (A : C ⥤ Type u) := ∀ c, Finset (A.obj c) → Prop

def Holds (P : Predicate A) {c : C} (R : Behavior A c) : Prop :=
  ∀ d (f : c ⟶ d), P d (R.app f)

theorem holds_restrict (P : Predicate A) {c d : C} (R : Behavior A c)
    (f : c ⟶ d) (safe : Holds P R) : Holds P (R.restrict f) :=
  fun e g => safe e (f ≫ g)

/-- The fiber contains only the proposition, without a chosen presentation. -/
def family (P : Predicate A) : (diagram A).Elements ⥤ Type u where
  obj x := ULift (PLift (Holds P x.2))
  map f := ↾fun h => ⟨⟨by
    have safe := holds_restrict P _ f.val h.down.down
    change Holds P ((diagram A).map f.val _) at safe
    rwa [f.property] at safe⟩⟩

theorem family_subsingleton (P : Predicate A) (x : (diagram A).Elements) :
    Subsingleton ((family P).obj x) :=
  inferInstanceAs (Subsingleton (ULift (PLift (Holds P x.2))))

theorem family_congr (P Q : Predicate A) (same : ∀ c s, P c s ↔ Q c s) :
    family P = family Q := by
  have predicates : P = Q := funext fun c => funext fun s => propext (same c s)
  exact congrArg family predicates

/-- The existing free adjunction supplies the actual ordinary native extension. -/
noncomputable def kleisli (g : A ⟶ diagram B) : diagram A ⟶ diagram B :=
  ((Algebra.homEquiv A (monad.free.obj B)).symm g).f

theorem kleisli_apply (g : A ⟶ diagram B) (c : C) (R : Behavior A c) :
    (kleisli g).app c R = (R.map g).join := by
  exact congrArg (fun k => k.app c R)
    (Algebra.homEquiv_symm_apply A (monad.free.obj B) g)

open scoped Classical in
theorem kleisli_component (g : A ⟶ diagram B) {c d : C}
    (R : Behavior A c) (f : c ⟶ d) :
    ((kleisli g).app c R).app f =
      (R.app f).biUnion (fun a => (g.app d a).app (𝟙 d)) := by
  classical
  rw [kleisli_apply]
  ext b
  simp [Behavior.map, Behavior.join]

noncomputable def pullPredicate (g : A ⟶ diagram B) (P : Predicate B) : Predicate A := by
  classical
  exact fun c s => P c (s.biUnion (fun a => (g.app c a).app (𝟙 c)))

theorem holds_kleisli (g : A ⟶ diagram B) (P : Predicate B) {c : C}
    (R : Behavior A c) : Holds P ((kleisli g).app c R) ↔ Holds (pullPredicate g P) R := by
  simp only [Holds, kleisli_component, pullPredicate]

/-- Equality of normalized families, not only an isomorphism of inhabited fibers. -/
theorem family_pullback (g : A ⟶ diagram B) (P : Predicate B) :
    CategoryOfElements.map (kleisli g) ⋙ family P = family (pullPredicate g P) := by
  apply CategoryTheory.Functor.ext
  · intro x y f
    apply ConcreteCategory.hom_ext
    intro value
    exact (family_subsingleton P ((CategoryOfElements.map (kleisli g)).obj y)).elim _ _
  · intro x
    change ULift (PLift (Holds P ((kleisli g).app x.1 x.2))) =
      ULift (PLift (Holds (pullPredicate g P) x.2))
    exact congrArg (fun p : Prop => ULift.{u} (PLift p)) (propext (holds_kleisli g P x.2))

/-- The existing indexed algebra comparison precedes equality of the normalized target family. -/
noncomputable def freeFamilyPullback (g : A ⟶ diagram B) (P : Predicate B) :
    (Algebra.reindex (kleisli g)).obj (monad.free.obj (family P)) ≅
      monad.free.obj (family (pullPredicate g P)) :=
  (Algebra.freeReindex (kleisli g)).app (family P) ≪≫
    monad.free.mapIso (eqToIso (family_pullback g P))

theorem empty_tail_unique {D : C ⥤ Type u} {c : C}
    (empty : ∀ d, (c ⟶ d) → IsEmpty (D.obj d)) (R : Behavior D c) :
    R = Behavior.empty := by
  apply Behavior.ext
  intro d f
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro b _
  exact (empty d f).false b

theorem empty_ne_pure {D : C ⥤ Type u} {c : C} (d : D.obj c) :
    (Behavior.empty : Behavior D c) ≠ Behavior.pure d := by
  intro same
  have current := congrArg (fun R : Behavior D c => R.app (𝟙 c)) same
  exact Finset.empty_ne_singleton _ current

end MinervaOrder.FutureEvidence.Safety

/-- info: 'MinervaOrder.FutureEvidence.Safety.Holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Safety.Holds

/-- info: 'MinervaOrder.FutureEvidence.Safety.holds_restrict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Safety.holds_restrict

/-- info: 'MinervaOrder.FutureEvidence.Safety.family' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Safety.family

/-- info: 'MinervaOrder.FutureEvidence.Safety.family_subsingleton' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Safety.family_subsingleton

/-- info: 'MinervaOrder.FutureEvidence.Safety.family_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Safety.family_congr

/-- info: 'MinervaOrder.FutureEvidence.Safety.kleisli' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Safety.kleisli

/-- info: 'MinervaOrder.FutureEvidence.Safety.kleisli_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Safety.kleisli_apply

/-- info: 'MinervaOrder.FutureEvidence.Safety.kleisli_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Safety.kleisli_component

/-- info: 'MinervaOrder.FutureEvidence.Safety.pullPredicate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Safety.pullPredicate

/-- info: 'MinervaOrder.FutureEvidence.Safety.holds_kleisli' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Safety.holds_kleisli

/-- info: 'MinervaOrder.FutureEvidence.Safety.family_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Safety.family_pullback

/-- info: 'MinervaOrder.FutureEvidence.Safety.freeFamilyPullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Safety.freeFamilyPullback

/-- info: 'MinervaOrder.FutureEvidence.Safety.empty_tail_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Safety.empty_tail_unique

/-- info: 'MinervaOrder.FutureEvidence.Safety.empty_ne_pure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Safety.empty_ne_pure
