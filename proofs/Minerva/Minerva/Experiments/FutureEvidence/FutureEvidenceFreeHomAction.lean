import Minerva.Experiments.FutureEvidence.FutureEvidenceFreeHom

/-!
# The native algebra of free-algebra arrows

The carrier is the actual future-cone algebra-hom display. Its action is
transported through the proved matrix isomorphism. The evaluation theorem
below identifies that action with the diagonal native union of the available
arrows, on arbitrary native inputs. It does not assert joint linearity of
ordinary application.
-/

namespace MinervaOrder.FutureEvidence.FreeHom

open CategoryTheory RestrictedEvidence Seeds

universe u

variable {W : Type u} [Preorder W] (A B : W ⥤ Type u) [∀ w, Finite (A.obj w)]

noncomputable def action : diagram (homDiagram A B) ⟶ homDiagram A B :=
  map (iso A B).hom ≫ multiplication (product A B) ≫ (iso A B).inv

theorem encode_action {root : W} (Z : Behavior (homDiagram A B) root) :
    equiv A B root ((action A B).app root Z) = (Z.map (iso A B).hom).join :=
  (equiv A B root).apply_symm_apply _

theorem action_equation :
    action A B ≫ (iso A B).hom = map (iso A B).hom ≫ multiplication (product A B) := by
  ext root Z
  exact encode_action A B Z

/-- The entire native hom carrier is an algebra, including arrows without finite code. -/
noncomputable def algebra : Algebra W where
  A := homDiagram A B
  a := action A B
  unit := by
    ext root f
    apply (equiv A B root).injective
    change equiv A B root ((action A B).app root (Behavior.pure f)) = equiv A B root f
    rw [encode_action]
    have singleton := congrArg (fun k => k.app root f) (unit_natural (iso A B).hom)
    change Behavior.pure (equiv A B root f) = (Behavior.pure f).map (iso A B).hom at singleton
    exact (congrArg Behavior.join singleton.symm).trans (join_pure _)
  assoc := by
    ext root Z
    apply (equiv A B root).injective
    change equiv A B root ((action A B).app root Z.join) =
      equiv A B root ((action A B).app root (Z.map (action A B)))
    rw [encode_action, encode_action]
    have natural := congrArg (fun k => k.app root Z) (multiplication_natural (iso A B).hom)
    change (Z.map (map (iso A B).hom)).join = Z.join.map (iso A B).hom at natural
    have composite := congrArg (fun k => k.app root Z)
      (functor.map_comp (action A B) (iso A B).hom)
    change Z.map (action A B ≫ (iso A B).hom) =
      (Z.map (action A B)).map (iso A B).hom at composite
    have composite' := congrArg (fun k => k.app root Z)
      (functor.map_comp (map (iso A B).hom) (multiplication (product A B)))
    change Z.map (map (iso A B).hom ≫ multiplication (product A B)) =
      (Z.map (map (iso A B).hom)).map (multiplication (product A B)) at composite'
    rw [← natural, ← composite, action_equation, composite', join_associative]

noncomputable def algebraIso : algebra A B ≅ monad.free.obj (product A B) :=
  Monad.Algebra.isoMk (iso A B) (action_equation A B).symm

theorem mem_hom {root : W} (h : Hom A B root) {w z : Cone root}
    (R : Behavior (onCone A root) w) (f : w ⟶ z) (b : B.obj z.val) :
    b ∈ (h.f.app w R).app f ↔
      ∃ a ∈ R.app f, pair A B a b ∈ (equiv A B root h).app (homOfLE z.property) := by
  have member := mem_interpret (equiv A B root h) R f b
  have applied := congrArg (fun k : Hom A B root => b ∈ (k.f.app w R).app f)
    (interpret_equiv h)
  exact (Iff.of_eq applied).symm.trans member

/-- Input at a later root, in the actual later cone display. -/
def inputAt {root : W} {w z : Cone root} (R : Behavior (onCone A root) w) (f : w ⟶ z) :
    Behavior (onCone A z.val) (coneRoot z.val) :=
  (R.restrict f).precompose (B := onCone A root) (c := coneRoot z.val) (coneEmbedding z.property)

theorem mem_encoded_join {root z : W} (Z : Behavior (homDiagram A B) root)
    (f : root ⟶ z) (a : A.obj z) (b : B.obj z) :
    pair A B a b ∈ (Z.map (iso A B).hom).join.app f ↔
      ∃ h ∈ Z.app f, pair A B a b ∈ (equiv A B z h).app (𝟙 z) := by
  classical
  change (pair A B a b ∈ ((Z.app f).image (equiv A B z)).biUnion
    (fun M => M.app (𝟙 z))) ↔ _
  constructor
  · intro member
    obtain ⟨M, hM, hab⟩ := Finset.mem_biUnion.mp member
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hM
    exact ⟨h, hh, hab⟩
  · rintro ⟨h, hh, hab⟩
    exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_image.mpr ⟨h, hh, rfl⟩, hab⟩

/-- The transported algebra action is the diagonal union of actual arrow applications.
The input is arbitrary native evidence, and the statement ranges over every future endpoint. -/
theorem mem_action_apply {root : W} (Z : Behavior (homDiagram A B) root)
    {w z : Cone root} (R : Behavior (onCone A root) w) (f : w ⟶ z) (b : B.obj z.val) :
    b ∈ (((algebra A B).a.app root Z).f.app w R).app f ↔
      ∃ h : Hom A B z.val, h ∈ Z.app (homOfLE z.property) ∧
        b ∈ (h.f.app (coneRoot z.val) (inputAt A R f)).app (𝟙 (coneRoot z.val)) := by
  have image := mem_interpret (Z.map (iso A B).hom).join R f b
  change (b ∈ (((algebra A B).a.app root Z).f.app w R).app f) ↔ _ at image
  refine image.trans ?_
  constructor
  · rintro ⟨a, ha, hab⟩
    obtain ⟨h, hh, member⟩ :=
      (mem_encoded_join A B Z (homOfLE z.property) a b).mp hab
    exact ⟨h, hh, (mem_hom A B h (inputAt A R f) (𝟙 _) b).mpr ⟨a, ha, member⟩⟩
  · rintro ⟨h, hh, member⟩
    obtain ⟨a, ha, hab⟩ := (mem_hom A B h (inputAt A R f) (𝟙 _) b).mp member
    exact ⟨a, ha, (mem_encoded_join A B Z (homOfLE z.property) a b).mpr ⟨h, hh, hab⟩⟩

variable {D : W ⥤ Type u}

/-- A higher-order arrow consumes the actual hom algebra through its free presentation. -/
noncomputable def secondOrder (M : Computation (product (product A B) D)) :
    algebra A B ⟶ monad.free.obj D :=
  (algebraIso A B).hom ≫ toHom M

theorem mem_secondOrder (M : Computation (product (product A B) D)) {root z : W}
    (h : Hom A B root) (f : root ⟶ z) (d : D.obj z) :
    d ∈ ((secondOrder A B M).f.app root h).app f ↔
      ∃ ab ∈ (equiv A B root h).app f, pair (product A B) D ab d ∈ M.app z :=
  mem_toHom M (equiv A B root h) f d

variable [∀ w, Finite (B.obj w)]

instance finiteProduct (w : W) : Finite ((product A B).obj w) :=
  inferInstanceAs (Finite (A.obj w × B.obj w))

/-- A second algebra-arrow layer needs finite generators, not a finite carrier of arrows. -/
noncomputable def secondOrderEquiv (D : W ⥤ Type u) :
    (algebra A B ⟶ monad.free.obj D) ≃ Computation (product (product A B) D) where
  toFun h := globalEquiv ((algebraIso A B).inv ≫ h)
  invFun := secondOrder A B
  left_inv h := by
    change (algebraIso A B).hom ≫ globalEquiv.symm
      (globalEquiv ((algebraIso A B).inv ≫ h)) = h
    rw [Equiv.symm_apply_apply, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  right_inv M := by
    change globalEquiv ((algebraIso A B).inv ≫ ((algebraIso A B).hom ≫ toHom M)) = M
    rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    exact globalEquiv.apply_symm_apply M

end MinervaOrder.FutureEvidence.FreeHom

/-- info: 'MinervaOrder.FutureEvidence.FreeHom.encode_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FreeHom.encode_action

/-- info: 'MinervaOrder.FutureEvidence.FreeHom.action_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FreeHom.action_equation

/-- info: 'MinervaOrder.FutureEvidence.FreeHom.algebra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FreeHom.algebra

/-- info: 'MinervaOrder.FutureEvidence.FreeHom.algebraIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FreeHom.algebraIso

/-- info: 'MinervaOrder.FutureEvidence.FreeHom.mem_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FreeHom.mem_hom

/-- info: 'MinervaOrder.FutureEvidence.FreeHom.mem_encoded_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FreeHom.mem_encoded_join

/-- info: 'MinervaOrder.FutureEvidence.FreeHom.mem_action_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FreeHom.mem_action_apply

/-- info: 'MinervaOrder.FutureEvidence.FreeHom.secondOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FreeHom.secondOrder

/-- info: 'MinervaOrder.FutureEvidence.FreeHom.mem_secondOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FreeHom.mem_secondOrder

/-- info: 'MinervaOrder.FutureEvidence.FreeHom.secondOrderEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.FreeHom.secondOrderEquiv
