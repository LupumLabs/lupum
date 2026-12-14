import MinervaOrder.FutureEvidenceTagging

/-!
# Dependent handlers and the restrictions of the dependent aggregate

Let `A` be a value diagram over the worlds, `P` a full algebra over the elements
of `A`, and `Q` a full algebra over the worlds. A dependent handler from `P` to
`Q` is a value map `j` from the total diagram of the carrier of `P` to the
carrier of `Q` that carries every local action to the action of `Q` on the
tagged profile:

  `j (a, α_P R) = α_Q (M j (tag R))`.

This is a full algebra map from `P` to the reindexing of `Q` along the display,
written over the total diagram, so no reindexed algebra has to be formed. The
dependent aggregate of `P` is the algebra that represents dependent handlers.

The module proves three restrictions of that left adjoint, for every display,
with tags born at later worlds and with fibers of any size.

* On a free family the aggregate is the free algebra on the total diagram:
  dependent handlers out of `F B` are the value maps out of `Σ A B`, naturally
  in `Q`. A profile of the total diagram holds a tag at the arrow where it is
  born, so the current carrier of this aggregate already holds later tags.
* For an arbitrary family, dependent handlers are the full maps out of
  `F (Σ A (U P))` that equalize the pair `d₀ = F (Σ α_P)` and
  `d₁ = (the free extension of the tagging map)`. The pair has the common
  section `F (Σ η)`. So any coequalizer of this reflexive pair of full algebra
  maps is the aggregate. The statement is about algebra coequalizers. It does
  not say that the quotient map is surjective on carriers.
* Retained-pair sequencing is Kleisli composition with the tagged continuation,
  `pairseq k n = k ⋆ (graph n ≫ λ)`. Sequencing a program with a section of an
  arbitrary family `P` through a dependent handler is one full handler, and on a
  free family it is the handler of the retained pairs.

Boundary: existence of the coequalizer in general is not proved here. The base
category has world arrows only.
-/

namespace MinervaOrder.FutureEvidence

open CategoryTheory FunctorToTypesSlice

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}

/-- The cosieve of a tagged point over a cosieve of its world: the arrows of the elements whose
world arrow is in the cosieve. -/
def Cosieve.over (x : A.Elements) (S : Cosieve x.1) : Cosieve x where
  arrows φ := S.arrows φ.1
  closed g member := S.closed g.1 member

/-- The tagging map commutes with masks. -/
theorem tag_mask {B : A.Elements ⥤ Type u} (x : A.Elements) (R : Behavior B x)
    (S : Cosieve x.1) : tag (R.mask (S.over x)) = (tag R).mask S := by
  apply Behavior.ext_mem
  intro e f w
  rw [mem_tag, Behavior.mem_mask, mem_tag]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [Behavior.mem_mask] at hp
    exact ⟨hp.1, p, hp.2, rfl⟩
  · rintro ⟨inside, p, hp, rfl⟩
    exact ⟨p, (Behavior.mem_mask R (S.over x) _ p).mpr ⟨inside, hp⟩, rfl⟩

/-- A dependent handler: a value map out of the total carrier that carries every local action to
the action of the target on the tagged profile. -/
structure DependentHandler (P : Algebra A.Elements) (Q : Algebra C) where
  j : totalFunctor P.A ⟶ Q.A
  full : ∀ (x : A.Elements) (R : Behavior P.A x),
    j.app x.1 ⟨x.2, P.a.app x R⟩ = Q.a.app x.1 ((tag R).map j)

namespace DependentHandler

variable {P : Algebra A.Elements} {Q Q' : Algebra C}

@[ext]
theorem ext {h h' : DependentHandler P Q} (same : h.j = h'.j) : h = h' := by
  cases h
  cases h'
  cases same
  rfl

/-- Postcomposition with a full algebra map. -/
noncomputable def comp (h : DependentHandler P Q) (m : Q ⟶ Q') : DependentHandler P Q' where
  j := h.j ≫ m.f
  full x R := by
    change m.f.app x.1 (h.j.app x.1 ⟨x.2, P.a.app x R⟩) = _
    rw [h.full, Algebra.hom_action, Behavior.map_map]

/-- A dependent handler preserves binary joins on every fiber. -/
theorem fiber_join (h : DependentHandler P Q) (x : A.Elements) (p q : P.A.obj x) :
    h.j.app x.1 ⟨x.2, AlgebraOrder.join P p q⟩ =
      AlgebraOrder.join Q (h.j.app x.1 ⟨x.2, p⟩) (h.j.app x.1 ⟨x.2, q⟩) := by
  have step := h.full x ((Behavior.pure (B := P.A) p).union (Behavior.pure (B := P.A) q))
  have tagged : tag ((Behavior.pure (B := P.A) p).union (Behavior.pure (B := P.A) q)) =
      (Behavior.pure (B := totalFunctor P.A) (c := x.1) ⟨x.2, p⟩).union
        (Behavior.pure (B := totalFunctor P.A) (c := x.1) ⟨x.2, q⟩) := by
    rw [← tag_pure, ← tag_pure]
    apply Behavior.ext_mem
    intro e f w
    rw [mem_tag, CurrentGenerated.mem_union_iff, mem_tag, mem_tag]
    constructor
    · rintro ⟨r, hr, rfl⟩
      rcases (CurrentGenerated.mem_union_iff _ _ _ r).mp hr with hr | hr
      · exact Or.inl ⟨r, hr, rfl⟩
      · exact Or.inr ⟨r, hr, rfl⟩
    · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
      · exact ⟨r, (CurrentGenerated.mem_union_iff _ _ _ r).mpr (Or.inl hr), rfl⟩
      · exact ⟨r, (CurrentGenerated.mem_union_iff _ _ _ r).mpr (Or.inr hr), rfl⟩
  rw [tagged, Behavior.map_union, Behavior.map_pure, Behavior.map_pure] at step
  exact step

/-- Dependent handlers commute with cuts. The cut of a local element along the futures of its
world is carried to the cut of its image. In particular the image of a local element, cut to
futures that exclude the present, is an element of the current carrier of the target: later
obligations are stored at the current world, for every display. -/
theorem cut (h : DependentHandler P Q) (x : A.Elements) (S : Cosieve x.1) (p : P.A.obj x) :
    h.j.app x.1 ⟨x.2, FutureEvidence.cut P (S.over x) p⟩ =
      FutureEvidence.cut Q S (h.j.app x.1 ⟨x.2, p⟩) := by
  have step := h.full x ((Behavior.pure (B := P.A) p).mask (S.over x))
  rw [tag_mask, tag_pure, Behavior.map_mask, Behavior.map_pure] at step
  exact step

end DependentHandler

section Free

variable {B : A.Elements ⥤ Type u} {Q Q' : Algebra C}

/-- The dependent handler of a value map out of the total diagram: tag, transport, act. -/
noncomputable def DependentHandler.ofValueMap (v : totalFunctor B ⟶ Q.A) :
    DependentHandler (monad.free.obj B) Q where
  j := tagging B ≫ map v ≫ Q.a
  full x Z := by
    change Behavior (diagram B) x at Z
    change Q.a.app x.1 ((tag Z.join).map v) =
      Q.a.app x.1 ((tag Z).map (tagging B ≫ map v ≫ Q.a))
    rw [tag_join, Behavior.join_map, Algebra.action_join, Behavior.map_map]
    have fused := Behavior.map_map (tagging B ≫ map v) Q.a (tag Z)
    rw [Category.assoc] at fused
    exact congrArg (fun T => Q.a.app x.1 T) fused

theorem DependentHandler.ofValueMap_apply (v : totalFunctor B ⟶ Q.A) (x : A.Elements)
    (R : Behavior B x) :
    (DependentHandler.ofValueMap v).j.app x.1 ⟨x.2, R⟩ = Q.a.app x.1 ((tag R).map v) := rfl

/-- The value map of a dependent handler out of a free family: its restriction to the unit
profiles. -/
noncomputable def DependentHandler.toValueMap (h : DependentHandler (monad.free.obj B) Q) :
    totalFunctor B ⟶ Q.A :=
  totalNatTrans (unit B) ≫ h.j

theorem DependentHandler.toValueMap_apply (h : DependentHandler (monad.free.obj B) Q)
    (x : A.Elements) (b : B.obj x) :
    h.toValueMap.app x.1 ⟨x.2, b⟩ = h.j.app x.1 ⟨x.2, Behavior.pure b⟩ := rfl

/-- Free compatibility of the aggregate, for every display: dependent handlers out of a free
family are the value maps out of the total diagram. -/
noncomputable def DependentHandler.freeEquiv :
    DependentHandler (monad.free.obj B) Q ≃ (totalFunctor B ⟶ Q.A) where
  toFun h := h.toValueMap
  invFun v := DependentHandler.ofValueMap v
  left_inv h := by
    apply DependentHandler.ext
    ext c w
    obtain ⟨a, R⟩ := w
    change Behavior B ⟨c, a⟩ at R
    change Q.a.app c ((tag (x := ⟨c, a⟩) R).map h.toValueMap) = h.j.app c ⟨a, R⟩
    have presented : ((monad.free.obj B).a.app ⟨c, a⟩ (R.map (unit B)) : Behavior B ⟨c, a⟩) = R :=
      join_map_unit R
    have step := h.full ⟨c, a⟩ (R.map (unit B))
    have source := congrArg (fun T : Behavior B ⟨c, a⟩ => h.j.app c ⟨a, T⟩) presented
    have mapped : tag (x := ⟨c, a⟩) (R.map (unit B)) =
        (tag (x := ⟨c, a⟩) R).map (totalNatTrans (unit B)) := tag_map (unit B) R
    have fused := Behavior.map_map (totalNatTrans (unit B)) h.j (tag (x := ⟨c, a⟩) R)
    have target := congrArg (fun T => Q.a.app c T)
      (fused.symm.trans (congrArg (fun T => T.map h.j) mapped.symm))
    exact target.trans (step.symm.trans source)
  right_inv v := by
    ext c w
    obtain ⟨a, b⟩ := w
    change Q.a.app c ((tag (x := ⟨c, a⟩) (Behavior.pure b)).map v) = v.app c ⟨a, b⟩
    rw [tag_pure, Behavior.map_pure, Algebra.action_pure]

/-- On a free family the aggregate is the free algebra on the total diagram. -/
noncomputable def aggregateFree :
    (monad.free.obj (totalFunctor B) ⟶ Q) ≃ DependentHandler (monad.free.obj B) Q :=
  (Algebra.homEquiv (totalFunctor B) Q).trans DependentHandler.freeEquiv.symm

/-- The bijection is natural in the target algebra. -/
theorem aggregateFree_naturality (h : monad.free.obj (totalFunctor B) ⟶ Q) (m : Q ⟶ Q') :
    aggregateFree (h ≫ m) = (aggregateFree h).comp m := by
  apply DependentHandler.ext
  ext c w
  obtain ⟨a, R⟩ := w
  change Behavior B ⟨c, a⟩ at R
  change Q'.a.app c ((tag (x := ⟨c, a⟩) R).map (unit (totalFunctor B) ≫ h.f ≫ m.f)) =
    m.f.app c (Q.a.app c ((tag (x := ⟨c, a⟩) R).map (unit (totalFunctor B) ≫ h.f)))
  rw [Algebra.hom_action, Behavior.map_map]
  rfl

end Free

section Presentation

variable (P : Algebra A.Elements) {Q : Algebra C}

/-- The first map of the presenting pair: resolve every local profile by the local action. -/
noncomputable def presentResolve :
    monad.free.obj (totalFunctor (diagram P.A)) ⟶ monad.free.obj (totalFunctor P.A) :=
  monad.free.map (totalNatTrans (F := diagram P.A) (G := P.A) P.a)

/-- The second map of the presenting pair: tag every local profile and multiply. -/
noncomputable def presentTag :
    monad.free.obj (totalFunctor (diagram P.A)) ⟶ monad.free.obj (totalFunctor P.A) :=
  (Algebra.homEquiv (totalFunctor (diagram P.A)) (monad.free.obj (totalFunctor P.A))).symm
    (tagging P.A)

/-- The common section of the presenting pair: insert every element as a unit profile. -/
noncomputable def presentSection :
    monad.free.obj (totalFunctor P.A) ⟶ monad.free.obj (totalFunctor (diagram P.A)) :=
  monad.free.map (totalNatTrans (F := P.A) (G := diagram P.A) (unit P.A))

/-- A full map out of a free algebra is the free extension of its restriction to generators. -/
theorem free_hom_apply {V : C ⥤ Type u} (h : monad.free.obj V ⟶ Q) (c : C) (T : Behavior V c) :
    h.f.app c T = Q.a.app c (T.map (unit V ≫ h.f)) := by
  have same : ((Algebra.homEquiv V Q).symm (Algebra.homEquiv V Q h)).f = h.f := by
    rw [Equiv.symm_apply_apply]
  rw [Algebra.homEquiv_symm_apply, Algebra.homEquiv_apply] at same
  exact (congrArg (fun α => α.app c T) same).symm

/-- Full maps out of a free algebra agree when they agree on generators. -/
theorem free_hom_ext {V : C ⥤ Type u} {h h' : monad.free.obj V ⟶ Q}
    (same : ∀ (c : C) (v : V.obj c), h.f.app c (Behavior.pure v) = h'.f.app c (Behavior.pure v)) :
    h = h' := by
  apply (Algebra.homEquiv V Q).injective
  rw [Algebra.homEquiv_apply, Algebra.homEquiv_apply]
  ext c v
  exact same c v

theorem presentResolve_pure (c : C) (a : A.obj c) (R : Behavior P.A ⟨c, a⟩) :
    (presentResolve P).f.app c (Behavior.pure (B := totalFunctor (diagram P.A)) ⟨a, R⟩) =
      Behavior.pure (B := totalFunctor P.A) ⟨a, P.a.app ⟨c, a⟩ R⟩ :=
  Behavior.map_pure (totalNatTrans (F := diagram P.A) (G := P.A) P.a) _

theorem presentTag_pure (c : C) (a : A.obj c) (R : Behavior P.A ⟨c, a⟩) :
    (presentTag P).f.app c (Behavior.pure (B := totalFunctor (diagram P.A)) ⟨a, R⟩) =
      tag (x := ⟨c, a⟩) R := by
  have shape : (presentTag P).f = map (tagging P.A) ≫ (monad.free.obj (totalFunctor P.A)).a :=
    Algebra.homEquiv_symm_apply _ _ _
  rw [shape]
  change ((Behavior.pure (B := totalFunctor (diagram P.A)) (c := c) ⟨a, R⟩).map
    (tagging P.A)).join = _
  rw [Behavior.map_pure, join_pure]
  rfl

/-- The presenting pair is reflexive: the section splits the resolving map. -/
theorem presentSection_resolve : presentSection P ≫ presentResolve P = 𝟙 _ := by
  apply free_hom_ext
  intro c w
  obtain ⟨a, p⟩ := w
  change (presentResolve P).f.app c ((presentSection P).f.app c (Behavior.pure _)) = _
  have first : (presentSection P).f.app c (Behavior.pure (B := totalFunctor P.A) ⟨a, p⟩) =
      Behavior.pure (B := totalFunctor (diagram P.A)) ⟨a, Behavior.pure p⟩ :=
    Behavior.map_pure (totalNatTrans (F := P.A) (G := diagram P.A) (unit P.A)) _
  rw [first, presentResolve_pure, Algebra.action_pure]
  rfl

/-- The presenting pair is reflexive: the section splits the tagging map. -/
theorem presentSection_tag : presentSection P ≫ presentTag P = 𝟙 _ := by
  apply free_hom_ext
  intro c w
  obtain ⟨a, p⟩ := w
  change (presentTag P).f.app c ((presentSection P).f.app c (Behavior.pure _)) = _
  have first : (presentSection P).f.app c (Behavior.pure (B := totalFunctor P.A) ⟨a, p⟩) =
      Behavior.pure (B := totalFunctor (diagram P.A)) ⟨a, Behavior.pure p⟩ :=
    Behavior.map_pure (totalNatTrans (F := P.A) (G := diagram P.A) (unit P.A)) _
  rw [first, presentTag_pure, tag_pure]
  rfl

/-- A full map out of the free algebra on the total carrier equalizes the presenting pair
exactly when its restriction to generators is a dependent handler. -/
theorem equalizes_iff (h : monad.free.obj (totalFunctor P.A) ⟶ Q) :
    presentResolve P ≫ h = presentTag P ≫ h ↔
      ∀ (x : A.Elements) (R : Behavior P.A x),
        (unit (totalFunctor P.A) ≫ h.f).app x.1 ⟨x.2, P.a.app x R⟩ =
          Q.a.app x.1 ((tag R).map (unit (totalFunctor P.A) ≫ h.f)) := by
  have left : ∀ (c : C) (a : A.obj c) (R : Behavior P.A ⟨c, a⟩),
      (presentResolve P ≫ h).f.app c (Behavior.pure (B := totalFunctor (diagram P.A)) ⟨a, R⟩) =
        (unit (totalFunctor P.A) ≫ h.f).app c ⟨a, P.a.app ⟨c, a⟩ R⟩ := by
    intro c a R
    change h.f.app c ((presentResolve P).f.app c _) = _
    rw [presentResolve_pure]
    rfl
  have right : ∀ (c : C) (a : A.obj c) (R : Behavior P.A ⟨c, a⟩),
      (presentTag P ≫ h).f.app c (Behavior.pure (B := totalFunctor (diagram P.A)) ⟨a, R⟩) =
        Q.a.app c ((tag (x := ⟨c, a⟩) R).map (unit (totalFunctor P.A) ≫ h.f)) := by
    intro c a R
    change h.f.app c ((presentTag P).f.app c _) = _
    rw [presentTag_pure, free_hom_apply]
  constructor
  · intro same x R
    have step := congrArg (fun m : monad.free.obj (totalFunctor (diagram P.A)) ⟶ Q =>
      m.f.app x.1 (Behavior.pure (B := totalFunctor (diagram P.A)) ⟨x.2, R⟩)) same
    exact (left x.1 x.2 R).symm.trans (step.trans (right x.1 x.2 R))
  · intro full
    apply free_hom_ext
    intro c w
    obtain ⟨a, R⟩ := w
    exact (left c a R).trans ((full ⟨c, a⟩ R).trans (right c a R).symm)

/-- The presentation of the aggregate: dependent handlers are the full maps out of the free
algebra on the total carrier that equalize the reflexive presenting pair. Every coequalizer of
the pair in full algebras therefore represents dependent handlers. -/
noncomputable def presentationEquiv :
    {h : monad.free.obj (totalFunctor P.A) ⟶ Q // presentResolve P ≫ h = presentTag P ≫ h} ≃
      DependentHandler P Q where
  toFun h := ⟨unit (totalFunctor P.A) ≫ h.1.f, (equalizes_iff P h.1).mp h.2⟩
  invFun k := ⟨(Algebra.homEquiv (totalFunctor P.A) Q).symm k.j, by
    apply (equalizes_iff P _).mpr
    have same : unit (totalFunctor P.A) ≫ ((Algebra.homEquiv (totalFunctor P.A) Q).symm k.j).f =
        k.j := (Algebra.homEquiv (totalFunctor P.A) Q).apply_symm_apply k.j
    rw [same]
    exact k.full⟩
  left_inv h := by
    apply Subtype.ext
    exact (Algebra.homEquiv (totalFunctor P.A) Q).symm_apply_apply h.1
  right_inv k := by
    apply DependentHandler.ext
    exact (Algebra.homEquiv (totalFunctor P.A) Q).apply_symm_apply k.j

end Presentation

section Sequencing

variable {D : C ⥤ Type u}

/-- The graph of a section of a family: the value map that pairs a tag with the section
there. -/
def graph {B : A.Elements ⥤ Type u} (n : Section B) : A ⟶ totalFunctor B where
  app c := ↾fun a => ⟨a, n.app ⟨c, a⟩ PUnit.unit⟩
  naturality c e f := by
    apply ConcreteCategory.hom_ext
    intro a
    change (⟨A.map f a, n.app ⟨e, A.map f a⟩ PUnit.unit⟩ : Σ b, B.obj ⟨e, b⟩) =
      ⟨A.map f a, B.map (liftArrow ⟨c, a⟩ f) (n.app ⟨c, a⟩ PUnit.unit)⟩
    exact Sigma.ext rfl (heq_of_eq (n.naturality_apply (liftArrow ⟨c, a⟩ f) PUnit.unit))

open Program in
/-- Retained-pair sequencing is Kleisli composition with the tagged continuation. -/
theorem pairseq_eq_star {B : A.Elements ⥤ Type u} (k : Program D A) (n : Continuation B) :
    pairseq k n = k ⋆ (graph n ≫ tagging B) := by
  apply ext_mem
  intro c e x f w
  obtain ⟨a, b⟩ := w
  rw [mem_star]
  constructor
  · intro member
    have parts := (mem_pairseq k n x f a b).mp member
    refine ⟨a, parts.1, ?_⟩
    exact (mem_tag_of (x := ⟨e, a⟩) (n.at' ⟨e, a⟩) (𝟙 e) (A.map_id_apply e a) (𝟙 _) rfl _).mpr
      ⟨b, parts.2, rfl⟩
  · rintro ⟨a', ha', inner⟩
    obtain ⟨p, hp, same⟩ := (mem_tag_of (x := ⟨e, a'⟩) (n.at' ⟨e, a'⟩) (𝟙 e)
      (A.map_id_apply e a') (𝟙 _) rfl _).mp inner
    cases same
    exact (mem_pairseq k n x f a b).mpr ⟨ha', hp⟩

/-- Sequencing a program with a section of an arbitrary family through a dependent handler:
the continuation returns an element of a value-indexed full algebra, and the result is one full
handler over the base. -/
noncomputable def DependentHandler.seq {P : Algebra A.Elements} {Q : Algebra C}
    (h : DependentHandler P Q) (k : Program D A) (n : Section P.A) : D ⟶ Q.A :=
  Program.handle Q (graph n ≫ h.j) k

/-- The beta law: on a pure program the sequence is the handler at the returned tag. -/
theorem DependentHandler.seq_pure {P : Algebra A.Elements} {Q : Algebra C}
    (h : DependentHandler P Q) (p : D ⟶ A) (n : Section P.A) :
    h.seq (Program.pure p) n = p ≫ graph n ≫ h.j :=
  Program.handle_pure Q _ p

/-- Sequencing commutes with every full algebra map of the target. -/
theorem DependentHandler.seq_comp {P : Algebra A.Elements} {Q Q' : Algebra C}
    (h : DependentHandler P Q) (m : Q ⟶ Q') (k : Program D A) (n : Section P.A) :
    (h.comp m).seq k n = h.seq k n ≫ m.f :=
  (Program.handle_hom m (graph n ≫ h.j) k).symm

/-- On a free family, sequencing through the dependent handler of a value map is the handler
of the retained pairs. The algebraic aggregate and the returned dependent pair agree where
both exist, and only the pair returns the tag. -/
theorem DependentHandler.seq_ofValueMap {B : A.Elements ⥤ Type u} {Q : Algebra C}
    (v : totalFunctor B ⟶ Q.A) (k : Program D A) (n : Continuation B) :
    (DependentHandler.ofValueMap v).seq k n = Program.handle Q v (Program.pairseq k n) := by
  rw [pairseq_eq_star, Program.handle_star]
  rfl

end Sequencing

end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.Cosieve.over' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Cosieve.over

/-- info: 'MinervaOrder.FutureEvidence.tag_mask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.tag_mask

/-- info: 'MinervaOrder.FutureEvidence.DependentHandler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentHandler

/-- info: 'MinervaOrder.FutureEvidence.DependentHandler.ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentHandler.ext

/-- info: 'MinervaOrder.FutureEvidence.DependentHandler.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentHandler.comp

/-- info: 'MinervaOrder.FutureEvidence.DependentHandler.fiber_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentHandler.fiber_join

/-- info: 'MinervaOrder.FutureEvidence.DependentHandler.cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentHandler.cut

/-- info: 'MinervaOrder.FutureEvidence.DependentHandler.ofValueMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentHandler.ofValueMap

/-- info: 'MinervaOrder.FutureEvidence.DependentHandler.ofValueMap_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentHandler.ofValueMap_apply

/-- info: 'MinervaOrder.FutureEvidence.DependentHandler.toValueMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentHandler.toValueMap

/-- info: 'MinervaOrder.FutureEvidence.DependentHandler.toValueMap_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentHandler.toValueMap_apply

/-- info: 'MinervaOrder.FutureEvidence.DependentHandler.freeEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentHandler.freeEquiv

/-- info: 'MinervaOrder.FutureEvidence.aggregateFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.aggregateFree

/-- info: 'MinervaOrder.FutureEvidence.aggregateFree_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.aggregateFree_naturality

/-- info: 'MinervaOrder.FutureEvidence.presentResolve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.presentResolve

/-- info: 'MinervaOrder.FutureEvidence.presentTag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.presentTag

/-- info: 'MinervaOrder.FutureEvidence.presentSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.presentSection

/-- info: 'MinervaOrder.FutureEvidence.free_hom_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.free_hom_apply

/-- info: 'MinervaOrder.FutureEvidence.free_hom_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.free_hom_ext

/-- info: 'MinervaOrder.FutureEvidence.presentResolve_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.presentResolve_pure

/-- info: 'MinervaOrder.FutureEvidence.presentTag_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.presentTag_pure

/-- info: 'MinervaOrder.FutureEvidence.presentSection_resolve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.presentSection_resolve

/-- info: 'MinervaOrder.FutureEvidence.presentSection_tag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.presentSection_tag

/-- info: 'MinervaOrder.FutureEvidence.equalizes_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.equalizes_iff

/-- info: 'MinervaOrder.FutureEvidence.presentationEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.presentationEquiv

/-- info: 'MinervaOrder.FutureEvidence.graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.graph

/-- info: 'MinervaOrder.FutureEvidence.pairseq_eq_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.pairseq_eq_star

/-- info: 'MinervaOrder.FutureEvidence.DependentHandler.seq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentHandler.seq

/-- info: 'MinervaOrder.FutureEvidence.DependentHandler.seq_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentHandler.seq_pure

/-- info: 'MinervaOrder.FutureEvidence.DependentHandler.seq_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentHandler.seq_comp

/-- info: 'MinervaOrder.FutureEvidence.DependentHandler.seq_ofValueMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentHandler.seq_ofValueMap
