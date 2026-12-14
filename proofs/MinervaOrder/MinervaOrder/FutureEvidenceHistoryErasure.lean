import MinervaOrder.FutureEvidenceTransparentCore

/-!
# Selective history erasure: exact overlap, the counit criterion, handler factorization

The canonical construction on the aggregate of a pulled-back family is in
`Minerva.Affect.HistoryInsertion.Canonical`. This module isolates the facts the
erasure theorems use, as the structure `HistoryInsertion`, and derives those
theorems from that structure alone. The structure holds the fold, the local
insertions with their world law and their fullness along the trajectory of a
history, the trajectory filters with the overlap equation `r_h ι_h' = d_{h,h'}`, the common
part `ι_h d_{h,h'} = ι_h' d_{h,h'}`, and joint epimorphy of the insertions. No
surjectivity of a presentation map is assumed.

From the structure alone:

* the exact cross-history order, `ι_h x ≤ ι_h' y` exactly when `x ≤ d_{h,h'} y`;
* the exact collision criterion, `ι_h x = ι_h' y` exactly when `x = y` and the
  merging cut fixes `x`, so every insertion is an order embedding;
* a full handler that factors through the fold has branch interpretations that
  agree, and the fold is an invariant handler.

From the structure together with a history at every world, which is
surjectivity of the erasure:

* a full handler with branch interpretations that agree factors through the
  fold, and the factor is unique;
* the fold is an isomorphism exactly when the family is transparent.

The second hypothesis is necessary. With the empty history diagram, the zero
algebra satisfies the structure over a nonzero family: transparency is vacuous,
the fold is not an isomorphism, and a factor is not unique. A cover that misses
an endpoint has a coverage problem that this criterion does not classify.

The three levels of certificate stay separate. A handler can be invariant on a
family that is not transparent: one algebraic observation is licensed, and
invertible transport of the family is not.

The structure is inhabited at both extremes. A transparent family with a
history at every world is its own aggregate. At a late world, the constant
history diagram with two values has the constant algebra at the product as its
aggregate. The two insertions meet only at the bottom, the fold is the join, the
fold is not injective for a nonzero semilattice, and the fold itself is an
invariant handler.

The fields `filt_ins` and `common` are interface assumptions here.
`Minerva.Affect.HistoryInsertion.ofAggregate` derives them from any
aggregate of the pulled-back family using the full trajectory detector and cut
preservation. Its `canonical` construction applies this to the canonical
aggregate for arbitrary history diagrams, without a history at every world.

Boundary: the structure is an interface, distinct from the universal property
of the aggregate. The canonical construction supplies the interface; the erasure
criteria above separately require coverage where stated. The base category has
world arrows only.
-/

namespace MinervaOrder.FutureEvidence

open CategoryTheory

universe u

variable {C : Type u} [Category.{u} C]

open Classical in
/-- The inserted profile along the trajectory of a history: every entry is inserted at the
transported history. -/
noncomputable def insertProfile {X G : Algebra C} {H : C ⥤ Type u}
    (ins : ∀ {c : C}, H.obj c → X.A.obj c → G.A.obj c)
    (ins_map : ∀ {c d : C} (f : c ⟶ d) (h : H.obj c) (x : X.A.obj c),
      G.A.map f (ins h x) = ins (H.map f h) (X.A.map f x))
    {c : C} (h : H.obj c) (R : Behavior X.A c) : Behavior G.A c where
  app {d} f := (R.app f).image (ins (H.map f h))
  transport := by
    intro d e f g y member
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp member
    refine Finset.mem_image.mpr ⟨X.A.map g x, R.transport f g hx, ?_⟩
    rw [ins_map, H.map_comp_apply]

/-- The facts about the aggregate of a family along a history erasure that the erasure
theorems use. -/
structure HistoryInsertion (X : Algebra C) (H : C ⥤ Type u) (G : Algebra C) where
  fold : G ⟶ X
  ins : ∀ {c : C}, H.obj c → X.A.obj c → G.A.obj c
  filt : ∀ {c : C}, H.obj c → G.A.obj c → X.A.obj c
  ins_map : ∀ {c d : C} (f : c ⟶ d) (h : H.obj c) (x : X.A.obj c),
    G.A.map f (ins h x) = ins (H.map f h) (X.A.map f x)
  ins_action : ∀ {c : C} (h : H.obj c) (R : Behavior X.A c),
    ins h (X.a.app c R) = G.a.app c (insertProfile ins ins_map h R)
  ins_mono : ∀ {c : C} (h : H.obj c) {x y : X.A.obj c},
    AlgebraOrder.Le X x y → AlgebraOrder.Le G (ins h x) (ins h y)
  filt_mono : ∀ {c : C} (h : H.obj c) {u v : G.A.obj c},
    AlgebraOrder.Le G u v → AlgebraOrder.Le X (filt h u) (filt h v)
  fold_ins : ∀ {c : C} (h : H.obj c) (x : X.A.obj c), fold.f.app c (ins h x) = x
  filt_ins : ∀ {c : C} (h h' : H.obj c) (x : X.A.obj c),
    filt h (ins h' x) = mergeCut X H h h' x
  common : ∀ {c : C} (h h' : H.obj c) (y : X.A.obj c),
    ins h (mergeCut X H h h' y) = ins h' (mergeCut X H h h' y)
  joint : ∀ {Q : Algebra C} (a b : G ⟶ Q),
    (∀ (c : C) (h : H.obj c) (x : X.A.obj c), a.f.app c (ins h x) = b.f.app c (ins h x)) → a = b

namespace HistoryInsertion

variable {X G : Algebra C} {H : C ⥤ Type u} (I : HistoryInsertion X H G)

theorem mem_insertProfile {c d : C} (h : H.obj c) (R : Behavior X.A c) (f : c ⟶ d)
    (y : G.A.obj d) :
    y ∈ (insertProfile I.ins I.ins_map h R).app f ↔ ∃ x ∈ R.app f, I.ins (H.map f h) x = y := by
  classical
  exact Finset.mem_image

/-- The filter of a history retracts its own insertion. -/
theorem filt_ins_self {c : C} (h : H.obj c) (x : X.A.obj c) : I.filt h (I.ins h x) = x := by
  rw [I.filt_ins, MergeCut.self]

/-- Exact cross-history order. -/
theorem ins_le_iff {c : C} (h h' : H.obj c) (x y : X.A.obj c) :
    AlgebraOrder.Le G (I.ins h x) (I.ins h' y) ↔ AlgebraOrder.Le X x (mergeCut X H h h' y) := by
  constructor
  · intro below
    have step := I.filt_mono h below
    rwa [I.filt_ins_self, I.filt_ins] at step
  · intro below
    have first := I.ins_mono h below
    rw [I.common] at first
    exact AlgebraOrder.Le.trans first (I.ins_mono h' (Cut.le_self X _ y))

/-- Every insertion is an order embedding. -/
theorem ins_le_ins_iff {c : C} (h : H.obj c) (x y : X.A.obj c) :
    AlgebraOrder.Le G (I.ins h x) (I.ins h y) ↔ AlgebraOrder.Le X x y := by
  rw [I.ins_le_iff, MergeCut.self]

theorem ins_injective {c : C} (h : H.obj c) : Function.Injective (I.ins (c := c) h) := by
  intro x y same
  have recovered := congrArg (I.filt h) same
  rwa [I.filt_ins_self, I.filt_ins_self] at recovered

/-- The exact collision criterion: two insertions agree exactly on one element that the merging
cut fixes. -/
theorem ins_eq_iff {c : C} (h h' : H.obj c) (x y : X.A.obj c) :
    I.ins h x = I.ins h' y ↔ x = y ∧ mergeCut X H h h' x = x := by
  constructor
  · intro same
    have folded := congrArg (fun u => I.fold.f.app c u) same
    change I.fold.f.app c (I.ins h x) = I.fold.f.app c (I.ins h' y) at folded
    rw [I.fold_ins, I.fold_ins] at folded
    subst folded
    refine ⟨rfl, ?_⟩
    have below : AlgebraOrder.Le G (I.ins h x) (I.ins h' x) := by
      rw [same]
      exact AlgebraOrder.Le.refl G _
    exact AlgebraOrder.Le.antisymm (Cut.le_self X _ x) ((I.ins_le_iff h h' x x).mp below)
  · rintro ⟨rfl, fixed⟩
    have step := I.common h h' x
    rwa [fixed] at step

/-- The shared part of two insertions is the fixed set of the merging cut. With separated
histories the insertions meet only at the bottom. -/
theorem ins_eq_bottom_of_separated {c : C} {h h' : H.obj c} (separated : Separated H h h')
    (x y : X.A.obj c) (same : I.ins h x = I.ins h' y) : x = Algebra.bottom X c := by
  have fixed := ((I.ins_eq_iff h h' x y).mp same).2
  rw [MergeCut.of_separated X H separated] at fixed
  exact fixed.symm

/-- All insertions of one element agree exactly when the family is transparent. -/
theorem ins_agree_iff :
    (∀ (c : C) (h h' : H.obj c) (x : X.A.obj c), I.ins h x = I.ins h' x) ↔ Transparent X H := by
  constructor
  · intro agree c h h' x
    exact ((I.ins_eq_iff h h' x x).mp (agree c h h' x)).2
  · intro transparent c h h' x
    exact (I.ins_eq_iff h h' x x).mpr ⟨rfl, transparent c h h' x⟩

/-- The branch interpretations of a full handler agree. -/
def Invariant {Q : Algebra C} (a : G ⟶ Q) : Prop :=
  ∀ (c : C) (h h' : H.obj c) (x : X.A.obj c), a.f.app c (I.ins h x) = a.f.app c (I.ins h' x)

/-- The fold is an invariant handler on every family. One algebraic observation can ignore the
history although the family is not transparent. -/
theorem invariant_fold : I.Invariant I.fold := by
  intro c h h' x
  rw [I.fold_ins, I.fold_ins]

/-- Full postcomposition preserves invariance. -/
theorem Invariant.comp {Q Q' : Algebra C} {a : G ⟶ Q} (invariant : I.Invariant a) (m : Q ⟶ Q') :
    I.Invariant (a ≫ m) := by
  intro c h h' x
  change m.f.app c (a.f.app c _) = m.f.app c (a.f.app c _)
  rw [invariant c h h' x]

variable [inhabited : ∀ c : C, Nonempty (H.obj c)]

/-- The carrier map of the factor: the common value of the branch interpretations. -/
noncomputable def factorCarrier {Q : Algebra C} (a : G ⟶ Q) (invariant : I.Invariant a) :
    X.A ⟶ Q.A where
  app c := ↾fun x => a.f.app c (I.ins (Classical.choice (inhabited c)) x)
  naturality c d f := by
    ext x
    have natural := a.f.naturality_apply f (I.ins (Classical.choice (inhabited c)) x)
    change a.f.app d (G.A.map f (I.ins _ x)) = Q.A.map f (a.f.app c (I.ins _ x)) at natural
    rw [I.ins_map] at natural
    exact (invariant d _ _ _).trans natural

theorem factorCarrier_apply {Q : Algebra C} (a : G ⟶ Q) (invariant : I.Invariant a) {c : C}
    (h : H.obj c) (x : X.A.obj c) :
    (I.factorCarrier a invariant).app c x = a.f.app c (I.ins h x) :=
  invariant c _ h x

/-- The factor of an invariant handler through the fold. Fullness follows one history along
its whole trajectory. -/
noncomputable def factor {Q : Algebra C} (a : G ⟶ Q) (invariant : I.Invariant a) : X ⟶ Q where
  f := I.factorCarrier a invariant
  h := by
    ext c R
    change Behavior X.A c at R
    change Q.a.app c (R.map (I.factorCarrier a invariant)) =
      a.f.app c (I.ins (Classical.choice (inhabited c)) (X.a.app c R))
    rw [I.ins_action, Algebra.hom_action]
    congr 1
    apply Behavior.ext_mem
    intro d f y
    rw [Behavior.mem_map, Behavior.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨I.ins (H.map f (Classical.choice (inhabited c))) x,
        (I.mem_insertProfile _ R f _).mpr ⟨x, hx, rfl⟩,
        (I.factorCarrier_apply a invariant _ x).symm⟩
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨x, hx, rfl⟩ := (I.mem_insertProfile _ R f u).mp hu
      exact ⟨x, hx, I.factorCarrier_apply a invariant _ x⟩

/-- The handler is the fold followed by its factor. -/
theorem fold_factor {Q : Algebra C} (a : G ⟶ Q) (invariant : I.Invariant a) :
    I.fold ≫ I.factor a invariant = a := by
  apply I.joint
  intro c h x
  change (I.factorCarrier a invariant).app c (I.fold.f.app c (I.ins h x)) = _
  rw [I.fold_ins, I.factorCarrier_apply a invariant h]

/-- A factor through the fold is unique: the fold is surjective at every world. -/
theorem factor_unique {Q : Algebra C} {g g' : X ⟶ Q} (same : I.fold ≫ g = I.fold ≫ g') :
    g = g' := by
  apply Monad.Algebra.Hom.ext
  ext c x
  have step := congrArg (fun m : G ⟶ Q => m.f.app c (I.ins (Classical.choice (inhabited c)) x))
    same
  change g.f.app c (I.fold.f.app c _) = g'.f.app c (I.fold.f.app c _) at step
  rwa [I.fold_ins] at step

/-- Exact factorization of a chosen handler: a full handler factors through the fold exactly
when its branch interpretations agree. -/
theorem factors_iff {Q : Algebra C} (a : G ⟶ Q) :
    (∃ g : X ⟶ Q, I.fold ≫ g = a) ↔ I.Invariant a := by
  constructor
  · rintro ⟨g, rfl⟩ c h h' x
    change g.f.app c (I.fold.f.app c _) = g.f.app c (I.fold.f.app c _)
    rw [I.fold_ins, I.fold_ins]
  · intro invariant
    exact ⟨I.factor a invariant, I.fold_factor a invariant⟩

omit inhabited in
/-- Every full handler is invariant on a transparent family. -/
theorem invariant_of_transparent (transparent : Transparent X H) {Q : Algebra C} (a : G ⟶ Q) :
    I.Invariant a := by
  intro c h h' x
  rw [(I.ins_agree_iff.mpr transparent) c h h' x]

/-- The fold of a transparent family is an isomorphism. The inverse is the factor of the
identity handler; joint epimorphy of the insertions closes the second triangle, and no
surjectivity of a presentation is used. -/
noncomputable def foldIso (transparent : Transparent X H) : G ≅ X where
  hom := I.fold
  inv := I.factor (𝟙 G) (I.invariant_of_transparent transparent (𝟙 G))
  hom_inv_id := I.fold_factor (𝟙 G) _
  inv_hom_id := by
    apply I.factor_unique
    rw [← Category.assoc, I.fold_factor, Category.id_comp, Category.comp_id]

/-- The exact family-specific erasure criterion: the fold is injective at every world exactly
when the family is transparent. -/
theorem fold_injective_iff :
    (∀ c : C, Function.Injective (I.fold.f.app c)) ↔ Transparent X H := by
  constructor
  · intro injective
    apply I.ins_agree_iff.mp
    intro c h h' x
    apply injective c
    rw [I.fold_ins, I.fold_ins]
  · intro transparent c u v same
    have left := congrArg (fun m : G ⟶ G => m.f.app c u) (I.foldIso transparent).hom_inv_id
    have right := congrArg (fun m : G ⟶ G => m.f.app c v) (I.foldIso transparent).hom_inv_id
    change (I.foldIso transparent).inv.f.app c (I.fold.f.app c u) = u at left
    change (I.foldIso transparent).inv.f.app c (I.fold.f.app c v) = v at right
    rw [← left, ← right, same]

end HistoryInsertion

/-- A transparent family with a history at every world is its own aggregate. -/
noncomputable def HistoryInsertion.ofTransparent {X : Algebra C} {H : C ⥤ Type u}
    [inhabited : ∀ c : C, Nonempty (H.obj c)] (transparent : Transparent X H) : HistoryInsertion X H X where
  fold := 𝟙 X
  ins _ x := x
  filt _ x := x
  ins_map _ _ _ := rfl
  ins_action h R := by
    congr 1
    apply Behavior.ext_mem
    intro d f y
    classical
    change y ∈ R.app f ↔ y ∈ (R.app f).image (fun x => x)
    rw [Finset.image_id']
  ins_mono := @fun _ _ _ _ below => below
  filt_mono := @fun _ _ _ _ below => below
  fold_ins _ _ := rfl
  filt_ins h h' x := (transparent _ h h' x).symm
  common _ _ _ := rfl
  joint a b same := by
    apply Monad.Algebra.Hom.ext
    ext c x
    exact same c (Classical.choice (inhabited c)) x

namespace LateWorld

variable {d : C} (W : LateWorld d) (S : Type u) [SemilatticeSup S] [OrderBot S]

/-- The constant history diagram with two values: a duplicated constant tag. -/
abbrev twoTags (C : Type u) [Category.{u} C] : C ⥤ Type u :=
  (Functor.const C).obj (ULift.{u} Bool)

instance twoTags_nonempty (c : C) : Nonempty ((twoTags C).obj c) := ⟨⟨true⟩⟩

theorem twoTags_separated {c : C} {h h' : (twoTags C).obj c} (distinct : h ≠ h') :
    Separated (twoTags C) h h' :=
  fun _ _ => distinct

/-- The insertion of a tag: the element at the coordinate of the tag. -/
def tagInsert : ULift.{u} Bool → S → S × S
  | ⟨true⟩, s => (s, ⊥)
  | ⟨false⟩, s => (⊥, s)

/-- The filter of a tag: the coordinate of the tag. -/
def tagFilter : ULift.{u} Bool → S × S → S
  | ⟨true⟩, u => u.1
  | ⟨false⟩, u => u.2

variable {S}

theorem tagInsert_bot (h : ULift.{u} Bool) : tagInsert S h ⊥ = ⊥ := by
  obtain ⟨_ | _⟩ := h <;> rfl

theorem tagInsert_sup (h : ULift.{u} Bool) (s t : S) :
    tagInsert S h (s ⊔ t) = tagInsert S h s ⊔ tagInsert S h t := by
  obtain ⟨_ | _⟩ := h
  · exact Prod.ext (sup_idem ⊥).symm rfl
  · exact Prod.ext rfl (sup_idem ⊥).symm

theorem tagInsert_mono (h : ULift.{u} Bool) {s t : S} (below : s ≤ t) :
    tagInsert S h s ≤ tagInsert S h t := by
  obtain ⟨_ | _⟩ := h
  · exact Prod.mk_le_mk.mpr ⟨le_refl _, below⟩
  · exact Prod.mk_le_mk.mpr ⟨below, le_refl _⟩

omit [OrderBot S] in
theorem tagFilter_mono (h : ULift.{u} Bool) {u v : S × S} (below : u ≤ v) :
    tagFilter S h u ≤ tagFilter S h v := by
  obtain ⟨_ | _⟩ := h
  · exact (Prod.le_def.mp below).2
  · exact (Prod.le_def.mp below).1

theorem tagFilter_insert (h h' : ULift.{u} Bool) (s : S) :
    tagFilter S h (tagInsert S h' s) = if h = h' then s else ⊥ := by
  obtain ⟨_ | _⟩ := h <;> obtain ⟨_ | _⟩ := h' <;> simp [tagFilter, tagInsert]

theorem tagInsert_join (u : S × S) : tagInsert S ⟨true⟩ u.1 ⊔ tagInsert S ⟨false⟩ u.2 = u :=
  Prod.ext (sup_bot_eq u.1) (bot_sup_eq u.2)

theorem tags_distinct : (⟨true⟩ : ULift.{u} Bool) ≠ ⟨false⟩ := fun same =>
  Bool.noConfusion (congrArg ULift.down same)

variable (S)

/-- The join of the two coordinates, as a semilattice map into the constant algebra. -/
noncomputable def joinHom : LateHom (S × S) (W.aggregate S) d where
  toFun u := (u.1 ⊔ u.2 : S)
  map_bot := by
    rw [W.aggregate_bottom S d]
    exact sup_idem (⊥ : S)
  map_sup u v := by
    rw [W.aggregate_join S]
    exact sup_sup_sup_comm u.1 v.1 u.2 v.2

/-- The fold of the two-tag aggregate: the join of the two coordinates at every world. -/
noncomputable def twoTagFold : W.aggregate (S × S) ⟶ W.aggregate S := W.extend (W.joinHom S)

theorem twoTagFold_apply (c : C) (u : S × S) :
    (W.twoTagFold S).f.app c u = (u.1 ⊔ u.2 : S) :=
  W.aggregate_late S c (u.1 ⊔ u.2)

/-- The aggregate of the constant algebra along the erasure of a duplicated constant tag is the
constant algebra at the product. The two insertions are the two coordinates, the filters are
the projections, and the fold is the join. -/
noncomputable def twoTagInsertion :
    HistoryInsertion (W.aggregate S) (twoTags C) (W.aggregate (S × S)) where
  fold := W.twoTagFold S
  ins h s := tagInsert S h s
  filt h u := tagFilter S h u
  ins_map _ _ _ := rfl
  ins_action := by
    intro c h R
    have key : ∀ (inst : DecidableEq (S × S)) (F : Finset S),
        tagInsert S h (Finset.sup (α := S) F (fun s => s)) =
          Finset.sup (α := S × S) (@Finset.image _ _ inst (tagInsert S h) F) (fun u => u) := by
      intro inst F
      rw [Finset.sup_image]
      exact Finset.apply_sup_eq_sup_comp (tagInsert S h) (tagInsert_sup h) (tagInsert_bot h)
    exact key _ _
  ins_mono := by
    intro c h x y below
    exact (W.aggregate_le_iff (S × S) _ _).mpr
      (tagInsert_mono h ((W.aggregate_le_iff S x y).mp below))
  filt_mono := by
    intro c h u v below
    exact (W.aggregate_le_iff S _ _).mpr
      (tagFilter_mono h ((W.aggregate_le_iff (S × S) u v).mp below))
  fold_ins := by
    intro c h x
    change S at x
    rw [twoTagFold_apply]
    obtain ⟨_ | _⟩ := h
    · exact bot_sup_eq x
    · exact sup_bot_eq x
  filt_ins := by
    intro c h h' x
    change ULift.{u} Bool at h h'
    change tagFilter S h (tagInsert S h' x) = _
    rw [tagFilter_insert]
    by_cases same : h = h'
    · rw [if_pos same, same, MergeCut.self]
    · rw [if_neg same, MergeCut.of_separated _ _ (twoTags_separated same), W.aggregate_bottom S c]
  common := by
    intro c h h' y
    by_cases same : h = h'
    · rw [same]
    · rw [MergeCut.of_separated _ _ (twoTags_separated same), W.aggregate_bottom S c]
      exact (tagInsert_bot h).trans (tagInsert_bot h').symm
  joint := by
    intro Q a b same
    apply Monad.Algebra.Hom.ext
    ext c u
    change S × S at u
    have split : AlgebraOrder.join (W.aggregate (S × S)) (c := c) (tagInsert S ⟨true⟩ u.1)
        (tagInsert S ⟨false⟩ u.2) = u :=
      (W.aggregate_join (S × S) _ _).trans (tagInsert_join u)
    have left := AlgebraOrder.hom_join a c (tagInsert S ⟨true⟩ u.1) (tagInsert S ⟨false⟩ u.2)
    have right := AlgebraOrder.hom_join b c (tagInsert S ⟨true⟩ u.1) (tagInsert S ⟨false⟩ u.2)
    rw [split] at left right
    rw [same c ⟨true⟩ u.1, same c ⟨false⟩ u.2] at left
    exact left.trans right.symm

include W in
/-- The two insertions of a duplicated tag meet only at the bottom. -/
theorem twoTag_ins_eq (c : C) (s t : S)
    (same : tagInsert S ⟨true⟩ s = tagInsert S ⟨false⟩ t) : s = ⊥ := by
  have step := (W.twoTagInsertion S).ins_eq_bottom_of_separated (c := c)
    (twoTags_separated (h := ⟨true⟩) (h' := ⟨false⟩) tags_distinct) s t same
  rwa [W.aggregate_bottom S c] at step

/-- The constant algebra at a nonzero semilattice is not transparent for the duplicated tag,
and the fold of its aggregate is not injective. The fold is nevertheless an invariant handler:
the observation is licensed and the transport of the family is not. -/
theorem twoTag_not_transparent {s : S} (nonzero : s ≠ ⊥) :
    ¬ Transparent (W.aggregate S) (twoTags C) := by
  intro transparent
  have zero := transparent.eq_bottom_of_constant (t := (⟨true⟩ : ULift.{u} Bool))
    (t' := ⟨false⟩) tags_distinct d s
  rw [W.aggregate_bottom S d] at zero
  exact nonzero zero

theorem twoTag_fold_not_injective {s : S} (nonzero : s ≠ ⊥) :
    ¬ ∀ c : C, Function.Injective ((W.twoTagFold S).f.app c) := fun injective =>
  W.twoTag_not_transparent S nonzero ((W.twoTagInsertion S).fold_injective_iff.mp injective)

theorem twoTag_fold_invariant : (W.twoTagInsertion S).Invariant (W.twoTagFold S) :=
  (W.twoTagInsertion S).invariant_fold

end LateWorld

end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.insertProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.insertProfile

/-- info: 'MinervaOrder.FutureEvidence.HistoryInsertion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.HistoryInsertion

/-- info: 'MinervaOrder.FutureEvidence.HistoryInsertion.mem_insertProfile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.HistoryInsertion.mem_insertProfile

/-- info: 'MinervaOrder.FutureEvidence.HistoryInsertion.filt_ins_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.HistoryInsertion.filt_ins_self

/-- info: 'MinervaOrder.FutureEvidence.HistoryInsertion.ins_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.HistoryInsertion.ins_le_iff

/-- info: 'MinervaOrder.FutureEvidence.HistoryInsertion.ins_le_ins_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.HistoryInsertion.ins_le_ins_iff

/-- info: 'MinervaOrder.FutureEvidence.HistoryInsertion.ins_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.HistoryInsertion.ins_injective

/-- info: 'MinervaOrder.FutureEvidence.HistoryInsertion.ins_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.HistoryInsertion.ins_eq_iff

/-- info: 'MinervaOrder.FutureEvidence.HistoryInsertion.ins_eq_bottom_of_separated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.HistoryInsertion.ins_eq_bottom_of_separated

/-- info: 'MinervaOrder.FutureEvidence.HistoryInsertion.ins_agree_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.HistoryInsertion.ins_agree_iff

/-- info: 'MinervaOrder.FutureEvidence.HistoryInsertion.Invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.HistoryInsertion.Invariant

/-- info: 'MinervaOrder.FutureEvidence.HistoryInsertion.invariant_fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.HistoryInsertion.invariant_fold

/-- info: 'MinervaOrder.FutureEvidence.HistoryInsertion.Invariant.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.HistoryInsertion.Invariant.comp

/-- info: 'MinervaOrder.FutureEvidence.HistoryInsertion.factorCarrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.HistoryInsertion.factorCarrier

/-- info: 'MinervaOrder.FutureEvidence.HistoryInsertion.factorCarrier_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.HistoryInsertion.factorCarrier_apply

/-- info: 'MinervaOrder.FutureEvidence.HistoryInsertion.factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.HistoryInsertion.factor

/-- info: 'MinervaOrder.FutureEvidence.HistoryInsertion.fold_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.HistoryInsertion.fold_factor

/-- info: 'MinervaOrder.FutureEvidence.HistoryInsertion.factor_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.HistoryInsertion.factor_unique

/-- info: 'MinervaOrder.FutureEvidence.HistoryInsertion.factors_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.HistoryInsertion.factors_iff

/-- info: 'MinervaOrder.FutureEvidence.HistoryInsertion.invariant_of_transparent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.HistoryInsertion.invariant_of_transparent

/-- info: 'MinervaOrder.FutureEvidence.HistoryInsertion.foldIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.HistoryInsertion.foldIso

/-- info: 'MinervaOrder.FutureEvidence.HistoryInsertion.fold_injective_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.HistoryInsertion.fold_injective_iff

/-- info: 'MinervaOrder.FutureEvidence.HistoryInsertion.ofTransparent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.HistoryInsertion.ofTransparent

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.twoTags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.twoTags

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.twoTags_separated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.twoTags_separated

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.tagInsert' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.tagInsert

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.tagFilter' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.tagFilter

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.tagInsert_bot' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.tagInsert_bot

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.tagInsert_sup' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.tagInsert_sup

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.tagInsert_mono' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.tagInsert_mono

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.tagFilter_mono' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.tagFilter_mono

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.tagFilter_insert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.tagFilter_insert

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.tagInsert_join' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.tagInsert_join

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.tags_distinct' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.tags_distinct

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.joinHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.joinHom

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.twoTagFold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.twoTagFold

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.twoTagFold_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.twoTagFold_apply

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.twoTagInsertion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.twoTagInsertion

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.twoTag_ins_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.twoTag_ins_eq

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.twoTag_not_transparent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.twoTag_not_transparent

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.twoTag_fold_not_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.twoTag_fold_not_injective

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.twoTag_fold_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.twoTag_fold_invariant
