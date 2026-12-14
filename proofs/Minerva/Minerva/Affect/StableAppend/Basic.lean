import MinervaOrder.FutureEvidenceNegativeFamily

/-! Dependent negative append from a restriction-preserving constant descriptor. -/

namespace Minerva.Affect.StableAppend

open CategoryTheory MinervaOrder FunctorToTypesSlice RestrictedEvidence
open FutureEvidence Refinement

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}
  {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u}
  {N : NegativeTail Θ} {D : Type u}

/-- A readout preserving both world maps and negative profile restriction. -/
abbrev Descriptor (N : NegativeTail Θ) (D : Type u) :=
  NegativeMap N (NegativeTail.constant ((Functor.const C).obj D))

/-- Read the descriptor of this actual parent. -/
def read (d : Descriptor N D) (x : (FutureEvidence.diagram A).Elements)
    (t : Θ.obj x) : D :=
  d.map.app x t

theorem read_world (d : Descriptor N D)
    {x y : (FutureEvidence.diagram A).Elements} (f : x ⟶ y) (t : Θ.obj x) :
    read d y (Θ.map f t) = read d x t :=
  d.map.naturality_apply f t

theorem read_total (d : Descriptor N D)
    {x y : (totalFunctor Θ).Elements} (f : x ⟶ y) :
    read d ⟨x.1, x.2.1⟩ x.2.2 = read d ⟨y.1, y.2.1⟩ y.2.2 :=
  ((CategoryOfElements.map d.map).map ((unflattenElements Θ).map f)).property

theorem read_restrict (d : Descriptor N D) (x : (Refinement.diagram A).Elements)
    (t : Θ.obj ⟨x.1, x.2.upper⟩) :
    read d ⟨x.1, x.2.upper⟩ t =
      read d ⟨x.1, x.2.lower⟩ (N.restriction.app x t) :=
  congrArg (fun h => h.app x t) d.preserves

private def descriptorFamily (V : D → Type u) :
    (CategoryOfElements.π (FutureEvidence.diagram A) ⋙ (Functor.const C).obj D).Elements ⥤
      Type u where
  obj x := V x.2
  map f := ↾fun v => cast (congrArg V f.property) v
  map_id x := by
    apply ConcreteCategory.hom_ext
    intro v
    change cast (congrArg V (rfl : x.2 = x.2)) v = v
    rfl
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro v
    change cast _ v = cast _ (cast _ v)
    exact eq_of_heq ((cast_heq _ _).trans
      (((cast_heq _ _).trans (cast_heq _ _)).symm))

/-- Form the child over the descriptor of the retained parent. -/
def family (d : Descriptor N D) (V : D → Type u) :
    (totalFunctor Θ).Elements ⥤ Type u :=
  unflattenElements Θ ⋙ CategoryOfElements.map d.map ⋙ descriptorFamily V

theorem family_obj (d : Descriptor N D) (V : D → Type u)
    (x : (totalFunctor Θ).Elements) :
    (family d V).obj x = V (read d ⟨x.1, x.2.1⟩ x.2.2) := rfl

theorem family_map (d : Descriptor N D) (V : D → Type u)
    {x y : (totalFunctor Θ).Elements} (f : x ⟶ y) (v : (family d V).obj x) :
    (family d V).map f v = cast (congrArg V (read_total d f)) v := rfl

private theorem family_map_heq (d : Descriptor N D) (V : D → Type u)
    {x y : (totalFunctor Θ).Elements} (f : x ⟶ y) (v : (family d V).obj x) :
    (family d V).map f v ≍ v := by
  rw [family_map]
  exact cast_heq _ _

/-- Derive the joint restriction by transporting the child along descriptor equality. -/
def negativeFamily (d : Descriptor N D) (V : D → Type u) :
    NegativeFamily N (family d V) where
  tail := {
    restriction := {
      app x := ↾fun v => ⟨N.restriction.app x v.1,
        cast (congrArg V (read_restrict d x v.1)) v.2⟩
      naturality x y f := by
        apply ConcreteCategory.hom_ext
        intro v
        refine Sigma.ext ?_ ?_
        · change N.restriction.app y ((reindex (upperProjection A) Θ).map f v.1) =
            (reindex (lowerProjection A) Θ).map f (N.restriction.app x v.1)
          exact N.restriction.naturality_apply f v.1
        · change cast _ (cast _ v.2) ≍ cast _ (cast _ v.2)
          exact ((cast_heq _ _).trans (cast_heq _ _)).trans
            (((cast_heq _ _).trans (cast_heq _ _)).symm) }
    identity c R v := by
      refine Sigma.ext (N.identity c R v.1) ?_
      exact cast_heq _ _
    composition c p v := by
      refine Sigma.ext (N.composition c p v.1) ?_
      exact ((cast_heq _ _).trans (cast_heq _ _)).trans (cast_heq _ _).symm }
  preserves := by ext x v; rfl

theorem restriction_parent (d : Descriptor N D) (V : D → Type u)
    (x : (Refinement.diagram A).Elements) (t : Θ.obj ⟨x.1, x.2.upper⟩)
    (v : (family d V).obj ⟨x.1, ⟨x.2.upper, t⟩⟩) :
    ((negativeFamily d V).tail.restriction.app x ⟨t, v⟩).1 =
      N.restriction.app x t := rfl

theorem restriction_child (d : Descriptor N D) (V : D → Type u)
    (x : (Refinement.diagram A).Elements) (t : Θ.obj ⟨x.1, x.2.upper⟩)
    (v : (family d V).obj ⟨x.1, ⟨x.2.upper, t⟩⟩) :
    (negativeFamily d V).restrictArgument x t v =
      cast (congrArg V (read_restrict d x t)) v :=
  eq_of_heq ((negativeFamily d V).restrictArgument_heq x t v)

/-- The joint descriptor reads through the fixed actual-parent projection. -/
def jointDescriptor (d : Descriptor N D) (V : D → Type u) :
    Descriptor (negativeFamily d V).tail D :=
  (negativeFamily d V).projection.comp d

theorem jointDescriptor_read (d : Descriptor N D) (V : D → Type u)
    (x : (FutureEvidence.diagram A).Elements) (t : Θ.obj x)
    (v : (family d V).obj ⟨x.1, ⟨x.2, t⟩⟩) :
    read (jointDescriptor d V) x ⟨t, v⟩ = read d x t := rfl

/-- Retain both the parent descriptor and its actual dependent child. -/
def jointPacketDescriptor (d : Descriptor N D) (V : D → Type u) :
    Descriptor (negativeFamily d V).tail (Σ a : D, V a) where
  map := {
    app x := ↾fun v => ⟨read d x v.1, v.2⟩
    naturality x y f := by
      apply ConcreteCategory.hom_ext
      intro v
      refine Sigma.ext (read_world d f v.1) ?_
      exact cast_heq _ _ }
  preserves := by
    ext x v
    exact Sigma.ext (read_restrict d x v.1) (cast_heq _ _).symm

theorem jointPacketDescriptor_read (d : Descriptor N D) (V : D → Type u)
    (x : (FutureEvidence.diagram A).Elements) (t : Θ.obj x)
    (v : (family d V).obj ⟨x.1, ⟨x.2, t⟩⟩) :
    read (jointPacketDescriptor d V) x ⟨t, v⟩ = ⟨read d x t, v⟩ := rfl

/-- A stable descriptor cannot distinguish parents merged by restriction. -/
theorem read_coalesces (d : Descriptor N D) (x : (Refinement.diagram A).Elements)
    (t₀ t₁ : Θ.obj ⟨x.1, x.2.upper⟩)
    (merged : N.restriction.app x t₀ = N.restriction.app x t₁) :
    read d ⟨x.1, x.2.upper⟩ t₀ = read d ⟨x.1, x.2.upper⟩ t₁ :=
  (read_restrict d x t₀).trans
    ((congrArg (read d ⟨x.1, x.2.lower⟩) merged).trans (read_restrict d x t₁).symm)

theorem read_move (d : Descriptor N D) {c e : C} (R : Behavior A c)
    (T : Behavior A e) (f : c ⟶ e) (included : T.Included (R.restrict f))
    (t : Θ.obj ⟨c, R⟩) :
    read d ⟨e, T⟩ (N.move R T f included t) = read d ⟨c, R⟩ t :=
  (d.move_natural R T f included t).symm

theorem read_move_coalesces (d : Descriptor N D) {c e : C} (R : Behavior A c)
    (T : Behavior A e) (f : c ⟶ e) (included : T.Included (R.restrict f))
    (t₀ t₁ : Θ.obj ⟨c, R⟩) (merged : N.move R T f included t₀ = N.move R T f included t₁) :
    read d ⟨c, R⟩ t₀ = read d ⟨c, R⟩ t₁ :=
  (read_move d R T f included t₀).symm.trans
    ((congrArg (read d ⟨e, T⟩) merged).trans (read_move d R T f included t₁))

end Minerva.Affect.StableAppend

/-- info: 'Minerva.Affect.StableAppend.Descriptor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.Descriptor

/-- info: 'Minerva.Affect.StableAppend.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.read

/-- info: 'Minerva.Affect.StableAppend.read_world' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.read_world

/-- info: 'Minerva.Affect.StableAppend.read_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.read_total

/-- info: 'Minerva.Affect.StableAppend.read_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.read_restrict

/-- info: 'Minerva.Affect.StableAppend.family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.family

/-- info: 'Minerva.Affect.StableAppend.family_obj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.family_obj

/-- info: 'Minerva.Affect.StableAppend.family_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.family_map

/-- info: 'Minerva.Affect.StableAppend.negativeFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.negativeFamily

/-- info: 'Minerva.Affect.StableAppend.restriction_parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.restriction_parent

/-- info: 'Minerva.Affect.StableAppend.restriction_child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.restriction_child

/-- info: 'Minerva.Affect.StableAppend.jointDescriptor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.jointDescriptor

/-- info: 'Minerva.Affect.StableAppend.jointDescriptor_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.jointDescriptor_read

/-- info: 'Minerva.Affect.StableAppend.jointPacketDescriptor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.jointPacketDescriptor

/-- info: 'Minerva.Affect.StableAppend.jointPacketDescriptor_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.jointPacketDescriptor_read

/-- info: 'Minerva.Affect.StableAppend.read_coalesces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.read_coalesces

/-- info: 'Minerva.Affect.StableAppend.read_move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.read_move

/-- info: 'Minerva.Affect.StableAppend.read_move_coalesces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.read_move_coalesces
