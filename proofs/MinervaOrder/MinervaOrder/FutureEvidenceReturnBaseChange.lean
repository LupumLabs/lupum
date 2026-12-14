import MinervaOrder.FutureEvidenceReturnKernel

/-!
# Ordinary base change of displayed-return kernels

The world category stays fixed. Each future output retains the transported
substituted input, so base maps need neither injectivity nor finite fibres.
-/

namespace MinervaOrder.FutureEvidence.ReturnDisplay

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement

universe u

set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [Category.{u} C] {A B D X Y Z : C ⥤ Type u}

namespace BaseChange

def obj (σ : B ⟶ A) (π : X ⟶ A) : C ⥤ Type u where
  obj c := { p : B.obj c × X.obj c // π.app c p.2 = σ.app c p.1 }
  map f := ↾fun p => ⟨(B.map f p.val.1, X.map f p.val.2), by
    rw [π.naturality_apply, σ.naturality_apply, p.property]⟩
  map_id c := by
    apply ConcreteCategory.hom_ext
    intro p
    apply Subtype.ext
    exact Prod.ext (B.map_id_apply c p.val.1) (X.map_id_apply c p.val.2)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro p
    apply Subtype.ext
    exact Prod.ext (B.map_comp_apply f g p.val.1) (X.map_comp_apply f g p.val.2)

def projection (σ : B ⟶ A) (π : X ⟶ A) : obj σ π ⟶ B where
  app _ := ↾fun p => p.val.1

def forget (σ : B ⟶ A) (π : X ⟶ A) : obj σ π ⟶ X where
  app _ := ↾fun p => p.val.2

theorem square (σ : B ⟶ A) (π : X ⟶ A) :
    forget σ π ≫ π = projection σ π ≫ σ := by
  ext c p
  exact p.property

def lift (σ : B ⟶ A) (π : X ⟶ A) (b : D ⟶ B) (x : D ⟶ X)
    (comm : x ≫ π = b ≫ σ) : D ⟶ obj σ π where
  app c := ↾fun d => ⟨(b.app c d, x.app c d), congrArg (fun k => k.app c d) comm⟩
  naturality c d f := by
    apply ConcreteCategory.hom_ext
    intro p
    apply Subtype.ext
    change (b.app d (D.map f p), x.app d (D.map f p)) =
      (B.map f (b.app c p), X.map f (x.app c p))
    exact Prod.ext (b.naturality_apply f p) (x.naturality_apply f p)

theorem lift_projection (σ : B ⟶ A) (π : X ⟶ A) (b : D ⟶ B) (x : D ⟶ X)
    (comm : x ≫ π = b ≫ σ) : lift σ π b x comm ≫ projection σ π = b := rfl

theorem lift_forget (σ : B ⟶ A) (π : X ⟶ A) (b : D ⟶ B) (x : D ⟶ X)
    (comm : x ≫ π = b ≫ σ) : lift σ π b x comm ≫ forget σ π = x := rfl

theorem hom_ext {σ : B ⟶ A} {π : X ⟶ A} {f g : D ⟶ obj σ π}
    (base : f ≫ projection σ π = g ≫ projection σ π)
    (value : f ≫ forget σ π = g ≫ forget σ π) : f = g := by
  ext c p
  apply Subtype.ext
  exact Prod.ext (congrArg (fun k => k.app c p) base)
    (congrArg (fun k => k.app c p) value)

theorem isPullback (σ : B ⟶ A) (π : X ⟶ A) :
    IsPullback (projection σ π) (forget σ π) σ π where
  w := (square σ π).symm
  isLimit' := ⟨Limits.PullbackCone.IsLimit.mk (square σ π).symm
    (fun s => lift σ π s.fst s.snd s.condition.symm)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ base value => hom_ext base value)⟩

end BaseChange

namespace Kernel

variable {π : X ⟶ A} {ρ : Y ⟶ A} {τ : Z ⟶ A}

/-- Coarsen the retained index without changing the selected witnesses. -/
def postcomposeBase (σ : A ⟶ B) (h : Kernel π ρ) : Kernel (π ≫ σ) (ρ ≫ σ) where
  map := h.map
  support x f y member := (congrArg (σ.app _) (h.support x f y member)).trans
    (σ.naturality_apply f (π.app _ x))

theorem postcomposeBase_id (σ : A ⟶ B) (π : X ⟶ A) :
    postcomposeBase σ (id π) = id (π ≫ σ) := ext rfl

theorem postcomposeBase_comp (σ : A ⟶ B) (h : Kernel π ρ) (k : Kernel ρ τ) :
    postcomposeBase σ (h.comp k) = (postcomposeBase σ h).comp (postcomposeBase σ k) := ext rfl

theorem postcomposeBase_union (σ : A ⟶ B) (h k : Kernel π ρ) :
    postcomposeBase σ (h.union k) = (postcomposeBase σ h).union (postcomposeBase σ k) := ext rfl

theorem postcomposeBase_empty (σ : A ⟶ B) (π : X ⟶ A) (ρ : Y ⟶ A) :
    postcomposeBase σ (empty π ρ) = empty (π ≫ σ) (ρ ≫ σ) := ext rfl

theorem postcomposeBase_identity (h : Kernel π ρ) : postcomposeBase (𝟙 A) h = h := ext rfl

theorem postcomposeBase_composition (σ : A ⟶ B) (δ : B ⟶ D) (h : Kernel π ρ) :
    postcomposeBase δ (postcomposeBase σ h) = postcomposeBase (σ ≫ δ) h := ext rfl

open scoped Classical in
private noncomputable def outputs (σ : B ⟶ A) (h : Kernel π ρ)
    {c d : C} (x : (BaseChange.obj σ π).obj c) (f : c ⟶ d) :
    Finset ((BaseChange.obj σ ρ).obj d) :=
  ((h.map.app c x.val.2).app f).attach.image fun y =>
    ⟨(B.map f x.val.1, y.val), (h.support x.val.2 f y.val y.property).trans
      ((congrArg (A.map f) x.property).trans (σ.naturality_apply f x.val.1).symm)⟩

private theorem mem_outputs (σ : B ⟶ A) (h : Kernel π ρ)
    {c d : C} (x : (BaseChange.obj σ π).obj c) (f : c ⟶ d)
    (y : (BaseChange.obj σ ρ).obj d) :
    y ∈ outputs σ h x f ↔
      y.val.1 = B.map f x.val.1 ∧ y.val.2 ∈ (h.map.app c x.val.2).app f := by
  classical
  constructor
  · intro member
    obtain ⟨z, _, same⟩ := Finset.mem_image.mp member
    subst y
    exact ⟨rfl, z.property⟩
  · rintro ⟨base, member⟩
    apply Finset.mem_image.mpr
    exact ⟨⟨y.val.2, member⟩, Finset.mem_attach _ _,
      Subtype.ext (Prod.ext base.symm rfl)⟩

private noncomputable def profile (σ : B ⟶ A) (h : Kernel π ρ)
    {c : C} (x : (BaseChange.obj σ π).obj c) : Behavior (BaseChange.obj σ ρ) c where
  app f := outputs σ h x f
  transport := by
    intro d e f g y member
    obtain ⟨base, member⟩ := (mem_outputs σ h x f y).mp member
    apply (mem_outputs σ h x (f ≫ g) _).mpr
    exact ⟨(congrArg (B.map g) base).trans (B.map_comp_apply f g x.val.1).symm,
      (h.map.app c x.val.2).transport f g member⟩

noncomputable def baseChange (σ : B ⟶ A) (h : Kernel π ρ) :
    Kernel (BaseChange.projection σ π) (BaseChange.projection σ ρ) where
  map :=
    { app := fun _ => ↾fun x => profile σ h x
      naturality := by
        intro c d f
        apply ConcreteCategory.hom_ext
        intro x
        apply Behavior.ext
        intro e g
        apply Finset.ext
        intro y
        change y ∈ outputs σ h ((BaseChange.obj σ π).map f x) g ↔
          y ∈ outputs σ h x (f ≫ g)
        rw [mem_outputs, mem_outputs]
        change (y.val.1 = B.map g (B.map f x.val.1) ∧
          y.val.2 ∈ (h.map.app d (X.map f x.val.2)).app g) ↔ _
        rw [h.map.naturality_apply, B.map_comp_apply]
        rfl }
  support x f y member := ((mem_outputs σ h x f y).mp member).1

theorem mem_baseChange (σ : B ⟶ A) (h : Kernel π ρ)
    {c d : C} (x : (BaseChange.obj σ π).obj c) (f : c ⟶ d)
    (y : (BaseChange.obj σ ρ).obj d) :
    y ∈ ((baseChange σ h).map.app c x).app f ↔
      y.val.1 = B.map f x.val.1 ∧ y.val.2 ∈ (h.map.app c x.val.2).app f :=
  mem_outputs σ h x f y

/-- Forgetting the substituted base recovers every original future output. -/
theorem baseChange_forget (σ : B ⟶ A) (h : Kernel π ρ)
    {c : C} (x : (BaseChange.obj σ π).obj c) :
    ((baseChange σ h).map.app c x).map (BaseChange.forget σ ρ) = h.map.app c x.val.2 := by
  apply Behavior.ext
  intro d f
  apply Finset.ext
  intro y
  rw [Behavior.mem_map]
  constructor
  · rintro ⟨z, member, same⟩
    have result := ((mem_baseChange σ h x f z).mp member).2
    exact same ▸ result
  · intro member
    let z : (BaseChange.obj σ ρ).obj d :=
      ⟨(B.map f x.val.1, y), (h.support x.val.2 f y member).trans
        ((congrArg (A.map f) x.property).trans (σ.naturality_apply f x.val.1).symm)⟩
    exact ⟨z, (mem_baseChange σ h x f z).mpr ⟨rfl, member⟩, rfl⟩

theorem baseChange_id (σ : B ⟶ A) (π : X ⟶ A) :
    baseChange σ (id π) = id (BaseChange.projection σ π) := by
  apply ext
  apply NatTrans.ext
  funext c
  apply ConcreteCategory.hom_ext
  intro x
  apply Behavior.ext
  intro d f
  apply Finset.ext
  intro y
  rw [mem_baseChange σ (id π) x f y]
  change (_ ∧ y.val.2 ∈ (Behavior.pure x.val.2).app f) ↔
    y ∈ (Behavior.pure x).app f
  rw [Behavior.pure_app_mem, Behavior.pure_app_mem]
  exact ⟨fun ⟨hb, hx⟩ => Subtype.ext (Prod.ext hb hx),
    fun same => ⟨congrArg (fun p => p.val.1) same, congrArg (fun p => p.val.2) same⟩⟩

theorem mem_comp (h : Kernel π ρ) (k : Kernel ρ τ) {c d : C}
    (x : X.obj c) (f : c ⟶ d) (z : Z.obj d) :
    z ∈ ((h.comp k).map.app c x).app f ↔
      ∃ y ∈ (h.map.app c x).app f, z ∈ (k.map.app d y).app (𝟙 d) := by
  classical
  change z ∈ ((Safety.kleisli k.map).app c (h.map.app c x)).app f ↔ _
  rw [Safety.kleisli_component, Finset.mem_biUnion]

theorem baseChange_comp (σ : B ⟶ A) (h : Kernel π ρ) (k : Kernel ρ τ) :
    baseChange σ (h.comp k) = (baseChange σ h).comp (baseChange σ k) := by
  apply ext
  apply NatTrans.ext
  funext c
  apply ConcreteCategory.hom_ext
  intro x
  apply Behavior.ext
  intro d f
  apply Finset.ext
  intro z
  rw [mem_baseChange σ (h.comp k) x f z, mem_comp h k,
    mem_comp (baseChange σ h) (baseChange σ k)]
  constructor
  · rintro ⟨base, y, hy, hz⟩
    let middle : (BaseChange.obj σ ρ).obj d :=
      ⟨(B.map f x.val.1, y), (h.support x.val.2 f y hy).trans
        ((congrArg (A.map f) x.property).trans (σ.naturality_apply f x.val.1).symm)⟩
    refine ⟨middle, (mem_baseChange σ h x f middle).mpr ⟨rfl, hy⟩,
      (mem_baseChange σ k middle (𝟙 d) z).mpr ⟨?_, hz⟩⟩
    simpa only [B.map_id_apply] using base
  · rintro ⟨y, hy, hz⟩
    obtain ⟨base, hy⟩ := (mem_baseChange σ h x f y).mp hy
    obtain ⟨same, hz⟩ := (mem_baseChange σ k y (𝟙 d) z).mp hz
    exact ⟨(same.trans (B.map_id_apply d y.val.1)).trans base, y.val.2, hy, hz⟩

theorem baseChange_empty (σ : B ⟶ A) (π : X ⟶ A) (ρ : Y ⟶ A) :
    baseChange σ (empty π ρ) = empty (BaseChange.projection σ π) (BaseChange.projection σ ρ) := by
  apply ext
  apply NatTrans.ext
  funext c
  apply ConcreteCategory.hom_ext
  intro x
  apply Behavior.ext
  intro d f
  apply Finset.ext
  intro y
  rw [mem_baseChange σ (empty π ρ) x f y]
  change (_ ∧ y.val.2 ∈ (∅ : Finset (Y.obj d))) ↔ y ∈ (∅ : Finset _)
  simp

theorem baseChange_union (σ : B ⟶ A) (h k : Kernel π ρ) :
    baseChange σ (h.union k) = (baseChange σ h).union (baseChange σ k) := by
  classical
  apply ext
  apply NatTrans.ext
  funext c
  apply ConcreteCategory.hom_ext
  intro x
  apply Behavior.ext
  intro d f
  apply Finset.ext
  intro y
  change y ∈ ((baseChange σ (h.union k)).map.app c x).app f ↔
    y ∈ ((baseChange σ h).map.app c x).app f ∪ ((baseChange σ k).map.app c x).app f
  rw [Finset.mem_union, mem_baseChange, mem_baseChange, mem_baseChange]
  change (_ ∧ y.val.2 ∈ (h.map.app c x.val.2).app f ∪ (k.map.app c x.val.2).app f) ↔ _
  rw [Finset.mem_union, and_or_left]

end Kernel

end MinervaOrder.FutureEvidence.ReturnDisplay

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.BaseChange.obj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.BaseChange.obj

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.BaseChange.projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.BaseChange.projection

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.BaseChange.forget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.BaseChange.forget

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.BaseChange.square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.BaseChange.square

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.BaseChange.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.BaseChange.lift

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.BaseChange.lift_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.BaseChange.lift_projection

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.BaseChange.lift_forget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.BaseChange.lift_forget

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.BaseChange.hom_ext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.BaseChange.hom_ext

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.postcomposeBase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.postcomposeBase

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.postcomposeBase_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.postcomposeBase_id

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.postcomposeBase_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.postcomposeBase_comp

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.postcomposeBase_union' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.postcomposeBase_union

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.postcomposeBase_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.postcomposeBase_empty

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.postcomposeBase_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.postcomposeBase_identity

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.postcomposeBase_composition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.postcomposeBase_composition

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.baseChange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.baseChange

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.mem_baseChange' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.mem_baseChange

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.baseChange_forget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.baseChange_forget

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.baseChange_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.baseChange_id

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.mem_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.mem_comp

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.baseChange_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.baseChange_comp

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.baseChange_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.baseChange_empty

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.baseChange_union' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.Kernel.baseChange_union

/-- info: 'MinervaOrder.FutureEvidence.ReturnDisplay.BaseChange.isPullback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnDisplay.BaseChange.isPullback
