import MinervaOrder.FutureEvidenceAssignment

/-! World- and inclusion-uniform assignment families are natural witness readouts. -/

namespace MinervaOrder.FutureEvidence.Assignment

open CategoryTheory RestrictedEvidence

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u} {P Q S : Type u}

structure Uniform (A : C ⥤ Type u) (P : Type u) where
  app : ∀ {c : C} (R : Behavior A c), P → Assignment R
  world : ∀ {c d : C} (R : Behavior A c) (f : c ⟶ d) (p : P),
    Assignment.world f rfl (app R p) = app (R.restrict f) p
  restrict : ∀ {c : C} {R T : Behavior A c} (incl : T.Included R) (p : P),
    Assignment.restrict incl (app R p) = app T p

/-- Parameters are constant across world arrows. -/
abbrev Readout (A : C ⥤ Type u) (P : Type u) :=
  product ((Functor.const C).obj P) A ⟶ (Functor.const C).obj (ULift.{u} ℕ)

namespace Uniform

@[ext]
theorem ext {left right : Uniform A P}
    (same : ∀ c (R : Behavior A c) p, left.app R p = right.app R p) : left = right := by
  cases left
  cases right
  congr
  funext c R p
  exact same c R p

def reindex (family : Uniform A P) (σ : Q → P) : Uniform A Q where
  app R q := family.app R (σ q)
  world R f q := family.world R f (σ q)
  restrict incl q := family.restrict incl (σ q)

theorem reindex_id (family : Uniform A P) : family.reindex id = family := rfl

theorem reindex_comp (family : Uniform A P) (σ : Q → P) (τ : S → Q) :
    (family.reindex σ).reindex τ = family.reindex (σ ∘ τ) := rfl

private theorem pure_member {c : C} (a : A.obj c) :
    a ∈ (Behavior.pure a).app (𝟙 c) := by
  simp [Behavior.pure]

def extract (family : Uniform A P) {c : C} (p : P) (a : A.obj c) : ℕ :=
  (family.app (Behavior.pure a) p).app (𝟙 c) a (pure_member a)

/-- Move to the actual witness's world before restricting to its singleton. -/
theorem locality (family : Uniform A P) {c d : C} (R : Behavior A c) (p : P)
    (f : c ⟶ d) (a : A.obj d) (member : a ∈ R.app f) :
    (family.app R p).app f a member = family.extract p a := by
  have current : a ∈ (R.restrict f).app (𝟙 d) := by
    simpa only [Behavior.restrict, Category.comp_id] using member
  have rebased := congrArg (fun s : Assignment (R.restrict f) => s.app (𝟙 d) a current)
    (family.world R f p)
  have included := DependentExtension.singleton_included (R.restrict f) a current
  have singleton := congrArg
    (fun s : Assignment (Behavior.pure a) => s.app (𝟙 d) a (pure_member a))
    (family.restrict included p)
  have root : (Assignment.world f rfl (family.app R p)).app (𝟙 d) a current =
      (family.app R p).app f a member :=
    (family.app R p).app_congr (Category.comp_id f)
  exact root.symm.trans (rebased.trans singleton)

theorem extract_natural (family : Uniform A P) {c d : C} (f : c ⟶ d)
    (p : P) (a : A.obj c) : family.extract p (A.map f a) = family.extract p a := by
  have member := (Behavior.pure a).transport (𝟙 c) f (pure_member a)
  have localized := family.locality (Behavior.pure a) p (𝟙 c ≫ f) (A.map f a) member
  exact localized.symm.trans ((family.app (Behavior.pure a) p).coherent (𝟙 c) f a (pure_member a))

def readout (family : Uniform A P) : Readout A P where
  app _ := ↾fun (p, a) => ULift.up (family.extract p a)
  naturality c d f := by
    apply ConcreteCategory.hom_ext
    intro x
    exact congrArg ULift.up (family.extract_natural f x.1 x.2)

def ofReadout (readout : Readout A P) : Uniform A P where
  app R p :=
    { app _ a _ := (readout.app _ (p, a)).down
      coherent {d e} f g a member := by
        exact congrArg (fun h : P × A.obj d ⟶ ULift.{u} ℕ => (h (p, a)).down)
          (readout.naturality g) }
  world R f p := by
    apply Assignment.ext
    intro d g a member
    rfl
  restrict incl p := by
    apply Assignment.ext
    intro d f a member
    rfl

theorem ofReadout_readout (family : Uniform A P) : ofReadout family.readout = family := by
  apply Uniform.ext
  intro c R p
  apply Assignment.ext
  intro d f a member
  exact (family.locality R p f a member).symm

theorem readout_ofReadout (readout : Readout A P) : (ofReadout readout).readout = readout := by
  ext c x
  rfl

def equivalence (A : C ⥤ Type u) (P : Type u) : Uniform A P ≃ Readout A P where
  toFun := readout
  invFun := ofReadout
  left_inv := ofReadout_readout
  right_inv := readout_ofReadout

def reindexReadout (readout : Readout A P) (σ : Q → P) : Readout A Q where
  app _ := ↾fun (q, a) => readout.app _ (σ q, a)
  naturality c d f := by
    apply ConcreteCategory.hom_ext
    intro x
    exact readout.naturality_apply f (show P × A.obj c from (σ x.1, x.2))

theorem readout_reindex (family : Uniform A P) (σ : Q → P) :
    (family.reindex σ).readout = reindexReadout family.readout σ := rfl

theorem ofReadout_reindex (readout : Readout A P) (σ : Q → P) :
    ofReadout (reindexReadout readout σ) = (ofReadout readout).reindex σ := rfl

end Uniform

end MinervaOrder.FutureEvidence.Assignment

/-- info: 'MinervaOrder.FutureEvidence.Assignment.Uniform.ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.Uniform.ext

/-- info: 'MinervaOrder.FutureEvidence.Assignment.Uniform.ofReadout_readout' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.Uniform.ofReadout_readout

/-- info: 'MinervaOrder.FutureEvidence.Assignment.Uniform.readout_ofReadout' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.Uniform.readout_ofReadout

/-- info: 'MinervaOrder.FutureEvidence.Assignment.Uniform.locality' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.Uniform.locality

/-- info: 'MinervaOrder.FutureEvidence.Assignment.Uniform.extract_natural' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.Uniform.extract_natural

/-- info: 'MinervaOrder.FutureEvidence.Assignment.Uniform.equivalence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.Uniform.equivalence

/-- info: 'MinervaOrder.FutureEvidence.Assignment.Uniform.reindex_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.Uniform.reindex_id

/-- info: 'MinervaOrder.FutureEvidence.Assignment.Uniform.reindex_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.Uniform.reindex_comp

/-- info: 'MinervaOrder.FutureEvidence.Assignment.Uniform.readout_reindex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.Uniform.readout_reindex

/-- info: 'MinervaOrder.FutureEvidence.Assignment.Uniform.ofReadout_reindex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.Uniform.ofReadout_reindex
