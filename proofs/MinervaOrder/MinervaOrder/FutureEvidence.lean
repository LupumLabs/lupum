import MinervaOrder.RestrictedEvidenceSequencing

/-!
# Future finite evidence

Finiteness is local to each future endpoint. Restriction transports a complete
future profile; evaluating its current component need only preserve membership.
Objects, arrows, and evidence share an arbitrary universe, with no finite-carrier
or predecessor-lifting assumption.
-/

namespace MinervaOrder.FutureEvidence

open CategoryTheory RestrictedEvidence

universe u

variable {C : Type u} [Category.{u} C] {B D E : C ⥤ Type u}

/-- Arrows index future endpoints, retaining their transport into the evidence display. -/
structure Behavior (B : C ⥤ Type u) (c : C) where
  app : ∀ {d}, (c ⟶ d) → Finset (B.obj d)
  transport : ∀ {d e} (f : c ⟶ d) (g : d ⟶ e) {b},
    b ∈ app f → B.map g b ∈ app (f ≫ g)

@[ext]
theorem Behavior.ext {c : C} {R S : Behavior B c}
    (h : ∀ d (f : c ⟶ d), R.app f = S.app f) : R = S := by
  cases R
  cases S
  congr
  exact funext fun d => funext (h d)

def Behavior.restrict {c d : C} (R : Behavior B c) (f : c ⟶ d) : Behavior B d where
  app g := R.app (f ≫ g)
  transport := by
    intro e k g h b member
    simpa only [Category.assoc] using R.transport (f ≫ g) h member

def diagram (B : C ⥤ Type u) : C ⥤ Type u where
  obj := Behavior B
  map f := ↾fun R ↦ R.restrict f
  map_id c := by
    ext R d f
    simp [Behavior.restrict]
  map_comp f g := by
    ext R d h
    simp [Behavior.restrict]

noncomputable def Behavior.map (θ : B ⟶ D) {c : C} (R : Behavior B c) : Behavior D c := by
  classical
  refine ⟨fun {d} f => (R.app f).image (θ.app d), ?_⟩
  intro d e f g b member
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp member
  exact Finset.mem_image.mpr ⟨B.map g a, R.transport f g ha, θ.naturality_apply g a⟩

noncomputable def map (θ : B ⟶ D) : diagram B ⟶ diagram D where
  app _ := ↾fun R ↦ R.map θ
  naturality _ _ _ := rfl

noncomputable def functor : (C ⥤ Type u) ⥤ (C ⥤ Type u) where
  obj := diagram
  map := map
  map_id B := by
    classical
    ext c R
    apply Behavior.ext
    intro d f
    change (R.app f).image id = R.app f
    exact Finset.image_id
  map_comp θ ρ := by
    classical
    ext c R
    apply Behavior.ext
    intro d f
    change (R.app f).image (fun b => ρ.app d (θ.app d b)) =
      ((R.app f).image (θ.app d)).image (ρ.app d)
    rw [Finset.image_image]
    rfl

abbrev Section (B : C ⥤ Type u) := (Functor.const C).obj PUnit ⟶ B

def classify (M : Computation B) : Section (diagram B) where
  app c := ↾fun _ ↦ {
    app {d} _ := M.app d
    transport := by
      intro d e f g b member
      exact M.transport g member
  }
  naturality _ _ _ := rfl

def decode (m : Section (diagram B)) : Computation B where
  app c := (m.app c PUnit.unit).app (𝟙 c)
  transport := by
    intro c d f b member
    have natural := congrArg (fun R : Behavior B d => R.app (𝟙 d))
      (m.naturality_apply f PUnit.unit)
    change (m.app d PUnit.unit).app (𝟙 d) = (m.app c PUnit.unit).app (f ≫ 𝟙 d) at natural
    rw [natural]
    simpa using (m.app c PUnit.unit).transport (𝟙 c) f member

@[simp]
theorem decode_classify (M : Computation B) : decode (classify M) = M := rfl

@[simp]
theorem classify_decode (m : Section (diagram B)) : classify (decode m) = m := by
  ext c x
  apply Behavior.ext
  intro d f
  cases x
  have natural := congrArg (fun R : Behavior B d => R.app (𝟙 d))
    (m.naturality_apply f PUnit.unit)
  change (m.app d PUnit.unit).app (𝟙 d) = (m.app c PUnit.unit).app (f ≫ 𝟙 d) at natural
  change (m.app d PUnit.unit).app (𝟙 d) = (m.app c PUnit.unit).app f
  simpa only [Category.comp_id] using natural

/-- Strict sections classify the existing lax computations, with equality in both directions. -/
def classification : Computation B ≃ Section (diagram B) where
  toFun := classify
  invFun := decode
  left_inv := decode_classify
  right_inv := classify_decode

theorem classify_injective : Function.Injective (classify (B := B)) := classification.injective

theorem classify_map (θ : B ⟶ D) (M : Computation B) :
    classify (M.map θ) = classify M ≫ map θ := rfl

def Behavior.empty {c : C} : Behavior B c where
  app _ := ∅
  transport := by
    intro d e f g b member
    exact False.elim (Finset.notMem_empty _ member)

noncomputable def Behavior.union {c : C} (R S : Behavior B c) : Behavior B c := by
  classical
  refine ⟨fun f => R.app f ∪ S.app f, ?_⟩
  intro d e f g b member
  rcases Finset.mem_union.mp member with member | member
  · exact Finset.mem_union_left _ (R.transport f g member)
  · exact Finset.mem_union_right _ (S.transport f g member)

theorem classify_empty (c : C) : (classify (Computation.empty (B := B))).app c PUnit.unit =
    Behavior.empty := rfl

theorem classify_union (M N : Computation B) (c : C) :
    (classify (M.union N)).app c PUnit.unit =
      ((classify M).app c PUnit.unit).union ((classify N).app c PUnit.unit) := rfl

variable {C' : Type u} [Category.{u} C']

/-- General precomposition gives a comparison; invertibility needs a future-lifting theorem. -/
def Behavior.precompose (J : C' ⥤ C) {c : C'} (R : Behavior B (J.obj c)) :
    Behavior (J ⋙ B) c where
  app f := R.app (J.map f)
  transport := by
    intro d e f g b member
    change B.map (J.map g) b ∈ R.app (J.map (f ≫ g))
    rw [J.map_comp]
    exact R.transport (J.map f) (J.map g) member

def comparison (J : C' ⥤ C) (B : C ⥤ Type u) : J ⋙ diagram B ⟶ diagram (J ⋙ B) where
  app _ := ↾fun R ↦ R.precompose J
  naturality c d f := by
    ext R
    apply Behavior.ext
    intro e g
    change R.app (J.map f ≫ J.map g) = R.app (J.map (f ≫ g))
    rw [J.map_comp]

def Section.precompose (J : C' ⥤ C) (m : Section B) : Section (J ⋙ B) where
  app c := m.app (J.obj c)
  naturality _ _ f := m.naturality (J.map f)

theorem classification_reindex {D E : C ⥤ Type u} {B : E.Elements ⥤ Type u}
    (θ : D ⟶ E) (M : Computation B) :
    classify (M.reindex θ) =
      (classify M).precompose (CategoryOfElements.map θ) ≫
        comparison (CategoryOfElements.map θ) B := rfl

end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.Behavior.ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.ext

/-- info: 'MinervaOrder.FutureEvidence.decode_classify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.decode_classify

/-- info: 'MinervaOrder.FutureEvidence.classify_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.classify_decode

/-- info: 'MinervaOrder.FutureEvidence.classify_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.classify_injective

/-- info: 'MinervaOrder.FutureEvidence.classify_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.classify_map

/-- info: 'MinervaOrder.FutureEvidence.classify_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.classify_empty

/-- info: 'MinervaOrder.FutureEvidence.classify_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.classify_union

/-- info: 'MinervaOrder.FutureEvidence.classification_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.classification_reindex

/-- info: 'MinervaOrder.FutureEvidence.functor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.functor

/-- info: 'MinervaOrder.FutureEvidence.classification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.classification

/-- info: 'MinervaOrder.FutureEvidence.comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.comparison
