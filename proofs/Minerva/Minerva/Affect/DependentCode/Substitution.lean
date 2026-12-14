import Minerva.Affect.DependentCode.Scope
import Mathlib.Data.List.OfFn

/-! Simultaneous traversal and finite scoped substitutions with absolute field levels. -/

namespace Minerva.Affect.DependentCode

/- Total image functions below are metatheory, not stored raw code or checked tables. -/
mutual
  def Expr.subst (e : Expr) (rootImage : Expr) (image : Nat → Expr) : Expr :=
    match e with
    | .root => rootImage
    | .tri d => .tri d
    | .bit b => .bit b
    | .ordinalConst d child => .ordinalConst d child
    | .pair s t a b => .pair s t (a.subst rootImage image) (b.subst rootImage image)
    | .fst s t a => .fst s t (a.subst rootImage image)
    | .snd s t a => .snd s t (a.subst rootImage image)
    | .field j => image j
    | .pack f r v => .pack f (r.subst rootImage image) (v.subst rootImage image)
    | .ordinalZero r => .ordinalZero (r.subst rootImage image)
    | .ordinalLast r => .ordinalLast (r.subst rootImage image)
    | .bitsFill r b => .bitsFill (r.subst rootImage image) (b.subst rootImage image)
    | .bitsPattern r a b =>
      .bitsPattern (r.subst rootImage image) (a.subst rootImage image) (b.subst rootImage image)
    | .convert f r s q v =>
      .convert f (r.subst rootImage image) (s.subst rootImage image) (q.subst rootImage image)
        (v.subst rootImage image)
  def EqPlan.subst (q : EqPlan) (rootImage : Expr) (image : Nat → Expr) : EqPlan :=
    match q with
    | .refl s a => .refl s (a.subst rootImage image)
    | .fstPair s t a b => .fstPair s t (a.subst rootImage image) (b.subst rootImage image)
    | .symm q => .symm (q.subst rootImage image)
    | .trans s m p q =>
      .trans s (m.subst rootImage image) (p.subst rootImage image) (q.subst rootImage image)
end

mutual
  theorem Expr.subst_id (e : Expr) : e.subst .root Expr.field = e := by
    cases e <;> simp only [Expr.subst, Expr.subst_id, EqPlan.subst_id]
  theorem EqPlan.subst_id (q : EqPlan) : q.subst .root Expr.field = q := by
    cases q <;> simp only [EqPlan.subst, Expr.subst_id, EqPlan.subst_id]
end

mutual
  theorem Expr.subst_fusion (firstRoot secondRoot : Expr) (first second : Nat → Expr)
      (e : Expr) :
      (e.subst firstRoot first).subst secondRoot second =
        e.subst (firstRoot.subst secondRoot second)
          (fun j => (first j).subst secondRoot second) := by
    cases e <;> simp only [Expr.subst, Expr.subst_fusion, EqPlan.subst_fusion]
  theorem EqPlan.subst_fusion (firstRoot secondRoot : Expr) (first second : Nat → Expr)
      (q : EqPlan) :
      (q.subst firstRoot first).subst secondRoot second =
        q.subst (firstRoot.subst secondRoot second)
          (fun j => (first j).subst secondRoot second) := by
    cases q <;> simp only [EqPlan.subst, Expr.subst_fusion, EqPlan.subst_fusion]
end

mutual
  theorem Expr.subst_scope {source target : Nat} (rootImage : Expr) (image : Nat → Expr)
      (rootScoped : rootImage.Scoped source)
      (imagesScoped : ∀ j, j < target → (image j).Scoped source)
      (e : Expr) (bounded : e.Scoped target) : (e.subst rootImage image).Scoped source := by
    cases e with
    | root => exact rootScoped
    | tri _ => rfl
    | bit _ => rfl
    | ordinalConst _ _ => rfl
    | field j =>
      exact imagesScoped j (by simpa only [Expr.Scoped, Expr.scope, decide_eq_true_eq] using bounded)
    | pair s t a b =>
      simp only [Expr.Scoped, Expr.scope, Expr.subst, Bool.and_eq_true] at bounded ⊢
      exact ⟨Expr.subst_scope rootImage image rootScoped imagesScoped a bounded.1,
        Expr.subst_scope rootImage image rootScoped imagesScoped b bounded.2⟩
    | fst s t a => exact Expr.subst_scope rootImage image rootScoped imagesScoped a bounded
    | snd s t a => exact Expr.subst_scope rootImage image rootScoped imagesScoped a bounded
    | pack f r v =>
      simp only [Expr.Scoped, Expr.scope, Expr.subst, Bool.and_eq_true] at bounded ⊢
      exact ⟨Expr.subst_scope rootImage image rootScoped imagesScoped r bounded.1,
        Expr.subst_scope rootImage image rootScoped imagesScoped v bounded.2⟩
    | ordinalZero r => exact Expr.subst_scope rootImage image rootScoped imagesScoped r bounded
    | ordinalLast r => exact Expr.subst_scope rootImage image rootScoped imagesScoped r bounded
    | bitsFill r b =>
      simp only [Expr.Scoped, Expr.scope, Expr.subst, Bool.and_eq_true] at bounded ⊢
      exact ⟨Expr.subst_scope rootImage image rootScoped imagesScoped r bounded.1,
        Expr.subst_scope rootImage image rootScoped imagesScoped b bounded.2⟩
    | bitsPattern r a b =>
      simp only [Expr.Scoped, Expr.scope, Expr.subst, Bool.and_eq_true] at bounded ⊢
      exact ⟨⟨Expr.subst_scope rootImage image rootScoped imagesScoped r bounded.1.1,
        Expr.subst_scope rootImage image rootScoped imagesScoped a bounded.1.2⟩,
        Expr.subst_scope rootImage image rootScoped imagesScoped b bounded.2⟩
    | convert f r s q v =>
      simp only [Expr.Scoped, Expr.scope, Expr.subst, Bool.and_eq_true] at bounded ⊢
      exact ⟨⟨⟨Expr.subst_scope rootImage image rootScoped imagesScoped r bounded.1.1.1,
        Expr.subst_scope rootImage image rootScoped imagesScoped s bounded.1.1.2⟩,
        EqPlan.subst_scope rootImage image rootScoped imagesScoped q bounded.1.2⟩,
        Expr.subst_scope rootImage image rootScoped imagesScoped v bounded.2⟩
  theorem EqPlan.subst_scope {source target : Nat} (rootImage : Expr) (image : Nat → Expr)
      (rootScoped : rootImage.Scoped source)
      (imagesScoped : ∀ j, j < target → (image j).Scoped source)
      (q : EqPlan) (bounded : q.Scoped target) : (q.subst rootImage image).Scoped source := by
    cases q with
    | refl s a => exact Expr.subst_scope rootImage image rootScoped imagesScoped a bounded
    | fstPair s t a b =>
      simp only [EqPlan.Scoped, EqPlan.scope, EqPlan.subst, Bool.and_eq_true] at bounded ⊢
      exact ⟨Expr.subst_scope rootImage image rootScoped imagesScoped a bounded.1,
        Expr.subst_scope rootImage image rootScoped imagesScoped b bounded.2⟩
    | symm q => exact EqPlan.subst_scope rootImage image rootScoped imagesScoped q bounded
    | trans s m p q =>
      simp only [EqPlan.Scoped, EqPlan.scope, EqPlan.subst, Bool.and_eq_true] at bounded ⊢
      exact ⟨⟨Expr.subst_scope rootImage image rootScoped imagesScoped m bounded.1.1,
        EqPlan.subst_scope rootImage image rootScoped imagesScoped p bounded.1.2⟩,
        EqPlan.subst_scope rootImage image rootScoped imagesScoped q bounded.2⟩
end

mutual
  theorem Expr.subst_congr {width : Nat} {firstRoot secondRoot : Expr}
      {first second : Nat → Expr} (roots : firstRoot = secondRoot)
      (images : ∀ j, j < width → first j = second j)
      (e : Expr) (bounded : e.Scoped width) :
      e.subst firstRoot first = e.subst secondRoot second := by
    cases e with
    | root => exact roots
    | tri _ => rfl
    | bit _ => rfl
    | ordinalConst _ _ => rfl
    | field j => exact images j (by simpa only [Expr.Scoped, Expr.scope, decide_eq_true_eq] using bounded)
    | pair s t a b =>
      simp only [Expr.Scoped, Expr.scope, Bool.and_eq_true] at bounded
      exact congrArg₂ (Expr.pair s t) (Expr.subst_congr roots images a bounded.1)
        (Expr.subst_congr roots images b bounded.2)
    | fst s t a => exact congrArg (Expr.fst s t) (Expr.subst_congr roots images a bounded)
    | snd s t a => exact congrArg (Expr.snd s t) (Expr.subst_congr roots images a bounded)
    | pack f r v =>
      simp only [Expr.Scoped, Expr.scope, Bool.and_eq_true] at bounded
      exact congrArg₂ (Expr.pack f) (Expr.subst_congr roots images r bounded.1)
        (Expr.subst_congr roots images v bounded.2)
    | ordinalZero r => exact congrArg Expr.ordinalZero (Expr.subst_congr roots images r bounded)
    | ordinalLast r => exact congrArg Expr.ordinalLast (Expr.subst_congr roots images r bounded)
    | bitsFill r b =>
      simp only [Expr.Scoped, Expr.scope, Bool.and_eq_true] at bounded
      exact congrArg₂ Expr.bitsFill (Expr.subst_congr roots images r bounded.1)
        (Expr.subst_congr roots images b bounded.2)
    | bitsPattern r a b =>
      simp only [Expr.Scoped, Expr.scope, Bool.and_eq_true] at bounded
      simp only [Expr.subst]
      rw [Expr.subst_congr roots images r bounded.1.1,
        Expr.subst_congr roots images a bounded.1.2, Expr.subst_congr roots images b bounded.2]
    | convert f r s q v =>
      simp only [Expr.Scoped, Expr.scope, Bool.and_eq_true] at bounded
      simp only [Expr.subst]
      rw [Expr.subst_congr roots images r bounded.1.1.1,
        Expr.subst_congr roots images s bounded.1.1.2,
        EqPlan.subst_congr roots images q bounded.1.2,
        Expr.subst_congr roots images v bounded.2]
  theorem EqPlan.subst_congr {width : Nat} {firstRoot secondRoot : Expr}
      {first second : Nat → Expr} (roots : firstRoot = secondRoot)
      (images : ∀ j, j < width → first j = second j)
      (q : EqPlan) (bounded : q.Scoped width) :
      q.subst firstRoot first = q.subst secondRoot second := by
    cases q with
    | refl s a => exact congrArg (EqPlan.refl s) (Expr.subst_congr roots images a bounded)
    | fstPair s t a b =>
      simp only [EqPlan.Scoped, EqPlan.scope, Bool.and_eq_true] at bounded
      exact congrArg₂ (EqPlan.fstPair s t) (Expr.subst_congr roots images a bounded.1)
        (Expr.subst_congr roots images b bounded.2)
    | symm q => exact congrArg EqPlan.symm (EqPlan.subst_congr roots images q bounded)
    | trans s m p q =>
      simp only [EqPlan.Scoped, EqPlan.scope, Bool.and_eq_true] at bounded
      simp only [EqPlan.subst]
      rw [Expr.subst_congr roots images m bounded.1.1,
        EqPlan.subst_congr roots images p bounded.1.2, EqPlan.subst_congr roots images q bounded.2]
end

/-- The table owns exactly one scoped image for each target level. -/
structure ScopedSubst (source target : Nat) where
  root : ScopedExpr source
  images : List (ScopedExpr source)
  length : images.length = target

def ScopedSubst.lookup {source target : Nat} (σ : ScopedSubst source target)
    (j : Fin target) : ScopedExpr source :=
  σ.images[j.val]'(by simpa only [σ.length] using j.isLt)

/-- A total traversal helper; an out-of-range image is deliberately unscoped. -/
def ScopedSubst.image {source target : Nat} (σ : ScopedSubst source target) (j : Nat) : Expr :=
  if bound : j < target then (σ.lookup ⟨j, bound⟩).raw else .field source

theorem ScopedSubst.image_scoped {source target : Nat} (σ : ScopedSubst source target)
    (j : Nat) (bound : j < target) : (σ.image j).Scoped source := by
  simpa only [ScopedSubst.image, dif_pos bound] using (σ.lookup ⟨j, bound⟩).scoped

theorem ScopedSubst.image_out_of_range {source target : Nat} (σ : ScopedSubst source target)
    (j : Nat) (bound : ¬ j < target) : ¬ (σ.image j).Scoped source := by
  simp only [ScopedSubst.image, dif_neg bound, Expr.Scoped, Expr.scope, decide_eq_true_eq]
  exact Nat.lt_irrefl source

def ScopedSubst.applyExpr {source target : Nat} (σ : ScopedSubst source target)
    (e : ScopedExpr target) : ScopedExpr source :=
  ⟨e.raw.subst σ.root.raw σ.image,
    Expr.subst_scope σ.root.raw σ.image σ.root.scoped σ.image_scoped e.raw e.scoped⟩

def ScopedSubst.applyPlan {source target : Nat} (σ : ScopedSubst source target)
    (q : ScopedPlan target) : ScopedPlan source :=
  ⟨q.raw.subst σ.root.raw σ.image,
    EqPlan.subst_scope σ.root.raw σ.image σ.root.scoped σ.image_scoped q.raw q.scoped⟩

def ScopedSubst.id (width : Nat) : ScopedSubst width width where
  root := ⟨.root, rfl⟩
  images := List.ofFn fun j : Fin width => ⟨.field j.val, by
    simpa only [Expr.Scoped, Expr.scope, decide_eq_true_eq] using j.isLt⟩
  length := List.length_ofFn

def ScopedSubst.comp {source middle target : Nat} (σ : ScopedSubst source middle)
    (τ : ScopedSubst middle target) : ScopedSubst source target where
  root := σ.applyExpr τ.root
  images := τ.images.map σ.applyExpr
  length := (List.length_map _).trans τ.length

/-- Old absolute levels stay fixed; the fresh target level maps to the fresh source level. -/
def ScopedSubst.lift {source target : Nat} (σ : ScopedSubst source target) :
    ScopedSubst (source + 1) (target + 1) where
  root := σ.root.widen (Nat.le_succ source)
  images := (σ.images.map fun e => e.widen (Nat.le_succ source)) ++
    [⟨.field source, by simp only [Expr.Scoped, Expr.scope, decide_eq_true_eq]; omega⟩]
  length := by simp only [List.length_append, List.length_map, List.length_cons,
    List.length_nil, σ.length]

@[ext] theorem ScopedSubst.ext {source target : Nat} {σ τ : ScopedSubst source target}
    (roots : σ.root.raw = τ.root.raw)
    (images : ∀ j : Fin target, (σ.lookup j).raw = (τ.lookup j).raw) : σ = τ := by
  have rootEq := ScopedExpr.ext roots
  have tableEq : σ.images = τ.images := by
    apply List.ext_getElem (σ.length.trans τ.length.symm)
    intro j left right
    apply ScopedExpr.ext
    exact images ⟨j, by simpa only [σ.length] using left⟩
  cases σ
  cases τ
  cases rootEq
  cases tableEq
  rfl

@[simp] theorem ScopedSubst.image_lookup {source target : Nat} (σ : ScopedSubst source target)
    (j : Fin target) : σ.image j.val = (σ.lookup j).raw := by
  simp only [ScopedSubst.image, dif_pos j.isLt]

@[simp] theorem ScopedSubst.applyExpr_raw {source target : Nat} (σ : ScopedSubst source target)
    (e : ScopedExpr target) : (σ.applyExpr e).raw = e.raw.subst σ.root.raw σ.image := rfl

@[simp] theorem ScopedSubst.applyPlan_raw {source target : Nat} (σ : ScopedSubst source target)
    (q : ScopedPlan target) : (σ.applyPlan q).raw = q.raw.subst σ.root.raw σ.image := rfl

@[simp] theorem ScopedSubst.lookup_id (width : Nat) (j : Fin width) :
    ((ScopedSubst.id width).lookup j).raw = .field j.val := by
  simp only [ScopedSubst.lookup, ScopedSubst.id, List.getElem_ofFn]

@[simp] theorem ScopedSubst.lookup_comp {source middle target : Nat}
    (σ : ScopedSubst source middle) (τ : ScopedSubst middle target) (j : Fin target) :
    (σ.comp τ).lookup j = σ.applyExpr (τ.lookup j) := by
  simp only [ScopedSubst.lookup, ScopedSubst.comp, List.getElem_map]

theorem ScopedSubst.lookup_lift_old {source target : Nat} (σ : ScopedSubst source target)
    (j : Fin target) :
    (σ.lift.lookup ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).raw = (σ.lookup j).raw := by
  simp only [ScopedSubst.lookup, ScopedSubst.lift]
  rw [List.getElem_append_left (by simpa only [List.length_map, σ.length] using j.isLt)]
  simp only [List.getElem_map, ScopedExpr.widen_raw]

theorem ScopedSubst.lookup_lift_fresh {source target : Nat} (σ : ScopedSubst source target) :
    (σ.lift.lookup ⟨target, Nat.lt_succ_self target⟩).raw = .field source := by
  simp only [ScopedSubst.lookup, ScopedSubst.lift]
  rw [List.getElem_append_right (by simp only [List.length_map, σ.length]; exact Nat.le_refl target)]
  simp only [List.length_map, σ.length, Nat.sub_self, List.getElem_cons_zero]

@[simp] theorem ScopedSubst.applyExpr_id {width : Nat} (e : ScopedExpr width) :
    (ScopedSubst.id width).applyExpr e = e := by
  apply ScopedExpr.ext
  have images : ∀ j, j < width → (ScopedSubst.id width).image j = Expr.field j := by
    intro j bound
    exact (ScopedSubst.image_lookup (ScopedSubst.id width) ⟨j, bound⟩).trans
      (ScopedSubst.lookup_id width ⟨j, bound⟩)
  exact (Expr.subst_congr rfl images e.raw e.scoped).trans (Expr.subst_id e.raw)

@[simp] theorem ScopedSubst.applyPlan_id {width : Nat} (q : ScopedPlan width) :
    (ScopedSubst.id width).applyPlan q = q := by
  apply ScopedPlan.ext
  have images : ∀ j, j < width → (ScopedSubst.id width).image j = Expr.field j := by
    intro j bound
    exact (ScopedSubst.image_lookup (ScopedSubst.id width) ⟨j, bound⟩).trans
      (ScopedSubst.lookup_id width ⟨j, bound⟩)
  exact (EqPlan.subst_congr rfl images q.raw q.scoped).trans (EqPlan.subst_id q.raw)

theorem ScopedSubst.applyExpr_comp {source middle target : Nat}
    (σ : ScopedSubst source middle) (τ : ScopedSubst middle target) (e : ScopedExpr target) :
    (σ.comp τ).applyExpr e = σ.applyExpr (τ.applyExpr e) := by
  apply ScopedExpr.ext
  have images : ∀ j, j < target → (σ.comp τ).image j =
      (τ.image j).subst σ.root.raw σ.image := by
    intro j bound
    rw [ScopedSubst.image_lookup (σ.comp τ) ⟨j, bound⟩, ScopedSubst.lookup_comp,
      ScopedSubst.applyExpr_raw, ScopedSubst.image_lookup τ ⟨j, bound⟩]
  exact (Expr.subst_congr rfl images e.raw e.scoped).trans
    (Expr.subst_fusion τ.root.raw σ.root.raw τ.image σ.image e.raw).symm

theorem ScopedSubst.applyPlan_comp {source middle target : Nat}
    (σ : ScopedSubst source middle) (τ : ScopedSubst middle target) (q : ScopedPlan target) :
    (σ.comp τ).applyPlan q = σ.applyPlan (τ.applyPlan q) := by
  apply ScopedPlan.ext
  have images : ∀ j, j < target → (σ.comp τ).image j =
      (τ.image j).subst σ.root.raw σ.image := by
    intro j bound
    rw [ScopedSubst.image_lookup (σ.comp τ) ⟨j, bound⟩, ScopedSubst.lookup_comp,
      ScopedSubst.applyExpr_raw, ScopedSubst.image_lookup τ ⟨j, bound⟩]
  exact (EqPlan.subst_congr rfl images q.raw q.scoped).trans
    (EqPlan.subst_fusion τ.root.raw σ.root.raw τ.image σ.image q.raw).symm

@[simp] theorem ScopedSubst.id_comp {source target : Nat} (σ : ScopedSubst source target) :
    (ScopedSubst.id source).comp σ = σ := by
  apply ScopedSubst.ext
  · exact congrArg ScopedExpr.raw (ScopedSubst.applyExpr_id σ.root)
  · intro j
    simp only [ScopedSubst.lookup_comp, ScopedSubst.applyExpr_id]

@[simp] theorem ScopedSubst.comp_id {source target : Nat} (σ : ScopedSubst source target) :
    σ.comp (ScopedSubst.id target) = σ := by
  apply ScopedSubst.ext
  · rfl
  · intro j
    simp only [ScopedSubst.lookup_comp, ScopedSubst.applyExpr_raw, ScopedSubst.lookup_id,
      Expr.subst, ScopedSubst.image_lookup]

theorem ScopedSubst.comp_assoc {first second third fourth : Nat}
    (σ : ScopedSubst first second) (τ : ScopedSubst second third)
    (υ : ScopedSubst third fourth) : (σ.comp τ).comp υ = σ.comp (τ.comp υ) := by
  apply ScopedSubst.ext
  · exact congrArg ScopedExpr.raw (ScopedSubst.applyExpr_comp σ τ υ.root)
  · intro j
    simp only [ScopedSubst.lookup_comp, ScopedSubst.applyExpr_comp]

theorem ScopedSubst.applyExpr_lift_old {source target : Nat} (σ : ScopedSubst source target)
    (e : ScopedExpr target) :
    σ.lift.applyExpr (e.widen (Nat.le_succ target)) =
      (σ.applyExpr e).widen (Nat.le_succ source) := by
  apply ScopedExpr.ext
  have images : ∀ j, j < target → σ.lift.image j = σ.image j := by
    intro j bound
    rw [ScopedSubst.image_lookup σ.lift ⟨j, Nat.lt_succ_of_lt bound⟩,
      ScopedSubst.lookup_lift_old σ ⟨j, bound⟩, ScopedSubst.image_lookup σ ⟨j, bound⟩]
  exact Expr.subst_congr rfl images e.raw e.scoped

theorem ScopedSubst.applyPlan_lift_old {source target : Nat} (σ : ScopedSubst source target)
    (q : ScopedPlan target) :
    σ.lift.applyPlan (q.widen (Nat.le_succ target)) =
      (σ.applyPlan q).widen (Nat.le_succ source) := by
  apply ScopedPlan.ext
  have images : ∀ j, j < target → σ.lift.image j = σ.image j := by
    intro j bound
    rw [ScopedSubst.image_lookup σ.lift ⟨j, Nat.lt_succ_of_lt bound⟩,
      ScopedSubst.lookup_lift_old σ ⟨j, bound⟩, ScopedSubst.image_lookup σ ⟨j, bound⟩]
  exact EqPlan.subst_congr rfl images q.raw q.scoped

theorem ScopedSubst.applyExpr_lift_fresh {source target : Nat} (σ : ScopedSubst source target) :
    σ.lift.applyExpr ⟨.field target, by simp [Expr.Scoped, Expr.scope]⟩ =
      ⟨.field source, by simp [Expr.Scoped, Expr.scope]⟩ := by
  apply ScopedExpr.ext
  exact (ScopedSubst.image_lookup σ.lift ⟨target, Nat.lt_succ_self target⟩).trans
    (ScopedSubst.lookup_lift_fresh σ)

@[simp] theorem ScopedSubst.lift_id (width : Nat) :
    (ScopedSubst.id width).lift = ScopedSubst.id (width + 1) := by
  apply ScopedSubst.ext
  · rfl
  · intro j
    by_cases old : j.val < width
    · exact (ScopedSubst.lookup_lift_old (ScopedSubst.id width) ⟨j.val, old⟩).trans
        ((ScopedSubst.lookup_id width ⟨j.val, old⟩).trans
          (ScopedSubst.lookup_id (width + 1) j).symm)
    · have value : j.val = width := by omega
      have index : j = ⟨width, Nat.lt_succ_self width⟩ := Fin.ext value
      rw [index, ScopedSubst.lookup_lift_fresh, ScopedSubst.lookup_id]

theorem ScopedSubst.lift_comp {source middle target : Nat}
    (σ : ScopedSubst source middle) (τ : ScopedSubst middle target) :
    σ.lift.comp τ.lift = (σ.comp τ).lift := by
  apply ScopedSubst.ext
  · exact congrArg ScopedExpr.raw (ScopedSubst.applyExpr_lift_old σ τ.root)
  · intro j
    by_cases old : j.val < target
    · let index : Fin target := ⟨j.val, old⟩
      have oldLookup : τ.lift.lookup j = (τ.lookup index).widen (Nat.le_succ middle) :=
        ScopedExpr.ext (ScopedSubst.lookup_lift_old τ index)
      calc
        ((σ.lift.comp τ.lift).lookup j).raw =
            (σ.lift.applyExpr ((τ.lookup index).widen (Nat.le_succ middle))).raw := by
          rw [ScopedSubst.lookup_comp, oldLookup]
        _ = (σ.applyExpr (τ.lookup index)).raw :=
          congrArg ScopedExpr.raw (ScopedSubst.applyExpr_lift_old σ (τ.lookup index))
        _ = ((σ.comp τ).lookup index).raw :=
          (congrArg ScopedExpr.raw (ScopedSubst.lookup_comp σ τ index)).symm
        _ = ((σ.comp τ).lift.lookup j).raw :=
          (ScopedSubst.lookup_lift_old (σ.comp τ) index).symm
    · have value : j.val = target := by omega
      have index : j = ⟨target, Nat.lt_succ_self target⟩ := Fin.ext value
      rw [index]
      simp only [ScopedSubst.lookup_comp, ScopedSubst.applyExpr_raw,
        ScopedSubst.lookup_lift_fresh, Expr.subst]
      exact (ScopedSubst.image_lookup σ.lift ⟨middle, Nat.lt_succ_self middle⟩).trans
        (ScopedSubst.lookup_lift_fresh σ)

end Minerva.Affect.DependentCode

/-- info: 'Minerva.Affect.DependentCode.Expr.subst' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Expr.subst
/-- info: 'Minerva.Affect.DependentCode.EqPlan.subst' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.EqPlan.subst
/-- info: 'Minerva.Affect.DependentCode.Expr.subst_id' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Expr.subst_id
/-- info: 'Minerva.Affect.DependentCode.EqPlan.subst_id' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.EqPlan.subst_id
/-- info: 'Minerva.Affect.DependentCode.Expr.subst_fusion' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Expr.subst_fusion
/-- info: 'Minerva.Affect.DependentCode.EqPlan.subst_fusion' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.EqPlan.subst_fusion
/-- info: 'Minerva.Affect.DependentCode.Expr.subst_scope' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Expr.subst_scope
/-- info: 'Minerva.Affect.DependentCode.EqPlan.subst_scope' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.EqPlan.subst_scope
/-- info: 'Minerva.Affect.DependentCode.Expr.subst_congr' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Expr.subst_congr
/-- info: 'Minerva.Affect.DependentCode.EqPlan.subst_congr' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.EqPlan.subst_congr
/-- info: 'Minerva.Affect.DependentCode.ScopedSubst' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScopedSubst
/-- info: 'Minerva.Affect.DependentCode.ScopedSubst.lookup' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScopedSubst.lookup
/-- info: 'Minerva.Affect.DependentCode.ScopedSubst.image' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScopedSubst.image
/-- info: 'Minerva.Affect.DependentCode.ScopedSubst.image_scoped' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScopedSubst.image_scoped
/-- info: 'Minerva.Affect.DependentCode.ScopedSubst.image_out_of_range' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScopedSubst.image_out_of_range
/-- info: 'Minerva.Affect.DependentCode.ScopedSubst.applyExpr' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScopedSubst.applyExpr
/-- info: 'Minerva.Affect.DependentCode.ScopedSubst.applyPlan' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScopedSubst.applyPlan
/-- info: 'Minerva.Affect.DependentCode.ScopedSubst.id' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScopedSubst.id
/-- info: 'Minerva.Affect.DependentCode.ScopedSubst.comp' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScopedSubst.comp
/-- info: 'Minerva.Affect.DependentCode.ScopedSubst.lift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScopedSubst.lift
/-- info: 'Minerva.Affect.DependentCode.ScopedSubst.ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScopedSubst.ext
/-- info: 'Minerva.Affect.DependentCode.ScopedSubst.image_lookup' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScopedSubst.image_lookup
/-- info: 'Minerva.Affect.DependentCode.ScopedSubst.applyExpr_raw' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScopedSubst.applyExpr_raw
/-- info: 'Minerva.Affect.DependentCode.ScopedSubst.applyPlan_raw' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScopedSubst.applyPlan_raw
/-- info: 'Minerva.Affect.DependentCode.ScopedSubst.lookup_id' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScopedSubst.lookup_id
/-- info: 'Minerva.Affect.DependentCode.ScopedSubst.lookup_comp' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScopedSubst.lookup_comp
/-- info: 'Minerva.Affect.DependentCode.ScopedSubst.lookup_lift_old' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScopedSubst.lookup_lift_old
/-- info: 'Minerva.Affect.DependentCode.ScopedSubst.lookup_lift_fresh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScopedSubst.lookup_lift_fresh
/-- info: 'Minerva.Affect.DependentCode.ScopedSubst.applyExpr_id' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScopedSubst.applyExpr_id
/-- info: 'Minerva.Affect.DependentCode.ScopedSubst.applyPlan_id' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScopedSubst.applyPlan_id
/-- info: 'Minerva.Affect.DependentCode.ScopedSubst.applyExpr_comp' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScopedSubst.applyExpr_comp
/-- info: 'Minerva.Affect.DependentCode.ScopedSubst.applyPlan_comp' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScopedSubst.applyPlan_comp
/-- info: 'Minerva.Affect.DependentCode.ScopedSubst.id_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScopedSubst.id_comp
/-- info: 'Minerva.Affect.DependentCode.ScopedSubst.comp_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScopedSubst.comp_id
/-- info: 'Minerva.Affect.DependentCode.ScopedSubst.comp_assoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScopedSubst.comp_assoc
/-- info: 'Minerva.Affect.DependentCode.ScopedSubst.applyExpr_lift_old' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScopedSubst.applyExpr_lift_old
/-- info: 'Minerva.Affect.DependentCode.ScopedSubst.applyPlan_lift_old' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScopedSubst.applyPlan_lift_old
/-- info: 'Minerva.Affect.DependentCode.ScopedSubst.applyExpr_lift_fresh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScopedSubst.applyExpr_lift_fresh
/-- info: 'Minerva.Affect.DependentCode.ScopedSubst.lift_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScopedSubst.lift_id
/-- info: 'Minerva.Affect.DependentCode.ScopedSubst.lift_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScopedSubst.lift_comp
