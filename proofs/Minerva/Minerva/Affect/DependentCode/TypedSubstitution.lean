import Minerva.Affect.DependentCode.Formation
import Minerva.Affect.DependentCode.Substitution

/-! Typing certificates attach to the existing finite substitution table. -/

namespace Minerva.Affect.DependentCode

def JSort.subst (sort : JSort) (rootImage : Expr) (image : Nat → Expr) : JSort :=
  match sort with
  | .read sort => .read sort
  | .value family origin => .value family (origin.subst rootImage image)

def Node.subst (node : Node) (rootImage : Expr) (image : Nat → Expr) : Node :=
  match node with
  | .operation expression => .operation (expression.subst rootImage image)
  | .equality plan => .equality (plan.subst rootImage image)

def Statement.subst (statement : Statement) (rootImage : Expr) (image : Nat → Expr) : Statement :=
  match statement with
  | .has sort => .has (sort.subst rootImage image)
  | .equal sort left right => .equal sort (left.subst rootImage image) (right.subst rootImage image)

@[simp] theorem JSort.subst_id (sort : JSort) : sort.subst .root Expr.field = sort := by
  cases sort <;> simp only [JSort.subst, Expr.subst_id]

@[simp] theorem Node.subst_id (node : Node) : node.subst .root Expr.field = node := by
  cases node <;> simp only [Node.subst, Expr.subst_id, EqPlan.subst_id]

@[simp] theorem Statement.subst_id (statement : Statement) :
    statement.subst .root Expr.field = statement := by
  cases statement <;> simp only [Statement.subst, JSort.subst_id, Expr.subst_id]

theorem JSort.subst_fusion (firstRoot secondRoot : Expr) (first second : Nat → Expr)
    (sort : JSort) :
    (sort.subst firstRoot first).subst secondRoot second =
      sort.subst (firstRoot.subst secondRoot second)
        (fun j => (first j).subst secondRoot second) := by
  cases sort <;> simp only [JSort.subst, Expr.subst_fusion]

theorem Node.subst_fusion (firstRoot secondRoot : Expr) (first second : Nat → Expr)
    (node : Node) :
    (node.subst firstRoot first).subst secondRoot second =
      node.subst (firstRoot.subst secondRoot second)
        (fun j => (first j).subst secondRoot second) := by
  cases node <;> simp only [Node.subst, Expr.subst_fusion, EqPlan.subst_fusion]

theorem Statement.subst_fusion (firstRoot secondRoot : Expr) (first second : Nat → Expr)
    (statement : Statement) :
    (statement.subst firstRoot first).subst secondRoot second =
      statement.subst (firstRoot.subst secondRoot second)
        (fun j => (first j).subst secondRoot second) := by
  cases statement <;> simp only [Statement.subst, JSort.subst_fusion, Expr.subst_fusion]

/-- Evidence checks the owned images; it does not choose replacement expressions. -/
structure TypedSubst (source target : Context) where
  data : ScopedSubst source.length target.length
  sourceFormed : CtxOK source
  targetFormed : CtxOK target
  rootTyping : Has source data.root.raw (.read .tri)
  fieldTyping : ∀ (j : Nat) (f : Family) (r : Expr), target[j]? = some ⟨f, r⟩ →
    Has source (data.image j) (.value f (r.subst data.root.raw data.image))

def TypedSubst.applyDerivation {source target : Context} {node : Node} {statement : Statement}
    (σ : TypedSubst source target) :
    Derivation target node statement →
      Derivation source (node.subst σ.data.root.raw σ.data.image)
        (statement.subst σ.data.root.raw σ.data.image)
  | .root => σ.rootTyping
  | .tri d => .tri d
  | .bit b => .bit b
  | .ordinalConst d child bounded => .ordinalConst d child bounded
  | .pair left right => .pair (σ.applyDerivation left) (σ.applyDerivation right)
  | .fst paired => .fst (σ.applyDerivation paired)
  | .snd paired => .snd (σ.applyDerivation paired)
  | .field lookup _ => σ.fieldTyping _ _ _ lookup
  | .pack origin value => .pack (σ.applyDerivation origin) (σ.applyDerivation value)
  | .ordinalZero origin => .ordinalZero (σ.applyDerivation origin)
  | .ordinalLast origin => .ordinalLast (σ.applyDerivation origin)
  | .bitsFill origin bitProof => .bitsFill (σ.applyDerivation origin) (σ.applyDerivation bitProof)
  | .bitsPattern origin head rest =>
      .bitsPattern (σ.applyDerivation origin) (σ.applyDerivation head) (σ.applyDerivation rest)
  | .convert value plan => .convert (σ.applyDerivation value) (σ.applyDerivation plan)
  | .refl endpoint => .refl (σ.applyDerivation endpoint)
  | .fstPair left right => .fstPair (σ.applyDerivation left) (σ.applyDerivation right)
  | .symm plan => .symm (σ.applyDerivation plan)
  | .trans first second => .trans (σ.applyDerivation first) (σ.applyDerivation second)

def TypedSubst.applyHas {source target : Context} {e : Expr} {sort : JSort}
    (σ : TypedSubst source target) (h : Has target e sort) :
    Has source (e.subst σ.data.root.raw σ.data.image) (sort.subst σ.data.root.raw σ.data.image) :=
  σ.applyDerivation h

def TypedSubst.applyEq {source target : Context} {sort : ReadSort} {a b : Expr} {q : EqPlan}
    (σ : TypedSubst source target) (h : EqDeriv target sort a b q) :
    EqDeriv source sort (a.subst σ.data.root.raw σ.data.image)
      (b.subst σ.data.root.raw σ.data.image) (q.subst σ.data.root.raw σ.data.image) :=
  σ.applyDerivation h

@[simp] theorem TypedSubst.applyHas_toScoped {source target : Context} {e : Expr} {sort : JSort}
    (σ : TypedSubst source target) (h : Has target e sort) :
    (σ.applyHas h).toScoped = σ.data.applyExpr h.toScoped := ScopedExpr.ext rfl

@[simp] theorem TypedSubst.applyEq_toScoped {source target : Context}
    {sort : ReadSort} {a b : Expr} {q : EqPlan}
    (σ : TypedSubst source target) (h : EqDeriv target sort a b q) :
    (σ.applyEq h).toScoped = σ.data.applyPlan h.toScoped := ScopedPlan.ext rfl

private theorem typed_lookup_bound {ctx : Context} {j : Nat} {declaration : FieldDecl}
    (lookup : ctx[j]? = some declaration) : j < ctx.length := by
  induction ctx generalizing j with
  | nil => simp at lookup
  | cons head tail ih =>
    cases j with
    | zero => simp
    | succ j => exact Nat.succ_lt_succ (ih (by simpa using lookup))

def TypedSubst.id {ctx : Context} (formed : CtxOK ctx) : TypedSubst ctx ctx where
  data := ScopedSubst.id ctx.length
  sourceFormed := formed
  targetFormed := formed
  rootTyping := .root
  fieldTyping j f r lookup := by
    have bound := typed_lookup_bound lookup
    have imageEq : (ScopedSubst.id ctx.length).image j = .field j :=
      (ScopedSubst.image_lookup (ScopedSubst.id ctx.length) ⟨j, bound⟩).trans
        (ScopedSubst.lookup_id ctx.length ⟨j, bound⟩)
    have bounded : r.Scoped ctx.length :=
      Expr.scoped_mono (Nat.le_of_lt bound) r (formed.origin_scoped lookup)
    have originEq : r.subst (ScopedSubst.id ctx.length).root.raw
        (ScopedSubst.id ctx.length).image = r :=
      congrArg ScopedExpr.raw (ScopedSubst.applyExpr_id (⟨r, bounded⟩ : ScopedExpr ctx.length))
    rw [imageEq, originEq]
    exact .field lookup (formed.originRead lookup)

private theorem composed_image {source middle target : Nat}
    (σ : ScopedSubst source middle) (τ : ScopedSubst middle target) (j : Nat) (bound : j < target) :
    (σ.comp τ).image j = (τ.image j).subst σ.root.raw σ.image := by
  rw [ScopedSubst.image_lookup (σ.comp τ) ⟨j, bound⟩, ScopedSubst.lookup_comp,
    ScopedSubst.applyExpr_raw, ScopedSubst.image_lookup τ ⟨j, bound⟩]

/-- Composition applies the inner table first and preserves each declared origin. -/
def TypedSubst.comp {source middle target : Context}
    (σ : TypedSubst source middle) (τ : TypedSubst middle target) : TypedSubst source target where
  data := σ.data.comp τ.data
  sourceFormed := σ.sourceFormed
  targetFormed := τ.targetFormed
  rootTyping := σ.applyHas τ.rootTyping
  fieldTyping j f r lookup := by
    have bound := typed_lookup_bound lookup
    have bounded : r.Scoped target.length :=
      Expr.scoped_mono (Nat.le_of_lt bound) r (τ.targetFormed.origin_scoped lookup)
    have originEq : r.subst (σ.data.comp τ.data).root.raw (σ.data.comp τ.data).image =
        (r.subst τ.data.root.raw τ.data.image).subst σ.data.root.raw σ.data.image :=
      congrArg ScopedExpr.raw (ScopedSubst.applyExpr_comp σ.data τ.data ⟨r, bounded⟩)
    rw [composed_image σ.data τ.data j bound, originEq]
    exact σ.applyHas (τ.fieldTyping j f r lookup)

@[simp] theorem TypedSubst.id_data {ctx : Context} (formed : CtxOK ctx) :
    (TypedSubst.id formed).data = ScopedSubst.id ctx.length := rfl

@[simp] theorem TypedSubst.comp_data {source middle target : Context}
    (σ : TypedSubst source middle) (τ : TypedSubst middle target) :
    (σ.comp τ).data = σ.data.comp τ.data := rfl

@[simp] theorem TypedSubst.applyHas_id_raw {ctx : Context} {e : Expr} {sort : JSort}
    (formed : CtxOK ctx) (h : Has ctx e sort) :
    ((TypedSubst.id formed).applyHas h).toScoped.raw = e := by
  exact congrArg ScopedExpr.raw (ScopedSubst.applyExpr_id h.toScoped)

@[simp] theorem TypedSubst.applyEq_id_raw {ctx : Context} {sort : ReadSort} {a b : Expr} {q : EqPlan}
    (formed : CtxOK ctx) (h : EqDeriv ctx sort a b q) :
    ((TypedSubst.id formed).applyEq h).toScoped.raw = q := by
  exact congrArg ScopedPlan.raw (ScopedSubst.applyPlan_id h.toScoped)

theorem TypedSubst.applyHas_comp_toScoped {source middle target : Context} {e : Expr} {sort : JSort}
    (σ : TypedSubst source middle) (τ : TypedSubst middle target) (h : Has target e sort) :
    ((σ.comp τ).applyHas h).toScoped = (σ.applyHas (τ.applyHas h)).toScoped := by
  rw [TypedSubst.applyHas_toScoped, TypedSubst.applyHas_toScoped,
    TypedSubst.applyHas_toScoped, TypedSubst.comp_data, ScopedSubst.applyExpr_comp]

theorem TypedSubst.applyEq_comp_toScoped {source middle target : Context}
    {sort : ReadSort} {a b : Expr} {q : EqPlan}
    (σ : TypedSubst source middle) (τ : TypedSubst middle target) (h : EqDeriv target sort a b q) :
    ((σ.comp τ).applyEq h).toScoped = (σ.applyEq (τ.applyEq h)).toScoped := by
  rw [TypedSubst.applyEq_toScoped, TypedSubst.applyEq_toScoped,
    TypedSubst.applyEq_toScoped, TypedSubst.comp_data, ScopedSubst.applyPlan_comp]

@[simp] theorem TypedSubst.id_comp_data {source target : Context} (σ : TypedSubst source target) :
    ((TypedSubst.id σ.sourceFormed).comp σ).data = σ.data := ScopedSubst.id_comp σ.data

@[simp] theorem TypedSubst.comp_id_data {source target : Context} (σ : TypedSubst source target) :
    (σ.comp (TypedSubst.id σ.targetFormed)).data = σ.data := ScopedSubst.comp_id σ.data

theorem TypedSubst.comp_assoc_data {first second third fourth : Context}
    (σ : TypedSubst first second) (τ : TypedSubst second third) (υ : TypedSubst third fourth) :
    ((σ.comp τ).comp υ).data = (σ.comp (τ.comp υ)).data :=
  ScopedSubst.comp_assoc σ.data τ.data υ.data

private theorem jSort_subst_congr {width : Nat} {firstRoot secondRoot : Expr}
    {first second : Nat → Expr} (roots : firstRoot = secondRoot)
    (images : ∀ j, j < width → first j = second j) (sort : JSort) (bounded : sort.Scoped width) :
    sort.subst firstRoot first = sort.subst secondRoot second := by
  cases sort with
  | read _ => rfl
  | value family origin =>
    exact congrArg (JSort.value family) (Expr.subst_congr roots images origin bounded)

private theorem node_subst_congr {width : Nat} {firstRoot secondRoot : Expr}
    {first second : Nat → Expr} (roots : firstRoot = secondRoot)
    (images : ∀ j, j < width → first j = second j) (node : Node) (bounded : node.Scoped width) :
    node.subst firstRoot first = node.subst secondRoot second := by
  cases node with
  | operation expression =>
    exact congrArg Node.operation (Expr.subst_congr roots images expression bounded)
  | equality plan => exact congrArg Node.equality (EqPlan.subst_congr roots images plan bounded)

private theorem statement_subst_congr {width : Nat} {firstRoot secondRoot : Expr}
    {first second : Nat → Expr} (roots : firstRoot = secondRoot)
    (images : ∀ j, j < width → first j = second j)
    (statement : Statement) (bounded : statement.Scoped width) :
    statement.subst firstRoot first = statement.subst secondRoot second := by
  cases statement with
  | has sort => exact congrArg Statement.has (jSort_subst_congr roots images sort bounded)
  | equal sort left right =>
    exact congrArg₂ (Statement.equal sort) (Expr.subst_congr roots images left bounded.1)
      (Expr.subst_congr roots images right bounded.2)

/-- Finite identity agrees on both the operation and its raw-indexed statement. -/
theorem TypedSubst.id_indices {ctx : Context} {node : Node} {statement : Statement}
    (formed : CtxOK ctx) (h : Derivation ctx node statement) :
    node.subst (TypedSubst.id formed).data.root.raw (TypedSubst.id formed).data.image = node ∧
      statement.subst (TypedSubst.id formed).data.root.raw (TypedSubst.id formed).data.image =
        statement := by
  have images : ∀ j, j < ctx.length → (TypedSubst.id formed).data.image j = Expr.field j := by
    intro j bound
    exact (ScopedSubst.image_lookup (ScopedSubst.id ctx.length) ⟨j, bound⟩).trans
      (ScopedSubst.lookup_id ctx.length ⟨j, bound⟩)
  exact ⟨(node_subst_congr rfl images node (Derivation.scoped h).1).trans (Node.subst_id node),
    (statement_subst_congr rfl images statement (Derivation.scoped h).2).trans
      (Statement.subst_id statement)⟩

/-- Finite fusion agrees on origins, equality endpoints and operation metadata together. -/
theorem TypedSubst.comp_indices {source middle target : Context} {node : Node} {statement : Statement}
    (σ : TypedSubst source middle) (τ : TypedSubst middle target)
    (h : Derivation target node statement) :
    node.subst (σ.comp τ).data.root.raw (σ.comp τ).data.image =
        (node.subst τ.data.root.raw τ.data.image).subst σ.data.root.raw σ.data.image ∧
      statement.subst (σ.comp τ).data.root.raw (σ.comp τ).data.image =
        (statement.subst τ.data.root.raw τ.data.image).subst σ.data.root.raw σ.data.image := by
  have roots : (σ.comp τ).data.root.raw = τ.data.root.raw.subst σ.data.root.raw σ.data.image := rfl
  have images : ∀ j, j < target.length → (σ.comp τ).data.image j =
      (τ.data.image j).subst σ.data.root.raw σ.data.image := composed_image σ.data τ.data
  exact ⟨(node_subst_congr roots images node (Derivation.scoped h).1).trans
      (Node.subst_fusion τ.data.root.raw σ.data.root.raw τ.data.image σ.data.image node).symm,
    (statement_subst_congr roots images statement (Derivation.scoped h).2).trans
      (Statement.subst_fusion τ.data.root.raw σ.data.root.raw τ.data.image σ.data.image statement).symm⟩

private def retagData {source target nextSource nextTarget : Nat}
    (sourceEq : source = nextSource) (targetEq : target = nextTarget)
    (data : ScopedSubst source target) : ScopedSubst nextSource nextTarget := by
  cases sourceEq
  cases targetEq
  exact data

private theorem retagData_root {source target nextSource nextTarget : Nat}
    (sourceEq : source = nextSource) (targetEq : target = nextTarget)
    (data : ScopedSubst source target) :
    (retagData sourceEq targetEq data).root.raw = data.root.raw := by
  cases sourceEq
  cases targetEq
  rfl

private theorem retagData_image {source target nextSource nextTarget : Nat}
    (sourceEq : source = nextSource) (targetEq : target = nextTarget)
    (data : ScopedSubst source target) (j : Nat) :
    (retagData sourceEq targetEq data).image j = data.image j := by
  cases sourceEq
  cases targetEq
  rfl

private theorem retagData_heq {source target nextSource nextTarget : Nat}
    (sourceEq : source = nextSource) (targetEq : target = nextTarget)
    (data : ScopedSubst source target) : HEq (retagData sourceEq targetEq data) data := by
  cases sourceEq
  cases targetEq
  rfl

/- Retagging changes only the proved append lengths of the existing table lift. -/
private def liftedData {source target : Context} (σ : TypedSubst source target) (f : Family) (r : Expr) :
    ScopedSubst (source ++ [(⟨f, r.subst σ.data.root.raw σ.data.image⟩ : FieldDecl)]).length
      (target ++ [(⟨f, r⟩ : FieldDecl)]).length :=
  retagData (by simp only [List.length_append, List.length_singleton])
    (by simp only [List.length_append, List.length_singleton]) σ.data.lift

private theorem liftedData_root {source target : Context}
    (σ : TypedSubst source target) (f : Family) (r : Expr) :
    (liftedData σ f r).root.raw = σ.data.root.raw :=
  (retagData_root _ _ σ.data.lift).trans rfl

private theorem liftedData_old {source target : Context}
    (σ : TypedSubst source target) (f : Family) (r : Expr) (j : Nat) (bound : j < target.length) :
    (liftedData σ f r).image j = σ.data.image j := by
  rw [liftedData, retagData_image, ScopedSubst.image_lookup σ.data.lift
    ⟨j, Nat.lt_succ_of_lt bound⟩, ScopedSubst.lookup_lift_old σ.data ⟨j, bound⟩,
    ScopedSubst.image_lookup σ.data ⟨j, bound⟩]

private theorem liftedData_fresh {source target : Context}
    (σ : TypedSubst source target) (f : Family) (r : Expr) :
    (liftedData σ f r).image target.length = .field source.length := by
  rw [liftedData, retagData_image, ScopedSubst.image_lookup σ.data.lift
    ⟨target.length, Nat.lt_succ_self target.length⟩, ScopedSubst.lookup_lift_fresh]

private theorem liftedData_origin {source target : Context}
    (σ : TypedSubst source target) (f : Family) (r : Expr) (e : Expr) (bounded : e.Scoped target.length) :
    e.subst (liftedData σ f r).root.raw (liftedData σ f r).image =
      e.subst σ.data.root.raw σ.data.image :=
  Expr.subst_congr (liftedData_root σ f r) (liftedData_old σ f r) e bounded

private theorem typed_lookup_append_old (ctx suffix : Context) (j : Nat) (bound : j < ctx.length) :
    (ctx ++ suffix)[j]? = ctx[j]? := by
  induction ctx generalizing j with
  | nil => simp at bound
  | cons head tail ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih j (Nat.lt_of_succ_lt_succ bound)

private theorem typed_lookup_append_fresh (ctx : Context) (declaration : FieldDecl) :
    (ctx ++ [declaration])[ctx.length]? = some declaration := by
  induction ctx with
  | nil => rfl
  | cons head tail ih => exact ih

/-- A fresh target field maps to the fresh source field at its mapped origin. -/
def TypedSubst.lift {source target : Context} (σ : TypedSubst source target)
    (f : Family) (r : Expr) (origin : Has target r (.read f.domain)) :
    TypedSubst (source ++ [⟨f, r.subst σ.data.root.raw σ.data.image⟩])
      (target ++ [⟨f, r⟩]) where
  data := liftedData σ f r
  sourceFormed := .append σ.sourceFormed (σ.applyHas origin)
  targetFormed := .append σ.targetFormed origin
  rootTyping := by
    rw [liftedData_root]
    exact σ.rootTyping.weaken_append [⟨f, r.subst σ.data.root.raw σ.data.image⟩]
  fieldTyping j fieldFamily fieldOrigin lookup := by
    by_cases old : j < target.length
    · have priorLookup : target[j]? = some ⟨fieldFamily, fieldOrigin⟩ :=
        (typed_lookup_append_old target [⟨f, r⟩] j old).symm.trans lookup
      have prefixScoped : fieldOrigin.Scoped j := σ.targetFormed.origin_scoped priorLookup
      have originEq :
          fieldOrigin.subst (liftedData σ f r).root.raw (liftedData σ f r).image =
            fieldOrigin.subst σ.data.root.raw σ.data.image :=
        Expr.subst_congr (liftedData_root σ f r)
          (fun k bound => liftedData_old σ f r k (Nat.lt_trans bound old)) fieldOrigin prefixScoped
      rw [liftedData_old σ f r j old, originEq]
      exact (σ.fieldTyping j fieldFamily fieldOrigin priorLookup).weaken_append
        [⟨f, r.subst σ.data.root.raw σ.data.image⟩]
    · have fresh : j = target.length := by
        have bound := typed_lookup_bound lookup
        simp only [List.length_append, List.length_singleton] at bound
        omega
      subst j
      have same : (⟨f, r⟩ : FieldDecl) = ⟨fieldFamily, fieldOrigin⟩ :=
        Option.some.inj ((typed_lookup_append_fresh target ⟨f, r⟩).symm.trans lookup)
      have familySame : fieldFamily = f := (congrArg FieldDecl.family same).symm
      have originSame : fieldOrigin = r := (congrArg FieldDecl.origin same).symm
      subst fieldFamily
      subst fieldOrigin
      rw [liftedData_fresh, liftedData_origin σ f r r origin.scoped]
      exact .field (typed_lookup_append_fresh source ⟨f, r.subst σ.data.root.raw σ.data.image⟩)
        ((σ.applyHas origin).weaken_append [⟨f, r.subst σ.data.root.raw σ.data.image⟩])

/-- Heterogeneous equality accounts only for the context-length casts. -/
theorem TypedSubst.lift_data {source target : Context} (σ : TypedSubst source target)
    (f : Family) (r : Expr) (origin : Has target r (.read f.domain)) :
    HEq (σ.lift f r origin).data σ.data.lift := retagData_heq _ _ σ.data.lift

@[simp] theorem TypedSubst.lift_root_raw {source target : Context} (σ : TypedSubst source target)
    (f : Family) (r : Expr) (origin : Has target r (.read f.domain)) :
    (σ.lift f r origin).data.root.raw = σ.data.root.raw := liftedData_root σ f r

theorem TypedSubst.lift_image_old {source target : Context} (σ : TypedSubst source target)
    (f : Family) (r : Expr) (origin : Has target r (.read f.domain))
    (j : Nat) (bound : j < target.length) :
    (σ.lift f r origin).data.image j = σ.data.image j := liftedData_old σ f r j bound

@[simp] theorem TypedSubst.lift_image_fresh {source target : Context} (σ : TypedSubst source target)
    (f : Family) (r : Expr) (origin : Has target r (.read f.domain)) :
    (σ.lift f r origin).data.image target.length = .field source.length := liftedData_fresh σ f r

theorem TypedSubst.lift_origin {source target : Context} (σ : TypedSubst source target)
    (f : Family) (r : Expr) (origin : Has target r (.read f.domain)) :
    r.subst (σ.lift f r origin).data.root.raw (σ.lift f r origin).data.image =
      r.subst σ.data.root.raw σ.data.image := liftedData_origin σ f r r origin.scoped

def TypedSubst.lift_fresh_typing {source target : Context} (σ : TypedSubst source target)
    (f : Family) (r : Expr) (origin : Has target r (.read f.domain)) :
    Has (source ++ [⟨f, r.subst σ.data.root.raw σ.data.image⟩]) (.field source.length)
      (.value f (r.subst σ.data.root.raw σ.data.image)) := by
  have typed := (σ.lift f r origin).fieldTyping target.length f r
    (typed_lookup_append_fresh target ⟨f, r⟩)
  rw [TypedSubst.lift_image_fresh, TypedSubst.lift_origin] at typed
  exact typed

end Minerva.Affect.DependentCode

/-- info: 'Minerva.Affect.DependentCode.JSort.subst' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.JSort.subst

/-- info: 'Minerva.Affect.DependentCode.Node.subst' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Node.subst

/-- info: 'Minerva.Affect.DependentCode.Statement.subst' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Statement.subst

/-- info: 'Minerva.Affect.DependentCode.JSort.subst_id' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.JSort.subst_id

/-- info: 'Minerva.Affect.DependentCode.Node.subst_id' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Node.subst_id

/-- info: 'Minerva.Affect.DependentCode.Statement.subst_id' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Statement.subst_id

/-- info: 'Minerva.Affect.DependentCode.JSort.subst_fusion' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.JSort.subst_fusion

/-- info: 'Minerva.Affect.DependentCode.Node.subst_fusion' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Node.subst_fusion

/-- info: 'Minerva.Affect.DependentCode.Statement.subst_fusion' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Statement.subst_fusion

/-- info: 'Minerva.Affect.DependentCode.TypedSubst' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedSubst

/-- info: 'Minerva.Affect.DependentCode.TypedSubst.applyDerivation' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedSubst.applyDerivation

/-- info: 'Minerva.Affect.DependentCode.TypedSubst.applyHas' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedSubst.applyHas

/-- info: 'Minerva.Affect.DependentCode.TypedSubst.applyEq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedSubst.applyEq

/-- info: 'Minerva.Affect.DependentCode.TypedSubst.applyHas_toScoped' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedSubst.applyHas_toScoped

/-- info: 'Minerva.Affect.DependentCode.TypedSubst.applyEq_toScoped' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedSubst.applyEq_toScoped

/-- info: 'Minerva.Affect.DependentCode.TypedSubst.id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedSubst.id

/-- info: 'Minerva.Affect.DependentCode.TypedSubst.comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedSubst.comp

/-- info: 'Minerva.Affect.DependentCode.TypedSubst.id_data' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedSubst.id_data

/-- info: 'Minerva.Affect.DependentCode.TypedSubst.comp_data' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedSubst.comp_data

/-- info: 'Minerva.Affect.DependentCode.TypedSubst.applyHas_id_raw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedSubst.applyHas_id_raw

/-- info: 'Minerva.Affect.DependentCode.TypedSubst.applyEq_id_raw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedSubst.applyEq_id_raw

/-- info: 'Minerva.Affect.DependentCode.TypedSubst.applyHas_comp_toScoped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedSubst.applyHas_comp_toScoped

/-- info: 'Minerva.Affect.DependentCode.TypedSubst.applyEq_comp_toScoped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedSubst.applyEq_comp_toScoped

/-- info: 'Minerva.Affect.DependentCode.TypedSubst.id_comp_data' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedSubst.id_comp_data

/-- info: 'Minerva.Affect.DependentCode.TypedSubst.comp_id_data' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedSubst.comp_id_data

/-- info: 'Minerva.Affect.DependentCode.TypedSubst.comp_assoc_data' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedSubst.comp_assoc_data

/-- info: 'Minerva.Affect.DependentCode.TypedSubst.id_indices' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedSubst.id_indices

/-- info: 'Minerva.Affect.DependentCode.TypedSubst.comp_indices' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedSubst.comp_indices

/-- info: 'Minerva.Affect.DependentCode.TypedSubst.lift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedSubst.lift

/-- info: 'Minerva.Affect.DependentCode.TypedSubst.lift_data' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedSubst.lift_data

/-- info: 'Minerva.Affect.DependentCode.TypedSubst.lift_root_raw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedSubst.lift_root_raw

/-- info: 'Minerva.Affect.DependentCode.TypedSubst.lift_image_old' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedSubst.lift_image_old

/-- info: 'Minerva.Affect.DependentCode.TypedSubst.lift_image_fresh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedSubst.lift_image_fresh

/-- info: 'Minerva.Affect.DependentCode.TypedSubst.lift_origin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedSubst.lift_origin

/-- info: 'Minerva.Affect.DependentCode.TypedSubst.lift_fresh_typing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedSubst.lift_fresh_typing
