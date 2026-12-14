import Minerva.Affect.DependentCode.Scope

/-! Formation uses raw declarations; scope is a derived bound, not a typing premise. -/

namespace Minerva.Affect.DependentCode

inductive Node where
  | operation (expression : Expr)
  | equality (plan : EqPlan)

inductive Statement where
  | has (sort : JSort)
  | equal (sort : ReadSort) (left right : Expr)

/-- All indices and certificates concern previously defined raw data. -/
inductive Derivation (ctx : Context) : Node → Statement → Type where
  | root : Derivation ctx (.operation .root) (.has (.read .tri))
  | tri (d : Tri) : Derivation ctx (.operation (.tri d)) (.has (.read .tri))
  | bit (b : Bool) : Derivation ctx (.operation (.bit b)) (.has (.read .bool))
  | pair {s t : ReadSort} {a b : Expr}
      (left : Derivation ctx (.operation a) (.has (.read s)))
      (right : Derivation ctx (.operation b) (.has (.read t))) :
      Derivation ctx (.operation (.pair s t a b)) (.has (.read (.pair s t)))
  | fst {s t : ReadSort} {p : Expr}
      (pair : Derivation ctx (.operation p) (.has (.read (.pair s t)))) :
      Derivation ctx (.operation (.fst s t p)) (.has (.read s))
  | snd {s t : ReadSort} {p : Expr}
      (pair : Derivation ctx (.operation p) (.has (.read (.pair s t)))) :
      Derivation ctx (.operation (.snd s t p)) (.has (.read t))
  | field {f : Family} {j : Nat} {r : Expr}
      (lookup : ctx[j]? = some ⟨f, r⟩)
      (origin : Derivation ctx (.operation r) (.has (.read f.domain))) :
      Derivation ctx (.operation (.field j)) (.has (.value f r))
  | pack {f : Family} {r v : Expr}
      (origin : Derivation ctx (.operation r) (.has (.read f.domain)))
      (value : Derivation ctx (.operation v) (.has (.value f r))) :
      Derivation ctx (.operation (.pack f r v)) (.has (.read (.packet f)))
  | ordinalZero {r : Expr}
      (origin : Derivation ctx (.operation r) (.has (.read .tri))) :
      Derivation ctx (.operation (.ordinalZero r)) (.has (.value .ordinal r))
  | ordinalLast {r : Expr}
      (origin : Derivation ctx (.operation r) (.has (.read .tri))) :
      Derivation ctx (.operation (.ordinalLast r)) (.has (.value .ordinal r))
  | ordinalConst (descriptor : Tri) (child : Nat) (bounded : child < descriptor.width) :
      Derivation ctx (.operation (.ordinalConst descriptor child))
        (.has (.value .ordinal (.tri descriptor)))
  | bitsFill {r b : Expr}
      (origin : Derivation ctx (.operation r) (.has (.read (.packet .ordinal))))
      (bit : Derivation ctx (.operation b) (.has (.read .bool))) :
      Derivation ctx (.operation (.bitsFill r b)) (.has (.value .bits r))
  | bitsPattern {r a b : Expr}
      (origin : Derivation ctx (.operation r) (.has (.read (.packet .ordinal))))
      (head : Derivation ctx (.operation a) (.has (.read .bool)))
      (rest : Derivation ctx (.operation b) (.has (.read .bool))) :
      Derivation ctx (.operation (.bitsPattern r a b)) (.has (.value .bits r))
  | convert {f : Family} {r s v : Expr} {q : EqPlan}
      (value : Derivation ctx (.operation v) (.has (.value f r)))
      (plan : Derivation ctx (.equality q) (.equal f.domain r s)) :
      Derivation ctx (.operation (.convert f r s q v)) (.has (.value f s))
  | refl {s : ReadSort} {a : Expr}
      (endpoint : Derivation ctx (.operation a) (.has (.read s))) :
      Derivation ctx (.equality (.refl s a)) (.equal s a a)
  | fstPair {s t : ReadSort} {a b : Expr}
      (left : Derivation ctx (.operation a) (.has (.read s)))
      (right : Derivation ctx (.operation b) (.has (.read t))) :
      Derivation ctx (.equality (.fstPair s t a b))
        (.equal s (.fst s t (.pair s t a b)) a)
  | symm {s : ReadSort} {a b : Expr} {q : EqPlan}
      (plan : Derivation ctx (.equality q) (.equal s a b)) :
      Derivation ctx (.equality (.symm q)) (.equal s b a)
  | trans {s : ReadSort} {a b c : Expr} {p q : EqPlan}
      (first : Derivation ctx (.equality p) (.equal s a b))
      (second : Derivation ctx (.equality q) (.equal s b c)) :
      Derivation ctx (.equality (.trans s b p q)) (.equal s a c)

abbrev Has (ctx : Context) (e : Expr) (sort : JSort) :=
  Derivation ctx (.operation e) (.has sort)

abbrev EqDeriv (ctx : Context) (sort : ReadSort) (left right : Expr) (plan : EqPlan) :=
  Derivation ctx (.equality plan) (.equal sort left right)

inductive CtxOK : Context → Type where
  | nil : CtxOK []
  | append {ctx : Context} {f : Family} {r : Expr}
      (prior : CtxOK ctx) (origin : Has ctx r (.read f.domain)) :
      CtxOK (ctx ++ [⟨f, r⟩])

def EqDeriv.reads {ctx : Context} {s : ReadSort} {a b : Expr} {q : EqPlan} :
    EqDeriv ctx s a b q → Has ctx a (.read s) × Has ctx b (.read s)
  | .refl h => ⟨h, h⟩
  | .fstPair h k => ⟨.fst (.pair h k), h⟩
  | .symm h => let pair := EqDeriv.reads h; ⟨pair.2, pair.1⟩
  | .trans h k => ⟨(EqDeriv.reads h).1, (EqDeriv.reads k).2⟩

def Has.originRead {ctx : Context} {f : Family} {r v : Expr} :
    Has ctx v (.value f r) → Has ctx r (.read f.domain)
  | .field _ h => h
  | .ordinalZero h => h
  | .ordinalLast h => h
  | .ordinalConst d _ _ => .tri d
  | .bitsFill h _ => h
  | .bitsPattern h _ _ => h
  | .convert _ q => (EqDeriv.reads q).2

def JSort.Scoped (width : Nat) : JSort → Prop
  | .read _ => True
  | .value _ origin => origin.Scoped width

def Node.Scoped (width : Nat) : Node → Prop
  | .operation expression => expression.Scoped width
  | .equality plan => plan.Scoped width

def Statement.Scoped (width : Nat) : Statement → Prop
  | .has sort => sort.Scoped width
  | .equal _ left right => left.Scoped width ∧ right.Scoped width

private theorem lookup_bound {ctx : Context} {j : Nat} {declaration : FieldDecl}
    (lookup : ctx[j]? = some declaration) : j < ctx.length := by
  induction ctx generalizing j with
  | nil => simp at lookup
  | cons head tail ih =>
    cases j with
    | zero => simp
    | succ j =>
      exact Nat.succ_lt_succ (ih (by simpa using lookup))

/-- Every raw annotation is bounded, including result origins and equality endpoints. -/
theorem Derivation.scoped {ctx : Context} {node : Node} {statement : Statement}
    (h : Derivation ctx node statement) :
    node.Scoped ctx.length ∧ statement.Scoped ctx.length := by
  induction h with
  | root => exact ⟨rfl, True.intro⟩
  | tri _ => exact ⟨rfl, True.intro⟩
  | bit _ => exact ⟨rfl, True.intro⟩
  | pair left right ihLeft ihRight =>
    exact ⟨by simpa only [Node.Scoped, Expr.Scoped, Expr.scope, Bool.and_eq_true]
      using And.intro ihLeft.1 ihRight.1, True.intro⟩
  | fst pair ih => exact ⟨ih.1, True.intro⟩
  | snd pair ih => exact ⟨ih.1, True.intro⟩
  | field lookup origin ih =>
    refine ⟨?_, ih.1⟩
    simpa only [Node.Scoped, Expr.Scoped, Expr.scope, decide_eq_true_eq]
      using lookup_bound lookup
  | pack origin value ihOrigin ihValue =>
    exact ⟨by simpa only [Node.Scoped, Expr.Scoped, Expr.scope, Bool.and_eq_true]
      using And.intro ihOrigin.1 ihValue.1, True.intro⟩
  | ordinalZero origin ih => exact ⟨ih.1, ih.1⟩
  | ordinalLast origin ih => exact ⟨ih.1, ih.1⟩
  | ordinalConst _ _ _ => exact ⟨rfl, rfl⟩
  | bitsFill origin bit ihOrigin ihBit =>
    exact ⟨by simpa only [Node.Scoped, Expr.Scoped, Expr.scope, Bool.and_eq_true]
      using And.intro ihOrigin.1 ihBit.1, ihOrigin.1⟩
  | bitsPattern origin head rest ihOrigin ihHead ihRest =>
    exact ⟨by simpa only [Node.Scoped, Expr.Scoped, Expr.scope, Bool.and_eq_true]
      using And.intro (And.intro ihOrigin.1 ihHead.1) ihRest.1, ihOrigin.1⟩
  | convert value plan ihValue ihPlan =>
    exact ⟨by simpa only [Node.Scoped, Statement.Scoped, Expr.Scoped, EqPlan.Scoped, Expr.scope,
        Bool.and_eq_true] using
      And.intro (And.intro (And.intro ihPlan.2.1 ihPlan.2.2) ihPlan.1) ihValue.1,
      ihPlan.2.2⟩
  | refl endpoint ih => exact ⟨ih.1, ih.1, ih.1⟩
  | fstPair left right ihLeft ihRight =>
    refine ⟨?_, ?_, ihLeft.1⟩
    · simpa only [Node.Scoped, Statement.Scoped, Expr.Scoped, EqPlan.Scoped, EqPlan.scope, Bool.and_eq_true]
        using And.intro ihLeft.1 ihRight.1
    · simpa only [Node.Scoped, Expr.Scoped, Expr.scope, Bool.and_eq_true]
        using And.intro ihLeft.1 ihRight.1
  | symm plan ih => exact ⟨ih.1, ih.2.2, ih.2.1⟩
  | trans first second ihFirst ihSecond =>
    refine ⟨?_, ihFirst.2.1, ihSecond.2.2⟩
    simpa only [Node.Scoped, Statement.Scoped, Expr.Scoped, EqPlan.Scoped, EqPlan.scope, Bool.and_eq_true]
      using And.intro (And.intro ihFirst.2.2 ihFirst.1) ihSecond.1

theorem Has.scoped {ctx : Context} {e : Expr} {sort : JSort}
    (h : Has ctx e sort) : e.Scoped ctx.length := (Derivation.scoped h).1

theorem Has.sort_scoped {ctx : Context} {e : Expr} {sort : JSort}
    (h : Has ctx e sort) : sort.Scoped ctx.length := (Derivation.scoped h).2

theorem Has.origin_scoped {ctx : Context} {f : Family} {r v : Expr}
    (h : Has ctx v (.value f r)) : r.Scoped ctx.length := h.sort_scoped

theorem EqDeriv.scoped {ctx : Context} {sort : ReadSort} {a b : Expr} {q : EqPlan}
    (h : EqDeriv ctx sort a b q) : q.Scoped ctx.length := (Derivation.scoped h).1

theorem EqDeriv.endpoints_scoped {ctx : Context} {sort : ReadSort} {a b : Expr} {q : EqPlan}
    (h : EqDeriv ctx sort a b q) : a.Scoped ctx.length ∧ b.Scoped ctx.length := (Derivation.scoped h).2

def Has.toScoped {ctx : Context} {e : Expr} {sort : JSort}
    (h : Has ctx e sort) : ScopedExpr ctx.length := ⟨e, h.scoped⟩

def EqDeriv.toScoped {ctx : Context} {sort : ReadSort} {a b : Expr} {q : EqPlan}
    (h : EqDeriv ctx sort a b q) : ScopedPlan ctx.length := ⟨q, h.scoped⟩

@[simp] theorem Has.toScoped_raw {ctx : Context} {e : Expr} {sort : JSort}
    (h : Has ctx e sort) : h.toScoped.raw = e := rfl

@[simp] theorem EqDeriv.toScoped_raw {ctx : Context} {sort : ReadSort} {a b : Expr} {q : EqPlan}
    (h : EqDeriv ctx sort a b q) : h.toScoped.raw = q := rfl

/-- Inclusion preserves declarations at the same absolute levels. -/
def Context.Inclusion (source target : Context) : Prop :=
  ∀ (j : Nat) (declaration : FieldDecl), source[j]? = some declaration → target[j]? = some declaration

theorem Context.Inclusion.refl (ctx : Context) : Context.Inclusion ctx ctx :=
  fun _ _ lookup => lookup

theorem Context.Inclusion.trans {first middle last : Context}
    (firstMiddle : Context.Inclusion first middle)
    (middleLast : Context.Inclusion middle last) : Context.Inclusion first last :=
  fun j declaration lookup => middleLast j declaration (firstMiddle j declaration lookup)

private theorem lookup_append_old (ctx suffix : Context) (j : Nat) (bound : j < ctx.length) :
    (ctx ++ suffix)[j]? = ctx[j]? := by
  induction ctx generalizing j with
  | nil => simp at bound
  | cons head tail ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih j (Nat.lt_of_succ_lt_succ bound)

private theorem lookup_append_fresh (ctx : Context) (declaration : FieldDecl) :
    (ctx ++ [declaration])[ctx.length]? = some declaration := by
  induction ctx with
  | nil => rfl
  | cons head tail ih => exact ih

theorem Context.inclusion_append (ctx suffix : Context) : Context.Inclusion ctx (ctx ++ suffix) := by
  intro j declaration lookup
  exact (lookup_append_old ctx suffix j (lookup_bound lookup)).trans lookup

/-- A raw prefix retains declarations at their original absolute levels. -/
theorem Context.inclusion_take (ctx : Context) (k : Nat) :
    Context.Inclusion (ctx.take k) ctx := by
  intro level declaration lookup
  rw [List.getElem?_take] at lookup
  split at lookup
  · exact lookup
  · cases lookup

/-- Only lookup preservation is required; the larger context need not be formed. -/
def Derivation.weaken {source target : Context} {node : Node} {statement : Statement}
    (inclusion : Context.Inclusion source target) :
    Derivation source node statement → Derivation target node statement
  | .root => .root
  | .tri d => .tri d
  | .bit b => .bit b
  | .pair left right => .pair (Derivation.weaken inclusion left) (Derivation.weaken inclusion right)
  | .fst paired => .fst (Derivation.weaken inclusion paired)
  | .snd paired => .snd (Derivation.weaken inclusion paired)
  | .field lookup origin => .field (inclusion _ _ lookup) (Derivation.weaken inclusion origin)
  | .pack origin value => .pack (Derivation.weaken inclusion origin) (Derivation.weaken inclusion value)
  | .ordinalZero origin => .ordinalZero (Derivation.weaken inclusion origin)
  | .ordinalLast origin => .ordinalLast (Derivation.weaken inclusion origin)
  | .ordinalConst d child bounded => .ordinalConst d child bounded
  | .bitsFill origin bitProof => .bitsFill (Derivation.weaken inclusion origin) (Derivation.weaken inclusion bitProof)
  | .bitsPattern origin head rest => .bitsPattern (Derivation.weaken inclusion origin)
      (Derivation.weaken inclusion head) (Derivation.weaken inclusion rest)
  | .convert value plan => .convert (Derivation.weaken inclusion value) (Derivation.weaken inclusion plan)
  | .refl endpoint => .refl (Derivation.weaken inclusion endpoint)
  | .fstPair left right => .fstPair (Derivation.weaken inclusion left) (Derivation.weaken inclusion right)
  | .symm plan => .symm (Derivation.weaken inclusion plan)
  | .trans first second => .trans (Derivation.weaken inclusion first) (Derivation.weaken inclusion second)

def Derivation.weaken_append {ctx : Context} {node : Node} {statement : Statement}
    (suffix : Context) (h : Derivation ctx node statement) :
    Derivation (ctx ++ suffix) node statement :=
  h.weaken (Context.inclusion_append ctx suffix)

/-- Prefix-checked declaration origins are available in the full context. -/
def CtxOK.originRead {ctx : Context} (formed : CtxOK ctx) {f : Family} {j : Nat} {r : Expr}
    (lookup : ctx[j]? = some ⟨f, r⟩) : Has ctx r (.read f.domain) :=
  match formed with
  | .nil => by simp at lookup
  | @append priorCtx priorFamily priorOrigin prior origin => by
    by_cases old : j < priorCtx.length
    · have priorLookup : priorCtx[j]? = some ⟨f, r⟩ :=
        (lookup_append_old priorCtx [⟨priorFamily, priorOrigin⟩] j old).symm.trans lookup
      exact (CtxOK.originRead prior priorLookup).weaken_append [⟨priorFamily, priorOrigin⟩]
    · have fresh : j = priorCtx.length := by
        have bound := lookup_bound lookup
        simp only [List.length_append, List.length_singleton] at bound
        omega
      subst j
      have same : (⟨priorFamily, priorOrigin⟩ : FieldDecl) = ⟨f, r⟩ :=
        Option.some.inj ((lookup_append_fresh priorCtx ⟨priorFamily, priorOrigin⟩).symm.trans lookup)
      have familySame : f = priorFamily := (congrArg FieldDecl.family same).symm
      have originSame : r = priorOrigin := (congrArg FieldDecl.origin same).symm
      subst f
      subst r
      exact origin.weaken_append [⟨priorFamily, priorOrigin⟩]

/-- Formation restricts to a finite prefix without comparing derivation presentations. -/
def CtxOK.take {ctx : Context} (formed : CtxOK ctx) (k : Nat) : CtxOK (ctx.take k) :=
  match formed with
  | .nil => by simpa using CtxOK.nil
  | @append priorCtx family origin prior typing => by
    by_cases bound : k ≤ priorCtx.length
    · exact (List.take_append_of_le_length bound).symm ▸ CtxOK.take prior k
    · have whole : (priorCtx ++ [(⟨family, origin⟩ : FieldDecl)]).take k =
          priorCtx ++ [(⟨family, origin⟩ : FieldDecl)] :=
        List.take_of_length_le (by simp only [List.length_append, List.length_singleton]; omega)
      exact whole.symm ▸ CtxOK.append prior typing

/-- Each stored origin is scoped in the prefix preceding its own absolute level. -/
theorem CtxOK.origin_scoped {ctx : Context} (formed : CtxOK ctx)
    {f : Family} {j : Nat} {r : Expr} (lookup : ctx[j]? = some ⟨f, r⟩) : r.Scoped j := by
  induction formed generalizing f j r with
  | nil => simp at lookup
  | @append priorCtx priorFamily priorOrigin prior origin ih =>
    by_cases old : j < priorCtx.length
    · have priorLookup : priorCtx[j]? = some ⟨f, r⟩ :=
        (lookup_append_old priorCtx [⟨priorFamily, priorOrigin⟩] j old).symm.trans lookup
      exact ih priorLookup
    · have fresh : j = priorCtx.length := by
        have bound := lookup_bound lookup
        simp only [List.length_append, List.length_singleton] at bound
        omega
      subst j
      have same : (⟨priorFamily, priorOrigin⟩ : FieldDecl) = ⟨f, r⟩ :=
        Option.some.inj ((lookup_append_fresh priorCtx ⟨priorFamily, priorOrigin⟩).symm.trans lookup)
      have originSame : r = priorOrigin := (congrArg FieldDecl.origin same).symm
      subst r
      exact Has.scoped origin

/-- Formation derivations are syntax directed: two derivations of one judgement are equal. -/
theorem derivation_unique {ctx : Context} {node : Node} {statement : Statement}
    (first second : Derivation ctx node statement) : first = second := by
  induction first with
  | root => cases second; rfl
  | tri _ => cases second; rfl
  | bit _ => cases second; rfl
  | pair _ _ left right => cases second with | pair l r => rw [left l, right r]
  | fst _ inner => cases second with | fst p => rw [inner p]
  | snd _ inner => cases second with | snd p => rw [inner p]
  | field _ _ origin => cases second with | field _ o => rw [origin o]
  | pack _ _ origin value => cases second with | pack o v => rw [origin o, value v]
  | ordinalZero _ origin => cases second with | ordinalZero o => rw [origin o]
  | ordinalLast _ origin => cases second with | ordinalLast o => rw [origin o]
  | ordinalConst _ _ _ => cases second; rfl
  | bitsFill _ _ origin bit => cases second with | bitsFill o b => rw [origin o, bit b]
  | bitsPattern _ _ _ origin head rest =>
      cases second with | bitsPattern o h r => rw [origin o, head h, rest r]
  | convert _ _ value plan => cases second with | convert v p => rw [value v, plan p]
  | refl _ endpoint => cases second with | refl e => rw [endpoint e]
  | fstPair _ _ left right => cases second with | fstPair l r => rw [left l, right r]
  | symm _ plan => cases second with | symm p => rw [plan p]
  | trans _ _ first second' => cases second with | trans p q => rw [first p, second' q]

private theorem formation_heq {ctx : Context} (first : CtxOK ctx) :
    ∀ {ctx' : Context} (second : CtxOK ctx'), ctx = ctx' → first ≍ second := by
  induction first with
  | nil =>
      intro _ second same
      cases second with
      | nil => rfl
      | append _ _ =>
          exact absurd same.symm (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
  | append prior origin inner =>
      intro _ second same
      cases second with
      | nil => exact absurd same (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
      | append prior' origin' =>
          obtain ⟨front, last⟩ := List.append_inj' same rfl
          cases (List.cons.inj last).1
          subst front
          cases eq_of_heq (inner prior' rfl)
          rw [derivation_unique origin origin']

/-- A context has at most one formation certificate. -/
theorem formation_unique {ctx : Context} (first second : CtxOK ctx) : first = second :=
  eq_of_heq (formation_heq first second rfl)

end Minerva.Affect.DependentCode

/-- info: 'Minerva.Affect.DependentCode.Node' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Node

/-- info: 'Minerva.Affect.DependentCode.Statement' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Statement

/-- info: 'Minerva.Affect.DependentCode.Derivation' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Derivation

/-- info: 'Minerva.Affect.DependentCode.Has' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Has

/-- info: 'Minerva.Affect.DependentCode.EqDeriv' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.EqDeriv

/-- info: 'Minerva.Affect.DependentCode.CtxOK' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.CtxOK

/-- info: 'Minerva.Affect.DependentCode.EqDeriv.reads' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.EqDeriv.reads

/-- info: 'Minerva.Affect.DependentCode.Has.originRead' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Has.originRead

/-- info: 'Minerva.Affect.DependentCode.JSort.Scoped' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.JSort.Scoped

/-- info: 'Minerva.Affect.DependentCode.Node.Scoped' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Node.Scoped

/-- info: 'Minerva.Affect.DependentCode.Statement.Scoped' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Statement.Scoped

/-- info: 'Minerva.Affect.DependentCode.Derivation.scoped' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Derivation.scoped

/-- info: 'Minerva.Affect.DependentCode.Has.scoped' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Has.scoped

/-- info: 'Minerva.Affect.DependentCode.Has.sort_scoped' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Has.sort_scoped

/-- info: 'Minerva.Affect.DependentCode.Has.origin_scoped' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Has.origin_scoped

/-- info: 'Minerva.Affect.DependentCode.EqDeriv.scoped' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.EqDeriv.scoped

/-- info: 'Minerva.Affect.DependentCode.EqDeriv.endpoints_scoped' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.EqDeriv.endpoints_scoped

/-- info: 'Minerva.Affect.DependentCode.Has.toScoped' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Has.toScoped

/-- info: 'Minerva.Affect.DependentCode.EqDeriv.toScoped' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.EqDeriv.toScoped

/-- info: 'Minerva.Affect.DependentCode.Has.toScoped_raw' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Has.toScoped_raw

/-- info: 'Minerva.Affect.DependentCode.EqDeriv.toScoped_raw' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.EqDeriv.toScoped_raw

/-- info: 'Minerva.Affect.DependentCode.Context.Inclusion' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Context.Inclusion

/-- info: 'Minerva.Affect.DependentCode.Context.Inclusion.refl' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Context.Inclusion.refl

/-- info: 'Minerva.Affect.DependentCode.Context.Inclusion.trans' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Context.Inclusion.trans

/-- info: 'Minerva.Affect.DependentCode.Context.inclusion_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Context.inclusion_append

/-- info: 'Minerva.Affect.DependentCode.Context.inclusion_take' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Context.inclusion_take

/-- info: 'Minerva.Affect.DependentCode.Derivation.weaken' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Derivation.weaken

/-- info: 'Minerva.Affect.DependentCode.Derivation.weaken_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Derivation.weaken_append

/-- info: 'Minerva.Affect.DependentCode.CtxOK.originRead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.CtxOK.originRead

/-- info: 'Minerva.Affect.DependentCode.CtxOK.take' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.CtxOK.take

/-- info: 'Minerva.Affect.DependentCode.CtxOK.origin_scoped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.CtxOK.origin_scoped

/-- info: 'Minerva.Affect.DependentCode.derivation_unique' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.derivation_unique

/-- info: 'Minerva.Affect.DependentCode.formation_unique' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.formation_unique
