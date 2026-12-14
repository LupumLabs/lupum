import Minerva.Affect.DependentCode.Raw

/-! Scope checks inspect every annotation and endpoint; they do not check typing. -/

namespace Minerva.Affect.DependentCode

mutual
  def Expr.scope (width : Nat) : Expr → Bool
    | .root | .tri _ | .bit _ | .ordinalConst _ _ => true
    | .pair _ _ a b | .pack _ a b | .bitsFill a b => a.scope width && b.scope width
    | .fst _ _ a | .snd _ _ a | .ordinalZero a | .ordinalLast a => a.scope width
    | .field j => decide (j < width)
    | .bitsPattern r a b => r.scope width && a.scope width && b.scope width
    | .convert _ r s q v => r.scope width && s.scope width && q.scope width && v.scope width
  def EqPlan.scope (width : Nat) : EqPlan → Bool
    | .refl _ a => a.scope width
    | .fstPair _ _ a b => a.scope width && b.scope width
    | .symm q => q.scope width
    | .trans _ m p q => m.scope width && p.scope width && q.scope width
end

def Expr.Scoped (width : Nat) (e : Expr) : Prop := e.scope width = true
def EqPlan.Scoped (width : Nat) (q : EqPlan) : Prop := q.scope width = true

mutual
  theorem Expr.scoped_mono {small large : Nat} (widen : small ≤ large)
      (e : Expr) (bounded : e.Scoped small) : e.Scoped large := by
    cases e with
    | root => rfl
    | tri _ => rfl
    | bit _ => rfl
    | ordinalConst _ _ => rfl
    | field j =>
      simp only [Expr.Scoped, Expr.scope, decide_eq_true_eq] at bounded ⊢
      exact Nat.lt_of_lt_of_le bounded widen
    | pair s t a b =>
      simp only [Expr.Scoped, Expr.scope, Bool.and_eq_true] at bounded ⊢
      exact ⟨Expr.scoped_mono widen a bounded.1, Expr.scoped_mono widen b bounded.2⟩
    | fst s t a => exact Expr.scoped_mono widen a bounded
    | snd s t a => exact Expr.scoped_mono widen a bounded
    | pack f r v =>
      simp only [Expr.Scoped, Expr.scope, Bool.and_eq_true] at bounded ⊢
      exact ⟨Expr.scoped_mono widen r bounded.1, Expr.scoped_mono widen v bounded.2⟩
    | ordinalZero r => exact Expr.scoped_mono widen r bounded
    | ordinalLast r => exact Expr.scoped_mono widen r bounded
    | bitsFill r b =>
      simp only [Expr.Scoped, Expr.scope, Bool.and_eq_true] at bounded ⊢
      exact ⟨Expr.scoped_mono widen r bounded.1, Expr.scoped_mono widen b bounded.2⟩
    | bitsPattern r a b =>
      simp only [Expr.Scoped, Expr.scope, Bool.and_eq_true] at bounded ⊢
      exact ⟨⟨Expr.scoped_mono widen r bounded.1.1, Expr.scoped_mono widen a bounded.1.2⟩,
        Expr.scoped_mono widen b bounded.2⟩
    | convert f r s q v =>
      simp only [Expr.Scoped, Expr.scope, Bool.and_eq_true] at bounded ⊢
      exact ⟨⟨⟨Expr.scoped_mono widen r bounded.1.1.1,
        Expr.scoped_mono widen s bounded.1.1.2⟩, EqPlan.scoped_mono widen q bounded.1.2⟩,
        Expr.scoped_mono widen v bounded.2⟩
  theorem EqPlan.scoped_mono {small large : Nat} (widen : small ≤ large)
      (q : EqPlan) (bounded : q.Scoped small) : q.Scoped large := by
    cases q with
    | refl s a => exact Expr.scoped_mono widen a bounded
    | fstPair s t a b =>
      simp only [EqPlan.Scoped, EqPlan.scope, Bool.and_eq_true] at bounded ⊢
      exact ⟨Expr.scoped_mono widen a bounded.1, Expr.scoped_mono widen b bounded.2⟩
    | symm q => exact EqPlan.scoped_mono widen q bounded
    | trans s m p q =>
      simp only [EqPlan.Scoped, EqPlan.scope, Bool.and_eq_true] at bounded ⊢
      exact ⟨⟨Expr.scoped_mono widen m bounded.1.1, EqPlan.scoped_mono widen p bounded.1.2⟩,
        EqPlan.scoped_mono widen q bounded.2⟩
end

structure ScopedExpr (width : Nat) where
  raw : Expr
  «scoped» : raw.Scoped width

structure ScopedPlan (width : Nat) where
  raw : EqPlan
  «scoped» : raw.Scoped width

@[ext] theorem ScopedExpr.ext {width : Nat} {first second : ScopedExpr width}
    (raw : first.raw = second.raw) : first = second := by
  cases first
  cases second
  cases raw
  rfl

@[ext] theorem ScopedPlan.ext {width : Nat} {first second : ScopedPlan width}
    (raw : first.raw = second.raw) : first = second := by
  cases first
  cases second
  cases raw
  rfl

def ScopedExpr.widen {small large : Nat} (e : ScopedExpr small) (widen : small ≤ large) :
    ScopedExpr large := ⟨e.raw, e.raw.scoped_mono widen e.scoped⟩

def ScopedPlan.widen {small large : Nat} (q : ScopedPlan small) (widen : small ≤ large) :
    ScopedPlan large := ⟨q.raw, q.raw.scoped_mono widen q.scoped⟩

@[simp] theorem ScopedExpr.widen_raw {small large : Nat} (e : ScopedExpr small)
    (widen : small ≤ large) : (e.widen widen).raw = e.raw := rfl

@[simp] theorem ScopedPlan.widen_raw {small large : Nat} (q : ScopedPlan small)
    (widen : small ≤ large) : (q.widen widen).raw = q.raw := rfl

end Minerva.Affect.DependentCode

/-- info: 'Minerva.Affect.DependentCode.Expr.scope' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Expr.scope
/-- info: 'Minerva.Affect.DependentCode.EqPlan.scope' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.EqPlan.scope
/-- info: 'Minerva.Affect.DependentCode.Expr.Scoped' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Expr.Scoped
/-- info: 'Minerva.Affect.DependentCode.EqPlan.Scoped' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.EqPlan.Scoped
/-- info: 'Minerva.Affect.DependentCode.Expr.scoped_mono' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Expr.scoped_mono
/-- info: 'Minerva.Affect.DependentCode.EqPlan.scoped_mono' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.EqPlan.scoped_mono
/-- info: 'Minerva.Affect.DependentCode.ScopedExpr' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScopedExpr
/-- info: 'Minerva.Affect.DependentCode.ScopedPlan' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScopedPlan
/-- info: 'Minerva.Affect.DependentCode.ScopedExpr.ext' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScopedExpr.ext
/-- info: 'Minerva.Affect.DependentCode.ScopedPlan.ext' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScopedPlan.ext
/-- info: 'Minerva.Affect.DependentCode.ScopedExpr.widen' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScopedExpr.widen
/-- info: 'Minerva.Affect.DependentCode.ScopedPlan.widen' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScopedPlan.widen
/-- info: 'Minerva.Affect.DependentCode.ScopedExpr.widen_raw' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScopedExpr.widen_raw
/-- info: 'Minerva.Affect.DependentCode.ScopedPlan.widen_raw' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScopedPlan.widen_raw
