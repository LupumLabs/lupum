import Minerva.Experiments.FutureEvidence.ProfileEpiLifts
import Mathlib.Order.Interval.Finset.Nat

/-! Finite anchored rules prove membership of the actual profile result. -/

namespace Minerva.Experiments.FutureEvidence.ProfileRelationalTails

open CategoryTheory
open MinervaOrder.FutureEvidence
open ProfileExtension

variable {D : ℕ → Type} [∀ k, SemilatticeSup (D k)] [∀ k, OrderBot (D k)]

/-- Each rule sees finitely many coordinates, with its anchor the earliest. -/
structure Rule (D : ℕ → Type) [∀ k, SemilatticeSup (D k)] [∀ k, OrderBot (D k)] (i : ℕ) where
  scope : Finset ℕ
  anchor : i ∈ scope
  after : ∀ k ∈ scope, i ≤ k
  holds : (∀ k : scope, D k.1) → Prop
  join : ∀ x y, holds x → holds y → holds (fun k => x k ⊔ y k)
  zero_anchor : ∀ x, x ⟨i, anchor⟩ = ⊥ → holds x

variable {I : ℕ → Type} (rules : ∀ i, I i → Rule D i)

abbrev Tail (D : ℕ → Type) (m : ℕ) := ∀ k : { k : ℕ // m ≤ k }, D k.1

def Satisfies (m : ℕ) (x : Tail D m) : Prop :=
  ∀ i (hi : m ≤ i) r, (rules i r).holds
    (fun k => x ⟨k.1, hi.trans ((rules i r).after k.1 k.2)⟩)

/-- All satisfying tuples, not merely an image constrained by necessary laws. -/
abbrev Value (m : ℕ) := { x : Tail D m // Satisfies rules m x }

def zero (m : ℕ) : Value rules m :=
  ⟨fun _ => ⊥, fun i _ r => (rules i r).zero_anchor _ rfl⟩

def sup {m : ℕ} (x y : Value rules m) : Value rules m :=
  ⟨fun k => x.1 k ⊔ y.1 k, fun i hi r => (rules i r).join _ _ (x.2 i hi r) (y.2 i hi r)⟩

def restrict {m n : ℕ} (h : m ≤ n) (x : Value rules m) : Value rules n :=
  ⟨fun k => x.1 ⟨k.1, h.trans k.2⟩, fun i hi r => x.2 i (h.trans hi) r⟩

def values : ℕ ⥤ Type where
  obj := Value rules
  map f := ↾restrict rules (leOfHom f)
  map_id _ := by ext x k; rfl
  map_comp _ _ := by ext x k; rfl

def joins : Joins (values rules) where
  order m := {
    le x y := ∀ k, x.1 k ≤ y.1 k
    le_refl _ _ := le_rfl
    le_trans _ _ _ first last k := (first k).trans (last k)
    le_antisymm x y first last := Subtype.ext (funext (fun k => le_antisymm (first k) (last k)))
    sup := sup rules
    le_sup_left _ _ _ := le_sup_left
    le_sup_right _ _ _ := le_sup_right
    sup_le _ _ _ first last k := sup_le (first k) (last k) }
  bottom := zero rules
  bottom_le _ _ _ := bot_le
  map_bottom _ := rfl
  map_sup _ _ _ := rfl

def zeroExtend {m n : ℕ} (_h : m ≤ n) (x : Value rules n) : Value rules m := by
  refine ⟨fun k => if hn : n ≤ k.1 then x.1 ⟨k.1, hn⟩ else ⊥, ?_⟩
  intro i hi r
  by_cases hn : n ≤ i
  · convert x.2 i hn r using 1
    funext k
    exact dif_pos (hn.trans ((rules i r).after k.1 k.2))
  · apply (rules i r).zero_anchor
    exact dif_neg hn

theorem zeroExtend_adjunction {m n : ℕ} (h : m ≤ n) (x : Value rules n) (y : Value rules m) :
    (joins rules).le (zeroExtend rules h x) y ↔ (joins rules).le x (restrict rules h y) := by
  constructor
  · intro below k
    have moved := below ⟨k.1, h.trans k.2⟩
    change (if hn : n ≤ k.1 then x.1 ⟨k.1, hn⟩ else ⊥) ≤ y.1 ⟨k.1, h.trans k.2⟩ at moved
    rw [dif_pos k.2] at moved
    exact moved
  · intro below k
    by_cases hn : n ≤ k.1
    · change (if h : n ≤ k.1 then x.1 ⟨k.1, h⟩ else ⊥) ≤ y.1 k
      rw [dif_pos hn]
      exact below ⟨k.1, hn⟩
    · change (if h : n ≤ k.1 then x.1 ⟨k.1, h⟩ else ⊥) ≤ y.1 k
      rw [dif_neg hn]
      exact bot_le

theorem finiteSup_apply {m : ℕ} {A : Type} (F : Finset A) (g : A → Value rules m)
    (k : { k : ℕ // m ≤ k }) :
    ((joins rules).finiteSup F g).1 k = F.sup (fun a => (g a).1 k) := by
  classical
  induction F using Finset.induction_on with
  | empty => rw [Joins.finiteSup_empty, Finset.sup_empty]; rfl
  | @insert a F _ ih => rw [Joins.finiteSup_insert, Finset.sup_insert]; exact congrArg₂ (· ⊔ ·) rfl ih

noncomputable def coordinate {m : ℕ} (R : Behavior (values rules) m)
    (k : { k : ℕ // m ≤ k }) : D k.1 :=
  (R.app (homOfLE k.2)).sup (fun a => a.1 ⟨k.1, le_rfl⟩)

theorem member_coordinate_le {m n k : ℕ} (R : Behavior (values rules) m) (hn : m ≤ n)
    (hk : n ≤ k) (a : Value rules n) (member : a ∈ R.app (homOfLE hn)) :
    a.1 ⟨k, hk⟩ ≤ coordinate rules R ⟨k, hn.trans hk⟩ := by
  have moved := R.transport (homOfLE hn) (homOfLE hk) member
  exact Finset.le_sup (f := fun b => b.1 ⟨k, le_rfl⟩) moved

noncomputable def prefixValue {m : ℕ} (R : Behavior (values rules) m) (N : ℕ) : Value rules m :=
  (joins rules).finiteSup (Finset.Icc m N).attach (fun n =>
    zeroExtend rules (Finset.mem_Icc.mp n.2).1
      ((joins rules).finiteSup (R.app (homOfLE (Finset.mem_Icc.mp n.2).1)) id))

theorem prefix_le_coordinate {m : ℕ} (R : Behavior (values rules) m) (N : ℕ)
    (k : { k : ℕ // m ≤ k }) : (prefixValue rules R N).1 k ≤ coordinate rules R k := by
  unfold prefixValue
  rw [finiteSup_apply]
  apply Finset.sup_le
  intro n _
  by_cases hn : n.1 ≤ k.1
  · change (if h : n.1 ≤ k.1 then _ else _) ≤ _
    rw [dif_pos hn, finiteSup_apply]
    apply Finset.sup_le
    intro a member
    exact member_coordinate_le rules R (Finset.mem_Icc.mp n.2).1 hn a member
  · change (if h : n.1 ≤ k.1 then _ else _) ≤ _
    rw [dif_neg hn]
    exact bot_le

theorem prefix_stabilizes {m : ℕ} (R : Behavior (values rules) m) (N : ℕ)
    (k : { k : ℕ // m ≤ k }) (hk : k.1 ≤ N) :
    (prefixValue rules R N).1 k = coordinate rules R k := by
  apply le_antisymm (prefix_le_coordinate rules R N k)
  let n : { n // n ∈ Finset.Icc m N } := ⟨k.1, Finset.mem_Icc.mpr ⟨k.2, hk⟩⟩
  have term := ((joins rules).finiteSup_le_iff _ _ _).mp ((joins rules).refl (prefixValue rules R N))
    n (Finset.mem_attach _ n)
  have bound := term k
  change (if h : k.1 ≤ k.1 then _ else _) ≤ _ at bound
  rw [dif_pos le_rfl, finiteSup_apply] at bound
  exact bound

/-- A rule sees only coordinates already stabilized in one original prefix. -/
theorem coordinate_satisfies {m : ℕ} (R : Behavior (values rules) m) :
    Satisfies rules m (coordinate rules R) := by
  intro i hi r
  let N := (rules i r).scope.sup id
  have valid := (prefixValue rules R N).2 i hi r
  convert valid using 1
  funext k
  exact (prefix_stabilizes rules R N ⟨k.1, hi.trans ((rules i r).after k.1 k.2)⟩
    (Finset.le_sup (f := id) k.2)).symm

noncomputable def evaluate {m : ℕ} (R : Behavior (values rules) m) : Value rules m :=
  ⟨coordinate rules R, coordinate_satisfies rules R⟩

theorem evaluate_upper {m : ℕ} (R : Behavior (values rules) m) :
    (joins rules).ordered.UpperBound R (evaluate rules R) := by
  intro n f a member k
  exact member_coordinate_le rules R (leOfHom f) k.2 a member

theorem evaluate_least {m : ℕ} (R : Behavior (values rules) m) (x : Value rules m)
    (bound : (joins rules).ordered.UpperBound R x) : (joins rules).le (evaluate rules R) x := by
  intro k
  apply Finset.sup_le
  intro a member
  exact bound k.1 (homOfLE k.2) a member ⟨k.1, le_rfl⟩

theorem evaluate_stable {m n : ℕ} (f : m ⟶ n) (R : Behavior (values rules) m) :
    (values rules).map f (evaluate rules R) = evaluate rules (R.restrict f) := by
  apply Subtype.ext
  funext k
  rfl

noncomputable def suprema : OrderedDiagram.StableSuprema (joins rules).ordered where
  sup := evaluate rules
  upper := evaluate_upper rules
  least := evaluate_least rules
  stable := evaluate_stable rules

noncomputable def algebra : Algebra ℕ := (suprema rules).algebra

variable {X : ℕ ⥤ Type}

private theorem hom_inv_apply (e : X ≅ values rules) (m : ℕ) (x : Value rules m) :
    e.hom.app m (e.inv.app m x) = x :=
  congrArg (fun θ => θ.app m x) e.inv_hom_id

/-- The isomorphism has an inverse on every satisfying tuple. -/
noncomputable def representedEvaluate (e : X ≅ values rules) {m : ℕ} (R : Behavior X m) : X.obj m :=
  e.inv.app m (evaluate rules (R.map e.hom))

variable (J : Joins X) (e : X ≅ values rules)

theorem represented_upper
    (order : ∀ m (x y : X.obj m), J.le x y ↔ (joins rules).le (e.hom.app m x) (e.hom.app m y))
    {m : ℕ} (R : Behavior X m) :
    J.ordered.UpperBound R (representedEvaluate rules e R) := by
  intro n f a member
  apply (order n _ _).mpr
  change (joins rules).le (e.hom.app n a)
    (e.hom.app n (X.map f (e.inv.app m (evaluate rules (R.map e.hom)))))
  rw [e.hom.naturality_apply, hom_inv_apply]
  exact evaluate_upper rules (R.map e.hom) n f _
    ((CurrentGenerated.mem_map_iff e.hom R f _).mpr ⟨a, member, rfl⟩)

theorem represented_least
    (order : ∀ m (x y : X.obj m), J.le x y ↔ (joins rules).le (e.hom.app m x) (e.hom.app m y))
    {m : ℕ} (R : Behavior X m) (x : X.obj m)
    (bound : J.ordered.UpperBound R x) : J.le (representedEvaluate rules e R) x := by
  apply (order m _ _).mpr
  change (joins rules).le (e.hom.app m (e.inv.app m (evaluate rules (R.map e.hom)))) (e.hom.app m x)
  rw [hom_inv_apply]
  apply evaluate_least
  intro n f b member
  obtain ⟨a, ha, rfl⟩ := (CurrentGenerated.mem_map_iff e.hom R f b).mp member
  have moved := (order n _ _).mp (bound n f a ha)
  change (joins rules).le (e.hom.app n a) (e.hom.app n (X.map f x)) at moved
  rwa [e.hom.naturality_apply] at moved

theorem represented_stable {m n : ℕ} (f : m ⟶ n) (R : Behavior X m) :
    X.map f (representedEvaluate rules e R) = representedEvaluate rules e (R.restrict f) := by
  change X.map f (e.inv.app m (evaluate rules (R.map e.hom))) = _
  rw [← e.inv.naturality_apply, evaluate_stable]
  rfl

noncomputable def representedSuprema
    (order : ∀ m (x y : X.obj m), J.le x y ↔ (joins rules).le (e.hom.app m x) (e.hom.app m y)) :
    OrderedDiagram.StableSuprema J.ordered where
  sup := representedEvaluate rules e
  upper := represented_upper rules J e order
  least := represented_least rules J e order
  stable := represented_stable rules e

/-- Tau and its order precede the construction; cut compatibility supplies full thin agreement. -/
noncomputable def fixedExtension (τ : ThinAlgebra ℕ) (J : Joins τ.A)
    (compatible : CutCompatible τ J) (e : τ.A ≅ values rules)
    (order : ∀ m (x y : τ.A.obj m), J.le x y ↔ (joins rules).le (e.hom.app m x) (e.hom.app m y)) :
    FixedExtension τ J := by
  let S := representedSuprema rules J e order
  let E : Extension τ := {
    action := S.action
    unit := S.algebra.unit
    assoc := S.algebra.assoc
    thin := by
      apply NatTrans.ext
      funext m
      apply ConcreteCategory.hom_ext
      intro R
      change S.sup R.1 = τ.a.app m R
      apply S.sup_unique
      · exact (thin_le_iff τ J compatible R _).mp (J.refl _)
      · intro x bound
        exact (thin_le_iff τ J compatible R x).mpr bound }
  refine ⟨E, (E.preservesJoins_iff_order J).mpr ?_⟩
  intro m x y
  exact S.le_iff x y

theorem fixedExtension_action (τ : ThinAlgebra ℕ) (J : Joins τ.A)
    (compatible : CutCompatible τ J) (e : τ.A ≅ values rules)
    (order : ∀ m (x y : τ.A.obj m), J.le x y ↔ (joins rules).le (e.hom.app m x) (e.hom.app m y))
    {m : ℕ} (R : Behavior τ.A m) :
    (fixedExtension rules τ J compatible e order).1.action.app m R = representedEvaluate rules e R := rfl

end Minerva.Experiments.FutureEvidence.ProfileRelationalTails

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTails.Rule' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTails.Rule

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTails.Tail' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTails.Tail

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTails.Satisfies' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTails.Satisfies

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTails.Value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTails.Value

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTails.zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTails.zero

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTails.sup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTails.sup

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTails.restrict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTails.restrict

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTails.values' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTails.values

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTails.joins' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTails.joins

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTails.zeroExtend' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTails.zeroExtend

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTails.zeroExtend_adjunction' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTails.zeroExtend_adjunction

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTails.finiteSup_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTails.finiteSup_apply

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTails.coordinate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTails.coordinate

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTails.member_coordinate_le' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTails.member_coordinate_le

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTails.prefixValue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTails.prefixValue

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTails.prefix_le_coordinate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTails.prefix_le_coordinate

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTails.prefix_stabilizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTails.prefix_stabilizes

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTails.coordinate_satisfies' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTails.coordinate_satisfies

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTails.evaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTails.evaluate

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTails.evaluate_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTails.evaluate_upper

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTails.evaluate_least' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTails.evaluate_least

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTails.evaluate_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTails.evaluate_stable

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTails.suprema' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTails.suprema

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTails.algebra' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTails.algebra

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTails.representedEvaluate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTails.representedEvaluate

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTails.represented_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTails.represented_upper

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTails.represented_least' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTails.represented_least

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTails.represented_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTails.represented_stable

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTails.representedSuprema' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTails.representedSuprema

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTails.fixedExtension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTails.fixedExtension

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileRelationalTails.fixedExtension_action' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileRelationalTails.fixedExtension_action
