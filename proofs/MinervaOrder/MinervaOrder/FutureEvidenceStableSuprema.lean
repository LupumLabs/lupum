import MinervaOrder.FutureEvidenceCurrentGenerated
import Mathlib.Data.Finset.Max

/-!
# Stable admissible suprema characterize the algebras

An Eilenberg-Moore algebra of the profile monad is the same thing as an ordered
diagram in which every profile has a least future upper bound and these least
bounds commute with world transport. Both directions are proved.

Sufficiency is the content. The unit law is the supremum of a unit profile. The
associativity law follows from one fact: the multiplication of an outer profile
and its image under the action have the same future upper bounds, so their least
bounds agree. The order induced by the resulting algebra is the given order, and
two stable supremum structures on one ordered diagram are equal.

Stability is not a redundant clause. The endpoint inclusion of the two-element
chain into the three-element chain has a least future upper bound for every
profile at every world, and no stable supremum structure: the profile that holds
only the middle value at the last world has least current bound the top, whose
transport is the top of the last world, while the least bound of its restriction
is the middle value.
-/

namespace MinervaOrder.FutureEvidence

open CategoryTheory

universe u

variable {C : Type u} [Category.{u} C]

/-- A diagram with a partial order at every world and monotone transports. -/
structure OrderedDiagram (C : Type u) [Category.{u} C] where
  P : C ⥤ Type u
  le : ∀ {c : C}, P.obj c → P.obj c → Prop
  refl : ∀ {c : C} (x : P.obj c), le x x
  trans : ∀ {c : C} {x y z : P.obj c}, le x y → le y z → le x z
  antisymm : ∀ {c : C} {x y : P.obj c}, le x y → le y x → x = y
  map_mono : ∀ {c d : C} (f : c ⟶ d) {x y : P.obj c}, le x y → le (P.map f x) (P.map f y)

namespace OrderedDiagram

variable (Q : OrderedDiagram C)

/-- A future upper bound: above every witness of the profile, after transport to its world. -/
def UpperBound {c : C} (V : Behavior Q.P c) (y : Q.P.obj c) : Prop :=
  ∀ (d : C) (f : c ⟶ d), ∀ p ∈ V.app f, Q.le p (Q.P.map f y)

theorem upperBound_mono {c : C} {V : Behavior Q.P c} {y z : Q.P.obj c}
    (bound : Q.UpperBound V y) (below : Q.le y z) : Q.UpperBound V z :=
  fun d f p member => Q.trans (bound d f p member) (Q.map_mono f below)

theorem upperBound_pure {c : C} (x y : Q.P.obj c) :
    Q.UpperBound (Behavior.pure x) y ↔ Q.le x y := by
  constructor
  · intro bound
    have step := bound c (𝟙 c) x (by rw [Behavior.pure_current]; exact Finset.mem_singleton_self x)
    rwa [Q.P.map_id_apply] at step
  · intro below d f p member
    rw [Behavior.pure_app_mem] at member
    subst member
    exact Q.map_mono f below

theorem upperBound_empty {c : C} (y : Q.P.obj c) : Q.UpperBound Behavior.empty y :=
  fun _ _ _ member => absurd member (Finset.notMem_empty _)

theorem upperBound_union {c : C} (V W : Behavior Q.P c) (y : Q.P.obj c) :
    Q.UpperBound (V.union W) y ↔ Q.UpperBound V y ∧ Q.UpperBound W y := by
  constructor
  · intro bound
    exact ⟨fun d f p m => bound d f p ((CurrentGenerated.mem_union_iff V W f p).mpr (Or.inl m)),
      fun d f p m => bound d f p ((CurrentGenerated.mem_union_iff V W f p).mpr (Or.inr m))⟩
  · rintro ⟨hV, hW⟩ d f p member
    rcases (CurrentGenerated.mem_union_iff V W f p).mp member with m | m
    · exact hV d f p m
    · exact hW d f p m

theorem upperBound_restrict {c d : C} (V : Behavior Q.P c) (y : Q.P.obj c) (f : c ⟶ d)
    (bound : Q.UpperBound V y) : Q.UpperBound (V.restrict f) (Q.P.map f y) := by
  intro e g p member
  have step := bound e (f ≫ g) p member
  rwa [Q.P.map_comp_apply] at step

/-- Every profile has a least future upper bound, and least bounds commute with transport. -/
structure StableSuprema (Q : OrderedDiagram C) where
  sup : ∀ {c : C}, Behavior Q.P c → Q.P.obj c
  upper : ∀ {c : C} (V : Behavior Q.P c), Q.UpperBound V (sup V)
  least : ∀ {c : C} (V : Behavior Q.P c) (y : Q.P.obj c), Q.UpperBound V y → Q.le (sup V) y
  stable : ∀ {c d : C} (f : c ⟶ d) (V : Behavior Q.P c), Q.P.map f (sup V) = sup (V.restrict f)

namespace StableSuprema

variable {Q} (S : StableSuprema Q)

theorem sup_le_iff {c : C} (V : Behavior Q.P c) (y : Q.P.obj c) :
    Q.le (S.sup V) y ↔ Q.UpperBound V y :=
  ⟨fun below => Q.upperBound_mono (S.upper V) below, S.least V y⟩

theorem sup_unique {c : C} (V : Behavior Q.P c) (y : Q.P.obj c) (bound : Q.UpperBound V y)
    (least : ∀ z, Q.UpperBound V z → Q.le y z) : S.sup V = y :=
  Q.antisymm (S.least V y bound) (least _ (S.upper V))

theorem sup_pure {c : C} (x : Q.P.obj c) : S.sup (Behavior.pure x) = x :=
  S.sup_unique _ x ((Q.upperBound_pure x x).mpr (Q.refl x))
    (fun z bound => (Q.upperBound_pure x z).mp bound)

theorem sup_empty_le {c : C} (y : Q.P.obj c) : Q.le (S.sup Behavior.empty) y :=
  S.least Behavior.empty y (Q.upperBound_empty y)

/-- Two stable supremum structures on one ordered diagram agree. -/
theorem sup_eq (T : StableSuprema Q) {c : C} (V : Behavior Q.P c) : S.sup V = T.sup V :=
  S.sup_unique V (T.sup V) (T.upper V) (T.least V)

theorem unique (T : StableSuprema Q) : S = T := by
  have same : @S.sup = @T.sup := by
    funext c V
    exact S.sup_eq T V
  cases S
  cases T
  cases same
  rfl

/-- The action as a natural transformation. -/
def action : diagram Q.P ⟶ Q.P where
  app c := ↾fun V => S.sup V
  naturality c d f := by
    apply ConcreteCategory.hom_ext
    intro V
    change S.sup (V.restrict f) = Q.P.map f (S.sup V)
    exact (S.stable f V).symm

theorem action_apply {c : C} (V : Behavior Q.P c) : S.action.app c V = S.sup V := rfl

/-- The multiplication of an outer profile and its image under the action have the same future
upper bounds. -/
theorem upperBound_join_iff {c : C} (Z : Behavior (diagram Q.P) c) (y : Q.P.obj c) :
    Q.UpperBound Z.join y ↔ Q.UpperBound (Z.map S.action) y := by
  constructor
  · intro bound d f r member
    obtain ⟨W, hW, rfl⟩ := (CurrentGenerated.mem_map_iff S.action Z f r).mp member
    rw [action_apply]
    refine S.least W (Q.P.map f y) ?_
    intro e g p hp
    have inner : p ∈ Z.join.app (f ≫ g) :=
      (CurrentGenerated.mem_join_iff Z (f ≫ g) p).mpr ⟨W.restrict g, Z.transport f g hW, by
        change p ∈ W.app (g ≫ 𝟙 e)
        rwa [Category.comp_id]⟩
    have step := bound e (f ≫ g) p inner
    rwa [Q.P.map_comp_apply] at step
  · intro bound d f p member
    obtain ⟨r, hr, hp⟩ := (CurrentGenerated.mem_join_iff Z f p).mp member
    have below : Q.le (S.sup r) (Q.P.map f y) := by
      have step := bound d f (S.sup r)
        ((CurrentGenerated.mem_map_iff S.action Z f _).mpr ⟨r, hr, rfl⟩)
      exact step
    have up := S.upper r d (𝟙 d) p hp
    rw [Q.P.map_id_apply] at up
    exact Q.trans up below

/-- Sufficiency: stable admissible suprema give an Eilenberg-Moore algebra. -/
noncomputable def algebra : Algebra C where
  A := Q.P
  a := S.action
  unit := by
    apply NatTrans.ext
    funext c
    apply ConcreteCategory.hom_ext
    intro x
    change S.sup (Behavior.pure x) = x
    exact S.sup_pure x
  assoc := by
    apply NatTrans.ext
    funext c
    apply ConcreteCategory.hom_ext
    intro Z
    change S.sup Z.join = S.sup (Z.map S.action)
    apply Q.antisymm
    · exact S.least _ _ ((S.upperBound_join_iff Z _).mpr (S.upper _))
    · exact S.least _ _ ((S.upperBound_join_iff Z _).mp (S.upper _))

theorem algebra_action {c : C} (V : Behavior Q.P c) : S.algebra.a.app c V = S.sup V := rfl

/-- The order induced by the algebra is the given order. -/
theorem le_iff {c : C} (x y : Q.P.obj c) : AlgebraOrder.Le S.algebra x y ↔ Q.le x y := by
  change S.sup ((Behavior.pure x).union (Behavior.pure y)) = y ↔ Q.le x y
  constructor
  · intro same
    have bound := S.upper ((Behavior.pure x).union (Behavior.pure y))
    rw [same, Q.upperBound_union, Q.upperBound_pure] at bound
    exact bound.1
  · intro below
    apply S.sup_unique
    · exact (Q.upperBound_union _ _ _).mpr
        ⟨(Q.upperBound_pure x y).mpr below, (Q.upperBound_pure y y).mpr (Q.refl y)⟩
    · intro z bound
      exact (Q.upperBound_pure y z).mp ((Q.upperBound_union _ _ _).mp bound).2

end StableSuprema

end OrderedDiagram

/-- The ordered diagram carried by an algebra. -/
def OrderedDiagram.ofAlgebra (X : Algebra C) : OrderedDiagram C where
  P := X.A
  le := AlgebraOrder.Le X
  refl := AlgebraOrder.Le.refl X
  trans := AlgebraOrder.Le.trans
  antisymm := AlgebraOrder.Le.antisymm
  map_mono f := AlgebraOrder.map_monotone X f

/-- Necessity: the action of an algebra is a stable supremum structure on its order. -/
noncomputable def OrderedDiagram.StableSuprema.ofAlgebra (X : Algebra C) :
    OrderedDiagram.StableSuprema (OrderedDiagram.ofAlgebra X) where
  sup V := X.a.app _ V
  upper V _ f p member := AlgebraOrder.action_upper_bound X V f p member
  least V y above := AlgebraOrder.action_least X V y above
  stable f V := (X.a.naturality_apply f V).symm

theorem OrderedDiagram.StableSuprema.ofAlgebra_action (X : Algebra C) (c : C)
    (V : Behavior X.A c) :
    (OrderedDiagram.StableSuprema.ofAlgebra X).algebra.a.app c V = X.a.app c V := rfl

theorem OrderedDiagram.StableSuprema.ofAlgebra_algebra (X : Algebra C) :
    (OrderedDiagram.StableSuprema.ofAlgebra X).algebra = X := by
  cases X
  rfl

section EndpointInclusion

open OrderedDiagram FreeTransport

/-- The chain of length two at the first world and of length three at the last, with the
endpoint inclusion `0 ↦ 0`, `1 ↦ 2` as transport. -/
def endpointStep (c d : Fin 2) (h : c ≤ d) (x : Fin (c.val + 2)) : Fin (d.val + 2) :=
  ⟨if c.val = d.val then x.val else 2 * x.val, by
    have hx := x.isLt
    have hc := c.isLt
    have hd := d.isLt
    have hcd : c.val ≤ d.val := h
    split_ifs <;> omega⟩

theorem endpointStep_val (c d : Fin 2) (h : c ≤ d) (x : Fin (c.val + 2)) :
    (endpointStep c d h x).val = if c.val = d.val then x.val else 2 * x.val := rfl

def endpointValues : Fin 2 ⥤ Type where
  obj c := Fin (c.val + 2)
  map {c d} f := ↾endpointStep c d (leOfHom f)
  map_id c := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Fin.ext
    show (endpointStep c c (leOfHom (𝟙 c)) x).val = x.val
    rw [endpointStep_val, if_pos rfl]
  map_comp {c d e} f g := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Fin.ext
    show (endpointStep c e (leOfHom (f ≫ g)) x).val =
      (endpointStep d e (leOfHom g) (endpointStep c d (leOfHom f) x)).val
    rw [endpointStep_val, endpointStep_val, endpointStep_val]
    have hc := c.isLt
    have hd := d.isLt
    have he := e.isLt
    have hcd : c.val ≤ d.val := leOfHom f
    have hde : d.val ≤ e.val := leOfHom g
    split_ifs <;> omega

theorem endpointValues_map_val {c d : Fin 2} (f : c ⟶ d) (x : Fin (c.val + 2)) :
    (endpointValues.map f x : Fin (d.val + 2)).val =
      if c.val = d.val then x.val else 2 * x.val := rfl

instance endpointValues_fintype (d : Fin 2) : Fintype (endpointValues.obj d) :=
  inferInstanceAs (Fintype (Fin (d.val + 2)))

instance endpointValues_decidableEq (d : Fin 2) : DecidableEq (endpointValues.obj d) :=
  inferInstanceAs (DecidableEq (Fin (d.val + 2)))

/-- The chains with their orders. -/
def endpoint : OrderedDiagram (Fin 2) where
  P := endpointValues
  le {c} x y := (x : Fin (c.val + 2)).val ≤ (y : Fin (c.val + 2)).val
  refl _ := Nat.le_refl _
  trans := Nat.le_trans
  antisymm left right := Fin.ext (Nat.le_antisymm left right)
  map_mono {c d} f {x y} below := by
    show (endpointValues.map f x : Fin (d.val + 2)).val ≤
      (endpointValues.map f y : Fin (d.val + 2)).val
    rw [endpointValues_map_val, endpointValues_map_val]
    split_ifs <;> omega

/-- Only the middle value, only at the last world. -/
def delayedMiddle : Behavior endpointValues 0 where
  app {d} _ := Finset.univ.filter (fun x : endpointValues.obj d => d.val = 1 ∧ x.val = 1)
  transport := by
    intro d e f g b member
    rw [Finset.mem_filter] at member ⊢
    obtain ⟨_, hd, hb⟩ := member
    have hde : d.val ≤ e.val := leOfHom g
    have he := e.isLt
    refine ⟨Finset.mem_univ _, by omega, ?_⟩
    show (endpointValues.map g b : Fin (e.val + 2)).val = 1
    rw [endpointValues_map_val]
    split_ifs <;> omega

/-- The middle value of the last world. -/
def middle : endpointValues.obj 1 := ⟨1, by decide⟩

theorem middle_val : middle.val = 1 := rfl

theorem delayedMiddle_current : delayedMiddle.app (𝟙 0) = ∅ := by
  ext x
  show x ∈ Finset.univ.filter (fun x : endpointValues.obj 0 => (0 : Fin 2).val = 1 ∧ x.val = 1) ↔
    x ∈ (∅ : Finset (endpointValues.obj 0))
  rw [Finset.mem_filter]
  simp

theorem delayedMiddle_last : delayedMiddle.app (toLast 0) = {middle} := by
  ext x
  show x ∈ Finset.univ.filter (fun x : endpointValues.obj 1 => (1 : Fin 2).val = 1 ∧ x.val = 1) ↔
    x ∈ ({middle} : Finset (endpointValues.obj 1))
  rw [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨_, _, hx⟩
    exact Fin.ext hx
  · rintro rfl
    exact ⟨Finset.mem_univ _, rfl, rfl⟩

/-- The top value of a world. -/
def top (c : Fin 2) : endpointValues.obj c := ⟨c.val + 1, by omega⟩

theorem top_val (c : Fin 2) : (top c).val = c.val + 1 := rfl

/-- Transport carries the top to the top. -/
theorem endpointValues_map_top {c d : Fin 2} (f : c ⟶ d) :
    (endpointValues.map f (top c) : endpointValues.obj d).val = d.val + 1 := by
  rw [endpointValues_map_val, top_val]
  have hc := c.isLt
  have hd := d.isLt
  have hcd : c.val ≤ d.val := leOfHom f
  split_ifs <;> omega

/-- Every profile at every world has a least future upper bound. -/
theorem endpoint_stagewise_minimum (c : Fin 2) (V : Behavior endpointValues c) :
    ∃ y, endpoint.UpperBound V y ∧ ∀ z, endpoint.UpperBound V z → endpoint.le y z := by
  classical
  have topBound : endpoint.UpperBound V (top c) := by
    intro d f p _
    show p.val ≤ (endpointValues.map f (top c) : endpointValues.obj d).val
    rw [endpointValues_map_top]
    have hp := p.isLt
    omega
  obtain ⟨y, hy, least⟩ := Finset.exists_min_image
    (Finset.univ.filter (fun z : endpointValues.obj c => endpoint.UpperBound V z))
    (fun z : endpointValues.obj c => (z : Fin (c.val + 2)).val)
    ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, topBound⟩⟩
  exact ⟨y, (Finset.mem_filter.mp hy).2,
    fun z hz => least z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)⟩

/-- The restriction of the delayed middle profile to the last world is the unit of the middle
value. -/
theorem delayedMiddle_restrict :
    delayedMiddle.restrict (toLast 0) = Behavior.pure (B := endpointValues) (c := 1) middle := by
  apply Behavior.ext
  intro e g
  have he : e = 1 := le_antisymm (Fin.le_last e) (leOfHom g)
  subst he
  have value : (endpointValues.map g middle : endpointValues.obj 1).val = 1 := by
    rw [endpointValues_map_val, middle_val]
    simp
  ext x
  rw [Behavior.pure_app_mem]
  show x ∈ Finset.univ.filter (fun x : endpointValues.obj 1 => (1 : Fin 2).val = 1 ∧ x.val = 1) ↔ _
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨_, _, hx⟩
    exact Fin.ext (hx.trans value.symm)
  · rintro rfl
    exact ⟨Finset.mem_univ _, rfl, value⟩

/-- No stable supremum structure exists, although every world has all stagewise minima. -/
theorem endpoint_no_stableSuprema (S : StableSuprema endpoint) : False := by
  have restricted : S.sup (delayedMiddle.restrict (toLast 0)) = middle :=
    (congrArg S.sup delayedMiddle_restrict).trans (S.sup_pure middle)
  have value := congrArg Fin.val ((S.stable (toLast 0) delayedMiddle).trans restricted)
  change (endpointValues.map (toLast 0) (S.sup delayedMiddle) : endpointValues.obj 1).val =
    middle.val at value
  rw [endpointValues_map_val, middle_val] at value
  simp at value

end EndpointInclusion

end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.OrderedDiagram.UpperBound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.OrderedDiagram.UpperBound

/-- info: 'MinervaOrder.FutureEvidence.OrderedDiagram.upperBound_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.OrderedDiagram.upperBound_mono

/-- info: 'MinervaOrder.FutureEvidence.OrderedDiagram.upperBound_pure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.OrderedDiagram.upperBound_pure

/-- info: 'MinervaOrder.FutureEvidence.OrderedDiagram.upperBound_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.OrderedDiagram.upperBound_empty

/-- info: 'MinervaOrder.FutureEvidence.OrderedDiagram.upperBound_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.OrderedDiagram.upperBound_union

/-- info: 'MinervaOrder.FutureEvidence.OrderedDiagram.upperBound_restrict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.OrderedDiagram.upperBound_restrict

/-- info: 'MinervaOrder.FutureEvidence.OrderedDiagram.StableSuprema.sup_le_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.OrderedDiagram.StableSuprema.sup_le_iff

/-- info: 'MinervaOrder.FutureEvidence.OrderedDiagram.StableSuprema.sup_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.OrderedDiagram.StableSuprema.sup_unique

/-- info: 'MinervaOrder.FutureEvidence.OrderedDiagram.StableSuprema.sup_pure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.OrderedDiagram.StableSuprema.sup_pure

/-- info: 'MinervaOrder.FutureEvidence.OrderedDiagram.StableSuprema.sup_empty_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.OrderedDiagram.StableSuprema.sup_empty_le

/-- info: 'MinervaOrder.FutureEvidence.OrderedDiagram.StableSuprema.sup_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.OrderedDiagram.StableSuprema.sup_eq

/-- info: 'MinervaOrder.FutureEvidence.OrderedDiagram.StableSuprema.unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.OrderedDiagram.StableSuprema.unique

/-- info: 'MinervaOrder.FutureEvidence.OrderedDiagram.StableSuprema.action' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.OrderedDiagram.StableSuprema.action

/-- info: 'MinervaOrder.FutureEvidence.OrderedDiagram.StableSuprema.action_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.OrderedDiagram.StableSuprema.action_apply

/-- info: 'MinervaOrder.FutureEvidence.OrderedDiagram.StableSuprema.upperBound_join_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.OrderedDiagram.StableSuprema.upperBound_join_iff

/-- info: 'MinervaOrder.FutureEvidence.OrderedDiagram.StableSuprema.algebra' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.OrderedDiagram.StableSuprema.algebra

/-- info: 'MinervaOrder.FutureEvidence.OrderedDiagram.StableSuprema.algebra_action' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.OrderedDiagram.StableSuprema.algebra_action

/-- info: 'MinervaOrder.FutureEvidence.OrderedDiagram.StableSuprema.le_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.OrderedDiagram.StableSuprema.le_iff

/-- info: 'MinervaOrder.FutureEvidence.OrderedDiagram.ofAlgebra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.OrderedDiagram.ofAlgebra

/-- info: 'MinervaOrder.FutureEvidence.OrderedDiagram.StableSuprema.ofAlgebra' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.OrderedDiagram.StableSuprema.ofAlgebra

/-- info: 'MinervaOrder.FutureEvidence.OrderedDiagram.StableSuprema.ofAlgebra_action' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.OrderedDiagram.StableSuprema.ofAlgebra_action

/-- info: 'MinervaOrder.FutureEvidence.endpointStep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.endpointStep

/-- info: 'MinervaOrder.FutureEvidence.endpointStep_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.endpointStep_val

/-- info: 'MinervaOrder.FutureEvidence.endpointValues' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.endpointValues

/-- info: 'MinervaOrder.FutureEvidence.endpointValues_map_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.endpointValues_map_val

/-- info: 'MinervaOrder.FutureEvidence.endpointValues_fintype' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.endpointValues_fintype

/-- info: 'MinervaOrder.FutureEvidence.endpointValues_decidableEq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.endpointValues_decidableEq

/-- info: 'MinervaOrder.FutureEvidence.endpoint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.endpoint

/-- info: 'MinervaOrder.FutureEvidence.delayedMiddle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.delayedMiddle

/-- info: 'MinervaOrder.FutureEvidence.middle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.middle

/-- info: 'MinervaOrder.FutureEvidence.middle_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.middle_val

/-- info: 'MinervaOrder.FutureEvidence.delayedMiddle_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.delayedMiddle_current

/-- info: 'MinervaOrder.FutureEvidence.delayedMiddle_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.delayedMiddle_last

/-- info: 'MinervaOrder.FutureEvidence.top' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.top

/-- info: 'MinervaOrder.FutureEvidence.top_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.top_val

/-- info: 'MinervaOrder.FutureEvidence.endpointValues_map_top' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.endpointValues_map_top

/-- info: 'MinervaOrder.FutureEvidence.endpoint_stagewise_minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.endpoint_stagewise_minimum

/-- info: 'MinervaOrder.FutureEvidence.delayedMiddle_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.delayedMiddle_restrict

/-- info: 'MinervaOrder.FutureEvidence.endpoint_no_stableSuprema' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.endpoint_no_stableSuprema

/-- info: 'MinervaOrder.FutureEvidence.OrderedDiagram.StableSuprema.ofAlgebra_algebra' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.OrderedDiagram.StableSuprema.ofAlgebra_algebra
