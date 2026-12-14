import MinervaOrder.FutureEvidenceTransparentCore

/-!
# Topes: the logic of shape constraints on worlds

A tope is an upward closed class of worlds. It gives a cosieve at every world:
the arrows that end in the tope. These cosieves are stable under restriction by
definition, so a tope is a shape constraint that every world reads in the same
way. Topes form a bounded lattice under intersection and union.

The cut along a tope is a full idempotent endomorphism of every full algebra. It
preserves the whole action, not only binary joins. The assignment of cuts to
topes is a lattice representation: the full tope gives the identity, an
intersection gives the composite, in either order, and a union gives the
pointwise join. The empty tope gives the bottom at every world.

The elements that the cut along a tope fixes are the computations determined on
the tope. They form a full subalgebra. It is monotone in the tope, and the
subalgebra of an intersection is the intersection of the subalgebras. On a free
algebra the determined elements are the profiles supported on the tope. The
constant aggregate at a late world is determined on the tope of the worlds
after it.

Boundary: the base category has world arrows only. A merging cosieve depends on
a pair of histories and is not the cosieve of a tope of the base.
-/

namespace MinervaOrder.FutureEvidence

open CategoryTheory

universe u

variable {C : Type u} [Category.{u} C]

/-- A tope: an upward closed class of worlds. -/
structure Tope (C : Type u) [Category.{u} C] where
  holds : C → Prop
  up : ∀ {c d : C}, (c ⟶ d) → holds c → holds d

namespace Tope

@[ext]
theorem ext {T U : Tope C} (same : ∀ c, T.holds c ↔ U.holds c) : T = U := by
  cases T
  cases U
  congr
  funext c
  exact propext (same c)

/-- The cosieve of a tope at a world: the arrows that end in the tope. -/
def cosieve (T : Tope C) (c : C) : Cosieve c where
  arrows {d} _ := T.holds d
  closed g member := T.up g member

/-- The cosieves of a tope are stable under restriction. -/
theorem cosieve_restrict (T : Tope C) {c d : C} (f : c ⟶ d) :
    (T.cosieve c).restrict f = T.cosieve d := rfl

/-- The full tope. -/
def top (C : Type u) [Category.{u} C] : Tope C := ⟨fun _ => True, fun _ _ => trivial⟩

/-- The empty tope. -/
def bot (C : Type u) [Category.{u} C] : Tope C := ⟨fun _ => False, fun _ member => member⟩

/-- Intersection of topes. -/
def inter (T U : Tope C) : Tope C :=
  ⟨fun c => T.holds c ∧ U.holds c, fun f member => ⟨T.up f member.1, U.up f member.2⟩⟩

/-- Union of topes. -/
def union (T U : Tope C) : Tope C :=
  ⟨fun c => T.holds c ∨ U.holds c, fun f member => member.imp (T.up f) (U.up f)⟩

/-- Inclusion of topes. -/
def Le (T U : Tope C) : Prop := ∀ c, T.holds c → U.holds c

/-- The worlds after a given world. -/
def after (d : C) : Tope C := ⟨fun e => Nonempty (d ⟶ e), fun f ⟨k⟩ => ⟨k ≫ f⟩⟩

theorem inter_comm (T U : Tope C) : T.inter U = U.inter T :=
  ext fun _ => and_comm

theorem inter_self (T : Tope C) : T.inter T = T :=
  ext fun _ => and_self_iff

theorem Le.cosieve {T U : Tope C} (below : T.Le U) (c : C) : (T.cosieve c).Le (U.cosieve c) :=
  fun d _ member => below d member

variable (T U : Tope C) (X : Algebra C)

/-- The cut along a tope, as a natural map of carriers. -/
noncomputable def cutNat : X.A ⟶ X.A where
  app c := ↾fun x => cut X (T.cosieve c) x
  naturality c d f := by
    ext x
    exact (Cut.map X f (T.cosieve c) x).symm

theorem cutNat_apply (c : C) (x : X.A.obj c) : (T.cutNat X).app c x = cut X (T.cosieve c) x := rfl

/-- The cut along a tope is a full algebra endomorphism: it preserves the whole action. -/
noncomputable def cutHom : X ⟶ X where
  f := T.cutNat X
  h := by
    ext c V
    change Behavior X.A c at V
    change X.a.app c (V.map (T.cutNat X)) = cut X (T.cosieve c) (X.a.app c V)
    rw [Cut.action_profile]
    congr 1

theorem cutHom_apply (c : C) (x : X.A.obj c) : (T.cutHom X).f.app c x = cut X (T.cosieve c) x := rfl

/-- The cut along the full tope is the identity. -/
theorem cutHom_top : (top C).cutHom X = 𝟙 X := by
  apply Monad.Algebra.Hom.ext
  ext c x
  exact Cut.top X x

/-- The cut along the empty tope is the bottom at every world. -/
theorem cutHom_bot (c : C) (x : X.A.obj c) : ((bot C).cutHom X).f.app c x = Algebra.bottom X c :=
  Cut.bot X x

/-- The cut along an intersection is the composite of the cuts. -/
theorem cutHom_inter : (T.inter U).cutHom X = U.cutHom X ≫ T.cutHom X := by
  apply Monad.Algebra.Hom.ext
  ext c x
  exact (Cut.comp X (T.cosieve c) (U.cosieve c) x).symm

/-- Cuts along topes commute. -/
theorem cutHom_comm : T.cutHom X ≫ U.cutHom X = U.cutHom X ≫ T.cutHom X := by
  rw [← cutHom_inter, ← cutHom_inter, inter_comm]

/-- The cut along a tope is idempotent. -/
theorem cutHom_idem : T.cutHom X ≫ T.cutHom X = T.cutHom X := by
  rw [← cutHom_inter, inter_self]

/-- The cut along a union is the pointwise join of the cuts. -/
theorem cutHom_union (c : C) (x : X.A.obj c) :
    ((T.union U).cutHom X).f.app c x =
      AlgebraOrder.join X ((T.cutHom X).f.app c x) ((U.cutHom X).f.app c x) :=
  Cut.union X (T.cosieve c) (U.cosieve c) x

/-- The cut is monotone in the tope. -/
theorem cutHom_mono {T U : Tope C} (below : T.Le U) (c : C) (x : X.A.obj c) :
    AlgebraOrder.Le X ((T.cutHom X).f.app c x) ((U.cutHom X).f.app c x) :=
  Cut.mono_cosieve X (below.cosieve c) x

/-- The computations determined on a tope: a full subalgebra. -/
noncomputable def determined : Algebra.Sub X where
  mem c x := cut X (T.cosieve c) x = x
  map_mem := by
    intro c d f x fixed
    have moved := Cut.map X f (T.cosieve c) x
    rw [fixed] at moved
    exact moved.symm
  action_mem := by
    intro c R fixed
    exact Cut.action_fixed X (T.cosieve c) R fun d f x member => fixed d f x member

/-- The image of the cut is the determined subalgebra. -/
theorem cutHom_determined (c : C) (x : X.A.obj c) :
    (T.determined X).mem c ((T.cutHom X).f.app c x) :=
  Cut.idem X (T.cosieve c) x

/-- The determined subalgebra is monotone in the tope. -/
theorem determined_mono {T U : Tope C} (below : T.Le U) (c : C) (x : X.A.obj c)
    (member : (T.determined X).mem c x) : (U.determined X).mem c x :=
  Cut.fixed_of_le X (below.cosieve c) member

/-- The determined subalgebra of an intersection is the intersection of the determined
subalgebras. -/
theorem determined_inter (c : C) (x : X.A.obj c) :
    ((T.inter U).determined X).mem c x ↔ (T.determined X).mem c x ∧ (U.determined X).mem c x := by
  constructor
  · intro member
    have left : (T.inter U).Le T := fun _ h => h.1
    have right : (T.inter U).Le U := fun _ h => h.2
    exact ⟨determined_mono X left c x member, determined_mono X right c x member⟩
  · rintro ⟨left, right⟩
    change cut X ((T.cosieve c).inter (U.cosieve c)) x = x
    rw [← Cut.comp, right, left]

/-- Every element is determined on the full tope. -/
theorem determined_top (c : C) (x : X.A.obj c) : ((top C).determined X).mem c x :=
  Cut.top X x

/-- A free computation is determined on a tope exactly when its profile is supported there. -/
theorem determined_free (E : C ⥤ Type u) (c : C) (R : Behavior E c) :
    (T.determined (monad.free.obj E)).mem c R ↔ R.mask (T.cosieve c) = R := by
  change cut (monad.free.obj E) (T.cosieve c) R = R ↔ _
  rw [Cut.free]
  exact Iff.rfl

end Tope

/-- The constant aggregate at a late world is determined on the tope of the worlds after it. -/
theorem LateWorld.aggregate_determined_after {d : C} (W : LateWorld d) (S : Type u)
    [SemilatticeSup S] [OrderBot S] (c : C) (s : S) :
    ((Tope.after d).determined (W.aggregate S)).mem c s :=
  W.aggregate_cut S ((Tope.after d).cosieve c) ⟨𝟙 d⟩ s

end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.Tope' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope

/-- info: 'MinervaOrder.FutureEvidence.Tope.ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.ext

/-- info: 'MinervaOrder.FutureEvidence.Tope.cosieve' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.cosieve

/-- info: 'MinervaOrder.FutureEvidence.Tope.cosieve_restrict' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.cosieve_restrict

/-- info: 'MinervaOrder.FutureEvidence.Tope.top' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.top

/-- info: 'MinervaOrder.FutureEvidence.Tope.bot' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.bot

/-- info: 'MinervaOrder.FutureEvidence.Tope.inter' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.inter

/-- info: 'MinervaOrder.FutureEvidence.Tope.union' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.union

/-- info: 'MinervaOrder.FutureEvidence.Tope.Le' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.Le

/-- info: 'MinervaOrder.FutureEvidence.Tope.after' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.after

/-- info: 'MinervaOrder.FutureEvidence.Tope.inter_comm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.inter_comm

/-- info: 'MinervaOrder.FutureEvidence.Tope.inter_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.inter_self

/-- info: 'MinervaOrder.FutureEvidence.Tope.Le.cosieve' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.Le.cosieve

/-- info: 'MinervaOrder.FutureEvidence.Tope.cutNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.cutNat

/-- info: 'MinervaOrder.FutureEvidence.Tope.cutNat_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.cutNat_apply

/-- info: 'MinervaOrder.FutureEvidence.Tope.cutHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.cutHom

/-- info: 'MinervaOrder.FutureEvidence.Tope.cutHom_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.cutHom_apply

/-- info: 'MinervaOrder.FutureEvidence.Tope.cutHom_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.cutHom_top

/-- info: 'MinervaOrder.FutureEvidence.Tope.cutHom_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.cutHom_bot

/-- info: 'MinervaOrder.FutureEvidence.Tope.cutHom_inter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.cutHom_inter

/-- info: 'MinervaOrder.FutureEvidence.Tope.cutHom_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.cutHom_comm

/-- info: 'MinervaOrder.FutureEvidence.Tope.cutHom_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.cutHom_idem

/-- info: 'MinervaOrder.FutureEvidence.Tope.cutHom_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.cutHom_union

/-- info: 'MinervaOrder.FutureEvidence.Tope.cutHom_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.cutHom_mono

/-- info: 'MinervaOrder.FutureEvidence.Tope.determined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.determined

/-- info: 'MinervaOrder.FutureEvidence.Tope.cutHom_determined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.cutHom_determined

/-- info: 'MinervaOrder.FutureEvidence.Tope.determined_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.determined_mono

/-- info: 'MinervaOrder.FutureEvidence.Tope.determined_inter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.determined_inter

/-- info: 'MinervaOrder.FutureEvidence.Tope.determined_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.determined_top

/-- info: 'MinervaOrder.FutureEvidence.Tope.determined_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Tope.determined_free

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.aggregate_determined_after' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.aggregate_determined_after
