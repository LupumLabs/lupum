import MinervaOrder.FutureEvidenceCut
import MinervaOrder.FutureEvidenceLateAggregate

/-!
# Merging cuts, transparent families, and the hereditary core

A history diagram `H` gives, at every world, the histories above that world.
Two histories at one world have a merging cosieve: the futures along which they
become equal. It contains the identity arrow exactly when the histories are
equal. The merging cut of an algebra element resolves its obligation along the
merging cosieve only. World transport commutes with merging cuts exactly.

A full algebra is transparent for `H` when every merging cut fixes every
element, at every world. The module proves three discriminators.

* Two histories that never merge force the bottom on a transparent carrier.
  A constant history diagram with two distinct values therefore forces every
  transparent algebra to be zero, which is why a universally transparent class
  is degenerate.
* A free algebra is transparent exactly when its generator diagram is empty at
  every world with two distinct histories. A current returned generator always
  separates two current histories.
* The constant algebra at a late world is transparent for every history diagram
  whose histories merge at the late world. It is not zero and it is not free: a
  nonfree summary can forget real nondeterminism.

The hereditary core keeps the elements whose transports are fixed by every
merging cut at every future world. Two separated histories at a later world
force the transport of every core element to that world to be the bottom; the
element itself can be nonzero when its transport is the bottom. The quantifier
over future worlds is necessary: in the constant algebra at a late world, with
one history now and two separated histories at the late world, the current
fixed-point test keeps every element, and the core keeps only the bottom.

The core is a full subalgebra, built by the general subalgebra construction of
this module. It is transparent, its inclusion is a full algebra map and an order
embedding, and full algebra maps out of a transparent algebra factor through it
uniquely. It is therefore the largest transparent full subalgebra. The core
selects safe evidence. No operation that converts arbitrary evidence into safe
evidence is constructed, and none is claimed.

Boundary: the base category has world arrows only. The history diagram is the
fiber diagram of an erasure over its contextual category; the erasure map, its
aggregate, and the counit criterion are not constructed here. The equation-
imposing reflector and its substitution failure are not modeled.
-/

namespace MinervaOrder.FutureEvidence

open CategoryTheory

universe u

variable {C : Type u} [Category.{u} C]

/-- The merging cosieve of two histories: the futures along which they become equal. -/
def merge (H : C ⥤ Type u) {c : C} (h h' : H.obj c) : Cosieve c where
  arrows f := H.map f h = H.map f h'
  closed g same := by
    rw [H.map_comp_apply, H.map_comp_apply, same]

namespace Merge

variable (H : C ⥤ Type u) {c : C}

/-- The merging cosieve contains the identity arrow exactly when the histories are equal. -/
theorem id_iff (h h' : H.obj c) : (merge H h h').arrows (𝟙 c) ↔ h = h' := by
  change H.map (𝟙 c) h = H.map (𝟙 c) h' ↔ _
  rw [H.map_id_apply, H.map_id_apply]

theorem self (h : H.obj c) : merge H h h = Cosieve.top c :=
  (merge H h h).eq_top_of_id ((id_iff H h h).mpr rfl)

theorem symm (h h' : H.obj c) : merge H h h' = merge H h' h := by
  ext d f
  exact eq_comm

/-- Restriction of the merging cosieve is the merging cosieve of the transported histories. -/
theorem restrict (h h' : H.obj c) {d : C} (f : c ⟶ d) :
    (merge H h h').restrict f = merge H (H.map f h) (H.map f h') := by
  ext e g
  change H.map (f ≫ g) h = H.map (f ≫ g) h' ↔ _
  rw [H.map_comp_apply, H.map_comp_apply]
  rfl

end Merge

/-- Two histories that no future merges. -/
def Separated (H : C ⥤ Type u) {c : C} (h h' : H.obj c) : Prop :=
  ∀ (d : C) (f : c ⟶ d), H.map f h ≠ H.map f h'

theorem Separated.merge_eq_bot {H : C ⥤ Type u} {c : C} {h h' : H.obj c}
    (separated : Separated H h h') : merge H h h' = Cosieve.bot c := by
  ext d f
  exact ⟨fun same => separated d f same, fun member => member.elim⟩

/-- The merging cut: the obligation of an element along the futures where two histories
agree. -/
noncomputable def mergeCut (X : Algebra C) (H : C ⥤ Type u) {c : C} (h h' : H.obj c)
    (x : X.A.obj c) : X.A.obj c :=
  cut X (merge H h h') x

namespace MergeCut

variable (X : Algebra C) (H : C ⥤ Type u) {c : C}

/-- World transport commutes with merging cuts exactly. -/
theorem map (h h' : H.obj c) {d : C} (f : c ⟶ d) (x : X.A.obj c) :
    X.A.map f (mergeCut X H h h' x) = mergeCut X H (H.map f h) (H.map f h') (X.A.map f x) := by
  change X.A.map f (cut X _ x) = cut X _ _
  rw [Cut.map, Merge.restrict]

/-- Every full algebra map commutes with merging cuts. -/
theorem hom {X Y : Algebra C} (g : X ⟶ Y) (h h' : H.obj c) (x : X.A.obj c) :
    g.f.app c (mergeCut X H h h' x) = mergeCut Y H h h' (g.f.app c x) :=
  Cut.hom g _ x

theorem self (h : H.obj c) (x : X.A.obj c) : mergeCut X H h h x = x := by
  change cut X _ x = x
  rw [Merge.self, Cut.top]

theorem symm (h h' : H.obj c) (x : X.A.obj c) : mergeCut X H h h' x = mergeCut X H h' h x := by
  change cut X _ x = cut X _ x
  rw [Merge.symm]

/-- The merging cut of separated histories is the bottom. -/
theorem of_separated {h h' : H.obj c} (separated : Separated H h h') (x : X.A.obj c) :
    mergeCut X H h h' x = Algebra.bottom X c := by
  change cut X _ x = _
  rw [separated.merge_eq_bot, Cut.bot]

end MergeCut

/-- A full algebra is transparent for a history diagram when every merging cut fixes every
element, at every world. -/
def Transparent (X : Algebra C) (H : C ⥤ Type u) : Prop :=
  ∀ (c : C) (h h' : H.obj c) (x : X.A.obj c), mergeCut X H h h' x = x

namespace Transparent

variable {X : Algebra C} {H : C ⥤ Type u}

/-- Two histories that never merge force the bottom on a transparent carrier. -/
theorem eq_bottom_of_separated (transparent : Transparent X H) {c : C} {h h' : H.obj c}
    (separated : Separated H h h') (x : X.A.obj c) : x = Algebra.bottom X c :=
  (transparent c h h' x).symm.trans (MergeCut.of_separated X H separated x)

/-- A universally transparent class is degenerate. A constant history diagram with two distinct
values has separated histories at every world, so every algebra transparent for it is zero.
This is the erasure of a duplicated constant tag. -/
theorem eq_bottom_of_constant {X : Algebra C} {T : Type u} {t t' : T} (distinct : t ≠ t')
    (transparent : Transparent X ((Functor.const C).obj T)) (c : C) (x : X.A.obj c) :
    x = Algebra.bottom X c :=
  transparent.eq_bottom_of_separated (h := t) (h' := t') (fun _ _ => distinct) x

end Transparent

/-- A free algebra is transparent exactly when its generator diagram is empty at every world
with two distinct histories. -/
theorem free_transparent_iff (E H : C ⥤ Type u) :
    Transparent (monad.free.obj E) H ↔
      ∀ (c : C) (h h' : H.obj c), h ≠ h' → IsEmpty (E.obj c) := by
  constructor
  · intro transparent c h h' distinct
    refine ⟨fun v => ?_⟩
    have fixed := transparent c h h' (Behavior.pure v)
    change cut (monad.free.obj E) _ (Behavior.pure v) = Behavior.pure v at fixed
    rw [Cut.free] at fixed
    have member : v ∈ ((Behavior.pure v).mask (merge H h h')).app (𝟙 c) := by
      rw [fixed, Behavior.pure_current]
      exact Finset.mem_singleton_self v
    rw [Behavior.mem_mask, Merge.id_iff] at member
    exact distinct member.1
  · intro empty c h h' R
    change cut (monad.free.obj E) _ R = R
    rw [Cut.free]
    apply Behavior.ext_mem
    intro d f b
    rw [Behavior.mem_mask]
    constructor
    · exact fun member => member.2
    · intro member
      refine ⟨?_, member⟩
      by_contra distinct
      exact (empty d _ _ distinct).elim b

namespace LateWorld

variable {d : C} (W : LateWorld d) (S : Type u) [SemilatticeSup S] [OrderBot S]

/-- In the constant algebra a cut by a cosieve with the arrow into the late world is the
identity: the whole obligation sits at that arrow. -/
theorem aggregate_cut {c : C} (M : Cosieve c) (inside : M.arrows (W.terminal.from c)) (s : S) :
    cut (W.aggregate S) M (c := c) s = s := by
  change W.constantSup S _ = s
  unfold constantSup
  have component : ((Behavior.pure (B := constantDiagram C S) (c := c) s).mask M).app
      (W.terminal.from c) = {s} := by
    ext b
    rw [Behavior.mem_mask, Behavior.pure_app_mem]
    constructor
    · intro member
      exact Finset.mem_singleton.mpr member.2
    · intro member
      exact ⟨inside, Finset.mem_singleton.mp member⟩
  exact (congrArg (fun F : Finset S => Finset.sup (α := S) F (fun s => s)) component).trans
    Finset.sup_singleton

/-- Exact erasure of real nondeterminism by a nonfree summary. The constant algebra is
transparent for every history diagram whose histories merge at the late world. The histories
before the late world can be distinct, and the algebra is not zero. -/
theorem aggregate_transparent (H : C ⥤ Type u) [Subsingleton (H.obj d)] :
    Transparent (W.aggregate S) H := by
  intro c h h' s
  exact W.aggregate_cut S _ (Subsingleton.elim _ _) s

/-- A cut of the constant algebra by a cosieve without the arrow into the late world is the
bottom. -/
theorem aggregate_cut_outside {c : C} (M : Cosieve c) (outside : ¬ M.arrows (W.terminal.from c))
    (s : S) : cut (W.aggregate S) M (c := c) s = (⊥ : S) := by
  change W.constantSup S _ = ⊥
  unfold constantSup
  have component : ((Behavior.pure (B := constantDiagram C S) (c := c) s).mask M).app
      (W.terminal.from c) = ∅ := by
    ext b
    rw [Behavior.mem_mask]
    constructor
    · intro member
      exact absurd member.1 outside
    · intro member
      exact absurd member (Finset.notMem_empty b)
  exact (congrArg (fun F : Finset S => Finset.sup (α := S) F (fun s => s)) component).trans
    Finset.sup_empty

end LateWorld

/-- A full subalgebra: a family of carrier subsets closed under world transport and under the
whole action. Closure under binary joins is not the hypothesis. -/
structure Algebra.Sub (X : Algebra C) where
  mem : ∀ c : C, X.A.obj c → Prop
  map_mem : ∀ {c d : C} (f : c ⟶ d) {x : X.A.obj c}, mem c x → mem d (X.A.map f x)
  action_mem : ∀ {c : C} (R : Behavior X.A c),
    (∀ (d : C) (f : c ⟶ d), ∀ x ∈ R.app f, mem d x) → mem c (X.a.app c R)

namespace Algebra.Sub

variable {X : Algebra C} (U : Algebra.Sub X)

/-- The carrier diagram of a full subalgebra. -/
def carrier : C ⥤ Type u where
  obj c := {x : X.A.obj c // U.mem c x}
  map f := ↾fun x => ⟨X.A.map f x.1, U.map_mem f x.2⟩
  map_id c := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Subtype.ext (X.A.map_id_apply c x.1)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Subtype.ext (X.A.map_comp_apply f g x.1)

/-- The inclusion of the carrier. -/
def inclusion : U.carrier ⟶ X.A where
  app _ := ↾fun x => x.1
  naturality _ _ _ := rfl

theorem mem_map_inclusion {c d : C} (R : Behavior U.carrier c) (f : c ⟶ d) (x : X.A.obj d)
    (member : x ∈ (R.map U.inclusion).app f) : U.mem d x := by
  obtain ⟨y, -, rfl⟩ := (Behavior.mem_map U.inclusion R f x).mp member
  exact y.2

/-- The ordered diagram of the subalgebra: the order of the ambient algebra. -/
def ordered : OrderedDiagram C where
  P := U.carrier
  le := fun {_} x y => AlgebraOrder.Le X x.1 y.1
  refl := fun {_} x => AlgebraOrder.Le.refl X x.1
  trans := fun {_ _ _ _} first second => AlgebraOrder.Le.trans first second
  antisymm := fun {_ _ _} first second => Subtype.ext (AlgebraOrder.Le.antisymm first second)
  map_mono := fun {_ _} f {_ _} below => AlgebraOrder.map_monotone X f below

/-- The ambient action restricts to stable suprema on the subalgebra. -/
noncomputable def suprema : U.ordered.StableSuprema where
  sup {c} V := ⟨X.a.app c (V.map U.inclusion),
    U.action_mem _ fun d f x member => U.mem_map_inclusion V f x member⟩
  upper := by
    intro c V d f p member
    exact AlgebraOrder.action_upper_bound X (V.map U.inclusion) f p.1
      ((Behavior.mem_map U.inclusion V f p.1).mpr ⟨p, member, rfl⟩)
  least := by
    intro c V y bound
    apply AlgebraOrder.action_least
    intro d f p member
    obtain ⟨q, hq, rfl⟩ := (Behavior.mem_map U.inclusion V f p).mp member
    exact bound d f q hq
  stable := by
    intro c d f V
    apply Subtype.ext
    exact AlgebraOrder.map_action X f (V.map U.inclusion)

/-- The full subalgebra as an algebra. No element is added and none is identified. -/
noncomputable def algebra : Algebra C := U.suprema.algebra

theorem algebra_action {c : C} (V : Behavior U.carrier c) :
    (U.algebra.a.app c V : U.carrier.obj c).1 = X.a.app c (V.map U.inclusion) := rfl

/-- The inclusion is a full algebra map. -/
noncomputable def incl : U.algebra ⟶ X where
  f := U.inclusion
  h := by
    ext c V
    rfl

/-- The inclusion is an order embedding. -/
theorem le_iff {c : C} (x y : U.carrier.obj c) :
    AlgebraOrder.Le U.algebra x y ↔ AlgebraOrder.Le X x.1 y.1 :=
  U.suprema.le_iff x y

/-- The inclusion is injective on full algebra maps. -/
theorem hom_ext {T : Algebra C} {g g' : T ⟶ U.algebra} (same : g ≫ U.incl = g' ≫ U.incl) :
    g = g' := by
  apply Monad.Algebra.Hom.ext
  ext c t
  apply Subtype.ext
  exact congrArg (fun m : T ⟶ X => m.f.app c t) same

/-- A full algebra map with image in the subalgebra factors through it. -/
noncomputable def lift {T : Algebra C} (g : T ⟶ X) (image : ∀ c t, U.mem c (g.f.app c t)) :
    T ⟶ U.algebra where
  f := {
    app := fun c => ↾fun t => ⟨g.f.app c t, image c t⟩
    naturality := by
      intro c d f
      ext t
      apply Subtype.ext
      exact g.f.naturality_apply f t }
  h := by
    ext c R
    apply Subtype.ext
    change Behavior T.A c at R
    change X.a.app c ((R.map _).map U.inclusion) = g.f.app c (T.a.app c R)
    rw [Behavior.map_map, Algebra.hom_action]
    rfl

theorem lift_incl {T : Algebra C} (g : T ⟶ X) (image : ∀ c t, U.mem c (g.f.app c t)) :
    U.lift g image ≫ U.incl = g := by
  apply Monad.Algebra.Hom.ext
  rfl

end Algebra.Sub

/-- The hereditary core: the elements whose transports are fixed by every merging cut at every
future world. -/
noncomputable def core (X : Algebra C) (H : C ⥤ Type u) : Algebra.Sub X where
  mem c x := ∀ (d : C) (f : c ⟶ d) (h h' : H.obj d),
    mergeCut X H h h' (X.A.map f x) = X.A.map f x
  map_mem := by
    intro c d f x member e g h h'
    rw [← X.A.map_comp_apply]
    exact member e (f ≫ g) h h'
  action_mem := by
    intro c R member d f h h'
    rw [AlgebraOrder.map_action]
    apply Cut.action_fixed
    intro e g x inside
    rw [Merge.restrict]
    have fixed := member e (f ≫ g) x inside e (𝟙 e) (H.map g h) (H.map g h')
    rwa [X.A.map_id_apply] at fixed

namespace Core

variable (X : Algebra C) (H : C ⥤ Type u)

/-- The core is transparent. -/
theorem transparent : Transparent (core X H).algebra H := by
  intro c h h' x
  apply Subtype.ext
  have commute := MergeCut.hom H (core X H).incl h h' x
  have fixed := x.2 c (𝟙 c) h h'
  rw [X.A.map_id_apply] at fixed
  exact commute.trans fixed

/-- A full algebra map out of a transparent algebra has its image in the core. -/
theorem mem_of_transparent {T : Algebra C} (transparent : Transparent T H) (g : T ⟶ X) (c : C)
    (t : T.A.obj c) : (core X H).mem c (g.f.app c t) := by
  intro d f h h'
  have natural := g.f.naturality_apply f t
  change g.f.app d (T.A.map f t) = X.A.map f (g.f.app c t) at natural
  rw [← natural, ← MergeCut.hom, transparent]

/-- The universal property of the core: full algebra maps out of a transparent algebra are the
full algebra maps into the core. -/
noncomputable def homEquiv {T : Algebra C} (transparent : Transparent T H) :
    (T ⟶ (core X H).algebra) ≃ (T ⟶ X) where
  toFun g := g ≫ (core X H).incl
  invFun g := (core X H).lift g (mem_of_transparent X H transparent g)
  left_inv _ := (core X H).hom_ext ((core X H).lift_incl _ _)
  right_inv g := (core X H).lift_incl g _

/-- The core is the largest transparent full subalgebra. -/
theorem largest (U : Algebra.Sub X) (transparent : Transparent U.algebra H) (c : C)
    (x : X.A.obj c) (member : U.mem c x) : (core X H).mem c x :=
  mem_of_transparent X H transparent U.incl c ⟨x, member⟩

/-- An algebra is transparent exactly when its core is the whole algebra. -/
theorem transparent_iff : Transparent X H ↔ ∀ (c : C) (x : X.A.obj c), (core X H).mem c x := by
  constructor
  · intro transparent c x
    exact mem_of_transparent X H transparent (𝟙 X) c x
  · intro whole c h h' x
    have fixed := whole c x c (𝟙 c) h h'
    rwa [X.A.map_id_apply] at fixed

/-- The core is idempotent: every element of the core is in the core of the core. -/
theorem idempotent (c : C) (x : (core X H).carrier.obj c) :
    (core (core X H).algebra H).mem c x :=
  (transparent_iff (core X H).algebra H).mp (transparent X H) c x

/-- Every full algebra map restricts to the cores. -/
noncomputable def map {Y : Algebra C} (g : X ⟶ Y) : (core X H).algebra ⟶ (core Y H).algebra :=
  (core Y H).lift ((core X H).incl ≫ g)
    (mem_of_transparent Y H (transparent X H) ((core X H).incl ≫ g))

/-- Late-born ambiguity. An element of the core has bottom transport to every world with two
separated histories, although no current pair of histories tests it. -/
theorem map_eq_bottom {c e : C} (f : c ⟶ e) {h h' : H.obj e} (separated : Separated H h h')
    (x : X.A.obj c) (member : (core X H).mem c x) : X.A.map f x = Algebra.bottom X e :=
  (member e f h h').symm.trans (MergeCut.of_separated X H separated _)

/-- The current fixed-point test is vacuous at a world with at most one history. -/
theorem current_fixed_of_subsingleton {c : C} [Subsingleton (H.obj c)] (h h' : H.obj c)
    (x : X.A.obj c) : mergeCut X H h h' x = x := by
  rw [Subsingleton.elim h' h, MergeCut.self]

end Core

/-- The current test is not the core. In the constant algebra at a late world, with two
separated histories at the late world, the core at every world is the bottom alone. A world
with one history passes the current test at every element. -/
theorem LateWorld.core_eq_bot {d : C} (W : LateWorld d) (S : Type u) [SemilatticeSup S]
    [OrderBot S] (H : C ⥤ Type u) {h h' : H.obj d} (separated : Separated H h h') (c : C) (s : S)
    (member : (core (W.aggregate S) H).mem c s) : s = ⊥ := by
  have step := Core.map_eq_bottom (W.aggregate S) H (W.terminal.from c) separated s member
  rw [W.aggregate_bottom S d] at step
  exact step

end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.merge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.merge

/-- info: 'MinervaOrder.FutureEvidence.Merge.id_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Merge.id_iff

/-- info: 'MinervaOrder.FutureEvidence.Merge.self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Merge.self

/-- info: 'MinervaOrder.FutureEvidence.Merge.symm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Merge.symm

/-- info: 'MinervaOrder.FutureEvidence.Merge.restrict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Merge.restrict

/-- info: 'MinervaOrder.FutureEvidence.Separated' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Separated

/-- info: 'MinervaOrder.FutureEvidence.Separated.merge_eq_bot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Separated.merge_eq_bot

/-- info: 'MinervaOrder.FutureEvidence.mergeCut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.mergeCut

/-- info: 'MinervaOrder.FutureEvidence.MergeCut.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.MergeCut.map

/-- info: 'MinervaOrder.FutureEvidence.MergeCut.hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.MergeCut.hom

/-- info: 'MinervaOrder.FutureEvidence.MergeCut.self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.MergeCut.self

/-- info: 'MinervaOrder.FutureEvidence.MergeCut.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.MergeCut.symm

/-- info: 'MinervaOrder.FutureEvidence.MergeCut.of_separated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.MergeCut.of_separated

/-- info: 'MinervaOrder.FutureEvidence.Transparent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Transparent

/-- info: 'MinervaOrder.FutureEvidence.Transparent.eq_bottom_of_separated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Transparent.eq_bottom_of_separated

/-- info: 'MinervaOrder.FutureEvidence.Transparent.eq_bottom_of_constant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Transparent.eq_bottom_of_constant

/-- info: 'MinervaOrder.FutureEvidence.free_transparent_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.free_transparent_iff

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.aggregate_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.aggregate_cut

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.aggregate_transparent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.aggregate_transparent

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.aggregate_cut_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.aggregate_cut_outside

/-- info: 'MinervaOrder.FutureEvidence.Algebra.Sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.Sub

/-- info: 'MinervaOrder.FutureEvidence.Algebra.Sub.carrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.Sub.carrier

/-- info: 'MinervaOrder.FutureEvidence.Algebra.Sub.inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.Sub.inclusion

/-- info: 'MinervaOrder.FutureEvidence.Algebra.Sub.mem_map_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.Sub.mem_map_inclusion

/-- info: 'MinervaOrder.FutureEvidence.Algebra.Sub.ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.Sub.ordered

/-- info: 'MinervaOrder.FutureEvidence.Algebra.Sub.suprema' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.Sub.suprema

/-- info: 'MinervaOrder.FutureEvidence.Algebra.Sub.algebra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.Sub.algebra

/-- info: 'MinervaOrder.FutureEvidence.Algebra.Sub.algebra_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.Sub.algebra_action

/-- info: 'MinervaOrder.FutureEvidence.Algebra.Sub.incl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.Sub.incl

/-- info: 'MinervaOrder.FutureEvidence.Algebra.Sub.le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.Sub.le_iff

/-- info: 'MinervaOrder.FutureEvidence.Algebra.Sub.hom_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.Sub.hom_ext

/-- info: 'MinervaOrder.FutureEvidence.Algebra.Sub.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.Sub.lift

/-- info: 'MinervaOrder.FutureEvidence.Algebra.Sub.lift_incl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.Sub.lift_incl

/-- info: 'MinervaOrder.FutureEvidence.core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.core

/-- info: 'MinervaOrder.FutureEvidence.Core.transparent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Core.transparent

/-- info: 'MinervaOrder.FutureEvidence.Core.mem_of_transparent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Core.mem_of_transparent

/-- info: 'MinervaOrder.FutureEvidence.Core.homEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Core.homEquiv

/-- info: 'MinervaOrder.FutureEvidence.Core.largest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Core.largest

/-- info: 'MinervaOrder.FutureEvidence.Core.transparent_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Core.transparent_iff

/-- info: 'MinervaOrder.FutureEvidence.Core.idempotent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Core.idempotent

/-- info: 'MinervaOrder.FutureEvidence.Core.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Core.map

/-- info: 'MinervaOrder.FutureEvidence.Core.map_eq_bottom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Core.map_eq_bottom

/-- info: 'MinervaOrder.FutureEvidence.Core.current_fixed_of_subsingleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Core.current_fixed_of_subsingleton

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.core_eq_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.core_eq_bot
