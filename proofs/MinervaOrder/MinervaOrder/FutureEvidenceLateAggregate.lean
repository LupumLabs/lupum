import MinervaOrder.FutureEvidenceStableSuprema
import MinervaOrder.FutureEvidenceRetainedPair
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.Order.Hom.Basic

/-!
# Aggregation of algebras over a late-born index

A display with one tag, born at a late world, has the one-object category as its
contextual category. A full algebra over it is a join semilattice with bottom,
and reindexing along the display is evaluation at the late world. This module
constructs the left adjoint of that evaluation and proves that it is not the
pointwise coproduct.

The obstruction is general. In any full algebra, a world with a one-element
carrier forces every piece of evidence reachable from it to be the bottom of
its own world: the action at the first world has one possible value, and it
must bound the whole future cone. So an aggregate that is the zero algebra
while the tag is absent is the zero algebra wherever a profile can place
evidence. The pointwise coproduct has that shape, and it is refused.

The repair is the constant algebra. Let `d` be a late world: a terminal world
such that every world after `d` receives at most one arrow from each world.
The constant diagram at a join semilattice with bottom `S` is a full algebra.
Its action is the join of the component at the arrow into `d`, and every other
component is transported into that one. The current carrier stores a later
obligation; no current value of the absent tag is created.

Full algebra maps out of the constant algebra are in bijection with the maps
`S → Q(d)` that preserve bottom and binary joins, and the bijection is natural
in `Q`. The map back sends `s` at the world `c` to the action of `Q` on the
late profile of `g s`: empty until `d`, and the transported value from `d`
onward. This use of the action of `Q` on a profile with an empty current
component is the reason that maps must preserve the whole action. The unit of
the adjunction is the identity of `S`, so the insertion of existing evidence is
injective here.

Two tags with different fibers aggregate to the constant algebra at the product
of the fibers (`homEquivTwo`).

Boundary: the display itself, and the identification of its contextual category
with the one-object category, are not constructed. The adjunction is stated
against semilattice maps into the carrier at `d`, and not against the dependent
handlers of `FutureEvidenceDependentHandler`; that `aggregate` is an `Aggregate`
in the sense of `FutureEvidenceAggregate` is owed. Base change, tags born at
different worlds, and merging tags are owed. `FutureEvidenceTope` places the
aggregate on the tope of the worlds after `d`.
-/

namespace MinervaOrder.FutureEvidence

open CategoryTheory

universe u

variable {C : Type u} [Category.{u} C]

namespace AlgebraOrder

/-- The binary join is the least upper bound of its arguments. -/
theorem join_le {X : Algebra C} {c : C} {x y z : X.A.obj c} (left : Le X x z)
    (right : Le X y z) : Le X (join X x y) z := by
  change join X (join X x y) z = z
  rw [join_assoc, right, left]

/-- The left argument is below the binary join. -/
theorem le_join_left (X : Algebra C) {c : C} (x y : X.A.obj c) : Le X x (join X x y) := by
  change join X x (join X x y) = join X x y
  rw [← join_assoc, join_self]

/-- The middle-four interchange of the binary join. -/
theorem join_join_join_comm (X : Algebra C) {c : C} (w x y z : X.A.obj c) :
    join X (join X w x) (join X y z) = join X (join X w y) (join X x z) := by
  rw [join_assoc, ← join_assoc X x y z, join_comm X x y, join_assoc X y x z, ← join_assoc]

/-- World transport preserves the bottom. -/
theorem map_bottom (X : Algebra C) {c d : C} (f : c ⟶ d) :
    X.A.map f (Algebra.bottom X c) = Algebra.bottom X d := by
  have natural := X.a.naturality_apply f (Behavior.empty : Behavior X.A c)
  change X.a.app d ((Behavior.empty : Behavior X.A c).restrict f) =
    X.A.map f (X.a.app c Behavior.empty) at natural
  exact natural.symm

/-- A world with a one-element carrier forces the bottom on every piece of evidence that a
profile at that world can hold. The action has one possible value, and that value bounds the
whole future cone. -/
theorem eq_bottom_of_subsingleton (X : Algebra C) {c d : C} [Subsingleton (X.A.obj c)]
    (V : Behavior X.A c) (f : c ⟶ d) (p : X.A.obj d) (member : p ∈ V.app f) :
    p = Algebra.bottom X d := by
  have bound := action_upper_bound X V f p member
  rw [Subsingleton.elim (X.a.app c V) (Algebra.bottom X c), map_bottom] at bound
  exact Le.antisymm bound (bottom_le X p)

end AlgebraOrder

/-- A late world: terminal, and every world after it receives at most one arrow from each
world. -/
structure LateWorld (d : C) where
  terminal : Limits.IsTerminal d
  thin : ∀ {c e : C}, (d ⟶ e) → ∀ h h' : c ⟶ e, h = h'

namespace LateWorld

variable {d : C} (W : LateWorld d)

open Classical in
/-- The component of a late profile at a world: the transported value when the world is after
`d`, and nothing otherwise. -/
noncomputable def lateSet (B : C ⥤ Type u) (q : B.obj d) (e : C) : Finset (B.obj e) :=
  if reach : Nonempty (d ⟶ e) then {B.map reach.some q} else ∅

include W in
theorem mem_lateSet (B : C ⥤ Type u) (q : B.obj d) (e : C) (b : B.obj e) :
    b ∈ lateSet B q e ↔ ∃ k : d ⟶ e, B.map k q = b := by
  unfold lateSet
  split
  · rename_i reach
    rw [Finset.mem_singleton]
    constructor
    · intro same
      exact ⟨reach.some, same.symm⟩
    · rintro ⟨k, rfl⟩
      rw [W.thin k k reach.some]
  · rename_i unreached
    constructor
    · intro member
      exact absurd member (Finset.notMem_empty b)
    · rintro ⟨k, -⟩
      exact absurd ⟨k⟩ unreached

/-- The late profile of a value at `d`: no evidence before `d`, and the transported value at
every world after `d`. -/
noncomputable def late (B : C ⥤ Type u) (c : C) (q : B.obj d) : Behavior B c where
  app {e} _ := lateSet B q e
  transport := by
    intro e e' f g b member
    obtain ⟨k, rfl⟩ := (W.mem_lateSet B q e b).mp member
    exact (W.mem_lateSet B q e' _).mpr ⟨k ≫ g, B.map_comp_apply k g q⟩

theorem mem_late (B : C ⥤ Type u) (c : C) (q : B.obj d) {e : C} (h : c ⟶ e) (b : B.obj e) :
    b ∈ (W.late B c q).app h ↔ ∃ k : d ⟶ e, B.map k q = b :=
  W.mem_lateSet B q e b

/-- Restriction of a late profile is the late profile at the later world. -/
theorem late_restrict (B : C ⥤ Type u) {c c' : C} (f : c ⟶ c') (q : B.obj d) :
    (W.late B c q).restrict f = W.late B c' q :=
  Behavior.ext fun _ _ => rfl

/-- At `d` itself the late profile is the unit profile. -/
theorem late_self (B : C ⥤ Type u) (q : B.obj d) : W.late B d q = Behavior.pure q := by
  apply Behavior.ext
  intro e h
  ext b
  rw [mem_late, Behavior.pure_app_mem]
  constructor
  · rintro ⟨k, rfl⟩
    rw [W.thin k k h]
  · intro same
    exact ⟨h, same.symm⟩

/-- Value transport carries a late profile to the late profile of the image. -/
theorem late_map {B D : C ⥤ Type u} (θ : B ⟶ D) (c : C) (q : B.obj d) :
    (W.late B c q).map θ = W.late D c (θ.app d q) := by
  classical
  apply Behavior.ext
  intro e h
  ext y
  change y ∈ ((W.late B c q).app h).image (θ.app e) ↔ _
  rw [Finset.mem_image, mem_late]
  constructor
  · rintro ⟨b, member, rfl⟩
    obtain ⟨k, rfl⟩ := (W.mem_late B c q h b).mp member
    exact ⟨k, (θ.naturality_apply k q).symm⟩
  · rintro ⟨k, rfl⟩
    exact ⟨B.map k q, (W.mem_late B c q h _).mpr ⟨k, rfl⟩, θ.naturality_apply k q⟩

/-- The late profile has an empty current component before `d`. -/
theorem late_current_empty (B : C ⥤ Type u) {c : C} (before : IsEmpty (d ⟶ c)) (q : B.obj d) :
    (W.late B c q).app (𝟙 c) = ∅ := by
  ext b
  rw [mem_late]
  constructor
  · rintro ⟨k, -⟩
    exact before.elim k
  · intro member
    exact absurd member (Finset.notMem_empty b)

/-- The late profile places its value at the arrow into `d`. -/
theorem mem_late_terminal (B : C ⥤ Type u) (c : C) (q : B.obj d) :
    q ∈ (W.late B c q).app (W.terminal.from c) :=
  (W.mem_late B c q _ q).mpr ⟨𝟙 d, B.map_id_apply d q⟩

include W in
/-- The pointwise coproduct is refused. A full algebra with a one-element carrier at some
world has a one-element carrier at `d`: the late profile places every value of `d` in the
future cone of that world. -/
theorem eq_bottom_of_subsingleton (X : Algebra C) (c : C) [Subsingleton (X.A.obj c)]
    (q : X.A.obj d) : q = Algebra.bottom X d :=
  AlgebraOrder.eq_bottom_of_subsingleton X (W.late X.A c q) (W.terminal.from c) q
    (W.mem_late_terminal X.A c q)

include W in
/-- The same refusal as a statement about carriers. -/
theorem subsingleton_of_subsingleton (X : Algebra C) (c : C) [Subsingleton (X.A.obj c)] :
    Subsingleton (X.A.obj d) :=
  ⟨fun q q' => (W.eq_bottom_of_subsingleton X c q).trans
    (W.eq_bottom_of_subsingleton X c q').symm⟩

/-- The top of a preorder is a late world of its category. The two-world chain is the
instance `Fin 2`. -/
def ofOrderTop (P : Type u) [Preorder P] [OrderTop P] : LateWorld (⊤ : P) where
  terminal := Limits.IsTerminal.ofUniqueHom (fun _ => homOfLE le_top)
    (fun _ _ => Subsingleton.elim _ _)
  thin := fun _ _ _ => Subsingleton.elim _ _

variable (S : Type u) [SemilatticeSup S] [OrderBot S]

/-- The constant diagram at the semilattice. -/
abbrev constantDiagram (C : Type u) [Category.{u} C] (S : Type u) : C ⥤ Type u :=
  (Functor.const C).obj S

/-- The constant diagram with the order of the semilattice at every world. -/
def constantOrdered (C : Type u) [Category.{u} C] (S : Type u) [SemilatticeSup S] :
    OrderedDiagram C where
  P := constantDiagram C S
  le := fun {_} (x y : S) => x ≤ y
  refl := fun {_} (x : S) => le_refl x
  trans := fun {_} {x y z : S} (first : x ≤ y) (second : y ≤ z) => le_trans first second
  antisymm := fun {_} {x y : S} (first : x ≤ y) (second : y ≤ x) =>
    @le_antisymm S _ x y first second
  map_mono := fun {_ _} _ {x y : S} (below : x ≤ y) => below

/-- The aggregate supremum: the join of the component at the arrow into `d`. -/
def constantSup {c : C} (V : Behavior (constantDiagram C S) c) : S :=
  Finset.sup (α := S) (V.app (W.terminal.from c)) (fun s => s)

omit [SemilatticeSup S] [OrderBot S] in
include W in
/-- Every component of a profile of the constant diagram sits inside the component at the
arrow into `d`. -/
theorem mem_terminal_component {c e : C} (V : Behavior (constantDiagram C S) c) (f : c ⟶ e)
    (p : S) (member : p ∈ V.app f) : p ∈ V.app (W.terminal.from c) := by
  have step := V.transport f (W.terminal.from e) member
  rwa [W.terminal.hom_ext (f ≫ W.terminal.from e) (W.terminal.from c)] at step

/-- The constant diagram has stable suprema. -/
def constantSuprema : (constantOrdered C S).StableSuprema where
  sup V := W.constantSup S V
  upper := by
    intro c V e f p member
    exact Finset.le_sup (α := S) (f := fun s => s) (W.mem_terminal_component S V f p member)
  least := by
    intro c V y bound
    exact Finset.sup_le (α := S) fun p member => bound d (W.terminal.from c) p member
  stable := by
    intro c c' f V
    change W.constantSup S V = W.constantSup S (V.restrict f)
    exact congrArg (fun F : c ⟶ d => Finset.sup (α := S) (V.app F) (fun s => s))
      (W.terminal.hom_ext (W.terminal.from c) (f ≫ W.terminal.from c'))

/-- The aggregate of a semilattice over the late tag: the constant algebra. Its carrier before
`d` stores obligations that are born at `d`. -/
noncomputable def aggregate : Algebra C := (W.constantSuprema S).algebra

theorem aggregate_action {c : C} (V : Behavior (constantDiagram C S) c) :
    (W.aggregate S).a.app c V = W.constantSup S V := rfl

/-- The order of the aggregate is the order of the semilattice, at every world. -/
theorem aggregate_le_iff {c : C} (x y : S) :
    AlgebraOrder.Le (W.aggregate S) (c := c) x y ↔ x ≤ y :=
  (W.constantSuprema S).le_iff x y

/-- The bottom of the aggregate is the bottom of the semilattice, at every world. -/
theorem aggregate_bottom (c : C) : Algebra.bottom (W.aggregate S) c = (⊥ : S) := by
  change W.constantSup S (Behavior.empty : Behavior (constantDiagram C S) c) = ⊥
  exact Finset.sup_empty

/-- The join of the aggregate is the join of the semilattice, at every world. -/
theorem aggregate_join {c : C} (x y : S) :
    AlgebraOrder.join (W.aggregate S) (c := c) x y = x ⊔ y := by
  refine @le_antisymm S _ _ _ ?_ ?_
  · apply (W.aggregate_le_iff S (c := c) _ _).mp
    exact AlgebraOrder.join_le ((W.aggregate_le_iff S x _).mpr le_sup_left)
      ((W.aggregate_le_iff S y _).mpr le_sup_right)
  · have left := (W.aggregate_le_iff S (c := c) _ _).mp
      (AlgebraOrder.le_join_left (W.aggregate S) (c := c) x y)
    have right := (W.aggregate_le_iff S (c := c) _ _).mp
      (AlgebraOrder.le_join_left (W.aggregate S) (c := c) y x)
    rw [AlgebraOrder.join_comm] at right
    exact sup_le left right

/-- The aggregate is not zero before `d`: the late profile of `s` has an empty current
component and action `s`. A pointwise coproduct would return the only element of a
one-element carrier. -/
theorem aggregate_late (c : C) (s : S) :
    (W.aggregate S).a.app c (W.late (constantDiagram C S) c s) = s := by
  change W.constantSup S _ = s
  unfold constantSup
  have component : (W.late (constantDiagram C S) c s).app (W.terminal.from c) = {s} := by
    ext b
    rw [mem_late]
    constructor
    · rintro ⟨k, rfl⟩
      exact Finset.mem_singleton.mpr rfl
    · intro member
      exact ⟨𝟙 d, (Finset.mem_singleton.mp member).symm⟩
  rw [component]
  exact Finset.sup_singleton

/-- A map of the semilattice into the carrier of a full algebra at `d` that preserves bottom
and binary joins. These are the full algebra maps over the one-object contextual category of
the late tag. -/
structure LateHom (Q : Algebra C) (d : C) where
  toFun : S → Q.A.obj d
  map_bot : toFun ⊥ = Algebra.bottom Q d
  map_sup : ∀ s t, toFun (s ⊔ t) = AlgebraOrder.join Q (toFun s) (toFun t)

variable {S}

@[ext]
theorem LateHom.ext {Q : Algebra C} {g g' : LateHom S Q d} (same : g.toFun = g'.toFun) :
    g = g' := by
  cases g
  cases g'
  cases same
  rfl

/-- A bottom and join preserving map sends a finite join below every bound of the images. -/
theorem LateHom.sup_le {Q : Algebra C} {e : C} (φ : S → Q.A.obj e)
    (bot : φ ⊥ = Algebra.bottom Q e)
    (sup : ∀ s t, φ (s ⊔ t) = AlgebraOrder.join Q (φ s) (φ t))
    (F : Finset S) (z : Q.A.obj e) (bound : ∀ s ∈ F, AlgebraOrder.Le Q (φ s) z) :
    AlgebraOrder.Le Q (φ (Finset.sup F (fun s => s))) z := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty, bot]
    exact AlgebraOrder.bottom_le Q z
  | insert a F _ step =>
    rw [Finset.sup_insert, sup]
    exact AlgebraOrder.join_le (bound a (Finset.mem_insert_self a F))
      (step fun s member => bound s (Finset.mem_insert_of_mem member))

/-- Evaluation at `d` of a full algebra map out of the aggregate. -/
noncomputable def evaluate {Q : Algebra C} (h : W.aggregate S ⟶ Q) : LateHom S Q d where
  toFun s := h.f.app d s
  map_bot := by
    have step := Algebra.hom_bottom h d
    rwa [W.aggregate_bottom S d] at step
  map_sup s t := by
    have step := AlgebraOrder.hom_join h d s t
    rwa [W.aggregate_join S s t] at step

/-- The carrier map of the extension: the action of the target on the late profile. -/
noncomputable def extendCarrier {Q : Algebra C} (g : LateHom S Q d) :
    constantDiagram C S ⟶ Q.A where
  app c := ↾fun s => Q.a.app c (W.late Q.A c (g.toFun s))
  naturality c c' f := by
    ext s
    have natural := Q.a.naturality_apply f (W.late Q.A c (g.toFun s))
    change Q.a.app c' ((W.late Q.A c (g.toFun s)).restrict f) =
      Q.A.map f (Q.a.app c (W.late Q.A c (g.toFun s))) at natural
    rw [W.late_restrict] at natural
    exact natural

theorem extendCarrier_apply {Q : Algebra C} (g : LateHom S Q d) (c : C) (s : S) :
    (W.extendCarrier g).app c s = Q.a.app c (W.late Q.A c (g.toFun s)) := rfl

/-- The transported value is below the extension at every world after `d`. -/
theorem le_extendCarrier {Q : Algebra C} (g : LateHom S Q d) {e : C} (k : d ⟶ e) (s : S) :
    AlgebraOrder.Le Q (Q.A.map k (g.toFun s)) ((W.extendCarrier g).app e s) := by
  have bound := AlgebraOrder.action_upper_bound Q (W.late Q.A e (g.toFun s)) (𝟙 e)
    (Q.A.map k (g.toFun s)) ((W.mem_late Q.A e _ (𝟙 e) _).mpr ⟨k, rfl⟩)
  rwa [Q.A.map_id_apply] at bound

/-- A join preserving map is monotone. -/
theorem LateHom.monotone {Q : Algebra C} (g : LateHom S Q d) {s t : S} (below : s ≤ t) :
    AlgebraOrder.Le Q (g.toFun s) (g.toFun t) := by
  change AlgebraOrder.join Q (g.toFun s) (g.toFun t) = g.toFun t
  rw [← g.map_sup, sup_eq_right.mpr below]

/-- The extension is monotone in the semilattice argument. -/
theorem extendCarrier_monotone {Q : Algebra C} (g : LateHom S Q d) (c : C) {s t : S}
    (below : s ≤ t) :
    AlgebraOrder.Le Q ((W.extendCarrier g).app c s) ((W.extendCarrier g).app c t) := by
  apply AlgebraOrder.action_least
  intro e h p member
  obtain ⟨k, rfl⟩ := (W.mem_late Q.A c _ h p).mp member
  have natural := (W.extendCarrier g).naturality_apply h t
  change (W.extendCarrier g).app e t = Q.A.map h ((W.extendCarrier g).app c t) at natural
  rw [← natural]
  exact AlgebraOrder.Le.trans (AlgebraOrder.map_monotone Q k (g.monotone below))
    (W.le_extendCarrier g k t)

/-- The extension of a semilattice map to a full algebra map out of the aggregate. -/
noncomputable def extend {Q : Algebra C} (g : LateHom S Q d) : W.aggregate S ⟶ Q where
  f := W.extendCarrier g
  h := by
    ext c V
    change Behavior (constantDiagram C S) c at V
    change Q.a.app c (V.map (W.extendCarrier g)) =
      (W.extendCarrier g).app c (W.constantSup S V)
    apply AlgebraOrder.Le.antisymm
    · apply AlgebraOrder.action_least
      intro e f p member
      obtain ⟨s, hs, rfl⟩ := (Behavior.mem_map (W.extendCarrier g) V f p).mp member
      have natural := (W.extendCarrier g).naturality_apply f (W.constantSup S V)
      change (W.extendCarrier g).app e (W.constantSup S V) =
        Q.A.map f ((W.extendCarrier g).app c (W.constantSup S V)) at natural
      rw [← natural]
      exact W.extendCarrier_monotone g e
        (Finset.le_sup (α := S) (f := fun s => s) (W.mem_terminal_component S V f s hs))
    · apply AlgebraOrder.action_least
      intro e h p member
      obtain ⟨k, rfl⟩ := (W.mem_late Q.A c _ h p).mp member
      apply LateHom.sup_le (fun s => Q.A.map k (g.toFun s))
      · change Q.A.map k (g.toFun ⊥) = _
        rw [g.map_bot, AlgebraOrder.map_bottom]
      · intro s t
        change Q.A.map k (g.toFun (s ⊔ t)) = _
        rw [g.map_sup, AlgebraOrder.map_join]
      · intro s member
        have placed : s ∈ V.app h := by
          have step := V.transport (W.terminal.from c) k member
          rwa [W.thin k (W.terminal.from c ≫ k) h] at step
        have image : (W.extendCarrier g).app e s ∈ (V.map (W.extendCarrier g)).app h :=
          (Behavior.mem_map (W.extendCarrier g) V h _).mpr ⟨s, placed, rfl⟩
        exact AlgebraOrder.Le.trans (W.le_extendCarrier g k s)
          (AlgebraOrder.action_upper_bound Q _ h _ image)

theorem extend_apply {Q : Algebra C} (g : LateHom S Q d) (c : C) (s : S) :
    (W.extend g).f.app c s = Q.a.app c (W.late Q.A c (g.toFun s)) := rfl

/-- Evaluation of the extension returns the semilattice map. -/
theorem evaluate_extend {Q : Algebra C} (g : LateHom S Q d) : W.evaluate (W.extend g) = g := by
  apply LateHom.ext
  funext s
  change Q.a.app d (W.late Q.A d (g.toFun s)) = g.toFun s
  rw [W.late_self, Algebra.action_pure]

/-- A full algebra map out of the aggregate is the extension of its evaluation. The proof
presents `s` as the action of the aggregate on its late profile. -/
theorem extend_evaluate {Q : Algebra C} (h : W.aggregate S ⟶ Q) : W.extend (W.evaluate h) = h := by
  apply Monad.Algebra.Hom.ext
  ext c s
  change Q.a.app c (W.late Q.A c (h.f.app d s)) = h.f.app c s
  have action := Algebra.hom_action h c (W.late (W.aggregate S).A c s)
  have mapped := W.late_map h.f c s
  have presented := congrArg (fun x => h.f.app c x) (W.aggregate_late S c s)
  exact (congrArg (fun R => Q.a.app c R) mapped).symm.trans (action.symm.trans presented)

/-- The universal property of the aggregate: full algebra maps out of the constant algebra are
the bottom and join preserving maps into the carrier at `d`. -/
noncomputable def homEquiv (Q : Algebra C) : (W.aggregate S ⟶ Q) ≃ LateHom S Q d where
  toFun := W.evaluate
  invFun := W.extend
  left_inv := W.extend_evaluate
  right_inv := W.evaluate_extend

/-- Post-composition of a semilattice map with a full algebra map. -/
noncomputable def LateHom.comp {Q R : Algebra C} (g : LateHom S Q d) (m : Q ⟶ R) :
    LateHom S R d where
  toFun s := m.f.app d (g.toFun s)
  map_bot := by rw [g.map_bot, Algebra.hom_bottom]
  map_sup s t := by rw [g.map_sup, AlgebraOrder.hom_join]

/-- The bijection is natural in the target algebra. -/
theorem homEquiv_naturality {Q R : Algebra C} (h : W.aggregate S ⟶ Q) (m : Q ⟶ R) :
    W.homEquiv R (h ≫ m) = (W.homEquiv Q h).comp m := rfl

/-- The unit of the adjunction is the identity of the semilattice: existing evidence is
inserted injectively. -/
theorem homEquiv_id (s : S) : (W.homEquiv (W.aggregate S) (𝟙 _)).toFun s = s := rfl

section TwoTags

variable {T : Type u} [SemilatticeSup T] [OrderBot T]

/-- Copairing of two semilattice maps: the join of the two images. -/
noncomputable def LateHom.prod {Q : Algebra C} (g : LateHom S Q d) (h : LateHom T Q d) :
    LateHom (S × T) Q d where
  toFun st := AlgebraOrder.join Q (g.toFun st.1) (h.toFun st.2)
  map_bot := by
    change AlgebraOrder.join Q (g.toFun ⊥) (h.toFun ⊥) = _
    rw [g.map_bot, h.map_bot, AlgebraOrder.join_self]
  map_sup st st' := by
    change AlgebraOrder.join Q (g.toFun (st.1 ⊔ st'.1)) (h.toFun (st.2 ⊔ st'.2)) = _
    rw [g.map_sup, h.map_sup, AlgebraOrder.join_join_join_comm]

/-- Restriction of a semilattice map to the first tag. -/
def LateHom.fst {Q : Algebra C} (k : LateHom (S × T) Q d) : LateHom S Q d where
  toFun s := k.toFun (s, ⊥)
  map_bot := k.map_bot
  map_sup s s' := by
    rw [← k.map_sup]
    congr 1
    exact Prod.ext rfl (sup_idem ⊥).symm

/-- Restriction of a semilattice map to the second tag. -/
def LateHom.snd {Q : Algebra C} (k : LateHom (S × T) Q d) : LateHom T Q d where
  toFun t := k.toFun (⊥, t)
  map_bot := k.map_bot
  map_sup t t' := by
    rw [← k.map_sup]
    congr 1
    exact Prod.ext (sup_idem ⊥).symm rfl

/-- The product of two semilattices is their coproduct against every full algebra. -/
noncomputable def LateHom.prodEquiv (Q : Algebra C) :
    LateHom (S × T) Q d ≃ LateHom S Q d × LateHom T Q d where
  toFun k := (k.fst, k.snd)
  invFun gh := gh.1.prod gh.2
  left_inv k := by
    apply LateHom.ext
    funext st
    change AlgebraOrder.join Q (k.toFun (st.1, ⊥)) (k.toFun (⊥, st.2)) = k.toFun st
    rw [← k.map_sup]
    congr 1
    exact Prod.ext (sup_bot_eq st.1) (bot_sup_eq st.2)
  right_inv gh := by
    apply Prod.ext
    · apply LateHom.ext
      funext s
      change AlgebraOrder.join Q (gh.1.toFun s) (gh.2.toFun ⊥) = gh.1.toFun s
      rw [gh.2.map_bot, AlgebraOrder.join_bottom]
    · apply LateHom.ext
      funext t
      change AlgebraOrder.join Q (gh.1.toFun ⊥) (gh.2.toFun t) = gh.2.toFun t
      rw [gh.1.map_bot, AlgebraOrder.bottom_join]

/-- The aggregate over two late tags with different fibers: full algebra maps out of the
constant algebra at the product are the pairs of semilattice maps. The aggregate of a
dependent family is the constant algebra at the biproduct of the fibers, not a pointwise
coproduct. -/
noncomputable def homEquivTwo (Q : Algebra C) :
    (W.aggregate (S × T) ⟶ Q) ≃ LateHom S Q d × LateHom T Q d :=
  (W.homEquiv Q).trans (LateHom.prodEquiv Q)

end TwoTags

/-- Sequencing into the aggregate. A program returns tags of any value diagram, a value map
reads a semilattice element at each tag, and the handler stores the join of the late
obligations at the current world. Elimination along a semilattice map into `Q(d)` is
handling into `Q`. -/
theorem extend_handle {A D : C ⥤ Type u} {Q : Algebra C} (g : LateHom S Q d)
    (read : A ⟶ constantDiagram C S) (k : Program D A) :
    Program.handle (W.aggregate S) read k ≫ (W.extend g).f =
      Program.handle Q (read ≫ (W.extend g).f) k :=
  Program.handle_hom (W.extend g) read k

/-- The stored obligation is the join of every tag reading that the program places at the
arrow into `d`. A program with no current result can store a nonbottom obligation. -/
theorem handle_aggregate_apply {A D : C ⥤ Type u} (read : A ⟶ constantDiagram C S)
    (k : Program D A) (c : C) (x : D.obj c) :
    (Program.handle (W.aggregate S) read k).app c x =
      Finset.sup (α := S) (((k.app c x).map read).app (W.terminal.from c)) (fun s => s) := rfl

end LateWorld

end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.AlgebraOrder.join_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraOrder.join_le

/-- info: 'MinervaOrder.FutureEvidence.AlgebraOrder.le_join_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraOrder.le_join_left

/-- info: 'MinervaOrder.FutureEvidence.AlgebraOrder.join_join_join_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraOrder.join_join_join_comm

/-- info: 'MinervaOrder.FutureEvidence.AlgebraOrder.map_bottom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraOrder.map_bottom

/-- info: 'MinervaOrder.FutureEvidence.AlgebraOrder.eq_bottom_of_subsingleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraOrder.eq_bottom_of_subsingleton

/-- info: 'MinervaOrder.FutureEvidence.LateWorld' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.lateSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.lateSet

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.mem_lateSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.mem_lateSet

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.late' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.late

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.mem_late' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.mem_late

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.late_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.late_restrict

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.late_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.late_self

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.late_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.late_map

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.late_current_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.late_current_empty

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.mem_late_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.mem_late_terminal

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.eq_bottom_of_subsingleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.eq_bottom_of_subsingleton

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.subsingleton_of_subsingleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.subsingleton_of_subsingleton

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.ofOrderTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.ofOrderTop

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.constantDiagram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.constantDiagram

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.constantOrdered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.constantOrdered

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.constantSup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.constantSup

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.mem_terminal_component' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.mem_terminal_component

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.constantSuprema' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.constantSuprema

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.aggregate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.aggregate

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.aggregate_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.aggregate_action

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.aggregate_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.aggregate_le_iff

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.aggregate_bottom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.aggregate_bottom

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.aggregate_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.aggregate_join

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.aggregate_late' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.aggregate_late

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.LateHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.LateHom

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.LateHom.ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.LateHom.ext

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.LateHom.sup_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.LateHom.sup_le

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.evaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.evaluate

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.extendCarrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.extendCarrier

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.extendCarrier_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.extendCarrier_apply

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.le_extendCarrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.le_extendCarrier

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.LateHom.monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.LateHom.monotone

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.extendCarrier_monotone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.extendCarrier_monotone

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.extend

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.extend_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.extend_apply

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.evaluate_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.evaluate_extend

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.extend_evaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.extend_evaluate

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.homEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.homEquiv

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.LateHom.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.LateHom.comp

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.homEquiv_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.homEquiv_naturality

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.homEquiv_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.homEquiv_id

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.LateHom.prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.LateHom.prod

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.LateHom.fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.LateHom.fst

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.LateHom.snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.LateHom.snd

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.LateHom.prodEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.LateHom.prodEquiv

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.homEquivTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.homEquivTwo

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.extend_handle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.extend_handle

/-- info: 'MinervaOrder.FutureEvidence.LateWorld.handle_aggregate_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.LateWorld.handle_aggregate_apply
