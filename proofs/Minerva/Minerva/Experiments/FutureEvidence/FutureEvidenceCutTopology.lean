import MinervaOrder.FutureEvidenceCut
import MinervaOrder.FutureEvidenceStableSuprema

/-!
# The cosieves that fix an element form a topology, and every topology arises

The question. For an algebra `X` of the profile monad and an element `x` at a world `a`,
which cosieves `S` at a future `f : a ⟶ c` fix the transport of `x`, in the sense
`cut X S (X.A.map f x) = X.A.map f x`? The hereditary core, and its restriction along a
functor, are conjunctions of such equations, so comparing them needs the exact closure
properties of this family and nothing more (packet, register Q420).

Definitions. `Family a`: for every arrow `f : a ⟶ c`, a set of cosieves at `c`.
`IsTopology K`: `K` holds the full cosieve, is closed under enlargement, under restriction
along an arrow, and has local character (if `S` is in `K` at `f` and `R` restricted along
every arrow `g` of `S` is in `K` at `f ≫ g`, then `R` is in `K` at `f`). This is a
Grothendieck topology on the futures of `a`, written for cosieves. `Fixes X x` is the family
of fixing cosieves. `Covers G` is the least topology that holds the family `G`, as an
inductive predicate.

Results. `fixes_isTopology`: the fixing cosieves of every element of every algebra form a
topology; local character is the cut inequality `Cut.le_iff`. `covers_le`: `Covers G` is
below every topology that holds `G`, so an element whose fixing family holds `G` is fixed by
every cosieve that `G` covers (`fixes_of_covers`). `covers_inter`: covering cosieves are
closed under intersection.

Realization. For every topology `K` on the futures of `a` there are an algebra
`realization hK` and an element `point hK` at `a` whose fixing family is exactly `K`
(`fixes_point_iff`). The carrier at `c` is the set of `K`-closed stable relations between
the futures `t : a ⟶ z` and the arrows `u : c ⟶ z` (`Sec K c`), ordered by inclusion and
transported by precomposition. The supremum of a profile is the closure of its union
(`suprema`), which is stable under transport before closing (`raw_restrict`). The point is
the closure of the diagonal. So the closure properties of `IsTopology` are the only laws
that fixing families satisfy in general.

Not claimed. The profiles in the realization may be replaced by arbitrary families without
change to the proof; that the realization is an algebra of the unrestricted power object is
not stated. Nothing here mentions a functor; restriction is in
`FutureEvidenceCoreCriterion`. The identification of `Sec K` with a direct image of a sheaf
subobject classifier is a paper remark of the packet and is not formalized.
-/

namespace Minerva.Experiments.FutureEvidence.CutTopology

open CategoryTheory MinervaOrder.FutureEvidence

universe u

variable {C : Type u} [Category.{u} C]

/-- For every future `f : a ⟶ c` of `a`, a set of cosieves at `c`. -/
abbrev Family (a : C) : Type u := ∀ c : C, (a ⟶ c) → Cosieve c → Prop

/-- A Grothendieck topology on the futures of `a`, written for cosieves. -/
structure IsTopology {a : C} (K : Family a) : Prop where
  top : ∀ {c : C} (f : a ⟶ c), K c f (Cosieve.top c)
  mono : ∀ {c : C} (f : a ⟶ c) {S T : Cosieve c}, K c f S → S.Le T → K c f T
  pull : ∀ {c d : C} (f : a ⟶ c) (g : c ⟶ d) {S : Cosieve c},
    K c f S → K d (f ≫ g) (S.restrict g)
  local_ : ∀ {c : C} (f : a ⟶ c) {S R : Cosieve c}, K c f S →
    (∀ (d : C) (g : c ⟶ d), S.arrows g → K d (f ≫ g) (R.restrict g)) → K c f R

/-- The cosieves that fix the transports of `x`. -/
def Fixes (X : Algebra C) {a : C} (x : X.A.obj a) : Family a :=
  fun _ f S => cut X S (X.A.map f x) = X.A.map f x

/-- **The fixing cosieves form a topology.** -/
theorem fixes_isTopology (X : Algebra C) {a : C} (x : X.A.obj a) : IsTopology (Fixes X x) where
  top f := Cut.top X _
  mono _ _ _ fixed below := Cut.fixed_of_le X below fixed
  pull f g S fixed := by
    change cut X (S.restrict g) (X.A.map (f ≫ g) x) = X.A.map (f ≫ g) x
    rw [X.A.map_comp_apply, ← Cut.map, fixed]
  local_ f S R fixed locally := by
    change cut X R (X.A.map f x) = X.A.map f x
    refine AlgebraOrder.Le.antisymm (Cut.le_self X R _) ?_
    have key : AlgebraOrder.Le X (cut X S (X.A.map f x)) (cut X R (X.A.map f x)) := by
      rw [Cut.le_iff]
      intro d g inside
      have step : cut X (R.restrict g) (X.A.map (f ≫ g) x) = X.A.map (f ≫ g) x :=
        locally d g inside
      rw [X.A.map_comp_apply] at step
      rw [Cut.map, step]
      exact AlgebraOrder.Le.refl X _
    rwa [fixed] at key

/-- The least topology that holds the family `G`. -/
inductive Covers {a : C} (G : Family a) : ∀ c : C, (a ⟶ c) → Cosieve c → Prop
  | gen {c : C} (f : a ⟶ c) {S : Cosieve c} : G c f S → Covers G c f S
  | top {c : C} (f : a ⟶ c) : Covers G c f (Cosieve.top c)
  | mono {c : C} (f : a ⟶ c) {S T : Cosieve c} : Covers G c f S → S.Le T → Covers G c f T
  | pull {c d : C} (f : a ⟶ c) (g : c ⟶ d) {S : Cosieve c} :
      Covers G c f S → Covers G d (f ≫ g) (S.restrict g)
  | trans {c : C} (f : a ⟶ c) {S R : Cosieve c} : Covers G c f S →
      (∀ (d : C) (g : c ⟶ d), S.arrows g → Covers G d (f ≫ g) (R.restrict g)) →
      Covers G c f R

theorem covers_isTopology {a : C} (G : Family a) : IsTopology (Covers G) where
  top f := Covers.top f
  mono f _ _ := Covers.mono f
  pull f g _ := Covers.pull f g
  local_ f _ _ := Covers.trans f

/-- `Covers G` is below every topology that holds `G`. -/
theorem covers_le {a : C} {G K : Family a} (hK : IsTopology K)
    (holds : ∀ (c : C) (f : a ⟶ c) (S : Cosieve c), G c f S → K c f S)
    {c : C} {f : a ⟶ c} {S : Cosieve c} (covers : Covers G c f S) : K c f S := by
  induction covers with
  | gen f member => exact holds _ f _ member
  | top f => exact hK.top f
  | mono f _ below ih => exact hK.mono f ih below
  | pull f g _ ih => exact hK.pull f g ih
  | trans f _ _ ih ih' => exact hK.local_ f ih ih'

/-- An element whose fixing family holds `G` is fixed by every cosieve that `G` covers. -/
theorem fixes_of_covers (X : Algebra C) {a : C} (x : X.A.obj a) {G : Family a}
    (holds : ∀ (c : C) (f : a ⟶ c) (S : Cosieve c), G c f S → Fixes X x c f S)
    {c : C} {f : a ⟶ c} {S : Cosieve c} (covers : Covers G c f S) : Fixes X x c f S :=
  covers_le (fixes_isTopology X x) holds covers

/-- A topology is closed under intersection. -/
theorem IsTopology.inter {a : C} {K : Family a} (hK : IsTopology K) {c : C} (f : a ⟶ c)
    {S T : Cosieve c} (hS : K c f S) (hT : K c f T) : K c f (S.inter T) := by
  refine hK.local_ f hS ?_
  intro d g inside
  refine hK.mono (f ≫ g) (hK.pull f g hT) ?_
  intro e k member
  exact ⟨S.closed k inside, member⟩

theorem covers_inter {a : C} {G : Family a} {c : C} (f : a ⟶ c) {S T : Cosieve c}
    (hS : Covers G c f S) (hT : Covers G c f T) : Covers G c f (S.inter T) :=
  (covers_isTopology G).inter f hS hT

/-! ## Realization of a topology -/

/-- A stable relation between the futures of `a` and the arrows out of `c` with the same
end. -/
structure Pre (a c : C) where
  rel : ∀ {z : C}, (a ⟶ z) → (c ⟶ z) → Prop
  stable : ∀ {z z' : C} (t : a ⟶ z) (u : c ⟶ z) (v : z ⟶ z'),
    rel t u → rel (t ≫ v) (u ≫ v)

/-- The continuations of a pair that land in the relation. -/
def Pre.along {a c : C} (W : Pre a c) {z : C} (t : a ⟶ z) (u : c ⟶ z) : Cosieve z where
  arrows v := W.rel (t ≫ v) (u ≫ v)
  closed g member := by
    have step := W.stable _ _ g member
    rwa [Category.assoc, Category.assoc] at step

theorem Pre.along_restrict {a c : C} (W : Pre a c) {z z' : C} (t : a ⟶ z) (u : c ⟶ z)
    (v : z ⟶ z') : (W.along t u).restrict v = W.along (t ≫ v) (u ≫ v) := by
  ext d w
  change W.rel (t ≫ v ≫ w) (u ≫ v ≫ w) ↔ W.rel ((t ≫ v) ≫ w) ((u ≫ v) ≫ w)
  rw [Category.assoc, Category.assoc]

/-- A `K`-closed stable relation: a pair is in the relation as soon as `K` covers its
continuations that are. -/
structure Sec {a : C} (K : Family a) (c : C) extends Pre a c where
  closed : ∀ {z : C} (t : a ⟶ z) (u : c ⟶ z), K z t (toPre.along t u) → rel t u

namespace Sec

variable {a : C} {K : Family a}

theorem ext_rel {c : C} {U V : Sec K c}
    (same : ∀ (z : C) (t : a ⟶ z) (u : c ⟶ z), U.rel t u ↔ V.rel t u) : U = V := by
  obtain ⟨⟨r, _⟩, _⟩ := U
  obtain ⟨⟨r', _⟩, _⟩ := V
  have equal : @r = @r' := by
    funext z t u
    exact propext (same z t u)
  subst equal
  rfl

/-- Inclusion of relations. -/
def Le {c : C} (U V : Sec K c) : Prop :=
  ∀ (z : C) (t : a ⟶ z) (u : c ⟶ z), U.rel t u → V.rel t u

/-- The closure of a stable relation. -/
def close (hK : IsTopology K) {c : C} (W : Pre a c) : Sec K c where
  rel t u := K _ t (W.along t u)
  stable t u v member := by
    have step := hK.pull t v member
    rwa [W.along_restrict] at step
  closed t u member := by
    refine hK.local_ t member ?_
    intro d g inside
    rw [W.along_restrict]
    exact inside

theorem le_close (hK : IsTopology K) {c : C} (W : Pre a c) {z : C} {t : a ⟶ z} {u : c ⟶ z}
    (member : W.rel t u) : (close hK W).rel t u :=
  hK.mono t (hK.top t) fun _ v _ => W.stable t u v member

theorem close_le (hK : IsTopology K) {c : C} (W : Pre a c) (U : Sec K c)
    (below : ∀ (z : C) (t : a ⟶ z) (u : c ⟶ z), W.rel t u → U.rel t u) :
    Le (close hK W) U :=
  fun _ t u member => U.closed t u (hK.mono t member fun _ _ inside => below _ _ _ inside)

/-- Transport along `g : c ⟶ c'`: precomposition. -/
def map (hK : IsTopology K) {c c' : C} (g : c ⟶ c') (U : Sec K c) : Sec K c' where
  rel t u := U.rel t (g ≫ u)
  stable t u v member := by
    have step := U.stable t (g ≫ u) v member
    rwa [Category.assoc] at step
  closed t u member := by
    refine U.closed t (g ≫ u) (hK.mono t member ?_)
    intro d v inside
    change U.rel (t ≫ v) ((g ≫ u) ≫ v)
    rw [Category.assoc]
    exact inside

/-- The diagram of closed relations. -/
def diagram (hK : IsTopology K) : C ⥤ Type u where
  obj c := Sec K c
  map g := ↾fun U => map hK g U
  map_id c := by
    apply ConcreteCategory.hom_ext
    intro U
    apply ext_rel
    intro z t u
    change U.rel t (𝟙 c ≫ u) ↔ U.rel t u
    rw [Category.id_comp]
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro U
    apply ext_rel
    intro z t u
    change U.rel t ((f ≫ g) ≫ u) ↔ U.rel t (f ≫ g ≫ u)
    rw [Category.assoc]

/-- Closed relations ordered by inclusion. -/
def ordered (hK : IsTopology K) : OrderedDiagram C where
  P := diagram hK
  le := fun {_} U V => Le U V
  refl := fun {_} _ _ _ _ member => member
  trans := fun {_ _ _ _} first second z t u member => second z t u (first z t u member)
  antisymm := fun {_ _ _} first second =>
    ext_rel fun z t u => ⟨first z t u, second z t u⟩
  map_mono := fun {_ _} g {_ _} below z t u member => below z t (g ≫ u) member

/-- The union of a profile of closed relations, before closing. -/
def raw (hK : IsTopology K) {c : C} (V : Behavior (diagram hK) c) : Pre a c where
  rel {z} t u := ∃ (d : C) (f : c ⟶ d) (U : Sec K d) (u' : d ⟶ z),
    U ∈ V.app f ∧ U.rel t u' ∧ f ≫ u' = u
  stable := by
    rintro z z' t u v ⟨d, f, U, u', member, inside, rfl⟩
    exact ⟨d, f, U, u' ≫ v, member, U.stable t u' v inside, (Category.assoc _ _ _).symm⟩

/-- The union commutes with transport before closing. -/
theorem raw_restrict (hK : IsTopology K) {c c' : C} (g : c ⟶ c')
    (V : Behavior (diagram hK) c) {z : C} (t : a ⟶ z) (u : c' ⟶ z) :
    (raw hK (V.restrict g)).rel t u ↔ (raw hK V).rel t (g ≫ u) := by
  constructor
  · rintro ⟨d, f, U, u', member, inside, rfl⟩
    exact ⟨d, g ≫ f, U, u', member, inside, Category.assoc _ _ _⟩
  · rintro ⟨d, f, U, u', member, inside, same⟩
    refine ⟨z, u, map hK u' U, 𝟙 z, ?_, ?_, Category.comp_id u⟩
    · have moved := V.transport f u' member
      rw [same] at moved
      exact moved
    · change U.rel t (u' ≫ 𝟙 z)
      rw [Category.comp_id]
      exact inside

/-- Closed relations have stable suprema: the closure of the union. -/
def suprema (hK : IsTopology K) : (ordered hK).StableSuprema where
  sup V := close hK (raw hK V)
  upper := by
    intro c V d f U member z t u inside
    exact le_close hK (raw hK V) ⟨d, f, U, u, member, inside, rfl⟩
  least := by
    intro c V Y bound
    apply close_le
    rintro z t u ⟨d, f, U, u', member, inside, rfl⟩
    exact bound d f U member z t u' inside
  stable := by
    intro c c' g V
    apply ext_rel
    intro z t u
    change K z t ((raw hK V).along t (g ≫ u)) ↔ K z t ((raw hK (V.restrict g)).along t u)
    have same : (raw hK V).along t (g ≫ u) = (raw hK (V.restrict g)).along t u := by
      ext d v
      change (raw hK V).rel (t ≫ v) ((g ≫ u) ≫ v) ↔
        (raw hK (V.restrict g)).rel (t ≫ v) (u ≫ v)
      rw [Category.assoc]
      exact (raw_restrict hK g V (t ≫ v) (u ≫ v)).symm
    rw [same]

end Sec

open Sec

variable {a : C} {K : Family a}

/-- The algebra of `K`-closed relations. -/
noncomputable def realization (hK : IsTopology K) : Algebra C := (suprema hK).algebra

theorem realization_le_iff (hK : IsTopology K) {c : C} (U V : Sec K c) :
    AlgebraOrder.Le (realization hK) U V ↔ Sec.Le U V :=
  (suprema hK).le_iff U V

/-- The diagonal: a future of `a` against itself. -/
def diagonal (a : C) : Pre a a where
  rel t u := u = t
  stable _ _ v same := by rw [same]

/-- The closure of the diagonal. -/
def point (hK : IsTopology K) : (realization hK).A.obj a := close hK (diagonal a)

/-- A closed relation cut down to the arrows of a cosieve, before closing. -/
def masked {c : C} (Y : Sec K c) (M : Cosieve c) : Pre a c where
  rel t u := Y.rel t u ∧ M.arrows u
  stable t u v member := ⟨Y.stable t u v member.1, M.closed v member.2⟩

/-- **Every topology is a fixing family.** The cosieves that fix the transports of
`point hK` in `realization hK` are exactly those of `K`. -/
theorem fixes_point_iff (hK : IsTopology K) {c : C} (f : a ⟶ c) (M : Cosieve c) :
    Fixes (realization hK) (point hK) c f M ↔ K c f M := by
  let X := realization hK
  let y : Sec K c := X.A.map f (point hK)
  have hy : ∀ {z : C} (t : a ⟶ z) (u : c ⟶ z),
      y.rel t u ↔ K z t ((diagonal a).along t (f ≫ u)) := fun _ _ => Iff.rfl
  constructor
  · intro fixed
    have fixed' : cut X M y = y := fixed
    let Z : Sec K c := close hK (masked y M)
    have below : AlgebraOrder.Le X (cut X M y) Z := by
      rw [Cut.le_iff]
      intro d g inside
      rw [realization_le_iff]
      intro z t u member
      exact le_close hK (masked y M) ⟨member, M.closed u inside⟩
    rw [fixed', realization_le_iff] at below
    have start : y.rel f (𝟙 c) := by
      rw [hy]
      refine hK.mono f (hK.top f) ?_
      intro d v _
      change (f ≫ 𝟙 c) ≫ v = f ≫ v
      rw [Category.comp_id]
    have result : K c f ((masked y M).along f (𝟙 c)) := below c f (𝟙 c) start
    refine hK.mono f result ?_
    intro d v member
    have inside : M.arrows (𝟙 c ≫ v) := member.2
    rwa [Category.id_comp] at inside
  · intro covers
    change cut X M y = y
    refine AlgebraOrder.Le.antisymm (Cut.le_self X M y) ?_
    rw [realization_le_iff]
    intro z t u member
    have transported : ∀ (d : C) (g : c ⟶ d), M.arrows g →
        Sec.Le (X.A.map g y) (X.A.map g (cut X M y)) := by
      intro d g inside
      rw [← realization_le_iff]
      exact (Cut.le_iff X M y (cut X M y)).mp (AlgebraOrder.Le.refl X _) d g inside
    apply (cut X M y : Sec K c).closed t u
    refine hK.local_ t ((hy t u).mp member) ?_
    intro z' v equal
    have equal' : (f ≫ u) ≫ v = t ≫ v := equal
    have pulled : K z' (f ≫ u ≫ v) (M.restrict (u ≫ v)) := hK.pull f (u ≫ v) covers
    rw [← Category.assoc, equal'] at pulled
    refine hK.mono (t ≫ v) pulled ?_
    intro e w inside
    have step : (X.A.map ((u ≫ v) ≫ w) y : Sec K e).rel ((t ≫ v) ≫ w) (𝟙 e) := by
      change y.rel ((t ≫ v) ≫ w) (((u ≫ v) ≫ w) ≫ 𝟙 e)
      rw [hy]
      refine hK.mono _ (hK.top _) ?_
      intro e' w' _
      change (f ≫ ((u ≫ v) ≫ w) ≫ 𝟙 e) ≫ w' = ((t ≫ v) ≫ w) ≫ w'
      rw [Category.comp_id, ← equal']
      simp only [Category.assoc]
    have moved := transported e ((u ≫ v) ≫ w) inside e ((t ≫ v) ≫ w) (𝟙 e) step
    change (cut X M y : Sec K c).rel ((t ≫ v) ≫ w) (((u ≫ v) ≫ w) ≫ 𝟙 e) at moved
    rw [Category.comp_id] at moved
    change (cut X M y : Sec K c).rel (t ≫ v ≫ w) (u ≫ v ≫ w)
    rw [← Category.assoc, ← Category.assoc u]
    exact moved

end Minerva.Experiments.FutureEvidence.CutTopology

/-- info: 'Minerva.Experiments.FutureEvidence.CutTopology.Family' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CutTopology.Family

/-- info: 'Minerva.Experiments.FutureEvidence.CutTopology.IsTopology' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CutTopology.IsTopology

/-- info: 'Minerva.Experiments.FutureEvidence.CutTopology.Fixes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CutTopology.Fixes

/-- info: 'Minerva.Experiments.FutureEvidence.CutTopology.fixes_isTopology' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CutTopology.fixes_isTopology

/-- info: 'Minerva.Experiments.FutureEvidence.CutTopology.Covers' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CutTopology.Covers

/-- info: 'Minerva.Experiments.FutureEvidence.CutTopology.covers_isTopology' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CutTopology.covers_isTopology

/-- info: 'Minerva.Experiments.FutureEvidence.CutTopology.covers_le' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CutTopology.covers_le

/-- info: 'Minerva.Experiments.FutureEvidence.CutTopology.fixes_of_covers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CutTopology.fixes_of_covers

/-- info: 'Minerva.Experiments.FutureEvidence.CutTopology.IsTopology.inter' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CutTopology.IsTopology.inter

/-- info: 'Minerva.Experiments.FutureEvidence.CutTopology.covers_inter' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CutTopology.covers_inter

/-- info: 'Minerva.Experiments.FutureEvidence.CutTopology.Pre' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CutTopology.Pre

/-- info: 'Minerva.Experiments.FutureEvidence.CutTopology.Pre.along' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CutTopology.Pre.along

/-- info: 'Minerva.Experiments.FutureEvidence.CutTopology.Pre.along_restrict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CutTopology.Pre.along_restrict

/-- info: 'Minerva.Experiments.FutureEvidence.CutTopology.Sec' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CutTopology.Sec

/-- info: 'Minerva.Experiments.FutureEvidence.CutTopology.Sec.ext_rel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CutTopology.Sec.ext_rel

/-- info: 'Minerva.Experiments.FutureEvidence.CutTopology.Sec.Le' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CutTopology.Sec.Le

/-- info: 'Minerva.Experiments.FutureEvidence.CutTopology.Sec.close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CutTopology.Sec.close

/-- info: 'Minerva.Experiments.FutureEvidence.CutTopology.Sec.le_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CutTopology.Sec.le_close

/-- info: 'Minerva.Experiments.FutureEvidence.CutTopology.Sec.close_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CutTopology.Sec.close_le

/-- info: 'Minerva.Experiments.FutureEvidence.CutTopology.Sec.map' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CutTopology.Sec.map

/-- info: 'Minerva.Experiments.FutureEvidence.CutTopology.Sec.diagram' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CutTopology.Sec.diagram

/-- info: 'Minerva.Experiments.FutureEvidence.CutTopology.Sec.ordered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CutTopology.Sec.ordered

/-- info: 'Minerva.Experiments.FutureEvidence.CutTopology.Sec.raw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CutTopology.Sec.raw

/-- info: 'Minerva.Experiments.FutureEvidence.CutTopology.Sec.raw_restrict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CutTopology.Sec.raw_restrict

/-- info: 'Minerva.Experiments.FutureEvidence.CutTopology.Sec.suprema' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CutTopology.Sec.suprema

/-- info: 'Minerva.Experiments.FutureEvidence.CutTopology.realization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CutTopology.realization

/-- info: 'Minerva.Experiments.FutureEvidence.CutTopology.realization_le_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CutTopology.realization_le_iff

/-- info: 'Minerva.Experiments.FutureEvidence.CutTopology.diagonal' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CutTopology.diagonal

/-- info: 'Minerva.Experiments.FutureEvidence.CutTopology.point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CutTopology.point

/-- info: 'Minerva.Experiments.FutureEvidence.CutTopology.masked' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CutTopology.masked

/-- info: 'Minerva.Experiments.FutureEvidence.CutTopology.fixes_point_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CutTopology.fixes_point_iff
