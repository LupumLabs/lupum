import MinervaOrder.FutureEvidenceDelayedBirth
import MinervaOrder.FutureEvidenceHullCertificate
import Mathlib.CategoryTheory.SingleObj

/-!
# Controls for subsingleton and delayed evidence

The controls bound the subsingleton and delayed laws, and two general facts state where
the boundary is.

Selectors. On subsingleton profiles the current value is a natural selector
(`FutureEvidenceSubsingleton`). Let a constant diagram have at least two values. Then a natural
selector on all its currently inhabited profiles exists exactly when every world arrow is an
isomorphism (`selector_iff_isIso`). Thinness is not enough: on the two-world chain the profiles
`({false}, {false, true})` and `({true}, {false, true})` restrict to one profile and force two
selected values (`BorrowControls.no_selector`).

Regions. A profile has all its values born inside a region when it equals the hull of its
restriction to the region (`bornInside_iff`, for finite hulls). For an `Exact` region inclusion,
the action at such a profile is the action of the restricted algebra at the restriction
(`action_of_bornInside`). The region `{0}` of the two-world chain is `Exact`
(`BorrowControls.region_exact`). On it the late aggregate gives a descent counterexample: the
empty profile and the late profile of `true` restrict to one regional profile, and their actions
are `false` and `true` (`BorrowControls.no_descent`). The late profile is not born inside the
region (`BorrowControls.lateTrue_not_bornInside`), so this does not refute restriction.
Convexity is not enough for exactness. In the square of subsets of `Fin 2`, the lower region
without the merge `univ` is not stable, so its inclusion is not `Exact`
(`BorrowControls.corner_not_stable`, `BorrowControls.corner_not_exact`).

Birth arrows. In the one-world category of the natural numbers under multiplication, the arrow
`0` is not epi: `0 ≫ 0 = 0 ≫ 1`, and the arrows `0` and `1` send the value `1` to two different
values. So two factorizations of one arrow through a birth arrow that is not epi can carry two
values, and the delayed singleton needs the epi premise (`BorrowControls.nonEpi_control`).

The worlds of `step` and of the region use `Fin.mk`. The numeral instance of `Fin 2` depends on
the imports in scope and changes the axiom footprint; `Fin.mk` keeps the guards of `step`,
`Region`, `inclusion` and `origin` the same under every import set.

Boundary: the selector criterion is for constant diagrams with at least two values; a general
diagram stays a section problem. No criterion states which regions are `Exact`.

Placement. This module extends the existing FutureEvidence family and adds no new family to the
flat `MinervaOrder` tree. It is a leaf after `FutureEvidenceDelayedBirth` and
`FutureEvidenceHullCertificate`. The selector criterion extends the shared namespace
`MinervaOrder.FutureEvidence`, the born-inside reduction extends `WorldLift`, and the concrete
controls are in `BorrowControls`.
-/

namespace MinervaOrder.FutureEvidence

open CategoryTheory

universe u

section Selectors

variable {C : Type u} [Category.{u} C] (S : Type u)

/-- Over a groupoid of worlds every component of a profile of a constant diagram is the
current component. -/
theorem constant_app_eq_current (iso : ∀ {c d : C} (f : c ⟶ d), IsIso f) {c d : C}
    (R : Behavior (LateWorld.constantDiagram C S) c) (f : c ⟶ d) : R.app f = R.app (𝟙 c) := by
  ext x
  constructor
  · intro member
    have moved := R.transport f (inv f) member
    rwa [IsIso.hom_inv_id] at moved
  · intro member
    have moved := R.transport (𝟙 c) f member
    rwa [Category.id_comp] at moved

private noncomputable def pick {S : Type u} (s : Finset S) (nonempty : s.Nonempty) : S :=
  nonempty.choose

private theorem pick_congr {S : Type u} {s t : Finset S} (same : s = t) (hs : s.Nonempty)
    (ht : t.Nonempty) : pick s hs = pick t ht := by
  subst same
  rfl

/-- Over a groupoid of worlds a constant diagram has a natural selector: any fixed choice from
the current component. -/
noncomputable def groupoidSelector (iso : ∀ {c d : C} (f : c ⟶ d), IsIso f) :
    Selector (LateWorld.constantDiagram C S) where
  select := {
    app c := ↾fun R => pick (R.1.app (𝟙 c)) R.2
    naturality c d f := by
      apply ConcreteCategory.hom_ext
      intro R
      change pick _ (R.2.restrict f) = pick (R.1.app (𝟙 c)) R.2
      apply pick_congr
      change R.1.app (f ≫ 𝟙 d) = R.1.app (𝟙 c)
      exact constant_app_eq_current S iso R.1 (f ≫ 𝟙 d) }
  mem c R := R.2.choose_spec

private theorem isSplitMono_of_comp {c e e' : C} (g : c ⟶ e) (h : e ⟶ e')
    [IsSplitMono (g ≫ h)] : IsSplitMono g :=
  IsSplitMono.mk' ⟨h ≫ retraction (g ≫ h), by rw [← Category.assoc, IsSplitMono.id]⟩

open Classical in
/-- The value `v` at every split mono and the pair `{s₀, s₁}` elsewhere. -/
noncomputable def splitProfile {c : C} (s₀ s₁ v : S) (member : v = s₀ ∨ v = s₁) :
    Behavior (LateWorld.constantDiagram C S) c where
  app {e} f := (if IsSplitMono f then {v} else {s₀, s₁} : Finset S)
  transport := by
    intro e e' g h
    change ∀ x : S, x ∈ (if IsSplitMono g then {v} else {s₀, s₁} : Finset S) →
      x ∈ (if IsSplitMono (g ≫ h) then {v} else {s₀, s₁} : Finset S)
    intro x hx
    by_cases split : IsSplitMono (g ≫ h)
    · haveI := split
      rw [if_pos split]
      rwa [if_pos (isSplitMono_of_comp g h)] at hx
    · rw [if_neg split]
      by_cases left : IsSplitMono g
      · rw [if_pos left, Finset.mem_singleton] at hx
        subst x
        rcases member with rfl | rfl <;> simp
      · rwa [if_neg left] at hx

open Classical in
private theorem splitProfile_current {c : C} (s₀ s₁ v : S) (member : v = s₀ ∨ v = s₁) :
    v ∈ (splitProfile (c := c) S s₀ s₁ v member).app (𝟙 c) := by
  change v ∈ (if IsSplitMono (𝟙 c) then {v} else {s₀, s₁} : Finset S)
  rw [if_pos (inferInstance : IsSplitMono (𝟙 c))]
  exact Finset.mem_singleton_self v

open Classical in
private theorem splitProfile_restrict {c d : C} (s₀ s₁ v v' : S) (member : v = s₀ ∨ v = s₁)
    (member' : v' = s₀ ∨ v' = s₁) (f : c ⟶ d) (late : ¬ IsSplitMono f) :
    (splitProfile S s₀ s₁ v member).restrict f = (splitProfile S s₀ s₁ v' member').restrict f := by
  apply Behavior.ext
  intro e g
  change (if IsSplitMono (f ≫ g) then {v} else {s₀, s₁} : Finset S) =
    (if IsSplitMono (f ≫ g) then {v'} else {s₀, s₁} : Finset S)
  have notSplit : ¬ IsSplitMono (f ≫ g) := fun split => late (isSplitMono_of_comp f g)
  rw [if_neg notSplit, if_neg notSplit]

/-- A natural selector on a constant diagram with two distinct values makes every arrow split
mono. -/
theorem isSplitMono_of_selector {s₀ s₁ : S} (distinct : s₀ ≠ s₁)
    (sel : Selector (LateWorld.constantDiagram C S)) {c d : C} (f : c ⟶ d) : IsSplitMono f := by
  classical
  by_contra late
  let R (v : S) (member : v = s₀ ∨ v = s₁) : (inhabitedDiagram (LateWorld.constantDiagram C S)).obj c :=
    ⟨splitProfile S s₀ s₁ v member, ⟨v, splitProfile_current S s₀ s₁ v member⟩⟩
  have selected (v : S) (member : v = s₀ ∨ v = s₁) : sel.select.app c (R v member) = v := by
    have mem := sel.mem c (R v member)
    change _ ∈ (if IsSplitMono (𝟙 c) then {v} else {s₀, s₁} : Finset S) at mem
    rw [if_pos (inferInstance : IsSplitMono (𝟙 c)), Finset.mem_singleton] at mem
    exact mem
  have natural (v : S) (member : v = s₀ ∨ v = s₁) :
      sel.select.app d ((inhabitedDiagram _).map f (R v member)) = v :=
    (sel.select.naturality_apply f (R v member)).trans (selected v member)
  have same : (inhabitedDiagram (LateWorld.constantDiagram C S)).map f (R s₀ (Or.inl rfl)) =
      (inhabitedDiagram _).map f (R s₁ (Or.inr rfl)) :=
    Subtype.ext (splitProfile_restrict S s₀ s₁ s₀ s₁ (Or.inl rfl) (Or.inr rfl) f late)
  exact distinct ((natural s₀ (Or.inl rfl)).symm.trans
    ((congrArg (sel.select.app d) same).trans (natural s₁ (Or.inr rfl))))

/-- A natural selector on a constant diagram with two distinct values makes every arrow an
isomorphism: each retraction is split mono and split epi. -/
theorem isIso_of_selector {s₀ s₁ : S} (distinct : s₀ ≠ s₁)
    (sel : Selector (LateWorld.constantDiagram C S)) {c d : C} (f : c ⟶ d) : IsIso f := by
  haveI := isSplitMono_of_selector S distinct sel f
  haveI := isSplitMono_of_selector S distinct sel (retraction f)
  haveI : IsSplitEpi (retraction f) := IsSplitEpi.mk' ⟨f, IsSplitMono.id f⟩
  haveI : IsIso (retraction f) := isIso_of_mono_of_isSplitEpi (retraction f)
  have inverse : f = inv (retraction f) := IsIso.eq_inv_of_inv_hom_id (IsSplitMono.id f)
  exact ⟨⟨retraction f, IsSplitMono.id f,
    (congrArg (fun g => retraction f ≫ g) inverse).trans (IsIso.hom_inv_id _)⟩⟩

/-- The selector criterion: a constant diagram with two distinct values has a natural selector on
its currently inhabited profiles exactly when every world arrow is an isomorphism. -/
theorem selector_iff_isIso {s₀ s₁ : S} (distinct : s₀ ≠ s₁) :
    Nonempty (Selector (LateWorld.constantDiagram C S)) ↔ ∀ {c d : C} (f : c ⟶ d), IsIso f :=
  ⟨fun ⟨sel⟩ _ _ f => isIso_of_selector S distinct sel f,
    fun iso => ⟨groupoidSelector S iso⟩⟩

end Selectors

namespace WorldLift

variable {C D : Type u} [Category.{u} C] [Category.{u} D] (J : D ⥤ C)

/-- Every value of the profile is born inside the region: it is in the hull of the regional
restriction. -/
def BornInside {B : C ⥤ Type u} {d : D} (R : Behavior B (J.obj d)) : Prop :=
  ∀ (c : C) (f : J.obj d ⟶ c) (x : B.obj c), x ∈ R.app f → x ∈ hull J (R.precompose J) f

/-- A profile is born inside the region exactly when it is the hull of its restriction. -/
theorem bornInside_iff (finite : HullFinite J) {B : C ⥤ Type u} {d : D}
    (R : Behavior B (J.obj d)) :
    BornInside J R ↔ hullProfile J finite (R.precompose J) = R := by
  constructor
  · intro born
    apply Behavior.ext
    intro c f
    ext x
    rw [mem_hullProfile]
    exact ⟨fun member => (hull_le_iff J (R.precompose J) R).mpr
      (Behavior.Included.refl _) c f member, born c f x⟩
  · intro same c f x member
    rw [← same, mem_hullProfile] at member
    exact member

/-- For an exact region, the action at a profile born inside the region is the action of the
restricted algebra at its restriction. -/
theorem action_of_bornInside (exact : Exact J) (X : Algebra C) {d : D}
    (R : Behavior X.A (J.obj d)) (born : BornInside J R) :
    X.a.app (J.obj d) R = (restrictObj J exact X).a.app d (R.precompose J) := by
  rw [restrictObj_action, (bornInside_iff J exact.finite R).mp born]

end WorldLift

namespace BorrowControls

open WorldLift

/-- The constant diagram of booleans over the two-world chain. -/
abbrev Values : Fin 2 ⥤ Type := LateWorld.constantDiagram (Fin 2) Bool

/-- The arrow of the two-world chain. -/
def step : (⟨0, by decide⟩ : Fin 2) ⟶ ⟨1, by decide⟩ := homOfLE (by decide)

/-- The value `b` now and both values later. -/
def twoProfile (b : Bool) : Behavior Values 0 where
  app {e} _ := (if e = 0 then {b} else Finset.univ : Finset Bool)
  transport := by
    intro e e' f g
    change ∀ x : Bool, x ∈ (if e = 0 then {b} else Finset.univ : Finset Bool) →
      x ∈ (if e' = 0 then {b} else Finset.univ : Finset Bool)
    intro x member
    by_cases later : e' = 0
    · have below : e ≤ e' := leOfHom g
      rw [later] at below
      have earlier : e = 0 := le_antisymm below (Fin.zero_le e)
      rw [if_pos earlier] at member
      rw [if_pos later]
      exact member
    · rw [if_neg later]
      exact Finset.mem_univ x

/-- The value `b` is current in its profile. -/
theorem twoProfile_current (b : Bool) : b ∈ (twoProfile b).app (𝟙 0) := by
  change b ∈ (if (0 : Fin 2) = 0 then {b} else Finset.univ : Finset Bool)
  rw [if_pos rfl]
  exact Finset.mem_singleton_self b

/-- The two profiles restrict to one profile at the later world. -/
theorem twoProfile_restrict : (twoProfile false).restrict step = (twoProfile true).restrict step := by
  apply Behavior.ext
  intro e g
  have later : e ≠ 0 := by
    intro same
    subst same
    exact absurd (leOfHom g) (by decide)
  change (if e = 0 then {false} else Finset.univ : Finset Bool) =
    (if e = 0 then {true} else Finset.univ : Finset Bool)
  rw [if_neg later, if_neg later]

/-- The two-world chain is thin, and its boolean diagram has no natural selector on currently
inhabited profiles. -/
theorem no_selector : IsEmpty (Selector Values) := by
  constructor
  intro sel
  let R (b : Bool) : (inhabitedDiagram Values).obj 0 := ⟨twoProfile b, ⟨b, twoProfile_current b⟩⟩
  have selected (b : Bool) : sel.select.app 0 (R b) = b := by
    have mem := sel.mem 0 (R b)
    change _ ∈ (if (0 : Fin 2) = 0 then {b} else Finset.univ : Finset Bool) at mem
    rw [if_pos rfl, Finset.mem_singleton] at mem
    exact mem
  have natural (b : Bool) : sel.select.app 1 ((inhabitedDiagram Values).map step (R b)) = b :=
    (sel.select.naturality_apply step (R b)).trans (selected b)
  have same : (inhabitedDiagram Values).map step (R false) =
      (inhabitedDiagram Values).map step (R true) :=
    Subtype.ext twoProfile_restrict
  exact Bool.false_ne_true ((natural false).symm.trans
    ((congrArg (sel.select.app 1) same).trans (natural true)))

/-- The region `{0}` of the two-world chain. -/
abbrev Region : Type := { i : Fin 2 // i = ⟨0, by decide⟩ }

/-- The full inclusion of the region. -/
def inclusion : Region ⥤ Fin 2 := (Subtype.mono_coe fun i : Fin 2 => i = ⟨0, by decide⟩).functor

/-- The world of the region. -/
def origin : Region := ⟨⟨0, by decide⟩, rfl⟩

/-- The region inclusion is exact: its hulls are finite, and stability holds because the region
has one world and one arrow. -/
theorem region_exact : Exact inclusion := by
  apply exact_of_certificates inclusion (finiteCover_of_finite inclusion)
  intro d e a c f p
  refine ⟨⟨e, 𝟙 e, f, by rw [inclusion.map_id, Category.id_comp]⟩,
    homOfLE (le_of_eq (Subtype.ext (p.obj.2.trans e.2.symm))), Subsingleton.elim _ _,
    Subsingleton.elim _ _⟩

/-- The late world of the chain. -/
def late : LateWorld (⊤ : Fin 2) := LateWorld.ofOrderTop (Fin 2)

/-- The late aggregate of the booleans: its action is the join of the component at the arrow
into the late world. -/
noncomputable abbrev Aggregate : Algebra (Fin 2) := late.aggregate Bool

/-- The late profile of `true`: no value now, `true` at the late world. -/
noncomputable def lateTrue : Behavior Aggregate.A 0 :=
  late.late (LateWorld.constantDiagram (Fin 2) Bool) 0 true

/-- The empty profile and the late profile of `true` have one restriction to the region. -/
theorem restrict_agree :
    (Behavior.empty : Behavior Aggregate.A (inclusion.obj origin)).precompose inclusion =
      lateTrue.precompose inclusion := by
  apply Behavior.ext
  intro e g
  obtain ⟨e, he⟩ := e
  subst he
  symm
  change lateTrue.app (inclusion.map g) = ∅
  apply Finset.eq_empty_of_forall_notMem
  intro b member
  obtain ⟨k, -⟩ :=
    (late.mem_late (LateWorld.constantDiagram (Fin 2) Bool) 0 true (inclusion.map g) b).mp member
  exact absurd (leOfHom k) (by decide)

/-- At the empty profile the action is `false`. -/
theorem action_empty :
    Aggregate.a.app 0 (Behavior.empty : Behavior Aggregate.A 0) = false :=
  late.aggregate_bottom Bool 0

/-- At the late profile of `true` the action is `true`. -/
theorem action_late : Aggregate.a.app 0 lateTrue = true :=
  late.aggregate_late Bool 0 true

/-- Both profiles have an empty current component. -/
theorem current_empty :
    (Behavior.empty : Behavior Aggregate.A 0).app (𝟙 0) = ∅ ∧ lateTrue.app (𝟙 0) = ∅ :=
  ⟨rfl, late.late_current_empty (LateWorld.constantDiagram (Fin 2) Bool) (c := 0)
    ⟨fun k => absurd (leOfHom k) (by decide)⟩ true⟩

/-- The descent counterexample: the ambient action is not a function of the regional
restriction. -/
theorem no_descent : ¬ ∃ act : Behavior (inclusion ⋙ Aggregate.A) origin → Bool,
    ∀ R : Behavior Aggregate.A (inclusion.obj origin),
      Aggregate.a.app (inclusion.obj origin) R = act (R.precompose inclusion) := by
  rintro ⟨act, descends⟩
  have first := descends Behavior.empty
  have second := descends lateTrue
  rw [restrict_agree] at first
  change Aggregate.a.app 0 Behavior.empty = _ at first
  change Aggregate.a.app 0 lateTrue = _ at second
  rw [action_empty] at first
  rw [action_late] at second
  exact Bool.false_ne_true (first.trans second.symm)

/-- The late profile of `true` is not born inside the region. -/
theorem lateTrue_not_bornInside : ¬ BornInside inclusion (d := origin) lateTrue := by
  intro born
  have member := born 1 (late.terminal.from 0) true (late.mem_late_terminal (LateWorld.constantDiagram (Fin 2) Bool) 0 true)
  obtain ⟨e, h, g, -, x, hx, -⟩ := member
  rw [← restrict_agree] at hx
  exact Finset.notMem_empty x hx

/-- The square of worlds: the subsets of `Fin 2` under inclusion. `∅` is below `{0}` and
`{1}`, and both are below the merge `univ`. -/
abbrev Square : Type := Finset (Fin 2)

/-- The region without the merge. -/
abbrev Corner : Type := { s : Square // s ≠ Finset.univ }

/-- The full inclusion of the corner region. -/
def cornerInclusion : Corner ⥤ Square :=
  (Subtype.mono_coe fun s : Square => s ≠ Finset.univ).functor

/-- The corner region is a lower set, so it is convex. -/
theorem corner_lower (s t : Square) (below : s ≤ t) (inside : t ≠ Finset.univ) :
    s ≠ Finset.univ := by
  rintro rfl
  exact inside (top_unique below)

/-- The source world of the corner. -/
def bottomCorner : Corner := ⟨∅, by decide⟩

/-- The world `{0}` of the corner. -/
def leftCorner : Corner := ⟨{0}, by decide⟩

private theorem above_point (s : Square) (i : Fin 2) (below : ({i} : Square) ⊆ s)
    (inside : s ≠ Finset.univ) : s = {i} := by
  ext x
  constructor
  · intro member
    rw [Finset.mem_singleton]
    by_contra other
    apply inside
    ext y
    simp only [Finset.mem_univ, iff_true]
    by_cases same : y = i
    · rw [same]
      exact below (Finset.mem_singleton_self i)
    · have : y = x := by omega
      rw [this]
      exact member
  · intro member
    rw [Finset.mem_singleton] at member
    rw [member]
    exact below (Finset.mem_singleton_self i)

/-- A value born at `{1}` inside the corner. -/
def branchProfile :
    Behavior (cornerInclusion ⋙ LateWorld.constantDiagram Square Bool) bottomCorner where
  app {e} _ := (if e.1 = {1} then {true} else ∅ : Finset Bool)
  transport := by
    intro e e' f g
    change ∀ x : Bool, x ∈ (if e.1 = {1} then {true} else ∅ : Finset Bool) →
      x ∈ (if e'.1 = {1} then {true} else ∅ : Finset Bool)
    intro x member
    by_cases born : e.1 = {1}
    · have below : e.1 ⊆ e'.1 := leOfHom g
      rw [born] at below
      rw [if_pos born] at member
      rw [if_pos (above_point e'.1 1 below e'.2)]
      exact member
    · rw [if_neg born] at member
      exact absurd member (Finset.notMem_empty x)

/-- The arrow into the merge from the source world. -/
def toMerge : (∅ : Square) ⟶ Finset.univ := homOfLE (Finset.empty_subset _)

/-- The arrow into the merge from `{0}`. -/
def sideToMerge : ({0} : Square) ⟶ Finset.univ := homOfLE (Finset.subset_univ _)

/-- The region arrow from the source world to `{0}`. -/
def toSide : bottomCorner ⟶ leftCorner := homOfLE (Finset.empty_subset _)

/-- The born value reaches the merge through `{1}`. -/
theorem true_mem_hull : true ∈ hull cornerInclusion (c := Finset.univ) branchProfile toMerge := by
  refine ⟨⟨{1}, by decide⟩, homOfLE (Finset.empty_subset _), homOfLE (Finset.subset_univ _),
    Subsingleton.elim _ _, true, ?_, rfl⟩
  change true ∈ (if ({1} : Square) = {1} then {true} else ∅ : Finset Bool)
  rw [if_pos rfl]
  exact Finset.mem_singleton_self true

/-- After restriction to `{0}` the born value is out of reach: from `{0}` the region has only
the identity. -/
theorem true_not_mem_restricted_hull :
    true ∉ hull cornerInclusion (c := Finset.univ) (branchProfile.restrict toSide) sideToMerge := by
  rintro ⟨e, h, g, -, x, member, -⟩
  have below : ({0} : Square) ⊆ e.1 := leOfHom h
  have same := above_point e.1 0 below e.2
  change x ∈ (if e.1 = {1} then {true} else ∅ : Finset Bool) at member
  rw [same, if_neg (by decide)] at member
  exact Finset.notMem_empty x member

/-- The corner region is convex and has the merge outside it; it is not stable. -/
theorem corner_not_stable : ¬ HullStable cornerInclusion := by
  intro stable
  have same := stable (LateWorld.constantDiagram Square Bool) bottomCorner leftCorner
    branchProfile toSide Finset.univ sideToMerge
  apply true_not_mem_restricted_hull
  rw [same]
  have arrow : cornerInclusion.map toSide ≫ sideToMerge = toMerge := Subsingleton.elim _ _
  rw [arrow]
  exact true_mem_hull

/-- So a convex region inclusion need not be exact. -/
theorem corner_not_exact : ¬ Exact cornerInclusion :=
  fun exact => corner_not_stable exact.stable

/-- The one world of the natural numbers under multiplication. -/
abbrev star : SingleObj ℕ := SingleObj.star ℕ

/-- Multiplication acts on the natural numbers. -/
def scaling : SingleObj ℕ ⥤ Type where
  obj _ := ℕ
  map k := ↾fun x : ℕ => (show ℕ from k) * x
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro x
    exact one_mul x
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    exact mul_assoc (show ℕ from g) (show ℕ from f) x

/-- The arrow of the one world given by a natural number. -/
def arrow (n : ℕ) : star ⟶ star := n

/-- The non-epi control: `0 ≫ 0 = 0 ≫ 1` for the arrow `0`, and the arrows `0` and `1` send the
value `1` to two different values. So the delayed formula can have two values at one arrow, and
the epi premise of `delayed` cannot be dropped. -/
theorem nonEpi_control :
    ¬ Epi (arrow 0) ∧ arrow 0 ≫ arrow 0 = arrow 0 ≫ arrow 1 ∧
      scaling.map (arrow 0) (1 : ℕ) ≠ scaling.map (arrow 1) (1 : ℕ) := by
  have coequalizes : arrow 0 ≫ arrow 0 = arrow 0 ≫ arrow 1 := by
    change (0 : ℕ) * 0 = 1 * 0
    rfl
  refine ⟨fun epi => ?_, coequalizes, ?_⟩
  · have same : arrow 0 = arrow 1 := (cancel_epi (arrow 0)).mp coequalizes
    exact Nat.zero_ne_one same
  · change (0 : ℕ) * 1 ≠ 1 * 1
    decide

end BorrowControls

end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.constant_app_eq_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.constant_app_eq_current

/-- info: 'MinervaOrder.FutureEvidence.groupoidSelector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.groupoidSelector

/-- info: 'MinervaOrder.FutureEvidence.splitProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.splitProfile

/-- info: 'MinervaOrder.FutureEvidence.isSplitMono_of_selector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.isSplitMono_of_selector

/-- info: 'MinervaOrder.FutureEvidence.isIso_of_selector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.isIso_of_selector

/-- info: 'MinervaOrder.FutureEvidence.selector_iff_isIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.selector_iff_isIso

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.BornInside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.BornInside

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.bornInside_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.bornInside_iff

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.action_of_bornInside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.action_of_bornInside

/-- info: 'MinervaOrder.FutureEvidence.BorrowControls.Values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BorrowControls.Values

/-- info: 'MinervaOrder.FutureEvidence.BorrowControls.step' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BorrowControls.step

/-- info: 'MinervaOrder.FutureEvidence.BorrowControls.twoProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BorrowControls.twoProfile

/-- info: 'MinervaOrder.FutureEvidence.BorrowControls.twoProfile_current' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BorrowControls.twoProfile_current

/-- info: 'MinervaOrder.FutureEvidence.BorrowControls.twoProfile_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BorrowControls.twoProfile_restrict

/-- info: 'MinervaOrder.FutureEvidence.BorrowControls.no_selector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BorrowControls.no_selector

/-- info: 'MinervaOrder.FutureEvidence.BorrowControls.Region' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BorrowControls.Region

/-- info: 'MinervaOrder.FutureEvidence.BorrowControls.inclusion' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BorrowControls.inclusion

/-- info: 'MinervaOrder.FutureEvidence.BorrowControls.origin' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BorrowControls.origin

/-- info: 'MinervaOrder.FutureEvidence.BorrowControls.region_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BorrowControls.region_exact

/-- info: 'MinervaOrder.FutureEvidence.BorrowControls.late' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BorrowControls.late

/-- info: 'MinervaOrder.FutureEvidence.BorrowControls.Aggregate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BorrowControls.Aggregate

/-- info: 'MinervaOrder.FutureEvidence.BorrowControls.lateTrue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BorrowControls.lateTrue

/-- info: 'MinervaOrder.FutureEvidence.BorrowControls.restrict_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BorrowControls.restrict_agree

/-- info: 'MinervaOrder.FutureEvidence.BorrowControls.action_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BorrowControls.action_empty

/-- info: 'MinervaOrder.FutureEvidence.BorrowControls.action_late' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BorrowControls.action_late

/-- info: 'MinervaOrder.FutureEvidence.BorrowControls.current_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BorrowControls.current_empty

/-- info: 'MinervaOrder.FutureEvidence.BorrowControls.no_descent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BorrowControls.no_descent

/-- info: 'MinervaOrder.FutureEvidence.BorrowControls.lateTrue_not_bornInside' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BorrowControls.lateTrue_not_bornInside

/-- info: 'MinervaOrder.FutureEvidence.BorrowControls.Square' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BorrowControls.Square

/-- info: 'MinervaOrder.FutureEvidence.BorrowControls.Corner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BorrowControls.Corner

/-- info: 'MinervaOrder.FutureEvidence.BorrowControls.cornerInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BorrowControls.cornerInclusion

/-- info: 'MinervaOrder.FutureEvidence.BorrowControls.corner_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BorrowControls.corner_lower

/-- info: 'MinervaOrder.FutureEvidence.BorrowControls.bottomCorner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BorrowControls.bottomCorner

/-- info: 'MinervaOrder.FutureEvidence.BorrowControls.leftCorner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BorrowControls.leftCorner

/-- info: 'MinervaOrder.FutureEvidence.BorrowControls.branchProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BorrowControls.branchProfile

/-- info: 'MinervaOrder.FutureEvidence.BorrowControls.toMerge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BorrowControls.toMerge

/-- info: 'MinervaOrder.FutureEvidence.BorrowControls.sideToMerge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BorrowControls.sideToMerge

/-- info: 'MinervaOrder.FutureEvidence.BorrowControls.toSide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BorrowControls.toSide

/-- info: 'MinervaOrder.FutureEvidence.BorrowControls.true_mem_hull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BorrowControls.true_mem_hull

/-- info: 'MinervaOrder.FutureEvidence.BorrowControls.true_not_mem_restricted_hull' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BorrowControls.true_not_mem_restricted_hull

/-- info: 'MinervaOrder.FutureEvidence.BorrowControls.corner_not_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BorrowControls.corner_not_stable

/-- info: 'MinervaOrder.FutureEvidence.BorrowControls.corner_not_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BorrowControls.corner_not_exact

/-- info: 'MinervaOrder.FutureEvidence.BorrowControls.star' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BorrowControls.star

/-- info: 'MinervaOrder.FutureEvidence.BorrowControls.scaling' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BorrowControls.scaling

/-- info: 'MinervaOrder.FutureEvidence.BorrowControls.arrow' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BorrowControls.arrow

/-- info: 'MinervaOrder.FutureEvidence.BorrowControls.nonEpi_control' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.BorrowControls.nonEpi_control
