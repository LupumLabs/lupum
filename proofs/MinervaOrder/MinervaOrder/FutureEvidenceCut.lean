import MinervaOrder.FutureEvidenceRetainedPair
import MinervaOrder.FutureEvidenceCurrentGenerated

/-!
# Cuts: a pure obligation masked by a cosieve of futures

A cosieve out of a world is a set of outgoing arrows closed under
postcomposition. The mask of a profile by a cosieve keeps the components inside
the cosieve and empties the others. The mask is again a profile, and no
component changes its cardinality: the effect is not replaced.

The cut of an algebra element `x` by a cosieve `S` is the action on the masked
unit profile of `x`. It is a deflation, not a closure: it resolves the
obligations of `x` along `S` only, and it can return less than `x`. A cut by a
cosieve without the identity arrow need not return the bottom, because a full
algebra can hold a later obligation at the current world.

The module proves the cut calculus. The cut is characterized by its upper
bounds. It is monotone in the element and in the cosieve, it is below the
identity, the empty cosieve gives the bottom and the full cosieve gives the
identity. Every full algebra map commutes with every cut. World transport
commutes with cuts through restriction of the cosieve. The cut of an action is
the action of the masked profile, and it is also the action of the profile of
restricted cuts. Cuts compose by intersection and distribute over union, so
every cut is idempotent. On a free algebra the cut is the mask.

The proof of the action law compares future upper bounds over the whole cone.
Preservation of binary joins does not give it.

Boundary: the base category has world arrows only. The one-sided refinement
comparison of cuts is not modeled.
-/

namespace MinervaOrder.FutureEvidence

open CategoryTheory

universe u

variable {C : Type u} [Category.{u} C] {B D : C ⥤ Type u}

/-- A cosieve out of a world: outgoing arrows, closed under postcomposition. -/
structure Cosieve (c : C) where
  arrows : ∀ {d : C}, (c ⟶ d) → Prop
  closed : ∀ {d e : C} {f : c ⟶ d} (g : d ⟶ e), arrows f → arrows (f ≫ g)

namespace Cosieve

variable {c : C}

@[ext]
theorem ext {S T : Cosieve c} (same : ∀ (d : C) (f : c ⟶ d), S.arrows f ↔ T.arrows f) :
    S = T := by
  cases S
  cases T
  congr
  funext d f
  exact propext (same d f)

/-- The cosieve of every outgoing arrow. -/
def top (c : C) : Cosieve c := ⟨fun _ => True, fun _ _ => trivial⟩

/-- The empty cosieve. -/
def bot (c : C) : Cosieve c := ⟨fun _ => False, fun _ member => member⟩

/-- Intersection of cosieves. -/
def inter (S T : Cosieve c) : Cosieve c :=
  ⟨fun f => S.arrows f ∧ T.arrows f, fun g member => ⟨S.closed g member.1, T.closed g member.2⟩⟩

/-- Union of cosieves. -/
def union (S T : Cosieve c) : Cosieve c :=
  ⟨fun f => S.arrows f ∨ T.arrows f, fun g member =>
    member.elim (fun left => Or.inl (S.closed g left)) (fun right => Or.inr (T.closed g right))⟩

/-- Inclusion of cosieves. -/
def Le (S T : Cosieve c) : Prop := ∀ (d : C) (f : c ⟶ d), S.arrows f → T.arrows f

/-- Restriction of a cosieve along an arrow: the arrows whose composite is in the cosieve. -/
def restrict (S : Cosieve c) {d : C} (f : c ⟶ d) : Cosieve d :=
  ⟨fun g => S.arrows (f ≫ g), fun {_ _ k} g member => by
    rw [← Category.assoc]
    exact S.closed g member⟩

theorem restrict_restrict (S : Cosieve c) {d e : C} (f : c ⟶ d) (g : d ⟶ e) :
    (S.restrict f).restrict g = S.restrict (f ≫ g) := by
  ext k m
  change S.arrows (f ≫ g ≫ m) ↔ S.arrows ((f ≫ g) ≫ m)
  rw [Category.assoc]

/-- A cosieve with the identity arrow is the full cosieve. -/
theorem eq_top_of_id (S : Cosieve c) (member : S.arrows (𝟙 c)) : S = top c := by
  ext d f
  constructor
  · intro _
    trivial
  · intro _
    have step := S.closed f member
    rwa [Category.id_comp] at step

theorem inter_self (S : Cosieve c) : S.inter S = S := by
  ext d f
  exact and_self_iff

end Cosieve

open Classical in
/-- The mask of a profile by a cosieve: the components inside the cosieve are kept, and the
others are empty. -/
noncomputable def Behavior.mask {c : C} (R : Behavior B c) (S : Cosieve c) : Behavior B c where
  app f := if S.arrows f then R.app f else ∅
  transport := by
    intro d e f g b member
    by_cases inside : S.arrows f
    · rw [if_pos inside] at member
      rw [if_pos (S.closed g inside)]
      exact R.transport f g member
    · rw [if_neg inside] at member
      exact absurd member (Finset.notMem_empty b)

theorem Behavior.mem_mask {c d : C} (R : Behavior B c) (S : Cosieve c) (f : c ⟶ d)
    (b : B.obj d) : b ∈ (R.mask S).app f ↔ S.arrows f ∧ b ∈ R.app f := by
  classical
  change b ∈ (if S.arrows f then R.app f else ∅) ↔ _
  by_cases inside : S.arrows f
  · rw [if_pos inside]
    exact ⟨fun member => ⟨inside, member⟩, fun member => member.2⟩
  · rw [if_neg inside]
    exact ⟨fun member => absurd member (Finset.notMem_empty b), fun member => absurd member.1 inside⟩

/-- Profiles with the same members at every arrow are equal. -/
theorem Behavior.ext_mem {c : C} {R R' : Behavior B c}
    (same : ∀ (d : C) (f : c ⟶ d) (b : B.obj d), b ∈ R.app f ↔ b ∈ R'.app f) : R = R' :=
  Behavior.ext fun d f => Finset.ext (same d f)

theorem Behavior.mask_top {c : C} (R : Behavior B c) : R.mask (Cosieve.top c) = R :=
  Behavior.ext_mem fun d f b => by
    rw [Behavior.mem_mask]
    exact ⟨fun member => member.2, fun member => ⟨trivial, member⟩⟩

theorem Behavior.mask_bot {c : C} (R : Behavior B c) : R.mask (Cosieve.bot c) = Behavior.empty :=
  Behavior.ext_mem fun d f b => by
    rw [Behavior.mem_mask]
    exact ⟨fun member => member.1.elim, fun member => absurd member (Finset.notMem_empty b)⟩

theorem Behavior.mask_mask {c : C} (R : Behavior B c) (S T : Cosieve c) :
    (R.mask T).mask S = R.mask (S.inter T) :=
  Behavior.ext_mem fun d f b => by
    rw [Behavior.mem_mask, Behavior.mem_mask, Behavior.mem_mask]
    exact ⟨fun member => ⟨⟨member.1, member.2.1⟩, member.2.2⟩,
      fun member => ⟨member.1.1, member.1.2, member.2⟩⟩

theorem Behavior.mask_union {c : C} (R : Behavior B c) (S T : Cosieve c) :
    R.mask (S.union T) = (R.mask S).union (R.mask T) :=
  Behavior.ext_mem fun d f b => by
    rw [CurrentGenerated.mem_union_iff, Behavior.mem_mask, Behavior.mem_mask, Behavior.mem_mask]
    constructor
    · rintro ⟨left | right, member⟩
      · exact Or.inl ⟨left, member⟩
      · exact Or.inr ⟨right, member⟩
    · rintro (⟨left, member⟩ | ⟨right, member⟩)
      · exact ⟨Or.inl left, member⟩
      · exact ⟨Or.inr right, member⟩

/-- Value transport commutes with the mask. -/
theorem Behavior.map_mask (θ : B ⟶ D) {c : C} (R : Behavior B c) (S : Cosieve c) :
    (R.mask S).map θ = (R.map θ).mask S :=
  Behavior.ext_mem fun d f y => by
    rw [Behavior.mem_map, Behavior.mem_mask, Behavior.mem_map]
    constructor
    · rintro ⟨b, member, rfl⟩
      rw [Behavior.mem_mask] at member
      exact ⟨member.1, b, member.2, rfl⟩
    · rintro ⟨inside, b, member, rfl⟩
      exact ⟨b, (Behavior.mem_mask R S f b).mpr ⟨inside, member⟩, rfl⟩

/-- Restriction commutes with the mask through restriction of the cosieve. -/
theorem Behavior.restrict_mask {c d : C} (R : Behavior B c) (S : Cosieve c) (f : c ⟶ d) :
    (R.mask S).restrict f = (R.restrict f).mask (S.restrict f) :=
  Behavior.ext_mem fun e g b => by
    rw [Behavior.mem_mask]
    exact Behavior.mem_mask R S (f ≫ g) b

theorem Behavior.mask_included {c : C} (R : Behavior B c) {S T : Cosieve c} (below : S.Le T) :
    (R.mask S).Included (R.mask T) := by
  intro d f b member
  rw [Behavior.mem_mask] at member ⊢
  exact ⟨below d f member.1, member.2⟩

namespace AlgebraOrder

variable (X : Algebra C)

/-- The action is characterized by its future upper bounds. -/
theorem action_le_iff {c : C} (V : Behavior X.A c) (y : X.A.obj c) :
    Le X (X.a.app c V) y ↔
      ∀ (d : C) (f : c ⟶ d), ∀ p ∈ V.app f, Le X p (X.A.map f y) := by
  constructor
  · intro below d f p member
    exact Le.trans (action_upper_bound X V f p member) (map_monotone X f below)
  · exact action_least X V y

/-- Two values with the same upper bounds are equal. -/
theorem eq_of_le_iff {c : C} {x x' : X.A.obj c} (same : ∀ y, Le X x y ↔ Le X x' y) : x = x' :=
  Le.antisymm ((same x').mpr (Le.refl X x')) ((same x).mp (Le.refl X x))

/-- The action commutes with world transport. -/
theorem map_action {c d : C} (f : c ⟶ d) (V : Behavior X.A c) :
    X.A.map f (X.a.app c V) = X.a.app d (V.restrict f) :=
  (X.a.naturality_apply f V).symm

end AlgebraOrder

/-- The cut of an algebra element by a cosieve: the action on the masked unit profile. -/
noncomputable def cut (X : Algebra C) {c : C} (S : Cosieve c) (x : X.A.obj c) : X.A.obj c :=
  X.a.app c ((Behavior.pure (B := X.A) x).mask S)

namespace Cut

open AlgebraOrder

variable (X : Algebra C) {c : C}

/-- The cut is characterized by its upper bounds: `y` bounds the cut of `x` exactly when it
bounds `x` after transport along every arrow of the cosieve. -/
theorem le_iff (S : Cosieve c) (x y : X.A.obj c) :
    Le X (cut X S x) y ↔
      ∀ (d : C) (f : c ⟶ d), S.arrows f → Le X (X.A.map f x) (X.A.map f y) := by
  change Le X (X.a.app c _) y ↔ _
  rw [action_le_iff]
  constructor
  · intro bound d f inside
    exact bound d f _ ((Behavior.mem_mask _ S f _).mpr
      ⟨inside, (Behavior.pure_app_mem x f _).mpr rfl⟩)
  · intro bound d f p member
    rw [Behavior.mem_mask, Behavior.pure_app_mem] at member
    rw [member.2]
    exact bound d f member.1

/-- The cut is a deflation. -/
theorem le_self (S : Cosieve c) (x : X.A.obj c) : Le X (cut X S x) x :=
  (le_iff X S x x).mpr fun _ f _ => Le.refl X (X.A.map f x)

/-- The cut is monotone in the element. -/
theorem mono (S : Cosieve c) {x y : X.A.obj c} (below : Le X x y) :
    Le X (cut X S x) (cut X S y) := by
  rw [le_iff]
  intro d f inside
  exact Le.trans (map_monotone X f below) ((le_iff X S y _).mp (Le.refl X _) d f inside)

/-- The cut is monotone in the cosieve. -/
theorem mono_cosieve {S T : Cosieve c} (below : S.Le T) (x : X.A.obj c) :
    Le X (cut X S x) (cut X T x) :=
  action_mono X (Behavior.mask_included _ below)

/-- The cut by the empty cosieve is the bottom. -/
theorem bot (x : X.A.obj c) : cut X (Cosieve.bot c) x = Algebra.bottom X c := by
  change X.a.app c _ = X.a.app c Behavior.empty
  rw [Behavior.mask_bot]

/-- The cut by the full cosieve is the identity. -/
theorem top (x : X.A.obj c) : cut X (Cosieve.top c) x = x := by
  change X.a.app c _ = x
  rw [Behavior.mask_top, Algebra.action_pure]

/-- A cut by a cosieve with the identity arrow is the identity. -/
theorem of_id (S : Cosieve c) (member : S.arrows (𝟙 c)) (x : X.A.obj c) : cut X S x = x := by
  rw [S.eq_top_of_id member, top]

/-- Every full algebra map commutes with every cut. -/
theorem hom {X Y : Algebra C} (h : X ⟶ Y) {c : C} (S : Cosieve c) (x : X.A.obj c) :
    h.f.app c (cut X S x) = cut Y S (h.f.app c x) := by
  change h.f.app c (X.a.app c _) = Y.a.app c _
  rw [Algebra.hom_action, Behavior.map_mask, Behavior.map_pure]

/-- World transport commutes with cuts through restriction of the cosieve. -/
theorem map {d : C} (f : c ⟶ d) (S : Cosieve c) (x : X.A.obj c) :
    X.A.map f (cut X S x) = cut X (S.restrict f) (X.A.map f x) := by
  change X.A.map f (X.a.app c _) = X.a.app d _
  rw [map_action, Behavior.restrict_mask, Behavior.restrict_pure]

/-- The cut of an action is the action of the masked profile. The proof compares future upper
bounds over the whole cone. -/
theorem action (S : Cosieve c) (R : Behavior X.A c) :
    cut X S (X.a.app c R) = X.a.app c (R.mask S) := by
  apply eq_of_le_iff
  intro y
  rw [le_iff, action_le_iff]
  constructor
  · intro bound d f p member
    rw [Behavior.mem_mask] at member
    have step := bound d f member.1
    rw [map_action, action_le_iff] at step
    have current : p ∈ (R.restrict f).app (𝟙 d) := by
      change p ∈ R.app (f ≫ 𝟙 d)
      rw [Category.comp_id]
      exact member.2
    have result := step d (𝟙 d) p current
    rwa [X.A.map_id_apply] at result
  · intro bound d f inside
    rw [map_action, action_le_iff]
    intro e g p member
    have step := bound e (f ≫ g) p
      ((Behavior.mem_mask R S (f ≫ g) p).mpr ⟨S.closed g inside, member⟩)
    rwa [X.A.map_comp_apply] at step

open Classical in
/-- The profile of restricted cuts: every entry is cut by the restriction of the cosieve to
its own arrow. Persistence is the world law of cuts. -/
noncomputable def profile (S : Cosieve c) (R : Behavior X.A c) : Behavior X.A c where
  app {d} f := (R.app f).image (fun x => cut X (S.restrict f) x)
  transport := by
    intro d e f g y member
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp member
    refine Finset.mem_image.mpr ⟨X.A.map g x, R.transport f g hx, ?_⟩
    rw [map, Cosieve.restrict_restrict]

theorem mem_profile (S : Cosieve c) (R : Behavior X.A c) {d : C} (f : c ⟶ d) (y : X.A.obj d) :
    y ∈ (profile X S R).app f ↔ ∃ x ∈ R.app f, cut X (S.restrict f) x = y := by
  classical
  exact Finset.mem_image

/-- The cut of an action is the action of the profile of restricted cuts. -/
theorem action_profile (S : Cosieve c) (R : Behavior X.A c) :
    cut X S (X.a.app c R) = X.a.app c (profile X S R) := by
  rw [action]
  apply eq_of_le_iff
  intro y
  rw [action_le_iff, action_le_iff]
  constructor
  · intro bound d f q member
    obtain ⟨x, hx, rfl⟩ := (mem_profile X S R f q).mp member
    rw [le_iff]
    intro e g inside
    have step := bound e (f ≫ g) (X.A.map g x)
      ((Behavior.mem_mask R S (f ≫ g) _).mpr ⟨inside, R.transport f g hx⟩)
    rwa [X.A.map_comp_apply] at step
  · intro bound d f p member
    rw [Behavior.mem_mask] at member
    have step := bound d f _ ((mem_profile X S R f _).mpr ⟨p, member.2, rfl⟩)
    rw [le_iff] at step
    have inside : (S.restrict f).arrows (𝟙 d) := by
      change S.arrows (f ≫ 𝟙 d)
      rw [Category.comp_id]
      exact member.1
    have result := step d (𝟙 d) inside
    rwa [X.A.map_id_apply, X.A.map_id_apply] at result

/-- A profile of fixed entries has a fixed action: when every entry is fixed by the restriction
of the cosieve to its arrow, the action is fixed by the cosieve. -/
theorem action_fixed (S : Cosieve c) (R : Behavior X.A c)
    (fixed : ∀ (d : C) (f : c ⟶ d), ∀ x ∈ R.app f, cut X (S.restrict f) x = x) :
    cut X S (X.a.app c R) = X.a.app c R := by
  rw [action_profile]
  congr 1
  apply Behavior.ext_mem
  intro d f y
  rw [mem_profile]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [fixed d f x hx]
    exact hx
  · intro member
    exact ⟨y, member, fixed d f y member⟩

/-- Cuts compose by intersection. -/
theorem comp (S T : Cosieve c) (x : X.A.obj c) : cut X S (cut X T x) = cut X (S.inter T) x := by
  change cut X S (X.a.app c _) = X.a.app c _
  rw [action, Behavior.mask_mask]

/-- Every cut is idempotent. -/
theorem idem (S : Cosieve c) (x : X.A.obj c) : cut X S (cut X S x) = cut X S x := by
  rw [comp, Cosieve.inter_self]

/-- The cut by a union is the join of the cuts. -/
theorem union (S T : Cosieve c) (x : X.A.obj c) :
    cut X (S.union T) x = join X (cut X S x) (cut X T x) := by
  change X.a.app c _ = join X (X.a.app c _) (X.a.app c _)
  rw [join_action, Behavior.mask_union]

/-- A value fixed by a cut is fixed by every larger cut. -/
theorem fixed_of_le {S T : Cosieve c} (below : S.Le T) {x : X.A.obj c}
    (fixed : cut X S x = x) : cut X T x = x := by
  apply Le.antisymm (le_self X T x)
  have step := mono_cosieve X below x
  rwa [fixed] at step

/-- On a free algebra the cut is the mask. A cut that removes the identity arrow removes every
current generator. -/
theorem free (E : C ⥤ Type u) (S : Cosieve c) (R : Behavior E c) :
    cut (monad.free.obj E) S R = R.mask S := by
  change ((Behavior.pure (B := diagram E) R).mask S).join = R.mask S
  apply Behavior.ext_mem
  intro d f b
  rw [Behavior.mem_join, Behavior.mem_mask]
  constructor
  · rintro ⟨r, member, inner⟩
    rw [Behavior.mem_mask, Behavior.pure_app_mem] at member
    refine ⟨member.1, ?_⟩
    rw [member.2] at inner
    change b ∈ R.app (f ≫ 𝟙 d) at inner
    rwa [Category.comp_id] at inner
  · rintro ⟨inside, member⟩
    refine ⟨(diagram E).map f R, (Behavior.mem_mask _ S f _).mpr
      ⟨inside, (Behavior.pure_app_mem _ f _).mpr rfl⟩, ?_⟩
    change b ∈ R.app (f ≫ 𝟙 d)
    rwa [Category.comp_id]

end Cut

end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.Cosieve' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Cosieve

/-- info: 'MinervaOrder.FutureEvidence.Cosieve.ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Cosieve.ext

/-- info: 'MinervaOrder.FutureEvidence.Cosieve.top' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Cosieve.top

/-- info: 'MinervaOrder.FutureEvidence.Cosieve.bot' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Cosieve.bot

/-- info: 'MinervaOrder.FutureEvidence.Cosieve.inter' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Cosieve.inter

/-- info: 'MinervaOrder.FutureEvidence.Cosieve.union' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Cosieve.union

/-- info: 'MinervaOrder.FutureEvidence.Cosieve.Le' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Cosieve.Le

/-- info: 'MinervaOrder.FutureEvidence.Cosieve.restrict' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Cosieve.restrict

/-- info: 'MinervaOrder.FutureEvidence.Cosieve.restrict_restrict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Cosieve.restrict_restrict

/-- info: 'MinervaOrder.FutureEvidence.Cosieve.eq_top_of_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Cosieve.eq_top_of_id

/-- info: 'MinervaOrder.FutureEvidence.Cosieve.inter_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Cosieve.inter_self

/-- info: 'MinervaOrder.FutureEvidence.Behavior.mask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.mask

/-- info: 'MinervaOrder.FutureEvidence.Behavior.mem_mask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.mem_mask

/-- info: 'MinervaOrder.FutureEvidence.Behavior.ext_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.ext_mem

/-- info: 'MinervaOrder.FutureEvidence.Behavior.mask_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.mask_top

/-- info: 'MinervaOrder.FutureEvidence.Behavior.mask_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.mask_bot

/-- info: 'MinervaOrder.FutureEvidence.Behavior.mask_mask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.mask_mask

/-- info: 'MinervaOrder.FutureEvidence.Behavior.mask_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.mask_union

/-- info: 'MinervaOrder.FutureEvidence.Behavior.map_mask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.map_mask

/-- info: 'MinervaOrder.FutureEvidence.Behavior.restrict_mask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.restrict_mask

/-- info: 'MinervaOrder.FutureEvidence.Behavior.mask_included' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Behavior.mask_included

/-- info: 'MinervaOrder.FutureEvidence.AlgebraOrder.action_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraOrder.action_le_iff

/-- info: 'MinervaOrder.FutureEvidence.AlgebraOrder.eq_of_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraOrder.eq_of_le_iff

/-- info: 'MinervaOrder.FutureEvidence.AlgebraOrder.map_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.AlgebraOrder.map_action

/-- info: 'MinervaOrder.FutureEvidence.cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.cut

/-- info: 'MinervaOrder.FutureEvidence.Cut.le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Cut.le_iff

/-- info: 'MinervaOrder.FutureEvidence.Cut.le_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Cut.le_self

/-- info: 'MinervaOrder.FutureEvidence.Cut.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Cut.mono

/-- info: 'MinervaOrder.FutureEvidence.Cut.mono_cosieve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Cut.mono_cosieve

/-- info: 'MinervaOrder.FutureEvidence.Cut.bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Cut.bot

/-- info: 'MinervaOrder.FutureEvidence.Cut.top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Cut.top

/-- info: 'MinervaOrder.FutureEvidence.Cut.of_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Cut.of_id

/-- info: 'MinervaOrder.FutureEvidence.Cut.hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Cut.hom

/-- info: 'MinervaOrder.FutureEvidence.Cut.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Cut.map

/-- info: 'MinervaOrder.FutureEvidence.Cut.action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Cut.action

/-- info: 'MinervaOrder.FutureEvidence.Cut.profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Cut.profile

/-- info: 'MinervaOrder.FutureEvidence.Cut.mem_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Cut.mem_profile

/-- info: 'MinervaOrder.FutureEvidence.Cut.action_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Cut.action_profile

/-- info: 'MinervaOrder.FutureEvidence.Cut.action_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Cut.action_fixed

/-- info: 'MinervaOrder.FutureEvidence.Cut.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Cut.comp

/-- info: 'MinervaOrder.FutureEvidence.Cut.idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Cut.idem

/-- info: 'MinervaOrder.FutureEvidence.Cut.union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Cut.union

/-- info: 'MinervaOrder.FutureEvidence.Cut.fixed_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Cut.fixed_of_le

/-- info: 'MinervaOrder.FutureEvidence.Cut.free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Cut.free
