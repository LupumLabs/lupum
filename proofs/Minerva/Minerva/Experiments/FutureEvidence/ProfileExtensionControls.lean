import Minerva.Experiments.FutureEvidence.FiniteProfileExtension
import Minerva.Experiments.FutureEvidence.FutureEvidencePrincipalExamples
import Mathlib.Data.Fintype.Powerset

/-! Nonthin generators, empty squares, and the four-element stability control. -/

namespace Minerva.Experiments.FutureEvidence.ProfileExtensionControls

open CategoryTheory CategoryTheory.Limits
open MinervaOrder.FutureEvidence
open ProfileExtension FiniteProfileExtension

theorem idempotent_principal_not_thin :
    ¬ (Behavior.principal (B := PrincipalExamples.cycleValues)
      PrincipalExamples.zeroLoop true).Sub := by
  intro thin
  have small := thin PrincipalExamples.cycleRoot PrincipalExamples.zeroLoop
  rw [PrincipalExamples.cycle_birth_components.1] at small
  exact (by decide : ¬ ({false, true} : Finset Bool).card ≤ 1) small

private instance : FiniteFutures WalkingParallelPair := FiniteFutures.ofFinite _

theorem parallel_lift_vanishes {X : WalkingParallelPair ⥤ Type} (J : Joins X) (K : Lifts J)
    (a : X.obj WalkingParallelPair.one) :
    X.map WalkingParallelPairHom.right (K.delta WalkingParallelPairHom.left a) =
      J.bottom WalkingParallelPair.one := by
  rw [K.square]
  have empty : (Set.toFinite (Set.univ : Set (FutureSquare (C := WalkingParallelPair)
      WalkingParallelPairHom.left WalkingParallelPairHom.right))).toFinset = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro s _
    rcases s with ⟨target, upper, bottom, commutes⟩
    cases upper
    cases bottom
    cases commutes
  unfold squareSup
  rw [empty, J.finiteSup_empty]

abbrev Loop := SingleObj (WithZero Unit)

abbrev root : Loop := SingleObj.star _

private instance : FiniteFutures Loop := FiniteFutures.ofFinite _

private instance : Fintype (WithZero Unit) := inferInstanceAs (Fintype (Option Unit))

private instance : DecidableEq (WithZero Unit) := inferInstanceAs (DecidableEq (Option Unit))

private instance (c d : Loop) : Fintype (c ⟶ d) := inferInstanceAs (Fintype (Option Unit))

private instance (c d : Loop) : DecidableEq (c ⟶ d) := inferInstanceAs (DecidableEq (Option Unit))

private instance (c d : Loop) : OfNat (c ⟶ d) 0 := ⟨none⟩

def collapse (x : Fin 4) : Fin 4 := if x < 2 then 0 else 3

private def loopAction : WithZero Unit → Fin 4 → Fin 4
  | none, x => collapse x
  | some _, x => x

abbrev values : Loop ⥤ Type where
  obj _ := Fin 4
  map f := ↾loopAction f
  map_id _ := rfl
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    fin_cases f <;> fin_cases g <;> fin_cases x <;> rfl

private abbrev diamondLe (x y : Fin 4) : Prop := x = 0 ∨ y = 3 ∨ x = y

private def diamondSup (x y : Fin 4) : Fin 4 :=
  if x = 0 then y else if y = 0 then x else if x = y then x else 3

private abbrev diamondOrder : SemilatticeSup (Fin 4) where
  le := diamondLe
  lt x y := diamondLe x y ∧ ¬ diamondLe y x
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl x := Or.inr (Or.inr rfl)
  le_trans x y z first last := by
    fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all [diamondLe]
  le_antisymm x y first last := by
    fin_cases x <;> fin_cases y <;> simp_all [diamondLe]
  sup := diamondSup
  le_sup_left x y := by
    fin_cases x <;> fin_cases y <;> decide
  le_sup_right x y := by
    fin_cases x <;> fin_cases y <;> decide
  sup_le x y z first last := by
    fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all [diamondLe, diamondSup]

abbrev diamond : Joins values where
  order _ := diamondOrder
  bottom _ := (0 : Fin 4)
  bottom_le _ _ := Or.inl rfl
  map_bottom f := by fin_cases f <;> rfl
  map_sup f x y := by fin_cases f <;> fin_cases x <;> fin_cases y <;> rfl

abbrev chain : Joins values where
  order _ := inferInstanceAs (SemilatticeSup (Fin 4))
  bottom _ := (0 : Fin 4)
  bottom_le _ _ := Nat.zero_le _
  map_bottom f := by fin_cases f <;> rfl
  map_sup f x y := by fin_cases f <;> fin_cases x <;> fin_cases y <;> rfl

private def rawLeastLift (f : WithZero Unit) (a : Fin 4) : Fin 4 :=
  match f with
  | none => if a = 0 then 0 else 2
  | some _ => a

def leastLift {c d : Loop} (f : c ⟶ d) (a : Fin 4) : Fin 4 := rawLeastLift f a

private theorem diamond_adj_table (f : WithZero Unit) (a y : Fin 4) :
    diamondLe (rawLeastLift f a) y ↔ diamondLe a (loopAction f y) := by
  fin_cases f <;> fin_cases a <;> fin_cases y <;> decide

private theorem chain_adj_table (f : WithZero Unit) (a y : Fin 4) :
    rawLeastLift f a ≤ y ↔ a ≤ loopAction f y := by
  fin_cases f <;> fin_cases a <;> fin_cases y <;> decide

private theorem diamond_square_table (f h : WithZero Unit) (a y : Fin 4) :
    diamondLe (loopAction h (rawLeastLift f a)) y ↔
      ∀ u v : WithZero Unit, u * f = v * h →
        diamondLe (rawLeastLift v (loopAction u a)) y := by
  fin_cases f <;> fin_cases h <;> fin_cases a <;> fin_cases y <;> decide

private theorem loop_square_le_iff (J : Joins values)
    (δ : ∀ {c d : Loop}, (c ⟶ d) → values.obj d → values.obj c)
    {c d b : Loop} (f : c ⟶ d) (h : c ⟶ b) (a y : Fin 4) :
    J.le (squareSup J δ f h a) y ↔ ∀ (u : d ⟶ root) (v : b ⟶ root),
      f ≫ u = h ≫ v → J.le (δ v (values.map u a)) y := by
  unfold squareSup
  rw [J.finiteSup_le_iff]
  constructor
  · intro bound u v commutes
    exact bound ⟨root, u, v, commutes⟩ (by simp)
  · intro bound s _
    rcases s with ⟨target, right, bottom, commutes⟩
    exact bound (show _ ⟶ root from right) (show _ ⟶ root from bottom) commutes

def diamondLifts : Lifts diamond where
  delta := leastLift
  adjunction f a y := diamond_adj_table f a y
  square {c d b} f h a := by
    have bounds : ∀ y : Fin 4, diamond.le (values.map h (leastLift f a)) y ↔
        diamond.le (squareSup diamond leastLift f h a) y := by
      intro y
      exact (diamond_square_table f h a y).trans
        (loop_square_le_iff diamond leastLift f h a y).symm
    exact diamond.antisymm ((bounds _).mpr (diamond.refl _)) ((bounds _).mp (diamond.refl _))

/-- The thin action is restricted from a constructed full diamond algebra. -/
noncomputable def thin : ThinAlgebra Loop := restrict diamondLifts.suprema.algebra

theorem chain_adjunction {c d : Loop} (f : c ⟶ d) (a : values.obj d) (y : values.obj c) :
    chain.le (leastLift f a) y ↔ chain.le a (values.map f y) := by
  exact chain_adj_table f a y

noncomputable def stage {c : Loop} (R : Behavior values c) : values.obj c :=
  principalSum chain leastLift R

theorem stage_le_iff {c : Loop} (R : Behavior values c) (y : values.obj c) :
    chain.le (stage R) y ↔ chain.ordered.UpperBound R y :=
  principalSum_le_iff chain leastLift chain_adjunction R y

noncomputable def foldPair (J : Joins values) (c : Loop) (δ : Fin 4 → Fin 4)
    (F G : Finset (Fin 4)) : Fin 4 :=
  J.sup (c := c) (J.finiteSup (c := c) F id) (J.finiteSup (c := c) G δ)

theorem principalSum_pair (J : Joins values) {c : Loop} (R : Behavior values c) :
    principalSum J leastLift R =
      foldPair J c (rawLeastLift none) (R.app (𝟙 c)) (R.app (0 : c ⟶ c)) := by
  have bounds : ∀ y : Fin 4, J.le (c := c) (principalSum J leastLift R) y ↔
      J.le (c := c) (foldPair J c (rawLeastLift none) (R.app (𝟙 c))
        (R.app (0 : c ⟶ c))) y := by
    intro y
    rw [principalSum_values_le_iff]
    unfold foldPair
    rw [J.sup_le_iff, J.finiteSup_le_iff, J.finiteSup_le_iff]
    constructor
    · intro bound
      exact ⟨fun a member => bound c (𝟙 c) a member,
        fun a member => bound c (0 : c ⟶ c) a member⟩
    · rintro ⟨current, future⟩ d f a member
      have same : d = c := Subsingleton.elim _ _
      subst d
      cases f with
      | none => exact future a member
      | some u => cases u; exact current a member
  exact J.antisymm ((bounds _).mpr (J.refl _)) ((bounds _).mp (J.refl _))

private instance : Fintype (Finset (Fin 4)) where
  elems := Finset.univ.powerset
  complete _ := Finset.mem_powerset.mpr (Finset.subset_univ _)

private theorem thin_stage_table : ∀ F G : Finset (Fin 4),
    F.card ≤ 1 → G.card ≤ 1 → F.image collapse ⊆ G → G.image collapse ⊆ G →
      foldPair chain root (rawLeastLift none) F G = foldPair diamond root (rawLeastLift none) F G := by
  decide

theorem profile_images {c : Loop} (R : Behavior values c) :
    (R.app (𝟙 c)).image collapse ⊆ R.app (0 : c ⟶ c) ∧
      (R.app (0 : c ⟶ c)).image collapse ⊆ R.app (0 : c ⟶ c) := by
  constructor
  · intro b member
    obtain ⟨a, source, rfl⟩ := Finset.mem_image.mp member
    have moved := R.transport (𝟙 c) (0 : c ⟶ c) source
    change collapse a ∈ R.app ((𝟙 c) ≫ (0 : c ⟶ c)) at moved
    simpa only [Category.id_comp] using moved
  · intro b member
    obtain ⟨a, source, rfl⟩ := Finset.mem_image.mp member
    exact R.transport (0 : c ⟶ c) (0 : c ⟶ c) source

theorem stage_agrees_thin {c : Loop} (R : ProfilePartialElements.ThinProfile values c) :
    stage R.1 = thin.a.app c R := by
  change principalSum chain leastLift R.1 = principalSum diamond leastLift R.1
  rw [principalSum_pair, principalSum_pair]
  exact thin_stage_table _ _ (R.2 c (𝟙 c)) (R.2 c (0 : c ⟶ c))
    (profile_images R.1).1 (profile_images R.1).2

theorem chain_cut_adjunction {c : Loop} (S : Cosieve c) (x y : Fin 4) :
    chain.le (c := c) (cut thin S x) y ↔
      ∀ d (f : c ⟶ d), S.arrows f → chain.le (values.map f x) (values.map f y) := by
  have same : cut thin S x = stage ((Behavior.pure (B := values) x).mask S) :=
    (stage_agrees_thin (masked values S x)).symm
  rw [same, stage_le_iff]
  constructor
  · intro bound d f inside
    exact bound d f _ ((Behavior.mem_mask _ S f _).mpr
      ⟨inside, (Behavior.pure_app_mem (B := values) x f _).mpr rfl⟩)
  · intro bound d f a member
    obtain ⟨inside, member⟩ := (Behavior.mem_mask _ S f a).mp member
    rw [(Behavior.pure_app_mem x f a).mp member]
    exact bound d f inside

theorem chain_compatible : CutCompatible thin chain where
  bottom c := by
    change (0 : Fin 4) = principalSum diamond leastLift (Behavior.empty : Behavior values c)
    rw [principalSum_pair]
    change (0 : Fin 4) = foldPair diamond c (rawLeastLift none) ∅ ∅
    simp only [foldPair, Joins.finiteSup_empty]
    rfl
  contract S x :=
    (chain_cut_adjunction S x x).mpr (fun _ _ _ => chain.refl _)
  join {c} S x y := by
    apply chain.antisymm
    · apply (chain_cut_adjunction S _ _).mpr
      intro d f inside
      change loopAction f (max x y) ≤ loopAction f (max (cut thin S x) (cut thin S y))
      have joined (u v : Fin 4) :
          loopAction f (max u v) = max (loopAction f u) (loopAction f v) := chain.map_sup f u v
      have left : loopAction f (cut thin S x) = loopAction f x := cut_value thin S x f inside
      have right : loopAction f (cut thin S y) = loopAction f y := cut_value thin S y f inside
      rw [joined, joined, left, right]
    · apply (chain.sup_le_iff _ _ _).mpr
      constructor
      · apply (chain_cut_adjunction S _ _).mpr
        intro d f inside
        have equal : loopAction f (cut thin S (max (α := Fin 4) x y)) =
            loopAction f (max (α := Fin 4) x y) :=
          cut_value thin S _ f inside
        change loopAction f x ≤ loopAction f (cut thin S (max (α := Fin 4) x y))
        rw [equal]
        exact chain.map_mono f ((chain.order c).le_sup_left x y)
      · apply (chain_cut_adjunction S _ _).mpr
        intro d f inside
        have equal : loopAction f (cut thin S (max (α := Fin 4) x y)) =
            loopAction f (max (α := Fin 4) x y) :=
          cut_value thin S _ f inside
        change loopAction f y ≤ loopAction f (cut thin S (max (α := Fin 4) x y))
        rw [equal]
        exact chain.map_mono f ((chain.order c).le_sup_right x y)

/-- Constructor into the existing profile carrier for two component sets. -/
def pairProfile (F G : Finset (Fin 4))
    (first : F.image collapse ⊆ G) (closed : G.image collapse ⊆ G) : Behavior values root where
  app f := if (f : WithZero Unit) = 0 then G else F
  transport := by
    intro d e f g a member
    fin_cases f <;> fin_cases g
    · exact closed (Finset.mem_image.mpr ⟨a, member, rfl⟩)
    · exact member
    · exact first (Finset.mem_image.mpr ⟨a, member, rfl⟩)
    · exact member

theorem pairProfile_current (F G : Finset (Fin 4)) (first closed) :
    (pairProfile F G first closed).app (𝟙 root) = F := rfl

theorem pairProfile_future (F G : Finset (Fin 4)) (first closed) :
    (pairProfile F G first closed).app (0 : root ⟶ root) = G := rfl

def unstableProfile : Behavior values root := pairProfile ∅ {0, 1} (by decide) (by decide)

theorem stage_unstable :
    values.map (0 : root ⟶ root) (stage unstableProfile) = (3 : Fin 4) ∧
      stage (unstableProfile.restrict (0 : root ⟶ root)) = (2 : Fin 4) := by
  have first : stage unstableProfile = (2 : Fin 4) := by
    rw [stage, principalSum_pair]
    change foldPair chain root (rawLeastLift none) ∅ {0, 1} = 2
    decide
  have later : stage (unstableProfile.restrict (0 : root ⟶ root)) = (2 : Fin 4) := by
    rw [stage, principalSum_pair]
    change foldPair chain root (rawLeastLift none) {0, 1} {0, 1} = 2
    decide
  exact ⟨congrArg collapse first, later⟩

theorem thin_has_extension : Nonempty (Extension thin) :=
  ⟨Extension.ofAlgebra diamondLifts.suprema.algebra⟩

theorem chain_no_fixed_extension : ¬ Nonempty (FixedExtension thin chain) := by
  rintro ⟨E⟩
  have forced : ∀ {c : Loop} (R : Behavior values c), E.1.action.app c R = stage R := by
    intro c R
    apply chain.antisymm
    · exact (E.1.action_le_iff chain E.2 R _).mpr ((stage_le_iff R _).mp (chain.refl _))
    · exact (stage_le_iff R _).mpr ((E.1.action_le_iff chain E.2 R _).mp (chain.refl _))
  have natural := E.1.action.naturality_apply (0 : root ⟶ root) unstableProfile
  change E.1.action.app root (unstableProfile.restrict (0 : root ⟶ root)) =
    values.map (0 : root ⟶ root) (E.1.action.app root unstableProfile) at natural
  rw [forced, forced, stage_unstable.1, stage_unstable.2] at natural
  exact (by decide : (2 : Fin 4) ≠ 3) natural

end Minerva.Experiments.FutureEvidence.ProfileExtensionControls

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtensionControls.idempotent_principal_not_thin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtensionControls.idempotent_principal_not_thin

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtensionControls.parallel_lift_vanishes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtensionControls.parallel_lift_vanishes

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtensionControls.Loop' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtensionControls.Loop

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtensionControls.root' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtensionControls.root

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtensionControls.collapse' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtensionControls.collapse

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtensionControls.values' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtensionControls.values

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtensionControls.diamond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtensionControls.diamond

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtensionControls.chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtensionControls.chain

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtensionControls.leastLift' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtensionControls.leastLift

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtensionControls.diamondLifts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtensionControls.diamondLifts

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtensionControls.thin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtensionControls.thin

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtensionControls.chain_adjunction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtensionControls.chain_adjunction

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtensionControls.stage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtensionControls.stage

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtensionControls.stage_le_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtensionControls.stage_le_iff

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtensionControls.foldPair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtensionControls.foldPair

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtensionControls.principalSum_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtensionControls.principalSum_pair

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtensionControls.profile_images' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtensionControls.profile_images

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtensionControls.stage_agrees_thin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtensionControls.stage_agrees_thin

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtensionControls.chain_cut_adjunction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtensionControls.chain_cut_adjunction

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtensionControls.chain_compatible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtensionControls.chain_compatible

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtensionControls.pairProfile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtensionControls.pairProfile

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtensionControls.pairProfile_current' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtensionControls.pairProfile_current

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtensionControls.pairProfile_future' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtensionControls.pairProfile_future

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtensionControls.unstableProfile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtensionControls.unstableProfile

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtensionControls.stage_unstable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtensionControls.stage_unstable

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtensionControls.thin_has_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtensionControls.thin_has_extension

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtensionControls.chain_no_fixed_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtensionControls.chain_no_fixed_extension
