import Minerva.Experiments.FutureEvidence.GrammarDemandGate

/-!
# Grammar-relative least gate controls

The same two-world signed family first admits a constant pair with no least
gate. Adding its delayed obstruction makes the late world mandatory.
-/

namespace Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples

open CategoryTheory MinervaOrder.FunctorToTypesSlice
open MinervaOrder.FutureEvidence ReceiptDemandGate GrammarDemandGate
open GateSeparation (GateThin)
open RetiredDemandGate (delayedPair mem_delayedPair delayedPair_eq_union_principal)

namespace Lapsed

open LapsedDemand

local instance : FiniteFutures World := FiniteFutures.ofFinite _

private abbrev Tail := ReturnDisplay.tail values
private abbrev Safe (G : Grammar Tail) := SafeGate display (ReturnDisplay.negative values) demand G

noncomputable def constantPair (c : World) : Behavior values c := pairProfile false true

/-- Pure returns and a constant pair at each root with its actual unit tail. -/
def executable : Grammar Tail :=
  {p | (∃ a : values.obj p.1, p.2.1 = Behavior.pure a) ∨ p.2.1 = constantPair p.1}

theorem executable_world_closed (p : SignedPoint Tail) (admitted : p ∈ executable)
    {d : World} (f : p.1 ⟶ d) : ⟨d, (totalFunctor Tail).map f p.2⟩ ∈ executable := by
  rcases admitted with ⟨a, same⟩ | same
  · exact Or.inl ⟨values.map f a, by
      change p.2.1.restrict f = Behavior.pure _
      rw [same, Behavior.restrict_pure]⟩
  · apply Or.inr
    change p.2.1.restrict f = constantPair d
    rw [same, constantPair, pairProfile, Behavior.restrict_union,
      Behavior.restrict_pure, Behavior.restrict_pure]
    rfl

private theorem pair_wide {c d : World} (f : c ⟶ d) :
    1 < ((constantPair c).app f).card := by
  apply Nat.lt_of_not_ge
  intro thin
  have left : false ∈ (constantPair c).app f :=
    (mem_pairProfile (A := values) false true f false).mpr (Or.inl rfl)
  have right : true ∈ (constantPair c).app f :=
    (mem_pairProfile (A := values) false true f true).mpr (Or.inr rfl)
  exact Bool.false_ne_true (Finset.card_le_one.mp thin false left true right)

theorem executable_singleton_safe (t : World) : Safe executable {t} := by
  rintro ⟨c, R, tail⟩ admitted thin
  change (∃ a : values.obj c, R = Behavior.pure a) ∨ R = constantPair c at admitted
  change GateThin {t} R at thin
  change DemandSafe display (ReturnDisplay.negative values) demand tail
  rcases admitted with ⟨a, same⟩ | same
  · subst R
    exact demandSafe_pure a tail
  · subst R
    intro d f _ _ active
    change d = 0 at active
    subst d
    let reaches : c ⟶ t := homOfLE ((leOfHom f).trans (Fin.zero_le t))
    exact (Nat.not_le_of_lt (pair_wide reaches) (thin t reaches (Set.mem_singleton t))).elim

theorem executable_empty_unsafe : ¬ Safe executable ∅ := by
  intro safe
  have bad := pair_not_safe_of_exposed (π := display) (N := ReturnDisplay.negative values)
    (D := demand) (c := 0) () true Bool.false_ne_true PUnit.unit rfl
  exact bad (safe ⟨0, constantPair 0, PUnit.unit⟩ (Or.inr rfl) (fun _ _ h => h.elim))

theorem executable_no_least : ¬ ∃ U : Set World, IsLeast {V | Safe executable V} U := by
  rintro ⟨U, least⟩
  have left : U ⊆ {0} := least.2 (executable_singleton_safe 0)
  have right : U ⊆ {1} := least.2 (executable_singleton_safe 1)
  have empty : U = ∅ := by
    apply Set.Subset.antisymm _ (Set.empty_subset _)
    intro t ht
    exact (by decide : (0 : World) ≠ 1)
      ((Set.mem_singleton_iff.mp (left ht)).symm.trans (Set.mem_singleton_iff.mp (right ht)))
  exact executable_empty_unsafe (empty ▸ least.1)

theorem delayed_not_executable : (⟨0, lateCompetitor, PUnit.unit⟩ : SignedPoint Tail) ∉ executable := by
  rintro (⟨a, same⟩ | same)
  · change lateCompetitor = Behavior.pure a at same
    have safe : DemandSafe display (ReturnDisplay.negative values) demand
        (R := lateCompetitor) PUnit.unit := by
      rw [same]
      exact demandSafe_pure (π := display) (N := ReturnDisplay.negative values)
        (D := demand) (c := 0) a PUnit.unit
    exact singleton_first_use_unsafe.2.2 safe
  · have singleton := singleton_first_use_unsafe.1
    change lateCompetitor = constantPair 0 at same
    rw [same] at singleton
    have thin : ((constantPair 0).app (𝟙 0)).card ≤ 1 := by
      rw [singleton]
      exact (Finset.card_singleton (false : values.obj 0)).le
    exact (Nat.not_le_of_lt (pair_wide (𝟙 0))) thin

/-- Add the delayed pair and its world restrictions on the same signed family. -/
def checking : Grammar Tail :=
  {p | p ∈ executable ∨ ∃ f : (0 : World) ⟶ p.1, p.2.1 = lateCompetitor.restrict f}

theorem checking_world_closed (p : SignedPoint Tail) (admitted : p ∈ checking)
    {d : World} (f : p.1 ⟶ d) : ⟨d, (totalFunctor Tail).map f p.2⟩ ∈ checking := by
  rcases admitted with original | ⟨g, same⟩
  · exact Or.inl (executable_world_closed p original f)
  · refine Or.inr ⟨g ≫ f, ?_⟩
    change p.2.1.restrict f = _
    rw [same, Behavior.restrict_comp]

theorem late_width : wideWorlds lateCompetitor = {1} := by
  have fragile : Fragile (values.map step false) true :=
    ⟨Bool.false_ne_true, fun e _ strict => ((not_lt_of_ge (Fin.le_last e)) strict).elim⟩
  have same : delayedPair (A := values) step false true = lateCompetitor :=
    delayedPair_eq_union_principal (A := values) step false true
  exact same ▸ wideWorlds_delayedPair (A := values) step false true fragile

theorem checking_late_mandatory :
    (1 : World) ∈ mandatory display (ReturnDisplay.negative values) demand checking :=
  ⟨⟨0, lateCompetitor, PUnit.unit⟩, Or.inr ⟨𝟙 0, (Behavior.restrict_id _).symm⟩,
    singleton_first_use_unsafe.2.2, late_width⟩

theorem checking_late_safe : Safe checking {1} := by
  rintro ⟨c, R, tail⟩ admitted thin
  change (⟨c, R, tail⟩ : SignedPoint Tail) ∈ executable ∨
    ∃ f : (0 : World) ⟶ c, R = lateCompetitor.restrict f at admitted
  change GateThin {1} R at thin
  change DemandSafe display (ReturnDisplay.negative values) demand tail
  rcases admitted with original | ⟨f, same⟩
  · exact executable_singleton_safe 1 _ original thin
  · subst R
    intro d g _ _ active
    change d = 0 at active
    subst d
    have zero : c = 0 := le_antisymm (leOfHom g) (Fin.zero_le _)
    subst c
    have identity : f = 𝟙 (0 : World) := Subsingleton.elim _ _
    subst f
    rw [Behavior.restrict_id] at thin
    have wide : (1 : World) ∈ wideWorlds lateCompetitor := late_width.symm ▸ Set.mem_singleton _
    exact (Set.disjoint_left.mp ((gateThin_iff_disjoint _ _).mp thin)
      wide (Set.mem_singleton _)).elim

theorem checking_least : IsLeast {V | Safe checking V} ({1} : Set World) := by
  refine ⟨checking_late_safe, ?_⟩
  intro U safe
  exact Set.singleton_subset_iff.mpr
    (mandatory_subset_of_safeGate display (ReturnDisplay.negative values) demand checking
      safe checking_late_mandatory)

/-- Every extracted, still-distinct challenger in the checking class reaches the late pair. -/
noncomputable def checking_extraction :
    SameUseExtraction display (ReturnDisplay.negative values) demand checking := by
  apply extractionOfAdmission
  rintro ⟨c, R, tail⟩ _ ⟨d, f, x, member, active, e, g, b, hb, distinct⟩ t j fragile
  change d = 0 at active
  subst d
  cases x
  change Fragile (A := values) (c := t) false b at fragile
  have final : t = 1 := by
    by_contra earlier
    have toEnd : t ⟶ (1 : World) := homOfLE (Fin.le_last _)
    have strict := lt_of_le_of_ne (leOfHom toEnd) earlier
    exact fragile.1 (fragile.2 1 toEnd strict)
  subst t
  have challenger : b = true := by
    cases b
    · exact (fragile.1 rfl).elim
    · rfl
  subst b
  refine Or.inr ⟨𝟙 0, ?_⟩
  change delayedPair (A := values) (g ≫ j) false true = lateCompetitor.restrict (𝟙 0)
  rw [show g ≫ j = step from Subsingleton.elim _ _, Behavior.restrict_id]
  exact delayedPair_eq_union_principal (A := values) step false true

/-- Enlarging the grammar makes the gate least there and sound for the original class. -/
theorem enlargement_scope :
    IsLeast {V | Safe checking V} ({1} : Set World) ∧ Safe executable {1} ∧
      ¬ ∃ U : Set World, IsLeast {V | Safe executable V} U :=
  ⟨checking_least, safeGate_of_enlargement display (ReturnDisplay.negative values) demand checking
    (fun _ admitted => Or.inl admitted) checking_least.1, executable_no_least⟩

private theorem worldCases (d : World) : d = 0 ∨ d = 1 := by
  fin_cases d <;> decide

private def lateFutures (d : World) : List (Σ e : World, d ⟶ e) :=
  if early : d ≤ (0 : World) then
    [⟨0, homOfLE early⟩, ⟨1, homOfLE (Fin.le_last d)⟩]
  else [⟨1, homOfLE (Fin.le_last d)⟩]

private theorem lateFutures_complete (d : World) (f : Σ e : World, d ⟶ e) :
    f ∈ lateFutures d := by
  obtain ⟨e, f⟩ := f
  rcases worldCases e with rfl | rfl
  · have early : d ≤ (0 : World) := leOfHom f
    rw [show f = homOfLE early from Subsingleton.elim _ _, lateFutures, dif_pos early]
    exact List.mem_cons_self
  · rw [show f = homOfLE (Fin.le_last d) from Subsingleton.elim _ _, lateFutures]
    split <;> simp

private def lateRows (d : World) (_ : (0 : World) ⟶ d) : List (values.obj d) :=
  if d = 0 then [false] else [false, true]

private theorem lateRows_exact (d : World) (f : (0 : World) ⟶ d) (a : values.obj d) :
    a ∈ lateRows d f ↔ a ∈ lateCompetitor.app f := by
  rcases worldCases d with rfl | rfl
  · rw [show f = 𝟙 (0 : World) from Subsingleton.elim _ _, singleton_first_use_unsafe.1]
    change a ∈ ([false] : List Bool) ↔ a ∈ ({false} : Finset Bool)
    exact (List.mem_singleton : a ∈ ([false] : List Bool) ↔ a = false).trans
      (Finset.mem_singleton : a ∈ ({false} : Finset Bool) ↔ a = false).symm
  · have same : delayedPair (A := values) step false true = lateCompetitor :=
      delayedPair_eq_union_principal (A := values) step false true
    rw [← same, mem_delayedPair]
    change a ∈ ([false, true] : List Bool) ↔ a = false ∨ ∃ _ : (1 : World) ⟶ 1, a = true
    exact ⟨fun member => by
      rcases List.mem_cons.mp member with rfl | member
      · exact Or.inl rfl
      · exact Or.inr ⟨𝟙 _, List.mem_singleton.mp member⟩,
      fun member => by
        rcases member with rfl | ⟨_, rfl⟩
        · exact List.mem_cons_self
        · exact List.mem_cons.mpr (Or.inr List.mem_cons_self)⟩

/-- An executable presentation of the semantic late-competitor profile. -/
def lateScan : FiniteScan values 0 where
  futures := lateFutures
  receipts := lateRows

theorem late_scan_exact : lateScan.Exact lateCompetitor where
  complete := lateFutures_complete
  rowsNodup d _ := by
    change (if d = 0 then ([false] : List Bool) else [false, true]).Nodup
    split <;> simp
  exactRows := lateRows_exact

private def lateExposure (d : World) (_ : (0 : World) ⟶ d) (a : values.obj d) : Bool :=
  decide (d = 0) && !a

theorem late_exposure_complete :
    CompleteExposure display (ReturnDisplay.negative values) demand (R := lateCompetitor) PUnit.unit
      lateScan lateExposure := by
  intro d f a supported _
  constructor
  · intro answer
    obtain ⟨atRoot, isFalse⟩ := Bool.and_eq_true_iff.mp answer
    have zero : d = 0 := of_decide_eq_true atRoot
    have key : a = false := by
      cases a
      · rfl
      · exact Bool.noConfusion isFalse
    refine ⟨(), ?_, key.symm, zero⟩
    change false ∈ lateCompetitor.app f
    exact key ▸ supported
  · rintro ⟨_, _, key, active⟩
    change false = a at key
    change d = 0 at active
    subst a
    simp [lateExposure, active]

/-- The executable checker rejects even though the use row is a singleton. -/
theorem late_scan_refuses : checkDemandSafe lateScan lateExposure = false := rfl

theorem late_scan_has_witness :
    Nonempty (UnsafeWitness display (ReturnDisplay.negative values) demand
      (R := lateCompetitor) PUnit.unit) :=
  (checkDemandSafe_eq_false_iff display (ReturnDisplay.negative values) demand
    PUnit.unit lateScan lateExposure late_scan_exact late_exposure_complete).mp late_scan_refuses

/-- info: false -/
#guard_msgs in
#eval checkDemandSafe lateScan lateExposure

end Lapsed

namespace SignedTails

open LapsedDemand (World values display lateCompetitor singleton_first_use_unsafe)

private abbrev Flag := (Functor.const World).obj Bool
private abbrev Tail := CategoryOfElements.π (diagram values) ⋙ Flag
private abbrev negative := Refinement.NegativeTail.constant (A := values) Flag

private def demand : PureDemand display Tail := fun {c} _ flag => c = 0 ∧ flag = true

private noncomputable def inactive : SignedPoint Tail := ⟨0, lateCompetitor, false⟩
private noncomputable def active : SignedPoint Tail := ⟨0, lateCompetitor, true⟩

def inactiveOnly : Grammar Tail := {p | p = inactive}
def bothTails : Grammar Tail := {p | p = inactive ∨ p = active}

private abbrev producer (p : SignedPoint Tail) : (diagram values).Elements := ⟨p.1, p.2.1⟩

/-- Changing admission of the actual tail leaves the producer projection equal. -/
theorem same_producer_scope : producer '' inactiveOnly = producer '' bothTails := by
  apply Set.Subset.antisymm (Set.image_mono (fun _ h => Or.inl h)) _
  rintro _ ⟨p, admitted, rfl⟩
  rcases admitted with rfl | rfl <;> exact ⟨inactive, rfl, rfl⟩

theorem active_excluded : active ∉ inactiveOnly := by
  intro admitted
  have same : active = inactive := admitted
  exact Bool.noConfusion (congrArg (fun p : SignedPoint Tail => (p.2.2 : Bool)) same)

private theorem inactive_safe :
    DemandSafe display negative demand (R := lateCompetitor) false := by
  intro _ _ _ _ exposed
  change _ ∧ false = true at exposed
  exact Bool.noConfusion exposed.2

private theorem active_unsafe :
    ¬ DemandSafe display negative demand (R := lateCompetitor) true := by
  intro safe
  apply singleton_first_use_unsafe.2.2
  intro d f x member exposed
  have early : d = 0 := exposed
  exact safe d f x member ⟨early, rfl⟩

theorem inactive_empty_safe : SafeGate display negative demand inactiveOnly ∅ := by
  intro p admitted _
  change p = inactive at admitted
  subst p
  exact inactive_safe

theorem active_forces_late :
    (1 : World) ∈ mandatory display negative demand bothTails :=
  ⟨active, Or.inr rfl, active_unsafe, Lapsed.late_width⟩

private theorem both_late_safe : SafeGate display negative demand bothTails {1} := by
  intro p admitted thin
  rcases admitted with rfl | rfl
  · exact inactive_safe
  · have wide : (1 : World) ∈ wideWorlds lateCompetitor :=
      Lapsed.late_width.symm ▸ Set.mem_singleton _
    have disjoint := (gateThin_iff_disjoint lateCompetitor {1}).mp thin
    exact (Set.disjoint_left.mp disjoint wide (Set.mem_singleton _)).elim

/-- At the same producer, including the active tail changes the least gate. -/
theorem admission_changes_least :
    IsLeast {U | SafeGate display negative demand inactiveOnly U} ∅ ∧
      IsLeast {U | SafeGate display negative demand bothTails U} ({1} : Set World) := by
  refine ⟨⟨inactive_empty_safe, fun U _ => Set.empty_subset U⟩, ⟨both_late_safe, ?_⟩⟩
  intro U safe
  exact Set.singleton_subset_iff.mpr
    (mandatory_subset_of_safeGate display negative demand bothTails safe active_forces_late)

end SignedTails

namespace Unrelated

open LapsedDemand (World step)

private abbrev values : World ⥤ Type := (Functor.const World).obj (Fin 4)
private abbrev aKey : Fin 4 := 0
private abbrev bKey : Fin 4 := 1
private abbrev cKey : Fin 4 := 2
private abbrev dKey : Fin 4 := 3

private def display : (Functor.const World).obj Bool ⟶ values :=
  (Functor.const World).map (↾fun x : Bool => if x then cKey else aKey)

private abbrev Tail := ReturnDisplay.tail values
private abbrev negative := ReturnDisplay.negative values
private def demand : PureDemand display Tail := fun {c} _ _ => c = 0

private noncomputable def constantPair (c : World) : Behavior values c :=
  pairProfile (A := values) aKey bKey
private noncomputable def latePair : Behavior values 0 := delayedPair (A := values) step cKey dKey

/-- The unrelated delayed pair has two keys disjoint from the constant pair. -/
def named : Grammar Tail :=
  {p | (∃ a : values.obj p.1, p.2.1 = Behavior.pure a) ∨
    p.2.1 = constantPair p.1 ∨ ∃ f : (0 : World) ⟶ p.1, p.2.1 = latePair.restrict f}

theorem named_world_closed (p : SignedPoint Tail) (admitted : p ∈ named)
    {d : World} (f : p.1 ⟶ d) : ⟨d, (totalFunctor Tail).map f p.2⟩ ∈ named := by
  rcases admitted with ⟨a, same⟩ | same | ⟨g, same⟩
  · exact Or.inl ⟨values.map f a, by
      change p.2.1.restrict f = Behavior.pure _
      rw [same, Behavior.restrict_pure]⟩
  · apply Or.inr
    apply Or.inl
    change p.2.1.restrict f = constantPair d
    rw [same, constantPair, pairProfile, Behavior.restrict_union,
      Behavior.restrict_pure, Behavior.restrict_pure]
    rfl
  · refine Or.inr (Or.inr ⟨g ≫ f, ?_⟩)
    change p.2.1.restrict f = _
    rw [same, Behavior.restrict_comp]

private theorem pair_wide {c d : World} (f : c ⟶ d) :
    1 < ((constantPair c).app f).card := by
  apply Nat.lt_of_not_ge
  intro thin
  have left : aKey ∈ (constantPair c).app f :=
    (mem_pairProfile (A := values) aKey bKey f aKey).mpr (Or.inl rfl)
  have right : bKey ∈ (constantPair c).app f :=
    (mem_pairProfile (A := values) aKey bKey f bKey).mpr (Or.inr rfl)
  exact (by decide : aKey ≠ bKey) (Finset.card_le_one.mp thin aKey left bKey right)

private theorem late_width : wideWorlds latePair = {1} := by
  have fragile : Fragile (values.map step cKey) dKey :=
    ⟨by change cKey ≠ dKey; decide, fun e _ strict => ((not_lt_of_ge (Fin.le_last e)) strict).elim⟩
  exact wideWorlds_delayedPair (A := values) step cKey dKey fragile

private def constantWitness : UnsafeWitness display negative demand
    (R := constantPair 0) PUnit.unit where
  useWorld := 0
  useArrow := 𝟙 0
  display := false
  member := (mem_pairProfile (A := values) aKey bKey _ aKey).mpr (Or.inl rfl)
  active := rfl
  challengerWorld := 0
  future := 𝟙 0
  challenger := bKey
  challengerMember := (mem_pairProfile (A := values) aKey bKey _ bKey).mpr (Or.inr rfl)
  distinct := by change bKey ≠ aKey; decide

private def lateWitness : UnsafeWitness display negative demand (R := latePair) PUnit.unit where
  useWorld := 0
  useArrow := 𝟙 0
  display := true
  member := (mem_delayedPair (A := values) step cKey dKey _ cKey).mpr (Or.inl rfl)
  active := rfl
  challengerWorld := 1
  future := step
  challenger := dKey
  challengerMember := (mem_delayedPair (A := values) step cKey dKey _ dKey).mpr
    (Or.inr ⟨𝟙 1, rfl⟩)
  distinct := by change dKey ≠ cKey; decide

private theorem late_safe : SafeGate display negative demand named {1} := by
  rintro ⟨c, R, tail⟩ admitted thin
  change GateThin {1} R at thin
  change DemandSafe display negative demand tail
  change (∃ a : values.obj c, R = Behavior.pure a) ∨
    R = constantPair c ∨ ∃ f : (0 : World) ⟶ c, R = latePair.restrict f at admitted
  rcases admitted with ⟨a, same⟩ | same | ⟨f, same⟩
  · subst R
    exact demandSafe_pure a tail
  · subst R
    exact (Nat.not_le_of_lt (pair_wide (homOfLE (Fin.le_last c))))
      (thin 1 (homOfLE (Fin.le_last c)) (Set.mem_singleton _)) |>.elim
  · subst R
    intro d g _ _ active
    change d = 0 at active
    subst d
    have zero : c = 0 := le_antisymm (leOfHom g) (Fin.zero_le _)
    subst c
    rw [show f = 𝟙 (0 : World) from Subsingleton.elim _ _, Behavior.restrict_id] at thin
    have wide : (1 : World) ∈ wideWorlds latePair := late_width.symm ▸ Set.mem_singleton _
    exact (Set.disjoint_left.mp ((gateThin_iff_disjoint _ _).mp thin)
      wide (Set.mem_singleton _)).elim

theorem named_least : IsLeast {V | SafeGate display negative demand named V} ({1} : Set World) := by
  have forced : (1 : World) ∈ mandatory display negative demand named :=
    ⟨⟨0, latePair, PUnit.unit⟩, Or.inr (Or.inr ⟨𝟙 0, (Behavior.restrict_id _).symm⟩),
      lateWitness.not_safe, late_width⟩
  exact ⟨late_safe, fun _ safe =>
    Set.singleton_subset_iff.mpr (mandatory_subset_of_safeGate display negative demand named safe forced)⟩

theorem named_has_no_same_use_extraction :
    ¬ Nonempty (SameUseExtraction display negative demand named) := by
  rintro ⟨rule⟩
  let p : SignedPoint Tail := ⟨0, constantPair 0, PUnit.unit⟩
  let picked := rule p (Or.inr (Or.inl rfl)) constantWitness
  let Q : Behavior values 0 := constantWitness.obstructionProfile picked.extension
  have width : wideWorlds Q = {picked.world} :=
    wideWorlds_delayedPair (constantWitness.future ≫ picked.extension) _ _ picked.fragile
  have admitted : (∃ a : values.obj 0, Q = Behavior.pure a) ∨
      Q = constantPair 0 ∨ ∃ f : (0 : World) ⟶ (0 : World), Q = latePair.restrict f :=
    picked.admitted
  rcases admitted with ⟨a, same⟩ | same | ⟨f, same⟩
  · have thin : GateThin Set.univ Q := same.symm ▸ GateThin.pure a
    exact Set.disjoint_left.mp ((gateThin_iff_disjoint _ _).mp thin)
      (width.symm ▸ Set.mem_singleton _) (Set.mem_univ _)
  · have early : (0 : World) ∈ wideWorlds Q := same.symm ▸ ⟨𝟙 0, pair_wide (𝟙 0)⟩
    have late : (1 : World) ∈ wideWorlds Q := same.symm ▸ ⟨step, pair_wide step⟩
    rw [width, Set.mem_singleton_iff] at early late
    exact (by decide : (0 : World) ≠ 1) (early.trans late.symm)
  · have original : aKey ∈ Q.app (𝟙 (0 : World)) :=
      constantWitness.obstruction_member picked.extension
    rw [same, show f = 𝟙 (0 : World) from Subsingleton.elim _ _, Behavior.restrict_id] at original
    rcases (mem_delayedPair (A := values) step cKey dKey (𝟙 0) aKey).mp original with orig | ⟨g, _⟩
    · exact (by decide : aKey ≠ cKey) orig
    · exact (by decide : ¬ (1 : World) ≤ 0) (leOfHom g)

/-- A singleton-width witness can come from an unrelated admitted producer. -/
theorem least_without_same_use_extraction :
    IsLeast {V | SafeGate display negative demand named V} ({1} : Set World) ∧
      ¬ Nonempty (SameUseExtraction display negative demand named) :=
  ⟨named_least, named_has_no_same_use_extraction⟩

end Unrelated

end Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.Lapsed.constantPair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.Lapsed.constantPair

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.Lapsed.executable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.Lapsed.executable

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.Lapsed.executable_world_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.Lapsed.executable_world_closed

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.Lapsed.executable_singleton_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.Lapsed.executable_singleton_safe

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.Lapsed.executable_empty_unsafe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.Lapsed.executable_empty_unsafe

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.Lapsed.executable_no_least' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.Lapsed.executable_no_least

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.Lapsed.delayed_not_executable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.Lapsed.delayed_not_executable

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.Lapsed.checking' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.Lapsed.checking

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.Lapsed.checking_world_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.Lapsed.checking_world_closed

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.Lapsed.late_width' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.Lapsed.late_width

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.Lapsed.checking_late_mandatory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.Lapsed.checking_late_mandatory

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.Lapsed.checking_late_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.Lapsed.checking_late_safe

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.Lapsed.checking_least' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.Lapsed.checking_least

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.Lapsed.checking_extraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.Lapsed.checking_extraction

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.Lapsed.enlargement_scope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.Lapsed.enlargement_scope

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.Lapsed.lateScan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.Lapsed.lateScan

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.Lapsed.late_scan_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.Lapsed.late_scan_exact

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.Lapsed.late_exposure_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.Lapsed.late_exposure_complete

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.Lapsed.late_scan_refuses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.Lapsed.late_scan_refuses

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.Lapsed.late_scan_has_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.Lapsed.late_scan_has_witness

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.SignedTails.inactiveOnly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.SignedTails.inactiveOnly

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.SignedTails.bothTails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.SignedTails.bothTails

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.SignedTails.same_producer_scope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.SignedTails.same_producer_scope

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.SignedTails.active_excluded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.SignedTails.active_excluded

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.SignedTails.inactive_empty_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.SignedTails.inactive_empty_safe

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.SignedTails.active_forces_late' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.SignedTails.active_forces_late

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.SignedTails.admission_changes_least' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.SignedTails.admission_changes_least

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.Unrelated.named' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.Unrelated.named

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.Unrelated.named_world_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.Unrelated.named_world_closed

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.Unrelated.named_least' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.Unrelated.named_least

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.Unrelated.named_has_no_same_use_extraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.Unrelated.named_has_no_same_use_extraction

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.Unrelated.least_without_same_use_extraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGateExamples.Unrelated.least_without_same_use_extraction
