import Minerva.Experiments.FutureEvidence.RetiredDemandGate

/-!
# Fixed demand gates relative to a signed grammar

The admitted class specifies both the producer and its reached tail. A gate
must meet the wide worlds of each admitted unsafe member. A singleton-width
unsafe member forces its unique wide world. The same-use extraction rule
retains the actual tail and derives admission of a delayed two-seed profile.

The criteria use the native demand predicate. Finiteness of the profile rows
does not decide exposure in the display fibre.
-/

namespace Minerva.Experiments.FutureEvidence.GrammarDemandGate

open CategoryTheory MinervaOrder.FunctorToTypesSlice
open MinervaOrder.FutureEvidence ReceiptDemandGate
open Refinement (NegativeTail)
open GateSeparation (GateThin)
open RetiredDemandGate (delayedPair mem_delayedPair delayedPair_below gateThin_delayedPair_iff_omits)

universe u

section Width

variable {C : Type u} [Category.{u} C] {A X : C ⥤ Type u}
  {Θ : (diagram A).Elements ⥤ Type u}

/-- A world is wide if some row reaching it contains distinct receipts. -/
def wideWorlds {c : C} (R : Behavior A c) : Set C :=
  {d | ∃ f : c ⟶ d, 1 < (R.app f).card}

theorem gateThin_iff_disjoint {c : C} (R : Behavior A c) (U : Set C) :
    GateThin U R ↔ Disjoint (wideWorlds R) U := by
  rw [Set.disjoint_left]
  exact ⟨fun thin _ ⟨f, wide⟩ inside => (Nat.not_le_of_lt wide) (thin _ f inside),
    fun apart d f inside => Nat.le_of_not_gt fun wide => apart ⟨f, wide⟩ inside⟩

/-- A supported receipt persists to every row of its suffix. -/
theorem restrict_eq_pure_iff_rowThin {c d : C} (R : Behavior A c) (f : c ⟶ d)
    (a : A.obj d) (member : a ∈ R.app f) :
    R.restrict f = Behavior.pure a ↔ ∀ (e : C) (g : d ⟶ e), (R.app (f ≫ g)).card ≤ 1 := by
  constructor
  · intro pure e g
    change ((R.restrict f).app g).card ≤ 1
    rw [pure]
    exact le_of_eq (Finset.card_singleton _)
  · intro thin
    apply Behavior.ext
    intro e g
    change R.app (f ≫ g) = {A.map g a}
    apply Finset.Subset.antisymm
    · intro b hb
      exact Finset.mem_singleton.mpr
        (Finset.card_le_one.mp (thin e g) b hb _ (R.transport f g member))
    · intro b hb
      obtain rfl := Finset.mem_singleton.mp hb
      exact R.transport f g member

theorem restrict_eq_pure_iff_card_one {c d : C} (R : Behavior A c) (f : c ⟶ d)
    (a : A.obj d) (member : a ∈ R.app f) :
    R.restrict f = Behavior.pure a ↔ ∀ (e : C) (g : d ⟶ e), (R.app (f ≫ g)).card = 1 := by
  refine ⟨fun pure e g => ?_, fun one =>
    (restrict_eq_pure_iff_rowThin R f a member).mpr fun e g => (one e g).le⟩
  change ((R.restrict f).app g).card = 1
  rw [pure]
  exact Finset.card_singleton _

variable (π : X ⟶ A) (N : NegativeTail Θ) (D : PureDemand π Θ)

/-- Exposure ranges over the entire display fibre of this receipt. -/
def ReceiptExposed {c d : C} {R : Behavior A c} (tail : Θ.obj ⟨c, R⟩)
    (f : c ⟶ d) (a : A.obj d) : Prop :=
  ∃ (x : X.obj d) (member : π.app d x ∈ R.app f),
    π.app d x = a ∧ Exposed π N D tail f x member

/-- Only receipt fibres with a wide future row can refute demand safety. -/
theorem demandSafe_iff_receiptWidth {c : C} {R : Behavior A c} (tail : Θ.obj ⟨c, R⟩) :
    DemandSafe π N D tail ↔
      ∀ (d : C) (f : c ⟶ d) (a : A.obj d), ReceiptExposed π N D tail f a →
        ∀ (e : C) (g : d ⟶ e), (R.app (f ≫ g)).card ≤ 1 := by
  constructor
  · rintro safe d f a ⟨x, member, rfl, active⟩
    exact (restrict_eq_pure_iff_rowThin R f _ member).mp (safe d f x member active)
  · intro thin d f x member active
    exact (restrict_eq_pure_iff_rowThin R f _ member).mpr
      (thin d f (π.app d x) ⟨x, member, rfl, active⟩)

/-- A failed demanded use records its actual exposure and a competing future receipt. -/
structure UnsafeWitness {c : C} {R : Behavior A c} (tail : Θ.obj ⟨c, R⟩) where
  useWorld : C
  useArrow : c ⟶ useWorld
  display : X.obj useWorld
  member : π.app useWorld display ∈ R.app useArrow
  active : Exposed π N D tail useArrow display member
  challengerWorld : C
  future : useWorld ⟶ challengerWorld
  challenger : A.obj challengerWorld
  challengerMember : challenger ∈ R.app (useArrow ≫ future)
  distinct : challenger ≠ A.map future (π.app useWorld display)

variable {π N D}

theorem UnsafeWitness.not_safe {c : C} {R : Behavior A c} {tail : Θ.obj ⟨c, R⟩}
    (w : UnsafeWitness π N D tail) : ¬ DemandSafe π N D tail := by
  intro safe
  have pure := safe w.useWorld w.useArrow w.display w.member w.active
  have member : w.challenger ∈ (R.restrict w.useArrow).app w.future := w.challengerMember
  rw [pure] at member
  exact w.distinct ((Behavior.pure_app_mem _ _ _).mp member)

theorem UnsafeWitness.wide {c : C} {R : Behavior A c} {tail : Θ.obj ⟨c, R⟩}
    (w : UnsafeWitness π N D tail) : w.challengerWorld ∈ wideWorlds R := by
  refine ⟨w.useArrow ≫ w.future, Nat.lt_of_not_ge fun thin => w.distinct ?_⟩
  exact Finset.card_le_one.mp thin _ w.challengerMember _
    (R.transport w.useArrow w.future w.member)

private theorem challenger_of_wide {E : Type u} {s : Finset E} (a : E)
    (wide : 1 < s.card) : ∃ b ∈ s, b ≠ a := by
  classical
  by_contra! noChallenger
  apply (Nat.not_le_of_lt wide)
  exact Finset.card_le_one.mpr fun b hb d hd =>
    (noChallenger b hb).trans (noChallenger d hd).symm

/-- Converting arbitrary semantic failure to a witness uses classical reasoning. -/
theorem not_demandSafe_iff_witness {c : C} {R : Behavior A c} (tail : Θ.obj ⟨c, R⟩) :
    ¬ DemandSafe π N D tail ↔ Nonempty (UnsafeWitness π N D tail) := by
  classical
  refine ⟨fun hbad => ?_, fun ⟨w⟩ => w.not_safe⟩
  have failure := (not_congr (demandSafe_iff_receiptWidth π N D tail)).mp hbad
  push Not at failure
  obtain ⟨d, f, _, ⟨x, member, rfl, active⟩, e, g, wide⟩ := failure
  obtain ⟨b, hb, distinct⟩ := challenger_of_wide (A.map g (π.app d x)) wide
  exact ⟨⟨d, f, x, member, active, e, g, b, hb, distinct⟩⟩

end Width

section LeastGate

variable {C : Type u} [Category.{u} C] {A X : C ⥤ Type u}
  {Θ : (diagram A).Elements ⥤ Type u}

/-- Reuse the total elements of the negative tail as the signed producer indices. -/
abbrev SignedPoint (Θ : (diagram A).Elements ⥤ Type u) := (totalFunctor Θ).Elements

abbrev Grammar (Θ : (diagram A).Elements ⥤ Type u) := Set (SignedPoint Θ)

variable (π : X ⟶ A) (N : NegativeTail Θ) (D : PureDemand π Θ) (G : Grammar Θ)

def SafeGate (U : Set C) : Prop :=
  ∀ p ∈ G, GateThin U p.2.1 → DemandSafe π N D p.2.2

def HitsUnsafe (U : Set C) : Prop :=
  ∀ p ∈ G, ¬ DemandSafe π N D p.2.2 → ∃ t ∈ wideWorlds p.2.1, t ∈ U

/-- Each admitted unsafe profile whose sole wide world is t forces that world. -/
def mandatory : Set C :=
  {t | ∃ p ∈ G, ¬ DemandSafe π N D p.2.2 ∧ wideWorlds p.2.1 = {t}}

theorem safeGate_iff_hitsUnsafe (U : Set C) :
    SafeGate π N D G U ↔ HitsUnsafe π N D G U := by
  classical
  constructor
  · intro safe p admitted hbad
    by_contra! noHit
    apply hbad
    apply safe p admitted
    exact (gateThin_iff_disjoint _ _).mpr (Set.disjoint_left.mpr noHit)
  · intro hits p admitted thin
    by_contra hbad
    obtain ⟨t, wide, inside⟩ := hits p admitted hbad
    exact Set.disjoint_left.mp ((gateThin_iff_disjoint _ _).mp thin) wide inside

theorem mandatory_subset_of_safeGate {U : Set C} (safe : SafeGate π N D G U) :
    mandatory π N D G ⊆ U := by
  rintro t ⟨p, admitted, hbad, width⟩
  obtain ⟨z, wide, inside⟩ := (safeGate_iff_hitsUnsafe π N D G U).mp safe p admitted hbad
  rw [width, Set.mem_singleton_iff] at wide
  exact wide ▸ inside

theorem safeGate_omit_iff (t : C) :
    SafeGate π N D G {s | s ≠ t} ↔ t ∉ mandatory π N D G := by
  refine ⟨fun safe forced => (mandatory_subset_of_safeGate π N D G safe forced) rfl, ?_⟩
  intro absent
  apply (safeGate_iff_hitsUnsafe π N D G _).mpr
  intro p admitted hbad
  classical
  by_contra miss
  push Not at miss
  have only : ∀ s ∈ wideWorlds p.2.1, s = t := fun s wide =>
    not_ne_iff.mp (miss s wide)
  obtain ⟨w⟩ := (not_demandSafe_iff_witness p.2.2).mp hbad
  have here : t ∈ wideWorlds p.2.1 := only w.challengerWorld w.wide ▸ w.wide
  exact absent ⟨p, admitted, hbad, Set.eq_singleton_iff_unique_mem.mpr ⟨here, only⟩⟩

/-- The mandatory worlds are exactly the intersection of all safe gates. -/
theorem mem_mandatory_iff (t : C) :
    t ∈ mandatory π N D G ↔ ∀ U, SafeGate π N D G U → t ∈ U := by
  refine ⟨fun forced _ safe => mandatory_subset_of_safeGate π N D G safe forced, ?_⟩
  intro every
  by_contra absent
  exact (every _ ((safeGate_omit_iff π N D G t).mpr absent)) rfl

theorem eq_mandatory_of_isLeast {U : Set C} (least : IsLeast {V | SafeGate π N D G V} U) :
    U = mandatory π N D G := by
  apply Set.Subset.antisymm _ (mandatory_subset_of_safeGate π N D G least.1)
  intro t inU
  exact (mem_mandatory_iff π N D G t).mpr fun _ safe => least.2 safe inU

theorem isLeast_mandatory_iff :
    IsLeast {U | SafeGate π N D G U} (mandatory π N D G) ↔
      HitsUnsafe π N D G (mandatory π N D G) :=
  ⟨fun least => (safeGate_iff_hitsUnsafe π N D G _).mp least.1,
    fun hits => ⟨(safeGate_iff_hitsUnsafe π N D G _).mpr hits,
      fun _ safe => mandatory_subset_of_safeGate π N D G safe⟩⟩

/-- Leastness among all subsets of the fixed world set is equivalent to witness coverage. -/
theorem exists_least_iff :
    (∃ U, IsLeast {V | SafeGate π N D G V} U) ↔ HitsUnsafe π N D G (mandatory π N D G) := by
  refine ⟨fun ⟨U, least⟩ => ?_, fun hits => ⟨_, (isLeast_mandatory_iff π N D G).mpr hits⟩⟩
  rw [eq_mandatory_of_isLeast π N D G least] at least
  exact (isLeast_mandatory_iff π N D G).mp least

theorem safeGate_of_enlargement {E : Grammar Θ} (included : E ⊆ G) {U : Set C}
    (safe : SafeGate π N D G U) : SafeGate π N D E U :=
  fun p admitted => safe p (included admitted)

theorem mandatory_mono {E : Grammar Θ} (included : E ⊆ G) :
    mandatory π N D E ⊆ mandatory π N D G := by
  rintro t ⟨p, admitted, hbad, width⟩
  exact ⟨p, included admitted, hbad, width⟩

/-- Reflection of singleton witnesses transfers leastness back to a smaller grammar. -/
theorem isLeast_of_enlargement_reflection {E : Grammar Θ} (included : E ⊆ G)
    (reflect : mandatory π N D G ⊆ mandatory π N D E) {U : Set C}
    (least : IsLeast {V | SafeGate π N D G V} U) : IsLeast {V | SafeGate π N D E V} U := by
  refine ⟨safeGate_of_enlargement π N D G included least.1, ?_⟩
  intro V safe
  rw [eq_mandatory_of_isLeast π N D G least]
  exact reflect.trans (mandatory_subset_of_safeGate π N D E safe)

end LeastGate

section Delayed

variable {W : Type u} [PartialOrder W] {A X : W ⥤ Type u}
  {Θ : (diagram A).Elements ⥤ Type u}

theorem wideWorlds_delayedPair {d t : W} (k : d ⟶ t) (a : A.obj d) (b : A.obj t)
    (fragile : Fragile (A.map k a) b) : wideWorlds (delayedPair k a b) = {t} := by
  classical
  ext e
  calc
    e ∈ wideWorlds (delayedPair k a b) ↔ ¬ GateThin {e} (delayedPair k a b) := by
      rw [gateThin_iff_disjoint, Set.disjoint_singleton_right, not_not]
    _ ↔ t ∈ ({e} : Set W) := by
      rw [gateThin_delayedPair_iff_omits k a b fragile {e}, not_not]
    _ ↔ e ∈ ({t} : Set W) := by simp only [Set.mem_singleton_iff, eq_comm]

variable {π : X ⟶ A} {N : NegativeTail Θ} {D : PureDemand π Θ}

namespace UnsafeWitness

variable {c : W} {R : Behavior A c} {tail : Θ.obj ⟨c, R⟩}
  (w : UnsafeWitness π N D tail)

/-- The delayed pair uses the same original receipt and the challenger transported to t. -/
noncomputable def obstructionProfile {t : W} (j : w.challengerWorld ⟶ t) :
    Behavior A w.useWorld :=
  delayedPair (w.future ≫ j) (π.app _ w.display) (A.map j w.challenger)

theorem obstruction_included {t : W} (j : w.challengerWorld ⟶ t) :
    (w.obstructionProfile j).Included (R.restrict w.useArrow) := by
  apply delayedPair_below w.member
  simpa only [Category.assoc] using
    R.transport (w.useArrow ≫ w.future) j w.challengerMember

/-- The extracted tail is the native signed movement of the reached tail. -/
noncomputable def obstruction {t : W} (j : w.challengerWorld ⟶ t) : SignedPoint Θ :=
  ⟨w.useWorld, w.obstructionProfile j,
    N.move R _ w.useArrow (w.obstruction_included j) tail⟩

theorem obstruction_member {t : W} (j : w.challengerWorld ⟶ t) :
    π.app w.useWorld w.display ∈ (w.obstructionProfile j).app (𝟙 w.useWorld) :=
  (mem_delayedPair _ _ _ _ _).mpr (Or.inl (A.map_id_apply _ _).symm)

private theorem pureBelow {d e : W} {S : Behavior A d} {f : d ⟶ e} {a : A.obj e}
    (member : a ∈ S.app f) : (Behavior.pure a).Included (S.restrict f) :=
  DependentExtension.singleton_included _ _ ((DiscardChart.restrict_current S f).symm ▸ member)

/-- Both exposure tests receive the same actual entry in the same pure fibre. -/
theorem obstruction_pureTail_eq {t : W} (j : w.challengerWorld ⟶ t) :
    N.move (w.obstructionProfile j) (Behavior.pure (π.app _ w.display)) (𝟙 _)
        (pureBelow (w.obstruction_member j)) (w.obstruction j).2.2 =
      N.move R (Behavior.pure (π.app _ w.display)) w.useArrow (pureBelow w.member) tail := by
  have law := N.move_comp w.useArrow (𝟙 _) (w.obstruction_included j)
    (pureBelow (w.obstruction_member j))
    (pureBelow (w.obstruction_included j _ _ (w.obstruction_member j))) tail
  simpa only [obstruction, Category.comp_id] using law

theorem obstruction_exposed {t : W} (j : w.challengerWorld ⟶ t) :
    Exposed π N D (w.obstruction j).2.2 (𝟙 w.useWorld) w.display (w.obstruction_member j) := by
  apply (exposed_move_iff tail w.useArrow (w.obstruction_included j) _ _ _).mpr
  simpa only [Category.comp_id] using w.active

theorem obstruction_not_safe {t : W} (j : w.challengerWorld ⟶ t)
    (fragile : Fragile (A.map (w.future ≫ j) (π.app _ w.display)) (A.map j w.challenger)) :
    ¬ DemandSafe π N D (w.obstruction j).2.2 := by
  let witness : UnsafeWitness π N D (w.obstruction j).2.2 := {
    useWorld := w.useWorld
    useArrow := 𝟙 _
    display := w.display
    member := w.obstruction_member j
    active := w.obstruction_exposed j
    challengerWorld := t
    future := w.future ≫ j
    challenger := A.map j w.challenger
    challengerMember := (mem_delayedPair _ _ _ _ _).mpr
      (Or.inr ⟨𝟙 t, (A.map_id_apply _ _).symm⟩)
    distinct := fragile.1.symm }
  exact witness.not_safe

end UnsafeWitness

variable (π N D) (G : Grammar Θ)

/-- The output witnesses that this very obstruction with its restricted tail is admitted. -/
structure ExtractedObstruction {c : W} {R : Behavior A c} {tail : Θ.obj ⟨c, R⟩}
    (w : UnsafeWitness π N D tail) where
  world : W
  extension : w.challengerWorld ⟶ world
  fragile : Fragile (A.map (w.future ≫ extension) (π.app _ w.display))
    (A.map extension w.challenger)
  admitted : w.obstruction extension ∈ G

abbrev SameUseExtraction :=
  ∀ p ∈ G, ∀ w : UnsafeWitness π N D p.2.2, ExtractedObstruction π N D G w

theorem hitsUnsafe_of_extraction (rule : SameUseExtraction π N D G) :
    HitsUnsafe π N D G (mandatory π N D G) := by
  intro p admitted bad
  obtain ⟨w⟩ := (not_demandSafe_iff_witness p.2.2).mp bad
  let out := rule p admitted w
  have width := wideWorlds_delayedPair (w.future ≫ out.extension) _ _ out.fragile
  have wide : out.world ∈ wideWorlds (w.obstruction out.extension).2.1 := by
    change out.world ∈ wideWorlds (w.obstructionProfile out.extension)
    exact width.symm ▸ Set.mem_singleton _
  obtain ⟨f, many⟩ := wide
  have included := w.obstruction_included out.extension _ f
  exact ⟨out.world, ⟨w.useArrow ≫ f, many.trans_le (Finset.card_le_card included)⟩,
    w.obstruction out.extension, out.admitted, w.obstruction_not_safe _ out.fragile, width⟩

theorem isLeast_mandatory_of_extraction (rule : SameUseExtraction π N D G) :
    IsLeast {U | SafeGate π N D G U} (mandatory π N D G) :=
  (isLeast_mandatory_iff π N D G).mpr (hitsUnsafe_of_extraction π N D G rule)

/-- Well-founded ascent supplies the last distinct world. Admission of its signed pair is separate. -/
noncomputable def extractionOfAdmission [WellFoundedGT W]
    (close : ∀ p ∈ G, ∀ (w : UnsafeWitness π N D p.2.2) (t : W)
      (j : w.challengerWorld ⟶ t),
      Fragile (A.map (w.future ≫ j) (π.app _ w.display)) (A.map j w.challenger) →
        w.obstruction j ∈ G) : SameUseExtraction π N D G :=
  fun p hp w => Classical.choice (by
    obtain ⟨t, j, fragile⟩ := exists_fragile_future _ _ w.distinct.symm
    have later : Fragile (A.map (w.future ≫ j) (π.app _ w.display)) (A.map j w.challenger) := by
      simpa only [Functor.map_comp_apply] using fragile
    exact ⟨⟨t, j, later, close p hp w t j later⟩⟩)

end Delayed

section FiniteCheck

variable {C : Type u} [Category.{u} C] {A X : C ⥤ Type u}
  {Θ : (diagram A).Elements ⥤ Type u}
  {c : C} {R : Behavior A c}

/-- The executable inputs to the checker. -/
structure FiniteScan (A : C ⥤ Type u) (c : C) where
  futures : ∀ d : C, List (Σ e : C, d ⟶ e)
  receipts : ∀ d : C, (c ⟶ d) → List (A.obj d)

/-- The supplied lists faithfully present the semantic profile. -/
structure FiniteScan.Exact (scan : FiniteScan A c) (R : Behavior A c) : Prop where
  complete : ∀ (d : C) (f : Σ e : C, d ⟶ e), f ∈ scan.futures d
  rowsNodup : ∀ (d : C) (f : c ⟶ d), (scan.receipts d f).Nodup
  exactRows : ∀ (d : C) (f : c ⟶ d) (a : A.obj d), a ∈ scan.receipts d f ↔ a ∈ R.app f

theorem FiniteScan.Exact.rowLength_eq_card {scan : FiniteScan A c} (valid : scan.Exact R)
    {d : C} (f : c ⟶ d) :
    (scan.receipts d f).length = (R.app f).card := by
  classical
  have same : (scan.receipts d f).toFinset = R.app f := by
    ext a
    exact List.mem_toFinset.trans (valid.exactRows d f a)
  rw [← List.toFinset_card_of_nodup (valid.rowsNodup d f), same]

def FiniteScan.futureWide (scan : FiniteScan A c) {d : C} (f : c ⟶ d) : Bool :=
  (scan.futures d).any fun e => decide (1 < (scan.receipts e.1 (f ≫ e.2)).length)

theorem FiniteScan.Exact.futureWide_iff {scan : FiniteScan A c} (valid : scan.Exact R)
    {d : C} (f : c ⟶ d) :
    scan.futureWide f = true ↔ ∃ (e : C) (g : d ⟶ e), 1 < (R.app (f ≫ g)).card := by
  simp only [FiniteScan.futureWide, List.any_eq_true, decide_eq_true_eq, valid.rowLength_eq_card]
  exact ⟨fun ⟨⟨e, g⟩, _, wide⟩ => ⟨e, g, wide⟩,
    fun ⟨e, g, wide⟩ => ⟨⟨e, g⟩, valid.complete d ⟨e, g⟩, wide⟩⟩

/-- Query exposure only at supported receipts whose suffix has a wide row. -/
def checkDemandSafe (scan : FiniteScan A c) (exposure : ∀ d : C, (c ⟶ d) → A.obj d → Bool) :
    Bool :=
  (scan.futures c).all fun f =>
    if scan.futureWide f.2 then
      (scan.receipts f.1 f.2).all fun a => !(exposure f.1 f.2 a)
    else true

variable (π : X ⟶ A) (N : NegativeTail Θ) (D : PureDemand π Θ)
  (tail : Θ.obj ⟨c, R⟩) (scan : FiniteScan A c)
  (exposure : ∀ d : C, (c ⟶ d) → A.obj d → Bool)

/-- The answers cover the entire display fibre at every queried receipt. -/
def CompleteExposure : Prop :=
  ∀ (d : C) (f : c ⟶ d) (a : A.obj d), a ∈ R.app f → scan.futureWide f = true →
    (exposure d f a = true ↔ ReceiptExposed π N D tail f a)

theorem checkDemandSafe_eq_true_iff (valid : scan.Exact R)
    (complete : CompleteExposure π N D tail scan exposure) :
    checkDemandSafe scan exposure = true ↔ DemandSafe π N D tail := by
  rw [demandSafe_iff_receiptWidth]
  simp only [checkDemandSafe, List.all_eq_true]
  constructor
  · intro checked d f a active e g
    apply Nat.le_of_not_gt
    intro wide
    have future := (valid.futureWide_iff f).mpr ⟨e, g, wide⟩
    have atCut := checked ⟨d, f⟩ (valid.complete c ⟨d, f⟩)
    rw [if_pos future, List.all_eq_true] at atCut
    have member : a ∈ R.app f := by
      obtain ⟨_, supported, eq, _⟩ := active
      exact eq ▸ supported
    have yes := (complete d f a member future).mpr active
    have no := atCut a ((valid.exactRows d f a).mpr member)
    rw [yes] at no
    exact Bool.noConfusion no
  · intro safe f _
    split
    · rename_i future
      apply List.all_eq_true.mpr
      intro a present
      cases answer : exposure f.1 f.2 a with
      | false => rfl
      | true =>
        have active := (complete _ _ _ ((valid.exactRows _ _ _).mp present) future).mp answer
        obtain ⟨e, g, wide⟩ := (valid.futureWide_iff f.2).mp future
        exact (Nat.not_le_of_lt wide (safe _ _ _ active e g)).elim
    · rfl

theorem checkDemandSafe_eq_false_iff (valid : scan.Exact R)
    (complete : CompleteExposure π N D tail scan exposure) :
    checkDemandSafe scan exposure = false ↔ Nonempty (UnsafeWitness π N D tail) := by
  rw [← not_demandSafe_iff_witness tail,
    ← checkDemandSafe_eq_true_iff π N D tail scan exposure valid complete]
  cases checkDemandSafe scan exposure <;> simp

end FiniteCheck

end Minerva.Experiments.FutureEvidence.GrammarDemandGate

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGate.wideWorlds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGate.wideWorlds

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGate.gateThin_iff_disjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGate.gateThin_iff_disjoint

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGate.restrict_eq_pure_iff_rowThin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGate.restrict_eq_pure_iff_rowThin

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGate.restrict_eq_pure_iff_card_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGate.restrict_eq_pure_iff_card_one

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGate.ReceiptExposed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGate.ReceiptExposed

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGate.demandSafe_iff_receiptWidth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGate.demandSafe_iff_receiptWidth

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGate.UnsafeWitness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGate.UnsafeWitness

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGate.UnsafeWitness.not_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGate.UnsafeWitness.not_safe

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGate.UnsafeWitness.wide' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGate.UnsafeWitness.wide

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGate.not_demandSafe_iff_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGate.not_demandSafe_iff_witness

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGate.SignedPoint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGate.SignedPoint

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGate.Grammar' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGate.Grammar

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGate.SafeGate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGate.SafeGate

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGate.HitsUnsafe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGate.HitsUnsafe

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGate.mandatory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGate.mandatory

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGate.safeGate_iff_hitsUnsafe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGate.safeGate_iff_hitsUnsafe

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGate.mandatory_subset_of_safeGate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGate.mandatory_subset_of_safeGate

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGate.safeGate_omit_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGate.safeGate_omit_iff

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGate.mem_mandatory_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGate.mem_mandatory_iff

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGate.eq_mandatory_of_isLeast' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGate.eq_mandatory_of_isLeast

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGate.isLeast_mandatory_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGate.isLeast_mandatory_iff

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGate.exists_least_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGate.exists_least_iff

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGate.safeGate_of_enlargement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGate.safeGate_of_enlargement

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGate.mandatory_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGate.mandatory_mono

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGate.isLeast_of_enlargement_reflection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGate.isLeast_of_enlargement_reflection

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGate.wideWorlds_delayedPair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGate.wideWorlds_delayedPair

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGate.UnsafeWitness.obstructionProfile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGate.UnsafeWitness.obstructionProfile

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGate.UnsafeWitness.obstruction_included' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGate.UnsafeWitness.obstruction_included

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGate.UnsafeWitness.obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGate.UnsafeWitness.obstruction

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGate.UnsafeWitness.obstruction_member' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGate.UnsafeWitness.obstruction_member

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGate.UnsafeWitness.obstruction_pureTail_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGate.UnsafeWitness.obstruction_pureTail_eq

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGate.UnsafeWitness.obstruction_exposed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGate.UnsafeWitness.obstruction_exposed

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGate.UnsafeWitness.obstruction_not_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGate.UnsafeWitness.obstruction_not_safe

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGate.ExtractedObstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGate.ExtractedObstruction

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGate.SameUseExtraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGate.SameUseExtraction

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGate.hitsUnsafe_of_extraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGate.hitsUnsafe_of_extraction

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGate.isLeast_mandatory_of_extraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGate.isLeast_mandatory_of_extraction

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGate.extractionOfAdmission' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGate.extractionOfAdmission

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGate.FiniteScan' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGate.FiniteScan

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGate.FiniteScan.Exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGate.FiniteScan.Exact

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGate.FiniteScan.Exact.rowLength_eq_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGate.FiniteScan.Exact.rowLength_eq_card

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGate.FiniteScan.futureWide' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGate.FiniteScan.futureWide

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGate.FiniteScan.Exact.futureWide_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGate.FiniteScan.Exact.futureWide_iff

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGate.checkDemandSafe' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGate.checkDemandSafe

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGate.CompleteExposure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGate.CompleteExposure

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGate.checkDemandSafe_eq_true_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGate.checkDemandSafe_eq_true_iff

/-- info: 'Minerva.Experiments.FutureEvidence.GrammarDemandGate.checkDemandSafe_eq_false_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GrammarDemandGate.checkDemandSafe_eq_false_iff
