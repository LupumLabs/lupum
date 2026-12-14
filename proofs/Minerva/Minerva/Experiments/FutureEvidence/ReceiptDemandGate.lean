import Minerva.Experiments.FutureEvidence.FutureEvidenceGateSeparationExamples
import MinervaOrder.FutureEvidencePositiveNatural

/-!
# The least fixed gate for demand on pure receipt tails

A display witness selects a receipt in the native value diagram. Its demand is
tested on the tail of the whole pure return, obtained by signed movement from
the actual producer. Equality at a demanded branch compares entire profiles.
The forced gate uses tails of the two-return profile itself. Each such tail is
a concrete counterexample when its world is omitted. Conversely, persistence
carries an actual exposure to the last world where a competitor is distinct.
Backward restriction at that world supplies the pair's tail.

The order assumption for the converse is well-founded strict ascent in a
partial order. Every finite partial order satisfies it. Tail fibres and value
types need no global finiteness assumption.
-/

namespace Minerva.Experiments.FutureEvidence.ReceiptDemandGate

open CategoryTheory
open MinervaOrder.FutureEvidence
open MinervaOrder.FutureEvidence.Refinement (NegativeTail)
open GateSeparation (GateThin)

universe u

section Exposure

variable {C : Type u} [Category.{u} C] {A X : C ⥤ Type u}
variable (π : X ⟶ A) {Θ : (diagram A).Elements ⥤ Type u}

/-- A pure generator has a displayed witness and a tail at its exact receipt. -/
abbrev PureDemand (Θ : (diagram A).Elements ⥤ Type u) :=
  ∀ {c : C} (x : X.obj c), Θ.obj ⟨c, Behavior.pure (π.app c x)⟩ → Prop

private theorem returnBelow {c d : C} {R : Behavior A c} {f : c ⟶ d}
    {a : A.obj d} (ha : a ∈ R.app f) : (Behavior.pure a).Included (R.restrict f) :=
  DependentExtension.singleton_included _ _ ((DiscardChart.restrict_current R f).symm ▸ ha)

private theorem displayBelow {c d : C} (f : c ⟶ d) (x : X.obj c) :
    (Behavior.pure (π.app d (X.map f x))).Included ((Behavior.pure (π.app c x)).restrict f) := by
  rw [Behavior.restrict_pure, π.naturality_apply]
  exact .refl _

/-- Transport along the displayed pure return retains an active witness. -/
def Persistent (N : NegativeTail Θ) (D : PureDemand π Θ) : Prop :=
  ∀ {c d : C} (f : c ⟶ d) (x : X.obj c) (δ : Θ.obj ⟨c, Behavior.pure (π.app c x)⟩),
    D x δ → D (X.map f x) (N.move _ _ f (displayBelow π f x) δ)

/-- Demand at a supported occurrence is evaluated on its signed restriction. -/
def Exposed (N : NegativeTail Θ) (D : PureDemand π Θ) {c d : C} {R : Behavior A c}
    (δ : Θ.obj ⟨c, R⟩) (f : c ⟶ d) (x : X.obj d) (hx : π.app d x ∈ R.app f) : Prop :=
  D x (N.move R (Behavior.pure (π.app d x)) f (returnBelow hx) δ)

/-- Every exposed use compares to the complete return, including every future row. -/
def DemandSafe (N : NegativeTail Θ) (D : PureDemand π Θ) {c : C} {R : Behavior A c}
    (δ : Θ.obj ⟨c, R⟩) : Prop :=
  ∀ (d : C) (f : c ⟶ d) (x : X.obj d) (hx : π.app d x ∈ R.app f),
    Exposed π N D δ f x hx → R.restrict f = Behavior.pure (π.app d x)

/-- All-tail admission quantifies over every existing tail at every gate-thin profile. -/
def AllTailsSafe (N : NegativeTail Θ) (D : PureDemand π Θ) (U : Set C) : Prop :=
  ∀ (c : C) (R : Behavior A c), GateThin U R → ∀ δ : Θ.obj ⟨c, R⟩, DemandSafe π N D δ

variable {π} {N : NegativeTail Θ} {D : PureDemand π Θ}

theorem demandSafe_pure {c : C} (a : A.obj c) (δ : Θ.obj ⟨c, Behavior.pure a⟩) :
    DemandSafe π N D δ := fun _ f _ hx _ =>
  (Behavior.restrict_pure a f).trans (congrArg Behavior.pure ((Behavior.pure_app_mem a f _).mp hx).symm)

theorem demandSafe_empty {c : C} (δ : Θ.obj ⟨c, (Behavior.empty : Behavior A c)⟩) :
    DemandSafe π N D δ := fun _ _ _ hx => (Finset.notMem_empty _ hx).elim

private theorem supported_move {c d e : C} {R : Behavior A c} {f : c ⟶ d}
    {x : X.obj d} (hx : π.app d x ∈ R.app f) (g : d ⟶ e) :
    π.app e (X.map g x) ∈ R.app (f ≫ g) := by
  rw [π.naturality_apply]
  exact R.transport f g hx

/-- Persistence refers to the same pure tail reached directly from the actual producer. -/
theorem exposed_transport (persist : Persistent π N D) {c d e : C} {R : Behavior A c}
    {δ : Θ.obj ⟨c, R⟩} {f : c ⟶ d} {x : X.obj d} {hx : π.app d x ∈ R.app f}
    (active : Exposed π N D δ f x hx) (g : d ⟶ e) :
    Exposed π N D δ (f ≫ g) (X.map g x) (supported_move hx g) := by
  have moved := persist g x _ active
  change D (X.map g x) _
  rwa [N.move_comp f g (returnBelow hx) (displayBelow π g x)
    (returnBelow (supported_move hx g)) δ] at moved

/-- Moving first to a subprofile and then to a receipt gives the same exposure. -/
theorem exposed_move_iff {c d e : C} {R : Behavior A c} (δ : Θ.obj ⟨c, R⟩)
    (f : c ⟶ d) {Q : Behavior A d} (sub : Q.Included (R.restrict f))
    (g : d ⟶ e) (x : X.obj e) (hx : π.app e x ∈ Q.app g) :
    Exposed π N D (N.move R Q f sub δ) g x hx ↔
      Exposed π N D δ (f ≫ g) x (sub e g hx) := by
  unfold Exposed
  rw [N.move_comp f g sub (returnBelow hx) (returnBelow (sub e g hx)) δ]

/-- One signed move includes both world restriction and contravariant subprofile restriction. -/
theorem demandSafe_move {c d : C} {R : Behavior A c} {δ : Θ.obj ⟨c, R⟩}
    (safe : DemandSafe π N D δ) (f : c ⟶ d) {Q : Behavior A d}
    (sub : Q.Included (R.restrict f)) : DemandSafe π N D (N.move R Q f sub δ) := by
  intro e g x hx active
  have same := safe e (f ≫ g) x (sub e g hx) ((exposed_move_iff δ f sub g x hx).mp active)
  apply Behavior.Included.antisymm _ (returnBelow hx)
  rw [← same, ← Behavior.restrict_comp]
  exact sub.restrict g

/-- Ordinary union of two complete pure returns. -/
noncomputable def pairProfile {c : C} (a b : A.obj c) : Behavior A c :=
  (Behavior.pure a).union (Behavior.pure b)

theorem mem_pairProfile {c d : C} (a b : A.obj c) (f : c ⟶ d) (v : A.obj d) :
    v ∈ (pairProfile a b).app f ↔ v = A.map f a ∨ v = A.map f b := by
  rw [pairProfile, CurrentGenerated.mem_union_iff, Behavior.pure_app_mem, Behavior.pure_app_mem]

private theorem pair_left {c : C} (a b : A.obj c) :
    a ∈ (pairProfile a b).app (𝟙 c) :=
  (mem_pairProfile a b _ _).mpr (Or.inl (A.map_id_apply c a).symm)

private theorem pair_right {c : C} (a b : A.obj c) :
    b ∈ (pairProfile a b).app (𝟙 c) :=
  (mem_pairProfile a b _ _).mpr (Or.inr (A.map_id_apply c b).symm)

/-- An exposed two-return profile already fails at its own identity comparison. -/
theorem pair_not_safe_of_exposed {c : C} (x : X.obj c) (b : A.obj c)
    (different : π.app c x ≠ b) (δ : Θ.obj ⟨c, pairProfile (π.app c x) b⟩)
    (active : Exposed π N D δ (𝟙 c) x (pair_left _ b)) : ¬ DemandSafe π N D δ := by
  intro safe
  have same := safe c (𝟙 c) x (pair_left _ _) active
  rw [Behavior.restrict_id] at same
  have hb := pair_right (π.app c x) b
  rw [same, Behavior.pure_current] at hb
  exact different (Finset.mem_singleton.mp hb).symm

/-- A projection erasing a distinguishing receipt field can send the rejected pair to a return. -/
theorem active_pair_and_receipt_projection {B : C ⥤ Type u} (q : A ⟶ B) {c : C}
    (x : X.obj c) (b : A.obj c) (different : π.app c x ≠ b)
    (erased : q.app c (π.app c x) = q.app c b) (δ : Θ.obj ⟨c, pairProfile (π.app c x) b⟩)
    (active : Exposed π N D δ (𝟙 c) x (pair_left _ b)) :
    ¬ DemandSafe π N D δ ∧
      (pairProfile (π.app c x) b).map q = Behavior.pure (q.app c (π.app c x)) := by
  refine ⟨pair_not_safe_of_exposed x b different δ active, ?_⟩
  rw [pairProfile, Behavior.map_union, Behavior.map_pure, Behavior.map_pure, ← erased,
    Behavior.union_self]

private theorem pairBelow {c d : C} {R : Behavior A c} {f : c ⟶ d}
    {a b : A.obj d} (ha : a ∈ R.app f) (hb : b ∈ R.app f) :
    (pairProfile a b).Included (R.restrict f) := by
  intro e g v hv
  rcases (mem_pairProfile a b g v).mp hv with rfl | rfl
  · exact R.transport f g ha
  · exact R.transport f g hb

end Exposure

section Gate

variable {W : Type u} [PartialOrder W] {A X : W ⥤ Type u}
variable (π : X ⟶ A) {Θ : (diagram A).Elements ⥤ Type u}
variable (N : NegativeTail Θ) (D : PureDemand π Θ)

/-- The distinct receipts agree after each strict increase in their world. -/
def Fragile {c : W} (a b : A.obj c) : Prop :=
  a ≠ b ∧ ∀ (d : W) (f : c ⟶ d), c < d → A.map f a = A.map f b

/-- A forced world has an active tail living on the actual two-return profile. -/
def forcedGate : Set W :=
  { c | ∃ (x : X.obj c) (b : A.obj c), Fragile (π.app c x) b ∧
    ∃ δ : Θ.obj ⟨c, pairProfile (π.app c x) b⟩,
      Exposed π N D δ (𝟙 c) x (pair_left _ b) }

/-- The cheaper gate sees an active pure tail without testing its extension to the pair. -/
def pureGate : Set W :=
  { c | ∃ (x : X.obj c) (b : A.obj c), Fragile (π.app c x) b ∧
    ∃ δ : Θ.obj ⟨c, Behavior.pure (π.app c x)⟩, D x δ }

theorem forcedGate_subset_pureGate : forcedGate π N D ⊆ pureGate π D := by
  rintro c ⟨x, b, fragile, δ, active⟩
  exact ⟨x, b, fragile, N.move _ _ (𝟙 c) (returnBelow (pair_left _ b)) δ, active⟩

/-- Extending just the active pure tails along their fragile pairs suffices for equality. -/
theorem forcedGate_eq_pureGate_of_extension
    (extend : ∀ (c : W) (x : X.obj c) (b : A.obj c), Fragile (π.app c x) b →
      ∀ δ : Θ.obj ⟨c, Behavior.pure (π.app c x)⟩, D x δ →
        ∃ τ : Θ.obj ⟨c, pairProfile (π.app c x) b⟩,
          N.move _ _ (𝟙 c) (returnBelow (pair_left _ b)) τ = δ) :
    forcedGate π N D = pureGate π D := by
  apply Set.Subset.antisymm (forcedGate_subset_pureGate π N D)
  rintro c ⟨x, b, fragile, δ, active⟩
  obtain ⟨τ, rfl⟩ := extend c x b fragile δ active
  exact ⟨x, b, fragile, τ, active⟩

/-- Well-founded ascent selects a last still-distinct transport of this particular pair. -/
theorem exists_fragile_future [WellFoundedGT W] {c : W} (a b : A.obj c) (different : a ≠ b) :
    ∃ (d : W) (f : c ⟶ d), Fragile (A.map f a) (A.map f b) := by
  let distinct : Set W := {d | ∃ f : c ⟶ d, A.map f a ≠ A.map f b}
  have here : c ∈ distinct := ⟨𝟙 c, by simpa only [Functor.map_id_apply] using different⟩
  obtain ⟨d, ⟨f, still⟩, maximal⟩ := wellFounded_gt.has_min distinct ⟨c, here⟩
  refine ⟨d, f, still, ?_⟩
  intro e g strict
  by_contra later
  exact maximal e ⟨f ≫ g, by simpa only [Functor.map_comp_apply] using later⟩ strict

private theorem fragile_gateThin {c : W} {a b : A.obj c} (fragile : Fragile a b)
    {U : Set W} (outside : c ∉ U) : GateThin U (pairProfile a b) := by
  intro d f hd
  have collapse := fragile.2 d f (lt_of_le_of_ne (leOfHom f) (fun same => outside (same ▸ hd)))
  apply Finset.card_le_one.mpr
  intro v hv w hw
  have unique (z : A.obj d) (hz : z ∈ (pairProfile a b).app f) : z = A.map f b := by
    rcases (mem_pairProfile a b f z).mp hz with h | h
    · exact h.trans collapse
    · exact h
  exact (unique _ hv).trans (unique _ hw).symm

/-- A missed forced world admits a particular gate-thin, unsafe signed pair. -/
theorem forcedGate_subset_of_allTailsSafe {U : Set W} (safe : AllTailsSafe π N D U) :
    forcedGate π N D ⊆ U := by
  rintro c ⟨x, b, fragile, δ, active⟩
  by_contra outside
  exact pair_not_safe_of_exposed x b fragile.1 δ active (safe c _ (fragile_gateThin fragile outside) δ)

variable {π N D}

/-- Both receipts come from this producer; restricting its tail realizes the forced-pair witness. -/
private theorem forced_of_exposed_pair {c d : W} {R : Behavior A c} {δ : Θ.obj ⟨c, R⟩}
    {f : c ⟶ d} {x : X.obj d} {hx : π.app d x ∈ R.app f}
    (active : Exposed π N D δ f x hx) {b : A.obj d} (hb : b ∈ R.app f)
    (fragile : Fragile (π.app d x) b) : d ∈ forcedGate π N D := by
  let sub := pairBelow hx hb
  refine ⟨x, b, fragile, N.move _ _ f sub δ, ?_⟩
  apply (exposed_move_iff δ f sub (𝟙 d) x (pair_left _ b)).mpr
  simpa only [Category.comp_id] using active

/-- At a maximal distinction the transported display witness is still active. -/
theorem allTailsSafe_of_forcedGate_subset [WellFoundedGT W] (persist : Persistent π N D)
    {U : Set W} (contains : forcedGate π N D ⊆ U) : AllTailsSafe π N D U := by
  intro c R thin δ d f x hx active
  apply Behavior.ext_mem
  intro e g b
  rw [Behavior.pure_app_mem]
  constructor
  · intro hb
    by_contra different
    obtain ⟨t, k, fragile⟩ := exists_fragile_future (A.map g (π.app d x)) b (Ne.symm different)
    let later := f ≫ (g ≫ k)
    have shown := supported_move hx (g ≫ k)
    have other : A.map k b ∈ R.app later := by
      simpa only [later, Category.assoc] using R.transport (f ≫ g) k hb
    have exactReceipt : π.app t (X.map (g ≫ k) x) = A.map k (A.map g (π.app d x)) :=
      (π.naturality_apply (g ≫ k) x).trans (A.map_comp_apply g k _)
    rw [← exactReceipt] at fragile
    have forced := forced_of_exposed_pair (exposed_transport persist active (g ≫ k)) other fragile
    exact fragile.1 (Finset.card_le_one.mp (thin t later (contains forced)) _ shown _ other)
  · rintro rfl
    exact R.transport f g hx

/-- Theorem 4a. In particular this holds for every finite poset. -/
theorem allTailsSafe_iff_forcedGate_subset [WellFoundedGT W] (persist : Persistent π N D)
    (U : Set W) : AllTailsSafe π N D U ↔ forcedGate π N D ⊆ U :=
  ⟨forcedGate_subset_of_allTailsSafe π N D, allTailsSafe_of_forcedGate_subset persist⟩

/-- In the finite-poset chart this concrete gate is the least safe one under inclusion. -/
theorem isLeast_forcedGate [Finite W] (persist : Persistent π N D) :
    IsLeast {U : Set W | AllTailsSafe π N D U} (forcedGate π N D) :=
  ⟨allTailsSafe_of_forcedGate_subset persist (Set.Subset.refl _),
   fun _ safe => forcedGate_subset_of_allTailsSafe π N D safe⟩

end Gate

section Display

variable {C : Type u} [Category.{u} C] {A X : C ⥤ Type u} (π : X ⟶ A)

/-- Each displayed generator is active for the ordinary unit tail. -/
abbrev fullDisplay : PureDemand π (ReturnDisplay.tail A) := fun _ _ => True

theorem fullDisplay_persistent : Persistent π (ReturnDisplay.negative A) (fullDisplay π) :=
  fun _ _ _ _ => trivial

theorem demandSafe_fullDisplay_iff {c : C} (R : Behavior A c)
    (δ : (ReturnDisplay.tail A).obj ⟨c, R⟩) :
    DemandSafe π (ReturnDisplay.negative A) (fullDisplay π) δ ↔ DiscardChart.Safe π R :=
  ⟨fun safe d f x hx => safe d f x hx trivial, fun safe d f x hx _ => safe d f x hx⟩

end Display

section Structural

variable {W : Type u} [PartialOrder W] {A X : W ⥤ Type u} (π : X ⟶ A)

/-- For an unconditionally active display the least gate is purely structural. -/
theorem all_gateThin_safe_iff_fragile_subset [WellFoundedGT W] (U : Set W) :
    (∀ (c : W) (R : Behavior A c), GateThin U R → DiscardChart.Safe π R) ↔
      {c | ∃ (x : X.obj c) (b : A.obj c), Fragile (π.app c x) b} ⊆ U := by
  have criterion := allTailsSafe_iff_forcedGate_subset (fullDisplay_persistent π) U
  constructor
  · intro safe c ⟨x, b, fragile⟩
    apply criterion.mp (fun w R thin δ => (demandSafe_fullDisplay_iff π R δ).mpr (safe w R thin))
    exact ⟨x, b, fragile, PUnit.unit, trivial⟩
  · intro contains c R thin
    apply (demandSafe_fullDisplay_iff π R PUnit.unit).mp
    apply criterion.mpr _ c R thin
    rintro w ⟨x, b, fragile, _⟩
    exact contains ⟨x, b, fragile⟩

/-- The existing separation criterion on finite worlds has the same structural least gate. -/
theorem separates_iff_fragile_subset [Finite W] (U : Set W) :
    GateSeparation.Separates U π ↔ {c | ∃ (x : X.obj c) (b : A.obj c), Fragile (π.app c x) b} ⊆ U := by
  letI : FiniteFutures W := FiniteFutures.ofFinite W
  exact (GateSeparation.all_gateThin_safe_iff_separates π).symm.trans (all_gateThin_safe_iff_fragile_subset π U)

end Structural

namespace Nonextension

/-! One world, two exact receipts. A bit is attached to each supported receipt.
The bit may be on only in a singleton row. Thus the empty row has its unique
empty assignment and the pair has its all-off assignment. -/

abbrev World := Fin 1
def values : World ⥤ Type := (Functor.const World).obj Bool
def display : (Functor.const World).obj Unit ⟶ values :=
  (Functor.const World).map (↾fun _ : Unit => false)

private def toTerminal (c : World) : c ⟶ 0 := homOfLE (Fin.le_last c)
private def row (y : (diagram values).Elements) : Finset Bool := y.2.app (toTerminal y.1)

private theorem row_at {c d : World} (R : Behavior values c) (f : c ⟶ d) :
    R.app f = row ⟨c, R⟩ := by
  obtain rfl : d = (0 : World) := Subsingleton.elim _ _
  exact congrArg R.app (Subsingleton.elim f (toTerminal c))

private theorem row_world {x y : (diagram values).Elements} (f : x ⟶ y) : row y = row x := by
  change y.2.app (toTerminal y.1) = _
  rw [← f.property]
  exact row_at x.2 (f.val ≫ toTerminal y.1)

private def Flags (s : Finset Bool) := ∀ a ∈ s, {bit : Bool // bit = true → s.card ≤ 1}

private def restrictFlags {s t : Finset Bool} (sub : s ⊆ t) (δ : Flags t) : Flags s :=
  fun a ha => ⟨(δ a (sub ha)).val, fun on => (Finset.card_le_card sub).trans ((δ _ _).property on)⟩

def flags : (diagram values).Elements ⥤ Type where
  obj y := Flags (row y)
  map f := ↾(restrictFlags (row_world f).le)
  map_id _ := rfl
  map_comp _ _ := rfl

def negative : NegativeTail flags where
  restriction := {
    app p := ↾(restrictFlags (p.2.included _ (toTerminal p.1)))
    naturality _ _ _ := rfl }
  identity _ _ _ := rfl
  composition _ _ _ := rfl

def demand : PureDemand display flags := fun _ δ =>
  (δ false ((Behavior.pure_app_mem _ _ _).mpr rfl)).val = true

theorem persistent : Persistent display negative demand := fun _ _ _ active => active

theorem emptyGate_allTailsSafe : AllTailsSafe display negative demand ∅ := by
  intro c R _ δ d f x hx active
  have member : false ∈ row ⟨c, R⟩ := (row_at R f) ▸ hx
  have thin : DiscardChart.Thin R := by
    intro e g
    rw [row_at R g]
    exact (δ false member).property active
  exact GateSeparation.safe_of_separates (GateSeparation.separates_visibility display)
    (GateThin.of_thin thin) d f x hx

noncomputable abbrev displayedPair : Behavior values 0 := pairProfile (c := 0) (A := values) false true

def onPure : flags.obj ⟨0, Behavior.pure (B := values) false⟩ :=
  fun _ _ => ⟨true, fun _ => DiscardChart.thin_pure _ _ _⟩

def offPair : flags.obj ⟨0, displayedPair⟩ := fun _ _ => ⟨false, by simp⟩

private theorem fragile_here : Fragile (A := values) (c := 0) false true :=
  ⟨Bool.false_ne_true, fun d _ strict => (lt_irrefl _ ((Subsingleton.elim d 0) ▸ strict)).elim⟩

/-- The cheaper pure gate tests the sole world. Every actual signed point is already safe. -/
theorem pureGate_strictly_overtests :
    (0 : World) ∈ pureGate display demand ∧ forcedGate display negative demand = ∅ ∧
      AllTailsSafe display negative demand ∅ := by
  refine ⟨⟨(), true, fragile_here, onPure, rfl⟩, ?_, emptyGate_allTailsSafe⟩
  exact Set.Subset.antisymm (forcedGate_subset_of_allTailsSafe _ _ _ emptyGate_allTailsSafe)
    (Set.empty_subset _)

/-- The pair fibre is inhabited, but no pair tail restricts to the active singleton tail. -/
theorem active_pure_tail_without_extension :
    demand (c := 0) () onPure ∧ Nonempty (flags.obj ⟨0, displayedPair⟩) ∧
      ∀ τ : flags.obj ⟨0, displayedPair⟩,
        negative.move displayedPair (Behavior.pure false) (𝟙 0)
          (returnBelow (pair_left (A := values) false true)) τ ≠ onPure := by
  refine ⟨rfl, ⟨offPair⟩, ?_⟩
  intro τ same
  have active : Exposed display negative demand τ (𝟙 0) () (pair_left _ _) :=
    (congrArg (fun t : flags.obj ⟨0, Behavior.pure (B := values) false⟩ => demand (c := 0) () t)
      same).mpr rfl
  exact pair_not_safe_of_exposed (π := display) (N := negative) (D := demand) () true fragile_here.1 τ active
    (emptyGate_allTailsSafe 0 displayedPair (fun _ _ h => h.elim) τ)

end Nonextension

namespace LapsedDemand

/-! A future competitor appears after the only active use. Distinct values
persist to the last world, where demand has disappeared. -/

abbrev World := Fin 2
def values : World ⥤ Type := (Functor.const World).obj Bool
def display : (Functor.const World).obj Unit ⟶ values :=
  (Functor.const World).map (↾fun _ : Unit => false)

def step : (0 : World) ⟶ 1 := homOfLE (by decide)

def demand : PureDemand display (ReturnDisplay.tail values) := fun {c} _ _ => c = 0

theorem not_persistent : ¬ Persistent display (ReturnDisplay.negative values) demand := by
  intro persist
  exact (by decide : (1 : World) ≠ 0) (persist step () PUnit.unit rfl)

theorem forcedGate_empty : forcedGate display (ReturnDisplay.negative values) demand = ∅ := by
  apply Set.Subset.antisymm _ (Set.empty_subset _)
  rintro c ⟨x, b, fragile, δ, active⟩
  change c = 0 at active
  subst c
  exact (fragile.1 (fragile.2 1 step (by decide))).elim

local instance : FiniteFutures World := FiniteFutures.ofFinite _

noncomputable def lateCompetitor : Behavior values 0 :=
  (Behavior.pure false).union (Behavior.principal step true)

private theorem early_row : lateCompetitor.app (𝟙 0) = {false} := by
  ext b
  rw [lateCompetitor, CurrentGenerated.mem_union_iff, Behavior.pure_app_mem, Behavior.mem_principal]
  refine ⟨?_, fun h => Or.inl (Finset.mem_singleton.mp h)⟩
  rintro (rfl | ⟨g, _, _⟩)
  · exact Finset.mem_singleton_self _
  · exact ((by decide : ¬ (1 : World) ≤ 0) (leOfHom g)).elim

private theorem late_member : true ∈ lateCompetitor.app step :=
  (CurrentGenerated.mem_union_iff _ _ _ _).mpr
    (Or.inr ((Behavior.mem_principal _ _ _ _).mpr ⟨𝟙 1, Category.comp_id _, rfl⟩))

/-- The sole successful use currently has one receipt, but its full suffix contains two. -/
theorem singleton_first_use_unsafe :
    lateCompetitor.app (𝟙 0) = {false} ∧ GateThin (forcedGate display (ReturnDisplay.negative values)
      demand) lateCompetitor ∧
      ¬ DemandSafe display (ReturnDisplay.negative values) demand (R := lateCompetitor) PUnit.unit := by
  refine ⟨early_row, forcedGate_empty ▸ (fun _ _ h => h.elim), ?_⟩
  intro safe
  have member : display.app 0 () ∈ lateCompetitor.app (𝟙 0) := early_row ▸ Finset.mem_singleton_self _
  have same := safe 0 (𝟙 0) () member rfl
  rw [Behavior.restrict_id] at same
  have bad := late_member
  rw [same] at bad
  exact Bool.false_ne_true ((Behavior.pure_app_mem (B := values) (c := 0) false step true).mp bad).symm

end LapsedDemand

namespace IssuingIdentity

/-! The payload is identical and both receipts carry their live Boolean issuer. -/

abbrev World := Fin 1
def receipts : World ⥤ Type := (Functor.const World).obj (Unit × Bool)
def display : (Functor.const World).obj Unit ⟶ receipts :=
  (Functor.const World).map (↾fun _ : Unit => ((), false))
def payload : receipts ⟶ (Functor.const World).obj Unit :=
  (Functor.const World).map (↾Prod.fst)

noncomputable def distinctIssuers : Behavior receipts 0 :=
  pairProfile (A := receipts) ((), false) ((), true)

/-- Projection to the common payload passes a pure-return test that full receipt equality rejects. -/
theorem equal_payload_distinct_receipts :
    ¬ DemandSafe display (ReturnDisplay.negative receipts) (fullDisplay display)
        (R := distinctIssuers) PUnit.unit ∧ distinctIssuers.map payload = Behavior.pure () :=
  active_pair_and_receipt_projection (π := display) (N := ReturnDisplay.negative receipts)
    (D := fullDisplay display) payload (c := 0) () ((), true)
    (fun same => Bool.false_ne_true (congrArg Prod.snd same)) rfl PUnit.unit trivial

end IssuingIdentity

namespace Kernel

open GateSeparation.Examples

/-- In the three-receipt one-world model the dormant source pair and every primitive
kernel return satisfy signed demand at every tail. Their ordinary Kleisli image fails it. -/
theorem safe_outputs_unsafe_bind :
    (∀ δ, DemandSafe terminalDisplay (ReturnDisplay.negative terminalValues)
      (fullDisplay terminalDisplay) (R := terminalProducer) δ) ∧
    (∀ c a δ, DemandSafe terminalDisplay (ReturnDisplay.negative terminalValues)
      (fullDisplay terminalDisplay) (R := terminalKernel.app c a) δ) ∧
    ¬ DemandSafe terminalDisplay (ReturnDisplay.negative terminalValues) (fullDisplay terminalDisplay)
      (R := (Safety.kleisli terminalKernel).app terminal terminalProducer) PUnit.unit := by
  obtain ⟨producer, outputs, bad⟩ := safety_not_bind_closed
  exact ⟨fun δ => (demandSafe_fullDisplay_iff _ _ δ).mpr producer,
    fun c a δ => (demandSafe_fullDisplay_iff _ _ δ).mpr (outputs c a),
    fun safe => bad ((demandSafe_fullDisplay_iff _ _ _).mp safe)⟩

/-- A first effect emits the dormant pair at each input; the second effect exposes one member. -/
noncomputable def issueDormantPair : terminalValues ⟶ diagram terminalValues where
  app c := ↾fun _ => pairProfile (A := terminalValues) (c := c) Early.left Early.right
  naturality c d f := by
    apply ConcreteCategory.hom_ext
    intro _
    change pairProfile (A := terminalValues) (c := d) Early.left Early.right =
      (pairProfile (A := terminalValues) (c := c) Early.left Early.right).restrict f
    rw [pairProfile, pairProfile, Behavior.restrict_union, Behavior.restrict_pure, Behavior.restrict_pure]
    rfl

/-- Both genuine natural kernels have safe primitive outputs. Their composite fails on a return. -/
theorem safe_kernels_unsafe_composite :
    (∀ c a δ, DemandSafe terminalDisplay (ReturnDisplay.negative terminalValues)
      (fullDisplay terminalDisplay) (R := issueDormantPair.app c a) δ) ∧
    (∀ c a δ, DemandSafe terminalDisplay (ReturnDisplay.negative terminalValues)
      (fullDisplay terminalDisplay) (R := terminalKernel.app c a) δ) ∧
    ¬ DemandSafe terminalDisplay (ReturnDisplay.negative terminalValues) (fullDisplay terminalDisplay)
      (R := (issueDormantPair ≫ Safety.kleisli terminalKernel).app terminal Early.shown) PUnit.unit := by
  obtain ⟨producer, outputs, bad⟩ := safe_outputs_unsafe_bind
  refine ⟨?_, outputs, bad⟩
  intro c _ δ
  obtain rfl : c = terminal := Subsingleton.elim _ _
  exact producer δ

end Kernel

end Minerva.Experiments.FutureEvidence.ReceiptDemandGate

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.PureDemand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.PureDemand

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.Persistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.Persistent

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.Exposed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.Exposed

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.DemandSafe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.DemandSafe

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.AllTailsSafe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.AllTailsSafe

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.demandSafe_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.demandSafe_pure

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.demandSafe_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.demandSafe_empty

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.exposed_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.exposed_transport

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.exposed_move_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.exposed_move_iff

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.demandSafe_move' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.demandSafe_move

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.pairProfile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.pairProfile

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.mem_pairProfile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.mem_pairProfile

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.pair_not_safe_of_exposed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.pair_not_safe_of_exposed

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.active_pair_and_receipt_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.active_pair_and_receipt_projection

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.Fragile' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.Fragile

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.forcedGate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.forcedGate

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.pureGate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.pureGate

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.forcedGate_subset_pureGate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.forcedGate_subset_pureGate

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.forcedGate_eq_pureGate_of_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.forcedGate_eq_pureGate_of_extension

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.exists_fragile_future' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.exists_fragile_future

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.forcedGate_subset_of_allTailsSafe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.forcedGate_subset_of_allTailsSafe

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.allTailsSafe_of_forcedGate_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.allTailsSafe_of_forcedGate_subset

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.allTailsSafe_iff_forcedGate_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.allTailsSafe_iff_forcedGate_subset

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.isLeast_forcedGate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.isLeast_forcedGate

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.fullDisplay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.fullDisplay

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.fullDisplay_persistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.fullDisplay_persistent

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.demandSafe_fullDisplay_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.demandSafe_fullDisplay_iff

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.all_gateThin_safe_iff_fragile_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.all_gateThin_safe_iff_fragile_subset

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.separates_iff_fragile_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.separates_iff_fragile_subset

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.Nonextension.World' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.Nonextension.World

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.Nonextension.values' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.Nonextension.values

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.Nonextension.display' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.Nonextension.display

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.Nonextension.flags' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.Nonextension.flags

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.Nonextension.negative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.Nonextension.negative

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.Nonextension.demand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.Nonextension.demand

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.Nonextension.persistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.Nonextension.persistent

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.Nonextension.emptyGate_allTailsSafe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.Nonextension.emptyGate_allTailsSafe

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.Nonextension.displayedPair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.Nonextension.displayedPair

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.Nonextension.onPure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.Nonextension.onPure

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.Nonextension.offPair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.Nonextension.offPair

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.Nonextension.pureGate_strictly_overtests' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.Nonextension.pureGate_strictly_overtests

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.Nonextension.active_pure_tail_without_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.Nonextension.active_pure_tail_without_extension

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.LapsedDemand.World' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.LapsedDemand.World

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.LapsedDemand.values' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.LapsedDemand.values

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.LapsedDemand.display' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.LapsedDemand.display

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.LapsedDemand.step' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.LapsedDemand.step

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.LapsedDemand.demand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.LapsedDemand.demand

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.LapsedDemand.not_persistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.LapsedDemand.not_persistent

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.LapsedDemand.forcedGate_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.LapsedDemand.forcedGate_empty

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.LapsedDemand.lateCompetitor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.LapsedDemand.lateCompetitor

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.LapsedDemand.singleton_first_use_unsafe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.LapsedDemand.singleton_first_use_unsafe

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.IssuingIdentity.World' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.IssuingIdentity.World

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.IssuingIdentity.receipts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.IssuingIdentity.receipts

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.IssuingIdentity.display' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.IssuingIdentity.display

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.IssuingIdentity.payload' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.IssuingIdentity.payload

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.IssuingIdentity.distinctIssuers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.IssuingIdentity.distinctIssuers

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.IssuingIdentity.equal_payload_distinct_receipts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.IssuingIdentity.equal_payload_distinct_receipts

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.Kernel.safe_outputs_unsafe_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.Kernel.safe_outputs_unsafe_bind

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.Kernel.issueDormantPair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.Kernel.issueDormantPair

/-- info: 'Minerva.Experiments.FutureEvidence.ReceiptDemandGate.Kernel.safe_kernels_unsafe_composite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ReceiptDemandGate.Kernel.safe_kernels_unsafe_composite
