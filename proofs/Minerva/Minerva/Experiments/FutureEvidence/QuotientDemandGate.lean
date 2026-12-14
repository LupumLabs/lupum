import Minerva.Experiments.FutureEvidence.RetiredDemandGate
import MinervaOrder.ResidualReindexing

/-!
# Quotients and least gates for retiring receipt demand

Forward and backward frame conditions govern different inclusions. Actual
tails require comparisons at the delayed two-seed profile, retaining the
earlier use world. Unit tails and literally pulled-back demand satisfy both
comparisons. Two receipts on a principal downset test the necessity of the
frame conditions even when the target endpoint has strict futures. Strict
ascent chains need only be well-founded in the source for the uniform frame
classification. The safety equivalence separately invokes this hypothesis on
both models to identify the concrete sets with their least safe gates.
-/

namespace Minerva.Experiments.FutureEvidence.QuotientDemandGate

open CategoryTheory
open MinervaOrder.FutureEvidence
open MinervaOrder.FutureEvidence.Refinement (NegativeTail)
open MinervaOrder.ResidualReindexing (UpLift)
open ReceiptDemandGate RetiredDemandGate

universe u

variable {S Q : Type u} [PartialOrder S] [PartialOrder Q]
variable (f : S →o Q) {A X : Q ⥤ Type u}

/-- No strict successor of this representative stays in its fibre. -/
def FibreMax (s : S) : Prop := ∀ (t : S), s < t → f s ≠ f t

/-- Every target predecessor lifts below each specified maximal representative. -/
def BackAtMax : Prop :=
  ∀ (s : S), FibreMax f s → ∀ q ≤ f s, ∃ d : S, d ≤ s ∧ f d = q

/-- Both ends of a target arrow lift together to some ordered source pair. -/
def ArrowSurj : Prop :=
  ∀ (q t : Q), q ≤ t → ∃ d s : S, d ≤ s ∧ f d = q ∧ f s = t

private theorem map_injective_same_world (A : Q ⥤ Type u) {q r : Q} (same : q = r)
    (g : q ⟶ r) : Function.Injective (A.map g) := by
  subst r
  rw [Subsingleton.elim g (𝟙 q)]
  intro a b equal
  simpa only [Functor.map_id_apply] using equal

theorem fibreMax_of_fragile {s : S} {a b : A.obj (f s)}
    (source : Fragile (A := f.toFunctor ⋙ A) (c := s) a b) : FibreMax f s := by
  intro t strict same
  exact source.1 (map_injective_same_world A same (f.toFunctor.map (homOfLE strict.le))
    (source.2 t (homOfLE strict.le) strict))

theorem fragile_of_fibreMax {s : S} (maximal : FibreMax f s) {a b : A.obj (f s)}
    (target : Fragile (A := A) a b) : Fragile (A := f.toFunctor ⋙ A) (c := s) a b := by
  refine ⟨target.1, ?_⟩
  intro t g strict
  exact target.2 (f t) (f.toFunctor.map g) (lt_of_le_of_ne (f.monotone strict.le) (maximal t strict))

theorem fragile_pullback_iff (back : UpLift f) (s : S) (a b : A.obj (f s)) :
    Fragile (A := f.toFunctor ⋙ A) (c := s) a b ↔ Fragile (A := A) a b ∧ FibreMax f s := by
  constructor
  · intro source
    refine ⟨⟨source.1, ?_⟩, fibreMax_of_fragile f source⟩
    intro q g strict
    obtain ⟨t, st, rfl⟩ := back (leOfHom g)
    have forward : s < t := lt_of_le_of_ne st (fun h => strict.ne (congrArg f h))
    have merged := source.2 t (homOfLE st) forward
    change A.map (f.toFunctor.map (homOfLE st)) a = A.map (f.toFunctor.map (homOfLE st)) b at merged
    rwa [Subsingleton.elim (f.toFunctor.map (homOfLE st)) g] at merged
  · rintro ⟨target, maximal⟩
    exact fragile_of_fibreMax f maximal target

theorem exists_fibreMax_above [WellFoundedGT S] (s : S) :
    ∃ t : S, s ≤ t ∧ f t = f s ∧ FibreMax f t := by
  let fibre : Set S := {t | s ≤ t ∧ f t = f s}
  obtain ⟨t, ⟨st, same⟩, maximal⟩ := wellFounded_gt.has_min fibre ⟨s, le_rfl, rfl⟩
  exact ⟨t, st, same, fun z strict eq => maximal z ⟨st.trans strict.le, eq.symm.trans same⟩ strict⟩

theorem arrowSurj_of_upLift (onto : Function.Surjective f) (back : UpLift f) : ArrowSurj f := by
  intro q t qt
  obtain ⟨d, rfl⟩ := onto q
  obtain ⟨s, ds, hit⟩ := back qt
  exact ⟨d, s, ds, rfl, hit⟩

private theorem arrowSurj_with_max [WellFoundedGT S] (arrows : ArrowSurj f) {q t : Q} (qt : q ≤ t) :
    ∃ d s : S, d ≤ s ∧ f d = q ∧ f s = t ∧ FibreMax f s := by
  obtain ⟨d, s, ds, hq, ht⟩ := arrows q t qt
  obtain ⟨v, sv, same, maximal⟩ := exists_fibreMax_above f s
  exact ⟨d, v, ds.trans sv, hq, same.trans ht, maximal⟩

theorem fibreMax_comp_iff {T : Type u} [PartialOrder T] (g : Q →o T) (back : UpLift f) (s : S) :
    FibreMax (g.comp f) s ↔ FibreMax f s ∧ FibreMax g (f s) := by
  constructor
  · intro maximal
    refine ⟨fun t strict same => maximal t strict (congrArg g same), ?_⟩
    intro q strict same
    obtain ⟨t, st, rfl⟩ := back strict.le
    exact maximal t (lt_of_le_of_ne st (fun eq => strict.ne (congrArg f eq))) same
  · rintro ⟨inner, outer⟩ t strict
    exact outer (f t) (lt_of_le_of_ne (f.monotone strict.le) (inner t strict))

theorem backAtMax_comp {T : Type u} [PartialOrder T] (g : Q →o T) (back : UpLift f)
    (inner : BackAtMax f) (outer : BackAtMax g) : BackAtMax (g.comp f) := by
  intro s maximal t below
  obtain ⟨fs, gs⟩ := (fibreMax_comp_iff f g back s).mp maximal
  obtain ⟨q, qs, same⟩ := outer (f s) gs t below
  obtain ⟨d, ds, hit⟩ := inner s fs q qs
  exact ⟨d, ds, (congrArg g hit).trans same⟩

abbrev pullDisplay (π : X ⟶ A) : f.toFunctor ⋙ X ⟶ f.toFunctor ⋙ A := Functor.whiskerLeft f.toFunctor π

/-- Pulling back the target birth can add challengers on other branches or earlier in a fibre. -/
theorem delayedPair_included_precompose {d s : S} (k : d ⟶ s) (a : A.obj (f d)) (b : A.obj (f s)) :
    (delayedPair (A := f.toFunctor ⋙ A) k a b).Included
      ((delayedPair (f.toFunctor.map k) a b).precompose f.toFunctor) := by
  intro z g v hv
  change v ∈ (delayedPair (f.toFunctor.map k) a b).app (f.toFunctor.map g)
  apply (mem_delayedPair (A := A) (f.toFunctor.map k) a b (f.toFunctor.map g) v).mpr
  have source := (mem_delayedPair (A := f.toFunctor ⋙ A) k a b g v).mp hv
  exact source.elim Or.inl (fun ⟨h, eq⟩ => Or.inr ⟨f.toFunctor.map h, eq⟩)

/-- A fragile birth at a fibre-maximal representative pulls back exactly when that
representative is the only member of its fibre visible from the earlier use. -/
theorem delayedPair_eq_precompose_iff {d s : S} (k : d ⟶ s) (a : A.obj (f d)) (b : A.obj (f s))
    (maximal : FibreMax f s) (fragile : Fragile (A := A) (A.map (f.toFunctor.map k) a) b) :
    delayedPair (A := f.toFunctor ⋙ A) k a b = (delayedPair (f.toFunctor.map k) a b).precompose f.toFunctor ↔
      ∀ z : S, d ≤ z → f z = f s → z = s := by
  constructor
  · intro profiles z dz same
    by_contra different
    let g : d ⟶ z := homOfLE dz
    let j : f s ⟶ f z := homOfLE same.ge
    have born : A.map j b ∈ (delayedPair (A := f.toFunctor ⋙ A) k a b).app g := by
      rw [profiles]
      change A.map j b ∈ (delayedPair (f.toFunctor.map k) a b).app (f.toFunctor.map g)
      exact (mem_delayedPair _ _ _ _ _).mpr (Or.inr ⟨j, rfl⟩)
    rcases (mem_delayedPair _ _ _ _ _).mp born with owner | ⟨h, _⟩
    · have eq : A.map j b = A.map j (A.map (f.toFunctor.map k) a) :=
        owner.trans (A.map_comp_apply (f.toFunctor.map k) j a)
      exact fragile.1 (map_injective_same_world A same.symm j eq.symm)
    · exact maximal z (lt_of_le_of_ne (leOfHom h) (Ne.symm different)) same.symm
  · intro unique
    apply Behavior.ext_mem
    intro z g v
    refine ⟨fun hv => delayedPair_included_precompose f k a b z g hv, ?_⟩
    intro hv
    change v ∈ (delayedPair (f.toFunctor.map k) a b).app (f.toFunctor.map g) at hv
    apply (mem_delayedPair (A := f.toFunctor ⋙ A) k a b g v).mpr
    rcases (mem_delayedPair (A := A) (f.toFunctor.map k) a b (f.toFunctor.map g) v).mp hv with owner | ⟨h, rfl⟩
    · exact Or.inl owner
    · by_cases same : f z = f s
      · obtain rfl : z = s := unique z (leOfHom g) same
        exact Or.inr ⟨𝟙 _, congrArg (fun l => A.map l b) (Subsingleton.elim _ _)⟩
      · exact Or.inl ((fragile.2 (f z) h (lt_of_le_of_ne (leOfHom h) (Ne.symm same))).symm.trans
          (A.map_comp_apply (f.toFunctor.map k) h a).symm)

section DelayedActivation

variable {W : Type u} [PartialOrder W] {B Y : W ⥤ Type u}
variable (ρ : Y ⟶ B) {Θ : (diagram B).Elements ⥤ Type u} (N : NegativeTail Θ) (D : PureDemand ρ Θ)

/-- Activation is tested at the earlier use with a tail of the delayed pair itself. -/
def DelayedActive {d t : W} (k : d ⟶ t) (x : Y.obj d) (b : B.obj t) : Prop :=
  ∃ δ : Θ.obj ⟨d, delayedPair k (ρ.app d x) b⟩, Exposed ρ N D δ (𝟙 d) x
    ((mem_delayedPair _ _ _ _ _).mpr (Or.inl (B.map_id_apply d _).symm))

theorem mem_delayedGate_iff (t : W) :
    t ∈ delayedForcedGate ρ N D ↔ ∃ (d : W) (k : d ⟶ t) (x : Y.obj d) (b : B.obj t),
      Fragile (B.map k (ρ.app d x)) b ∧ DelayedActive ρ N D k x b := Iff.rfl

/-- Restrict the actual delayed tail to the issuing receipt at its original use. -/
noncomputable def delayedPureRestriction {d t : W} (k : d ⟶ t) (x : Y.obj d) (b : B.obj t)
    (δ : Θ.obj ⟨d, delayedPair k (ρ.app d x) b⟩) : Θ.obj ⟨d, Behavior.pure (ρ.app d x)⟩ :=
  N.move _ _ (𝟙 d) (by
    rw [Behavior.restrict_id]
    intro e g v hv
    exact (mem_delayedPair k _ b g v).mpr (Or.inl ((Behavior.pure_app_mem _ g v).mp hv))) δ

/-- These pure observations extend to the delayed birth of this particular challenger. -/
def attainablePure {d t : W} (k : d ⟶ t) (x : Y.obj d) (b : B.obj t) :
    Set (Θ.obj ⟨d, Behavior.pure (ρ.app d x)⟩) :=
  Set.range (delayedPureRestriction ρ N k x b)

theorem delayedActive_iff_attainable {d t : W} (k : d ⟶ t) (x : Y.obj d) (b : B.obj t) :
    DelayedActive ρ N D k x b ↔ ∃ u ∈ attainablePure ρ N k x b, D x u :=
  ⟨fun ⟨δ, on⟩ => ⟨_, ⟨δ, rfl⟩, on⟩, fun ⟨_, ⟨δ, rfl⟩, on⟩ => ⟨δ, on⟩⟩

end DelayedActivation

section Signed

variable (π : X ⟶ A) {ΘQ : (diagram A).Elements ⥤ Type u}
  {ΘS : (diagram (f.toFunctor ⋙ A)).Elements ⥤ Type u}
variable (NQ : NegativeTail ΘQ) (DQ : PureDemand π ΘQ)
  (NS : NegativeTail ΘS) (DS : PureDemand (pullDisplay f π) ΘS)

/-- Projection compares actual activation at corresponding earlier uses. -/
def ProjectsActivation : Prop :=
  ∀ (d s : S) (k : d ⟶ s) (x : X.obj (f d)) (b : A.obj (f s)),
    Fragile (A := f.toFunctor ⋙ A) (c := s) ((f.toFunctor ⋙ A).map k (π.app (f d) x)) b →
    DelayedActive (pullDisplay f π) NS DS k x b → DelayedActive π NQ DQ (f.toFunctor.map k) x b

/-- Only a maximal endpoint and a target-fragile pair need lift activation on this arrow. -/
def LiftsActivation : Prop :=
  ∀ (d s : S) (k : d ⟶ s) (x : X.obj (f d)) (b : A.obj (f s)), FibreMax f s →
    Fragile (A := A) (A.map (f.toFunctor.map k) (π.app (f d) x)) b →
    DelayedActive π NQ DQ (f.toFunctor.map k) x b → DelayedActive (pullDisplay f π) NS DS k x b

section Candidate

variable {d s : S} (k : d ⟶ s) (x : X.obj (f d)) (b : A.obj (f s))
variable (pureMap : ΘQ.obj ⟨f d, Behavior.pure (π.app (f d) x)⟩ →
  ΘS.obj ⟨d, Behavior.pure ((pullDisplay f π).app d x)⟩)

/-- Exact image of attainable pure restrictions suffices for both directions of
activation. The demand law is tested only on attainable target pure tails. -/
theorem delayedActive_iff_of_attainable_image
    (same : attainablePure (pullDisplay f π) NS k x b =
      pureMap '' attainablePure π NQ (f.toFunctor.map k) x b)
    (demand : ∀ u ∈ attainablePure π NQ (f.toFunctor.map k) x b, DQ x u ↔ DS x (pureMap u)) :
    DelayedActive π NQ DQ (f.toFunctor.map k) x b ↔ DelayedActive (pullDisplay f π) NS DS k x b := by
  rw [delayedActive_iff_attainable, delayedActive_iff_attainable, same]
  constructor
  · rintro ⟨u, hu, on⟩
    exact ⟨pureMap u, ⟨u, hu, rfl⟩, (demand u hu).mp on⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, on⟩
    exact ⟨u, hu, (demand u hu).mpr on⟩

/-- A tail map into the pulled target profile restricts to the actual source birth. -/
noncomputable def restrictPulledDelayedTail
    (pull : ΘQ.obj ⟨f d, delayedPair (f.toFunctor.map k) (π.app (f d) x) b⟩ →
      ΘS.obj ⟨d, (delayedPair (f.toFunctor.map k) (π.app (f d) x) b).precompose f.toFunctor⟩)
    (δ : ΘQ.obj ⟨f d, delayedPair (f.toFunctor.map k) (π.app (f d) x) b⟩) :
    ΘS.obj ⟨d, delayedPair k ((pullDisplay f π).app d x) b⟩ :=
  NS.move _ _ (𝟙 d) (by
    rw [Behavior.restrict_id]
    exact delayedPair_included_precompose f k (π.app _ x) b) (pull δ)

variable (tailMap : ΘQ.obj ⟨f d, delayedPair (f.toFunctor.map k) (π.app (f d) x) b⟩ →
  ΘS.obj ⟨d, delayedPair k ((pullDisplay f π).app d x) b⟩)
variable (square : ∀ δ, delayedPureRestriction (pullDisplay f π) NS k x b (tailMap δ) =
  pureMap (delayedPureRestriction π NQ (f.toFunctor.map k) x b δ))

include square in
theorem attainable_image_subset_of_square :
    pureMap '' attainablePure π NQ (f.toFunctor.map k) x b ⊆ attainablePure (pullDisplay f π) NS k x b := by
  rintro _ ⟨_, ⟨δ, rfl⟩, rfl⟩
  exact ⟨tailMap δ, square δ⟩

include square in
theorem attainable_exact_of_surjective_square (onto : Function.Surjective tailMap) :
    attainablePure (pullDisplay f π) NS k x b = pureMap '' attainablePure π NQ (f.toFunctor.map k) x b := by
  refine Set.Subset.antisymm ?_ (attainable_image_subset_of_square f π NQ NS k x b pureMap tailMap square)
  rintro _ ⟨δ, rfl⟩
  obtain ⟨τ, rfl⟩ := onto δ
  exact ⟨_, ⟨τ, rfl⟩, (square τ).symm⟩

end Candidate

variable {f π NQ DQ NS DS}

theorem delayedGate_subset_preimage (back : UpLift f) (projects : ProjectsActivation f π NQ DQ NS DS) :
    delayedForcedGate (pullDisplay f π) NS DS ⊆ (f ⁻¹' delayedForcedGate π NQ DQ) ∩ {s | FibreMax f s} := by
  rintro s ⟨d, k, x, b, fragile, active⟩
  obtain ⟨target, maximal⟩ := (fragile_pullback_iff f back s _ _).mp fragile
  exact ⟨⟨f d, f.toFunctor.map k, x, b, target, projects d s k x b fragile active⟩, maximal⟩

private theorem force_lifted_arrow (lifts : LiftsActivation f π NQ DQ NS DS) {d s : S}
    (k : d ⟶ s) (maximal : FibreMax f s) (x : X.obj (f d)) (b : A.obj (f s))
    (fragile : Fragile (A := A) (A.map (f.toFunctor.map k) (π.app (f d) x)) b)
    (active : DelayedActive π NQ DQ (f.toFunctor.map k) x b) :
    s ∈ delayedForcedGate (pullDisplay f π) NS DS :=
  ⟨d, k, x, b, fragile_of_fibreMax f maximal fragile, lifts d s k x b maximal fragile active⟩

theorem filtered_preimage_subset_delayedGate (past : BackAtMax f) (lifts : LiftsActivation f π NQ DQ NS DS) :
    (f ⁻¹' delayedForcedGate π NQ DQ) ∩ {s | FibreMax f s} ⊆ delayedForcedGate (pullDisplay f π) NS DS := by
  rintro s ⟨⟨q, k, x, b, fragile, active⟩, maximal⟩
  obtain ⟨d, ds, rfl⟩ := past s maximal q (leOfHom k)
  exact force_lifted_arrow lifts (homOfLE ds) maximal x b fragile active

theorem delayedGate_subset_image [WellFoundedGT S] (arrows : ArrowSurj f) (lifts : LiftsActivation f π NQ DQ NS DS) :
    delayedForcedGate π NQ DQ ⊆ f '' delayedForcedGate (pullDisplay f π) NS DS := by
  rintro t ⟨q, k, x, b, fragile, active⟩
  obtain ⟨d, s, ds, rfl, rfl, maximal⟩ := arrowSurj_with_max f arrows (leOfHom k)
  exact ⟨s, force_lifted_arrow lifts (homOfLE ds) maximal x b fragile active, rfl⟩

end Signed

section Safety

variable {AS XS : S ⥤ Type u} {ΘS : (diagram AS).Elements ⥤ Type u} {ΘQ : (diagram A).Elements ⥤ Type u}
variable (πS : XS ⟶ AS) (NS : NegativeTail ΘS) (DS : PureDemand πS ΘS)
variable (πQ : X ⟶ A) (NQ : NegativeTail ΘQ) (DQ : PureDemand πQ ΘQ)

/-- Every inverse-image test set reflects and preserves all-tail safety precisely
when the image of the source least gate is the target least gate. -/
theorem allTailsSafe_preimage_iff_image_eq [WellFoundedGT S] [WellFoundedGT Q] :
    (∀ U : Set Q, AllTailsSafe πS NS DS (f ⁻¹' U) ↔ AllTailsSafe πQ NQ DQ U) ↔
      f '' delayedForcedGate πS NS DS = delayedForcedGate πQ NQ DQ := by
  simp only [allTailsSafe_iff_delayedForcedGate_subset, ← Set.image_subset_iff]
  exact ⟨fun h => Set.Subset.antisymm ((h _).mpr (Set.Subset.refl _)) ((h _).mp (Set.Subset.refl _)),
    fun h U => by rw [h]⟩

end Safety

section Unit

variable {W : Type u} [PartialOrder W] {B Y : W ⥤ Type u}

abbrev Use (Y : W ⥤ Type u) := ∀ w : W, Y.obj w → Prop

abbrev unitDemand (ρ : Y ⟶ B) (use : Use Y) : PureDemand ρ (ReturnDisplay.tail B) :=
  fun {w} x _ => use w x

abbrev unitGate (ρ : Y ⟶ B) (use : Use Y) : Set W := delayedForcedGate ρ (ReturnDisplay.negative B) (unitDemand ρ use)

theorem mem_unitGate_iff (ρ : Y ⟶ B) (use : Use Y) (t : W) :
    t ∈ unitGate ρ use ↔ ∃ (d : W) (k : d ⟶ t) (x : Y.obj d) (b : B.obj t),
      Fragile (B.map k (ρ.app d x)) b ∧ use d x :=
  ⟨fun ⟨d, k, x, b, fragile, _, on⟩ => ⟨d, k, x, b, fragile, on⟩,
    fun ⟨d, k, x, b, fragile, on⟩ => ⟨d, k, x, b, fragile, PUnit.unit, on⟩⟩

abbrev pullUse (use : Use X) : Use (f.toFunctor ⋙ X) := fun s x => use (f s) x

abbrev sourceGate (π : X ⟶ A) (use : Use X) : Set S := unitGate (pullDisplay f π) (pullUse f use)

/-- Exact returned receipts admitting a distinct challenger with the same strict-future transports. -/
def fragileReceipts (B : W ⥤ Type u) (t : W) : Set (B.obj t) := {a | ∃ b, Fragile (A := B) a b}

/-- An arrival retains an actual earlier supported use and receipt transport. -/
def activeArrivals (ρ : Y ⟶ B) (use : Use Y) (t : W) : Set (B.obj t) :=
  {a | ∃ (d : W) (k : d ⟶ t) (x : Y.obj d), use d x ∧ B.map k (ρ.app d x) = a}

theorem unitGate_iff_active_arrival (ρ : Y ⟶ B) (use : Use Y) (t : W) :
    t ∈ unitGate ρ use ↔ (fragileReceipts B t ∩ activeArrivals ρ use t).Nonempty := by
  rw [mem_unitGate_iff]
  exact ⟨fun ⟨d, k, x, b, fragile, on⟩ => ⟨B.map k (ρ.app d x), ⟨b, fragile⟩, d, k, x, on, rfl⟩,
    fun ⟨_, ⟨b, fragile⟩, d, k, x, on, same⟩ => ⟨d, k, x, b, same.symm ▸ fragile, on⟩⟩

/-- On this representative only arrivals from its actual predecessors are available. -/
theorem sourceGate_iff_active_arrival (forward : UpLift f) (π : X ⟶ A) (use : Use X) (s : S) :
    s ∈ sourceGate f π use ↔ FibreMax f s ∧
      (fragileReceipts A (f s) ∩ activeArrivals (pullDisplay f π) (pullUse f use) s).Nonempty := by
  rw [sourceGate, unitGate_iff_active_arrival]
  constructor
  · rintro ⟨a, ⟨b, fragile⟩, arrival⟩
    obtain ⟨target, maximal⟩ := (fragile_pullback_iff f forward s a b).mp fragile
    exact ⟨maximal, a, ⟨b, target⟩, arrival⟩
  · rintro ⟨maximal, a, ⟨b, target⟩, arrival⟩
    exact ⟨a, ⟨b, fragile_of_fibreMax f maximal target⟩, arrival⟩

theorem unit_projects (π : X ⟶ A) (use : Use X) :
    ProjectsActivation f π (ReturnDisplay.negative A) (unitDemand π use)
      (ReturnDisplay.negative (f.toFunctor ⋙ A)) (unitDemand (pullDisplay f π) (pullUse f use)) :=
  fun _ _ _ _ _ _ ⟨_, on⟩ => ⟨PUnit.unit, on⟩

theorem unit_lifts (π : X ⟶ A) (use : Use X) :
    LiftsActivation f π (ReturnDisplay.negative A) (unitDemand π use)
      (ReturnDisplay.negative (f.toFunctor ⋙ A)) (unitDemand (pullDisplay f π) (pullUse f use)) :=
  fun _ _ _ _ _ _ _ ⟨_, on⟩ => ⟨PUnit.unit, on⟩

/-- Each assertion quantifies over every finite target receipt and display fibre and every demand. -/
def Uniform (test : Set S → Set Q → Prop) : Prop :=
  ∀ (A X : Q ⥤ Type u), (∀ q, Finite (A.obj q)) → (∀ q, Finite (X.obj q)) →
    ∀ (π : X ⟶ A) (use : Use X), test (sourceGate f π use) (unitGate π use)

abbrev PointUpper := Uniform f (fun F G => F ⊆ (f ⁻¹' G) ∩ {s | FibreMax f s})
abbrev PointLower := Uniform f (fun F G => (f ⁻¹' G) ∩ {s | FibreMax f s} ⊆ F)
abbrev PointExact := Uniform f (fun F G => F = (f ⁻¹' G) ∩ {s | FibreMax f s})
abbrev ImageUpper := Uniform f (fun F G => f '' F ⊆ G)
abbrev ImageLower := Uniform f (fun F G => G ⊆ f '' F)
abbrev ImageExact := Uniform f (fun F G => f '' F = G)

theorem pointUpper_of_upLift (back : UpLift f) : PointUpper f :=
  fun _ _ _ _ π use => delayedGate_subset_preimage back (unit_projects f π use)

theorem pointLower_of_backAtMax (past : BackAtMax f) : PointLower f :=
  fun _ _ _ _ π use => filtered_preimage_subset_delayedGate past (unit_lifts f π use)

theorem imageLower_of_arrowSurj [WellFoundedGT S] (arrows : ArrowSurj f) : ImageLower f :=
  fun _ _ _ _ π use => delayedGate_subset_image arrows (unit_lifts f π use)

theorem imageUpper_of_pointUpper (upper : PointUpper f) : ImageUpper f := by
  rintro A X hA hX π use q ⟨s, hs, rfl⟩
  exact (upper A X hA hX π use hs).1

/-- Two independent receipts below the cap merge on leaving its principal downset. -/
def downValues (cap : Q) : Q ⥤ Type u where
  obj q := PLift (q ≤ cap) → ULift.{u} Bool
  map g := ↾fun a h => a ⟨(leOfHom g).trans h.down⟩
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev probeWitness (Q : Type u) [PartialOrder Q] : Q ⥤ Type u := (Functor.const Q).obj PUnit.{u+1}

def probeDisplay (cap : Q) : probeWitness Q ⟶ downValues cap where
  app _ := ↾fun _ _ => ⟨false⟩
  naturality _ _ _ := rfl

abbrev onlyAt (q : Q) : Use (probeWitness Q) := fun d _ => d = q

private theorem finite_downValues (cap q : Q) : Finite ((downValues cap).obj q) :=
  inferInstanceAs (Finite (PLift (q ≤ cap) → ULift.{u} Bool))

private theorem finite_probeWitness (q : Q) : Finite ((probeWitness Q).obj q) :=
  inferInstanceAs (Finite PUnit.{u+1})

private theorem distinct_below {q cap : Q} (below : q ≤ cap) :
    (fun _ : PLift (q ≤ cap) => (⟨false⟩ : ULift.{u} Bool)) ≠ (fun _ => ⟨true⟩) :=
  fun same => Bool.false_ne_true (congrArg (fun w => (w ⟨below⟩).down) same)

private theorem outside_unique {q cap : Q} (outside : ¬q ≤ cap) (a b : (downValues cap).obj q) : a = b :=
  funext fun h => (outside h.down).elim

private theorem down_map_injective {q r cap : Q} (g : q ⟶ r) (below : r ≤ cap) :
    Function.Injective ((downValues cap).map g) := by
  intro a b same
  exact funext fun _ => congrFun same ⟨below⟩

/-- Any chosen earlier use tests the cap, including a cap with strict successors. -/
theorem probe_target_gate (q cap : Q) (below : q ≤ cap) :
    unitGate (probeDisplay cap) (onlyAt q) = {cap} := by
  ext t
  constructor
  · intro member
    obtain ⟨_, _, _, _, fragile, _⟩ := (mem_unitGate_iff _ _ _).mp member
    change t = cap
    by_contra different
    by_cases inside : t ≤ cap
    · exact fragile.1 (down_map_injective (homOfLE inside) le_rfl
        (fragile.2 cap (homOfLE inside) (lt_of_le_of_ne inside different)))
    · exact fragile.1 (outside_unique inside _ _)
  · rintro rfl
    apply (mem_unitGate_iff _ _ _).mpr
    refine ⟨q, homOfLE below, PUnit.unit, (fun _ => ⟨true⟩), ⟨distinct_below le_rfl, ?_⟩, rfl⟩
    intro z _ strict
    exact outside_unique (not_le_of_gt strict) _ _

private theorem probe_source_use {q cap : Q} {s : S}
    (member : s ∈ sourceGate f (probeDisplay cap) (onlyAt q)) :
    ∃ d : S, d ≤ s ∧ f d = q := by
  obtain ⟨d, k, _, _, _, on⟩ := (mem_unitGate_iff _ _ _).mp member
  exact ⟨d, leOfHom k, on⟩

private theorem probe_source_last {cap : Q} {v : S} (below : f v ≤ cap)
    (last : ∀ z : S, v < z → ¬f z ≤ cap) :
    v ∈ sourceGate f (probeDisplay cap) (onlyAt (f v)) := by
  apply (mem_unitGate_iff _ _ _).mpr
  refine ⟨v, 𝟙 v, PUnit.unit, (fun _ => ⟨true⟩), ⟨distinct_below below, ?_⟩, rfl⟩
  intro z _ strict
  exact outside_unique (last z strict) _ _

theorem upLift_of_imageUpper [WellFoundedGT S] (upper : ImageUpper f) : UpLift f := by
  intro s q sq
  by_contra missing
  let bounded : Set S := {v | s ≤ v ∧ f v ≤ q}
  obtain ⟨v, ⟨sv, vq⟩, last⟩ := wellFounded_gt.has_min bounded ⟨s, le_rfl, sq⟩
  have member := probe_source_last f vq (fun z strict zq => last z ⟨sv.trans strict.le, zq⟩ strict)
  have projected := upper (downValues q) (probeWitness Q) (finite_downValues q) finite_probeWitness
    (probeDisplay q) (onlyAt (f v)) ⟨v, member, rfl⟩
  rw [probe_target_gate _ _ vq] at projected
  exact missing ⟨v, sv, projected⟩

theorem backAtMax_of_pointLower (lower : PointLower f) : BackAtMax f := by
  intro s maximal q below
  have target : f s ∈ unitGate (probeDisplay (f s)) (onlyAt q) := by
    rw [probe_target_gate q (f s) below]
    exact Set.mem_singleton _
  exact probe_source_use f (lower (downValues (f s)) (probeWitness Q)
    (finite_downValues (f s)) finite_probeWitness (probeDisplay (f s)) (onlyAt q) ⟨target, maximal⟩)

theorem arrowSurj_of_imageLower (lower : ImageLower f) : ArrowSurj f := by
  intro q t qt
  have target : t ∈ unitGate (probeDisplay t) (onlyAt q) := by
    rw [probe_target_gate q t qt]
    exact Set.mem_singleton _
  obtain ⟨s, source, hit⟩ := lower (downValues t) (probeWitness Q)
    (finite_downValues t) finite_probeWitness (probeDisplay t) (onlyAt q) target
  obtain ⟨d, ds, hd⟩ := probe_source_use f source
  exact ⟨d, s, ds, hd, hit⟩

theorem pointUpper_iff_upLift [WellFoundedGT S] : PointUpper f ↔ UpLift f :=
  ⟨fun h => upLift_of_imageUpper f (imageUpper_of_pointUpper f h), pointUpper_of_upLift f⟩

theorem pointLower_iff_backAtMax : PointLower f ↔ BackAtMax f :=
  ⟨backAtMax_of_pointLower f, pointLower_of_backAtMax f⟩

theorem imageUpper_iff_upLift [WellFoundedGT S] : ImageUpper f ↔ UpLift f :=
  ⟨upLift_of_imageUpper f, fun h => imageUpper_of_pointUpper f (pointUpper_of_upLift f h)⟩

theorem imageLower_iff_arrowSurj [WellFoundedGT S] : ImageLower f ↔ ArrowSurj f :=
  ⟨arrowSurj_of_imageLower f, imageLower_of_arrowSurj f⟩

theorem pointExact_iff [WellFoundedGT S] : PointExact f ↔ UpLift f ∧ BackAtMax f := by
  constructor
  · intro exactness
    exact ⟨(pointUpper_iff_upLift f).mp (fun A X hA hX π use => (exactness A X hA hX π use).le),
      (pointLower_iff_backAtMax f).mp (fun A X hA hX π use => (exactness A X hA hX π use).ge)⟩
  · rintro ⟨forward, backward⟩ A X hA hX π use
    exact Set.Subset.antisymm (pointUpper_of_upLift f forward A X hA hX π use)
      (pointLower_of_backAtMax f backward A X hA hX π use)

theorem imageExact_iff [WellFoundedGT S] : ImageExact f ↔ UpLift f ∧ ArrowSurj f := by
  constructor
  · intro exactness
    exact ⟨(imageUpper_iff_upLift f).mp (fun A X hA hX π use => (exactness A X hA hX π use).le),
      (imageLower_iff_arrowSurj f).mp (fun A X hA hX π use => (exactness A X hA hX π use).ge)⟩
  · rintro ⟨forward, arrows⟩ A X hA hX π use
    exact Set.Subset.antisymm
      (imageUpper_of_pointUpper f (pointUpper_of_upLift f forward) A X hA hX π use)
      (imageLower_of_arrowSurj f arrows A X hA hX π use)

theorem imageExact_iff_upLift [WellFoundedGT S] (onto : Function.Surjective f) : ImageExact f ↔ UpLift f :=
  ⟨fun h => ((imageExact_iff f).mp h).1, fun h => (imageExact_iff f).mpr ⟨h, arrowSurj_of_upLift f onto h⟩⟩

theorem arrowSurj_comp {T : Type u} [PartialOrder T] (g : Q →o T)
    (inner : ArrowSurj f) (outer : ArrowSurj g) : ArrowSurj (g.comp f) := by
  intro i j ij
  obtain ⟨q, r, qr, left, right⟩ := outer i j ij
  obtain ⟨d, s, ds, qd, rs⟩ := inner q r qr
  exact ⟨d, s, ds, (congrArg g qd).trans left, (congrArg g rs).trans right⟩

/-- Uniform pointwise certificates compose through the same intermediate quotient. -/
theorem pointExact_comp {T : Type u} [PartialOrder T] [WellFoundedGT S] [WellFoundedGT Q]
    (g : Q →o T) (inner : PointExact f) (outer : PointExact g) : PointExact (g.comp f) := by
  obtain ⟨hf, bf⟩ := (pointExact_iff f).mp inner
  obtain ⟨hg, bg⟩ := (pointExact_iff g).mp outer
  exact (pointExact_iff (g.comp f)).mpr ⟨hg.comp hf, backAtMax_comp f g hf bf bg⟩

theorem imageExact_comp {T : Type u} [PartialOrder T] [WellFoundedGT S] [WellFoundedGT Q]
    (g : Q →o T) (inner : ImageExact f) (outer : ImageExact g) : ImageExact (g.comp f) := by
  obtain ⟨hf, af⟩ := (imageExact_iff f).mp inner
  obtain ⟨hg, ag⟩ := (imageExact_iff g).mp outer
  exact (imageExact_iff (g.comp f)).mpr ⟨hg.comp hf, arrowSurj_comp f g af ag⟩

end Unit

end Minerva.Experiments.FutureEvidence.QuotientDemandGate

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.FibreMax' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.FibreMax

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.BackAtMax' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.BackAtMax

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.ArrowSurj' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.ArrowSurj

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.fibreMax_of_fragile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.fibreMax_of_fragile

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.fragile_of_fibreMax' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.fragile_of_fibreMax

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.fragile_pullback_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.fragile_pullback_iff

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.exists_fibreMax_above' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.exists_fibreMax_above

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.arrowSurj_of_upLift' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.arrowSurj_of_upLift

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.fibreMax_comp_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.fibreMax_comp_iff

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.backAtMax_comp' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.backAtMax_comp

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.pullDisplay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.pullDisplay

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.delayedPair_included_precompose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.delayedPair_included_precompose

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.delayedPair_eq_precompose_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.delayedPair_eq_precompose_iff

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.DelayedActive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.DelayedActive

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.mem_delayedGate_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.mem_delayedGate_iff

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.delayedPureRestriction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.delayedPureRestriction

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.attainablePure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.attainablePure

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.delayedActive_iff_attainable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.delayedActive_iff_attainable

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.ProjectsActivation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.ProjectsActivation

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.LiftsActivation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.LiftsActivation

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.delayedActive_iff_of_attainable_image' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.delayedActive_iff_of_attainable_image

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.restrictPulledDelayedTail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.restrictPulledDelayedTail

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.attainable_image_subset_of_square' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.attainable_image_subset_of_square

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.attainable_exact_of_surjective_square' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.attainable_exact_of_surjective_square

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.delayedGate_subset_preimage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.delayedGate_subset_preimage

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.filtered_preimage_subset_delayedGate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.filtered_preimage_subset_delayedGate

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.delayedGate_subset_image' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.delayedGate_subset_image

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.allTailsSafe_preimage_iff_image_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.allTailsSafe_preimage_iff_image_eq

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.Use' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.Use

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.unitDemand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.unitDemand

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.unitGate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.unitGate

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.mem_unitGate_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.mem_unitGate_iff

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.pullUse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.pullUse

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.sourceGate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.sourceGate

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.fragileReceipts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.fragileReceipts

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.activeArrivals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.activeArrivals

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.unitGate_iff_active_arrival' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.unitGate_iff_active_arrival

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.sourceGate_iff_active_arrival' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.sourceGate_iff_active_arrival

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.unit_projects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.unit_projects

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.unit_lifts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.unit_lifts

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.Uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.Uniform

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.PointUpper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.PointUpper

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.PointLower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.PointLower

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.PointExact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.PointExact

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.ImageUpper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.ImageUpper

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.ImageLower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.ImageLower

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.ImageExact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.ImageExact

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.pointUpper_of_upLift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.pointUpper_of_upLift

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.pointLower_of_backAtMax' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.pointLower_of_backAtMax

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.imageLower_of_arrowSurj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.imageLower_of_arrowSurj

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.imageUpper_of_pointUpper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.imageUpper_of_pointUpper

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.downValues' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.downValues

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.probeWitness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.probeWitness

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.probeDisplay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.probeDisplay

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.onlyAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.onlyAt

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.probe_target_gate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.probe_target_gate

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.upLift_of_imageUpper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.upLift_of_imageUpper

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.backAtMax_of_pointLower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.backAtMax_of_pointLower

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.arrowSurj_of_imageLower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.arrowSurj_of_imageLower

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.pointUpper_iff_upLift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.pointUpper_iff_upLift

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.pointLower_iff_backAtMax' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.pointLower_iff_backAtMax

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.imageUpper_iff_upLift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.imageUpper_iff_upLift

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.imageLower_iff_arrowSurj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.imageLower_iff_arrowSurj

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.pointExact_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.pointExact_iff

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.imageExact_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.imageExact_iff

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.imageExact_iff_upLift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.imageExact_iff_upLift

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.arrowSurj_comp' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.arrowSurj_comp

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.pointExact_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.pointExact_comp

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.imageExact_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.imageExact_comp
