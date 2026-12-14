import Minerva.Experiments.FutureEvidence.ReceiptDemandGate

/-!
# Delayed competitors and the least fixed gate for retiring pure demand

The demanded receipt is exposed at its original use. The proof builds a
witness by delaying the competitor to a maximal future world where it still
differs, even when the original competitor was present earlier. Restricting the given
tail to this two-seed subprofile keeps the original exposure. This argument
uses the negative-tail laws and world persistence of profile membership.
The demand predicate itself may retire or reappear at any later world.
-/

namespace Minerva.Experiments.FutureEvidence.RetiredDemandGate

open CategoryTheory
open MinervaOrder.FutureEvidence
open MinervaOrder.FutureEvidence.Refinement (NegativeTail)
open Minerva.Experiments.FutureEvidence.GateSeparation (GateThin)
open Minerva.Experiments.FutureEvidence.ReceiptDemandGate

universe u

variable {W : Type u} [PartialOrder W] {A X : W ⥤ Type u}

/-- In a poset a delayed birth contributes at most one receipt to each row. -/
private noncomputable def birth {d t : W} (_ : d ⟶ t) (b : A.obj t) : Behavior A d := by
  classical
  refine ⟨fun {e} _ => if later : t ≤ e then {A.map (homOfLE later) b} else ∅, ?_⟩
  intro e w f g v hv
  dsimp at hv ⊢
  split_ifs at hv with he
  · obtain rfl := Finset.mem_singleton.mp hv
    rw [dif_pos (he.trans (leOfHom g))]
    exact Finset.mem_singleton.mpr (A.map_comp_apply (homOfLE he) g b).symm
  · exact (Finset.notMem_empty _ hv).elim

private theorem mem_birth {d t e : W} (k : d ⟶ t) (b : A.obj t) (g : d ⟶ e) (v : A.obj e) :
    v ∈ (birth k b).app g ↔ ∃ h : t ⟶ e, v = A.map h b := by
  classical
  by_cases later : t ≤ e
  · simp only [birth, dif_pos later, Finset.mem_singleton]
    exact ⟨fun eq => ⟨homOfLE later, eq⟩, fun ⟨h, eq⟩ => by rwa [Subsingleton.elim (homOfLE later) h]⟩
  · simp only [birth, dif_neg later, Finset.notMem_empty, false_iff]
    exact fun ⟨h, _⟩ => later (leOfHom h)

/-- The original receipt is present from the use; the challenger is born at the specified future. -/
noncomputable def delayedPair {d t : W} (k : d ⟶ t) (a : A.obj d) (b : A.obj t) : Behavior A d :=
  (Behavior.pure a).union (birth k b)

theorem mem_delayedPair {d t e : W} (k : d ⟶ t) (a : A.obj d) (b : A.obj t) (g : d ⟶ e)
    (v : A.obj e) : v ∈ (delayedPair k a b).app g ↔ v = A.map g a ∨ ∃ h : t ⟶ e, v = A.map h b := by
  rw [delayedPair, CurrentGenerated.mem_union_iff, Behavior.pure_app_mem, mem_birth]

/-- On finite futures the two-seed profile is the ordinary union with the existing principal. -/
theorem delayedPair_eq_union_principal [FiniteFutures W] {d t : W} (k : d ⟶ t)
    (a : A.obj d) (b : A.obj t) :
    delayedPair k a b = (Behavior.pure a).union (Behavior.principal k b) := by
  apply Behavior.ext_mem
  intro e g v
  rw [mem_delayedPair, CurrentGenerated.mem_union_iff, Behavior.pure_app_mem, Behavior.mem_principal]
  exact or_congr_right ⟨fun ⟨h, eq⟩ => ⟨h, Subsingleton.elim _ _, eq.symm⟩,
    fun ⟨h, _, eq⟩ => ⟨h, eq.symm⟩⟩

private theorem original_member {d t : W} (k : d ⟶ t) (a : A.obj d) (b : A.obj t) :
    a ∈ (delayedPair k a b).app (𝟙 d) :=
  (mem_delayedPair k a b _ _).mpr (Or.inl (A.map_id_apply d a).symm)

private theorem challenger_member {d t : W} (k : d ⟶ t) (a : A.obj d) (b : A.obj t) :
    b ∈ (delayedPair k a b).app k :=
  (mem_delayedPair k a b _ _).mpr (Or.inr ⟨𝟙 t, (A.map_id_apply t b).symm⟩)

/-- A fragile delayed challenger can enlarge a row only at its birth world. -/
theorem gateThin_delayedPair_of_omits {d t : W} (k : d ⟶ t) (a : A.obj d) (b : A.obj t)
    (fragile : Fragile (A.map k a) b) {U : Set W} (omits : t ∉ U) : GateThin U (delayedPair k a b) := by
  intro e g gate
  have unique (v : A.obj e) (hv : v ∈ (delayedPair k a b).app g) : v = A.map g a := by
    rcases (mem_delayedPair k a b g v).mp hv with original | ⟨h, rfl⟩
    · exact original
    · have strict := lt_of_le_of_ne (leOfHom h) (fun eq => omits (eq ▸ gate))
      exact (fragile.2 e h strict).symm.trans (A.map_comp_apply k h a).symm
  exact Finset.card_le_one.mpr fun v hv w hw => (unique v hv).trans (unique w hw).symm

/-- A fragile two-seed profile is thin exactly for gates omitting its birth world. -/
theorem gateThin_delayedPair_iff_omits {d t : W} (k : d ⟶ t) (a : A.obj d) (b : A.obj t)
    (fragile : Fragile (A.map k a) b) (U : Set W) : GateThin U (delayedPair k a b) ↔ t ∉ U :=
  ⟨fun thin member => fragile.1 (Finset.card_le_one.mp (thin t k member) _
    ((mem_delayedPair k a b k _).mpr (Or.inl rfl)) _ (challenger_member k a b)),
    gateThin_delayedPair_of_omits k a b fragile⟩

/-- Two supported seeds of an actual profile generate a delayed pair below its suffix. -/
theorem delayedPair_below {c d t : W} {R : Behavior A c} {f : c ⟶ d}
    {a : A.obj d} (ha : a ∈ R.app f) (k : d ⟶ t) {b : A.obj t} (hb : b ∈ R.app (f ≫ k)) :
    (delayedPair k a b).Included (R.restrict f) := by
  intro e g v hv
  rcases (mem_delayedPair k a b g v).mp hv with rfl | ⟨h, rfl⟩
  · exact R.transport f g ha
  · exact R.transport (f ≫ k) h hb

variable (π : X ⟶ A) {Θ : (diagram A).Elements ⥤ Type u} (N : NegativeTail Θ) (D : PureDemand π Θ)

/-- The tail activates the displayed receipt at its use, possibly strictly before the fragile row. -/
def delayedForcedGate : Set W :=
  { t | ∃ (d : W) (k : d ⟶ t) (x : X.obj d) (b : A.obj t),
      Fragile (A.map k (π.app d x)) b ∧ ∃ τ : Θ.obj ⟨d, delayedPair k (π.app d x) b⟩,
      Exposed π N D τ (𝟙 d) x (original_member _ _ _) }

theorem delayedForcedGate_subset_of_allTailsSafe {U : Set W} (safe : AllTailsSafe π N D U) :
    delayedForcedGate π N D ⊆ U := by
  rintro t ⟨d, k, x, b, fragile, τ, active⟩
  by_contra omits
  have thin := gateThin_delayedPair_of_omits k (π.app d x) b fragile omits
  have same := safe d _ thin τ d (𝟙 d) x (original_member _ _ _) active
  rw [Behavior.restrict_id] at same
  have later := challenger_member k (π.app d x) b
  rw [same] at later
  exact fragile.1 ((Behavior.pure_app_mem _ k _).mp later).symm

variable {π N D}

/-- Restrict the actual producer tail to the delayed pair at the original use. -/
private theorem forced_of_delayed_challenger {c d t : W} {R : Behavior A c} {δ : Θ.obj ⟨c, R⟩}
    {f : c ⟶ d} {x : X.obj d} {hx : π.app d x ∈ R.app f} (on : Exposed π N D δ f x hx)
    (k : d ⟶ t) {b : A.obj t} (hb : b ∈ R.app (f ≫ k)) (fragile : Fragile (A.map k (π.app d x)) b) :
    t ∈ delayedForcedGate π N D := by
  let sub := delayedPair_below hx k hb
  refine ⟨d, k, x, b, fragile, N.move R _ f sub δ, ?_⟩
  apply (exposed_move_iff δ f sub (𝟙 d) x (original_member k _ b)).mpr
  simpa only [Category.comp_id] using on

theorem allTailsSafe_of_delayedForcedGate_subset [WellFoundedGT W] {U : Set W}
    (contains : delayedForcedGate π N D ⊆ U) : AllTailsSafe π N D U := by
  intro c R thin δ d f x hx active
  apply Behavior.ext_mem
  intro e g b
  rw [Behavior.pure_app_mem]
  constructor
  · intro hb
    by_contra different
    obtain ⟨t, k, last⟩ := exists_fragile_future (A.map g (π.app d x)) b (Ne.symm different)
    have other : A.map k b ∈ R.app (f ≫ g ≫ k) := R.transport (f ≫ g) k hb
    have fragile : Fragile (A.map (g ≫ k) (π.app d x)) (A.map k b) := by
      rwa [A.map_comp_apply]
    have gate := contains (forced_of_delayed_challenger active (g ≫ k) other fragile)
    exact fragile.1 (Finset.card_le_one.mp (thin t (f ≫ g ≫ k) gate) _ (R.transport f (g ≫ k) hx) _ other)
  · rintro rfl
    exact R.transport f g hx

/-- Exact all-tail admission for arbitrary demand on pure displayed receipts and tails. -/
theorem allTailsSafe_iff_delayedForcedGate_subset [WellFoundedGT W] (U : Set W) :
    AllTailsSafe π N D U ↔ delayedForcedGate π N D ⊆ U :=
  ⟨delayedForcedGate_subset_of_allTailsSafe π N D, allTailsSafe_of_delayedForcedGate_subset⟩

theorem isLeast_delayedForcedGate [WellFoundedGT W] :
    IsLeast {U : Set W | AllTailsSafe π N D U} (delayedForcedGate π N D) :=
  ⟨allTailsSafe_of_delayedForcedGate_subset (Set.Subset.refl _),
    fun _ safe => delayedForcedGate_subset_of_allTailsSafe π N D safe⟩

/-- Persistent pure demand recovers the original gate by uniqueness of the least gate. -/
theorem delayedForcedGate_eq_forcedGate_of_persistent [WellFoundedGT W] (persist : Persistent π N D) :
    delayedForcedGate π N D = forcedGate π N D := by
  apply Set.Subset.antisymm
  · exact delayedForcedGate_subset_of_allTailsSafe π N D
      (allTailsSafe_of_forcedGate_subset persist (Set.Subset.refl _))
  · exact forcedGate_subset_of_allTailsSafe π N D
      (allTailsSafe_of_delayedForcedGate_subset (Set.Subset.refl _))

namespace Lapsed

open Minerva.Experiments.FutureEvidence.ReceiptDemandGate.LapsedDemand

abbrev gate : Set World := delayedForcedGate display (ReturnDisplay.negative values) demand

/-- The retiring use at world zero forces the terminal world, where demand is already off. -/
theorem gate_eq_terminal : gate = {1} := by
  ext t
  constructor
  · rintro ⟨d, k, x, b, fragile, _, _⟩
    apply Set.mem_singleton_iff.mpr
    by_contra early
    have strict : t < 1 := lt_of_le_of_ne (Fin.le_last t) early
    exact fragile.1 (fragile.2 1 (homOfLE strict.le) strict)
  · intro terminal
    obtain rfl : t = 1 := Set.mem_singleton_iff.mp terminal
    refine ⟨0, step, (), true, ⟨Bool.false_ne_true, ?_⟩, PUnit.unit, rfl⟩
    intro e _ strict
    exact ((not_lt_of_ge (Fin.le_last e)) strict).elim

/-- The published late competitor passes a gate checking only the original use. -/
theorem active_world_gate_misses_witness :
    GateThin ({0} : Set World) lateCompetitor ∧
      ¬ DemandSafe display (ReturnDisplay.negative values) demand (R := lateCompetitor) PUnit.unit := by
  refine ⟨?_, singleton_first_use_unsafe.2.2⟩
  intro d f member
  obtain rfl : d = 0 := Set.mem_singleton_iff.mp member
  rw [Subsingleton.elim f (𝟙 0), singleton_first_use_unsafe.1]
  exact le_of_eq (Finset.card_singleton false)

theorem old_and_new_gates :
    forcedGate display (ReturnDisplay.negative values) demand = ∅ ∧
      gate = {1} ∧ ¬ AllTailsSafe display (ReturnDisplay.negative values) demand {0} :=
  ⟨forcedGate_empty, gate_eq_terminal, fun safe =>
    active_world_gate_misses_witness.2 (safe 0 lateCompetitor active_world_gate_misses_witness.1 PUnit.unit)⟩

end Lapsed

namespace RestrictedGrammar

open Minerva.Experiments.FutureEvidence.ReceiptDemandGate.LapsedDemand

noncomputable abbrev both (c : World) : Behavior values c := pairProfile (A := values) false true

/-- This producer grammar admits only whole returns and the constant two-receipt profile. -/
def Admitted {c : World} (R : Behavior values c) : Prop := (∃ a, R = Behavior.pure a) ∨ R = both c

theorem admitted_restrict {c d : World} {R : Behavior values c} (admitted : Admitted R) (f : c ⟶ d) :
    Admitted (R.restrict f) := by
  rcases admitted with ⟨a, rfl⟩ | rfl
  · exact Or.inl ⟨_, Behavior.restrict_pure a f⟩
  · apply Or.inr
    rw [both, pairProfile, Behavior.restrict_union, Behavior.restrict_pure, Behavior.restrict_pure]
    rfl

private theorem both_wide {c d : World} (f : c ⟶ d) : ¬ ((both c).app f).card ≤ 1 :=
  fun small => Bool.false_ne_true (Finset.card_le_one.mp small false
    ((mem_pairProfile (A := values) false true f false).mpr (Or.inl rfl)) true
    ((mem_pairProfile (A := values) false true f true).mpr (Or.inr rfl)))

def SafeGate (U : Set World) : Prop := ∀ (c : World) (R : Behavior values c), Admitted R →
  GateThin U R → ∀ δ : (ReturnDisplay.tail values).obj ⟨c, R⟩,
    DemandSafe display (ReturnDisplay.negative values) demand δ

theorem every_singleton_safe (z : World) : SafeGate {z} := by
  rintro c R (⟨a, rfl⟩ | rfl) thin δ
  · exact demandSafe_pure a δ
  · intro d f x hx active
    change d = 0 at active
    subst d
    let towards : c ⟶ z := homOfLE ((leOfHom f).trans (Fin.zero_le z))
    exact (both_wide towards (thin z towards (Set.mem_singleton z))).elim

theorem empty_gate_unsafe : ¬ SafeGate ∅ := by
  intro safe
  have bad := pair_not_safe_of_exposed (π := display) (N := ReturnDisplay.negative values)
    (D := demand) (c := 0) () true Bool.false_ne_true PUnit.unit rfl
  exact bad (safe 0 (both 0) (Or.inr rfl) (fun _ _ h => h.elim) PUnit.unit)

/-- The unsafe delayed two-seed subprofile of an admitted producer is excluded. -/
theorem missing_delayed_subprofile :
    Admitted (both 0) ∧ lateCompetitor.Included (both 0) ∧ ¬ Admitted lateCompetitor := by
  refine ⟨Or.inr rfl, ?_, ?_⟩
  · intro d f b _
    apply (mem_pairProfile (A := values) false true f b).mpr
    change b = false ∨ b = true
    cases b <;> simp
  · rintro (⟨a, same⟩ | same)
    · have safe : DemandSafe display (ReturnDisplay.negative values) demand
          (R := lateCompetitor) PUnit.unit := by
        rw [same]
        exact demandSafe_pure a _
      exact singleton_first_use_unsafe.2.2 safe
    · have thin := Lapsed.active_world_gate_misses_witness.1 0 (𝟙 0) (Set.mem_singleton _)
      rw [same] at thin
      exact both_wide (𝟙 0) thin

/-- World closure alone permits incomparable safe singleton gates with unsafe intersection. -/
theorem no_least_safe_gate : ¬ ∃ U : Set World, IsLeast {V | SafeGate V} U := by
  rintro ⟨U, least⟩
  have left : U ⊆ {0} := least.2 (every_singleton_safe 0)
  have right : U ⊆ {1} := least.2 (every_singleton_safe 1)
  have empty : U = ∅ := by
    apply Set.Subset.antisymm _ (Set.empty_subset _)
    intro t ht
    exact (by decide : (0 : World) ≠ 1) ((Set.mem_singleton_iff.mp (left ht)).symm.trans
      (Set.mem_singleton_iff.mp (right ht)))
  exact empty_gate_unsafe (empty ▸ least.1)

end RestrictedGrammar

end Minerva.Experiments.FutureEvidence.RetiredDemandGate

/-- info: 'Minerva.Experiments.FutureEvidence.RetiredDemandGate.delayedPair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.RetiredDemandGate.delayedPair

/-- info: 'Minerva.Experiments.FutureEvidence.RetiredDemandGate.mem_delayedPair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.RetiredDemandGate.mem_delayedPair

/-- info: 'Minerva.Experiments.FutureEvidence.RetiredDemandGate.delayedPair_eq_union_principal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.RetiredDemandGate.delayedPair_eq_union_principal

/-- info: 'Minerva.Experiments.FutureEvidence.RetiredDemandGate.gateThin_delayedPair_of_omits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.RetiredDemandGate.gateThin_delayedPair_of_omits

/-- info: 'Minerva.Experiments.FutureEvidence.RetiredDemandGate.gateThin_delayedPair_iff_omits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.RetiredDemandGate.gateThin_delayedPair_iff_omits

/-- info: 'Minerva.Experiments.FutureEvidence.RetiredDemandGate.delayedPair_below' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.RetiredDemandGate.delayedPair_below

/-- info: 'Minerva.Experiments.FutureEvidence.RetiredDemandGate.delayedForcedGate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.RetiredDemandGate.delayedForcedGate

/-- info: 'Minerva.Experiments.FutureEvidence.RetiredDemandGate.delayedForcedGate_subset_of_allTailsSafe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.RetiredDemandGate.delayedForcedGate_subset_of_allTailsSafe

/-- info: 'Minerva.Experiments.FutureEvidence.RetiredDemandGate.allTailsSafe_of_delayedForcedGate_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.RetiredDemandGate.allTailsSafe_of_delayedForcedGate_subset

/-- info: 'Minerva.Experiments.FutureEvidence.RetiredDemandGate.allTailsSafe_iff_delayedForcedGate_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.RetiredDemandGate.allTailsSafe_iff_delayedForcedGate_subset

/-- info: 'Minerva.Experiments.FutureEvidence.RetiredDemandGate.isLeast_delayedForcedGate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.RetiredDemandGate.isLeast_delayedForcedGate

/-- info: 'Minerva.Experiments.FutureEvidence.RetiredDemandGate.delayedForcedGate_eq_forcedGate_of_persistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.RetiredDemandGate.delayedForcedGate_eq_forcedGate_of_persistent

/-- info: 'Minerva.Experiments.FutureEvidence.RetiredDemandGate.Lapsed.gate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.RetiredDemandGate.Lapsed.gate

/-- info: 'Minerva.Experiments.FutureEvidence.RetiredDemandGate.Lapsed.gate_eq_terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.RetiredDemandGate.Lapsed.gate_eq_terminal

/-- info: 'Minerva.Experiments.FutureEvidence.RetiredDemandGate.Lapsed.active_world_gate_misses_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.RetiredDemandGate.Lapsed.active_world_gate_misses_witness

/-- info: 'Minerva.Experiments.FutureEvidence.RetiredDemandGate.Lapsed.old_and_new_gates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.RetiredDemandGate.Lapsed.old_and_new_gates

/-- info: 'Minerva.Experiments.FutureEvidence.RetiredDemandGate.RestrictedGrammar.both' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.RetiredDemandGate.RestrictedGrammar.both

/-- info: 'Minerva.Experiments.FutureEvidence.RetiredDemandGate.RestrictedGrammar.Admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.RetiredDemandGate.RestrictedGrammar.Admitted

/-- info: 'Minerva.Experiments.FutureEvidence.RetiredDemandGate.RestrictedGrammar.admitted_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.RetiredDemandGate.RestrictedGrammar.admitted_restrict

/-- info: 'Minerva.Experiments.FutureEvidence.RetiredDemandGate.RestrictedGrammar.SafeGate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.RetiredDemandGate.RestrictedGrammar.SafeGate

/-- info: 'Minerva.Experiments.FutureEvidence.RetiredDemandGate.RestrictedGrammar.every_singleton_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.RetiredDemandGate.RestrictedGrammar.every_singleton_safe

/-- info: 'Minerva.Experiments.FutureEvidence.RetiredDemandGate.RestrictedGrammar.empty_gate_unsafe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.RetiredDemandGate.RestrictedGrammar.empty_gate_unsafe

/-- info: 'Minerva.Experiments.FutureEvidence.RetiredDemandGate.RestrictedGrammar.missing_delayed_subprofile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.RetiredDemandGate.RestrictedGrammar.missing_delayed_subprofile

/-- info: 'Minerva.Experiments.FutureEvidence.RetiredDemandGate.RestrictedGrammar.no_least_safe_gate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.RetiredDemandGate.RestrictedGrammar.no_least_safe_gate
