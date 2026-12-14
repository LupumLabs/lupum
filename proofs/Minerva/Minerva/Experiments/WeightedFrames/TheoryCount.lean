import Minerva.Experiments.WeightedFrames.PrincipalChain
import Minerva.Experiments.WeightedFrames.SubsetGap
import Minerva.Intuit.WeightedObserver.Cardinality
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # The theories of a weighted resource frame, and how many there are

The question. When a weighted frame has finitely many theories (register Q497:
the menu is principal or its least demand is at most the least gap between
subset sums), which states have the same theory, and how many theories are
there?

What the module owns. `options` (the sets of atoms a state can afford
together), `chain` (the option sets of the reachable states with the same
mask), `theory_eq_iff_chain` (under the criterion two states have the same
theory iff they have the same mask and chain), `chain_complete_iff` (with
complete readback, mask and chain are complete exactly under the criterion),
and the counts: `theory_count_of_gap` (the number of pairs of a mask and a
subset sum of the missing atoms), `theory_count_of_principal`, the bound
`theory_count_le`, the value `3 ^ n` for weights with distinct subset sums, and
the one-atom values 3 and 4.

Non-claims. No closed form for the principal count beyond the chain census. No
native or compiler correspondence. -/

namespace Minerva.Experiments.WeightedFrames

open MinervaOrder.Intuitionistic
open Minerva.Intuit
open Minerva.Intuit.WeightedObserver

universe u v r

variable {Atom : Type u} [Fintype Atom] [DecidableEq Atom]
variable {State : Type v} {Return : Type r}

section Invariant

variable (e : Execution Atom State Return) (w : Cost Atom)

/-- The sets of atoms a state can afford together. -/
def options (s : State) : Finset (Finset Atom) :=
  Finset.univ.filter fun T => w.sum (T \ e.present s) ≤ e.credit s

/-- The option sets of the reachable states with the same mask. -/
def chain (x : e.World) : Set (Finset (Finset Atom)) :=
  {F | ∃ y : e.World, x ≤ y ∧ e.present y.state = e.present x.state ∧
    options e w y.state = F}

end Invariant

/-! ## Ranges and exact maps -/

section Census

variable {α : Type*} {β : Type*} {γ : Type*}

/-- Maps with the same kernel have equivalent ranges. -/
private noncomputable def rangeEquiv (f : α → β) (g : α → γ)
    (same : ∀ a b, f a = f b ↔ g a = g b) : Set.range f ≃ Set.range g :=
  Equiv.ofBijective (fun t => ⟨g t.2.choose, t.2.choose, rfl⟩) (by
    constructor
    · rintro ⟨s, hs⟩ ⟨t, ht⟩ equal
      have images : g hs.choose = g ht.choose := congrArg Subtype.val equal
      exact Subtype.ext (hs.choose_spec.symm.trans
        (((same _ _).mpr images).trans ht.choose_spec))
    · rintro ⟨_, a, rfl⟩
      have member : f a ∈ Set.range f := ⟨a, rfl⟩
      exact ⟨⟨f a, member⟩, Subtype.ext ((same _ _).mp member.choose_spec)⟩)

private theorem range_ncard_eq (f : α → β) (g : α → γ)
    (same : ∀ a b, f a = f b ↔ g a = g b) : (Set.range f).ncard = (Set.range g).ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (rangeEquiv f g same)

private theorem range_finite_of_kernel [Finite γ] (f : α → β) (g : α → γ)
    (same : ∀ a b, f a = f b ↔ g a = g b) : (Set.range f).Finite :=
  Set.finite_coe_iff.mp (Finite.of_equiv _ (rangeEquiv f g same).symm)

private theorem theory_eq_iff_of_exact {A W V : Type*} [Preorder W] [Preorder V]
    (M : Model W A) (N : Model V A) (f : W → V) (exact : ForcingExact M N f) (x y : W) :
    theory M x = theory M y ↔ theory N (f x) = theory N (f y) := by
  rw [(sameTheory_iff_theory_eq M N x (f x)).mp (exact x),
    (sameTheory_iff_theory_eq M N y (f y)).mp (exact y)]

end Census

/-! ## The gap case: the landed classifier -/

section Gap

variable (e : Execution Atom State Return) (w : Cost Atom)

/-- Options are read off the mask and the floor of the credit. -/
private theorem mem_options_iff_floor (s : State) (T : Finset Atom) :
    T ∈ options e w s ↔ w.sum (T \ e.present s) ≤ w.floor (e.present s) (e.credit s) := by
  have critical : w.sum (T \ e.present s) ∈ w.critical (e.present s) :=
    w.mem_critical_iff.mpr ⟨T \ e.present s,
      Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl _), rfl⟩
  rw [w.floor_critical_iff critical]
  simp only [options, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem options_eq_of_classify {s t : State}
    (same : w.classify (e.present s) (e.credit s) = w.classify (e.present t) (e.credit t)) :
    options e w s = options e w t := by
  have mask : e.present s = e.present t := congrArg WeightedObserver.World.present same
  have floor : w.floor (e.present s) (e.credit s) = w.floor (e.present t) (e.credit t) :=
    congrArg WeightedObserver.World.threshold same
  ext T
  rw [mem_options_iff_floor, mem_options_iff_floor, floor, mask]

/-- Options of `s` inside those of `t`, same mask: the floor of `s` is affordable at `t`. -/
private theorem floor_le_credit {s t : State} (mask : e.present s = e.present t)
    (included : options e w s ⊆ options e w t) :
    w.floor (e.present s) (e.credit s) ≤ e.credit t := by
  obtain ⟨A, missing, value⟩ := w.mem_critical_iff.mp (w.floor_mem (e.present s) (e.credit s))
  have outside : A \ e.present s = A :=
    Finset.sdiff_eq_self_of_disjoint (Finset.subset_sdiff.mp missing).2
  have member : A ∈ options e w s := by
    rw [mem_options_iff_floor, outside, value]
  have affordable := (Finset.mem_filter.mp (included member)).2
  rw [← mask, outside, value] at affordable
  exact affordable

private theorem chain_subset_of_classifier (covered : e.Covered w) (uniform : e.Uniform w)
    (predecessor : e.PredecessorCoverage w) {x y : e.World}
    (same : e.classifier w covered x = e.classifier w covered y) :
    chain e w x ⊆ chain e w y := by
  rintro _ ⟨x', future, mask, rfl⟩
  have lifted : e.classifier w covered y ≤ e.classifier w covered x' := by
    rw [← same]
    exact (e.classifier w covered).monotone future
  obtain ⟨y', reach, image⟩ := e.classifier_uplift w covered uniform predecessor lifted
  have masks : e.present x.state = e.present y.state :=
    congrArg WeightedObserver.World.present same
  have imageMask : e.present y'.state = e.present x'.state :=
    congrArg WeightedObserver.World.present image
  exact ⟨y', reach, imageMask.trans (mask.trans masks),
    options_eq_of_classify e w (s := y'.state) (t := x'.state) image⟩

private theorem floor_le_of_chain (covered : e.Covered w) {x y : e.World}
    (mask : e.present x.state = e.present y.state) (chains : chain e w x ⊆ chain e w y) :
    w.floor (e.present x.state) (e.credit x.state) ≤
      w.floor (e.present y.state) (e.credit y.state) := by
  obtain ⟨y', reach, mask', image⟩ := chains ⟨x, le_rfl, rfl, rfl⟩
  have bound := floor_le_credit e w (s := x.state) (t := y'.state) (mask.trans mask'.symm)
    image.symm.le
  have spent := (e.reach_accounting w covered reach).2
  have critical := w.floor_mem (e.present x.state) (e.credit x.state)
  rw [mask] at critical bound ⊢
  exact (w.floor_critical_iff critical).mpr (by omega)

private theorem theory_eq_iff_chain_of_gap [Nonempty Atom] (menu : Menu)
    (policy : e.GlobalMenu w menu) (uniform : e.Uniform w) (nonempty : menu.demands.Nonempty)
    (gap : menu.minimum nonempty ≤ w.minimumGap) (x y : e.World) :
    theory (e.model w policy.covered) x = theory (e.model w policy.covered) y ↔
      e.present x.state = e.present y.state ∧ chain e w x = chain e w y := by
  have predecessor := e.predecessor_of_menu_gap w menu policy nonempty gap
  rw [theory_eq_iff_of_exact _ (WeightedObserver.model w) (e.classifier w policy.covered)
    (e.forces_exact_of_menu_gap w menu policy uniform nonempty gap)]
  constructor
  · intro same
    have classes : e.classifier w policy.covered x = e.classifier w policy.covered y :=
      logically_reduced w _ _ ((sameTheory_iff_theory_eq _ _ _ _).mpr same)
    exact ⟨congrArg WeightedObserver.World.present classes,
      (chain_subset_of_classifier e w policy.covered uniform predecessor classes).antisymm
        (chain_subset_of_classifier e w policy.covered uniform predecessor classes.symm)⟩
  · rintro ⟨mask, chains⟩
    have classes : e.classifier w policy.covered x = e.classifier w policy.covered y := by
      apply WeightedObserver.World.ext w mask
      exact le_antisymm (floor_le_of_chain e w policy.covered mask chains.le)
        (floor_le_of_chain e w policy.covered mask.symm chains.ge)
    rw [classes]

end Gap

/-! ## The principal case: the landed principal classifier -/

section Principal

variable (e : Execution Atom State Return) (w : Cost Atom)

/-- The options of a state are those of its principal class. -/
private theorem options_eq_classify {d : ℕ} (positive : 0 < d) (s : State) :
    options e w s = PrincipalChain.options w d
      (Principal.classify w d positive (e.present s) (e.credit s)) := by
  ext T
  have legal := Principal.classify_legal w d positive (e.present s) (e.credit s)
  have threshold : (Principal.classify w d positive (e.present s) (e.credit s)).threshold =
      Principal.floor w d
        (Principal.sectorOf w d (Principal.potential w (e.present s) (e.credit s) % d))
        (e.present s) (Principal.potential w (e.present s) (e.credit s) / d) legal := rfl
  have member : Principal.boundary w d
      (Principal.sectorOf w d (Principal.potential w (e.present s) (e.credit s) % d)).val
      (e.present s ∪ T) ∈ Principal.table w d
      (Principal.sectorOf w d (Principal.potential w (e.present s) (e.credit s) % d))
      (e.present s) :=
    (Principal.mem_table_iff w d).mpr ⟨e.present s ∪ T, Finset.subset_union_left, rfl⟩
  simp only [options, PrincipalChain.options, Finset.mem_filter, Finset.mem_univ, true_and,
    Principal.classify_sector, Principal.classify_present]
  rw [threshold, Principal.floor_table_iff w d legal member,
    Principal.boundary_sector w d positive (Nat.mod_lt _ positive),
    Principal.boundary_le_iff w d positive]
  have decomposition := Nat.mod_add_div (Principal.potential w (e.present s) (e.credit s)) d
  have potential : Principal.potential w (e.present s) (e.credit s) =
      e.credit s + w.sum (e.present s) := rfl
  have split := w.sum_union (Finset.disjoint_sdiff (s := e.present s) (t := T))
  rw [Finset.union_sdiff_self_eq_union] at split
  omega

private theorem chain_eq_principal (menu : Menu) (nonempty : menu.demands.Nonempty)
    (policy : e.GlobalMenu w menu) (principal : menu.Principal nonempty) (uniform : e.Uniform w)
    (x : e.World) :
    chain e w x = PrincipalChain.chain w (menu.minimum nonempty)
      (Principal.Execution.classifier e w menu nonempty policy principal x) := by
  have positive := menu.minimum_positive nonempty
  ext F
  constructor
  · rintro ⟨y, future, mask, rfl⟩
    exact ⟨_, (Principal.Execution.classifier e w menu nonempty policy principal).monotone future,
      mask, (options_eq_classify e w positive y.state).symm⟩
  · rintro ⟨z, future, mask, rfl⟩
    obtain ⟨y, reach, image⟩ :=
      Principal.Execution.classifier_uplift e w menu nonempty policy principal uniform future
    have masks : e.present y.state = z.present := congrArg Principal.World.present image
    refine ⟨y, reach, masks.trans mask, ?_⟩
    rw [options_eq_classify e w positive y.state]
    exact congrArg (PrincipalChain.options w _) image

private theorem theory_eq_iff_chain_of_principal (menu : Menu) (policy : e.GlobalMenu w menu)
    (uniform : e.Uniform w) (nonempty : menu.demands.Nonempty)
    (principal : menu.Principal nonempty) (x y : e.World) :
    theory (e.model w policy.covered) x = theory (e.model w policy.covered) y ↔
      e.present x.state = e.present y.state ∧ chain e w x = chain e w y := by
  rw [theory_eq_iff_of_exact _ _ (Principal.Execution.classifier e w menu nonempty policy principal)
      (Principal.Execution.forces_exact e w menu nonempty policy principal uniform),
    ← sameTheory_iff_theory_eq,
    PrincipalChain.sameTheory_iff_chain w _ (menu.minimum_positive nonempty),
    chain_eq_principal e w menu nonempty policy principal uniform x,
    chain_eq_principal e w menu nonempty policy principal uniform y]
  rfl

end Principal

/-- Under the finiteness criterion the theory of a state is its mask and its
chain. -/
theorem theory_eq_iff_chain [Nonempty Atom] (e : Execution Atom State Return) (w : Cost Atom)
    (menu : Menu) (policy : e.GlobalMenu w menu) (uniform : e.Uniform w)
    (nonempty : menu.demands.Nonempty)
    (criterion : menu.Principal nonempty ∨ menu.minimum nonempty ≤ w.minimumGap)
    (x y : e.World) :
    theory (e.model w policy.covered) x = theory (e.model w policy.covered) y ↔
      e.present x.state = e.present y.state ∧ chain e w x = chain e w y := by
  rcases criterion with principal | gap
  · exact theory_eq_iff_chain_of_principal e w menu policy uniform nonempty principal x y
  · exact theory_eq_iff_chain_of_gap e w menu policy uniform nonempty gap x y

/-- With complete readback, mask and chain determine the theory exactly when
there are finitely many theories. -/
theorem chain_complete_iff [Nonempty Atom] (e : Execution Atom State Return) (w : Cost Atom)
    (menu : Menu) (policy : e.GlobalMenu w menu) (uniform : e.Uniform w)
    (readback : e.ReadbackComplete) (nonempty : menu.demands.Nonempty) :
    (∀ x y : e.World,
      theory (e.model w policy.covered) x = theory (e.model w policy.covered) y ↔
        e.present x.state = e.present y.state ∧ chain e w x = chain e w y) ↔
      menu.Principal nonempty ∨ menu.minimum nonempty ≤ w.minimumGap := by
  constructor
  · intro complete
    apply (weighted_frame_classification e w menu policy uniform readback nonempty).mp
    exact range_finite_of_kernel _ (fun x : e.World => (e.present x.state, chain e w x))
      fun x y => by simp only [complete x y, Prod.mk.injEq]
  · exact theory_eq_iff_chain e w menu policy uniform nonempty

theorem theory_count_eq_chain_count [Nonempty Atom] (e : Execution Atom State Return)
    (w : Cost Atom) (menu : Menu) (policy : e.GlobalMenu w menu) (uniform : e.Uniform w)
    (nonempty : menu.demands.Nonempty)
    (criterion : menu.Principal nonempty ∨ menu.minimum nonempty ≤ w.minimumGap) :
    (Set.range (theory (e.model w policy.covered))).ncard =
      (Set.range fun x : e.World => (e.present x.state, chain e w x)).ncard :=
  range_ncard_eq _ _ fun x y => by
    simp only [theory_eq_iff_chain e w menu policy uniform nonempty criterion x y, Prod.mk.injEq]

/-- Least demand at most the least gap: one theory for each mask and each
subset sum of the missing atoms. -/
theorem theory_count_of_gap [Nonempty Atom] (e : Execution Atom State Return) (w : Cost Atom)
    (menu : Menu) (policy : e.GlobalMenu w menu) (uniform : e.Uniform w)
    (readback : e.ReadbackComplete) (nonempty : menu.demands.Nonempty)
    (gap : menu.minimum nonempty ≤ w.minimumGap) :
    (Set.range (theory (e.model w policy.covered))).ncard =
      ∑ S : Finset Atom, (w.critical S).card := by
  have exact := e.forces_exact_of_menu_gap w menu policy uniform nonempty gap
  have onto : Set.range (e.classifier w policy.covered) = Set.univ := by
    apply Set.range_eq_univ.mpr
    intro z
    obtain ⟨s, mask, credit⟩ := readback z.present z.threshold
    refine ⟨⟨s⟩, ?_⟩
    change w.classify (e.present s) (e.credit s) = z
    rw [mask, credit]
    exact w.classify_eq z
  have injective : Function.Injective (theory (WeightedObserver.model w)) := fun a b same =>
    logically_reduced w a b ((sameTheory_iff_theory_eq _ _ a b).mpr same)
  rw [theory_range_eq_image_of_exact (e.model w policy.covered) (WeightedObserver.model w)
      (e.classifier w policy.covered) exact, onto, Set.ncard_image_of_injective _ injective,
    Set.ncard_univ, Nat.card_eq_fintype_card, world_card]

theorem theory_count_le [Nonempty Atom] (e : Execution Atom State Return) (w : Cost Atom)
    (menu : Menu) (policy : e.GlobalMenu w menu) (uniform : e.Uniform w)
    (readback : e.ReadbackComplete) (nonempty : menu.demands.Nonempty)
    (gap : menu.minimum nonempty ≤ w.minimumGap) :
    (Set.range (theory (e.model w policy.covered))).ncard ≤ 3 ^ Fintype.card Atom := by
  rw [theory_count_of_gap e w menu policy uniform readback nonempty gap, ← world_card]
  exact world_card_le w

/-- Distinct subset sums: exactly `3 ^ n` theories. -/
theorem theory_count_of_distinct_sums [Nonempty Atom] (e : Execution Atom State Return)
    (w : Cost Atom) (menu : Menu) (policy : e.GlobalMenu w menu) (uniform : e.Uniform w)
    (readback : e.ReadbackComplete) (nonempty : menu.demands.Nonempty)
    (gap : menu.minimum nonempty ≤ w.minimumGap) (distinct : Function.Injective w.sum) :
    (Set.range (theory (e.model w policy.covered))).ncard = 3 ^ Fintype.card Atom := by
  have each : ∀ S : Finset Atom,
      (w.critical S).card = 1 ^ S.card * 2 ^ (Fintype.card Atom - S.card) := by
    intro S
    rw [Cost.critical, Finset.card_image_of_injective _ distinct, Finset.card_powerset,
      ← Finset.compl_eq_univ_sdiff, Finset.card_compl, one_pow, one_mul]
  rw [theory_count_of_gap e w menu policy uniform readback nonempty gap,
    Finset.sum_congr rfl fun S _ => each S, Fintype.sum_pow_mul_eq_add_pow]

/-- Principal menu: the census of mask and chain on the principal frame. -/
theorem theory_count_of_principal (e : Execution Atom State Return) (w : Cost Atom)
    (menu : Menu) (policy : e.GlobalMenu w menu) (uniform : e.Uniform w)
    (readback : e.ReadbackComplete) (nonempty : menu.demands.Nonempty)
    (principal : menu.Principal nonempty) :
    (Set.range (theory (e.model w policy.covered))).ncard =
      (Set.range fun z : Principal.World w (menu.minimum nonempty) =>
        (z.present, PrincipalChain.chain w (menu.minimum nonempty) z)).ncard := by
  have positive := menu.minimum_positive nonempty
  rw [theory_range_eq_image_of_exact (e.model w policy.covered)
      (Principal.model w (menu.minimum nonempty))
      (Principal.Execution.classifier e w menu nonempty policy principal)
      (Principal.Execution.forces_exact e w menu nonempty policy principal uniform),
    (Principal.Execution.classifier_surjective e w menu nonempty policy principal
      readback).range_eq, Set.image_univ]
  exact range_ncard_eq _ _ fun x y => by
    simp only [← sameTheory_iff_theory_eq, PrincipalChain.sameTheory_iff_chain w _ positive,
      Prod.mk.injEq]

/-! ## One atom -/

private theorem unit_finset (A : Finset Unit) : A = ∅ ∨ A = {()} := by
  revert A
  decide

private theorem unit_sum_injective (w : Cost Unit) : Function.Injective w.sum := by
  have weight := w.positive ()
  have single : w.sum {()} = w.weight () := Finset.sum_singleton _ _
  intro A B same
  rcases unit_finset A with rfl | rfl <;> rcases unit_finset B with rfl | rfl
  · rfl
  · rw [w.sum_empty, single] at same
    omega
  · rw [w.sum_empty, single] at same
    omega
  · rfl

/-- One atom, least demand at most the weight: three theories. -/
theorem one_atom_count_of_gap (e : Execution Unit State Return) (w : Cost Unit) (menu : Menu)
    (policy : e.GlobalMenu w menu) (uniform : e.Uniform w) (readback : e.ReadbackComplete)
    (nonempty : menu.demands.Nonempty) (gap : menu.minimum nonempty ≤ w.weight ()) :
    (Set.range (theory (e.model w policy.covered))).ncard = 3 := by
  rw [← minimumGap_unit] at gap
  rw [theory_count_of_distinct_sums e w menu policy uniform readback nonempty gap
    (unit_sum_injective w), Fintype.card_unit, pow_one]

section OneAtom

variable (w : Cost Unit) (d : ℕ)

private theorem none_ne_all : ({∅} : Finset (Finset Unit)) ≠ Finset.univ := by decide

/-- One atom: an option set is `{∅}` or everything. -/
private theorem options_unit (positive : 0 < d) (z : Principal.World w d) :
    PrincipalChain.options w d z = {∅} ∨ PrincipalChain.options w d z = Finset.univ := by
  have empty : ∅ ∈ PrincipalChain.options w d z := by
    simp only [PrincipalChain.options, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.union_empty]
    exact Principal.table_legal w d positive z.member
  by_cases full : {()} ∈ PrincipalChain.options w d z
  · right
    ext T
    simp only [Finset.mem_univ, iff_true]
    rcases unit_finset T with rfl | rfl
    exacts [empty, full]
  · left
    ext T
    rw [Finset.mem_singleton]
    rcases unit_finset T with rfl | rfl
    · exact iff_of_true empty rfl
    · exact iff_of_false full (by decide)

private theorem options_acquired (positive : 0 < d) (z : Principal.World w d)
    (acquired : z.present = {()}) : PrincipalChain.options w d z = Finset.univ := by
  ext T
  simp only [PrincipalChain.options, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  have union : z.present ∪ T = z.present := by
    rw [acquired]
    rcases unit_finset T with rfl | rfl <;> decide
  rw [union]
  exact Principal.table_legal w d positive z.member

/-- A sector at or above the weight affords every set. -/
private theorem options_upper (positive : 0 < d) (z : Principal.World w d)
    (upper : w.weight () ≤ z.sector.val) : PrincipalChain.options w d z = Finset.univ := by
  ext T
  simp only [PrincipalChain.options, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  rw [Principal.boundary_le_iff w d positive]
  have bounded : w.sum (z.present ∪ T) ≤ w.weight () := by
    rcases unit_finset (z.present ∪ T) with h | h <;> rw [h]
    · simp
    · exact (Finset.sum_singleton _ _).le
  exact bounded.trans (upper.trans (Nat.le_add_right _ _))

/-- Sector zero, threshold zero, nothing held: the atom is out of reach. -/
private theorem options_dead (positive : 0 < d) (y : Principal.World w d)
    (sector : y.sector.val = 0) (threshold : y.threshold = 0) (present : y.present = ∅) :
    PrincipalChain.options w d y = {∅} := by
  rcases options_unit w d positive y with h | h
  · exact h
  · exfalso
    have member : ({()} : Finset Unit) ∈ PrincipalChain.options w d y := by
      rw [h]
      exact Finset.mem_univ _
    simp only [PrincipalChain.options, Finset.mem_filter, Finset.mem_univ, true_and, present,
      sector, threshold, Finset.empty_union] at member
    rw [Principal.boundary_le_iff w d positive, Cost.sum, Finset.sum_singleton] at member
    have weight := w.positive ()
    omega

private theorem chain_acquired (positive : 0 < d) (z : Principal.World w d)
    (acquired : z.present = {()}) : PrincipalChain.chain w d z = {Finset.univ} := by
  ext F
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨y, -, mask, rfl⟩
    exact options_acquired w d positive y (mask.trans acquired)
  · rintro rfl
    exact ⟨z, le_rfl, rfl, options_acquired w d positive z acquired⟩

private theorem chain_upper (positive : 0 < d) (z : Principal.World w d)
    (upper : w.weight () ≤ z.sector.val) : PrincipalChain.chain w d z = {Finset.univ} := by
  ext F
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨y, future, -, rfl⟩
    have sector : z.sector = y.sector := future.1
    exact options_upper w d positive y (sector ▸ upper)
  · rintro rfl
    exact ⟨z, le_rfl, rfl, options_upper w d positive z upper⟩

/-- One atom: a chain is a nonempty set of the two option sets. -/
private theorem chain_cases (positive : 0 < d) (z : Principal.World w d) :
    PrincipalChain.chain w d z = {{∅}} ∨ PrincipalChain.chain w d z = {Finset.univ} ∨
      PrincipalChain.chain w d z = {{∅}, Finset.univ} := by
  have within : ∀ F ∈ PrincipalChain.chain w d z, F = {∅} ∨ F = Finset.univ := by
    rintro _ ⟨y, -, -, rfl⟩
    exact options_unit w d positive y
  have self : PrincipalChain.options w d z ∈ PrincipalChain.chain w d z := ⟨z, le_rfl, rfl, rfl⟩
  by_cases low : ({∅} : Finset (Finset Unit)) ∈ PrincipalChain.chain w d z <;>
    by_cases high : (Finset.univ : Finset (Finset Unit)) ∈ PrincipalChain.chain w d z
  · refine Or.inr (Or.inr (Set.ext fun F => ⟨fun member => ?_, ?_⟩))
    · rcases within F member with rfl | rfl
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ rfl
    · rintro (rfl | rfl)
      exacts [low, high]
  · refine Or.inl (Set.ext fun F => ⟨fun member => ?_, ?_⟩)
    · rcases within F member with rfl | rfl
      · rfl
      · exact absurd member high
    · rintro rfl
      exact low
  · refine Or.inr (Or.inl (Set.ext fun F => ⟨fun member => ?_, ?_⟩))
    · rcases within F member with rfl | rfl
      · exact absurd member low
      · rfl
    · rintro rfl
      exact high
  · exfalso
    rcases within _ self with h | h
    · exact low (h ▸ self)
    · exact high (h ▸ self)

/-- The census of one atom below a principal step: four pairs. -/
private theorem one_atom_census (positive : 0 < d) (cheap : w.weight () < d) :
    (Set.range fun z : Principal.World w d => (z.present, PrincipalChain.chain w d z)).ncard =
      4 := by
  have weight := w.positive ()
  have single : w.sum {()} = w.weight () := Finset.sum_singleton _ _
  have zero : Principal.boundary w d 0 ∅ = 0 := Nat.le_zero.mp
    ((Principal.boundary_le_iff w d positive 0 0 ∅).mpr (by simp))
  have one : Principal.boundary w d 0 {()} = 1 := by
    have upper := (Principal.boundary_le_iff w d positive 0 1 {()}).mpr (by omega)
    have lower : ¬ Principal.boundary w d 0 {()} ≤ 0 := fun below =>
      absurd ((Principal.boundary_le_iff w d positive 0 0 {()}).mp below) (by omega)
    omega
  have top : Principal.boundary w d (w.sum {()} % d) ∅ = 0 := Nat.le_zero.mp
    ((Principal.boundary_le_iff w d positive _ 0 ∅).mpr (by simp))
  let low : Principal.Sector w d := ⟨0, Principal.zero_mem_starts w d⟩
  let high : Principal.Sector w d :=
    ⟨w.sum {()} % d, Principal.sum_residue_mem_starts w d {()}⟩
  let dead : Principal.World w d :=
    ⟨low, ∅, 0, (Principal.mem_table_iff w d).mpr ⟨∅, Finset.Subset.refl _, zero⟩⟩
  let fresh : Principal.World w d :=
    ⟨low, ∅, 1, (Principal.mem_table_iff w d).mpr ⟨{()}, Finset.empty_subset _, one⟩⟩
  let held : Principal.World w d :=
    ⟨low, {()}, 1, (Principal.mem_table_iff w d).mpr ⟨{()}, Finset.Subset.refl _, one⟩⟩
  let safe : Principal.World w d :=
    ⟨high, ∅, 0, (Principal.mem_table_iff w d).mpr ⟨∅, Finset.Subset.refl _, top⟩⟩
  have deadOptions : PrincipalChain.options w d dead = {∅} :=
    options_dead w d positive dead rfl rfl rfl
  have deadChain : PrincipalChain.chain w d dead = {{∅}} := by
    ext F
    rw [Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, future, mask, rfl⟩
      have sector : dead.sector = y.sector := future.1
      exact options_dead w d positive y (by rw [← sector]) (Nat.le_zero.mp future.2.2) mask
    · rintro rfl
      exact ⟨dead, le_rfl, rfl, deadOptions⟩
  have freshOptions : PrincipalChain.options w d fresh = Finset.univ := by
    rcases options_unit w d positive fresh with h | h
    · have member : ({()} : Finset Unit) ∈ PrincipalChain.options w d fresh := by
        simp only [PrincipalChain.options, Finset.mem_filter, Finset.mem_univ, true_and]
        change Principal.boundary w d 0 (∅ ∪ {()}) ≤ 1
        rw [Finset.empty_union, one]
      rw [h, Finset.mem_singleton] at member
      exact absurd member (by decide)
    · exact h
  have freshChain : PrincipalChain.chain w d fresh = {{∅}, Finset.univ} := by
    ext F
    constructor
    · rintro ⟨y, -, -, rfl⟩
      rcases options_unit w d positive y with h | h <;> rw [h]
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ rfl
    · rintro (rfl | rfl)
      · exact ⟨dead, ⟨rfl, Finset.Subset.refl _, Nat.zero_le _⟩, rfl, deadOptions⟩
      · exact ⟨fresh, le_rfl, rfl, freshOptions⟩
  have heldChain : PrincipalChain.chain w d held = {Finset.univ} :=
    chain_acquired w d positive held rfl
  have safeChain : PrincipalChain.chain w d safe = {Finset.univ} := by
    apply chain_upper w d positive safe
    change w.weight () ≤ w.sum {()} % d
    rw [single, Nat.mod_eq_of_lt cheap]
  have range : (Set.range fun z : Principal.World w d => (z.present, PrincipalChain.chain w d z)) =
      {((∅ : Finset Unit), ({{∅}} : Set (Finset (Finset Unit)))), (∅, {{∅}, Finset.univ}),
        (∅, {Finset.univ}), ({()}, {Finset.univ})} := by
    ext p
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨z, rfl⟩
      rcases unit_finset z.present with h | h
      · rcases chain_cases w d positive z with c | c | c <;> simp [h, c]
      · simp [h, chain_acquired w d positive z h]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨dead, Prod.ext rfl deadChain⟩
      · exact ⟨fresh, Prod.ext rfl freshChain⟩
      · exact ⟨safe, Prod.ext rfl safeChain⟩
      · exact ⟨held, Prod.ext rfl heldChain⟩
  have masks : (∅ : Finset Unit) ≠ {()} := by decide
  have lowHigh : ({{∅}} : Set (Finset (Finset Unit))) ≠ {{∅}, Finset.univ} := fun h =>
    none_ne_all (Set.mem_singleton_iff.mp ((Set.ext_iff.mp h _).mpr
      (Set.mem_insert_of_mem _ rfl))).symm
  have lowAll : ({{∅}} : Set (Finset (Finset Unit))) ≠ {Finset.univ} := fun h =>
    none_ne_all (Set.singleton_eq_singleton_iff.mp h)
  have bothAll : ({{∅}, Finset.univ} : Set (Finset (Finset Unit))) ≠ {Finset.univ} := fun h =>
    none_ne_all (Set.mem_singleton_iff.mp ((Set.ext_iff.mp h _).mp (Set.mem_insert _ _)))
  rw [range, Set.ncard_insert_of_notMem _ (Set.toFinite _),
    Set.ncard_insert_of_notMem _ (Set.toFinite _), Set.ncard_pair]
  · simp [masks]
  · simp [bothAll, masks]
  · simp [lowHigh, lowAll, masks]

end OneAtom

/-- One atom cheaper than the single step of a principal menu: four theories. -/
theorem one_atom_count_of_principal (e : Execution Unit State Return) (w : Cost Unit)
    (menu : Menu) (policy : e.GlobalMenu w menu) (uniform : e.Uniform w)
    (readback : e.ReadbackComplete) (nonempty : menu.demands.Nonempty)
    (principal : menu.Principal nonempty) (cheap : w.weight () < menu.minimum nonempty) :
    (Set.range (theory (e.model w policy.covered))).ncard = 4 := by
  rw [theory_count_of_principal e w menu policy uniform readback nonempty principal]
  exact one_atom_census w _ (menu.minimum_positive nonempty) cheap

end Minerva.Experiments.WeightedFrames

/-- info: 'Minerva.Experiments.WeightedFrames.theory_eq_iff_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.theory_eq_iff_chain

/-- info: 'Minerva.Experiments.WeightedFrames.chain_complete_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.chain_complete_iff

/-- info: 'Minerva.Experiments.WeightedFrames.theory_count_eq_chain_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.theory_count_eq_chain_count

/-- info: 'Minerva.Experiments.WeightedFrames.theory_count_of_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.theory_count_of_gap

/-- info: 'Minerva.Experiments.WeightedFrames.theory_count_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.theory_count_le

/-- info: 'Minerva.Experiments.WeightedFrames.theory_count_of_distinct_sums' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.theory_count_of_distinct_sums

/-- info: 'Minerva.Experiments.WeightedFrames.theory_count_of_principal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.theory_count_of_principal

/-- info: 'Minerva.Experiments.WeightedFrames.one_atom_count_of_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.one_atom_count_of_gap

/-- info: 'Minerva.Experiments.WeightedFrames.one_atom_count_of_principal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.one_atom_count_of_principal
