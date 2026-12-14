import Minerva.Intuit.WeightedObserver.Principal.Realization
import Minerva.Intuit.FiniteFuture

/-! # Theories of the principal observer frame: mask and option chain

The question. The principal observer frame `Principal.World w d` is exact for
principal menus but not logically reduced. Which worlds have the same theory?

What the module owns. A bisimulation lemma for any model
(`sameTheory_of_bisimulation`), the zigzag of equal theories under finite cones
(`sameTheory_forth`), `options` (the sets of atoms some future world holds
together), `chain` (the option sets of the futures with the same mask), and
`sameTheory_iff_chain`: two worlds have the same theory iff they have the same
mask and the same chain.

Non-claims. No count in closed form. No execution; `TheoryCount` transfers the
result along the landed classifier. -/

namespace Minerva.Experiments.WeightedFrames

open MinervaOrder.Intuitionistic
open Minerva.Intuit
open Minerva.Intuit.WeightedObserver

universe u a

section Bisimulation

variable {Atom : Type a} {W : Type u} [Preorder W]

/-- A symmetric relation that preserves atoms and lifts futures preserves
every formula. -/
theorem sameTheory_of_bisimulation (M : Model W Atom) (R : W → W → Prop)
    (symm : ∀ x y, R x y → R y x)
    (atoms : ∀ x y a, R x y → M.Forces x (.atom a) → M.Forces y (.atom a))
    (forth : ∀ x y x', R x y → x ≤ x' → ∃ y', y ≤ y' ∧ R x' y')
    {x y : W} (related : R x y) : SameTheory M M x y := by
  intro φ
  induction φ generalizing x y with
  | atom a => exact ⟨atoms x y a related, atoms y x a (symm x y related)⟩
  | bot => exact Iff.rfl
  | and φ ψ ihφ ihψ => exact and_congr (ihφ related) (ihψ related)
  | or φ ψ ihφ ihψ => exact or_congr (ihφ related) (ihψ related)
  | imp φ ψ ihφ ihψ =>
      -- One direction serves both, by symmetry.
      have lift : ∀ x y, R x y → M.Forces x (.imp φ ψ) → M.Forces y (.imp φ ψ) := by
        intro x y relation forced z future antecedent
        obtain ⟨z₁, later, relation₁⟩ := forth y x z (symm x y relation) future
        exact (ihψ relation₁).mpr (forced z₁ later ((ihφ relation₁).mp antecedent))
      exact ⟨lift x y related, lift y x (symm x y related)⟩

/-- With finite cones, equality of theories lifts futures. -/
theorem sameTheory_forth (M : Model W Atom) (finite : ∀ x : W, (Set.Ici x).Finite)
    {x y x' : W} (same : SameTheory M M x y) (future : x ≤ x') :
    ∃ y', y ≤ y' ∧ SameTheory M M x' y' := by
  have included : theory M y ⊆ theory M x' := fun φ forced =>
    M.forces_mono φ future ((same φ).mpr forced)
  obtain ⟨y₁, later, same₁⟩ :=
    (theory_subset_iff_future_sameTheory M M y x' (finite y)).mp included
  exact ⟨y₁, later, fun φ => (same₁ φ).symm⟩

end Bisimulation

namespace PrincipalChain

variable {Atom : Type*} [Fintype Atom] [DecidableEq Atom] (w : Cost Atom) (d : ℕ)

/-- The sets of atoms that some future of `x` holds together. -/
def options (x : Principal.World w d) : Finset (Finset Atom) :=
  Finset.univ.filter fun T =>
    Principal.boundary w d x.sector.val (x.present ∪ T) ≤ x.threshold

/-- The option sets of the futures of `x` with the mask of `x`. -/
def chain (x : Principal.World w d) : Set (Finset (Finset Atom)) :=
  {F | ∃ y : Principal.World w d, x ≤ y ∧ y.present = x.present ∧ options w d y = F}

theorem mem_options_iff (positive : 0 < d) (x : Principal.World w d) (T : Finset Atom) :
    T ∈ options w d x ↔ ∃ y : Principal.World w d, x ≤ y ∧ T ⊆ y.present := by
  constructor
  · intro member
    refine ⟨⟨x.sector, x.present ∪ T, Principal.boundary w d x.sector.val (x.present ∪ T),
      Principal.boundary_mem_table w d x.sector (x.present ∪ T)⟩,
      ⟨rfl, Finset.subset_union_left, (Finset.mem_filter.mp member).2⟩,
      Finset.subset_union_right⟩
  · rintro ⟨y, ⟨sector, nested, below⟩, contained⟩
    have bound := Principal.boundary_mono w d positive x.sector.val
      (Finset.union_subset nested contained)
    have legal := Principal.table_legal w d positive y.member
    rw [← sector] at legal
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ T, bound.trans (legal.trans below)⟩

/-! Forward direction: theories fix mask, options and chain. -/

private theorem present_eq_of_sameTheory {x y : Principal.World w d}
    (same : SameTheory (Principal.model w d) (Principal.model w d) x y) :
    x.present = y.present :=
  Finset.ext fun a =>
    ((Principal.atom_iff w d x a).symm.trans (same (.atom a))).trans (Principal.atom_iff w d y a)

private theorem finite_cones (x : Principal.World w d) : (Set.Ici x).Finite :=
  Set.toFinite _

private theorem options_subset_of_sameTheory (positive : 0 < d) {x y : Principal.World w d}
    (same : SameTheory (Principal.model w d) (Principal.model w d) x y) :
    options w d x ⊆ options w d y := by
  intro T member
  obtain ⟨x₁, future, contained⟩ := (mem_options_iff w d positive x T).mp member
  obtain ⟨y₁, later, same₁⟩ :=
    sameTheory_forth (Principal.model w d) (finite_cones w d) same future
  rw [present_eq_of_sameTheory w d same₁] at contained
  exact (mem_options_iff w d positive y T).mpr ⟨y₁, later, contained⟩

private theorem chain_subset_of_sameTheory (positive : 0 < d) {x y : Principal.World w d}
    (same : SameTheory (Principal.model w d) (Principal.model w d) x y) :
    chain w d x ⊆ chain w d y := by
  rintro F ⟨x₁, future, mask, rfl⟩
  obtain ⟨y₁, later, same₁⟩ :=
    sameTheory_forth (Principal.model w d) (finite_cones w d) same future
  refine ⟨y₁, later, ?_, ?_⟩
  · rw [← present_eq_of_sameTheory w d same₁, mask, present_eq_of_sameTheory w d same]
  · exact Finset.Subset.antisymm
      (options_subset_of_sameTheory w d positive fun φ => (same₁ φ).symm)
      (options_subset_of_sameTheory w d positive same₁)

/-! Backward direction: mask and chain form a bisimulation. -/

/-- The world with a smaller mask, same sector and threshold. -/
private def lower (z : Principal.World w d) (S : Finset Atom) (nested : S ⊆ z.present) :
    Principal.World w d :=
  ⟨z.sector, S, z.threshold, Principal.table_antitone w d nested z.member⟩

/-- The world with a legal larger mask and the floored threshold. -/
private def raise (z : Principal.World w d) (T : Finset Atom)
    (legal : Principal.boundary w d z.sector.val T ≤ z.threshold) : Principal.World w d :=
  ⟨z.sector, T, Principal.floor w d z.sector T z.threshold legal,
    Principal.floor_mem w d z.sector T z.threshold legal⟩

private theorem options_mono {u v : Principal.World w d} (sector : u.sector = v.sector)
    (present : u.present = v.present) (below : u.threshold ≤ v.threshold) :
    options w d u ⊆ options w d v := by
  intro T member
  have bound := (Finset.mem_filter.mp member).2
  rw [sector, present] at bound
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ T, bound.trans below⟩

/-- Same sector and mask: options determine the threshold. -/
private theorem threshold_le_of_options {u v : Principal.World w d}
    (sector : u.sector = v.sector) (present : u.present = v.present)
    (included : options w d u ⊆ options w d v) : u.threshold ≤ v.threshold := by
  obtain ⟨U, nested, equal⟩ := (Principal.mem_table_iff w d).mp u.member
  have member : U ∈ options w d u := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ U, ?_⟩
    rw [Finset.union_eq_right.mpr nested, equal]
  have bound := (Finset.mem_filter.mp (included member)).2
  rwa [← present, Finset.union_eq_right.mpr nested, ← sector, equal] at bound

/-- A world whose threshold cuts the table of `T` as `a` does has the options
of `a` above `T`. -/
private theorem options_restrict {a z : Principal.World w d} {T : Finset Atom}
    (sector : z.sector = a.sector) (present : z.present = T) (nested : a.present ⊆ T)
    (cut : ∀ v ∈ Principal.table w d z.sector T, v ≤ z.threshold ↔ v ≤ a.threshold) :
    options w d z = Finset.univ.filter fun U => T ∪ U ∈ options w d a := by
  ext U
  simp only [options, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [present, ← Finset.union_assoc, Finset.union_eq_right.mpr nested, ← sector]
  exact cut _ ((Principal.mem_table_iff w d).mpr ⟨T ∪ U, Finset.subset_union_left, rfl⟩)

/-- One inclusion of chains; both directions of `chain_forth` use it. -/
private theorem chain_subset_restrict (positive : 0 < d)
    {x y a b x₁ y₁ : Principal.World w d}
    (present : x.present = y.present) (chains : chain w d x ⊆ chain w d y)
    (above : x ≤ a) (mask : a.present = x.present)
    (beside : y ≤ b) (maskb : b.present = y.present) (same : options w d b = options w d a)
    (sectorx : x₁.sector = a.sector) (nested : a.present ⊆ x₁.present)
    (belowx : x₁.threshold ≤ a.threshold)
    (sectory : y₁.sector = b.sector) (presenty : y₁.present = x₁.present)
    (belowy : ∀ v ∈ Principal.table w d y₁.sector y₁.present,
      v ≤ b.threshold → v ≤ y₁.threshold) :
    chain w d x₁ ⊆ chain w d y₁ := by
  rintro F ⟨z, future, maskz, rfl⟩
  have inner : a.present ⊆ z.present := maskz ▸ nested
  have zsector : z.sector = a.sector := future.1.symm.trans sectorx
  have early : x ≤ lower w d z a.present inner :=
    ⟨above.1.trans zsector.symm, mask.symm.subset,
      future.2.2.trans (belowx.trans above.2.2)⟩
  obtain ⟨q, later, maskq, equal⟩ := chains ⟨_, early, mask, rfl⟩
  have qsector : q.sector = b.sector := later.1.symm.trans beside.1
  have sub : options w d q ⊆ options w d b := by
    rw [equal, same]
    exact options_mono w d zsector rfl (future.2.2.trans belowx)
  have qb := threshold_le_of_options w d qsector (maskq.trans maskb.symm) sub
  have qz : q.present ⊆ z.present := by rw [maskq, ← present, ← mask]; exact inner
  have top : z.present ∈ options w d q := by
    rw [equal]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    show Principal.boundary w d z.sector.val (a.present ∪ z.present) ≤ z.threshold
    rw [Finset.union_eq_right.mpr inner]
    exact Principal.table_legal w d positive z.member
  have legal : Principal.boundary w d q.sector.val z.present ≤ q.threshold := by
    have bound := (Finset.mem_filter.mp top).2
    rwa [Finset.union_eq_right.mpr qz] at bound
  have zy : z.present = y₁.present := maskz.trans presenty.symm
  have floored : Principal.floor w d q.sector z.present q.threshold legal ≤ y₁.threshold := by
    apply belowy _ _ ((Principal.floor_le w d _ _ _ legal).trans qb)
    rw [sectory, ← qsector, ← zy]
    exact Principal.floor_mem w d _ _ _ legal
  refine ⟨raise w d q z.present legal, ⟨sectory.trans qsector.symm, zy.symm.subset, floored⟩,
    zy, ?_⟩
  rw [options_restrict w d (a := q) (z := raise w d q z.present legal) (T := z.present)
      rfl rfl qz (fun v member => Principal.floor_table_iff w d legal member),
    options_restrict w d (a := lower w d z a.present inner) (z := z) (T := z.present)
      rfl rfl inner (fun _ _ => Iff.rfl), equal]

private theorem chain_forth (positive : 0 < d) {x y x₁ : Principal.World w d}
    (related : x.present = y.present ∧ chain w d x = chain w d y) (future : x ≤ x₁) :
    ∃ y₁, y ≤ y₁ ∧ x₁.present = y₁.present ∧ chain w d x₁ = chain w d y₁ := by
  obtain ⟨present, chains⟩ := related
  have early : x ≤ lower w d x₁ x.present future.2.1 :=
    ⟨future.1, Finset.Subset.refl _, future.2.2⟩
  obtain ⟨q, later, maskq, equal⟩ :
      options w d (lower w d x₁ x.present future.2.1) ∈ chain w d y := by
    rw [← chains]
    exact ⟨_, early, rfl, rfl⟩
  have qx : q.present ⊆ x₁.present := by rw [maskq, ← present]; exact future.2.1
  have top : x₁.present ∈ options w d q := by
    rw [equal]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    show Principal.boundary w d x₁.sector.val (x.present ∪ x₁.present) ≤ x₁.threshold
    rw [Finset.union_eq_right.mpr future.2.1]
    exact Principal.table_legal w d positive x₁.member
  have legal : Principal.boundary w d q.sector.val x₁.present ≤ q.threshold := by
    have bound := (Finset.mem_filter.mp top).2
    rwa [Finset.union_eq_right.mpr qx] at bound
  refine ⟨raise w d q x₁.present legal,
    ⟨later.1, present ▸ future.2.1, (Principal.floor_le w d _ _ _ legal).trans later.2.2⟩,
    rfl, Set.Subset.antisymm ?_ ?_⟩
  · exact chain_subset_restrict w d positive present chains.subset early rfl later maskq equal
      rfl future.2.1 le_rfl rfl rfl
      (fun v member => (Principal.floor_table_iff w d legal member).mpr)
  · exact chain_subset_restrict w d positive present.symm chains.symm.subset later maskq
      early rfl equal.symm rfl qx (Principal.floor_le w d _ _ _ legal) rfl rfl
      (fun _ _ below => below)

/-- Mask and chain are a complete invariant of the theory. -/
theorem sameTheory_iff_chain (positive : 0 < d) (x y : Principal.World w d) :
    SameTheory (Principal.model w d) (Principal.model w d) x y ↔
      x.present = y.present ∧ chain w d x = chain w d y := by
  constructor
  · intro same
    exact ⟨present_eq_of_sameTheory w d same, Set.Subset.antisymm
      (chain_subset_of_sameTheory w d positive same)
      (chain_subset_of_sameTheory w d positive fun φ => (same φ).symm)⟩
  · intro related
    refine sameTheory_of_bisimulation (Principal.model w d)
      (fun x y => x.present = y.present ∧ chain w d x = chain w d y)
      (fun _ _ relation => ⟨relation.1.symm, relation.2.symm⟩) ?_ ?_ related
    · intro x y a relation forced
      rw [Principal.atom_iff, ← relation.1]
      exact (Principal.atom_iff w d x a).mp forced
    · intro x y x₁ relation future
      obtain ⟨y₁, later, present, chains⟩ := chain_forth w d positive relation future
      exact ⟨y₁, later, present, chains⟩

end PrincipalChain

end Minerva.Experiments.WeightedFrames

/-- info: 'Minerva.Experiments.WeightedFrames.sameTheory_of_bisimulation' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.sameTheory_of_bisimulation

/-- info: 'Minerva.Experiments.WeightedFrames.sameTheory_forth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.sameTheory_forth

/-- info: 'Minerva.Experiments.WeightedFrames.PrincipalChain.mem_options_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.PrincipalChain.mem_options_iff

/-- info: 'Minerva.Experiments.WeightedFrames.PrincipalChain.sameTheory_iff_chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.PrincipalChain.sameTheory_iff_chain
