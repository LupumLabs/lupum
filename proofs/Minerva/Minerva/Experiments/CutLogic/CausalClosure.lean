import Minerva.Experiments.CutLogic.Branching
import Mathlib.Data.Fintype.Sort
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Causal closure from independent process prefixes

, Lemma 2.2. The disjoint sum of the fibers of a chain cover retains the order within
each process. Closing its cuts under all causal predecessors gives a p-morphism onto the
original cut frame. An original cut determines the back witness by taking its events in the
disjoint sum.

The cuts of a disjoint sum are a product of cuts of the summands. A finite chain with `k`
events has `k + 1` cuts, including the empty cut. Thus at each `N`, validity on finite
`N`-chain-covered histories agrees with validity on products of `N` finite nonempty chains.
-/

namespace Minerva.Experiments.CutLogic.CausalClosure

open MinervaOrder.Intuitionistic MinervaOrder.ResidualReindexing MinervaOrder.WorldReindexing

universe u v

/-- The cuts of a disjoint sum are the tuples of cuts in its summands. -/
def lowerSetSigmaIso {ι : Type v} {A : ι → Type u} [∀ i, Preorder (A i)] :
    LowerSet (Σ i, A i) ≃o (∀ i, LowerSet (A i)) where
  toFun S i := ⟨{e | Sigma.mk i e ∈ S}, fun _ _ h => S.lower (Sigma.mk_le_mk_iff.mpr h)⟩
  invFun S := ⟨{e | e.2 ∈ S e.1}, by
    rintro _ _ ⟨i, a, b, h⟩ hb
    exact (S i).lower h hb⟩
  left_inv S := SetLike.ext fun ⟨i, e⟩ => Iff.rfl
  right_inv S := funext fun i => SetLike.ext fun e => Iff.rfl
  map_rel_iff' := by
    intro S T
    constructor
    · intro below e he
      exact below e.1 (a := e.2) he
    · intro below i e he
      exact below (a := ⟨i, e⟩) he

section Closure

variable {E : Type u} [PartialOrder E] {N : ℕ}

/-- A process's events, still in causal order. -/
abbrev ChainFiber (chain : E → Fin N) (i : Fin N) := {e : E // chain e = i}

/-- The same events, with only within-process comparisons. -/
abbrev Separated (chain : E → Fin N) := Σ i, ChainFiber chain i

/-- Reinstating the causal comparisons is monotone on events. -/
def eventOf (chain : E → Fin N) : Separated chain →o E where
  toFun := Equiv.sigmaFiberEquiv chain
  monotone' := by
    rintro _ _ ⟨_, _, _, h⟩
    exact h

/-- Restore causal predecessors to a tuple of process prefixes. -/
def close (chain : E → Fin N) : LowerSet (Separated chain) →o LowerSet E :=
  OrderHomClass.toOrderHom (lowerMap (eventOf chain))

/-- Read a causal cut in the order with cross-process comparisons removed. -/
def restrict (chain : E → Fin N) : LowerSet E →o LowerSet (Separated chain) :=
  lowerComap (eventOf chain)

@[simp] theorem close_restrict (chain : E → Fin N) (X : LowerSet E) :
    close chain (restrict chain X) = X := by
  refine le_antisymm ((lowerMap_galoisConnection (eventOf chain)).l_u_le X) ?_
  intro e he
  exact (mem_lowerMap (eventOf chain) (restrict chain X) e).mpr ⟨⟨chain e, e, rfl⟩, he, le_rfl⟩

/-- The preimage of a desired causal cut is a back witness above the given prefix tuple. -/
theorem close_upLift (chain : E → Fin N) : UpLift (close chain) := by
  intro S X below
  exact ⟨restrict chain X, (lowerMap_galoisConnection (eventOf chain) S X).mp below,
    close_restrict chain X⟩

theorem close_surjective (chain : E → Fin N) : Function.Surjective (close chain) :=
  fun X => ⟨restrict chain X, close_restrict chain X⟩

/-- Causal closure is a surjective p-morphism. -/
theorem isImage_separated (chain : E → Fin N) :
    IsImage (LowerSet (Separated chain)) (LowerSet E) :=
  ⟨close chain, close_upLift chain, close_surjective chain⟩

/-- The original cut frame is an image of the product of the process prefix orders. -/
theorem isImage_prefixes (chain : E → Fin N) :
    IsImage (∀ i, LowerSet (ChainFiber chain i)) (LowerSet E) :=
  (IsImage.of_orderIso lowerSetSigmaIso.symm).trans (isImage_separated chain)

/-- A causal comparison across two processes identifies distinct cuts of the disjoint sum. -/
theorem not_injective_close_of_cross_chain (chain : E → Fin N) {x y : E}
    (cause : x ≤ y) (different : chain x ≠ chain y) : ¬ Function.Injective (close chain) := by
  let tagged (e : E) : Separated chain := ⟨chain e, e, rfl⟩
  intro injective
  have equal : restrict chain (LowerSet.Iic y) = LowerSet.Iic (tagged y) := injective (calc
    close chain (restrict chain (LowerSet.Iic y)) = LowerSet.Iic y := close_restrict chain _
    _ = close chain (LowerSet.Iic (tagged y)) := (lowerMap_Iic (eventOf chain) (tagged y)).symm)
  have present : tagged x ∈ restrict chain (LowerSet.Iic y) := cause
  rw [equal] at present
  exact different (Sigma.le_def.mp (LowerSet.mem_Iic_iff.mp present)).choose

/-- With one event on each of two processes and `0 ≤ 1`, requesting event `1` already
adds event `0`. -/
theorem close_dependent_pair_not_injective :
    ¬ Function.Injective (close (id : Fin 2 → Fin 2)) :=
  not_injective_close_of_cross_chain id (x := 0) (y := 1) (by decide) (by decide)

end Closure

section Grids

private def finPrefix {k : ℕ} (p : Fin (k + 1)) : LowerSet (Fin k) :=
  ⟨{e | e.val < p.val}, fun _ _ below mem => Nat.lt_of_le_of_lt below mem⟩

/-- The `k + 1` possible prefix lengths order the cuts of a `k`-event chain. -/
noncomputable def finPrefixIso (k : ℕ) : Fin (k + 1) ≃o LowerSet (Fin k) := by
  refine RelIso.ofSurjective (OrderEmbedding.ofMapLEIff finPrefix fun p q => ?_) ?_
  · constructor
    · intro below
      refine le_of_not_gt fun hqp => ?_
      have qLtK : q.val < k := Nat.lt_of_lt_of_le hqp (Nat.le_of_lt_succ p.isLt)
      have mem : (⟨q.val, qLtK⟩ : Fin k) ∈ finPrefix p := hqp
      exact Nat.lt_irrefl q.val (below mem)
    · exact fun below _ mem => Nat.lt_of_lt_of_le mem below
  · intro X
    rcases X.lower.eq_univ_or_Iio with full | ⟨a, proper⟩
    · refine ⟨Fin.last k, SetLike.coe_injective ?_⟩
      change (finPrefix (Fin.last k) : Set (Fin k)) = (X : Set (Fin k))
      rw [full]
      exact Set.eq_univ_of_forall fun e => e.isLt
    · refine ⟨⟨a.val, Nat.lt_succ_of_lt a.isLt⟩, SetLike.coe_injective ?_⟩
      change ((finPrefix (k := k) ⟨a.val, _⟩ : LowerSet (Fin k)) : Set (Fin k)) = (X : Set (Fin k))
      rw [proper]
      rfl

private def piOrderIso {ι : Type*} {A : ι → Type*} {B : ι → Type*}
    [∀ i, LE (A i)] [∀ i, LE (B i)] (e : ∀ i, A i ≃o B i) :
    (∀ i, A i) ≃o (∀ i, B i) where
  toEquiv := Equiv.piCongrRight fun i => (e i).toEquiv
  map_rel_iff' := forall_congr' fun i => (e i).map_rel_iff'

variable {E : Type u} [PartialOrder E] [Finite E] {N : ℕ} {chain : E → Fin N}

private noncomputable def chainFiberFinIso (cover : ChainCover chain) (i : Fin N) :
    ChainFiber chain i ≃o Fin (Nat.card (ChainFiber chain i)) := by
  letI : LinearOrder (ChainFiber chain i) :=
    { (inferInstance : PartialOrder (ChainFiber chain i)) with
      le_total := fun a b => cover a b (a.property.trans b.property.symm)
      toDecidableLE := Classical.decRel _ }
  letI := Fintype.ofFinite (ChainFiber chain i)
  exact (monoEquivOfFin _ Nat.card_eq_fintype_card.symm).symm

/-- After removing cross-process comparisons, each coordinate records its prefix length. -/
noncomputable def separatedIsoGrid (cover : ChainCover chain) :
    LowerSet (Separated chain) ≃o (∀ i, Fin (Nat.card (ChainFiber chain i) + 1)) :=
  lowerSetSigmaIso.trans (piOrderIso fun i =>
    (LowerSet.map (chainFiberFinIso cover i)).trans (finPrefixIso _).symm)

/-- A finite chain-covered cut frame is an image of a grid with one axis per process. -/
theorem isImage_grid_lowerSet (cover : ChainCover chain) :
    IsImage (∀ i, Fin (Nat.card (ChainFiber chain i) + 1)) (LowerSet E) :=
  (IsImage.of_orderIso (separatedIsoGrid cover).symm).trans (isImage_separated chain)

/-- Every grid is the cut frame of independent processes with the specified event counts. -/
noncomputable def independentCutsIsoGrid (k : Fin N → ℕ) :
    LowerSet (Σ i, Fin (k i)) ≃o (∀ i, Fin (k i + 1)) :=
  lowerSetSigmaIso.trans (piOrderIso fun i => (finPrefixIso (k i)).symm)

/-- At fixed `N`, the class of finite cut frames with `N` process labels has the same
intuitionistic validity as the products of `N` finite nonempty chains. The quantifiers include
empty processes and `N = 0`. -/
theorem valid_chainCover_iff_valid_grids {Atom : Type v} (N : ℕ) (φ : Formula Atom) :
    (∀ (E : Type) [PartialOrder E] [Finite E] (chain : E → Fin N),
      ChainCover chain → Valid (LowerSet E) φ) ↔
    ∀ k : Fin N → ℕ, Valid (∀ i, Fin (k i + 1)) φ := by
  constructor
  · intro histories k
    have cover : ChainCover (Sigma.fst : (Σ i, Fin (k i)) → Fin N) := by
      rintro ⟨i, a⟩ ⟨j, b⟩ (same : i = j)
      subst j
      exact (le_total a b).imp Sigma.mk_le_mk_iff.mpr Sigma.mk_le_mk_iff.mpr
    exact (valid_congr_orderIso (independentCutsIsoGrid k)).mp (histories _ Sigma.fst cover)
  · intro grids E _ _ chain cover
    exact Valid.of_isImage (isImage_grid_lowerSet cover) (grids fun i => Nat.card (ChainFiber chain i))

end Grids

end Minerva.Experiments.CutLogic.CausalClosure

/-- info: 'Minerva.Experiments.CutLogic.CausalClosure.lowerSetSigmaIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.CausalClosure.lowerSetSigmaIso

/-- info: 'Minerva.Experiments.CutLogic.CausalClosure.eventOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.CausalClosure.eventOf

/-- info: 'Minerva.Experiments.CutLogic.CausalClosure.close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.CausalClosure.close

/-- info: 'Minerva.Experiments.CutLogic.CausalClosure.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.CausalClosure.restrict

/-- info: 'Minerva.Experiments.CutLogic.CausalClosure.close_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.CausalClosure.close_restrict

/-- info: 'Minerva.Experiments.CutLogic.CausalClosure.close_upLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.CausalClosure.close_upLift

/-- info: 'Minerva.Experiments.CutLogic.CausalClosure.close_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.CausalClosure.close_surjective

/-- info: 'Minerva.Experiments.CutLogic.CausalClosure.isImage_separated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.CausalClosure.isImage_separated

/-- info: 'Minerva.Experiments.CutLogic.CausalClosure.isImage_prefixes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.CausalClosure.isImage_prefixes

/-- info: 'Minerva.Experiments.CutLogic.CausalClosure.not_injective_close_of_cross_chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.CausalClosure.not_injective_close_of_cross_chain

/-- info: 'Minerva.Experiments.CutLogic.CausalClosure.close_dependent_pair_not_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.CausalClosure.close_dependent_pair_not_injective

/-- info: 'Minerva.Experiments.CutLogic.CausalClosure.finPrefixIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.CausalClosure.finPrefixIso

/-- info: 'Minerva.Experiments.CutLogic.CausalClosure.separatedIsoGrid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.CausalClosure.separatedIsoGrid

/-- info: 'Minerva.Experiments.CutLogic.CausalClosure.isImage_grid_lowerSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.CausalClosure.isImage_grid_lowerSet

/-- info: 'Minerva.Experiments.CutLogic.CausalClosure.independentCutsIsoGrid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.CausalClosure.independentCutsIsoGrid

/-- info: 'Minerva.Experiments.CutLogic.CausalClosure.valid_chainCover_iff_valid_grids' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.CausalClosure.valid_chainCover_iff_valid_grids
