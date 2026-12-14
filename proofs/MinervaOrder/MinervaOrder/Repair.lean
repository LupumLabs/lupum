/- The repair calculus: a typed cut embedding with both adjoints.

This module holds the order-level core accepted verdict. The
carrier of closed cuts `C` is a separate type from the possession carrier
`H`. One bundled value carries the order embedding and the two Galois
connections `hull ⊣ embed ⊣ core`. Everything else is derived: the
endomaps `inside` and `close`, their adjunction `close ⊣ inside`, the
common fixed points, and the two universal one-sided repairs.

The one-sided defects are fact-valued and carry qualified names. This
module exports no `boundary`. The sup-partition of the repair band holds
in any generalized co-Heyting carrier; disjointness of the two defects is
a Boolean fact and takes the stronger typeclass. That split is the
claim-versus-fact distinction made structural.

The residual bridge section proves the two adapter laws between the
claim-valued cut residual and the fact-valued set difference. The claim
is the hull of the owed facts; the owed facts are the embedded claim
without the creditor facts. The two values are never identified.

The station-chain section instantiates the adjunction on one positive
counter chain and adapts the defects to the shared `FiniteSupport`
authority: the deletion defect's cardinality is `excess`, and the repair
band is the floor-to-high-water interval. `chainResidual` is the
one-station spelling of the vector residual; its span lemmas are the
concrete owed-set reconstruction consumed by the extraction lane.

Non-claims: no intrinsic co-Heyting boundary, no topology, no rough-set
or mixed-repair layer, and no dynamic ledger. Those remain separately
typed under R-178 and the decision. -/
import MinervaOrder.FiniteSupport

namespace MinervaOrder

namespace Repair

/-! ## The typed cut adjunction -/

/-- A closed-cut carrier embedded in a possession carrier, with both
    repairs. `hull` is the least cut above a state, `core` the greatest
    cut below it. The embedding keeps arbitrary states out of cut
    positions by type. -/
structure CutAdjunction (H : Type*) (C : Type*)
    [PartialOrder H] [PartialOrder C] where
  /-- The order embedding of closed cuts into possession states. -/
  embed : C ↪o H
  /-- The least cut above a state; concretely the high water. -/
  hull : H → C
  /-- The greatest cut below a state; concretely the floor. -/
  core : H → C
  /-- `hull` is left adjoint to the embedding. -/
  hull_gc : GaloisConnection hull ⇑embed
  /-- `core` is right adjoint to the embedding. -/
  core_gc : GaloisConnection ⇑embed core

variable {H C : Type*} [PartialOrder H] [PartialOrder C]
variable (A : CutAdjunction H C)

namespace CutAdjunction

/-- The least closed state above a possession state. -/
def close (state : H) : H := A.embed (A.hull state)

/-- The greatest closed state below a possession state. -/
def inside (state : H) : H := A.embed (A.core state)

/-- Membership in the image of the embedding: the fixed points shared by
    `inside` and `close`. -/
def IsClosed (state : H) : Prop := ∃ cut : C, A.embed cut = state

theorem hull_mono : Monotone A.hull := A.hull_gc.monotone_l

theorem core_mono : Monotone A.core := A.core_gc.monotone_u

/-- The left retraction: `hull` undoes the embedding exactly. -/
theorem hull_embed (cut : C) : A.hull (A.embed cut) = cut :=
  le_antisymm (A.hull_gc.l_le le_rfl)
    (A.embed.le_iff_le.mp (A.hull_gc.le_u_l (A.embed cut)))

/-- The right retraction: `core` undoes the embedding exactly. -/
theorem core_embed (cut : C) : A.core (A.embed cut) = cut :=
  le_antisymm (A.embed.le_iff_le.mp (A.core_gc.l_u_le (A.embed cut)))
    (A.core_gc.le_u le_rfl)

theorem inside_le (state : H) : A.inside state ≤ state :=
  A.core_gc.l_u_le state

theorem le_close (state : H) : state ≤ A.close state :=
  A.hull_gc.le_u_l state

/-- The cut interval: the floor never exceeds the high water. -/
theorem core_le_hull (state : H) : A.core state ≤ A.hull state :=
  A.embed.le_iff_le.mp ((A.inside_le state).trans (A.le_close state))

theorem inside_mono : Monotone (A.inside : H → H) :=
  A.embed.monotone.comp A.core_mono

theorem close_mono : Monotone (A.close : H → H) :=
  A.embed.monotone.comp A.hull_mono

@[simp] theorem inside_inside (state : H) :
    A.inside (A.inside state) = A.inside state := by
  unfold inside
  rw [core_embed]

@[simp] theorem close_close (state : H) :
    A.close (A.close state) = A.close state := by
  unfold close
  rw [hull_embed]

@[simp] theorem inside_close (state : H) :
    A.inside (A.close state) = A.close state := by
  unfold inside close
  rw [core_embed]

@[simp] theorem close_inside (state : H) :
    A.close (A.inside state) = A.inside state := by
  unfold inside close
  rw [hull_embed]

/-- The derived endomap adjunction, a theorem rather than an axiom:
    `close ⊣ inside` on the possession carrier. -/
theorem close_inside_gc : GaloisConnection (A.close : H → H) A.inside :=
  fun state target =>
    (A.core_gc (A.hull state) target).trans (A.hull_gc state (A.core target))

theorem isClosed_inside (state : H) : A.IsClosed (A.inside state) :=
  ⟨A.core state, rfl⟩

theorem isClosed_close (state : H) : A.IsClosed (A.close state) :=
  ⟨A.hull state, rfl⟩

/-- Fixed-point recognition through the interior. -/
theorem isClosed_iff_inside_eq (state : H) :
    A.IsClosed state ↔ A.inside state = state := by
  constructor
  · rintro ⟨cut, rfl⟩
    unfold inside
    rw [core_embed]
  · intro fixed
    exact fixed ▸ A.isClosed_inside state

/-- Fixed-point recognition through the closure. -/
theorem isClosed_iff_close_eq (state : H) :
    A.IsClosed state ↔ A.close state = state := by
  constructor
  · rintro ⟨cut, rfl⟩
    unfold close
    rw [hull_embed]
  · intro fixed
    exact fixed ▸ A.isClosed_close state

/-- The greatest-repair universal property: a cut reaches a state exactly
    when it reaches its interior. -/
theorem embed_le_inside_iff (cut : C) (state : H) :
    A.embed cut ≤ A.inside state ↔ A.embed cut ≤ state := by
  constructor
  · intro below
    exact below.trans (A.inside_le state)
  · intro below
    exact A.embed.monotone (A.core_gc.le_u below)

/-- The least-repair universal property: a state falls under a cut
    exactly when its closure does. -/
theorem close_le_embed_iff (state : H) (cut : C) :
    A.close state ≤ A.embed cut ↔ state ≤ A.embed cut := by
  constructor
  · intro above
    exact (A.le_close state).trans above
  · intro above
    exact A.embed.monotone (A.hull_gc.l_le above)

/-- `inside state` dominates every closed state below `state`. -/
theorem le_inside_of_isClosed {target state : H}
    (closed : A.IsClosed target) (below : target ≤ state) :
    target ≤ A.inside state := by
  obtain ⟨cut, rfl⟩ := closed
  exact (A.embed_le_inside_iff cut state).mpr below

/-- `close state` falls under every closed state above `state`. -/
theorem close_le_of_isClosed {state target : H}
    (closed : A.IsClosed target) (above : state ≤ target) :
    A.close state ≤ target := by
  obtain ⟨cut, rfl⟩ := closed
  exact (A.close_le_embed_iff state cut).mpr above

end CutAdjunction

/-! ## Lattice preservation

`embed` has adjoints on both sides, so it preserves the joins and meets
that exist. `close` preserves joins exactly, `inside` preserves meets
exactly, and the opposite directions are lax. -/

section Lattice

theorem embed_sup {H C : Type*} [Lattice H] [Lattice C]
    (A : CutAdjunction H C) (left right : C) :
    A.embed (left ⊔ right) = A.embed left ⊔ A.embed right :=
  A.core_gc.l_sup

theorem embed_inf {H C : Type*} [Lattice H] [Lattice C]
    (A : CutAdjunction H C) (left right : C) :
    A.embed (left ⊓ right) = A.embed left ⊓ A.embed right :=
  A.hull_gc.u_inf

theorem close_sup {H C : Type*} [Lattice H] [Lattice C]
    (A : CutAdjunction H C) (left right : H) :
    A.close (left ⊔ right) = A.close left ⊔ A.close right := by
  unfold CutAdjunction.close
  rw [A.hull_gc.l_sup, embed_sup]

theorem inside_inf {H C : Type*} [Lattice H] [Lattice C]
    (A : CutAdjunction H C) (left right : H) :
    A.inside (left ⊓ right) = A.inside left ⊓ A.inside right := by
  unfold CutAdjunction.inside
  rw [A.core_gc.u_inf, embed_inf]

/-- The lax direction for the interior: joins can heal exceptions, so
    only containment survives. -/
theorem inside_sup_le {H C : Type*} [Lattice H] [Lattice C]
    (A : CutAdjunction H C) (left right : H) :
    A.inside left ⊔ A.inside right ≤ A.inside (left ⊔ right) :=
  sup_le (A.inside_mono le_sup_left) (A.inside_mono le_sup_right)

/-- The lax direction for the closure: meets can drop high water, so
    only containment survives. -/
theorem close_inf_le {H C : Type*} [Lattice H] [Lattice C]
    (A : CutAdjunction H C) (left right : H) :
    A.close (left ⊓ right) ≤ A.close left ⊓ A.close right :=
  le_inf (A.close_mono inf_le_left) (A.close_mono inf_le_right)

end Lattice

/-! ## One-sided defects

Fact-valued, separately named, never `boundary`. The definitions need
only a generalized co-Heyting carrier. The band partition as a join
holds there too. Disjointness of the two defects is a Boolean fact:
in a co-Heyting carrier a difference may still meet its subtrahend,
which is exactly how the claim residual behaves. -/

section OneSided

variable {H C : Type*} [GeneralizedCoheytingAlgebra H] [PartialOrder C]
variable (A : CutAdjunction H C)

/-- The possessed facts a deletion-only repair removes: the state minus
    its interior. Concretely the parked exceptions. -/
def deleteDefect (state : H) : H := state \ A.inside state

/-- The missing facts an addition-only repair supplies: the closure
    minus the state. Concretely the holes. -/
def addDefect (state : H) : H := A.close state \ state

/-- Both one-sided edit sets together: the closure minus the interior.
    The band records the two extreme repairs; it chooses no mixed
    repair. -/
def repairBand (state : H) : H := A.close state \ A.inside state

theorem deleteDefect_le (state : H) : deleteDefect A state ≤ state :=
  sdiff_le

theorem addDefect_le (state : H) :
    addDefect A state ≤ A.close state :=
  sdiff_le

theorem deleteDefect_eq_bot_iff (state : H) :
    deleteDefect A state = ⊥ ↔ A.IsClosed state := by
  rw [deleteDefect, sdiff_eq_bot_iff, A.isClosed_iff_inside_eq]
  exact ⟨fun below => le_antisymm (A.inside_le state) below,
    fun fixed => fixed.ge⟩

theorem addDefect_eq_bot_iff (state : H) :
    addDefect A state = ⊥ ↔ A.IsClosed state := by
  rw [addDefect, sdiff_eq_bot_iff, A.isClosed_iff_close_eq]
  exact ⟨fun below => le_antisymm below (A.le_close state),
    fun fixed => fixed.le⟩

/-- The band partition as a join. This direction is co-Heyting general;
    it does not claim the two parts are disjoint. -/
theorem repairBand_eq_sup (state : H) :
    repairBand A state = addDefect A state ⊔ deleteDefect A state :=
  (sdiff_sup_sdiff_cancel (A.le_close state) (A.inside_le state)).symm

theorem repairBand_eq_bot_iff (state : H) :
    repairBand A state = ⊥ ↔ A.IsClosed state := by
  rw [repairBand_eq_sup, sup_eq_bot_iff]
  constructor
  · intro ⟨_, deleteBot⟩
    exact (deleteDefect_eq_bot_iff A state).mp deleteBot
  · intro closed
    exact ⟨(addDefect_eq_bot_iff A state).mpr closed,
      (deleteDefect_eq_bot_iff A state).mpr closed⟩

end OneSided

/-- Disjointness of the two defects is Boolean. In a merely co-Heyting
    carrier a difference may meet its subtrahend, so this statement
    takes the stronger structure deliberately. -/
theorem disjoint_deleteDefect_addDefect {H C : Type*}
    [GeneralizedBooleanAlgebra H] [PartialOrder C]
    (A : CutAdjunction H C) (state : H) :
    Disjoint (deleteDefect A state) (addDefect A state) := by
  have creditor_free : Disjoint (addDefect A state) state :=
    disjoint_sdiff_self_left
  exact (creditor_free.mono_right (deleteDefect_le A state)).symm

/-! ## The residual bridge

The claim-valued residual in the cut carrier and the fact-valued set
difference in the possession carrier are joined by two adapter laws and
never by equality. -/

section Residual

variable {H C : Type*}
variable [GeneralizedCoheytingAlgebra H] [GeneralizedCoheytingAlgebra C]
variable (A : CutAdjunction H C)

/-- The claim is the hull of the owed facts: the cut residual is exactly
    the high water of the fact difference between the embedded cuts. -/
theorem hull_sdiff_embed (debtor creditor : C) :
    A.hull (A.embed debtor \ A.embed creditor) = debtor \ creditor := by
  have characterize : ∀ target : C,
      A.hull (A.embed debtor \ A.embed creditor) ≤ target ↔
        debtor \ creditor ≤ target := by
    intro target
    rw [A.hull_gc, sdiff_le_iff, ← embed_sup, A.embed.le_iff_le,
      ← sdiff_le_iff]
  exact le_antisymm ((characterize (debtor \ creditor)).mpr le_rfl)
    ((characterize (A.hull (A.embed debtor \ A.embed creditor))).mp le_rfl)

/-- Endomap spelling: the closure of the owed facts is the embedded
    claim. -/
theorem close_sdiff_embed (debtor creditor : C) :
    A.close (A.embed debtor \ A.embed creditor) = A.embed (debtor \ creditor) := by
  unfold CutAdjunction.close
  rw [hull_sdiff_embed]

/-- Creditor reconstruction: the embedded claim without the creditor
    facts is exactly the owed fact difference. The embedded claim alone
    is not; it may overlap the creditor. -/
theorem embed_sdiff_sdiff_embed (debtor creditor : C) :
    A.embed (debtor \ creditor) \ A.embed creditor =
      A.embed debtor \ A.embed creditor := by
  calc A.embed (debtor \ creditor) \ A.embed creditor
      = (A.embed (debtor \ creditor) ⊔ A.embed creditor) \ A.embed creditor := by
        rw [sup_sdiff, sdiff_self, sup_bot_eq]
    _ = A.embed (debtor \ creditor ⊔ creditor) \ A.embed creditor := by
        rw [embed_sup]
    _ = A.embed (debtor ⊔ creditor) \ A.embed creditor := by
        rw [sdiff_sup_self]
    _ = (A.embed debtor ⊔ A.embed creditor) \ A.embed creditor := by
        rw [embed_sup]
    _ = A.embed debtor \ A.embed creditor := by
        rw [sup_sdiff, sdiff_self, sup_bot_eq]

end Residual

/-! ## The station chain

One positive counter chain: cuts are prefix lengths, possession states
are finite sets of one-based counters. The adjunction instantiates the
calculus; the adapters route every scalar observation to the shared
`FiniteSupport` authority instead of redefining it. -/

open FiniteSupport

/-- A finite support of one-based counters. Positivity is the carrier
    invariant the shipped `Dot` type enforces by construction. -/
abbrev PosSupport := {support : Support // ∀ dot ∈ support, 1 ≤ dot}

namespace StationChain

/-- Prefix subset order reflects prefix-length order. -/
private theorem icc_subset_iff (left right : ℕ) :
    Finset.Icc 1 left ⊆ Finset.Icc 1 right ↔ left ≤ right := by
  constructor
  · intro subset
    rcases Nat.eq_zero_or_pos left with zero | positive
    · omega
    · have member := subset (Finset.mem_Icc.mpr ⟨positive, le_rfl⟩)
      exact (Finset.mem_Icc.mp member).2
  · intro below
    exact Finset.Icc_subset_Icc le_rfl below

/-- The prefix embedding of a cut: the counters `1..ceiling`. -/
def embedPrefix : ℕ ↪o PosSupport :=
  OrderEmbedding.ofMapLEIff
    (fun ceiling =>
      ⟨Finset.Icc 1 ceiling, fun _ member => (Finset.mem_Icc.mp member).1⟩)
    (fun left right => by
      rw [Subtype.mk_le_mk, Finset.le_iff_subset]
      exact icc_subset_iff left right)

/-- The station-chain cut adjunction: `hull` is the high water, `embed`
    the prefix facts, `core` the shared floor. -/
def adjunction : CutAdjunction PosSupport ℕ where
  embed := embedPrefix
  hull state := state.val.sup id
  core state := floor state.val
  hull_gc := by
    intro state ceiling
    constructor
    · intro below dot member
      exact Finset.mem_Icc.mpr
        ⟨state.prop dot member, (Finset.le_sup (f := id) member).trans below⟩
    · intro subset
      exact Finset.sup_le fun dot member => (Finset.mem_Icc.mp (subset member)).2
  core_gc := by
    intro ceiling state
    constructor
    · intro subset
      exact le_floor subset
    · intro below
      exact (Finset.Icc_subset_Icc le_rfl below).trans (floor_subset state.val)

@[simp] theorem core_eq_floor (state : PosSupport) :
    adjunction.core state = floor state.val := rfl

@[simp] theorem hull_eq_sup (state : PosSupport) :
    adjunction.hull state = state.val.sup id := rfl

@[simp] theorem inside_val (state : PosSupport) :
    (adjunction.inside state).val = Finset.Icc 1 (floor state.val) := rfl

@[simp] theorem close_val (state : PosSupport) :
    (adjunction.close state).val = Finset.Icc 1 (state.val.sup id) := rfl

/-- The deletion defect is the parked-exception set, and its cardinality
    is exactly the shared `excess`. This is the adapter to the
    R-178 interior-defect core; it does not redefine `excess`. -/
theorem card_deleteDefect_eq_excess (state : PosSupport) :
    (state.val \ (adjunction.inside state).val).card = excess state.val := by
  rw [inside_val, Finset.card_sdiff,
    Finset.inter_eq_left.mpr (floor_subset state.val), Nat.card_Icc]
  unfold excess
  omega

/-- The repair band is the floor-to-high-water interval. -/
theorem band_val (state : PosSupport) :
    (adjunction.close state).val \ (adjunction.inside state).val =
      Finset.Ioc (floor state.val) (state.val.sup id) := by
  rw [close_val, inside_val]
  ext dot
  simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc]
  omega

/-- The exact cardinal partition on the chain: exceptions plus holes
    equal high water minus floor. -/
theorem card_band_partition (state : PosSupport) :
    excess state.val +
        ((adjunction.close state).val \ state.val).card =
      state.val.sup id - floor state.val := by
  have inside_le : (adjunction.inside state).val ⊆ state.val := by
    rw [inside_val]
    exact floor_subset state.val
  have state_le : state.val ⊆ (adjunction.close state).val := by
    intro dot member
    rw [close_val]
    exact Finset.mem_Icc.mpr ⟨state.prop dot member, Finset.le_sup (f := id) member⟩
  have partition :
      ((adjunction.close state).val \ state.val) ∪
          (state.val \ (adjunction.inside state).val) =
        (adjunction.close state).val \ (adjunction.inside state).val :=
    sdiff_sup_sdiff_cancel state_le inside_le
  have separate :
      Disjoint ((adjunction.close state).val \ state.val)
        (state.val \ (adjunction.inside state).val) :=
    disjoint_sdiff_self_left.mono_right sdiff_le
  have counted := congrArg Finset.card partition
  rw [Finset.card_union_of_disjoint separate, band_val,
    card_deleteDefect_eq_excess] at counted
  rw [Nat.card_Ioc] at counted
  omega

/-- A deletion defect need not be closed: `{2}` is its own defect and is
    no prefix. This kills any API that types defects as cuts. -/
theorem exists_deleteDefect_not_closed :
    ∃ state : PosSupport,
      state.val \ (adjunction.inside state).val = state.val ∧
        ¬ adjunction.IsClosed state := by
  refine ⟨⟨{2}, by decide⟩, by decide, ?_⟩
  rintro ⟨ceiling, witness⟩
  have values : Finset.Icc 1 ceiling = {2} := congrArg Subtype.val witness
  have two_member : 2 ∈ Finset.Icc 1 ceiling := by
    rw [values]
    exact Finset.mem_singleton_self 2
  have one_member : 1 ∈ Finset.Icc 1 ceiling :=
    Finset.mem_Icc.mpr ⟨le_rfl, (Finset.mem_Icc.mp two_member).2.trans' (by omega)⟩
  rw [values] at one_member
  exact absurd (Finset.mem_singleton.mp one_member) (by omega)

end StationChain

/-! ## The chain residual

The one-station spelling of the vector residual: a claim, never a
subtraction. Its span lemmas are the exact owed-set reconstruction the
extraction lane instantiates over the generated `difference`. -/

/-- The station residual claim: where the debtor leads, the claim
    carries the debtor's own counter; elsewhere it is zero. -/
def chainResidual (debtor creditor : ℕ) : ℕ :=
  if debtor ≤ creditor then 0 else debtor

/-- The co-Heyting universal property on one chain: the claim is the
    least value whose join with the creditor covers the debtor. -/
theorem chainResidual_le_iff (debtor creditor probe : ℕ) :
    chainResidual debtor creditor ≤ probe ↔
      debtor ≤ max creditor probe := by
  unfold chainResidual
  split <;> omega

/-- Bottom exactly on domination. -/
theorem chainResidual_eq_zero_iff (debtor creditor : ℕ) :
    chainResidual debtor creditor = 0 ↔ debtor ≤ creditor := by
  unfold chainResidual
  split <;> omega

/-- Exact repayment to the join. -/
theorem max_chainResidual (debtor creditor : ℕ) :
    max creditor (chainResidual debtor creditor) = max creditor debtor := by
  unfold chainResidual
  split <;> omega

/-- The owed facts between two prefixes form the half-open span. -/
theorem icc_sdiff_icc (debtor creditor : ℕ) :
    Finset.Icc 1 debtor \ Finset.Icc 1 creditor =
      Finset.Ioc creditor debtor := by
  ext dot
  simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc]
  omega

/-- Creditor reconstruction on the chain: the embedded claim without the
    creditor prefix is exactly the owed span. -/
theorem chainResidual_sdiff (debtor creditor : ℕ) :
    Finset.Icc 1 (chainResidual debtor creditor) \ Finset.Icc 1 creditor =
      Finset.Icc 1 debtor \ Finset.Icc 1 creditor := by
  rw [icc_sdiff_icc, icc_sdiff_icc]
  unfold chainResidual
  split
  · ext dot
    simp only [Finset.mem_Ioc]
    omega
  · rfl

/-- The claim is the high water of the owed span. -/
theorem sup_owed_eq_chainResidual (debtor creditor : ℕ) :
    (Finset.Icc 1 debtor \ Finset.Icc 1 creditor).sup id =
      chainResidual debtor creditor := by
  rw [icc_sdiff_icc]
  unfold chainResidual
  split
  · rename_i dominated
    rw [Finset.Ioc_eq_empty (by omega)]
    rfl
  · rename_i leads
    refine le_antisymm (Finset.sup_le fun dot member => ?_) ?_
    · exact (Finset.mem_Ioc.mp member).2
    · exact Finset.le_sup (f := id) (Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩)

/-- The claim is not the owed fact set. The embedded claim of `2 \ 1` is
    the whole prefix `{1, 2}`; the owed facts are `{2}`. This kills any
    coercion between the two values. -/
theorem chainResidual_prefix_ne_owed :
    Finset.Icc 1 (chainResidual 2 1) ≠
      Finset.Icc 1 2 \ Finset.Icc 1 1 := by
  decide

/-! ## Axiom footprint -/

/-- info: 'MinervaOrder.Repair.CutAdjunction.hull_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CutAdjunction.hull_mono

/-- info: 'MinervaOrder.Repair.CutAdjunction.core_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CutAdjunction.core_mono

/-- info: 'MinervaOrder.Repair.CutAdjunction.hull_embed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CutAdjunction.hull_embed

/-- info: 'MinervaOrder.Repair.CutAdjunction.core_embed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CutAdjunction.core_embed

/-- info: 'MinervaOrder.Repair.CutAdjunction.inside_le' does not depend on any axioms -/
#guard_msgs in #print axioms CutAdjunction.inside_le

/-- info: 'MinervaOrder.Repair.CutAdjunction.le_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CutAdjunction.le_close

/-- info: 'MinervaOrder.Repair.CutAdjunction.core_le_hull' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CutAdjunction.core_le_hull

/-- info: 'MinervaOrder.Repair.CutAdjunction.inside_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CutAdjunction.inside_mono

/-- info: 'MinervaOrder.Repair.CutAdjunction.close_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CutAdjunction.close_mono

/-- info: 'MinervaOrder.Repair.CutAdjunction.inside_inside' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CutAdjunction.inside_inside

/-- info: 'MinervaOrder.Repair.CutAdjunction.close_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CutAdjunction.close_close

/-- info: 'MinervaOrder.Repair.CutAdjunction.inside_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CutAdjunction.inside_close

/-- info: 'MinervaOrder.Repair.CutAdjunction.close_inside' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CutAdjunction.close_inside

/-- info: 'MinervaOrder.Repair.CutAdjunction.close_inside_gc' does not depend on any axioms -/
#guard_msgs in #print axioms CutAdjunction.close_inside_gc

/-- info: 'MinervaOrder.Repair.CutAdjunction.isClosed_inside' does not depend on any axioms -/
#guard_msgs in #print axioms CutAdjunction.isClosed_inside

/-- info: 'MinervaOrder.Repair.CutAdjunction.isClosed_close' does not depend on any axioms -/
#guard_msgs in #print axioms CutAdjunction.isClosed_close

/-- info: 'MinervaOrder.Repair.CutAdjunction.isClosed_iff_inside_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CutAdjunction.isClosed_iff_inside_eq

/-- info: 'MinervaOrder.Repair.CutAdjunction.isClosed_iff_close_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CutAdjunction.isClosed_iff_close_eq

/-- info: 'MinervaOrder.Repair.CutAdjunction.embed_le_inside_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CutAdjunction.embed_le_inside_iff

/-- info: 'MinervaOrder.Repair.CutAdjunction.close_le_embed_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CutAdjunction.close_le_embed_iff

/-- info: 'MinervaOrder.Repair.CutAdjunction.le_inside_of_isClosed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CutAdjunction.le_inside_of_isClosed

/-- info: 'MinervaOrder.Repair.CutAdjunction.close_le_of_isClosed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CutAdjunction.close_le_of_isClosed

/-- info: 'MinervaOrder.Repair.embed_sup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms embed_sup

/-- info: 'MinervaOrder.Repair.embed_inf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms embed_inf

/-- info: 'MinervaOrder.Repair.close_sup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms close_sup

/-- info: 'MinervaOrder.Repair.inside_inf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms inside_inf

/-- info: 'MinervaOrder.Repair.inside_sup_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms inside_sup_le

/-- info: 'MinervaOrder.Repair.close_inf_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms close_inf_le

/-- info: 'MinervaOrder.Repair.deleteDefect_le' does not depend on any axioms -/
#guard_msgs in #print axioms deleteDefect_le

/-- info: 'MinervaOrder.Repair.addDefect_le' does not depend on any axioms -/
#guard_msgs in #print axioms addDefect_le

/-- info: 'MinervaOrder.Repair.deleteDefect_eq_bot_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms deleteDefect_eq_bot_iff

/-- info: 'MinervaOrder.Repair.addDefect_eq_bot_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms addDefect_eq_bot_iff

/-- info: 'MinervaOrder.Repair.repairBand_eq_sup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms repairBand_eq_sup

/-- info: 'MinervaOrder.Repair.repairBand_eq_bot_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms repairBand_eq_bot_iff

/-- info: 'MinervaOrder.Repair.disjoint_deleteDefect_addDefect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms disjoint_deleteDefect_addDefect

/-- info: 'MinervaOrder.Repair.hull_sdiff_embed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hull_sdiff_embed

/-- info: 'MinervaOrder.Repair.close_sdiff_embed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms close_sdiff_embed

/-- info: 'MinervaOrder.Repair.embed_sdiff_sdiff_embed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms embed_sdiff_sdiff_embed

/-- info: 'MinervaOrder.Repair.StationChain.core_eq_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms StationChain.core_eq_floor

/-- info: 'MinervaOrder.Repair.StationChain.hull_eq_sup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms StationChain.hull_eq_sup

/-- info: 'MinervaOrder.Repair.StationChain.inside_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms StationChain.inside_val

/-- info: 'MinervaOrder.Repair.StationChain.close_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms StationChain.close_val

/-- info: 'MinervaOrder.Repair.StationChain.card_deleteDefect_eq_excess' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms StationChain.card_deleteDefect_eq_excess

/-- info: 'MinervaOrder.Repair.StationChain.band_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms StationChain.band_val

/-- info: 'MinervaOrder.Repair.StationChain.card_band_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms StationChain.card_band_partition

/-- info: 'MinervaOrder.Repair.StationChain.exists_deleteDefect_not_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms StationChain.exists_deleteDefect_not_closed

/-- info: 'MinervaOrder.Repair.chainResidual_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chainResidual_le_iff

/-- info: 'MinervaOrder.Repair.chainResidual_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chainResidual_eq_zero_iff

/-- info: 'MinervaOrder.Repair.max_chainResidual' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms max_chainResidual

/-- info: 'MinervaOrder.Repair.icc_sdiff_icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms icc_sdiff_icc

/-- info: 'MinervaOrder.Repair.chainResidual_sdiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chainResidual_sdiff

/-- info: 'MinervaOrder.Repair.sup_owed_eq_chainResidual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sup_owed_eq_chainResidual

/-- info: 'MinervaOrder.Repair.chainResidual_prefix_ne_owed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chainResidual_prefix_ne_owed

end Repair

end MinervaOrder
