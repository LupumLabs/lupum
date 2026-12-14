/-
The claim-envelope exhibits (S817 intake).

Each theorem is a `decide` on a concrete carrier. Together they refuse
every strengthening of `ClaimEnvelope` that the report considered:

* the fork `V5`, the five-element down-set lattice of `r < p`, `r < q`:
  the range meet sits strictly above the endpoint residual, both
  endpoints are unattained, the creditor-join law fails, the two
  defects meet, and the meet of the coalition claims sits strictly
  above the envelope claim. Every general-carrier refusal lives here;
* the Boolean square: a correlated two-candidate family whose exact
  range has two members where the box has four, whose existential
  contract is not principal, and where adaptive and nonadaptive
  family contracts differ;
* the synthetic stall: inside a feasible envelope, the claim against
  the upper term repays nothing against the lower term while the
  coalition join repays exactly;
* self-duality without coalition equality: the majority family
  collapses the envelope on the two-element chain, and a coalition
  claim still exceeds the envelope claim;
* three map refusals: a bounded lattice homomorphism from the
  three-chain that does not preserve the residual, a meet-only map
  whose recomputed residual exceeds the image residual, and the
  join-only merge of two coordinates that leaks the residual and the
  overshoot.

No aggregation operation ships. No consumer policy is named.
-/
import MinervaOrder.ClaimEnvelope
import MinervaOrder.QuorumCollapseExhibits

namespace MinervaOrder

namespace ClaimEnvelope

open Finset

/-! ## The fork: the five-element down-set lattice -/

/-- The down-set lattice of the fork `r < p`, `r < q`: `bot`, `root`
(`{r}`), `left` (`{r, p}`), `right` (`{r, q}`), `top`. The smallest
distributive lattice whose join-irreducible poset is not a
co-forest. -/
inductive V5 : Type
  | bot | root | left | right | top
deriving DecidableEq, Fintype

namespace V5

private def leB : V5 → V5 → Bool
  | bot, _ => true
  | _, top => true
  | root, root => true
  | root, left => true
  | root, right => true
  | left, left => true
  | right, right => true
  | _, _ => false

instance : LE V5 := ⟨fun x y => leB x y = true⟩

instance : DecidableLE V5 := fun x y =>
  inferInstanceAs (Decidable (leB x y = true))

private def supF : V5 → V5 → V5
  | bot, y => y
  | x, bot => x
  | top, _ => top
  | _, top => top
  | root, y => y
  | x, root => x
  | left, left => left
  | right, right => right
  | _, _ => top

private def infF : V5 → V5 → V5
  | top, y => y
  | x, top => x
  | bot, _ => bot
  | _, bot => bot
  | root, _ => root
  | _, root => root
  | left, left => left
  | right, right => right
  | _, _ => root

/-- The residual of down-sets: the down-closure of the set
difference. -/
private def sdiffF : V5 → V5 → V5
  | bot, _ => bot
  | x, bot => x
  | _, top => bot
  | root, _ => bot
  | left, left => bot
  | left, _ => left
  | right, right => bot
  | right, _ => right
  | top, left => right
  | top, right => left
  | top, _ => top

instance : GeneralizedCoheytingAlgebra V5 where
  sup := supF
  inf := infF
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide
  le_sup_left := by decide
  le_sup_right := by decide
  sup_le := by decide
  inf_le_left := by decide
  inf_le_right := by decide
  le_inf := by decide
  bot := bot
  bot_le := by decide
  sdiff := sdiffF
  sdiff_le_iff := by decide

end V5

/-- The correlated model on the fork: the two maximal proper
down-sets. -/
def forkModel : Finset V5 := {V5.left, V5.right}

theorem forkModel_nonempty : forkModel.Nonempty := by decide

/-- **The lower-endpoint gap.** On the fork the meet of the claim range
is the root, strictly above the endpoint residual `⊥`; the upper
endpoint `⊤` is unattained too. No formula in the bounds alone
recovers the meet on general carriers. -/
theorem v5_lower_gap :
    (claimRange V5.top forkModel).inf' (forkModel_nonempty.image _) id =
        V5.root ∧
      V5.top \ hi forkModel forkModel_nonempty = V5.bot ∧
      V5.top \ lo forkModel forkModel_nonempty = V5.top ∧
      V5.top \ lo forkModel forkModel_nonempty ∉ claimRange V5.top forkModel ∧
      V5.top \ hi forkModel forkModel_nonempty ∉ claimRange V5.top forkModel := by
  decide

/-- The creditor-join law fails on the fork. -/
theorem v5_sdiff_sup_gap :
    V5.top \ (V5.left ⊔ V5.right) ≠ (V5.top \ V5.left) ⊓ (V5.top \ V5.right) := by
  decide

/-- The directional defects meet on the fork. -/
theorem v5_defects_meet :
    overshoot V5.left V5.bot V5.right ⊓ undershoot V5.left V5.bot V5.right ≠ ⊥ := by
  decide

/-- Two pairwise-intersecting coalitions on three reporters: the
admissible corrupt sets `{2}` and `{0}`. -/
def forkFamily : AdversaryStructure 3 := {{2}, {0}}

theorem forkFamily_nonempty : forkFamily.Nonempty := by decide

theorem forkFamily_residuals :
    ∀ A ∈ forkFamily, (Aᶜ : Finset (Fin 3)).Nonempty := by
  decide

theorem forkFamily_q2 : Q2 forkFamily := by decide

/-- **The family-meet gap.** With reports `left, top, right`, the meet of
the two coalition claims is the root while the envelope claim is
`⊥`: meeting a family is exact only under the creditor-join law. -/
theorem v5_family_meet_gap :
    coalitionClaim V5.top ![V5.left, V5.top, V5.right] {0, 1} (by decide) ⊓
        coalitionClaim V5.top ![V5.left, V5.top, V5.right] {1, 2} (by decide) =
        V5.root ∧
      envelopeClaim V5.top forkFamily forkFamily_nonempty forkFamily_residuals
        ![V5.left, V5.top, V5.right] = V5.bot := by
  decide

/-! ## The Boolean square: correlation, existence, adaptation -/

/-- The correlated model on the Boolean square. -/
def squareModel : Finset (Bool × Bool) := {(true, false), (false, true)}

theorem squareModel_nonempty : squareModel.Nonempty := by decide

/-- **Correlation.** The exact claim range has two members where the
box range has four, and neither endpoint is attained by a
candidate. -/
theorem bool2_correlation :
    claimRange (true, true) squareModel = {(false, true), (true, false)} ∧
      (Finset.univ.image fun b : Bool × Bool => (true, true) \ b) =
        Finset.univ ∧
      (true, true) \ lo squareModel squareModel_nonempty ∉
        claimRange (true, true) squareModel ∧
      (true, true) \ hi squareModel squareModel_nonempty ∉
        claimRange (true, true) squareModel := by
  decide

/-- **The existential contract is not principal.** The box accepts the
bottom claim, the candidate model refuses it. -/
theorem bool2_existential_gap :
    (true, true) \ hi squareModel squareModel_nonempty ≤ ⊥ ∧
      ¬SoundSome (true, true) squareModel ⊥ := by
  decide

/-- **Adaptive is not nonadaptive.** Each candidate has an opposite
claim in the family, and no single claim serves both. -/
theorem bool2_adaptive_gap :
    (∀ b ∈ squareModel, ∃ c ∈ squareModel, (true, true) ≤ b ⊔ c) ∧
      ¬∃ c ∈ squareModel, ∀ b ∈ squareModel, (true, true) ≤ b ⊔ c := by
  decide

/-- The overshoot range is correlated the same way: two values on the
model, four on the box. -/
theorem bool2_overshoot_correlation :
    (squareModel.image fun b => overshoot (false, false) b (true, true)) =
        {(false, true), (true, false)} ∧
      (Finset.univ.image fun b : Bool × Bool =>
        overshoot (false, false) b (true, true)) = Finset.univ := by
  decide

/-! ## The synthetic stall -/

/-- The one-coalition family on two reporters: no corruption admissible. -/
def pairFamily : AdversaryStructure 2 := {∅}

theorem pairFamily_nonempty : pairFamily.Nonempty := by decide

theorem pairFamily_residuals :
    ∀ A ∈ pairFamily, (Aᶜ : Finset (Fin 2)).Nonempty := by
  decide

theorem pairFamily_q2 : Q2 pairFamily := by decide

/-- **The synthetic stall.** Reports `(1,0)` and `(0,1)` give the
feasible envelope `[⊥, ⊤]`. Against the upper term the claim is
`⊥` and repays nothing when the creditor sits at the lower term; the
coalition join is `⊤` and repays exactly. -/
theorem bool2_synthetic_stall :
    lowTerm pairFamily pairFamily_nonempty pairFamily_residuals
        ![(true, false), (false, true)] = ⊥ ∧
      highTerm pairFamily pairFamily_nonempty pairFamily_residuals
        ![(true, false), (false, true)] = ⊤ ∧
      (true, true) \ highTerm pairFamily pairFamily_nonempty pairFamily_residuals
        ![(true, false), (false, true)] = ⊥ ∧
      (⊥ : Bool × Bool) ⊔ ⊥ ≠ (true, true) ⊔ ⊥ ∧
      coalitionClaim (true, true) ![(true, false), (false, true)] Finset.univ
        (by decide) = (true, true) ∧
      envelopeClaim (true, true) pairFamily pairFamily_nonempty pairFamily_residuals
        ![(true, false), (false, true)] = (true, true) := by
  decide

/-! ## Self-duality without coalition equality -/

/-- **Collapse is not coalition equality.** On the two-element chain
with reports `0, 1, 1` the self-dual majority family collapses the
envelope at `1`, the envelope claim is `0`, and the coalition `{0, 1}`
still claims `1`. -/
theorem bool_selfDual_coalition_gap :
    lowTerm maj3 maj3_nonempty maj3_residuals ![false, true, true] = true ∧
      highTerm maj3 maj3_nonempty maj3_residuals ![false, true, true] = true ∧
      envelopeClaim true maj3 maj3_nonempty maj3_residuals
        ![false, true, true] = false ∧
      coalitionClaim true ![false, true, true] {0, 1} (by decide) = true := by
  decide

/-! ## Map refusals -/

section Chain3

attribute [local instance] chainCoheyting

/-- The bounded lattice homomorphism from the three-chain onto the
two-chain that identifies the middle with the top. -/
def collapseMiddle : Fin 3 → Bool := fun i => decide (0 < i)

/-- **Bounded lattice homomorphisms do not preserve the residual.** -/
theorem bounded_hom_residual_gap :
    (∀ p q : Fin 3, collapseMiddle (p ⊔ q) = collapseMiddle p ⊔ collapseMiddle q) ∧
      (∀ p q : Fin 3, collapseMiddle (p ⊓ q) = collapseMiddle p ⊓ collapseMiddle q) ∧
      collapseMiddle ⊥ = ⊥ ∧ collapseMiddle ⊤ = ⊤ ∧
      collapseMiddle ((2 : Fin 3) \ 1) = true ∧
      collapseMiddle 2 \ collapseMiddle 1 = false := by
  decide

end Chain3

/-- The meet-only map of the Boolean square: conjunction. -/
def meetMap : Bool × Bool → Bool := fun p => p.1 && p.2

/-- **A meet-only map has no residual direction.** The recomputed
residual exceeds the image residual. -/
theorem meet_hom_reverse_gap :
    (∀ p q, meetMap (p ⊓ q) = meetMap p ⊓ meetMap q) ∧
      meetMap ((true, true) \ (true, false)) = false ∧
      meetMap (true, true) \ meetMap (true, false) = true := by
  decide

/-- The join-only merge of two Boolean coordinates into one:
disjunction. -/
def mergeMap : Bool × Bool → Bool := fun p => p.1 || p.2

/-- **Merging coordinates leaks the residual and the overshoot.** The
image residual strictly exceeds the recomputed one, and a source
overshoot pushes to `true` where the merged target overshoot is
`false`. -/
theorem product_merge_gap :
    (∀ p q, mergeMap (p ⊔ q) = mergeMap p ⊔ mergeMap q) ∧
      mergeMap ((true, false) \ (false, true)) = true ∧
      mergeMap (true, false) \ mergeMap (false, true) = false ∧
      mergeMap (overshoot (false, false) (false, true) (true, false)) = true ∧
      overshoot (mergeMap (false, false)) (mergeMap (false, true))
        (mergeMap (true, false)) = false := by
  decide

end ClaimEnvelope

/-! ## Axiom footprints -/

/-- info: 'MinervaOrder.ClaimEnvelope.forkModel_nonempty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.forkModel_nonempty

/-- info: 'MinervaOrder.ClaimEnvelope.v5_lower_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.v5_lower_gap

/-- info: 'MinervaOrder.ClaimEnvelope.v5_sdiff_sup_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.v5_sdiff_sup_gap

/-- info: 'MinervaOrder.ClaimEnvelope.v5_defects_meet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.v5_defects_meet

/-- info: 'MinervaOrder.ClaimEnvelope.forkFamily_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.forkFamily_nonempty

/-- info: 'MinervaOrder.ClaimEnvelope.forkFamily_residuals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.forkFamily_residuals

/-- info: 'MinervaOrder.ClaimEnvelope.forkFamily_q2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.forkFamily_q2

/-- info: 'MinervaOrder.ClaimEnvelope.v5_family_meet_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.v5_family_meet_gap

/-- info: 'MinervaOrder.ClaimEnvelope.squareModel_nonempty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.squareModel_nonempty

/-- info: 'MinervaOrder.ClaimEnvelope.bool2_correlation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.bool2_correlation

/-- info: 'MinervaOrder.ClaimEnvelope.bool2_existential_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.bool2_existential_gap

/-- info: 'MinervaOrder.ClaimEnvelope.bool2_adaptive_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.bool2_adaptive_gap

/-- info: 'MinervaOrder.ClaimEnvelope.bool2_overshoot_correlation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.bool2_overshoot_correlation

/-- info: 'MinervaOrder.ClaimEnvelope.pairFamily_nonempty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.pairFamily_nonempty

/-- info: 'MinervaOrder.ClaimEnvelope.pairFamily_residuals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.pairFamily_residuals

/-- info: 'MinervaOrder.ClaimEnvelope.pairFamily_q2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.pairFamily_q2

/-- info: 'MinervaOrder.ClaimEnvelope.bool2_synthetic_stall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.bool2_synthetic_stall

/-- info: 'MinervaOrder.ClaimEnvelope.bool_selfDual_coalition_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.bool_selfDual_coalition_gap

/-- info: 'MinervaOrder.ClaimEnvelope.bounded_hom_residual_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.bounded_hom_residual_gap

/-- info: 'MinervaOrder.ClaimEnvelope.meet_hom_reverse_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.meet_hom_reverse_gap

/-- info: 'MinervaOrder.ClaimEnvelope.product_merge_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.product_merge_gap

end MinervaOrder
