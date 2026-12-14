/-
Claims against creditor envelopes (S817 intake).

The question. A debtor holds an exact value `a`. A creditor's value is
known through a finite nonempty candidate family `B`, or through its
bounds `lo` and `hi`. What must be added to the creditor to reach the
debtor? The claim is the co-Heyting residual `a \ b`, and the answer
is one residual threshold per contract.

What the module owns, over any `GeneralizedCoheytingAlgebra`:

* the three contracts as thresholds: universal soundness is
  `a \ lo ≤ c` whether or not `lo` is a candidate, existential
  soundness is the union of candidate thresholds, universal exact
  repayment is `[a \ lo, a ⊔ lo]`; clipping a sound claim by the
  debtor makes it exact (`soundAll_iff`, `soundSome_iff`,
  `exactAll_iff`, `exactAll_inf_of_soundAll`);
* the least universally sound claim `a \ lo` and its exact repayment
  (`leastClaim`, `exactAll_leastClaim`);
* range against bounds: the claim range joins to `a \ lo` on every
  carrier, its meet is bounded below by `a \ hi`, and under the
  creditor-join law `a \ (b ⊔ c) = (a \ b) ⊓ (a \ c)` the two agree
  (`sup'_claimRange`, `sdiff_hi_le_inf'_claimRange`,
  `inf'_claimRange_of_sdiff_sup`);
* defects in single-occurrence normal form, zero overshoot for
  residual-shaped claims, and the stall as a residual of residuals
  (`overshoot_eq`,
  `undershoot_eq`, `band_eq`, `overshoot_sdiff`, `undershoot_sdiff`);
* coalitions against the `QuorumEnvelope` terms: joined per-reporter
  claims are one residual, every coalition claim repays exactly inside
  the envelope, the envelope claim is least under Q2, a synthetic
  creditor above the lower term is sound exactly when its claim is
  the envelope claim, and the coalition claims over the adversary
  family join conservatively and meet to the envelope claim under the
  creditor-join law (`coalitionClaim_eq`,
  `coalitionClaim_exact_of_hullValid`, `envelopeClaim_le_iff`,
  `soundAll_sdiff_iff_eq`, `sup'_coalitionClaim`);
* transfer: join maps carry claims one-sidedly; a map preserving joins
  and residuals commutes with the claim against both coalition terms
  and every positive creditor term, by exchange and currying alone
  (`map_sdiff_le`, `map_sdiff_lowTerm`, `map_sdiff_highTerm`,
  `map_sdiff_eval`, `lowerMap_sdiff_lowTerm_of_orderReflecting`).

Statement discipline. Every theorem is stated over the weakest
structure that carries it. No top, no finite representation, no chain
is assumed in the contracts, the defects, the coalition layer, or the
transfer laws. The creditor-join law enters only as an explicit
hypothesis, discharged for chains and products of chains by a local
instance whose residual on the naturals is `Repair.chainResidual`.
`ClaimEnvelopeExhibits` refuses every stronger spelling on concrete
carriers.

Non-claims. No exact range cardinality on general finite distributive
carriers (the frontier cube stays with the report, corroborated at
model size in `minerva/src/metis/tests/history/creditor.rs`). No set-valued
read. No aggregation operation. No policy on the error direction. A
hull is never assumed to be the range.
-/
import MinervaOrder.QuorumEnvelope
import MinervaOrder.QuorumCollapse
import MinervaOrder.Repair
import MinervaOrder.ResidualReindexing

namespace MinervaOrder

namespace ClaimEnvelope

open Finset

variable {L M : Type*} {ι : Type*} {n : ℕ}

/-! ## Finite folds of the residual

The exchange law and debtor-join preservation, folded over a nonempty
finite family. These two folds carry every classification below. -/

section Folds

variable [GeneralizedCoheytingAlgebra L]

/-- Exchange, folded: the join of the residuals against a family of
creditors is the residual against their meet. -/
theorem sup'_sdiff_left (a : L) {s : Finset ι} (hs : s.Nonempty)
    (f : ι → L) :
    (s.sup' hs fun i => a \ f i) = a \ s.inf' hs f := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i s hi hs ih => rw [sup'_cons hs, inf'_cons hs, sdiff_inf, ih]

/-- Debtor-join preservation, folded: the join of the residuals of a
family of debtors is the residual of their join. -/
theorem sup'_sdiff_right {s : Finset ι} (hs : s.Nonempty) (f : ι → L)
    (b : L) :
    (s.sup' hs fun i => f i \ b) = s.sup' hs f \ b := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i s hi hs ih => rw [sup'_cons hs, sup'_cons hs, ih, sup_sdiff]

/-- On a carrier with the creditor-join law the meet of the residuals
against a family is the residual against the family's join. The law
is a hypothesis here; `chain_sdiff_sup` and `pi_sdiff_sup` discharge
it, and the fork exhibit refuses it in general. -/
theorem inf'_sdiff_left_of_sdiff_sup
    (hL : ∀ a b c : L, a \ (b ⊔ c) = (a \ b) ⊓ (a \ c)) (a : L)
    {s : Finset ι} (hs : s.Nonempty) (f : ι → L) :
    (s.inf' hs fun i => a \ f i) = a \ s.sup' hs f := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i s hi hs ih => rw [inf'_cons hs, sup'_cons hs, ih, hL]

end Folds

/-! ## Creditor models and the three contracts -/

section Contracts

variable [GeneralizedCoheytingAlgebra L]

/-- A claim `c` sound for every admissible creditor. -/
abbrev SoundAll (a : L) (B : Finset L) (c : L) : Prop := ∀ b ∈ B, a ≤ b ⊔ c

/-- A claim `c` sound for some admissible creditor. -/
abbrev SoundSome (a : L) (B : Finset L) (c : L) : Prop := ∃ b ∈ B, a ≤ b ⊔ c

/-- A claim `c` that repays exactly to the join for every admissible
creditor. -/
abbrev ExactAll (a : L) (B : Finset L) (c : L) : Prop := ∀ b ∈ B, b ⊔ c = a ⊔ b

/-- The lower bound of a nonempty creditor model. -/
def lo (B : Finset L) (hB : B.Nonempty) : L := B.inf' hB id

/-- The upper bound of a nonempty creditor model. -/
def hi (B : Finset L) (hB : B.Nonempty) : L := B.sup' hB id

theorem lo_le {B : Finset L} (hB : B.Nonempty) {b : L} (hb : b ∈ B) :
    lo B hB ≤ b :=
  inf'_le id hb

theorem le_hi {B : Finset L} (hB : B.Nonempty) {b : L} (hb : b ∈ B) :
    b ≤ hi B hB :=
  le_sup' id hb

/-- A fixed creditor: exact repayment is the interval from the residual
to the join. -/
theorem sup_eq_sup_iff (a b c : L) :
    b ⊔ c = a ⊔ b ↔ a \ b ≤ c ∧ c ≤ a ⊔ b := by
  constructor
  · intro h
    refine ⟨sdiff_le_iff.mpr ?_, ?_⟩
    · rw [h]
      exact le_sup_left
    · rw [← h]
      exact le_sup_right
  · rintro ⟨h1, h2⟩
    exact le_antisymm (sup_le le_sup_right h2)
      (sup_le (sdiff_le_iff.mp h1) le_sup_left)

/-- **Universal claim classification.** A claim is sound for every
admissible creditor exactly when it dominates the residual against the
model's lower bound. Whether the bound is itself a candidate is
irrelevant. -/
theorem soundAll_iff (a : L) {B : Finset L} (hB : B.Nonempty) (c : L) :
    SoundAll a B c ↔ a \ lo B hB ≤ c := by
  unfold SoundAll lo
  rw [← sup'_sdiff_left a hB id, sup'_le_iff]
  simp only [id_eq, sdiff_le_iff]

/-- **Existential claim classification.** A union of principal
up-sets; it keeps the candidate correlations and does not reduce to
the bounds. -/
theorem soundSome_iff (a : L) (B : Finset L) (c : L) :
    SoundSome a B c ↔ ∃ b ∈ B, a \ b ≤ c := by
  simp only [SoundSome, sdiff_le_iff]

/-- **Universal exact repayment** is the interval from the residual
against the lower bound to the debtor joined with the lower bound. -/
theorem exactAll_iff (a : L) {B : Finset L} (hB : B.Nonempty) (c : L) :
    ExactAll a B c ↔ a \ lo B hB ≤ c ∧ c ≤ a ⊔ lo B hB := by
  unfold ExactAll
  constructor
  · intro h
    refine ⟨(soundAll_iff a hB c).mp fun b hb =>
      sdiff_le_iff.mp ((sup_eq_sup_iff a b c).mp (h b hb)).1, ?_⟩
    rw [lo, inf'_sup_distrib_left, le_inf'_iff]
    intro b hb
    exact ((sup_eq_sup_iff a b c).mp (h b hb)).2
  · rintro ⟨h1, h2⟩ b hb
    exact (sup_eq_sup_iff a b c).mpr
      ⟨(sdiff_le_sdiff_left (lo_le hB hb)).trans h1,
        h2.trans (sup_le_sup_left (lo_le hB hb) a)⟩

/-- **Clipping.** A universally sound claim meets the debtor to a
universally exact one. -/
theorem exactAll_inf_of_soundAll {a c : L} {B : Finset L}
    (h : SoundAll a B c) : ExactAll a B (a ⊓ c) := by
  intro b hb
  refine (sup_eq_sup_iff a b (a ⊓ c)).mpr
    ⟨sdiff_le_iff.mpr ?_, inf_le_left.trans le_sup_left⟩
  calc a = a ⊓ (b ⊔ c) := (inf_eq_left.mpr (h b hb)).symm
    _ = (a ⊓ b) ⊔ (a ⊓ c) := inf_sup_left a b c
    _ ≤ b ⊔ (a ⊓ c) := sup_le_sup_right inf_le_right _

/-- The least universally sound claim: the residual against the lower
bound. -/
def leastClaim (a : L) (B : Finset L) (hB : B.Nonempty) : L := a \ lo B hB

theorem soundAll_leastClaim (a : L) {B : Finset L} (hB : B.Nonempty) :
    SoundAll a B (leastClaim a B hB) :=
  (soundAll_iff a hB _).mpr le_rfl

theorem exactAll_leastClaim (a : L) {B : Finset L} (hB : B.Nonempty) :
    ExactAll a B (leastClaim a B hB) :=
  (exactAll_iff a hB _).mpr ⟨le_rfl, sdiff_le.trans le_sup_left⟩

theorem leastClaim_le_of_soundAll {a c : L} {B : Finset L}
    (hB : B.Nonempty) (h : SoundAll a B c) : leastClaim a B hB ≤ c :=
  (soundAll_iff a hB c).mp h

theorem leastClaim_le_debtor (a : L) {B : Finset L} (hB : B.Nonempty) :
    leastClaim a B hB ≤ a :=
  sdiff_le

/-- The box is lossless for universal soundness: the model and every
superset with the same lower bound classify the same claims. -/
theorem soundAll_iff_of_lo_eq {a c : L} {B B' : Finset L}
    (hB : B.Nonempty) (hB' : B'.Nonempty) (h : lo B hB = lo B' hB') :
    SoundAll a B c ↔ SoundAll a B' c := by
  rw [soundAll_iff a hB, soundAll_iff a hB', h]

/-- **Symmetric uncertainty.** With the debtor also uncertain, the
least claim sound for every pair is the residual of the debtor join
against the creditor meet. -/
theorem soundAll_both_iff {A B : Finset L} (hA : A.Nonempty)
    (hB : B.Nonempty) (c : L) :
    (∀ a ∈ A, ∀ b ∈ B, a ≤ b ⊔ c) ↔ hi A hA \ lo B hB ≤ c := by
  rw [hi, ← sup'_sdiff_right hA id, sup'_le_iff]
  exact forall₂_congr fun a _ => soundAll_iff a hB c

/-- The box endpoint theorem: over the box, the claim lies between the
endpoint residuals, and both endpoints are attained by the box. -/
theorem sdiff_mem_Icc_of_mem_Icc {a l h b : L} (hb : b ∈ Set.Icc l h) :
    a \ b ∈ Set.Icc (a \ h) (a \ l) :=
  ⟨sdiff_le_sdiff_left hb.2, sdiff_le_sdiff_left hb.1⟩

end Contracts

/-! ## Range and bounds

The word interval is typed here. The join of the claim range is the
residual against the lower bound on every carrier. The residual
against the upper bound bounds the meet from below on every carrier,
and equals it under the creditor-join law. Neither endpoint need be
attained by a candidate; the exhibits show both unattained. -/

section Range

variable [GeneralizedCoheytingAlgebra L] [DecidableEq L]

/-- The exact image of the claim map over a creditor model. -/
def claimRange (a : L) (B : Finset L) : Finset L := B.image (a \ ·)

theorem mem_claimRange {a c : L} {B : Finset L} :
    c ∈ claimRange a B ↔ ∃ b ∈ B, a \ b = c := by
  simp [claimRange]

/-- The join of the claim range is the residual against the lower
bound. -/
theorem sup'_claimRange (a : L) {B : Finset L} (hB : B.Nonempty) :
    (claimRange a B).sup' (hB.image _) id = a \ lo B hB := by
  unfold claimRange
  rw [sup'_image]
  exact sup'_sdiff_left a hB id

/-- The residual against the upper bound bounds the meet of the claim
range from below. Equality is not carrier-general. -/
theorem sdiff_hi_le_inf'_claimRange (a : L) {B : Finset L}
    (hB : B.Nonempty) :
    a \ hi B hB ≤ (claimRange a B).inf' (hB.image _) id := by
  unfold claimRange
  rw [inf'_image, le_inf'_iff]
  intro b hb
  exact sdiff_le_sdiff_left (le_hi hB hb)

/-- Under the creditor-join law the meet of the claim range is the
residual against the upper bound. -/
theorem inf'_claimRange_of_sdiff_sup
    (hL : ∀ a b c : L, a \ (b ⊔ c) = (a \ b) ⊓ (a \ c)) (a : L)
    {B : Finset L} (hB : B.Nonempty) :
    (claimRange a B).inf' (hB.image _) id = a \ hi B hB := by
  unfold claimRange
  rw [inf'_image]
  exact inf'_sdiff_left_of_sdiff_sup hL a hB id

/-- The upper endpoint is attained exactly when some candidate realizes
it; membership of the lower bound in the model is sufficient, not
necessary. -/
theorem sdiff_lo_mem_claimRange_iff (a : L) {B : Finset L}
    (hB : B.Nonempty) :
    a \ lo B hB ∈ claimRange a B ↔ ∃ b ∈ B, a \ b = a \ lo B hB :=
  mem_claimRange

end Range

/-! ## Directional defects

Overshoot is added material beyond the exact target; undershoot is
missing material. Each normalizes to a single negative occurrence of
the creditor, so endpoint reasoning is exact only after
normalization. Disjointness of the two defects is not stated here; it
holds on chains and fails on the fork exhibit. -/

section Defects

variable [GeneralizedCoheytingAlgebra L]

/-- Material the repaid state carries beyond the exact target. -/
def overshoot (a b c : L) : L := (b ⊔ c) \ (a ⊔ b)

/-- Material the repaid state still lacks. -/
def undershoot (a b c : L) : L := (a ⊔ b) \ (b ⊔ c)

/-- The repair band: both directional defects together. -/
def band (a b c : L) : L := overshoot a b c ⊔ undershoot a b c

theorem overshoot_eq (a b c : L) : overshoot a b c = c \ (a ⊔ b) := by
  rw [overshoot, sup_sdiff, sdiff_eq_bot_iff.mpr le_sup_right, bot_sup_eq]

theorem undershoot_eq (a b c : L) : undershoot a b c = a \ (b ⊔ c) := by
  rw [undershoot, sup_sdiff, sdiff_eq_bot_iff.mpr le_sup_left, sup_bot_eq]

/-- The band is one residual with a static debtor. -/
theorem band_eq (a b c : L) : band a b c = ((a \ c) ⊔ (c \ a)) \ b := by
  rw [band, overshoot_eq, undershoot_eq, sup_comm b c, ← sdiff_sdiff_left,
    ← sdiff_sdiff_left, ← sup_sdiff, sup_comm (c \ a) (a \ c)]

theorem overshoot_eq_bot_iff (a b c : L) :
    overshoot a b c = ⊥ ↔ c ≤ a ⊔ b := by
  rw [overshoot_eq, sdiff_eq_bot_iff]

/-- Soundness is exactly absence of undershoot. -/
theorem undershoot_eq_bot_iff (a b c : L) :
    undershoot a b c = ⊥ ↔ a ≤ b ⊔ c := by
  rw [undershoot_eq, sdiff_eq_bot_iff]

/-- Exact repayment is exactly absence of both defects. -/
theorem band_eq_bot_iff (a b c : L) : band a b c = ⊥ ↔ b ⊔ c = a ⊔ b := by
  rw [band, sup_eq_bot_iff, overshoot_eq_bot_iff, undershoot_eq_bot_iff,
    sup_eq_sup_iff, sdiff_le_iff, and_comm]

/-- A residual-shaped claim never overshoots, whatever creditor model
`d` it was computed against. -/
theorem overshoot_sdiff (a b d : L) : overshoot a b (a \ d) = ⊥ :=
  (overshoot_eq_bot_iff a b (a \ d)).mpr (sdiff_le.trans le_sup_left)

/-- The exact undershoot of a residual-shaped claim. -/
theorem undershoot_sdiff (a b d : L) :
    undershoot a b (a \ d) = (a \ b) \ (a \ d) := by
  rw [undershoot_eq, sdiff_sdiff_left]

/-- Any debtor-bounded claim has zero overshoot. -/
theorem overshoot_eq_bot_of_le {a c : L} (h : c ≤ a) (b : L) :
    overshoot a b c = ⊥ :=
  (overshoot_eq_bot_iff a b c).mpr (h.trans le_sup_left)

/-- The least claim has neither defect against any admissible
creditor. -/
theorem band_leastClaim (a : L) {B : Finset L} (hB : B.Nonempty) :
    ∀ b ∈ B, band a b (leastClaim a B hB) = ⊥ := fun b hb =>
  (band_eq_bot_iff a b _).mpr (exactAll_leastClaim a hB b hb)

end Defects

/-! ## Coalitions against the envelope

The reports `x` over a roster feed the `QuorumEnvelope` coalition
terms. The joined per-reporter claims of a coalition are one
residual, sound and exact for every creditor above the coalition
meet. Inside the envelope every coalition claim is exact and the
envelope claim is least. Q2 supplies feasibility of the envelope; the
claim laws use the envelope premise itself. -/

section Coalition

variable [GeneralizedCoheytingAlgebra L]

/-- The joined per-reporter claims of a nonempty coalition. -/
def coalitionClaim (a : L) (x : Fin n → L) (Q : Finset (Fin n))
    (hQ : Q.Nonempty) : L :=
  Q.sup' hQ fun i => a \ x i

/-- **Coalition residual identity.** -/
theorem coalitionClaim_eq (a : L) (x : Fin n → L) {Q : Finset (Fin n)}
    (hQ : Q.Nonempty) : coalitionClaim a x Q hQ = a \ Q.inf' hQ x :=
  sup'_sdiff_left a hQ x

theorem coalitionClaim_le_debtor (a : L) (x : Fin n → L)
    {Q : Finset (Fin n)} (hQ : Q.Nonempty) : coalitionClaim a x Q hQ ≤ a := by
  rw [coalitionClaim_eq]
  exact sdiff_le

/-- A coalition claim is sound against every creditor above the
coalition meet. -/
theorem coalitionClaim_sound {a b : L} {x : Fin n → L} {Q : Finset (Fin n)}
    (hQ : Q.Nonempty) (h : Q.inf' hQ x ≤ b) :
    a ≤ b ⊔ coalitionClaim a x Q hQ := by
  rw [coalitionClaim_eq, ← sdiff_le_iff]
  exact sdiff_le_sdiff_left h

/-- A coalition claim repays exactly against every creditor above the
coalition meet. -/
theorem coalitionClaim_exact {a b : L} {x : Fin n → L} {Q : Finset (Fin n)}
    (hQ : Q.Nonempty) (h : Q.inf' hQ x ≤ b) :
    b ⊔ coalitionClaim a x Q hQ = a ⊔ b :=
  (sup_eq_sup_iff a b _).mpr ⟨sdiff_le_iff.mpr (coalitionClaim_sound hQ h),
    (coalitionClaim_le_debtor a x hQ).trans le_sup_left⟩

/-- The envelope claim: the residual against the lower coalition
term. -/
def envelopeClaim (a : L) (𝒜 : AdversaryStructure n) (h𝒜 : 𝒜.Nonempty)
    (hne : ∀ A ∈ 𝒜, (Aᶜ : Finset (Fin n)).Nonempty) (x : Fin n → L) : L :=
  a \ lowTerm 𝒜 h𝒜 hne x

/-- Every coalition meet lies below the lower term. -/
theorem inf'_compl_le_lowTerm {𝒜 : AdversaryStructure n} (h𝒜 : 𝒜.Nonempty)
    (hne : ∀ A ∈ 𝒜, (Aᶜ : Finset (Fin n)).Nonempty) (x : Fin n → L)
    {A : Finset (Fin n)} (hA : A ∈ 𝒜) :
    (Aᶜ).inf' (hne A hA) x ≤ lowTerm 𝒜 h𝒜 hne x :=
  Finset.le_sup'
    (f := fun A : {A // A ∈ 𝒜} => (A.1ᶜ).inf' (hne A.1 A.2) x)
    (mem_attach _ ⟨A, hA⟩)

/-- The envelope claim never exceeds a coalition claim. -/
theorem envelopeClaim_le_coalitionClaim (a : L) {𝒜 : AdversaryStructure n}
    (h𝒜 : 𝒜.Nonempty) (hne : ∀ A ∈ 𝒜, (Aᶜ : Finset (Fin n)).Nonempty)
    (x : Fin n → L) {A : Finset (Fin n)} (hA : A ∈ 𝒜) :
    envelopeClaim a 𝒜 h𝒜 hne x ≤ coalitionClaim a x Aᶜ (hne A hA) := by
  rw [envelopeClaim, coalitionClaim_eq]
  exact sdiff_le_sdiff_left (inf'_compl_le_lowTerm h𝒜 hne x hA)

/-- Inside the envelope the envelope claim repays exactly. -/
theorem envelopeClaim_exact_of_hullValid (a : L) {𝒜 : AdversaryStructure n}
    (h𝒜 : 𝒜.Nonempty) (hne : ∀ A ∈ 𝒜, (Aᶜ : Finset (Fin n)).Nonempty)
    {x : Fin n → L} {b : L} (hv : HullValid 𝒜 x b) :
    b ⊔ envelopeClaim a 𝒜 h𝒜 hne x = a ⊔ b :=
  (sup_eq_sup_iff a b _).mpr
    ⟨sdiff_le_sdiff_left ((hullValid_iff_between h𝒜 hne x b).mp hv).1,
      sdiff_le.trans le_sup_left⟩

/-- Inside the envelope every coalition claim repays exactly. -/
theorem coalitionClaim_exact_of_hullValid (a : L) {𝒜 : AdversaryStructure n}
    (h𝒜 : 𝒜.Nonempty) (hne : ∀ A ∈ 𝒜, (Aᶜ : Finset (Fin n)).Nonempty)
    {x : Fin n → L} {b : L} (hv : HullValid 𝒜 x b) {A : Finset (Fin n)}
    (hA : A ∈ 𝒜) :
    b ⊔ coalitionClaim a x Aᶜ (hne A hA) = a ⊔ b :=
  coalitionClaim_exact (hne A hA)
    ((inf'_compl_le_lowTerm h𝒜 hne x hA).trans
      ((hullValid_iff_between h𝒜 hne x b).mp hv).1)

/-- **The envelope claim is least.** Under Q2 a claim is sound on the
whole envelope exactly when it dominates the envelope claim. -/
theorem envelopeClaim_le_iff (a : L) {𝒜 : AdversaryStructure n}
    (h𝒜 : 𝒜.Nonempty) (hQ : Q2 𝒜) (x : Fin n → L) (c : L) :
    (∀ b, HullValid 𝒜 x b → a ≤ b ⊔ c) ↔
      envelopeClaim a 𝒜 h𝒜 hQ.honest_nonempty x ≤ c := by
  constructor
  · intro h
    exact sdiff_le_iff.mpr (h _ (hullValid_lowTerm h𝒜 hQ x))
  · intro h b hv
    have hlow := ((hullValid_iff_between h𝒜 hQ.honest_nonempty x b).mp hv).1
    exact sdiff_le_iff.mp ((sdiff_le_sdiff_left hlow).trans h)

/-- A synthetic creditor `g`: its claim is universally sound exactly
when it dominates the least claim. -/
theorem soundAll_sdiff_iff (a : L) {B : Finset L} (hB : B.Nonempty) (g : L) :
    SoundAll a B (a \ g) ↔ a \ lo B hB ≤ a \ g :=
  soundAll_iff a hB (a \ g)

/-- **Synthetic-aggregate criterion.** For a synthetic creditor above
the lower bound, universal soundness is exactly equality with the
least claim. Envelope membership alone is not enough. -/
theorem soundAll_sdiff_iff_eq (a : L) {B : Finset L} (hB : B.Nonempty)
    {g : L} (hg : lo B hB ≤ g) :
    SoundAll a B (a \ g) ↔ a \ g = a \ lo B hB := by
  rw [soundAll_sdiff_iff a hB]
  exact ⟨fun h => le_antisymm (sdiff_le_sdiff_left hg) h, fun h => h.ge⟩

/-- On a collapsed envelope every synthetic creditor inside it yields
the envelope claim. Self-duality supplies the collapse on
distributive carriers (`collapse_of_selfDual`); it does not equate
the coalition claims, as the exhibits show. -/
theorem sdiff_eq_envelopeClaim_of_collapse (a : L) {𝒜 : AdversaryStructure n}
    (h𝒜 : 𝒜.Nonempty) (hne : ∀ A ∈ 𝒜, (Aᶜ : Finset (Fin n)).Nonempty)
    (hc : Collapse 𝒜 h𝒜 hne L) (x : Fin n → L) {g : L}
    (hlow : lowTerm 𝒜 h𝒜 hne x ≤ g) (hhigh : g ≤ highTerm 𝒜 h𝒜 hne x) :
    a \ g = envelopeClaim a 𝒜 h𝒜 hne x := by
  rw [envelopeClaim, le_antisymm hlow ((hc x).symm ▸ hhigh)]

/-- Joining the coalition claims over the whole family is the residual
against the meet of the coalition meets: conservative, never below
any single coalition claim. -/
theorem sup'_coalitionClaim (a : L) {𝒜 : AdversaryStructure n}
    (h𝒜 : 𝒜.Nonempty) (hne : ∀ A ∈ 𝒜, (Aᶜ : Finset (Fin n)).Nonempty)
    (x : Fin n → L) :
    (𝒜.attach.sup' (Finset.attach_nonempty_iff.mpr h𝒜) fun A =>
        coalitionClaim a x A.1ᶜ (hne A.1 A.2)) =
      a \ 𝒜.attach.inf' (Finset.attach_nonempty_iff.mpr h𝒜) fun A =>
        (A.1ᶜ).inf' (hne A.1 A.2) x := by
  rw [← sup'_sdiff_left]
  exact sup'_congr _ rfl fun A _ => coalitionClaim_eq a x _

end Coalition

/-! ## Transfer

A join map carries a proved claim and bounds the recomputed residual
from above. A map preserving both joins and residuals composes
exactly with every positive creditor term: the coalition terms and
every lattice polynomial in the reports. The envelope itself may
still leak under such a map; the composed claim does not. -/

section PositiveTerms

/-- Positive lattice terms in finitely many creditor inputs. -/
inductive Term (ι : Type*) : Type _
  | var (i : ι) : Term ι
  | sup (p q : Term ι) : Term ι
  | inf (p q : Term ι) : Term ι

variable [Lattice L]

/-- Evaluation of a positive term at an assignment. -/
def Term.eval (x : ι → L) : Term ι → L
  | .var i => x i
  | .sup p q => p.eval x ⊔ q.eval x
  | .inf p q => p.eval x ⊓ q.eval x

end PositiveTerms

section Transfer

variable [GeneralizedCoheytingAlgebra L] [GeneralizedCoheytingAlgebra M]

/-- Residual laxity under a join map. -/
theorem map_sdiff_le (φ : SupHom L M) (a b : L) : φ a \ φ b ≤ φ (a \ b) := by
  rw [sdiff_le_iff, ← map_sup]
  exact OrderHomClass.mono φ le_sup_sdiff

/-- A join map carries soundness. -/
theorem map_sound (φ : SupHom L M) {a b c : L} (h : a ≤ b ⊔ c) :
    φ a ≤ φ b ⊔ φ c := by
  rw [← map_sup]
  exact OrderHomClass.mono φ h

/-- A join map carries exact repayment. -/
theorem map_exact (φ : SupHom L M) {a b c : L} (h : b ⊔ c = a ⊔ b) :
    φ b ⊔ φ c = φ a ⊔ φ b := by
  rw [← map_sup, ← map_sup, h]

/-- A join map carries the envelope claim one-sidedly: the recomputed
target claim never exceeds the mapped source claim. -/
theorem envelopeClaim_map_le (φ : SupHom L M) (a : L)
    {𝒜 : AdversaryStructure n} (h𝒜 : 𝒜.Nonempty)
    (hne : ∀ A ∈ 𝒜, (Aᶜ : Finset (Fin n)).Nonempty) (x : Fin n → L) :
    envelopeClaim (φ a) 𝒜 h𝒜 hne (φ ∘ x) ≤ φ (envelopeClaim a 𝒜 h𝒜 hne x) :=
  (sdiff_le_sdiff_left (map_lowTerm_le φ h𝒜 hne x)).trans (map_sdiff_le φ _ _)

/-- Residuals against a joined family compose through a map that
composes with each member, for every debtor. -/
theorem map_sdiff_sup' (φ : L → M) {s : Finset ι} (hs : s.Nonempty)
    {g : ι → L} {g' : ι → M}
    (ih : ∀ i ∈ s, ∀ a, φ (a \ g i) = φ a \ g' i) :
    ∀ a, φ (a \ s.sup' hs g) = φ a \ s.sup' hs g' := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    intro a
    simp only [sup'_singleton]
    exact ih i (mem_singleton_self i) a
  | cons i s hi hs ihs =>
    intro a
    rw [sup'_cons hs, sup'_cons hs, ← sdiff_sdiff_left, ← sdiff_sdiff_left,
      ihs (fun j hj => ih j (mem_cons_of_mem hj)), ih i (mem_cons_self i s)]

/-- Residuals against a met family compose through a join map that
composes with each member, for every debtor. -/
theorem map_sdiff_inf' (φ : L → M) (hsup : ∀ p q, φ (p ⊔ q) = φ p ⊔ φ q)
    {s : Finset ι} (hs : s.Nonempty) {g : ι → L} {g' : ι → M}
    (ih : ∀ i ∈ s, ∀ a, φ (a \ g i) = φ a \ g' i) :
    ∀ a, φ (a \ s.inf' hs g) = φ a \ s.inf' hs g' := by
  intro a
  rw [← sup'_sdiff_left a hs g, ← sup'_sdiff_left (φ a) hs g',
    apply_sup'_eq_sup'_comp hs φ hsup]
  exact sup'_congr _ rfl fun i hi => ih i hi a

/-- **Exact composition with the lower coalition term.** A map that
preserves joins and residuals commutes with the claim against the
lower term, although it need not preserve the term. -/
theorem map_sdiff_lowTerm (φ : L → M) (hsup : ∀ p q, φ (p ⊔ q) = φ p ⊔ φ q)
    (hsdiff : ∀ p q, φ (p \ q) = φ p \ φ q) (a : L)
    {𝒜 : AdversaryStructure n} (h𝒜 : 𝒜.Nonempty)
    (hne : ∀ A ∈ 𝒜, (Aᶜ : Finset (Fin n)).Nonempty) (x : Fin n → L) :
    φ (a \ lowTerm 𝒜 h𝒜 hne x) = φ a \ lowTerm 𝒜 h𝒜 hne (φ ∘ x) := by
  unfold lowTerm
  refine map_sdiff_sup' φ _ (fun A _ => ?_) a
  exact map_sdiff_inf' φ hsup _ fun i _ a' => hsdiff a' (x i)

/-- **Exact composition with the upper coalition term.** -/
theorem map_sdiff_highTerm (φ : L → M) (hsup : ∀ p q, φ (p ⊔ q) = φ p ⊔ φ q)
    (hsdiff : ∀ p q, φ (p \ q) = φ p \ φ q) (a : L)
    {𝒜 : AdversaryStructure n} (h𝒜 : 𝒜.Nonempty)
    (hne : ∀ A ∈ 𝒜, (Aᶜ : Finset (Fin n)).Nonempty) (x : Fin n → L) :
    φ (a \ highTerm 𝒜 h𝒜 hne x) = φ a \ highTerm 𝒜 h𝒜 hne (φ ∘ x) := by
  unfold highTerm
  refine map_sdiff_inf' φ hsup _ (fun A _ => ?_) a
  exact map_sdiff_sup' φ _ fun i _ a' => hsdiff a' (x i)

/-- **Exact composition with every positive creditor term.** The
proof is exchange and currying; no frontier representation is
used. -/
theorem map_sdiff_eval (φ : L → M) (hsup : ∀ p q, φ (p ⊔ q) = φ p ⊔ φ q)
    (hsdiff : ∀ p q, φ (p \ q) = φ p \ φ q) (x : ι → L) (t : Term ι) :
    ∀ a, φ (a \ t.eval x) = φ a \ t.eval (φ ∘ x) := by
  induction t with
  | var i => intro a; exact hsdiff a (x i)
  | sup p q ihp ihq =>
    intro a
    simp only [Term.eval]
    rw [← sdiff_sdiff_left, ← sdiff_sdiff_left, ihq, ihp]
  | inf p q ihp ihq =>
    intro a
    simp only [Term.eval]
    rw [sdiff_inf, sdiff_inf, hsup, ihp, ihq]

end Transfer

/-! ## Reindexing lower sets

Direct image along an order-reflecting map preserves residuals
(`ResidualReindexing`) and joins (`WorldReindexing`), so it composes
exactly with the envelope claim, while the lower term itself is only
lax under the same map (`map_lowTerm_le`). -/

section Reindexing

open WorldReindexing ResidualReindexing

variable {α β : Type*} [Preorder α] [Preorder β]

/-- Order-reflecting direct image commutes with the envelope claim. -/
theorem lowerMap_sdiff_lowTerm_of_orderReflecting {f : α →o β}
    (hf : OrderReflecting f) (a : LowerSet α) {𝒜 : AdversaryStructure n}
    (h𝒜 : 𝒜.Nonempty) (hne : ∀ A ∈ 𝒜, (Aᶜ : Finset (Fin n)).Nonempty)
    (x : Fin n → LowerSet α) :
    lowerMap f (a \ lowTerm 𝒜 h𝒜 hne x) =
      lowerMap f a \ lowTerm 𝒜 h𝒜 hne (lowerMap f ∘ x) :=
  map_sdiff_lowTerm (lowerMap f) (lowerMap_sup f)
    (fun p q => lowerMap_sdiff_of_orderReflecting hf p q) a h𝒜 hne x

/-- Order-reflecting direct image commutes with the claim against every
positive creditor term. -/
theorem lowerMap_sdiff_eval_of_orderReflecting {f : α →o β}
    (hf : OrderReflecting f) (x : ι → LowerSet α) (t : Term ι) (a : LowerSet α) :
    lowerMap f (a \ t.eval x) = lowerMap f a \ t.eval (lowerMap f ∘ x) :=
  map_sdiff_eval (lowerMap f) (lowerMap_sup f)
    (fun p q => lowerMap_sdiff_of_orderReflecting hf p q) x t a

end Reindexing

/-! ## Chains and products of chains

A linear order with a bottom is a generalized co-Heyting algebra with
the all-or-nothing residual. The instance is local to this section so
that no carrier acquires a second residual. On the natural numbers the
residual is `Repair.chainResidual`, the denotation of the shipped
`difference`. Chains satisfy the creditor-join law, hence so does every
product of chains, which discharges the lower endpoint theorem there. -/

section Chain

variable {C : Type*} [LinearOrder C] [OrderBot C]

variable (C) in
/-- The all-or-nothing residual on a chain with a bottom. -/
abbrev chainCoheyting : GeneralizedCoheytingAlgebra C where
  __ := LinearOrder.toLattice
  __ := ‹OrderBot C›
  sdiff a b := if a ≤ b then ⊥ else a
  sdiff_le_iff a b c := by
    split_ifs with h
    · exact iff_of_true bot_le (le_sup_of_le_left h)
    · rw [le_sup_iff, or_iff_right h]

attribute [local instance] chainCoheyting

theorem chain_sdiff_def (a b : C) : a \ b = if a ≤ b then ⊥ else a := rfl

/-- The chain residual takes two values. -/
theorem chain_sdiff_eq_bot_or_eq (a b : C) : a \ b = ⊥ ∨ a \ b = a := by
  rw [chain_sdiff_def]
  split_ifs <;> simp

/-- The creditor-join law on a chain. -/
theorem chain_sdiff_sup (a b c : C) : a \ (b ⊔ c) = (a \ b) ⊓ (a \ c) := by
  simp only [chain_sdiff_def]
  by_cases hb : a ≤ b
  · rw [if_pos (le_sup_of_le_left hb), if_pos hb, bot_inf_eq]
  · by_cases hc : a ≤ c
    · rw [if_pos (le_sup_of_le_right hc), if_pos hc, inf_bot_eq]
    · rw [if_neg (by rw [le_sup_iff]; exact not_or.mpr ⟨hb, hc⟩), if_neg hb,
        if_neg hc, inf_idem]

/-- Directional defects are disjoint on a chain. -/
theorem chain_disjoint_defects (a b c : C) :
    overshoot a b c ⊓ undershoot a b c = ⊥ := by
  rw [overshoot_eq, undershoot_eq]
  by_cases h : c ≤ a ⊔ b
  · rw [chain_sdiff_def c, if_pos h, bot_inf_eq]
  · have hac : a ≤ b ⊔ c :=
      le_sup_of_le_right
        (le_of_lt (not_le.mp fun hca => h (le_sup_of_le_left hca)))
    rw [chain_sdiff_def a, if_pos hac, inf_bot_eq]

/-- On the natural numbers the local residual is the station residual
of `Repair`, the denotation of the shipped `difference`. -/
theorem chainResidual_eq_sdiff (a b : ℕ) : Repair.chainResidual a b = a \ b :=
  rfl

/-- The creditor-join law on a product of chains. -/
theorem pi_sdiff_sup (a b c : ι → C) : a \ (b ⊔ c) = (a \ b) ⊓ (a \ c) :=
  funext fun i => by
    simp only [Pi.sdiff_apply, Pi.sup_apply, Pi.inf_apply]
    exact chain_sdiff_sup _ _ _

/-- **Product lower endpoint.** On a product of chains the meet of the
claim range is the residual against the upper bound. -/
theorem inf'_claimRange_pi [DecidableEq (ι → C)] (a : ι → C)
    {B : Finset (ι → C)} (hB : B.Nonempty) :
    (claimRange a B).inf' (hB.image _) id = a \ hi B hB :=
  inf'_claimRange_of_sdiff_sup pi_sdiff_sup a hB

/-- The claim on a product of chains carries the debtor's own
coordinate or nothing. -/
theorem pi_sdiff_apply_eq_bot_or_eq (a b : ι → C) (i : ι) :
    (a \ b) i = ⊥ ∨ (a \ b) i = a i := by
  rw [Pi.sdiff_apply]
  exact chain_sdiff_eq_bot_or_eq _ _

end Chain

end ClaimEnvelope

/-! ## Axiom footprints -/

/-- info: 'MinervaOrder.ClaimEnvelope.sup'_sdiff_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.sup'_sdiff_left

/-- info: 'MinervaOrder.ClaimEnvelope.sup'_sdiff_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.sup'_sdiff_right

/-- info: 'MinervaOrder.ClaimEnvelope.inf'_sdiff_left_of_sdiff_sup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.inf'_sdiff_left_of_sdiff_sup

/-- info: 'MinervaOrder.ClaimEnvelope.lo_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.lo_le

/-- info: 'MinervaOrder.ClaimEnvelope.le_hi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.le_hi

/-- info: 'MinervaOrder.ClaimEnvelope.sup_eq_sup_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.sup_eq_sup_iff

/-- info: 'MinervaOrder.ClaimEnvelope.soundAll_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.soundAll_iff

/-- info: 'MinervaOrder.ClaimEnvelope.soundSome_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.soundSome_iff

/-- info: 'MinervaOrder.ClaimEnvelope.exactAll_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.exactAll_iff

/-- info: 'MinervaOrder.ClaimEnvelope.exactAll_inf_of_soundAll' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.exactAll_inf_of_soundAll

/-- info: 'MinervaOrder.ClaimEnvelope.soundAll_leastClaim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.soundAll_leastClaim

/-- info: 'MinervaOrder.ClaimEnvelope.exactAll_leastClaim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.exactAll_leastClaim

/-- info: 'MinervaOrder.ClaimEnvelope.leastClaim_le_of_soundAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.leastClaim_le_of_soundAll

/-- info: 'MinervaOrder.ClaimEnvelope.leastClaim_le_debtor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.leastClaim_le_debtor

/-- info: 'MinervaOrder.ClaimEnvelope.soundAll_iff_of_lo_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.soundAll_iff_of_lo_eq

/-- info: 'MinervaOrder.ClaimEnvelope.soundAll_both_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.soundAll_both_iff

/-- info: 'MinervaOrder.ClaimEnvelope.sdiff_mem_Icc_of_mem_Icc' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.sdiff_mem_Icc_of_mem_Icc

/-- info: 'MinervaOrder.ClaimEnvelope.mem_claimRange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.mem_claimRange

/-- info: 'MinervaOrder.ClaimEnvelope.sup'_claimRange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.sup'_claimRange

/-- info: 'MinervaOrder.ClaimEnvelope.sdiff_hi_le_inf'_claimRange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.sdiff_hi_le_inf'_claimRange

/-- info: 'MinervaOrder.ClaimEnvelope.inf'_claimRange_of_sdiff_sup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.inf'_claimRange_of_sdiff_sup

/-- info: 'MinervaOrder.ClaimEnvelope.sdiff_lo_mem_claimRange_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.sdiff_lo_mem_claimRange_iff

/-- info: 'MinervaOrder.ClaimEnvelope.overshoot_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.overshoot_eq

/-- info: 'MinervaOrder.ClaimEnvelope.undershoot_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.undershoot_eq

/-- info: 'MinervaOrder.ClaimEnvelope.band_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.band_eq

/-- info: 'MinervaOrder.ClaimEnvelope.overshoot_eq_bot_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.overshoot_eq_bot_iff

/-- info: 'MinervaOrder.ClaimEnvelope.undershoot_eq_bot_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.undershoot_eq_bot_iff

/-- info: 'MinervaOrder.ClaimEnvelope.band_eq_bot_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.band_eq_bot_iff

/-- info: 'MinervaOrder.ClaimEnvelope.overshoot_sdiff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.overshoot_sdiff

/-- info: 'MinervaOrder.ClaimEnvelope.undershoot_sdiff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.undershoot_sdiff

/-- info: 'MinervaOrder.ClaimEnvelope.overshoot_eq_bot_of_le' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.overshoot_eq_bot_of_le

/-- info: 'MinervaOrder.ClaimEnvelope.band_leastClaim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.band_leastClaim

/-- info: 'MinervaOrder.ClaimEnvelope.coalitionClaim_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.coalitionClaim_eq

/-- info: 'MinervaOrder.ClaimEnvelope.coalitionClaim_le_debtor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.coalitionClaim_le_debtor

/-- info: 'MinervaOrder.ClaimEnvelope.coalitionClaim_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.coalitionClaim_sound

/-- info: 'MinervaOrder.ClaimEnvelope.coalitionClaim_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.coalitionClaim_exact

/-- info: 'MinervaOrder.ClaimEnvelope.inf'_compl_le_lowTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.inf'_compl_le_lowTerm

/-- info: 'MinervaOrder.ClaimEnvelope.envelopeClaim_le_coalitionClaim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.envelopeClaim_le_coalitionClaim

/-- info: 'MinervaOrder.ClaimEnvelope.envelopeClaim_exact_of_hullValid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.envelopeClaim_exact_of_hullValid

/-- info: 'MinervaOrder.ClaimEnvelope.coalitionClaim_exact_of_hullValid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.coalitionClaim_exact_of_hullValid

/-- info: 'MinervaOrder.ClaimEnvelope.envelopeClaim_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.envelopeClaim_le_iff

/-- info: 'MinervaOrder.ClaimEnvelope.soundAll_sdiff_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.soundAll_sdiff_iff

/-- info: 'MinervaOrder.ClaimEnvelope.soundAll_sdiff_iff_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.soundAll_sdiff_iff_eq

/-- info: 'MinervaOrder.ClaimEnvelope.sdiff_eq_envelopeClaim_of_collapse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.sdiff_eq_envelopeClaim_of_collapse

/-- info: 'MinervaOrder.ClaimEnvelope.sup'_coalitionClaim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.sup'_coalitionClaim

/-- info: 'MinervaOrder.ClaimEnvelope.map_sdiff_le' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.map_sdiff_le

/-- info: 'MinervaOrder.ClaimEnvelope.map_sound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.map_sound

/-- info: 'MinervaOrder.ClaimEnvelope.map_exact' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.map_exact

/-- info: 'MinervaOrder.ClaimEnvelope.envelopeClaim_map_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.envelopeClaim_map_le

/-- info: 'MinervaOrder.ClaimEnvelope.map_sdiff_sup'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.map_sdiff_sup'

/-- info: 'MinervaOrder.ClaimEnvelope.map_sdiff_inf'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.map_sdiff_inf'

/-- info: 'MinervaOrder.ClaimEnvelope.map_sdiff_lowTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.map_sdiff_lowTerm

/-- info: 'MinervaOrder.ClaimEnvelope.map_sdiff_highTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.map_sdiff_highTerm

/-- info: 'MinervaOrder.ClaimEnvelope.map_sdiff_eval' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.map_sdiff_eval

/-- info: 'MinervaOrder.ClaimEnvelope.lowerMap_sdiff_lowTerm_of_orderReflecting' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.lowerMap_sdiff_lowTerm_of_orderReflecting

/-- info: 'MinervaOrder.ClaimEnvelope.lowerMap_sdiff_eval_of_orderReflecting' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.lowerMap_sdiff_eval_of_orderReflecting

/-- info: 'MinervaOrder.ClaimEnvelope.chain_sdiff_def' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.chain_sdiff_def

/-- info: 'MinervaOrder.ClaimEnvelope.chain_sdiff_eq_bot_or_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.chain_sdiff_eq_bot_or_eq

/-- info: 'MinervaOrder.ClaimEnvelope.chain_sdiff_sup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.chain_sdiff_sup

/-- info: 'MinervaOrder.ClaimEnvelope.chain_disjoint_defects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.chain_disjoint_defects

/-- info: 'MinervaOrder.ClaimEnvelope.chainResidual_eq_sdiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.chainResidual_eq_sdiff

/-- info: 'MinervaOrder.ClaimEnvelope.pi_sdiff_sup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.pi_sdiff_sup

/-- info: 'MinervaOrder.ClaimEnvelope.inf'_claimRange_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.inf'_claimRange_pi

/-- info: 'MinervaOrder.ClaimEnvelope.pi_sdiff_apply_eq_bot_or_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ClaimEnvelope.pi_sdiff_apply_eq_bot_or_eq

end MinervaOrder
