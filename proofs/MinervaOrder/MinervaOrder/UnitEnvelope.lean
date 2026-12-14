import MinervaOrder.SignedEnvelope

/-!
# Certified one-level behavior

Raw target magnitudes and one-level enablement are different observations. This module
keeps the original raw-arc law intact and proves the transfer through the canonical unit
target. Cross-monotone enablement is exactly the behavior admitting a safe representative;
it gives least closure through the existing fair-closure theorem. It is not a complete
confluence test, and it does not change target jumps into unit steps.

Non-retention is constant top on the full box. Every permissive envelope has a constant-top
realization; an unwitnessable permission is not an unrealizable envelope.
-/

namespace MinervaOrder.UnitEnvelope

open MinervaOrder.SignedEnvelope MinervaOrder.FairClosure

variable {ι : Type*} [DecidableEq ι] {h : ι → ℕ}

/-- No positive self-arc means the inflationary target is constantly its height. -/
theorem no_posSelf_iff_constant_top {F : Net h} (hF : Inflationary F) (i : ι) :
    ¬Arc F i i 1 ↔ ∀ x, (F x).1 i = h i := by
  constructor
  · intro hno x
    exact le_antisymm ((F x).2 i) (by
      by_contra hn
      exact hno (posSelf_of_lt hF _ x rfl (lt_of_not_ge hn)))
  · intro ht ha
    obtain ⟨x, hx, hlt⟩ := arc_pos_iff.mp ha
    rw [ht x, ht (raise x i hx)] at hlt
    exact lt_irrefl _ hlt

/-- The constant-top network inhabits every permitted envelope. -/
def topNet (h : ι → ℕ) : Net h := fun _ => ⟨h, le_rfl⟩

omit [DecidableEq ι] in
theorem topNet_inflationary : Inflationary (topNet h) := fun x => x.2

theorem topNet_realizes (E : Envelope ι) : Realizes E (topNet h) := by
  intro j i s ha
  obtain ⟨x, hx, hs⟩ := ha
  simp [topNet] at hs

/-- The target containing only the enabled one-level raise, with no overshoot. -/
def unitTarget (F : Net h) : Net h := fun x =>
  ⟨fun i => if Enabled F x i then x.1 i + 1 else x.1 i, fun i => by
    change (if Enabled F x i then x.1 i + 1 else x.1 i) ≤ h i
    split_ifs with hx
    · exact hx.lt_height
    · exact x.2 i⟩

omit [DecidableEq ι] in
theorem unitTarget_inflationary (F : Net h) : Inflationary (unitTarget F) := by
  intro x i
  simp only [unitTarget]
  split_ifs <;> omega

omit [DecidableEq ι] in
theorem unitTarget_le_succ (F : Net h) (x : Box h) (i : ι) :
    (unitTarget F x).1 i ≤ x.1 i + 1 := by
  simp only [unitTarget]
  split_ifs <;> omega

omit [DecidableEq ι] in
@[simp] theorem enabled_unitTarget (F : Net h) (x : Box h) (i : ι) :
    Enabled (unitTarget F) x i ↔ Enabled F x i := by
  simp only [enabled_iff, unitTarget]
  split_ifs <;> omega

/-- Equality of the complete action family includes disabled selections and all schedules. -/
@[simp] theorem unit_unitTarget (F : Net h) : unit (unitTarget F) = unit F := by
  funext i x
  by_cases hx : Enabled F x i
  · rw [unit_of_enabled ((enabled_unitTarget F x i).mpr hx), unit_of_enabled hx]
    rfl
  · rw [unit_of_not_enabled (fun hz => hx ((enabled_unitTarget F x i).mp hz)), unit_of_not_enabled hx]

omit [DecidableEq ι] in
@[simp] theorem unitTarget_idempotent (F : Net h) : unitTarget (unitTarget F) = unitTarget F := by
  funext x
  apply Subtype.ext
  funext i
  change (if Enabled (unitTarget F) x i then x.1 i + 1 else x.1 i) =
    (if Enabled F x i then x.1 i + 1 else x.1 i)
  simp only [enabled_unitTarget]

/-- Fixed points are preserved when the original target is inflationary. -/
theorem unitTarget_fixed_iff {F : Net h} (hF : Inflationary F) (x : Box h) :
    unitTarget F x = x ↔ F x = x := by
  rw [← commonFixed_unit_iff (unitTarget_inflationary F), unit_unitTarget,
    commonFixed_unit_iff hF]

/-- Cross enablement is checked on every lawful box adjacency, not just executable steps. -/
def CrossEnabled (F : Net h) : Prop :=
  ∀ (x : Box h) (j i : ι) (hj : x.1 j < h j), j ≠ i →
    Enabled F x i → Enabled F (raise x j hj) i

theorem crossEnabled_iff_noCrossNegative (F : Net h) :
    CrossEnabled F ↔ NoCrossNegative (unitTarget F) := by
  constructor
  · intro hc j i hji ha
    obtain ⟨x, hj, hlt⟩ := arc_neg_iff.mp ha
    have heq : (raise x j hj).1 i = x.1 i := raise_apply_ne x hj (Ne.symm hji)
    by_cases hx : Enabled F x i
    · have hy := hc x j i hj hji hx
      simp only [unitTarget, if_pos hx, if_pos hy, heq, lt_self_iff_false] at hlt
    · by_cases hy : Enabled F (raise x j hj) i
      · simp only [unitTarget, if_neg hx, if_pos hy, heq] at hlt; omega
      · simp only [unitTarget, if_neg hx, if_neg hy, heq] at hlt; omega
  · intro hn x j i hj hji hx
    by_contra hy
    apply hn j i hji
    apply arc_neg_iff.mpr
    refine ⟨x, hj, ?_⟩
    simp only [unitTarget, if_pos hx, if_neg hy, raise_apply_ne x hj (Ne.symm hji)]
    omega

/-- Every canonical unit target is monotone in its own coordinate. -/
theorem unitTarget_no_negSelf (F : Net h) (i : ι) : ¬Arc (unitTarget F) i i (-1) := by
  intro ha
  obtain ⟨x, hi, hlt⟩ := arc_neg_iff.mp ha
  have hl := unitTarget_inflationary F (raise x i hi) i
  have hu := unitTarget_le_succ F x i
  simp only [raise_apply_self] at hl
  omega

theorem crossEnabled_iff_monotone [Fintype ι] (F : Net h) :
    CrossEnabled F ↔ Monotone (unitTarget F) := by
  constructor
  · intro hc x y hxy i
    apply fullMono (F := unitTarget F) (i := i) _ hxy
    intro j
    by_cases hji : j = i
    · subst j; exact unitTarget_no_negSelf F i
    · exact (crossEnabled_iff_noCrossNegative F).mp hc j i hji
  · intro hm
    apply (crossEnabled_iff_noCrossNegative F).mpr
    intro j i _ ha
    obtain ⟨x, hj, hlt⟩ := arc_neg_iff.mp ha
    exact not_lt_of_ge (hm (le_raise x j hj) i) hlt

/-- Target monotonicity is precisely monotonicity of every actual unit action. -/
theorem unitTarget_monotone_iff (F : Net h) :
    Monotone (unitTarget F) ↔ ∀ i, Monotone (unit F i) := by
  have hcoord : ∀ x i, (unit F i x).1 i = (unitTarget F x).1 i := by
    intro x i
    by_cases hx : Enabled F x i
    · rw [unit_of_enabled hx]; simp only [fire, raise_apply_self, unitTarget, if_pos hx]
    · rw [unit_of_not_enabled hx]; simp only [unitTarget, if_neg hx]
  constructor
  · intro hm i x y hxy k
    by_cases hki : k = i
    · subst k; rw [hcoord, hcoord]; exact hm hxy i
    · have hn : ∀ z, (unit F i z).1 k = z.1 k := by
        intro z
        by_cases hz : Enabled F z i
        · rw [unit_of_enabled hz]; exact raise_apply_ne _ _ hki
        · rw [unit_of_not_enabled hz]
      rw [hn, hn]; exact hxy k
  · intro hm x y hxy i
    rw [← hcoord, ← hcoord]
    exact hm i hxy i

theorem leastClosure_of_crossEnabled [Fintype ι] [Nonempty ι] {F : Net h}
    (hc : CrossEnabled F) (s : Box h) : LeastClosure (unit F) s :=
  leastClosure_of_monotone s (fun i x => le_unit F i x)
    ((unitTarget_monotone_iff F).mp ((crossEnabled_iff_monotone F).mp hc))

theorem not_fork_of_crossEnabled [Fintype ι] [Nonempty ι] {F : Net h}
    (hF : Inflationary F) (hc : CrossEnabled F) (s : Box h) : ¬Fork F s :=
  (not_fork_iff_determinate hF s).mpr (LeastClosure.determinate (leastClosure_of_crossEnabled hc s))

/-- Safe exact raw graphs and absence of negative cross-arcs agree for inflationary targets. -/
theorem safe_exact_iff {F : Net h} (hF : Inflationary F) :
    Safe (Arc F) ↔ NoCrossNegative F :=
  ⟨fun hs => noCrossNegative_of_safe hF hs (fun _ _ _ ha => ha),
    fun hn j i hji ha => False.elim (hn j i hji ha)⟩

/-- The canonical unit target captures every behavior with an admitted representative. -/
theorem admitted_representative_iff [Fintype ι] (F : Net h) :
    (∃ G : Net h, Inflationary G ∧ unit G = unit F ∧ Safe (Arc G)) ↔ CrossEnabled F := by
  constructor
  · rintro ⟨G, hG, heq, hs⟩
    apply (crossEnabled_iff_monotone F).mpr
    apply (unitTarget_monotone_iff F).mpr
    intro i
    rw [← heq]
    exact unit_mono ((safe_exact_iff hG).mp hs) i
  · intro hc
    exact ⟨unitTarget F, unitTarget_inflationary F, unit_unitTarget F,
      (safe_exact_iff (unitTarget_inflationary F)).mpr ((crossEnabled_iff_noCrossNegative F).mp hc)⟩

/-- Among inflationary targets with the same unit actions, the canonical target is least. -/
theorem unitTarget_le_representative {F G : Net h} (hG : Inflationary G)
    (heq : unit G = unit F) : ∀ x, unitTarget F x ≤ G x := by
  intro x i
  by_cases hx : Enabled F x i
  · have hg : Enabled G x i := by
      apply (unit_ne_iff G i x).mp
      rw [heq]
      exact (unit_ne_iff F i x).mpr hx
    change x.1 i < (G x).1 i at hg
    simpa only [unitTarget, if_pos hx] using Nat.succ_le_of_lt hg
  · simpa only [unitTarget, if_neg hx] using hG x i

/-- Raw target decrease from two to one is invisible to one-level enablement. -/
def masked : Net ![2, 1] := fun x =>
  ⟨![if x.1 0 > 0 ∨ x.1 1 = 0 then 2 else 1, 1], by
    intro i
    fin_cases i <;> simp
    split_ifs <;> omega⟩

theorem masked_inflationary : Inflationary masked := by
  intro x i
  have h0 := x.2 0
  have h1 := x.2 1
  fin_cases i
  · change x.1 0 ≤ if x.1 0 > 0 ∨ x.1 1 = 0 then 2 else 1
    change x.1 0 ≤ 2 at h0
    split_ifs <;> omega
  · exact h1

theorem masked_enabled (x : Box ![2, 1]) (i : Fin 2) :
    Enabled masked x i ↔ x.1 i < ![2, 1] i := by
  fin_cases i
  · change (x.1 0 < if x.1 0 > 0 ∨ x.1 1 = 0 then 2 else 1) ↔ x.1 0 < 2
    split_ifs <;> omega
  · rfl

theorem masked_crossEnabled : CrossEnabled masked := by
  intro x j i hj hji hx
  rw [masked_enabled, raise_apply_ne x hj (Ne.symm hji)]
  exact (masked_enabled x i).mp hx

theorem masked_negative_cross : Arc masked 1 0 (-1) := by
  apply arc_neg_iff.mpr
  refine ⟨⟨![0, 0], by intro i; fin_cases i <;> decide⟩, by decide, ?_⟩
  decide

theorem masked_raw_refused : ¬Safe (Arc masked) := by
  intro hs
  exact (safe_exact_iff masked_inflationary).mp hs 1 0 (by decide) masked_negative_cross

theorem masked_leastClosure (s : Box ![2, 1]) : LeastClosure (unit masked) s :=
  leastClosure_of_crossEnabled masked_crossEnabled s

/-- A raw certificate proves both obligations for the original target denotation. -/
structure RawCertificate (E : Envelope ι) (F : Net h) : Prop where
  inflationary : Inflationary F
  covers : Realizes E F

/-- An operational certificate names the original target but covers its unit representative.
It does not exclude any raw arc of the original target. -/
structure OperationalCertificate (E : Envelope ι) (F : Net h) : Prop where
  inflationary : Inflationary F
  covers_unit : Realizes E (unitTarget F)

theorem RawCertificate.leastClosure [Fintype ι] [Nonempty ι] {E : Envelope ι} {F : Net h}
    (cert : RawCertificate E F) (hs : Safe E) (s : Box h) : LeastClosure (unit F) s :=
  leastClosure_of_noCrossNegative (noCrossNegative_of_safe cert.inflationary hs cert.covers) s

theorem OperationalCertificate.leastClosure [Fintype ι] [Nonempty ι]
    {E : Envelope ι} {F : Net h} (cert : OperationalCertificate E F) (hs : Safe E) (s : Box h) :
    LeastClosure (unit F) s := by
  have hc := leastClosure_of_noCrossNegative
    (noCrossNegative_of_safe (unitTarget_inflationary F) hs cert.covers_unit) s
  rwa [unit_unitTarget] at hc

/-- A fixed incoming vector joined pointwise with the current state. -/
def joinTarget (incoming : Box h) : Net h := fun x =>
  ⟨fun i => max (x.1 i) (incoming.1 i), fun i => max_le (x.2 i) (incoming.2 i)⟩

/-- An envelope allowing only positive self-dependence. -/
def diagonalEnvelope : Envelope ι := fun j i sign => j = i ∧ sign = 1

omit [DecidableEq ι] in
theorem diagonalEnvelope_safe : Safe (diagonalEnvelope : Envelope ι) := by
  intro j i hji ha
  exact False.elim (hji ha.1)

/-- Raw containment for the fixed-input join is proved, not declared. -/
theorem joinTarget_certificate (incoming : Box h) :
    RawCertificate diagonalEnvelope (joinTarget incoming) := by
  refine ⟨fun x i => le_max_left _ _, ?_⟩
  rintro j i sign ⟨x, hj, hs⟩
  have hm : (joinTarget incoming x).1 i ≤ (joinTarget incoming (raise x j hj)).1 i :=
    max_le_max (le_raise x j hj i) le_rfl
  rcases hs with ⟨rfl, hlt⟩ | ⟨rfl, hlt⟩
  · refine ⟨?_, rfl⟩
    by_contra hji
    have he : (joinTarget incoming (raise x j hj)).1 i = (joinTarget incoming x).1 i := by
      simp only [joinTarget, raise_apply_ne x hj (Ne.symm hji)]
    rw [he] at hlt
    exact lt_irrefl _ hlt
  · exact False.elim (not_lt_of_ge hm hlt)

/-! ## Axiom footprints -/

/-- info: 'MinervaOrder.UnitEnvelope.no_posSelf_iff_constant_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.UnitEnvelope.no_posSelf_iff_constant_top

/-- info: 'MinervaOrder.UnitEnvelope.topNet_inflationary' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.UnitEnvelope.topNet_inflationary

/-- info: 'MinervaOrder.UnitEnvelope.topNet_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.UnitEnvelope.topNet_realizes

/-- info: 'MinervaOrder.UnitEnvelope.unitTarget_inflationary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.UnitEnvelope.unitTarget_inflationary

/-- info: 'MinervaOrder.UnitEnvelope.unitTarget_le_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.UnitEnvelope.unitTarget_le_succ

/-- info: 'MinervaOrder.UnitEnvelope.enabled_unitTarget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.UnitEnvelope.enabled_unitTarget

/-- info: 'MinervaOrder.UnitEnvelope.unit_unitTarget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.UnitEnvelope.unit_unitTarget

/-- info: 'MinervaOrder.UnitEnvelope.unitTarget_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.UnitEnvelope.unitTarget_idempotent

/-- info: 'MinervaOrder.UnitEnvelope.unitTarget_fixed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.UnitEnvelope.unitTarget_fixed_iff

/-- info: 'MinervaOrder.UnitEnvelope.crossEnabled_iff_noCrossNegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.UnitEnvelope.crossEnabled_iff_noCrossNegative

/-- info: 'MinervaOrder.UnitEnvelope.unitTarget_no_negSelf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.UnitEnvelope.unitTarget_no_negSelf

/-- info: 'MinervaOrder.UnitEnvelope.crossEnabled_iff_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.UnitEnvelope.crossEnabled_iff_monotone

/-- info: 'MinervaOrder.UnitEnvelope.unitTarget_monotone_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.UnitEnvelope.unitTarget_monotone_iff

/-- info: 'MinervaOrder.UnitEnvelope.leastClosure_of_crossEnabled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.UnitEnvelope.leastClosure_of_crossEnabled

/-- info: 'MinervaOrder.UnitEnvelope.not_fork_of_crossEnabled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.UnitEnvelope.not_fork_of_crossEnabled

/-- info: 'MinervaOrder.UnitEnvelope.safe_exact_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.UnitEnvelope.safe_exact_iff

/-- info: 'MinervaOrder.UnitEnvelope.admitted_representative_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.UnitEnvelope.admitted_representative_iff

/-- info: 'MinervaOrder.UnitEnvelope.unitTarget_le_representative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.UnitEnvelope.unitTarget_le_representative

/-- info: 'MinervaOrder.UnitEnvelope.masked_inflationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.UnitEnvelope.masked_inflationary

/-- info: 'MinervaOrder.UnitEnvelope.masked_enabled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.UnitEnvelope.masked_enabled

/-- info: 'MinervaOrder.UnitEnvelope.masked_crossEnabled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.UnitEnvelope.masked_crossEnabled

/-- info: 'MinervaOrder.UnitEnvelope.masked_negative_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.UnitEnvelope.masked_negative_cross

/-- info: 'MinervaOrder.UnitEnvelope.masked_raw_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.UnitEnvelope.masked_raw_refused

/-- info: 'MinervaOrder.UnitEnvelope.masked_leastClosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.UnitEnvelope.masked_leastClosure

/-- info: 'MinervaOrder.UnitEnvelope.RawCertificate.leastClosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.UnitEnvelope.RawCertificate.leastClosure

/-- info: 'MinervaOrder.UnitEnvelope.OperationalCertificate.leastClosure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.UnitEnvelope.OperationalCertificate.leastClosure

/-- info: 'MinervaOrder.UnitEnvelope.diagonalEnvelope_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.UnitEnvelope.diagonalEnvelope_safe

/-- info: 'MinervaOrder.UnitEnvelope.joinTarget_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.UnitEnvelope.joinTarget_certificate

end MinervaOrder.UnitEnvelope
