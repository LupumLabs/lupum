/-
Residual adversary geometry after accumulated receiver evidence (S822,
 intake).

Evidence stations leave the residual carrier.  The subtype boundary keeps
link faces disjoint from accumulated evidence by construction, rather than by
a side condition repeated through every theorem.

What the module owns:

* the typed residual station carrier and its injective embedding into the
  original roster;
* the policy link of an admissible evidence face;
* the trace from every minimal nonface of a link to a minimal nonface of the
  original adversary complex;
* inheritance of skeleton determination by policy links;
* restriction of hearing to the residual carrier and nonincrease of
  fixed-hearing row-descent arity after active conflict evidence.

Non-claims. Policy-link inheritance alone says nothing about raw-row arity;
the row theorem requires active evidence explicitly. No runtime detector,
evidence authentication, eviction policy, or Aeneas/Charon source
correspondence is modeled here.
-/
import MinervaOrder.ReceiverDescent

namespace MinervaOrder

namespace ReceiverResidual

open FloorFamily ReceiverDescent

variable {S : Type*} [DecidableEq S]

/-- Stations not consumed by evidence `E`. -/
abbrev ResidualStation (E : Finset S) := {s : S // s ∉ E}

/-- Embed a residual station set back into the original roster. -/
def liftResidual (E : Finset S) (T : Finset (ResidualStation E)) : Finset S :=
  T.image Subtype.val

theorem liftResidual_mono {E : Finset S} {T U : Finset (ResidualStation E)} (hTU : T ⊆ U) :
    liftResidual E T ⊆ liftResidual E U :=
  Finset.image_mono Subtype.val hTU

theorem liftResidual_disjoint (E : Finset S) (T : Finset (ResidualStation E)) :
    Disjoint (liftResidual E T) E := by
  rw [Finset.disjoint_left]
  intro s hsT hsE
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hsT
  exact t.property hsE

theorem card_liftResidual (E : Finset S) (T : Finset (ResidualStation E)) :
    (liftResidual E T).card = T.card := by
  rw [liftResidual, Finset.card_image_of_injOn]
  intro s _ t _ hst
  exact Subtype.ext hst

/-- The admissible residual corrupt sets after evidence `E`. -/
def link [Fintype S] (A : Family S) (E : Finset S) : Family (ResidualStation E) :=
  Finset.univ.powerset.filter fun T => E ∪ liftResidual E T ∈ A

@[simp]
theorem mem_link [Fintype S] {A : Family S} {E : Finset S} {T : Finset (ResidualStation E)} :
    T ∈ link A E ↔ E ∪ liftResidual E T ∈ A := by
  simp [link]

theorem link_downward [Fintype S] {A : Family S} (hD : Downward A) (E : Finset S) :
    Downward (link A E) := by
  intro T hT U hUT
  rw [mem_link] at hT ⊢
  apply hD _ hT
  intro s hs
  rw [Finset.mem_union] at hs ⊢
  rcases hs with hs | hs
  · exact Or.inl hs
  · exact Or.inr (liftResidual_mono hUT hs)

@[simp]
theorem empty_mem_link_iff [Fintype S] {A : Family S} {E : Finset S} :
    ∅ ∈ link A E ↔ E ∈ A := by
  simp [mem_link, liftResidual]

/-- Every residual minimal nonface is the part outside `E` of an
original minimal nonface contained in its evidence extension. -/
theorem minNonface_link_trace [Fintype S] {A : Family S} {E : Finset S}
    {T : Finset (ResidualStation E)} (hD : Downward A) (_hE : E ∈ A)
    (hT : MinNonface (link A E) T) :
    ∃ M, MinNonface A M ∧ M ⊆ E ∪ liftResidual E T ∧ M \ E = liftResidual E T := by
  have hnot : E ∪ liftResidual E T ∉ A := fun h => hT.1 (mem_link.mpr h)
  obtain ⟨M, hMsub, hM⟩ := exists_minNonface_subset hnot
  refine ⟨M, hM, hMsub, Finset.Subset.antisymm ?_ ?_⟩
  · intro s hs
    have hsM := (Finset.mem_sdiff.mp hs).1
    have hsUnion := hMsub hsM
    rw [Finset.mem_union] at hsUnion
    exact hsUnion.resolve_left (Finset.mem_sdiff.mp hs).2
  · intro s hsLift
    have hsE : s ∉ E := fun hs => Finset.disjoint_left.mp (liftResidual_disjoint E T) hsLift hs
    refine Finset.mem_sdiff.mpr ⟨?_, hsE⟩
    by_contra hsM
    obtain ⟨t, htT, hts⟩ := Finset.mem_image.mp hsLift
    have hErase : T.erase t ⊂ T := Finset.erase_ssubset htT
    have hLinkErase : T.erase t ∈ link A E := hT.2 _ hErase
    rw [mem_link] at hLinkErase
    apply hM.1
    apply hD _ hLinkErase
    intro x hxM
    have hxUnion := hMsub hxM
    rw [Finset.mem_union] at hxUnion ⊢
    rcases hxUnion with hxE | hxLift
    · exact Or.inl hxE
    · refine Or.inr ?_
      obtain ⟨u, huT, hux⟩ := Finset.mem_image.mp hxLift
      apply Finset.mem_image.mpr
      refine ⟨u, Finset.mem_erase.mpr ⟨?_, huT⟩, hux⟩
      intro hut
      subst u
      exact hsM ((hux.symm.trans hts) ▸ hxM)

/-- Policy links preserve detection by the `k`-skeleton. -/
theorem skeleton_link [Fintype S] {A : Family S} {E : Finset S} {k : ℕ}
    (hD : Downward A) (hE : E ∈ A) (hk : Skeleton k A) :
    Skeleton k (link A E) := by
  rw [skeleton_iff_minNonface_card_le] at hk ⊢
  intro T hT
  obtain ⟨M, hM, -, htrace⟩ := minNonface_link_trace hD hE hT
  rw [← card_liftResidual E T, ← htrace]
  have hsub : M \ E ⊆ M := fun _ hs => (Finset.mem_sdiff.mp hs).1
  exact (Finset.card_le_card hsub).trans (hk M hM)

/-! ## Hearing restricted by evidence -/

/-- Restrict a hearing relation to stations outside `E`. -/
def restrictH {R : Type*} [Fintype S] (H : R → Finset S) (E : Finset S) :
    R → Finset (ResidualStation E) :=
  fun r => Finset.univ.filter fun s => (s : S) ∈ H r

@[simp]
theorem mem_restrictH {R : Type*} [Fintype S] {H : R → Finset S} {E : Finset S}
    {r : R} {s : ResidualStation E} :
    s ∈ restrictH H E r ↔ (s : S) ∈ H r := by
  simp [restrictH]

theorem listenerSupport_restrictH {R : Type*} [DecidableEq R] [Fintype R] [Fintype S]
    (H : R → Finset S) (E : Finset S) (s : ResidualStation E) :
    ListenerSupport (restrictH H E) s = ListenerSupport H s := by
  ext r
  simp [ListenerSupport]

/-- A traced obstruction is active when its evidence and residual
parts are active in their respective hearing relations. -/
theorem active_of_trace {R : Type*} [DecidableEq R] [Fintype R] [Fintype S]
    {H : R → Finset S} {E M : Finset S} {T : Finset (ResidualStation E)}
    (hMsub : M ⊆ E ∪ liftResidual E T) (hE : Active H E)
    (hT : Active (restrictH H E) T) : Active H M := by
  intro s hsM
  by_cases hsE : s ∈ E
  · exact hE s hsE
  · have hsLift : s ∈ liftResidual E T := by
      have := hMsub hsM
      simpa [hsE] using this
    obtain ⟨t, htT, hts⟩ := Finset.mem_image.mp hsLift
    have ht := hT t htT
    rw [listenerSupport_restrictH] at ht
    simpa [hts] using ht

/-- Actual conflict evidence cannot increase a fixed cut-compactness
bound after passing to the policy link. -/
theorem cutCompact_link {R : Type*} [DecidableEq R] [Fintype R] [Fintype S]
    {A : Family S} {E : Finset S} {H : R → Finset S} {k : ℕ}
    (hD : Downward A) (hFace : E ∈ A) (hEvidence : Active H E)
    (hcompact : ∀ M, MinNonface A M → Active H M → CutCompact H M k)
    {T : Finset (ResidualStation E)} (hT : MinNonface (link A E) T)
    (hTactive : Active (restrictH H E) T) :
    CutCompact (restrictH H E) T k := by
  classical
  obtain ⟨M, hM, hMsub, htrace⟩ := minNonface_link_trace hD hFace hT
  have hMactive : Active H M := active_of_trace hMsub hEvidence hTactive
  have residual_mem (s : ↑M) (hsE : (s : S) ∉ E) :
      (⟨s, hsE⟩ : ResidualStation E) ∈ T := by
    have hsDiff : (s : S) ∈ M \ E := Finset.mem_sdiff.mpr ⟨s.property, hsE⟩
    have hsLift : (s : S) ∈ liftResidual E T := htrace ▸ hsDiff
    obtain ⟨t, htT, hts⟩ := Finset.mem_image.mp hsLift
    have ht : t = (⟨s, hsE⟩ : ResidualStation E) := Subtype.ext hts
    exact ht ▸ htT
  let residualOf (s : ↑M) (hsE : (s : S) ∉ E) : ↑T :=
    ⟨⟨s, hsE⟩, residual_mem s hsE⟩
  have hvalid : ∀ s : ↑M, ∃ B, ValidCut (ListenerSupport H s) B := by
    intro s
    have hs := hMactive s s.property
    have hne : (ListenerSupport H s).Nonempty := Finset.card_pos.mp (by omega)
    exact ⟨{hne.choose}, validCut_singleton hne.choose_spec hs⟩
  choose base hbase using hvalid
  intro B hB
  let cuts : ↑M → Finset R := fun s =>
    if hsE : (s : S) ∈ E then base s else B (residualOf s hsE)
  have hcuts : ∀ s : ↑M, ValidCut (ListenerSupport H s) (cuts s) := by
    intro s
    by_cases hsE : (s : S) ∈ E
    · simpa [cuts, hsE] using hbase s
    · have hs := hB (residualOf s hsE)
      rw [listenerSupport_restrictH] at hs
      simpa [cuts, hsE, residualOf] using hs
  obtain ⟨K, hKcard, hK⟩ := hcompact M hM hMactive cuts hcuts
  refine ⟨K, hKcard, fun t => ?_⟩
  have htLift : (t : S) ∈ liftResidual E T :=
    Finset.mem_image.mpr ⟨t, t.property, rfl⟩
  have htDiff : (t : S) ∈ M \ E := htrace.symm ▸ htLift
  let m : ↑M := ⟨t, (Finset.mem_sdiff.mp htDiff).1⟩
  have hmE : (m : S) ∉ E := (Finset.mem_sdiff.mp htDiff).2
  have hres : residualOf m hmE = t := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  have hm := hK m
  rw [listenerSupport_restrictH]
  simpa [cuts, hmE, hres] using hm

/-- Fixed-hearing row descent is nonincreasing after admissible,
active conflict evidence is linked out. -/
theorem partialRowDescent_link {R V : Type*} [DecidableEq R] [Fintype R]
    [Fintype S] [DecidableEq V] {A : Family S} {E : Finset S}
    {H : R → Finset S} {k : ℕ} {v w : V} (hvw : v ≠ w)
    (hD : Downward A) (hFace : E ∈ A) (hEvidence : Active H E)
    (h : PartialRowDescent R V H k A) :
    PartialRowDescent R V (restrictH H E) k (link A E) := by
  have hcompact := (partialRowDescent_iff_cutCompact hD hvw).mp h
  rw [partialRowDescent_iff_cutCompact (link_downward hD E) hvw]
  intro T hT hTactive
  exact cutCompact_link hD hFace hEvidence hcompact hT hTactive

end ReceiverResidual

end MinervaOrder

/-- info: 'MinervaOrder.ReceiverResidual.ResidualStation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverResidual.ResidualStation

/-- info: 'MinervaOrder.ReceiverResidual.liftResidual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverResidual.liftResidual

/-- info: 'MinervaOrder.ReceiverResidual.liftResidual_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverResidual.liftResidual_mono

/-- info: 'MinervaOrder.ReceiverResidual.liftResidual_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverResidual.liftResidual_disjoint

/-- info: 'MinervaOrder.ReceiverResidual.card_liftResidual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverResidual.card_liftResidual

/-- info: 'MinervaOrder.ReceiverResidual.link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverResidual.link

/-- info: 'MinervaOrder.ReceiverResidual.mem_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverResidual.mem_link

/-- info: 'MinervaOrder.ReceiverResidual.link_downward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverResidual.link_downward

/-- info: 'MinervaOrder.ReceiverResidual.empty_mem_link_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverResidual.empty_mem_link_iff

/-- info: 'MinervaOrder.ReceiverResidual.minNonface_link_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverResidual.minNonface_link_trace

/-- info: 'MinervaOrder.ReceiverResidual.skeleton_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverResidual.skeleton_link

/-- info: 'MinervaOrder.ReceiverResidual.restrictH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverResidual.restrictH

/-- info: 'MinervaOrder.ReceiverResidual.mem_restrictH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverResidual.mem_restrictH

/-- info: 'MinervaOrder.ReceiverResidual.listenerSupport_restrictH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverResidual.listenerSupport_restrictH

/-- info: 'MinervaOrder.ReceiverResidual.active_of_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverResidual.active_of_trace

/-- info: 'MinervaOrder.ReceiverResidual.cutCompact_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverResidual.cutCompact_link

/-- info: 'MinervaOrder.ReceiverResidual.partialRowDescent_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverResidual.partialRowDescent_link
