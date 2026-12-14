/-
Decisive adversary complexes at pairwise detection arity (S822
intake).

The existing quorum layer states self-duality through its generated winning
family.  This module first identifies that predicate with complement duality
of a downward adversary complex, then classifies every self-dual
`2`-determined complex as a dictatorship or three-station majority, with all
other stations dummy.

Non-claims. No runtime recognizer, facet algorithm, receiver detector,
authentication rule, or source correspondence is modeled here.
-/
import MinervaOrder.ReceiverDescent

namespace MinervaOrder

namespace ReceiverDecisive

open FloorFamily ReceiverDescent

variable {n : ℕ}

/-- Winning coalitions are complements of admissible corrupt sets for a
downward adversary complex. -/
theorem winning_iff_compl_mem {A : AdversaryStructure n} (hD : Downward A)
    (X : Finset (Fin n)) : Winning A X ↔ Xᶜ ∈ A := by
  constructor
  · rintro ⟨B, hB, hBX⟩
    apply hD B hB
    intro i hiX
    by_contra hiB
    exact Finset.mem_compl.mp hiX (hBX (Finset.mem_compl.mpr hiB))
  · intro hX
    exact ⟨Xᶜ, hX, by simp⟩

/-- Complement duality stated directly on admissible corrupt sets. -/
def FaceSelfDual (A : AdversaryStructure n) : Prop :=
  ∀ X : Finset (Fin n), X ∈ A ↔ Xᶜ ∉ A

instance {A : AdversaryStructure n} : Decidable (FaceSelfDual A) :=
  decidable_of_iff (∀ X : Finset (Fin n), X ∈ A ↔ Xᶜ ∉ A) Iff.rfl

/-- The winning-family and face-complement formulations of decisiveness
coincide on downward adversary complexes. -/
theorem selfDual_iff_faceSelfDual {A : AdversaryStructure n} (hD : Downward A) :
    SelfDual A ↔ FaceSelfDual A := by
  constructor <;> intro h X
  · simpa [winning_iff_compl_mem hD] using h Xᶜ
  · simpa [winning_iff_compl_mem hD] using h Xᶜ

/-- A single forbidden station; every other station is dummy. -/
def DictatorshipShape (A : AdversaryStructure n) (g : Fin n) : Prop :=
  ∀ X : Finset (Fin n), X ∈ A ↔ g ∉ X

instance {A : AdversaryStructure n} {g : Fin n} : Decidable (DictatorshipShape A g) :=
  decidable_of_iff (∀ X : Finset (Fin n), X ∈ A ↔ g ∉ X) Iff.rfl

/-- Three pairwise-forbidden stations; every other station is dummy. -/
def MajorityShape (A : AdversaryStructure n) (a b c : Fin n) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    ∀ X : Finset (Fin n), X ∈ A ↔ (X ∩ {a, b, c}).card ≤ 1

instance {A : AdversaryStructure n} {a b c : Fin n} : Decidable (MajorityShape A a b c) :=
  decidable_of_iff
    (a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ∀ X : Finset (Fin n), X ∈ A ↔ (X ∩ {a, b, c}).card ≤ 1) Iff.rfl

/-- A ghost station forces the complete dictatorship shape under complement
duality. -/
theorem dictatorshipShape_of_ghost {A : AdversaryStructure n}
    (hD : Downward A) (hSD : FaceSelfDual A) {g : Fin n} (hg : {g} ∉ A) :
    DictatorshipShape A g := by
  intro X
  constructor
  · intro hX hgX
    exact hg (hD X hX {g} (Finset.singleton_subset_iff.mpr hgX))
  · intro hgX
    have hgc : {g}ᶜ ∈ A := (hSD {g}ᶜ).mpr (by simpa using hg)
    exact hD _ hgc X fun s hs => Finset.mem_compl.mpr fun hsg =>
      hgX ((Finset.mem_singleton.mp hsg) ▸ hs)

/-- Every inadmissible set contains a forbidden pair when the empty set and
all singletons are admissible and the family is `2`-determined. -/
theorem exists_forbidden_pair_subset {A : AdversaryStructure n}
    (hk : Skeleton 2 A) (h0 : ∅ ∈ A) (h1 : ∀ s : Fin n, {s} ∈ A)
    {X : Finset (Fin n)} (hX : X ∉ A) :
    ∃ a ∈ X, ∃ b ∈ X, a ≠ b ∧ {a, b} ∉ A := by
  by_contra hpair
  apply hX
  apply hk X
  intro C hCX hcard
  by_cases hC0 : C.card = 0
  · simpa [Finset.card_eq_zero.mp hC0] using h0
  by_cases hC1 : C.card = 1
  · obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hC1
    exact h1 s
  have hC2 : C.card = 2 := by omega
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hC2
  have haX : a ∈ X := hCX (by simp)
  have hbX : b ∈ X := hCX (by simp)
  by_contra habA
  exact hpair ⟨a, haX, b, hbX, hab, habA⟩

/-- Two inadmissible sets in a self-dual downward complex cannot be
disjoint. -/
theorem nonfaces_not_disjoint {A : AdversaryStructure n}
    (hD : Downward A) (hSD : FaceSelfDual A) {X Y : Finset (Fin n)}
    (hX : X ∉ A) (hY : Y ∉ A) : ¬Disjoint X Y := by
  intro hXY
  have hXc : Xᶜ ∈ A := (hSD Xᶜ).mpr (by simpa using hX)
  apply hY
  apply hD _ hXc
  intro y hy
  exact Finset.mem_compl.mpr fun hyX => Finset.disjoint_left.mp hXY hyX hy

private theorem right_mem_of_pair_not_disjoint {a b : Fin n} {P : Finset (Fin n)}
    (haP : a ∉ P) (h : ¬Disjoint {a, b} P) : b ∈ P := by
  obtain ⟨s, hsab, hsP⟩ := Finset.not_disjoint_iff.mp h
  rw [Finset.mem_insert, Finset.mem_singleton] at hsab
  rcases hsab with rfl | rfl
  · exact absurd hsP haP
  · exact hsP

private theorem pair_mem_triangle_nonface {A : AdversaryStructure n} {a b c x y : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hAB : {a, b} ∉ A) (hBC : {b, c} ∉ A) (hAC : {a, c} ∉ A)
    (hx : x ∈ ({a, b, c} : Finset (Fin n)))
    (hy : y ∈ ({a, b, c} : Finset (Fin n))) (hxy : x ≠ y) : {x, y} ∉ A := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact absurd rfl hxy
  · simpa using hAB
  · simpa using hAC
  · simpa [Finset.pair_comm] using hAB
  · exact absurd rfl hxy
  · simpa using hBC
  · simpa [Finset.pair_comm] using hAC
  · simpa [Finset.pair_comm] using hBC
  · exact absurd rfl hxy

private theorem forbidden_pair_subset_triangle {A : AdversaryStructure n} {a b c x y : Fin n}
    (hD : Downward A) (hSD : FaceSelfDual A) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hAB : {a, b} ∉ A) (hBC : {b, c} ∉ A) (hAC : {a, c} ∉ A)
    (hXY : {x, y} ∉ A) : {x, y} ⊆ ({a, b, c} : Finset (Fin n)) := by
  have endpoint_mem : ∀ p q : Fin n, ({p, q} : Finset (Fin n)) = {x, y} →
      p ∈ ({a, b, c} : Finset (Fin n)) := by
    intro p q hpq
    by_contra hp
    have hpAB : p ∉ ({a, b} : Finset (Fin n)) := fun h => hp (by simp at h ⊢; tauto)
    have hpBC : p ∉ ({b, c} : Finset (Fin n)) := fun h => hp (by simp at h ⊢; tauto)
    have hpAC : p ∉ ({a, c} : Finset (Fin n)) := fun h => hp (by simp at h ⊢; tauto)
    have hqAB : q ∈ ({a, b} : Finset (Fin n)) :=
      right_mem_of_pair_not_disjoint hpAB (hpq ▸ nonfaces_not_disjoint hD hSD hXY hAB)
    have hqBC : q ∈ ({b, c} : Finset (Fin n)) :=
      right_mem_of_pair_not_disjoint hpBC (hpq ▸ nonfaces_not_disjoint hD hSD hXY hBC)
    have hqAC : q ∈ ({a, c} : Finset (Fin n)) :=
      right_mem_of_pair_not_disjoint hpAC (hpq ▸ nonfaces_not_disjoint hD hSD hXY hAC)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqAB hqBC hqAC
    rcases hqAB with rfl | rfl <;> tauto
  intro p hp
  rw [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hpx | hpy
  · simpa [hpx] using endpoint_mem x y rfl
  · simpa [hpy] using endpoint_mem y x (Finset.pair_comm y x)

/-- A ghost-free self-dual `2`-determined complex contains a forbidden
triangle. -/
theorem exists_forbidden_triangle {A : AdversaryStructure n}
    (hD : Downward A) (hA : A.Nonempty) (hSD : FaceSelfDual A)
    (hk : Skeleton 2 A) (h1 : ∀ s : Fin n, {s} ∈ A) :
    ∃ a b c : Fin n, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      {a, b} ∉ A ∧ {b, c} ∉ A ∧ {a, c} ∉ A := by
  have h0 : ∅ ∈ A := hD.empty_mem hA
  have hUniv : (Finset.univ : Finset (Fin n)) ∉ A := by
    simpa using (hSD ∅).mp h0
  obtain ⟨a, -, b, -, hab, hAB⟩ := exists_forbidden_pair_subset hk h0 h1 hUniv
  have haComp : ({a}ᶜ : Finset (Fin n)) ∉ A := (hSD {a}).mp (h1 a)
  obtain ⟨p, hp, q, hq, hpq, hPQ⟩ := exists_forbidden_pair_subset hk h0 h1 haComp
  have haP : a ∉ ({p, q} : Finset (Fin n)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun hap => Finset.mem_compl.mp hp (Finset.mem_singleton.mpr hap.symm),
      fun haq => Finset.mem_compl.mp hq (Finset.mem_singleton.mpr haq.symm)⟩
  have hbP : b ∈ ({p, q} : Finset (Fin n)) :=
    right_mem_of_pair_not_disjoint haP (nonfaces_not_disjoint hD hSD hAB hPQ)
  rw [Finset.mem_insert, Finset.mem_singleton] at hbP
  rcases hbP with hbp | hbq
  · subst p
    have hac : a ≠ q := fun haq =>
      Finset.mem_compl.mp hq (Finset.mem_singleton.mpr haq.symm)
    have hbc : b ≠ q := hpq
    have hbComp : ({b}ᶜ : Finset (Fin n)) ∉ A := (hSD {b}).mp (h1 b)
    obtain ⟨u, hu, v, hv, huv, hUV⟩ := exists_forbidden_pair_subset hk h0 h1 hbComp
    have hbUV : b ∉ ({u, v} : Finset (Fin n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun hbu => Finset.mem_compl.mp hu (Finset.mem_singleton.mpr hbu.symm),
        fun hbv => Finset.mem_compl.mp hv (Finset.mem_singleton.mpr hbv.symm)⟩
    have haUV : a ∈ ({u, v} : Finset (Fin n)) :=
      right_mem_of_pair_not_disjoint hbUV
        (nonfaces_not_disjoint hD hSD (by simpa [Finset.pair_comm] using hAB) hUV)
    have hqUV : q ∈ ({u, v} : Finset (Fin n)) :=
      right_mem_of_pair_not_disjoint hbUV (nonfaces_not_disjoint hD hSD hPQ hUV)
    have hsub : ({a, q} : Finset (Fin n)) ⊆ {u, v} :=
      Finset.insert_subset haUV (Finset.singleton_subset_iff.mpr hqUV)
    have heq : ({a, q} : Finset (Fin n)) = {u, v} :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair huv, Finset.card_pair hac])
    have hAQ : ({a, q} : Finset (Fin n)) ∉ A := by rwa [heq]
    exact ⟨a, b, q, hab, hac, hbc, hAB, hPQ, hAQ⟩
  · subst q
    have hac : a ≠ p := fun hap =>
      Finset.mem_compl.mp hp (Finset.mem_singleton.mpr hap.symm)
    have hbc : b ≠ p := hpq.symm
    have hBP : ({b, p} : Finset (Fin n)) ∉ A := by simpa [Finset.pair_comm] using hPQ
    have hbComp : ({b}ᶜ : Finset (Fin n)) ∉ A := (hSD {b}).mp (h1 b)
    obtain ⟨u, hu, v, hv, huv, hUV⟩ := exists_forbidden_pair_subset hk h0 h1 hbComp
    have hbUV : b ∉ ({u, v} : Finset (Fin n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun hbu => Finset.mem_compl.mp hu (Finset.mem_singleton.mpr hbu.symm),
        fun hbv => Finset.mem_compl.mp hv (Finset.mem_singleton.mpr hbv.symm)⟩
    have haUV : a ∈ ({u, v} : Finset (Fin n)) :=
      right_mem_of_pair_not_disjoint hbUV
        (nonfaces_not_disjoint hD hSD (by simpa [Finset.pair_comm] using hAB) hUV)
    have hpUV : p ∈ ({u, v} : Finset (Fin n)) :=
      right_mem_of_pair_not_disjoint hbUV (nonfaces_not_disjoint hD hSD hBP hUV)
    have hsub : ({a, p} : Finset (Fin n)) ⊆ {u, v} :=
      Finset.insert_subset haUV (Finset.singleton_subset_iff.mpr hpUV)
    have heq : ({a, p} : Finset (Fin n)) = {u, v} :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair huv, Finset.card_pair hac])
    have hAP : ({a, p} : Finset (Fin n)) ∉ A := by rwa [heq]
    exact ⟨a, b, p, hab, hac, hbc, hAB, hBP, hAP⟩

/-- A forbidden triangle is the whole forbidden-pair graph in a
ghost-free self-dual `2`-determined complex. -/
theorem majorityShape_of_forbidden_triangle {A : AdversaryStructure n}
    (hD : Downward A) (h0 : ∅ ∈ A) (h1 : ∀ s : Fin n, {s} ∈ A)
    (hSD : FaceSelfDual A) (hk : Skeleton 2 A) {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hAB : {a, b} ∉ A) (hBC : {b, c} ∉ A) (hAC : {a, c} ∉ A) :
    MajorityShape A a b c := by
  refine ⟨hab, hac, hbc, fun X => ?_⟩
  constructor
  · intro hX
    by_contra hcard
    have htwo : 2 ≤ (X ∩ ({a, b, c} : Finset (Fin n))).card := by omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega :
      1 < (X ∩ ({a, b, c} : Finset (Fin n))).card)
    have hx' := Finset.mem_inter.mp hx
    have hy' := Finset.mem_inter.mp hy
    have hpair := pair_mem_triangle_nonface hab hac hbc hAB hBC hAC hx'.2 hy'.2 hxy
    apply hpair
    exact hD X hX {x, y}
      (Finset.insert_subset hx'.1 (Finset.singleton_subset_iff.mpr hy'.1))
  · intro hcard
    by_contra hX
    obtain ⟨x, hxX, y, hyX, hxy, hXY⟩ := exists_forbidden_pair_subset hk h0 h1 hX
    have htriangle := forbidden_pair_subset_triangle hD hSD hab hac hbc hAB hBC hAC hXY
    have hsub : ({x, y} : Finset (Fin n)) ⊆ X ∩ {a, b, c} := by
      intro s hs
      rw [Finset.mem_inter]
      exact ⟨(Finset.mem_insert.mp hs).elim (fun h => h ▸ hxX)
        (fun h => (Finset.mem_singleton.mp h) ▸ hyX), htriangle hs⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair hxy] at hle
    omega

/-- The ghost-free branch is exactly three-station majority with dummy
stations. -/
theorem exists_majorityShape_of_no_ghost {A : AdversaryStructure n}
    (hD : Downward A) (hA : A.Nonempty) (hSD : FaceSelfDual A)
    (hk : Skeleton 2 A) (h1 : ∀ s : Fin n, {s} ∈ A) :
    ∃ a b c : Fin n, MajorityShape A a b c := by
  obtain ⟨a, b, c, hab, hac, hbc, hAB, hBC, hAC⟩ :=
    exists_forbidden_triangle hD hA hSD hk h1
  exact ⟨a, b, c,
    majorityShape_of_forbidden_triangle hD (hD.empty_mem hA) h1 hSD hk
      hab hac hbc hAB hBC hAC⟩

/-- Every self-dual `2`-determined adversary complex has one of the two
decisive shapes. -/
theorem shapes_of_selfDual_skeleton_two {A : AdversaryStructure n}
    (hD : Downward A) (hA : A.Nonempty) (hSD : SelfDual A) (hk : Skeleton 2 A) :
    (∃ g : Fin n, DictatorshipShape A g) ∨
      ∃ a b c : Fin n, MajorityShape A a b c := by
  have hFace := (selfDual_iff_faceSelfDual hD).mp hSD
  by_cases hghost : ∃ g : Fin n, {g} ∉ A
  · obtain ⟨g, hg⟩ := hghost
    exact Or.inl ⟨g, dictatorshipShape_of_ghost hD hFace hg⟩
  · right
    apply exists_majorityShape_of_no_ghost hD hA hFace hk
    intro s
    by_contra hs
    exact hghost ⟨s, hs⟩

theorem DictatorshipShape.faceSelfDual {A : AdversaryStructure n} {g : Fin n}
    (h : DictatorshipShape A g) : FaceSelfDual A := by
  intro X
  rw [h X, h Xᶜ, Finset.mem_compl]
  tauto

/-- A dictatorship is already determined by its singletons. -/
theorem DictatorshipShape.skeleton_one {A : AdversaryStructure n} {g : Fin n}
    (h : DictatorshipShape A g) : Skeleton 1 A := by
  intro X hsmall
  apply (h X).mpr
  intro hgX
  have hg := hsmall {g} (Finset.singleton_subset_iff.mpr hgX) (by simp)
  exact (h {g}).mp hg (Finset.mem_singleton_self g)

theorem DictatorshipShape.skeleton_two {A : AdversaryStructure n} {g : Fin n}
    (h : DictatorshipShape A g) : Skeleton 2 A :=
  Skeleton.mono (by norm_num) h.skeleton_one

theorem MajorityShape.faceSelfDual {A : AdversaryStructure n} {a b c : Fin n}
    (h : MajorityShape A a b c) : FaceSelfDual A := by
  obtain ⟨hab, hac, hbc, hmem⟩ := h
  intro X
  rw [hmem X, hmem Xᶜ]
  by_cases ha : a ∈ X <;> by_cases hb : b ∈ X <;> by_cases hc : c ∈ X <;>
    simp [ha, hb, hc, hab, hac, hbc]

theorem MajorityShape.skeleton_two {A : AdversaryStructure n} {a b c : Fin n}
    (h : MajorityShape A a b c) : Skeleton 2 A := by
  obtain ⟨hab, hac, hbc, hmem⟩ := h
  have hAB : ({a, b} : Finset (Fin n)) ∉ A := by
    rw [hmem]
    simp [hab, hac, hbc]
  have hBC : ({b, c} : Finset (Fin n)) ∉ A := by
    rw [hmem]
    simp [hab, hac, hbc]
  have hAC : ({a, c} : Finset (Fin n)) ∉ A := by
    rw [hmem]
    simp [hab, hac, hbc]
  intro X hsmall
  apply (hmem X).mpr
  by_contra hcard
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega :
    1 < (X ∩ ({a, b, c} : Finset (Fin n))).card)
  have hx' := Finset.mem_inter.mp hx
  have hy' := Finset.mem_inter.mp hy
  have hpair := pair_mem_triangle_nonface hab hac hbc hAB hBC hAC hx'.2 hy'.2 hxy
  exact hpair (hsmall {x, y}
    (Finset.insert_subset hx'.1 (Finset.singleton_subset_iff.mpr hy'.1))
    (by rw [Finset.card_pair hxy]))

/-- The three-station majority genuinely needs pairs: a forbidden edge has
admissible endpoints. -/
theorem MajorityShape.not_skeleton_one {A : AdversaryStructure n} {a b c : Fin n}
    (h : MajorityShape A a b c) : ¬Skeleton 1 A := by
  obtain ⟨hab, hac, hbc, hmem⟩ := h
  intro hk
  refine absurd (hk {a, b} fun C _ hC1 => (hmem C).mpr ?_) ?_
  · exact (Finset.card_le_card Finset.inter_subset_left).trans hC1
  · rw [hmem]
    simp [hab, hac, hbc]

/-- **Self-dual pair-determined classification.** Under the adversary-complex
invariants, decisiveness and `2`-skeleton determination are exactly
dictatorship or three-station majority with dummy stations. -/
theorem selfDual_and_skeleton_two_iff_shapes {A : AdversaryStructure n}
    (hD : Downward A) (hA : A.Nonempty) :
    SelfDual A ∧ Skeleton 2 A ↔
      (∃ g : Fin n, DictatorshipShape A g) ∨
        ∃ a b c : Fin n, MajorityShape A a b c := by
  constructor
  · rintro ⟨hSD, hk⟩
    exact shapes_of_selfDual_skeleton_two hD hA hSD hk
  · rintro (⟨g, hg⟩ | ⟨a, b, c, hM⟩)
    · exact ⟨(selfDual_iff_faceSelfDual hD).mpr hg.faceSelfDual, hg.skeleton_two⟩
    · exact ⟨(selfDual_iff_faceSelfDual hD).mpr hM.faceSelfDual, hM.skeleton_two⟩

/-! ## The shapes carry the complex invariants

Both shapes are downward closed and rooted on their own, so the converse
half of the classification assumes nothing that the shape does not already
supply. -/

theorem DictatorshipShape.downward {A : AdversaryStructure n} {g : Fin n}
    (h : DictatorshipShape A g) : Downward A :=
  fun B hB C hCB => (h C).mpr fun hgC => (h B).mp hB (hCB hgC)

theorem DictatorshipShape.nonempty {A : AdversaryStructure n} {g : Fin n}
    (h : DictatorshipShape A g) : A.Nonempty :=
  ⟨∅, (h ∅).mpr (Finset.notMem_empty g)⟩

theorem MajorityShape.downward {A : AdversaryStructure n} {a b c : Fin n}
    (h : MajorityShape A a b c) : Downward A := by
  obtain ⟨-, -, -, hmem⟩ := h
  refine fun B hB C hCB => (hmem C).mpr ?_
  exact le_trans (Finset.card_le_card (Finset.inter_subset_inter_right hCB)) ((hmem B).mp hB)

theorem MajorityShape.nonempty {A : AdversaryStructure n} {a b c : Fin n}
    (h : MajorityShape A a b c) : A.Nonempty := by
  obtain ⟨-, -, -, hmem⟩ := h
  exact ⟨∅, (hmem ∅).mpr (by simp)⟩

/-! ## Rigidity

The classification names one shape per complex: the branches are disjoint,
the dictator is determined, and so is the triangle. -/

/-- **Arity separates the branches.** Among decisive complexes,
determination by singletons alone is exactly dictatorship, so the
three-station majority is the only decisive shape that pairwise
comparison is needed for. -/
theorem skeleton_one_iff_dictatorship {A : AdversaryStructure n}
    (hD : Downward A) (hA : A.Nonempty) (hSD : SelfDual A) :
    Skeleton 1 A ↔ ∃ g : Fin n, DictatorshipShape A g := by
  constructor
  · intro hk
    rcases shapes_of_selfDual_skeleton_two hD hA hSD (Skeleton.mono (by norm_num) hk) with
      hg | ⟨a, b, c, hM⟩
    · exact hg
    · exact absurd hk hM.not_skeleton_one
  · rintro ⟨g, hg⟩
    exact hg.skeleton_one

/-- The dictatorship and majority branches are disjoint. -/
theorem DictatorshipShape.not_majorityShape {A : AdversaryStructure n}
    {g a b c : Fin n} (hD : DictatorshipShape A g) (hM : MajorityShape A a b c) : False := by
  have hgNot : {g} ∉ A := fun hg => (hD {g}).mp hg (Finset.mem_singleton_self g)
  obtain ⟨-, -, -, hmem⟩ := hM
  apply hgNot
  apply (hmem {g}).mpr
  exact (Finset.card_le_card Finset.inter_subset_left).trans (by simp)

/-- The dictator is determined by the complex. -/
theorem DictatorshipShape.unique {A : AdversaryStructure n} {g g' : Fin n}
    (h : DictatorshipShape A g) (h' : DictatorshipShape A g') : g = g' := by
  by_contra hne
  refine (h {g}).mp ((h' {g}).mpr fun hg' => hne ?_) (Finset.mem_singleton_self g)
  exact (Finset.mem_singleton.mp hg').symm

private theorem two_le_card_inter_triangle {a b c s t : Fin n}
    (hs : s ∈ ({a, b, c} : Finset (Fin n))) (ht : t ∈ ({a, b, c} : Finset (Fin n)))
    (hst : s ≠ t) : 2 ≤ ((({s, t} : Finset (Fin n))) ∩ {a, b, c}).card := by
  have hsub : ({s, t} : Finset (Fin n)) ⊆ {s, t} ∩ {a, b, c} :=
    Finset.subset_inter subset_rfl
      (Finset.insert_subset hs (Finset.singleton_subset_iff.mpr ht))
  calc 2 = ({s, t} : Finset (Fin n)).card := (Finset.card_pair hst).symm
    _ ≤ _ := Finset.card_le_card hsub

/-- Under three-station majority the triangle is exactly the set of stations
that share a forbidden pair, a condition naming only the complex. -/
theorem MajorityShape.mem_triangle_iff {A : AdversaryStructure n} {a b c : Fin n}
    (h : MajorityShape A a b c) (s : Fin n) :
    s ∈ ({a, b, c} : Finset (Fin n)) ↔ ∃ t, t ≠ s ∧ {s, t} ∉ A := by
  obtain ⟨hab, hac, hbc, hmem⟩ := h
  constructor
  · intro hs
    have forbid : ∀ t ∈ ({a, b, c} : Finset (Fin n)), t ≠ s → ({s, t} : Finset (Fin n)) ∉ A :=
      fun t ht hts => fun hA => absurd ((hmem _).mp hA)
        (by have := two_le_card_inter_triangle hs ht (Ne.symm hts); omega)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact ⟨b, Ne.symm hab, forbid b (by simp) (Ne.symm hab)⟩
    · exact ⟨a, hab, forbid a (by simp) hab⟩
    · exact ⟨a, hac, forbid a (by simp) hac⟩
  · rintro ⟨t, hts, hA⟩
    have hst : s ≠ t := Ne.symm hts
    have hcard : 2 ≤ ((({s, t} : Finset (Fin n))) ∩ {a, b, c}).card := by
      by_contra hlt
      exact hA ((hmem _).mpr (by omega))
    have heq : (({s, t} : Finset (Fin n))) ∩ {a, b, c} = {s, t} :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left
        (by rw [Finset.card_pair hst]; omega)
    exact (Finset.mem_inter.mp (heq ▸ Finset.mem_insert_self s {t})).2

/-- The triangle is determined by the complex. -/
theorem MajorityShape.triangle_unique {A : AdversaryStructure n} {a b c a' b' c' : Fin n}
    (h : MajorityShape A a b c) (h' : MajorityShape A a' b' c') :
    ({a, b, c} : Finset (Fin n)) = {a', b', c'} := by
  ext s
  rw [h.mem_triangle_iff s, h'.mem_triangle_iff s]

/-- On a decisive adversary complex, pairwise candidate descent occurs
exactly for the two classified shapes. -/
theorem selfDual_candidateDescent_two_iff_shapes {R V : Type*}
    [DecidableEq R] [Fintype R] [DecidableEq V] {A : AdversaryStructure n}
    (hD : Downward A) (hA : A.Nonempty) (hSD : SelfDual A)
    (hR : 3 ≤ Fintype.card R) {v w : V} (hvw : v ≠ w) :
    CandidateDescent R V 2 A ↔
      (∃ g : Fin n, DictatorshipShape A g) ∨
        ∃ a b c : Fin n, MajorityShape A a b c := by
  rw [candidateDescent_iff_skeleton hD hR hvw]
  constructor
  · intro hk
    exact (selfDual_and_skeleton_two_iff_shapes hD hA).mp ⟨hSD, hk⟩
  · exact fun h => ((selfDual_and_skeleton_two_iff_shapes hD hA).mpr h).2

/-- On a decisive adversary complex, pairwise complete-delivery row descent
occurs exactly for the two classified shapes. -/
theorem selfDual_rowDescent_two_iff_shapes {R V : Type*}
    [DecidableEq R] [Fintype R] [DecidableEq V] {A : AdversaryStructure n}
    (hD : Downward A) (hA : A.Nonempty) (hSD : SelfDual A)
    (hR : 3 ≤ Fintype.card R) {v w : V} (hvw : v ≠ w) :
    RowDescent R V 2 A ↔
      (∃ g : Fin n, DictatorshipShape A g) ∨
        ∃ a b c : Fin n, MajorityShape A a b c := by
  rw [rowDescent_two_iff_skeleton hD hR hvw]
  constructor
  · intro hk
    exact (selfDual_and_skeleton_two_iff_shapes hD hA).mp ⟨hSD, hk⟩
  · exact fun h => ((selfDual_and_skeleton_two_iff_shapes hD hA).mpr h).2

/-! ## Exhibits

Both branches are realized, so neither half of the classification is
vacuous and the standing hypotheses are jointly satisfiable. -/

/-- The three-station majority on three stations. -/
def majority3 : AdversaryStructure 3 := {∅, {0}, {1}, {2}}

theorem majorityShape_majority3 : MajorityShape majority3 0 1 2 := by decide

/-- The dictatorship of station `0` on three stations. -/
def dictator3 : AdversaryStructure 3 := {∅, {1}, {2}, {1, 2}}

theorem dictatorshipShape_dictator3 : DictatorshipShape dictator3 0 := by decide

theorem majority3_decisive :
    Downward majority3 ∧ majority3.Nonempty ∧ SelfDual majority3 ∧ Skeleton 2 majority3 :=
  ⟨majorityShape_majority3.downward, majorityShape_majority3.nonempty,
    (selfDual_iff_faceSelfDual majorityShape_majority3.downward).mpr
      majorityShape_majority3.faceSelfDual,
    majorityShape_majority3.skeleton_two⟩

theorem dictator3_decisive :
    Downward dictator3 ∧ dictator3.Nonempty ∧ SelfDual dictator3 ∧ Skeleton 2 dictator3 :=
  ⟨dictatorshipShape_dictator3.downward, dictatorshipShape_dictator3.nonempty,
    (selfDual_iff_faceSelfDual dictatorshipShape_dictator3.downward).mpr
      dictatorshipShape_dictator3.faceSelfDual,
    dictatorshipShape_dictator3.skeleton_two⟩

/-- The branches are distinct families, not two names for one policy. -/
theorem majority3_ne_dictator3 : majority3 ≠ dictator3 := by decide

end ReceiverDecisive

end MinervaOrder

/-- info: 'MinervaOrder.ReceiverDecisive.winning_iff_compl_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDecisive.winning_iff_compl_mem

/-- info: 'MinervaOrder.ReceiverDecisive.FaceSelfDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDecisive.FaceSelfDual

/-- info: 'MinervaOrder.ReceiverDecisive.selfDual_iff_faceSelfDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDecisive.selfDual_iff_faceSelfDual

/-- info: 'MinervaOrder.ReceiverDecisive.DictatorshipShape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDecisive.DictatorshipShape

/-- info: 'MinervaOrder.ReceiverDecisive.MajorityShape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDecisive.MajorityShape

/-- info: 'MinervaOrder.ReceiverDecisive.dictatorshipShape_of_ghost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDecisive.dictatorshipShape_of_ghost

/-- info: 'MinervaOrder.ReceiverDecisive.exists_forbidden_pair_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDecisive.exists_forbidden_pair_subset

/-- info: 'MinervaOrder.ReceiverDecisive.nonfaces_not_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDecisive.nonfaces_not_disjoint

/-- info: 'MinervaOrder.ReceiverDecisive.exists_forbidden_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDecisive.exists_forbidden_triangle

/-- info: 'MinervaOrder.ReceiverDecisive.majorityShape_of_forbidden_triangle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDecisive.majorityShape_of_forbidden_triangle

/-- info: 'MinervaOrder.ReceiverDecisive.exists_majorityShape_of_no_ghost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDecisive.exists_majorityShape_of_no_ghost

/-- info: 'MinervaOrder.ReceiverDecisive.shapes_of_selfDual_skeleton_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDecisive.shapes_of_selfDual_skeleton_two

/-- info: 'MinervaOrder.ReceiverDecisive.DictatorshipShape.faceSelfDual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDecisive.DictatorshipShape.faceSelfDual

/-- info: 'MinervaOrder.ReceiverDecisive.DictatorshipShape.skeleton_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDecisive.DictatorshipShape.skeleton_one

/-- info: 'MinervaOrder.ReceiverDecisive.DictatorshipShape.skeleton_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDecisive.DictatorshipShape.skeleton_two

/-- info: 'MinervaOrder.ReceiverDecisive.MajorityShape.faceSelfDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDecisive.MajorityShape.faceSelfDual

/-- info: 'MinervaOrder.ReceiverDecisive.MajorityShape.skeleton_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDecisive.MajorityShape.skeleton_two

/-- info: 'MinervaOrder.ReceiverDecisive.MajorityShape.not_skeleton_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDecisive.MajorityShape.not_skeleton_one

/-- info: 'MinervaOrder.ReceiverDecisive.selfDual_and_skeleton_two_iff_shapes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDecisive.selfDual_and_skeleton_two_iff_shapes

/-- info: 'MinervaOrder.ReceiverDecisive.DictatorshipShape.downward' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDecisive.DictatorshipShape.downward

/-- info: 'MinervaOrder.ReceiverDecisive.DictatorshipShape.nonempty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDecisive.DictatorshipShape.nonempty

/-- info: 'MinervaOrder.ReceiverDecisive.MajorityShape.downward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDecisive.MajorityShape.downward

/-- info: 'MinervaOrder.ReceiverDecisive.MajorityShape.nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDecisive.MajorityShape.nonempty

/-- info: 'MinervaOrder.ReceiverDecisive.skeleton_one_iff_dictatorship' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDecisive.skeleton_one_iff_dictatorship

/-- info: 'MinervaOrder.ReceiverDecisive.DictatorshipShape.not_majorityShape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDecisive.DictatorshipShape.not_majorityShape

/-- info: 'MinervaOrder.ReceiverDecisive.DictatorshipShape.unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDecisive.DictatorshipShape.unique

/-- info: 'MinervaOrder.ReceiverDecisive.MajorityShape.mem_triangle_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDecisive.MajorityShape.mem_triangle_iff

/-- info: 'MinervaOrder.ReceiverDecisive.MajorityShape.triangle_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDecisive.MajorityShape.triangle_unique

/-- info: 'MinervaOrder.ReceiverDecisive.selfDual_candidateDescent_two_iff_shapes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDecisive.selfDual_candidateDescent_two_iff_shapes

/-- info: 'MinervaOrder.ReceiverDecisive.selfDual_rowDescent_two_iff_shapes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDecisive.selfDual_rowDescent_two_iff_shapes

/-- info: 'MinervaOrder.ReceiverDecisive.majority3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDecisive.majority3

/-- info: 'MinervaOrder.ReceiverDecisive.majorityShape_majority3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDecisive.majorityShape_majority3

/-- info: 'MinervaOrder.ReceiverDecisive.dictator3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDecisive.dictator3

/-- info: 'MinervaOrder.ReceiverDecisive.dictatorshipShape_dictator3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDecisive.dictatorshipShape_dictator3

/-- info: 'MinervaOrder.ReceiverDecisive.majority3_decisive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDecisive.majority3_decisive

/-- info: 'MinervaOrder.ReceiverDecisive.dictator3_decisive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDecisive.dictator3_decisive

/-- info: 'MinervaOrder.ReceiverDecisive.majority3_ne_dictator3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ReceiverDecisive.majority3_ne_dictator3
