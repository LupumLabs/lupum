import Minerva.Experiments.FutureEvidence.FutureEvidencePartialSections
import MinervaOrder.FutureEvidenceSeeds
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Exact threshold regions on finite atom worlds

Certified antitone tables describe activation regions. The implication formula
eliminates every future world, using fresh atoms to realize future coordinates.
No threshold extractor for arbitrary endpoint predicates is assumed.
-/

namespace MinervaOrder.FutureEvidence.ThresholdRegions

open CategoryTheory

universe u

def implicationStep (g h : ℕ∞) : ℕ∞ := if g < h then h else 0

theorem implicationStep_le (g h : ℕ∞) (n : Nat) :
    implicationStep g h ≤ n ↔ ∀ m : Nat, n ≤ m → g ≤ m → h ≤ m := by
  by_cases gh : g < h
  · simp only [implicationStep, if_pos gh]
    constructor
    · intro hn m nm _
      exact hn.trans (by exact_mod_cast nm)
    · intro all
      induction g using ENat.recTopCoe with
      | top => exact False.elim (not_lt_of_ge le_top gh)
      | coe k =>
        have bound := all (max n k) (le_max_left _ _) (by exact_mod_cast le_max_right n k)
        by_contra hn
        have hn' : (n : ℕ∞) < h := lt_of_not_ge hn
        have smaller : ((max n k : Nat) : ℕ∞) < h := by
          rcases le_total n k with nk | kn
          · simpa only [max_eq_right nk] using gh
          · simpa only [max_eq_left kn] using hn'
        exact (not_lt_of_ge bound) smaller
  · simp only [implicationStep, if_neg gh, zero_le, true_iff]
    intro m _ gm
    exact (le_of_not_gt gh).trans gm

variable {Atom : Type u} [DecidableEq Atom]

abbrev Profile (support : Finset Atom) := ↥support.powerset

structure Table (support : Finset Atom) where
  threshold : Profile support → ℕ∞
  antitone : Antitone threshold

def profile (support world : Finset Atom) : Profile support :=
  ⟨world ∩ support, Finset.mem_powerset.mpr Finset.inter_subset_right⟩

def Table.Holds {support : Finset Atom} (G : Table support) (world : Finset Atom) : Prop :=
  G.threshold (profile support world) ≤ (world \ support).card

theorem profile_mono (support : Finset Atom) : Monotone (profile support) := by
  intro w z wz
  change w ∩ support ⊆ z ∩ support
  exact Finset.inter_subset_inter wz (Finset.Subset.refl _)

theorem Table.persistent {support : Finset Atom} (G : Table support)
    {w z : Finset Atom} (wz : w ⊆ z) (active : G.Holds w) : G.Holds z := by
  exact (G.antitone (profile_mono support wz)).trans
    (active.trans (by exact_mod_cast Finset.card_le_card (Finset.sdiff_subset_sdiff wz (Finset.Subset.refl support))))

def Table.domain {support : Finset Atom} (G : Table support) (root : Finset Atom) :
    PartialSections.Domain root where
  app {w} _ := G.Holds w
  transport _ g active := G.persistent (leOfHom g) active

def Table.union {support : Finset Atom} (G H : Table support) : Table support where
  threshold p := min (G.threshold p) (H.threshold p)
  antitone _ _ pq := min_le_min (G.antitone pq) (H.antitone pq)

def Table.intersection {support : Finset Atom} (G H : Table support) : Table support where
  threshold p := max (G.threshold p) (H.threshold p)
  antitone _ _ pq := max_le_max (G.antitone pq) (H.antitone pq)

@[simp]
theorem Table.holds_union {support : Finset Atom} (G H : Table support) (w : Finset Atom) :
    (G.union H).Holds w ↔ G.Holds w ∨ H.Holds w := min_le_iff

@[simp]
theorem Table.holds_intersection {support : Finset Atom} (G H : Table support)
    (w : Finset Atom) : (G.intersection H).Holds w ↔ G.Holds w ∧ H.Holds w := max_le_iff

def Table.constant (support : Finset Atom) (threshold : ℕ∞) : Table support where
  threshold _ := threshold
  antitone _ _ _ := le_rfl

def Table.principal (birth : Finset Atom) : Table birth where
  threshold p := if birth ⊆ p.val then 0 else ⊤
  antitone p q pq := by
    dsimp only
    by_cases active : birth ⊆ p.val
    · rw [if_pos active, if_pos (active.trans pq)]
    · rw [if_neg active]
      exact le_top

@[simp]
theorem Table.holds_principal (birth w : Finset Atom) :
    (Table.principal birth).Holds w ↔ birth ⊆ w := by
  by_cases active : birth ⊆ w
  · have full : birth ⊆ w ∩ birth := Finset.subset_inter active (Finset.Subset.refl _)
    simp [Table.Holds, Table.principal, profile, full, active]
  · have absent : ¬ birth ⊆ w ∩ birth := fun h => active (h.trans Finset.inter_subset_left)
    simp [Table.Holds, Table.principal, profile, absent, active]

def Table.enlarge {support larger : Finset Atom} (G : Table support)
    (_included : support ⊆ larger) : Table larger where
  threshold p := G.threshold (profile support p.val) - (p.val \ support).card
  antitone p q pq := tsub_le_tsub (G.antitone (profile_mono support pq))
    (by exact_mod_cast Finset.card_le_card (Finset.sdiff_subset_sdiff pq (Finset.Subset.refl support)))

theorem outside_count_split {support larger : Finset Atom} (included : support ⊆ larger)
    (w : Finset Atom) :
    (w \ larger).card + ((w ∩ larger) \ support).card = (w \ support).card := by
  have split : (w \ larger) ∪ ((w ∩ larger) \ support) = w \ support := by
    ext a
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    have implication := @included a
    by_cases member : a ∈ larger <;> aesop
  have apart : Disjoint (w \ larger) ((w ∩ larger) \ support) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_inter.mp (Finset.mem_sdiff.mp hb).1).2
  rw [← Finset.card_union_of_disjoint apart, split]

theorem Table.holds_enlarge {support larger : Finset Atom} (G : Table support)
    (included : support ⊆ larger) (w : Finset Atom) :
    (G.enlarge included).Holds w ↔ G.Holds w := by
  have same : profile support (w ∩ larger) = profile support w := by
    apply Subtype.ext
    ext a
    simp only [profile, Finset.mem_inter]
    have implication := @included a
    aesop
  change G.threshold (profile support (w ∩ larger)) - ((w ∩ larger) \ support).card ≤
    (w \ larger).card ↔ G.threshold (profile support w) ≤ (w \ support).card
  rw [same, tsub_le_iff_right, ← ENat.coe_add, outside_count_split included w]

def Table.restrict {support : Finset Atom} (G : Table support) (later : Finset Atom) :
    Table (support ∪ later) := G.enlarge Finset.subset_union_left

theorem Table.restrict_domain {support root later : Finset Atom} (G : Table support)
    (f : root ⟶ later) {w : Finset Atom} (g : later ⟶ w) :
    ((G.restrict later).domain later).app g ↔ (G.domain root).app (f ≫ g) :=
  G.holds_enlarge Finset.subset_union_left w

noncomputable def Table.implication {support : Finset Atom} (G H : Table support) :
    Table support := by
  classical
  refine ⟨fun p => Finset.univ.sup (fun q : Profile support =>
    if p ≤ q then implicationStep (G.threshold q) (H.threshold q) else 0), ?_⟩
  intro p q pq
  apply Finset.sup_le
  intro r hr
  split_ifs with qr
  · exact (Finset.le_sup (f := fun r : Profile support =>
      if p ≤ r then implicationStep (G.threshold r) (H.threshold r) else 0) hr).trans'
      (by rw [if_pos (pq.trans qr)])
  · exact zero_le

theorem Table.implication_coordinates {support : Finset Atom} (G H : Table support)
    (p : Profile support) (n : Nat) :
    (G.implication H).threshold p ≤ n ↔
      ∀ q : Profile support, p ≤ q → ∀ m : Nat, n ≤ m →
        G.threshold q ≤ m → H.threshold q ≤ m := by
  classical
  simp only [Table.implication, Finset.sup_le_iff, Finset.mem_univ, forall_const]
  constructor
  · intro bounded q pq
    have step := bounded q
    rw [if_pos pq] at step
    exact (implicationStep_le _ _ n).mp step
  · intro all q
    split_ifs with pq
    · exact (implicationStep_le _ _ n).mpr (all q pq)
    · exact zero_le

/-- Every extension of the support/count coordinates has an actual future world. -/
theorem future_coordinates [Infinite Atom] (support w q : Finset Atom)
    (qK : q ⊆ support) (wq : w ∩ support ⊆ q) (n : Nat)
    (count : (w \ support).card ≤ n) :
    ∃ z : Finset Atom, w ⊆ z ∧ z ∩ support = q ∧ (z \ support).card = n := by
  obtain ⟨fresh, avoids, size⟩ :=
    (w ∪ support).finite_toSet.infinite_compl.exists_subset_card_eq
      (n - (w \ support).card)
  have fresh_away : ∀ a ∈ fresh, a ∉ w ∧ a ∉ support := by
    intro a ha
    have outside := avoids ha
    simpa only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_union, not_or] using outside
  refine ⟨w ∪ q ∪ fresh, ?_, ?_, ?_⟩
  · exact (Finset.subset_union_left).trans Finset.subset_union_left
  · ext a
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨(hw | hq) | hf, hK⟩
      · exact wq (Finset.mem_inter.mpr ⟨hw, hK⟩)
      · exact hq
      · exact False.elim ((fresh_away a hf).2 hK)
    · intro hq
      exact ⟨Or.inl (Or.inr hq), qK hq⟩
  · have difference : (w ∪ q ∪ fresh) \ support = (w \ support) ∪ fresh := by
      ext a
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨(hw | hq) | hf, hK⟩
        · exact Or.inl ⟨hw, hK⟩
        · exact False.elim (hK (qK hq))
        · exact Or.inr hf
      · rintro (⟨hw, hK⟩ | hf)
        · exact ⟨Or.inl (Or.inl hw), hK⟩
        · exact ⟨Or.inr hf, (fresh_away a hf).2⟩
    have apart : Disjoint (w \ support) fresh := by
      apply Finset.disjoint_left.mpr
      intro a ha hf
      exact (fresh_away a hf).1 (Finset.mem_sdiff.mp ha).1
    rw [difference, Finset.card_union_of_disjoint apart, size]
    omega

theorem Table.holds_implication [Infinite Atom] {support : Finset Atom}
    (G H : Table support) (w : Finset Atom) :
    (G.implication H).Holds w ↔ ∀ z, w ⊆ z → G.Holds z → H.Holds z := by
  rw [Table.Holds, Table.implication_coordinates]
  constructor
  · intro all z wz active
    exact all (profile support z) (profile_mono support wz) (z \ support).card
      (Finset.card_le_card (Finset.sdiff_subset_sdiff wz (Finset.Subset.refl _))) active
  · intro all q pq n count active
    obtain ⟨z, wz, profile_eq, count_eq⟩ := future_coordinates support w q.val
      (Finset.mem_powerset.mp q.property) pq n count
    have same : profile support z = q := Subtype.ext profile_eq
    have present : G.Holds z := by simpa only [Table.Holds, same, count_eq] using active
    have result := all z wz present
    simpa only [Table.Holds, same, count_eq] using result

end MinervaOrder.FutureEvidence.ThresholdRegions

/-- info: 'MinervaOrder.FutureEvidence.ThresholdRegions.implicationStep_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThresholdRegions.implicationStep_le

/-- info: 'MinervaOrder.FutureEvidence.ThresholdRegions.profile_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThresholdRegions.profile_mono

/-- info: 'MinervaOrder.FutureEvidence.ThresholdRegions.Table.persistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThresholdRegions.Table.persistent

/-- info: 'MinervaOrder.FutureEvidence.ThresholdRegions.Table.holds_union' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThresholdRegions.Table.holds_union

/-- info: 'MinervaOrder.FutureEvidence.ThresholdRegions.Table.holds_intersection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThresholdRegions.Table.holds_intersection

/-- info: 'MinervaOrder.FutureEvidence.ThresholdRegions.Table.holds_principal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThresholdRegions.Table.holds_principal

/-- info: 'MinervaOrder.FutureEvidence.ThresholdRegions.outside_count_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThresholdRegions.outside_count_split

/-- info: 'MinervaOrder.FutureEvidence.ThresholdRegions.Table.holds_enlarge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThresholdRegions.Table.holds_enlarge

/-- info: 'MinervaOrder.FutureEvidence.ThresholdRegions.Table.restrict_domain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThresholdRegions.Table.restrict_domain

/-- info: 'MinervaOrder.FutureEvidence.ThresholdRegions.Table.implication_coordinates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThresholdRegions.Table.implication_coordinates

/-- info: 'MinervaOrder.FutureEvidence.ThresholdRegions.future_coordinates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThresholdRegions.future_coordinates

/-- info: 'MinervaOrder.FutureEvidence.ThresholdRegions.Table.holds_implication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThresholdRegions.Table.holds_implication

/-- info: 'MinervaOrder.FutureEvidence.ThresholdRegions.Table.domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThresholdRegions.Table.domain

/-- info: 'MinervaOrder.FutureEvidence.ThresholdRegions.Table.union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThresholdRegions.Table.union

/-- info: 'MinervaOrder.FutureEvidence.ThresholdRegions.Table.intersection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThresholdRegions.Table.intersection

/-- info: 'MinervaOrder.FutureEvidence.ThresholdRegions.Table.constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThresholdRegions.Table.constant

/-- info: 'MinervaOrder.FutureEvidence.ThresholdRegions.Table.principal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThresholdRegions.Table.principal

/-- info: 'MinervaOrder.FutureEvidence.ThresholdRegions.Table.enlarge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThresholdRegions.Table.enlarge

/-- info: 'MinervaOrder.FutureEvidence.ThresholdRegions.Table.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThresholdRegions.Table.restrict

/-- info: 'MinervaOrder.FutureEvidence.ThresholdRegions.Table.implication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ThresholdRegions.Table.implication
