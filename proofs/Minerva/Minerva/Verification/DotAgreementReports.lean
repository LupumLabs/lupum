import Minerva.Verification.DotAgreementDelivery
import Minerva.Verification.DeliveryAuditDistance

/-! A fixed family of checks on the same batch. Each index reports its
least conflicting dot or none. Up to k answers may be arbitrary. -/

open Aeneas Aeneas.Std

noncomputable section

namespace Minerva.Verification.DotAgreement

open DotFunCausalMerge DeliveryAudit DeliveryProjection EffectTransport

local instance : LinearOrder Dot := dotOrder

abbrev Batch := List (Frame Std.U8)

private theorem projected (f : Flag) (xs : Batch) (d : Dot) :
    collect (xs.map (project f)) d = .conflict ↔
      ∃ a ∈ xs, ∃ b ∈ xs, ∃ v w,
        lookup a d = some v ∧ lookup b d = some w ∧ f d v ≠ f d w := by
  have read (s : Frame Std.U8) : lookup (project f s) d = (lookup s d).map (f d) :=
    project_read f s d
  rw [conflict_iff]
  constructor
  · rintro ⟨_, ha, _, hb, v, w, l, r, ne⟩
    obtain ⟨a, ina, rfl⟩ := List.mem_map.mp ha
    obtain ⟨b, inb, rfl⟩ := List.mem_map.mp hb
    rw [read, Option.map_eq_some_iff] at l r
    obtain ⟨x, hx, rfl⟩ := l
    obtain ⟨y, hy, rfl⟩ := r
    exact ⟨a, ina, b, inb, x, y, hx, hy, ne⟩
  · rintro ⟨a, ina, b, inb, x, y, l, r, ne⟩
    exact ⟨_, List.mem_map_of_mem ina, _, List.mem_map_of_mem inb, _, _,
      by rw [read, l]; rfl, by rw [read, r]; rfl, ne⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def Reliable (p : ι → Flag) (k : Nat) (xs : Batch) (report : ι → Option Dot) : Prop :=
  ∃ bad : Finset ι, bad.card ≤ k ∧ ∀ i ∉ bad, ∀ d,
    report i = some d ↔ First (collect (xs.map (project (p i)))) d

def Locates (p : ι → Flag) (k : Nat) (decode : (ι → Option Dot) → Dot → Prop) : Prop :=
  ∀ xs : Batch, (∀ a ∈ xs, Valid a) → ∀ report, Reliable p k xs report → ∀ d,
    decode report d ↔ First (collect xs) d

def through (report : ι → Option Dot) (d : Dot) : Finset ι := by
  classical
  exact Finset.univ.filter fun i => ∃ e, report i = some e ∧ e ≤ d

/-- The (k+1)st smallest reported dot. Ties count once per index.
If fewer than k+1 answers are present, no dot meets this predicate. -/
def ranked (k : Nat) (report : ι → Option Dot) (d : Dot) : Prop :=
  k < (through report d).card ∧ ∀ e, e < d → (through report e).card ≤ k

private theorem through_iff {p : ι → Flag} {k : Nat} {xs : Batch} {report : ι → Option Dot}
    (distance : DistanceAbove p (k + k)) (reliable : Reliable p k xs report) (d : Dot) :
    k < (through report d).card ↔ ∃ e, e ≤ d ∧ collect xs e = .conflict := by
  classical
  obtain ⟨bad, size, exactAt⟩ := reliable
  constructor
  · intro many
    have notSub : ¬ through report d ⊆ bad :=
      fun sub => many.not_ge ((Finset.card_le_card sub).trans size)
    obtain ⟨i, reported, good⟩ := Finset.not_subset.mp notSub
    obtain ⟨e, hit, le⟩ := (Finset.mem_filter.mp reported).2
    have first := (exactAt i good e).mp hit
    obtain ⟨a, ha, b, hb, v, w, l, r, ne⟩ := (projected ..).mp first.2
    exact ⟨e, le, (conflict_iff ..).mpr
      ⟨a, ha, b, hb, v, w, l, r, fun eq => ne (congrArg (p i e) eq)⟩⟩
  · rintro ⟨e, le, conflict⟩
    obtain ⟨a, ha, b, hb, v, w, l, r, ne⟩ := (conflict_iff ..).mp conflict
    let diff := Finset.univ.filter fun i => p i e v ≠ p i e w
    have far : k + k < diff.card := distance e v w ne
    have sub : diff ⊆ bad ∪ through report d := by
      intro i hi
      by_cases faulty : i ∈ bad
      · exact Finset.mem_union_left _ faulty
      have clash := (projected (p i) xs e).mpr
        ⟨a, ha, b, hb, v, w, l, r, (Finset.mem_filter.mp hi).2⟩
      obtain ⟨j, first⟩ := (first_exists _).mpr ⟨e, clash⟩
      have before : j ≤ e := le_of_not_gt fun gt => first.1 e gt clash
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, j, (exactAt i faulty j).mpr first, before.trans le⟩)
    have bound := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    omega

theorem ranked_locates {p : ι → Flag} {k : Nat} (distance : DistanceAbove p (k + k)) :
    Locates p k (ranked k) := by
  intro xs _ report reliable d
  have count := through_iff distance reliable
  constructor
  · rintro ⟨many, before⟩
    have clear : ClearBefore (collect xs) d :=
      fun e lt hit => (before e lt).not_gt ((count e).mpr ⟨e, le_rfl, hit⟩)
    obtain ⟨e, le, clash⟩ := (count d).mp many
    exact ⟨clear, (le.eq_or_lt.resolve_right fun lt => clear e lt clash) ▸ clash⟩
  · rintro ⟨clear, hit⟩
    refine ⟨(count d).mpr ⟨d, le_rfl, hit⟩, fun e lt => le_of_not_gt fun many => ?_⟩
    obtain ⟨x, le, clash⟩ := (count e).mp many
    exact clear x (lt_of_le_of_lt le lt) clash

theorem second_of_twelve : Locates (fun i _ v => protectedByte v i) 1 (ranked 1) :=
  ranked_locates ((decoder_iff _ 1 1).mp ⟨_, width_attained⟩)

private theorem two {V : Type} [DecidableEq V] (d e : Dot) (a b : Frame V) (v w : V)
    (left : ∀ q, lookup a q = if q = d then some v else none)
    (right : ∀ q, lookup b q = if q = d then some w else none) :
    First (collect [a, b]) e ↔ e = d ∧ v ≠ w := by
  have hit (q : Dot) : collect [a, b] q = .conflict ↔ q = d ∧ v ≠ w := by
    by_cases h : q = d <;> simp [collect, combine, observe, left, right, h, Cell.combine]
  rw [First, hit]
  refine ⟨And.right, fun h => ⟨fun q lt clash => ?_, h⟩⟩
  exact (ne_of_lt lt) (((hit q).mp clash).1.trans h.1.symm)

private theorem two_at (d e : Dot) (v w : Std.U8) (f : Flag) :
    First (collect ([probe d v, probe d w].map (project f))) e ↔
      e = d ∧ f d v ≠ f d w := by
  have read (x : Std.U8) (q : Dot) : lookup (project f (probe d x)) q =
      if q = d then some (f d x) else none := by
    have h : lookup (project f (probe d x)) q = (lookup (probe d x) q).map (f q) :=
      project_read f _ _
    rw [h, probe_read]
    split <;> simp_all
  exact two d e _ _ _ _ (read v) (read w)

private theorem byte_pair (d : Dot) (v w : Std.U8) :
    First (collect [probe d v, probe d w]) d ↔ v ≠ w := by
  rw [two d d _ _ v w (fun q => probe_read d q v) (fun q => probe_read d q w)]
  exact and_iff_right rfl

/-- No decoder can improve the distance requirement. A short distance
lets a clean batch and a conflicting one give the identical vector of dots. -/
theorem locates_iff (p : ι → Flag) (k : Nat) :
    (∃ decode, Locates p k decode) ↔ DistanceAbove p (k + k) := by
  refine ⟨?_, fun far => ⟨_, ranked_locates far⟩⟩
  rintro ⟨decode, correct⟩ d v w ne
  classical
  let diff := Finset.univ.filter fun i => p i d v ≠ p i d w
  change k + k < diff.card
  by_contra! close
  obtain ⟨fake, sub, card⟩ := Finset.exists_subset_card_eq (min_le_left diff.card k)
  let report (i : ι) := if i ∈ fake then some d else none
  have valid (x : Std.U8) : ∀ a ∈ [probe d v, probe d x], Valid a := by
    simp [probe_valid]
  have positive : Reliable p k [probe d v, probe d w] report := by
    refine ⟨diff \ fake, ?_, ?_⟩
    · rw [Finset.card_sdiff_of_subset sub]
      omega
    · intro i good e
      rw [two_at]
      by_cases mem : i ∈ fake
      · have ne := (Finset.mem_filter.mp (sub mem)).2
        simp [report, mem, ne, eq_comm]
      · have equal : p i d v = p i d w := by
          by_contra ne
          exact good (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne⟩, mem⟩)
        simp [report, mem, equal]
  have negative : Reliable p k [probe d v, probe d v] report := by
    refine ⟨fake, by omega, fun i good e => ?_⟩
    rw [two_at]
    simp [report, good]
  have same := (correct _ (valid v) report negative d).mp
    ((correct _ (valid w) report positive d).mpr ((byte_pair ..).mpr ne))
  exact (byte_pair ..).mp same rfl

theorem twelve_necessary {n : Nat} (p : Fin n → Flag) {decode}
    (exactAt : Locates p 1 decode) : 12 ≤ n :=
  width_lower (threshold_correct ((locates_iff p 1).mp ⟨_, exactAt⟩))

end Minerva.Verification.DotAgreement

/-- info: 'Minerva.Verification.DotAgreement.ranked_locates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotAgreement.ranked_locates

/-- info: 'Minerva.Verification.DotAgreement.second_of_twelve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotAgreement.second_of_twelve

/-- info: 'Minerva.Verification.DotAgreement.locates_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotAgreement.locates_iff

/-- info: 'Minerva.Verification.DotAgreement.twelve_necessary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotAgreement.twelve_necessary
