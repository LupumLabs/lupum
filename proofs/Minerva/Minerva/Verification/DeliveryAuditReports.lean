import Minerva.Verification.DeliveryAudit
import Mathlib.InformationTheory.Hamming

/-! Decide order independence from a possibly inaccurate set of failed checks.
The decoder receives only the index set. It cannot inspect either payload. -/

open Aeneas Aeneas.Std

noncomputable section

namespace Minerva.Verification.DeliveryAudit

open CapturedDelivery DeliveryProjection DotFunCausalMerge EffectTransport

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def failures (p : ι → Flag) (a b : Frame Std.U8) : Finset ι := by
  classical
  exact Finset.univ.filter fun i => ¬SameResult flags (project (p i) a) (project (p i) b)

/-- A report may omit real disagreements or invent disagreements. -/
def Within (miss alarm : Nat) (actual reported : Finset ι) : Prop :=
  (actual \ reported).card ≤ miss ∧ (reported \ actual).card ≤ alarm

abbrev Admission := Frame Std.U8 → Frame Std.U8 → Prop

def CorrectOn (admitPair : Admission) (p : ι → Flag) (miss alarm : Nat)
    (accept : Finset ι → Prop) : Prop :=
  ∀ a b, Valid a → Valid b → admitPair a b →
    ∀ reported, Within miss alarm (failures p a b) reported →
    (accept reported ↔ SameResult bytes a b)

abbrev Correct (p : ι → Flag) := CorrectOn (fun _ _ => True) p

def DistanceAbove (p : ι → Flag) (bound : Nat) : Prop :=
  ∀ d v w, v ≠ w → bound < hammingDist (fun i => p i d v) (fun i => p i d w)

omit [DecidableEq ι] in
private theorem clean {p : ι → Flag} {a b : Frame Std.U8} (ha : Valid a) (hb : Valid b)
    (same : SameResult bytes a b) : failures p a b = ∅ := by
  classical
  apply Finset.filter_eq_empty_iff.mpr
  intro i _ failed
  apply failed
  exact (flags_iff _ ha hb).mpr fun d v w l r =>
    congrArg (p i d) ((bytes_iff ha hb).mp same d v w l r)

private theorem threshold_on {admitPair : Admission} {p : ι → Flag} {miss alarm : Nat}
    (many : ∀ a b, Valid a → Valid b → admitPair a b → ¬ SameResult bytes a b →
      miss + alarm < (failures p a b).card) :
    CorrectOn admitPair p miss alarm (fun reported => reported.card ≤ alarm) := by
  intro a b ha hb permitted reported allowed
  obtain ⟨omitted, invented⟩ := allowed
  constructor
  · intro small
    by_contra conflict
    have lower := many a b ha hb permitted conflict
    have split := Finset.card_sdiff_add_card_inter (failures p a b) reported
    have upper : (failures p a b ∩ reported).card ≤ reported.card :=
      Finset.card_le_card Finset.inter_subset_right
    omega
  · intro same
    simpa only [clean ha hb same, Finset.sdiff_empty] using invented

/-- When conflicts can only occur together, count their combined set of
failed checks. One admitted clean pair suffices for the converse. -/
theorem restricted_iff (admitPair : Admission) (p : ι → Flag) (miss alarm : Nat)
    (baseline : ∃ x y, Valid x ∧ Valid y ∧ admitPair x y ∧ SameResult bytes x y) :
    (∃ accept, CorrectOn admitPair p miss alarm accept) ↔
      ∀ a b, Valid a → Valid b → admitPair a b → ¬ SameResult bytes a b →
        miss + alarm < (failures p a b).card := by
  constructor
  · rintro ⟨accept, correct⟩ a b ha hb allowed conflict
    obtain ⟨x, y, hx, hy, permitted, same⟩ := baseline
    let actual := failures p a b
    change miss + alarm < actual.card
    by_contra! small
    obtain ⟨report, sub, size⟩ := Finset.exists_subset_card_eq (min_le_left actual.card alarm)
    have ok : Within miss alarm (failures p x y) report := by
      simp [Within, clean hx hy same, size]
    have noisy : Within miss alarm actual report := by
      rw [Within, Finset.card_sdiff_of_subset sub, Finset.sdiff_eq_empty_iff_subset.mpr sub]
      simp only [Finset.card_empty, Nat.zero_le, and_true]
      omega
    exact conflict ((correct a b ha hb allowed report noisy).mp
      ((correct x y hx hy permitted report ok).mpr same))
  · exact fun many => ⟨_, threshold_on many⟩

/-- A single bad dot forces all the checks separating its two bytes to fail.
Other disagreements can add failed checks, but cannot cancel these. -/
theorem threshold_correct {p : ι → Flag} {miss alarm : Nat}
    (distance : DistanceAbove p (miss + alarm)) :
    Correct p miss alarm (fun reported => reported.card ≤ alarm) := by
  classical
  apply threshold_on
  intro a b ha hb _ conflict
  by_contra! small
  apply conflict
  apply (bytes_iff ha hb).mpr
  intro d v w l r
  by_contra ne
  have many := distance d v w ne
  have sub : (Finset.univ.filter fun i => p i d v ≠ p i d w) ⊆ failures p a b := by
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun passed => ?_⟩
    exact (Finset.mem_filter.mp hi).2 ((flags_iff _ ha hb).mp passed d v w l r)
  exact many.not_ge ((Finset.card_le_card sub).trans small)

omit [DecidableEq ι] in
private theorem probe_distance (p : ι → Flag) (d : Dot) (v w : Std.U8) :
    (failures p (probe d v) (probe d w)).card =
      hammingDist (fun i => p i d v) (fun i => p i d w) := by
  unfold hammingDist failures
  congr 1
  ext i
  simp only [Finset.mem_filter, (singleton_iff d v w (p i)).2, ne_eq]

/-- Exact criterion even when the decoder sees which checks failed.
Below the distance bound a clean and a conflicting singleton admit the
very same report. -/
theorem decoder_iff (p : ι → Flag) (miss alarm : Nat) :
    (∃ accept, Correct p miss alarm accept) ↔ DistanceAbove p (miss + alarm) := by
  refine ⟨?_, fun h => ⟨_, threshold_correct h⟩⟩
  intro correct d v w ne
  rw [← probe_distance]
  have hv := probe_valid d v
  have self : SameResult bytes (probe d v) (probe d v) :=
    (bytes_iff hv hv).mpr fun _ _ _ l r => Option.some.inj (l.symm.trans r)
  exact (restricted_iff (fun _ _ => True) p miss alarm ⟨_, _, hv, hv, trivial, self⟩).mp
    correct _ _ hv (probe_valid d w) trivial fun same =>
      ne ((bytes_iff hv (probe_valid d w)).mp same d _ _ (by simp [probe_read]) (by simp [probe_read]))

end Minerva.Verification.DeliveryAudit

/-- info: 'Minerva.Verification.DeliveryAudit.restricted_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DeliveryAudit.restricted_iff

/-- info: 'Minerva.Verification.DeliveryAudit.threshold_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DeliveryAudit.threshold_correct

/-- info: 'Minerva.Verification.DeliveryAudit.decoder_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DeliveryAudit.decoder_iff
