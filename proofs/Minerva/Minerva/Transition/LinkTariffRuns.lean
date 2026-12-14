import Minerva.Transition.LinkTariffEnvelope
import Minerva.Transition.PairedRowSpend

set_option autoImplicit false
namespace Minerva.Transition.LinkTariffRuns

open Minerva.Transition.LinkTariffEnvelope
open Minerva.Transition.TypedExitTesting
open Minerva.Transition.PairedRowSpend

universe u
variable {I : Interface.{u}} {v : I.View} {d : Nat}
variable (π : Pricing I) (s : I.State v) (a : I.Command v)
variable (child : (r : I.Response a) → Client I d (I.next r)) (p : Vector (I.Response a))
  (verdict : I.Response a → Bool)

/-- A deterministic price and verdict on every actually delivered successor.
This premise imposes no obligations on unreachable concrete states. -/
def FixedSuffix : Prop :=
  ∀ r t inc, π.priced s a (.inl ⟨r,t⟩) inc → ∀ e j,
    Runs π (child r) t e j ↔ e = .verdict (verdict r) ∧ j = p r

theorem actual_runs_iff (fixed : FixedSuffix π s a child p verdict) (e : Ending I.Terminal) (k : Nat) :
    Runs π (.act a child) s e k ↔
      (∃ z, π.priced s a (.inr z) k ∧ e = .source z) ∨
      (∃ r t inc, π.priced s a (.inl ⟨r,t⟩) inc ∧ e = .verdict (verdict r) ∧ k = inc + p r) := by
  constructor
  · rintro (h | ⟨r,t,inc,j,row,more,rfl⟩)
    · exact Or.inl h
    · obtain ⟨he, rfl⟩ := (fixed r t inc row e j).1 more
      exact Or.inr ⟨r,t,inc,row,he,rfl⟩
  · rintro (h | ⟨r,t,inc,row,he,rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨r,t,inc,p r,row,(fixed r t inc row e _).2 ⟨he,rfl⟩,rfl⟩

/-- The optional maximum is actually attained when present, and every member
of the original relation is bounded by a present maximum. -/
def Peak (S : Nat → Prop) (m : Option Nat) : Prop :=
  (∀ n, m = some n → S n) ∧ ∀ n, S n → ∃ j, m = some j ∧ n ≤ j

structure RowPeaks (x : Profile (I.Response a)) : Prop where
  terminal : Peak (fun k => ∃ z, π.priced s a (.inr z) k) x.terminal
  reply : ∀ r, Peak (fun k => ∃ t, π.priced s a (.inl ⟨r,t⟩) k) (x.reply r)

theorem peak_term_le_iff {S : Nat → Prop} {m : Option Nat} (h : Peak S m) (j b : Nat) :
    term m j ≤ b ↔ ∀ k, S k → k + j + 1 ≤ b := by
  constructor
  · intro le k hk
    obtain ⟨i, hi, hit⟩ := h.2 k hk
    rw [hi] at le
    simp only [term] at le
    omega
  · intro all
    cases eq : m with
    | none => exact Nat.zero_le _
    | some i => exact all i (h.1 i eq)

theorem rank_eq_term_zero (m : Option Nat) : rank m = term m 0 := by cases m <;> rfl

variable [Fintype (I.Response a)]

/-- Exact equality of all natural cuts determines the optional attained peak, even
for the empty row set. Encoding a run of spend zero has rank one. -/
theorem height_le_iff_actual_runs (x : Profile (I.Response a)) (summ : RowPeaks π s a x)
    (fixed : FixedSuffix π s a child p verdict) (b : Nat) :
    height x p ≤ b ↔ ∀ e k, Runs π (.act a child) s e k → k + 1 ≤ b := by
  rw [height_le_iff, rank_eq_term_zero, peak_term_le_iff summ.terminal]
  constructor
  · rintro ⟨ht, hr⟩ e k actual
    rcases (actual_runs_iff π s a child p verdict fixed e k).1 actual with
      ⟨z, row, _⟩ | ⟨r,t,inc,row,_,rfl⟩
    · exact ht k ⟨z,row⟩
    · exact (peak_term_le_iff (summ.reply r) (p r) b).1 (hr r) inc ⟨t,row⟩
  · intro all
    constructor
    · rintro k ⟨z,row⟩
      exact all (.source z) k ((actual_runs_iff π s a child p verdict fixed ..).2 (Or.inl ⟨z,row,rfl⟩))
    · intro r
      apply (peak_term_le_iff (summ.reply r) (p r) b).2
      rintro k ⟨t,row⟩
      exact all (.verdict (verdict r)) (k+p r)
        ((actual_runs_iff π s a child p verdict fixed ..).2 (Or.inr ⟨r,t,k,row,rfl,rfl⟩))

omit [Fintype (I.Response a)] in
/-- Exact ending support depends on terminal reasons and the reply-indexed
Boolean leaf, while price depends on the single global terminal maximum. -/
theorem actual_ends_iff (fixed : FixedSuffix π s a child p verdict) (e : Ending I.Terminal) :
    (.act a child : Client I (d+1) v).Ends s e ↔
      (∃ z k, π.priced s a (.inr z) k ∧ e = .source z) ∨
      (∃ r t k, π.priced s a (.inl ⟨r,t⟩) k ∧ e = .verdict (verdict r)) := by
  rw [ends_iff_exists_runs π]
  constructor
  · rintro ⟨k,h⟩
    rcases (actual_runs_iff π s a child p verdict fixed e k).1 h with
      ⟨z,row,he⟩ | ⟨r,t,inc,row,he,_⟩
    · exact Or.inl ⟨z,k,row,he⟩
    · exact Or.inr ⟨r,t,inc,row,he⟩
  · rintro (⟨z,k,row,he⟩ | ⟨r,t,inc,row,he⟩)
    · exact ⟨k,(actual_runs_iff π s a child p verdict fixed ..).2 (Or.inl ⟨z,row,he⟩)⟩
    · exact ⟨_,(actual_runs_iff π s a child p verdict fixed ..).2 (Or.inr ⟨r,t,inc,row,he,rfl⟩)⟩

theorem envelope_actual_peak (x : Profile (I.Response a)) (summ : RowPeaks π s a x)
    (fixed : FixedSuffix π s a child p verdict) :
    Peak (fun k => ∃ e, Runs π (.act a child) s e k) (envelope x p) := by
  have cuts := height_le_iff_actual_runs π s a child p verdict x summ fixed
  have upper := (cuts (height x p)).1 le_rfl
  constructor
  · intro k present
    have hk : height x p = k + 1 := by
      change height x p = rank (some k)
      simpa only [envelope, rank_unrank] using congrArg rank present
    by_contra absent
    have bad := (cuts k).2 (fun e j run => by
      have hj := upper e j run
      have hne : j ≠ k := fun eq => absent ⟨e, eq ▸ run⟩
      omega)
    omega
  · rintro k ⟨e,run⟩
    have h := upper e k run
    cases eq : height x p with
    | zero => omega
    | succ n =>
      refine ⟨n, ?_, by omega⟩
      simp [envelope, eq, unrank]


omit [Fintype (I.Response a)] in
/-- Price erasure still keeps which source reasons and public replies can occur. -/
def SameSupport (t : I.State v) : Prop :=
  (∀ z, (∃ k, π.priced s a (.inr z) k) ↔ ∃ k, π.priced t a (.inr z) k) ∧
  (∀ r, (∃ q k, π.priced s a (.inl ⟨r,q⟩) k) ↔ ∃ q k, π.priced t a (.inl ⟨r,q⟩) k)

omit [Fintype (I.Response a)] in
theorem actual_endings_agree (t : I.State v) (support : SameSupport π s a t)
    (fs : FixedSuffix π s a child p verdict) (ft : FixedSuffix π t a child p verdict)
    (e : Ending I.Terminal) :
    (.act a child : Client I (d+1) v).Ends s e ↔ (.act a child : Client I (d+1) v).Ends t e := by
  rw [actual_ends_iff π s a child p verdict fs e, actual_ends_iff π t a child p verdict ft e]
  constructor
  · rintro (⟨z,k,row,he⟩ | ⟨r,q,k,row,he⟩)
    · obtain ⟨j,rj⟩ := (support.1 z).1 ⟨k,row⟩
      exact Or.inl ⟨z,j,rj,he⟩
    · obtain ⟨q',j,rj⟩ := (support.2 r).1 ⟨q,k,row⟩
      exact Or.inr ⟨r,q',j,rj,he⟩
  · rintro (⟨z,k,row,he⟩ | ⟨r,q,k,row,he⟩)
    · obtain ⟨j,rj⟩ := (support.1 z).2 ⟨k,row⟩
      exact Or.inl ⟨z,j,rj,he⟩
    · obtain ⟨q',j,rj⟩ := (support.2 r).2 ⟨q,k,row⟩
      exact Or.inr ⟨r,q',j,rj,he⟩

/-- With common ending support, the calculated envelope equality is equivalent
to actual typed observation equality (ending set and all native spend caps).
Totality of typed runs handles the rank-zero cut. -/
theorem actual_observations_iff_envelope (t : I.State v) (x y : Profile (I.Response a))
    (sx : RowPeaks π s a x) (sy : RowPeaks π t a y)
    (fs : FixedSuffix π s a child p verdict) (ft : FixedSuffix π t a child p verdict)
    (support : SameSupport π s a t) :
    ((∀ e, (.act a child : Client I (d+1) v).Ends s e ↔ (.act a child : Client I (d+1) v).Ends t e) ∧
      ∀ b : Nat, (∀ e k, Runs π (.act a child) s e k → k ≤ b) ↔
                 (∀ e k, Runs π (.act a child) t e k → k ≤ b)) ↔
      envelope x p = envelope y p := by
  have hs := height_le_iff_actual_runs π s a child p verdict x sx fs
  have ht := height_le_iff_actual_runs π t a child p verdict y sy ft
  have existsRun (state : I.State v) : ∃ e k, Runs π (.act a child) state e k := by
    obtain ⟨e, he⟩ := (.act a child : Client I (d+1) v).exists_ending state
    exact ⟨e, (ends_iff_exists_runs π _ _ _).1 he⟩
  rw [envelope_eq_iff]
  constructor
  · rintro ⟨_,budgets⟩
    have cuts : ∀ b : Nat, height x p ≤ b ↔ height y p ≤ b := by
      intro b
      rw [hs, ht]
      cases b with
      | zero =>
        obtain ⟨e,k,hr⟩ := existsRun s
        obtain ⟨e',j,hr'⟩ := existsRun t
        constructor
        · intro h; have absurd := h e k hr; omega
        · intro h; have absurd := h e' j hr'; omega
      | succ b => simpa only [Nat.add_one_le_add_one_iff] using budgets b
    exact le_antisymm ((cuts _).2 le_rfl) ((cuts _).1 le_rfl)
  · intro eq
    refine ⟨actual_endings_agree π s a child p verdict t support fs ft, fun b => ?_⟩
    have cuts := (hs (b+1)).symm.trans ((show height x p ≤ b+1 ↔ height y p ≤ b+1 by rw [eq]).trans (ht (b+1)))
    simpa only [Nat.add_one_le_add_one_iff] using cuts

end Minerva.Transition.LinkTariffRuns

/-- info: 'Minerva.Transition.LinkTariffRuns.actual_runs_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffRuns.actual_runs_iff

/-- info: 'Minerva.Transition.LinkTariffRuns.peak_term_le_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffRuns.peak_term_le_iff

/-- info: 'Minerva.Transition.LinkTariffRuns.rank_eq_term_zero' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffRuns.rank_eq_term_zero

/-- info: 'Minerva.Transition.LinkTariffRuns.height_le_iff_actual_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffRuns.height_le_iff_actual_runs

/-- info: 'Minerva.Transition.LinkTariffRuns.actual_ends_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffRuns.actual_ends_iff

/-- info: 'Minerva.Transition.LinkTariffRuns.envelope_actual_peak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffRuns.envelope_actual_peak

/-- info: 'Minerva.Transition.LinkTariffRuns.actual_endings_agree' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffRuns.actual_endings_agree

/-- info: 'Minerva.Transition.LinkTariffRuns.actual_observations_iff_envelope' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffRuns.actual_observations_iff_envelope
