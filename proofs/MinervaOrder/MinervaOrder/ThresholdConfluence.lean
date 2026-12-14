import MinervaOrder.ThresholdPaths
import MinervaOrder.NormalForm

/-!
# Exact per-seed threshold confluence

The projection may identify distinct terminal states. Boundary amplification
repairs that loss: a path passing a terminal coordinate value contains an
enabled unit increment there, which can be extended to the next boundary and
then to a terminal state. The resulting fork remains distinct in the quotient.
-/

namespace MinervaOrder.Threshold

open MinervaOrder.SignedEnvelope MinervaOrder.FairClosure

variable {ι : Type*} [DecidableEq ι] {h : ι → ℕ}

/-- Actual joinability on the complete reachable cone of the supplied seed. -/
def ConfluentFrom (F : Net h) (s : Box h) : Prop :=
  ConfluentOn (unit F) (Reachable (unit F) s)

namespace Program

theorem reachable_le (P : Program h) {x y : Box h} (hr : Reachable (unit P.net) x y) : x ≤ y := by
  obtain ⟨w, rfl⟩ := hr
  exact InflationaryOn.le_stepWord (unit_inflationaryOn P.net x) (Reachable.refl _ _) w

/-- A unit path passing a value contains an enabled increment at exactly that value. -/
theorem crossing_source (P : Program h) {x q : Box h} (hr : Reachable (unit P.net) x q)
    (i : ι) (v : ℕ) (hlo : x.1 i ≤ v) (hhi : v < q.1 i) :
    ∃ y, Reachable (unit P.net) x y ∧ y.1 i = v ∧ Enabled P.net y i := by
  obtain ⟨w, rfl⟩ := hr
  induction w generalizing x with
  | nil => simp only [stepWord_nil] at hhi; omega
  | cons a w ih =>
    by_cases ht : (unit P.net a x).1 i ≤ v
    · obtain ⟨y, hy, hv, he⟩ := ih ht hhi
      exact ⟨y, SignedEnvelope.Reachable.trans' ((Reachable.refl _ _).step a) hy, hv, he⟩
    · have hen : Enabled P.net x a := by
        by_contra hn
        rw [unit_of_not_enabled hn] at ht
        exact ht hlo
      have hai : a = i := by
        by_contra hn
        rw [unit_of_enabled hen] at ht
        have heq : (fire P.net x a hen).1 i = x.1 i := raise_apply_ne _ _ (Ne.symm hn)
        exact ht (heq ▸ hlo)
      subst a
      have hs : (unit P.net i x).1 i = x.1 i + 1 := by
        rw [unit_of_enabled hen]; exact raise_apply_self _ _ _
      exact ⟨x, Reachable.refl _ _, by omega, hen⟩

variable [Fintype ι]

/-- Finite inflationary unit actions have a reachable terminal state, even with no actions. -/
theorem terminal_exists (P : Program h) (x : Box h) :
    ∃ y, Reachable (unit P.net) x y ∧ CommonFixed (unit P.net) y := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl hempty => exact ⟨x, Reachable.refl _ _, fun i => isEmptyElim i⟩
  | inr hnonempty =>
    obtain ⟨σ, hσ⟩ := exists_fair (ι := ι)
    obtain ⟨y, hy, hs⟩ := (isPotential_of_finite (unit_inflationaryOn P.net x)).fair_stabilizes hσ
    exact ⟨y, (reduces_of_stabilizes hs).reachable (Reachable.refl _ _), hy⟩

/-- Amplification separates terminal projections without assuming projection is injective. -/
theorem boundary_amplification (P : Program h) {s p q : Box h}
    (hp : Reachable (unit P.net) s p) (hq : Reachable (unit P.net) s q)
    (i : ι) (hlt : p.1 i < q.1 i) :
    ∃ z, Reachable (unit P.net) s z ∧ CommonFixed (unit P.net) z ∧
      (P.project p).1 i < (P.project z).1 i := by
  obtain ⟨y, hy, hv, hen⟩ := P.crossing_source hq i (p.1 i) (P.reachable_le hp i) hlt
  let b := (P.partition i).next (y.1 i) hen.lt_height
  let t := put y i b ((P.partition i).next_le_cap hen.lt_height)
  have hyt : Reachable (unit P.net) y t := ⟨_, P.boundary_word y i hen⟩
  obtain ⟨z, hz, hf⟩ := P.terminal_exists t
  refine ⟨z, SignedEnvelope.Reachable.trans' hy (SignedEnvelope.Reachable.trans' hyt hz), hf, ?_⟩
  have htz := P.project_mono (P.reachable_le hz) i
  have hb : (P.project t).1 i = (P.project p).1 i + 1 := by
    change (P.partition i).index ((put y i b _).1 i) = _
    rw [put_self]
    change (P.partition i).index ((P.partition i).next (y.1 i) hen.lt_height) = _
    rw [(P.partition i).index_next, hv]
    rfl
  change (P.project t).1 i ≤ (P.project z).1 i at htz
  rw [hb] at htz
  exact lt_of_lt_of_le (Nat.lt_succ_self _) htz

/-- Every concrete fork has a fork whose terminal projections are distinct. -/
theorem project_fork (P : Program h) {s : Box h} (hf : Fork P.net s) :
    Fork P.quotient.net (P.project s) := by
  obtain ⟨p, q, hp, hq, hfp, hfq, hne⟩ := hf
  have hcoord : ∃ i, p.1 i ≠ q.1 i := by
    by_contra hn
    push Not at hn
    exact hne (Subtype.ext (funext hn))
  obtain ⟨i, hi⟩ := hcoord
  have build : ∀ a b : Box h, Reachable (unit P.net) s a → Reachable (unit P.net) s b →
      P.net a = a → a.1 i < b.1 i → Fork P.quotient.net (P.project s) := by
    intro a b ha hb hfa hab
    obtain ⟨z, hz, hzt, hlt⟩ := P.boundary_amplification ha hb i hab
    refine ⟨P.project a, P.project z, P.project_reachable ha, P.project_reachable hz, ?_, ?_, ?_⟩
    · exact (commonFixed_unit_iff P.quotient.net_inflationary _).mp
        ((P.fixed_project a).mpr ((commonFixed_unit_iff P.net_inflationary _).mpr hfa))
    · exact (commonFixed_unit_iff P.quotient.net_inflationary _).mp ((P.fixed_project z).mpr hzt)
    · intro heq
      rw [heq] at hlt
      exact Nat.lt_irrefl _ hlt
  obtain hi | hi := Nat.lt_or_gt_of_ne hi
  · exact build p q hp hq hfp hi
  · exact build q p hq hp hfq hi

/-- Quotient terminal forks lift from the original concrete seed. -/
theorem lift_fork (P : Program h) {s : Box h} (hf : Fork P.quotient.net (P.project s)) :
    Fork P.net s := by
  obtain ⟨a, b, ha, hb, hfa, hfb, hne⟩ := hf
  obtain ⟨p, hp, heqa⟩ := P.lift_reachable ha
  obtain ⟨q, hq, heqb⟩ := P.lift_reachable hb
  refine ⟨p, q, hp, hq, ?_, ?_, ?_⟩
  · apply (commonFixed_unit_iff P.net_inflationary _).mp
    apply (P.fixed_project p).mp
    rw [heqa]
    exact (commonFixed_unit_iff P.quotient.net_inflationary _).mpr hfa
  · apply (commonFixed_unit_iff P.net_inflationary _).mp
    apply (P.fixed_project q).mp
    rw [heqb]
    exact (commonFixed_unit_iff P.quotient.net_inflationary _).mpr hfb
  · intro heq
    exact hne (heqa.symm.trans ((congrArg P.project heq).trans heqb))

theorem fork_iff (P : Program h) (s : Box h) :
    Fork P.net s ↔ Fork P.quotient.net (P.project s) := ⟨P.project_fork, P.lift_fork⟩

/-- Joinability and absence of distinct terminal endpoints agree by finite termination. -/
theorem confluentFrom_iff_not_fork (P : Program h) (s : Box h) :
    ConfluentFrom P.net s ↔ ¬Fork P.net s := by
  constructor
  · intro hc hf
    obtain ⟨p, q, ⟨v, hv⟩, ⟨w, hw⟩, hfp, hfq, hne⟩ := hf
    have hp : Reduces (unit P.net) s p := hv ▸ reduces_stepWord _ v s
    have hq : Reduces (unit P.net) s q := hw ▸ reduces_stepWord _ w s
    obtain ⟨z, hpz, hqz⟩ := hc s (Reachable.refl _ _) p q hp hq
    exact hne (((commonFixed_unit_iff P.net_inflationary p).mpr hfp).reduces_eq hpz |>.symm.trans
      (((commonFixed_unit_iff P.net_inflationary q).mpr hfq).reduces_eq hqz))
  · intro hnf x hx y z hxy hxz
    obtain ⟨p, hp, hfp⟩ := P.terminal_exists y
    obtain ⟨q, hq, hfq⟩ := P.terminal_exists z
    have heq : p = q := by
      by_contra hn
      exact hnf ⟨p, q, SignedEnvelope.Reachable.trans' (hxy.reachable hx) hp,
        SignedEnvelope.Reachable.trans' (hxz.reachable hx) hq,
        (commonFixed_unit_iff P.net_inflationary _).mp hfp,
        (commonFixed_unit_iff P.net_inflationary _).mp hfq, hn⟩
    refine ⟨p, ?_, ?_⟩
    · obtain ⟨w, rfl⟩ := hp
      exact reduces_stepWord _ _ _
    · rw [heq]
      obtain ⟨w, rfl⟩ := hq
      exact reduces_stepWord _ _ _

/-- Exact confluence equivalence for every lawful seed, including seeds inside cells. -/
theorem confluentFrom_iff (P : Program h) (s : Box h) :
    ConfluentFrom P.net s ↔ ConfluentFrom P.quotient.net (P.project s) := by
  rw [P.confluentFrom_iff_not_fork, P.quotient.confluentFrom_iff_not_fork, P.fork_iff]

/-- All-seed equivalence follows using coverage of the entire quotient carrier. -/
theorem all_confluent_iff (P : Program h) :
    (∀ s, ConfluentFrom P.net s) ↔ ∀ a, ConfluentFrom P.quotient.net a := by
  constructor
  · intro hc a
    obtain ⟨s, rfl⟩ := P.project_surjective a
    exact (P.confluentFrom_iff s).mp (hc s)
  · intro hc s
    exact (P.confluentFrom_iff s).mpr (hc (P.project s))

/-- Existing quotient label evidence proves concrete confluence, without a leastness claim. -/
theorem confluentFrom_of_certificate (P : Program h) {label : Box P.height → Box P.height}
    (cert : NormalForm.Certificate (unit P.quotient.net) label) (s : Box h) :
    ConfluentFrom P.net s := by
  apply (P.confluentFrom_iff s).mpr
  intro x _
  exact cert.confluent (le_unit P.quotient.net) x trivial

end Program
end MinervaOrder.Threshold

/-- info: 'MinervaOrder.Threshold.Program.reachable_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Program.reachable_le

/-- info: 'MinervaOrder.Threshold.Program.crossing_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Program.crossing_source

/-- info: 'MinervaOrder.Threshold.Program.terminal_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Program.terminal_exists

/-- info: 'MinervaOrder.Threshold.Program.boundary_amplification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Program.boundary_amplification

/-- info: 'MinervaOrder.Threshold.Program.project_fork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Program.project_fork

/-- info: 'MinervaOrder.Threshold.Program.lift_fork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Program.lift_fork

/-- info: 'MinervaOrder.Threshold.Program.fork_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Program.fork_iff

/-- info: 'MinervaOrder.Threshold.Program.confluentFrom_iff_not_fork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Program.confluentFrom_iff_not_fork

/-- info: 'MinervaOrder.Threshold.Program.confluentFrom_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Program.confluentFrom_iff

/-- info: 'MinervaOrder.Threshold.Program.all_confluent_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Program.all_confluent_iff

/-- info: 'MinervaOrder.Threshold.Program.confluentFrom_of_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Program.confluentFrom_of_certificate
