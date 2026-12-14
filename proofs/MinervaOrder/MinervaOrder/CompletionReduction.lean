import MinervaOrder.SpineReduction
import MinervaOrder.SpineInstances
import MinervaOrder.RankedDemandExamples

/-!
# Early-work preservation through inhibition and repair

The carrier and unit actions are the existing ranked-demand examples. The
parameter remains frozen, including seeds already above demand. Interior driver
selection preserves early-work outcomes for every height and seed; it does not
preserve interior-work observations or interrupted prefixes.
-/

namespace MinervaOrder.CompletionReduction

open SignedEnvelope RankedDemand.Examples Spine

abbrev State (H K : ℕ) := Box ![K, H, K]

def system (H K : ℕ) (eager : Bool) : LTS (State H K) (Fin 3) :=
  Spine.FairClosure.strict (unit (imported H K eager))

variable {H K : ℕ}

def worker (s : State H K) (hx : s.1 0 < s.1 2) : State H K :=
  raise s 0 (hx.trans_le (s.2 2))

def driver (s : State H K) (hy : s.1 1 < H) : State H K := raise s 1 hy

theorem enabled_worker (eager : Bool) (s : State H K) :
    Enabled (imported H K eager) s 0 ↔
      s.1 0 < s.1 2 ∧ (eager = true ∨ s.1 1 = 0 ∨ s.1 1 = H) := by
  simp only [Enabled, imported, Matrix.cons_val_zero]
  split_ifs <;> simp_all

theorem enabled_driver (eager : Bool) (s : State H K) :
    Enabled (imported H K eager) s 1 ↔ s.1 1 < H := by
  simp [Enabled, imported]

theorem step_worker_iff (eager : Bool) (s t : State H K) :
    (system H K eager).step s 0 t ↔
      ∃ hx : s.1 0 < s.1 2, (eager = true ∨ s.1 1 = 0 ∨ s.1 1 = H) ∧
        worker s hx = t := by
  change (unit _ 0 s ≠ s ∧ unit _ 0 s = t) ↔ _
  rw [unit_ne_iff, enabled_worker]
  constructor
  · rintro ⟨⟨hx, hg⟩, ht⟩
    exact ⟨hx, hg, (unit_of_enabled ((enabled_worker eager s).mpr ⟨hx, hg⟩)).symm.trans ht⟩
  · rintro ⟨hx, hg, rfl⟩
    exact ⟨⟨hx, hg⟩, unit_of_enabled ((enabled_worker eager s).mpr ⟨hx, hg⟩)⟩

theorem step_driver_iff (eager : Bool) (s t : State H K) :
    (system H K eager).step s 1 t ↔ ∃ hy : s.1 1 < H, driver s hy = t := by
  change (unit _ 1 s ≠ s ∧ unit _ 1 s = t) ↔ _
  rw [unit_ne_iff, enabled_driver]
  constructor
  · rintro ⟨hy, ht⟩
    exact ⟨hy, (unit_of_enabled ((enabled_driver eager s).mpr hy)).symm.trans ht⟩
  · rintro ⟨hy, rfl⟩
    exact ⟨hy, unit_of_enabled ((enabled_driver eager s).mpr hy)⟩

theorem no_parameter_step (eager : Bool) (s t : State H K) :
    ¬(system H K eager).step s 2 t := by
  rintro ⟨h, _⟩
  have he := (unit_ne_iff _ _ _).mp h
  simp [Enabled, imported] at he

theorem terminal_iff (eager : Bool) (s : State H K) :
    (system H K eager).Terminal s ↔ s.1 1 = H ∧ s.1 2 ≤ s.1 0 := by
  constructor
  · intro ht
    have hy : s.1 1 = H := by
      have hs : s.1 1 ≤ H := s.2 1
      by_contra hn
      have hlt : s.1 1 < H := by omega
      exact ht 1 (driver s hlt) ((step_driver_iff eager s _).mpr ⟨hlt, rfl⟩)
    refine ⟨hy, ?_⟩
    by_contra hn
    have hx : s.1 0 < s.1 2 := by omega
    exact ht 0 (worker s hx) ((step_worker_iff eager s _).mpr ⟨hx, Or.inr (Or.inr hy), rfl⟩)
  · rintro ⟨hy, hx⟩ i t hstep
    fin_cases i
    · obtain ⟨h, _, _⟩ := (step_worker_iff eager s t).mp hstep
      omega
    · obtain ⟨h, _⟩ := (step_driver_iff eager s t).mp hstep
      omega
    · exact no_parameter_step eager s t hstep

def early (q : ℕ) (s : State H K) (i : Fin 3) (_t : State H K) : ℕ :=
  if i = 0 ∧ s.1 1 = 0 then q + 1 else q

def observed (H K : ℕ) (eager : Bool) : LTS (State H K × ℕ) (Fin 3) :=
  (system H K eager).withMonitor early

def keep (s : State H K × ℕ) (i : Fin 3) : Prop :=
  s.1.1 1 = 0 ∨ s.1.1 1 = H ∨ i = 1

def driver_persistent (s : State H K × ℕ) (hzero : s.1.1 1 ≠ 0)
    (htop : s.1.1 1 < H) : PersistentChoice (observed H K true) s 1 where
  region := {t | t.1.1 1 = s.1.1 1 ∧ t.2 = s.2}
  contains_entry := ⟨rfl, rfl⟩
  closed := by
    rintro ⟨t, q⟩ ⟨hy, hq⟩ b ⟨u, r⟩ hb ⟨hstep, hr⟩
    fin_cases b
    · obtain ⟨hx, _, rfl⟩ := (step_worker_iff true t u).mp hstep
      have hn : t.1 1 ≠ 0 := fun h => hzero (hy.symm.trans h)
      have hr' : r = q := by simpa [early, hn] using hr
      exact ⟨by simpa [worker] using hy, hr'.trans hq⟩
    · exact False.elim (hb rfl)
    · exact False.elim (no_parameter_step true t u hstep)
  enabled := by
    rintro ⟨t, q⟩ ⟨hy, _⟩
    have ht : t.1 1 < H := hy ▸ htop
    exact ⟨(driver t ht, q), (step_driver_iff true t _).mpr ⟨ht, rfl⟩, by simp [early]⟩
  commute := by
    rintro ⟨t, q⟩ ⟨hy, _⟩ b ⟨u, r⟩ ⟨v, z⟩ hb ⟨htu, hr⟩ ⟨huv, hz⟩
    fin_cases b
    · obtain ⟨hx, _, rfl⟩ := (step_worker_iff true t u).mp htu
      obtain ⟨hu, rfl⟩ := (step_driver_iff true (worker t hx) v).mp huv
      have ht : t.1 1 < H := hy ▸ htop
      have hx' : (driver t ht).1 0 < (driver t ht).1 2 := by simpa [driver] using hx
      have hjoin : worker (driver t ht) hx' = driver (worker t hx) hu := by
        apply Subtype.ext
        funext i
        fin_cases i <;> simp [worker, driver]
      have hn : t.1 1 ≠ 0 := fun h => hzero (hy.symm.trans h)
      have hr' : r = q := by simpa [early, hn] using hr
      have hz' : z = q := by simpa [early, hr'] using hz
      refine ⟨(driver t ht, q), ⟨(step_driver_iff true t _).mpr ⟨ht, rfl⟩, by simp [early]⟩,
        (step_worker_iff true _ _).mpr ⟨hx', Or.inl rfl, hjoin⟩, ?_⟩
      simpa [early, driver] using hz'
    · exact False.elim (hb rfl)
    · exact False.elim (no_parameter_step true t u htu)

theorem pruning : Pruning (observed H K true) keep where
  choice := by
    intro s
    by_cases hzero : s.1.1 1 = 0
    · exact Or.inl (fun _ _ _ => Or.inl hzero)
    by_cases htop : s.1.1 1 = H
    · exact Or.inl (fun _ _ _ => Or.inr (Or.inl htop))
    have hbound : s.1.1 1 ≤ H := s.1.2 1
    exact Or.inr ⟨1, Or.inr (Or.inr rfl), ⟨driver_persistent s hzero (lt_of_le_of_ne hbound htop)⟩⟩

theorem pruned_eq_inhibited : (observed H K true).prune keep = observed H K false := by
  change LTS.mk _ = LTS.mk _
  congr 1
  funext s i t
  apply propext
  change (((system H K true).step s.1 i t.1 ∧ t.2 = early s.2 s.1 i t.1) ∧ keep s i) ↔
    ((system H K false).step s.1 i t.1 ∧ t.2 = early s.2 s.1 i t.1)
  fin_cases i
  · simp [step_worker_iff, keep]
    aesop
  · simp [step_driver_iff, keep]
  · simp [no_parameter_step]

def remaining (s : State H K × ℕ) : ℕ := K - s.1.1 0 + (H - s.1.1 1)

theorem remaining_decreases (s t : State H K × ℕ) (i : Fin 3)
    (h : (observed H K true).step s i t) : remaining t < remaining s := by
  rcases s with ⟨s, q⟩
  rcases t with ⟨t, r⟩
  fin_cases i
  · obtain ⟨hx, _, rfl⟩ := (step_worker_iff true s t).mp h.1
    have hp : s.1 2 ≤ K := s.2 2
    simp [remaining, worker]
    omega
  · obtain ⟨hy, rfl⟩ := (step_driver_iff true s t).mp h.1
    simp [remaining, driver]
    omega
  · exact False.elim (no_parameter_step true s t h.1)

/-- Arbitrary readouts of terminal state and early count retain the frozen binding. -/
theorem early_outcomes_eq {O : Type*} (readout : State H K × ℕ → O) (s : State H K × ℕ) :
    (observed H K false).outcomes readout s = (observed H K true).outcomes readout s := by
  rw [← pruned_eq_inhibited]
  exact pruning.outcomes_eq remaining (fun s i t => remaining_decreases s t i) readout s

/-- The corridor exit retains the worker and frozen input exactly. -/
def repaired (s : State H K) : State H K :=
  ⟨![s.1 0, H, s.1 2], by intro i; fin_cases i <;> simp; exact s.2 0; exact s.2 2⟩

theorem repaired_at_top (s : State H K) (ht : s.1 1 = H) : repaired s = s := by
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [repaired, ht]

theorem repaired_driver (s : State H K) (hy : s.1 1 < H) :
    repaired (driver s hy) = repaired s := by
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [repaired, driver]

/-- Binary corridor counts denote actual unit steps, without changing execution budgets. -/
theorem driver_path (eager : Bool) (s : State H K) (q : ℕ) :
    (observed H K eager).Path (List.replicate (H - s.1 1) 1) (s, q) (repaired s, q) := by
  have go : ∀ n s, H - s.1 1 = n →
      (observed H K eager).Path (List.replicate n 1) (s, q) (repaired s, q) := by
    intro n
    induction n with
    | zero =>
      intro s hn
      have hs : s.1 1 ≤ H := s.2 1
      rw [repaired_at_top s (by omega)]
      exact LTS.Path.nil _
    | succ n ih =>
      intro s hn
      have hy : s.1 1 < H := by omega
      have hcount : H - (driver s hy).1 1 = n := by simp [driver]; omega
      have tail := ih (driver s hy) hcount
      rw [repaired_driver] at tail
      exact LTS.Path.cons ⟨(step_driver_iff eager s _).mpr ⟨hy, rfl⟩, by simp [early]⟩ tail
  exact go _ s rfl

theorem interior_forced (s : State H K) (q : ℕ) (hz : s.1 1 ≠ 0)
    (hy : s.1 1 < H) {i : Fin 3} {t : State H K × ℕ}
    (hstep : (observed H K false).step (s, q) i t) :
    i = 1 ∧ t = (driver s hy, q) := by
  rcases t with ⟨t, r⟩
  rcases hstep with ⟨hstep, hr⟩
  fin_cases i
  · obtain ⟨_, hg, _⟩ := (step_worker_iff false s t).mp hstep
    simp [hz, Nat.ne_of_lt hy] at hg
  · obtain ⟨ht, rfl⟩ := (step_driver_iff false s t).mp hstep
    exact ⟨rfl, Prod.ext rfl (by simpa [early] using hr)⟩
  · exact False.elim (no_parameter_step false s t hstep)

/-- At the exit, outcomes still include any worker action restored by repair. -/
theorem corridor_outcomes_eq {O : Type*} (readout : State H K × ℕ → O)
    (s : State H K) (q : ℕ) (hz : s.1 1 ≠ 0) :
    (observed H K false).outcomes readout (s, q) =
      (observed H K false).outcomes readout (repaired s, q) := by
  have go : ∀ n s, H - s.1 1 = n → s.1 1 ≠ 0 →
      (observed H K false).outcomes readout (s, q) =
        (observed H K false).outcomes readout (repaired s, q) := by
    intro n
    induction n with
    | zero =>
      intro s hn _
      have hs : s.1 1 ≤ H := s.2 1
      rw [repaired_at_top s (by omega)]
    | succ n ih =>
      intro s hn hz
      have hy : s.1 1 < H := by omega
      have hstep : (observed H K false).step (s, q) 1 (driver s hy, q) :=
        ⟨(step_driver_iff false s _).mpr ⟨hy, rfl⟩, by simp [early]⟩
      rw [LTS.outcomes_eq_of_forced_step hstep
        (fun i t h => (interior_forced s q hz hy h).2) readout]
      have hcount : H - (driver s hy).1 1 = n := by simp [driver]; omega
      simpa only [repaired_driver] using ih (driver s hy) hcount (by simp [driver])
  exact go _ s rfl hz

end MinervaOrder.CompletionReduction

/-- info: 'MinervaOrder.CompletionReduction.enabled_worker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CompletionReduction.enabled_worker

/-- info: 'MinervaOrder.CompletionReduction.enabled_driver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CompletionReduction.enabled_driver

/-- info: 'MinervaOrder.CompletionReduction.step_worker_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CompletionReduction.step_worker_iff

/-- info: 'MinervaOrder.CompletionReduction.step_driver_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CompletionReduction.step_driver_iff

/-- info: 'MinervaOrder.CompletionReduction.no_parameter_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CompletionReduction.no_parameter_step

/-- info: 'MinervaOrder.CompletionReduction.terminal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CompletionReduction.terminal_iff

/-- info: 'MinervaOrder.CompletionReduction.pruning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CompletionReduction.pruning

/-- info: 'MinervaOrder.CompletionReduction.pruned_eq_inhibited' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CompletionReduction.pruned_eq_inhibited

/-- info: 'MinervaOrder.CompletionReduction.remaining_decreases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CompletionReduction.remaining_decreases

/-- info: 'MinervaOrder.CompletionReduction.early_outcomes_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CompletionReduction.early_outcomes_eq

/-- info: 'MinervaOrder.CompletionReduction.repaired_at_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CompletionReduction.repaired_at_top

/-- info: 'MinervaOrder.CompletionReduction.repaired_driver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CompletionReduction.repaired_driver

/-- info: 'MinervaOrder.CompletionReduction.driver_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CompletionReduction.driver_path

/-- info: 'MinervaOrder.CompletionReduction.interior_forced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CompletionReduction.interior_forced

/-- info: 'MinervaOrder.CompletionReduction.corridor_outcomes_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CompletionReduction.corridor_outcomes_eq
