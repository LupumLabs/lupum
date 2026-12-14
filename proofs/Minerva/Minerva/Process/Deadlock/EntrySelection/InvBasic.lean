import Minerva.Process.Deadlock.EntrySelection.Local
import Minerva.Process.Deadlock.EntrySelection.Cells

/-!
# Entry selection: the invariant at the origin, along steps and at the target

## What the module owns

* `wf_step`, `legal_step`: a step keeps the counters well formed and the three cells open.
* `inv_origin`: the origin satisfies the invariant.
* `tok_of_fam_target`, `tok_of_fam_horizon`: the target, and the aligned state of the last band
  at the horizon, lie in a family only when the token has arrived.
* `target_dead`: the target is unfinished and stuck in the shifted machine.
* `go02` .. `go20`: a thread whose turn has come and whose changed cell is open can step.

## Proof

Linear arithmetic on the counters; all but `target_dead` hold for either value of the flag `sh`.
At the target and at the aligned state every family but `lane` puts a counter away from the
horizon; in `lane` the lead of plane 02 fixes the band at `n - 1`, and the count of passed slots
at the horizon is all of them. The target is stuck because each of its three enabled-looking
steps meets a gap: plane 02 has no cell at lead `span + 2`, the shifted last band of plane 01
none at lead `span`, plane 12 none at lead `-1` near the horizon.
-/

namespace Minerva.Process.Deadlock.EntrySelection

variable (n : ℕ) (es : List (ℕ × ℕ)) {sh : Bool}

/-- A step keeps the counters well formed. -/
theorem wf_step {s t : Cfg} (hw : Wf n es s) (hst : MStep n es sh s t) : Wf n es t := by
  unfold Wf at hw ⊢
  cases hst <;> dsimp only <;> omega

/-- A step keeps the three cells open. -/
theorem legal_step {s t : Cfg} (hl : Legal n es sh s) (hst : MStep n es sh s t) :
    Legal n es sh t := by
  obtain ⟨h01, h12, h02⟩ := hl
  cases hst with
  | t02 _ _ h => exact ⟨h01, h12, h⟩
  | t01 _ h => exact ⟨h, h12, h02⟩
  | t10 _ _ h => exact ⟨h, h12, h02⟩
  | t12 _ h => exact ⟨h01, h, h02⟩
  | t21 _ _ h => exact ⟨h01, h, h02⟩
  | t20 _ h => exact ⟨h01, h12, h⟩

/-- The origin satisfies the invariant. -/
theorem inv_origin : Inv n es sh origin := by
  have := horizon_ge n es
  have := span_nonneg n
  refine ⟨?_, ⟨Or.inl le_rfl, Or.inl le_rfl, Or.inl le_rfl⟩, Or.inl (Or.inl le_rfl)⟩
  unfold Wf origin
  rw [R0_eq, R1_eq, R2_eq]
  dsimp only
  omega

/-- On the last band at the horizon (threads 1 and 2 there, thread 0 aligned with a lead of
`span` or `span + 1`), a state lies in a family only when the token has arrived. -/
private theorem tok_of_fam_last (hn : 2 ≤ n) (hs : Sorted n es) {s : Cfg} (hf : Fam n es sh s)
    (h0 : s.x01 = s.x02) (h12 : s.x12 = horizon n es) (h21 : s.x21 = horizon n es)
    (h20 : s.x20 = horizon n es)
    (hd : s.x02 = horizon n es + span n ∨ s.x02 = horizon n es + span n + 1) :
    Tok es es.length (n - 1) := by
  have hH := horizon_ge n es
  have hM := span_eq n (by omega)
  have hle : ∀ k, k < es.length → Y n k + period n + 4 ≤ horizon n es :=
    fun k hk => Y_le_horizon n es hk
  have hZ : ∀ k, k < es.length → Z n es k ≤ Y n k + span n + 1 :=
    fun k hk => (Z_bounds n es hs hk).2
  rw [period_eq] at hle
  unfold Fam at hf
  rcases hf with h | h | h | h | h | h | h
  · unfold FamDeg at h
    rw [R0_eq, R1_eq, R2_eq] at h
    omega
  · unfold FamStart at h
    omega
  · obtain ⟨w, hw, _, _, h02, j, hj, hp, ht⟩ := h
    unfold Near at h02
    rw [g_eq] at h02
    have hw1 : w = n - 1 := by omega
    subst hw1
    rcases Nat.lt_or_eq_of_le hj with hlt | rfl
    · have h1 := hp.2 j hlt le_rfl
      have h2 := hle j hlt
      have h3 := hZ j hlt
      omega
    · exact ht
  · obtain ⟨k, hk, w, _, _, _, _, h⟩ := h
    have h2 := hle k hk
    omega
  · obtain ⟨k, hk, _, h, _⟩ := h
    have h2 := hle k hk
    omega
  · obtain ⟨k, hk, _, h, _⟩ := h
    have h2 := hle k hk
    have h3 := hZ k hk
    omega
  · obtain ⟨k, hk, w, _, _, _, _, _, _, h⟩ := h
    have h2 := hle k hk
    have h3 := hZ k hk
    omega

/-- The target lies in a family only when the token has arrived. -/
theorem tok_of_fam_target (hn : 2 ≤ n) (hs : Sorted n es) (hf : Fam n es sh (target n es)) :
    Tok es es.length (n - 1) :=
  tok_of_fam_last n es hn hs hf rfl rfl rfl rfl (Or.inr rfl)

/-- The aligned state of the last band at the horizon lies in a family only when the token has
arrived. -/
theorem tok_of_fam_horizon (hn : 2 ≤ n) (hs : Sorted n es)
    (hf : Fam n es sh ⟨horizon n es + span n, horizon n es + span n, horizon n es, horizon n es,
      horizon n es, horizon n es⟩) :
    Tok es es.length (n - 1) :=
  tok_of_fam_last n es hn hs hf rfl rfl rfl rfl (Or.inl rfl)

/-! ## The target is stuck -/

section Stuck

/- Keep the slot arithmetic opaque, so that `omega` does not unfold it when it compares atoms. -/
attribute [local irreducible] g span period horizon Y Z R0 R1 R2

/-- Thread 0 at the target: plane 02 has no cell at offset `span + 2`. -/
private theorem not_open02_target (hs : Sorted n es) :
    ¬Open02 n es (horizon n es + span n + 1 + 1) (horizon n es) := by
  have hH := horizon_eq n es
  have hm := Y_ge n es.length
  have hsp := span_nonneg n
  have hp := period_eq n
  have hs1 := span_def n
  have r0 := R0_eq n es
  have r2 := R2_eq n es
  intro h3
  unfold Open02 Cell02 Band02 Row02 Fun02 Detour02 Ladder02 g at h3
  rcases h3 with h | h | h | h | ⟨w, hw, -, hoff, -⟩ | ⟨k, hk1, hc, -⟩ | ⟨-, -, h⟩ |
      ⟨k, hk1, w, -, -, ⟨hc, -⟩ | ⟨-, -, hc⟩⟩ | ⟨k, hk1, w, -, -, -, -, -, hc⟩
  all_goals (try (have := Y_le_horizon n es hk1; have := (Z_bounds n es hs hk1).2)); omega

/-- Thread 1 at the target: the shifted last band has no cell at offset `span`. -/
private theorem not_open01_target (hs : Sorted n es) :
    ¬Open01 n es true (horizon n es + span n + 1) (horizon n es + 1) := by
  have hH := horizon_eq n es
  have hm := Y_ge n es.length
  have hsp := span_nonneg n
  have hp := period_eq n
  have hs1 := span_def n
  have r0 := R0_eq n es
  have r1 := R1_eq n es
  intro h3
  unfold Open01 Cell01 Band01 Shifted Row01 Fun01 Bump01 g at h3
  simp only [true_and] at h3
  rcases h3 with h | h | h | h | ⟨w, hw, -, ⟨hns, hoff⟩ | ⟨⟨hwn, -⟩, hoff⟩⟩ |
      ⟨k, hk1, hb, -⟩ | ⟨-, -, h⟩ | ⟨k, hk1, w, -, -, -, -, hb⟩
  all_goals (try (have := Y_le_horizon n es hk1; have := (Z_bounds n es hs hk1).2)); omega

/-- Thread 2 at the target: plane 12 has no cell at offset `-1` near the horizon. -/
private theorem not_open12_target (hs : Sorted n es) :
    ¬Open12 n es (horizon n es) (horizon n es + 1) := by
  have hH := horizon_eq n es
  have hm := Y_ge n es.length
  have hsp := span_nonneg n
  have hp := period_eq n
  have r1 := R1_eq n es
  have r2 := R2_eq n es
  intro h3
  unfold Open12 Cell12 Band12 Row12 Col12 Fun12 Lag12 at h3
  rcases h3 with h | h | h | h | h | ⟨k, hk1, hb, -⟩ | ⟨k, hk1, hc, -⟩ | ⟨-, -, h⟩ |
      ⟨k, hk1, -, -, h, -⟩
  all_goals (try (have := Y_le_horizon n es hk1; have := (Z_bounds n es hs hk1).2)); omega

end Stuck

/-- The target is unfinished and stuck. -/
theorem target_dead (hs : Sorted n es) : MDead n es true (target n es) := by
  have e02 : (target n es).x02 = horizon n es + span n + 1 := rfl
  have e01 : (target n es).x01 = horizon n es + span n + 1 := rfl
  have e10 : (target n es).x10 = horizon n es := rfl
  have e12 : (target n es).x12 = horizon n es := rfl
  have e21 : (target n es).x21 = horizon n es := rfl
  have e20 : (target n es).x20 = horizon n es := rfl
  refine ⟨fun h => ?_, fun t ht => ?_⟩
  · have h1 := congrArg Cfg.x10 h
    have h2 : (fin n es).x10 = horizon n es + 9 := rfl
    omega
  cases ht with
  | t02 _ _ h3 => exact not_open02_target n es hs h3
  | t01 h1 => omega
  | t10 _ _ h3 => exact not_open01_target n es hs h3
  | t12 h1 => omega
  | t21 _ _ h3 => exact not_open12_target n es hs h3
  | t20 h1 => omega

/-! ## Enabled steps -/

section Go

variable {n es} {x02 x01 x10 x12 x21 x20 : ℤ}

theorem go02 (h1 : x02 = x01) (h2 : x01 < R0 n es) (h3 : Open02 n es (x02 + 1) x20) :
    ∃ t, MStep n es sh ⟨x02, x01, x10, x12, x21, x20⟩ t :=
  ⟨_, MStep.t02 _ h1 h2 h3⟩

theorem go01 (h1 : x02 = x01 + 1) (h2 : Open01 n es sh (x01 + 1) x10) :
    ∃ t, MStep n es sh ⟨x02, x01, x10, x12, x21, x20⟩ t :=
  ⟨_, MStep.t01 _ h1 h2⟩

theorem go10 (h1 : x10 = x12) (h2 : x12 < R1 n es) (h3 : Open01 n es sh x01 (x10 + 1)) :
    ∃ t, MStep n es sh ⟨x02, x01, x10, x12, x21, x20⟩ t :=
  ⟨_, MStep.t10 _ h1 h2 h3⟩

theorem go12 (h1 : x10 = x12 + 1) (h2 : Open12 n es (x12 + 1) x21) :
    ∃ t, MStep n es sh ⟨x02, x01, x10, x12, x21, x20⟩ t :=
  ⟨_, MStep.t12 _ h1 h2⟩

theorem go21 (h1 : x21 = x20) (h2 : x20 < R2 n es) (h3 : Open12 n es x12 (x21 + 1)) :
    ∃ t, MStep n es sh ⟨x02, x01, x10, x12, x21, x20⟩ t :=
  ⟨_, MStep.t21 _ h1 h2 h3⟩

theorem go20 (h1 : x21 = x20 + 1) (h2 : Open02 n es x02 (x20 + 1)) :
    ∃ t, MStep n es sh ⟨x02, x01, x10, x12, x21, x20⟩ t :=
  ⟨_, MStep.t20 _ h1 h2⟩

end Go

end Minerva.Process.Deadlock.EntrySelection

/-- info: 'Minerva.Process.Deadlock.EntrySelection.wf_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.wf_step

/-- info: 'Minerva.Process.Deadlock.EntrySelection.legal_step' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.legal_step

/-- info: 'Minerva.Process.Deadlock.EntrySelection.inv_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.inv_origin

/-- info: 'Minerva.Process.Deadlock.EntrySelection.tok_of_fam_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.tok_of_fam_target

/-- info: 'Minerva.Process.Deadlock.EntrySelection.tok_of_fam_horizon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.tok_of_fam_horizon

/-- info: 'Minerva.Process.Deadlock.EntrySelection.target_dead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.target_dead

/-- info: 'Minerva.Process.Deadlock.EntrySelection.go02' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.go02

/-- info: 'Minerva.Process.Deadlock.EntrySelection.go01' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.go01

/-- info: 'Minerva.Process.Deadlock.EntrySelection.go10' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.go10

/-- info: 'Minerva.Process.Deadlock.EntrySelection.go12' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.go12

/-- info: 'Minerva.Process.Deadlock.EntrySelection.go21' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.go21

/-- info: 'Minerva.Process.Deadlock.EntrySelection.go20' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.go20
