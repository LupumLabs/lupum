import LoupCampaign.Funs

/-! # Formally Verified Anti-Spiral Campaign Governance Invariants

Proved directly over the Charon/Aeneas-extracted Rust functions in
`LoupCampaign.Funs` (`engine/loup/src/campaign.rs`). Complete proofs,
standard axioms only.
-/

open Aeneas Aeneas.Std Result
open loup.campaign

namespace LoupCampaign.Proofs

set_option autoImplicit false

/-! ## Scalar arithmetic helpers -/

private theorem uscalar_sat_add_val {ty : UScalarTy} (a b : UScalar ty) :
    (UScalar.saturating_add a b).val = min (UScalar.max ty) (a.val + b.val) := by
  simp only [UScalar.saturating_add, UScalar.val, BitVec.toNat_ofNat]
  have hlt : min (UScalar.max ty) (a.val + b.val) < 2 ^ ty.numBits := by
    have hmax : UScalar.max ty < 2 ^ ty.numBits := by
      simp [UScalar.max]
    exact lt_of_le_of_lt (Nat.min_le_left _ _) hmax
  exact Nat.mod_eq_of_lt hlt

private theorem u32_sat_add_ge (a b : Std.U32) :
    a.val ≤ (core.num.U32.saturating_add a b).val := by
  change a.val ≤ (UScalar.saturating_add a b).val
  rw [uscalar_sat_add_val]
  have ha : a.val ≤ UScalar.max UScalarTy.U32 := by scalar_tac
  omega

private theorem u64_sat_add_ge (a b : Std.U64) :
    a.val ≤ (core.num.U64.saturating_add a b).val := by
  change a.val ≤ (UScalar.saturating_add a b).val
  rw [uscalar_sat_add_val]
  have ha : a.val ≤ UScalar.max UScalarTy.U64 := by scalar_tac
  omega

private theorem u32_sat_add_le_sum (a b : Std.U32) :
    (core.num.U32.saturating_add a b).val ≤ a.val + b.val := by
  change (UScalar.saturating_add a b).val ≤ a.val + b.val
  rw [uscalar_sat_add_val]
  exact Nat.min_le_right _ _

private theorem u64_sat_add_le_sum (a b : Std.U64) :
    (core.num.U64.saturating_add a b).val ≤ a.val + b.val := by
  change (UScalar.saturating_add a b).val ≤ a.val + b.val
  rw [uscalar_sat_add_val]
  exact Nat.min_le_right _ _

private theorem u32_sat_add_eq_sum_of_le (a b : Std.U32)
    (h : a.val + b.val ≤ UScalar.max UScalarTy.U32) :
    (core.num.U32.saturating_add a b).val = a.val + b.val := by
  change (UScalar.saturating_add a b).val = a.val + b.val
  rw [uscalar_sat_add_val]
  exact Nat.min_eq_right h

private theorem u32_sub_ok {x y : Std.U32} (h : y.val ≤ x.val) :
    ∃ d : Std.U32, x - y = ok d ∧ d.val = x.val - y.val := by
  have hs := U32.sub_spec h
  rcases hres : (x - y) with d | e | _ <;> simp [hres] at hs
  exact ⟨d, rfl, hs.1⟩

private theorem u64_sub_ok {x y : Std.U64} (h : y.val ≤ x.val) :
    ∃ d : Std.U64, x - y = ok d ∧ d.val = x.val - y.val := by
  have hs := U64.sub_spec h
  rcases hres : (x - y) with d | e | _ <;> simp [hres] at hs
  exact ⟨d, rfl, hs.1⟩

/-! ## Helper on `post_turn_check` -/

/-- `post_turn_check` never transitions a non-`Formalize` phase into `Formalize`,
    and never clears an existing escalation latch. -/
private theorem post_turn_check_preserves_lock_and_latch
    (limits : CampaignLimits) (phase : CampaignPhase) (latch : Option EscalationKind)
    (np : Std.U32) (nu : Std.U64) (nst : Std.U32) (nsl : Std.U64) :
    ∃ p' l' r',
      post_turn_check limits phase latch np nu nst nsl = ok (p', l', r') ∧
      (phase ≠ CampaignPhase.Formalize → p' ≠ CampaignPhase.Formalize) ∧
      (latch.isSome → l'.isSome) := by
  unfold post_turn_check
  split_ifs
  · cases latch <;> cases phase <;> simp
  · cases latch <;> cases phase <;> simp
  · cases latch <;> cases phase <;> simp
  · cases latch <;> cases phase <;> simp
  · exact ⟨phase, latch, none, rfl, fun h => h, fun h => h⟩

/-! ## Invariant 1: Lean-lock and sticky escalation enforcement -/

/-- Whenever `state.phase ≠ Formalize`, `step_authorize_write` always returns
    `Err (WritesLocked state.phase)`. -/
theorem no_write_while_lean_locked
    (limits : CampaignLimits) (state : CampaignState)
    (reqEntries : Std.U32) (reqLoc : Std.U64)
    (hLock : state.phase ≠ CampaignPhase.Formalize) :
    step_authorize_write limits state reqEntries reqLoc =
      ok (core.result.Result.Err (CampaignRefusal.WritesLocked state.phase)) := by
  unfold step_authorize_write
  cases h : state.phase with
  | Triage => rfl
  | PaperRedTeam r => rfl
  | Formalize => exact absurd h hLock
  | Escalated k => rfl
  | Retired => rfl

/-- Whenever `state.escalation_latch = some kind`, `step_authorize_write` refuses every write. -/
theorem sticky_escalation_blocks_write
    (limits : CampaignLimits) (state : CampaignState)
    (reqEntries : Std.U32) (reqLoc : Std.U64)
    (kind : EscalationKind) (hLatch : state.escalation_latch = some kind) :
    ∃ ref, step_authorize_write limits state reqEntries reqLoc =
      ok (core.result.Result.Err ref) := by
  unfold step_authorize_write
  cases state.phase with
  | Triage => exact ⟨_, rfl⟩
  | PaperRedTeam r => exact ⟨_, rfl⟩
  | Formalize =>
    rw [hLatch]
    exact ⟨CampaignRefusal.EscalationRequired kind, rfl⟩
  | Escalated k => exact ⟨_, rfl⟩
  | Retired => exact ⟨_, rfl⟩

/-! ## Invariant 2: Role separation / no self-licensing -/

/-- `step_record_red_team` unconditionally rejects `GovernanceRole.Producer`. -/
theorem producer_cannot_red_team
    (limits : CampaignLimits) (state : CampaignState)
    (passed : Bool) (mask : Std.U64) :
    step_record_red_team limits state GovernanceRole.Producer passed mask =
      ok (core.result.Result.Err
        (CampaignRefusal.UnauthorizedRole GovernanceRole.Adjudicator GovernanceRole.Producer)) := by
  rfl

/-- `step_record_red_team` unconditionally rejects `GovernanceRole.Owner` as well
    (strict adjudicator-only separation of duties). -/
theorem owner_cannot_red_team
    (limits : CampaignLimits) (state : CampaignState)
    (passed : Bool) (mask : Std.U64) :
    step_record_red_team limits state GovernanceRole.Owner passed mask =
      ok (core.result.Result.Err
        (CampaignRefusal.UnauthorizedRole GovernanceRole.Adjudicator GovernanceRole.Owner)) := by
  rfl

/-- `step_record_adjudicator_review` unconditionally rejects `GovernanceRole.Producer`. -/
theorem producer_cannot_clear_review_debt
    (state : CampaignState) (entries : Std.U32) (loc : Std.U64) :
    step_record_adjudicator_review state GovernanceRole.Producer entries loc =
      ok (core.result.Result.Err
        (CampaignRefusal.UnauthorizedRole GovernanceRole.Adjudicator GovernanceRole.Producer)) := by
  rfl

/-- `step_record_adjudicator_review` unconditionally rejects `GovernanceRole.Owner` as well
    (strict adjudicator-only separation of duties). -/
theorem owner_cannot_clear_review_debt
    (state : CampaignState) (entries : Std.U32) (loc : Std.U64) :
    step_record_adjudicator_review state GovernanceRole.Owner entries loc =
      ok (core.result.Result.Err
        (CampaignRefusal.UnauthorizedRole GovernanceRole.Adjudicator GovernanceRole.Owner)) := by
  rfl

/-- `step_owner_transition` unconditionally rejects `GovernanceRole.Producer`. -/
theorem producer_cannot_owner_transition
    (limits : CampaignLimits) (state : CampaignState) (decision : OwnerDecision) :
    step_owner_transition limits state GovernanceRole.Producer decision =
      ok (core.result.Result.Err
        (CampaignRefusal.UnauthorizedRole GovernanceRole.Owner GovernanceRole.Producer)) := by
  rfl

/-- Recording any producer turn never unlocks `Formalize`, never decreases review debt,
    never clears an existing escalation latch, never grants `red_team_passed`, and never alters
    `discharged_obstructions_mask` or `paper_revisions_used`. -/
theorem producer_turn_cannot_self_license
    (limits : CampaignLimits) (state : CampaignState)
    (cls : ArtifactClass) (newScore : Std.U64)
    (deltaEntries : Std.U32) (deltaLoc : Std.U64) :
    ∃ next ref,
      step_record_producer_turn limits state cls newScore deltaEntries deltaLoc = ok (next, ref) ∧
      (state.phase ≠ CampaignPhase.Formalize → next.phase ≠ CampaignPhase.Formalize) ∧
      state.pending_entries.val ≤ next.pending_entries.val ∧
      state.unreviewed_loc.val ≤ next.unreviewed_loc.val ∧
      (state.escalation_latch.isSome → next.escalation_latch.isSome) ∧
      (next.red_team_passed = true → state.red_team_passed = true) ∧
      next.discharged_obstructions_mask = state.discharged_obstructions_mask ∧
      next.paper_revisions_used = state.paper_revisions_used := by
  unfold step_record_producer_turn sat_add_u32 sat_add_u64 class_can_advance
  cases cls with
  | Equivalence =>
    simp only [bind_tc_ok, Bool.false_eq_true, ↓reduceIte]
    cases hLatch : state.escalation_latch <;> cases hPhase : state.phase <;>
      refine ⟨_, _, rfl, ?_, u32_sat_add_ge _ _, u64_sat_add_ge _ _, ?_, ?_, rfl, rfl⟩ <;>
      simp
  | UnconditionalAdvance =>
    by_cases hgt : newScore > state.headline_score
    · simp only [bind_tc_ok, ↓reduceIte, hgt, decide_true]
      obtain ⟨p', l', r', hpt, hlock, hlatch⟩ :=
        post_turn_check_preserves_lock_and_latch limits state.phase state.escalation_latch
          (core.num.U32.saturating_add state.pending_entries deltaEntries)
          (core.num.U64.saturating_add state.unreviewed_loc deltaLoc)
          0#u32 0#u64
      rw [hpt]
      simp only [bind_tc_ok]
      exact ⟨_, r', rfl, hlock, u32_sat_add_ge _ _, u64_sat_add_ge _ _, hlatch, id, rfl, rfl⟩
    · simp only [bind_tc_ok, ↓reduceIte, hgt, decide_false, Bool.false_eq_true]
      obtain ⟨p', l', r', hpt, hlock, hlatch⟩ :=
        post_turn_check_preserves_lock_and_latch limits state.phase state.escalation_latch
          (core.num.U32.saturating_add state.pending_entries deltaEntries)
          (core.num.U64.saturating_add state.unreviewed_loc deltaLoc)
          (core.num.U32.saturating_add state.stalled_turns 1#u32)
          (core.num.U64.saturating_add state.stalled_loc deltaLoc)
      rw [hpt]
      simp only [bind_tc_ok]
      exact ⟨_, r', rfl, hlock, u32_sat_add_ge _ _, u64_sat_add_ge _ _, hlatch, id, rfl, rfl⟩
  | Refutation | PaperDiagnostic | ConditionalReduction | ExceptionPruning | Scaffolding =>
    simp only [bind_tc_ok, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨p', l', r', hpt, hlock, hlatch⟩ :=
      post_turn_check_preserves_lock_and_latch limits state.phase state.escalation_latch
        (core.num.U32.saturating_add state.pending_entries deltaEntries)
        (core.num.U64.saturating_add state.unreviewed_loc deltaLoc)
        (core.num.U32.saturating_add state.stalled_turns 1#u32)
        (core.num.U64.saturating_add state.stalled_loc deltaLoc)
    rw [hpt]
    simp only [bind_tc_ok]
    exact ⟨_, r', rfl, hlock, u32_sat_add_ge _ _, u64_sat_add_ge _ _, hlatch, id, rfl, rfl⟩

/-! ## Invariant 3: Anti-spiral monotonicity & equivalence latch -/

/-- A producer turn that does not strictly advance the unconditional headline bound:
    either the artifact class is not `UnconditionalAdvance`, or `newScore ≤ curScore`. -/
def isNonAdvancingTurn (cls : ArtifactClass) (curScore newScore : Std.U64) : Prop :=
  cls ≠ ArtifactClass.UnconditionalAdvance ∨ ¬(newScore > curScore)

/-- Any non-advancing turn (including an `UnconditionalAdvance` whose `newScore ≤ headline_score`)
    keeps `headline_score` unchanged, increments `stalled_turns` (saturating at `U32.max`),
    and adds `deltaLoc` to `stalled_loc`. -/
theorem non_advancing_turn_never_resets_stall
    (limits : CampaignLimits) (state : CampaignState)
    (cls : ArtifactClass) (newScore : Std.U64)
    (hNonAdv : isNonAdvancingTurn cls state.headline_score newScore)
    (deltaEntries : Std.U32) (deltaLoc : Std.U64) :
    ∃ next ref,
      step_record_producer_turn limits state cls newScore deltaEntries deltaLoc = ok (next, ref) ∧
      next.headline_score = state.headline_score ∧
      next.stalled_turns = core.num.U32.saturating_add state.stalled_turns 1#u32 ∧
      next.stalled_loc = core.num.U64.saturating_add state.stalled_loc deltaLoc := by
  unfold step_record_producer_turn sat_add_u32 sat_add_u64 class_can_advance
  cases cls with
  | UnconditionalAdvance =>
    have hnotgt : ¬(newScore > state.headline_score) := by
      rcases hNonAdv with hne | hle
      · exact False.elim (hne rfl)
      · exact hle
    simp only [bind_tc_ok, ↓reduceIte, hnotgt, decide_false, Bool.false_eq_true]
    obtain ⟨p', l', r', hpt, _, _⟩ :=
      post_turn_check_preserves_lock_and_latch limits state.phase state.escalation_latch
        (core.num.U32.saturating_add state.pending_entries deltaEntries)
        (core.num.U64.saturating_add state.unreviewed_loc deltaLoc)
        (core.num.U32.saturating_add state.stalled_turns 1#u32)
        (core.num.U64.saturating_add state.stalled_loc deltaLoc)
    rw [hpt]
    simp only [bind_tc_ok]
    exact ⟨_, r', rfl, rfl, rfl, rfl⟩
  | Equivalence =>
    simp only [bind_tc_ok, Bool.false_eq_true, ↓reduceIte]
    cases state.escalation_latch <;> cases state.phase <;> exact ⟨_, _, rfl, rfl, rfl, rfl⟩
  | Refutation | PaperDiagnostic | ConditionalReduction | ExceptionPruning | Scaffolding =>
    simp only [bind_tc_ok, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨p', l', r', hpt, _, _⟩ :=
      post_turn_check_preserves_lock_and_latch limits state.phase state.escalation_latch
        (core.num.U32.saturating_add state.pending_entries deltaEntries)
        (core.num.U64.saturating_add state.unreviewed_loc deltaLoc)
        (core.num.U32.saturating_add state.stalled_turns 1#u32)
        (core.num.U64.saturating_add state.stalled_loc deltaLoc)
    rw [hpt]
    simp only [bind_tc_ok]
    exact ⟨_, r', rfl, rfl, rfl, rfl⟩

/-- Recording an `Equivalence` turn always latches escalation, invalidates `red_team_passed`,
    and exits `Formalize`. -/
theorem equivalence_always_latches_escalation
    (limits : CampaignLimits) (state : CampaignState)
    (newScore : Std.U64) (deltaEntries : Std.U32) (deltaLoc : Std.U64) :
    ∃ next ref,
      step_record_producer_turn limits state ArtifactClass.Equivalence newScore deltaEntries deltaLoc =
        ok (next, ref) ∧
      next.escalation_latch.isSome ∧
      next.phase ≠ CampaignPhase.Formalize ∧
      next.red_team_passed = false := by
  unfold step_record_producer_turn sat_add_u32 sat_add_u64 class_can_advance
  simp only [bind_tc_ok, Bool.false_eq_true, ↓reduceIte]
  cases state.escalation_latch <;> cases state.phase <;>
    exact ⟨_, _, rfl, by simp, by simp, rfl⟩

/-! ## Invariant 4: Bounded debt & bounded consecutive non-advancing turns -/

/-- Exact preconditions and arithmetic inequalities guaranteed whenever
    `step_authorize_write` returns `Ok ()`. -/
theorem authorize_write_ok_bounds
    (limits : CampaignLimits) (state : CampaignState)
    (de : Std.U32) (dl : Std.U64)
    (hAuth : step_authorize_write limits state de dl = ok (core.result.Result.Ok ())) :
    state.phase = CampaignPhase.Formalize ∧
    state.escalation_latch = none ∧
    state.paper_revisions_used.val < limits.max_paper_revisions.val ∧
    state.red_team_passed = true ∧
    (limits.required_obstructions_mask &&& ~~~ state.discharged_obstructions_mask) = 0#u64 ∧
    de.val ≤ limits.max_turn_entries.val ∧
    dl.val ≤ limits.max_turn_loc.val ∧
    state.pending_entries.val + de.val ≤ limits.max_pending_entries.val ∧
    state.unreviewed_loc.val + dl.val ≤ limits.max_unreviewed_loc.val ∧
    state.stalled_turns.val + 1 ≤ limits.max_stalled_turns.val ∧
    state.stalled_loc.val + dl.val ≤ limits.max_stalled_loc.val := by
  unfold step_authorize_write at hAuth
  cases hPhase : state.phase with
  | Triage | PaperRedTeam _ | Escalated _ | Retired =>
    rw [hPhase] at hAuth; simp at hAuth
  | Formalize =>
    rw [hPhase] at hAuth
    cases hLatch : state.escalation_latch with
    | some k => rw [hLatch] at hAuth; simp at hAuth
    | none =>
      rw [hLatch] at hAuth
      by_cases hRev : state.paper_revisions_used >= limits.max_paper_revisions
      · simp [hRev] at hAuth
      rw [if_neg hRev] at hAuth
      cases hRT : state.red_team_passed with
      | false => rw [hRT] at hAuth; simp at hAuth
      | true =>
        rw [hRT] at hAuth
        dsimp only at hAuth
        simp only [↓reduceIte, lift, bind_tc_ok] at hAuth
        by_cases hMiss :
            (limits.required_obstructions_mask &&& ~~~ state.discharged_obstructions_mask) = 0#u64
        · have hbne :
              ((limits.required_obstructions_mask &&& ~~~ state.discharged_obstructions_mask) != 0#u64) = false := by
            simp [bne, hMiss]
          simp only [hbne, Bool.false_eq_true, ↓reduceIte] at hAuth
          by_cases h1 : de > limits.max_turn_entries
          · simp [h1] at hAuth
          rw [if_neg h1] at hAuth
          by_cases h2 : dl > limits.max_turn_loc
          · simp [h2] at hAuth
          rw [if_neg h2] at hAuth
          by_cases h3 : state.pending_entries > limits.max_pending_entries
          · simp [h3] at hAuth
          rw [if_neg h3] at hAuth
          obtain ⟨d1, hd1, hd1v⟩ := u32_sub_ok (by scalar_tac : state.pending_entries.val ≤ limits.max_pending_entries.val)
          rw [hd1, bind_tc_ok] at hAuth
          by_cases h4 : de > d1
          · simp [h4] at hAuth
          rw [if_neg h4] at hAuth
          by_cases h5 : state.unreviewed_loc > limits.max_unreviewed_loc
          · simp [h5] at hAuth
          rw [if_neg h5] at hAuth
          obtain ⟨d2, hd2, hd2v⟩ := u64_sub_ok (by scalar_tac : state.unreviewed_loc.val ≤ limits.max_unreviewed_loc.val)
          rw [hd2, bind_tc_ok] at hAuth
          by_cases h6 : dl > d2
          · simp [h6] at hAuth
          rw [if_neg h6] at hAuth
          by_cases h7 : state.stalled_turns >= limits.max_stalled_turns
          · simp [h7] at hAuth
          rw [if_neg h7] at hAuth
          by_cases h8 : state.stalled_loc > limits.max_stalled_loc
          · simp [h8] at hAuth
          rw [if_neg h8] at hAuth
          obtain ⟨d3, hd3, hd3v⟩ := u64_sub_ok (by scalar_tac : state.stalled_loc.val ≤ limits.max_stalled_loc.val)
          rw [hd3, bind_tc_ok] at hAuth
          by_cases h9 : dl > d3
          · simp [h9] at hAuth
          exact ⟨rfl, rfl, by scalar_tac, rfl, hMiss, by scalar_tac, by scalar_tac,
            by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac⟩
        · have hbne :
              ((limits.required_obstructions_mask &&& ~~~ state.discharged_obstructions_mask) != 0#u64) = true := by
            simp [bne, hMiss]
          simp [hbne] at hAuth

/-- If `step_authorize_write` succeeds for `(deltaEntries, deltaLoc)`, then recording the
    producer turn preserves all four debt and stall ceilings. -/
theorem authorized_write_preserves_debt_and_stall_bounds
    (limits : CampaignLimits) (state : CampaignState)
    (cls : ArtifactClass) (newScore : Std.U64)
    (deltaEntries : Std.U32) (deltaLoc : Std.U64)
    (hAuth : step_authorize_write limits state deltaEntries deltaLoc =
      ok (core.result.Result.Ok ())) :
    ∃ next ref,
      step_record_producer_turn limits state cls newScore deltaEntries deltaLoc = ok (next, ref) ∧
      next.pending_entries.val ≤ limits.max_pending_entries.val ∧
      next.unreviewed_loc.val ≤ limits.max_unreviewed_loc.val ∧
      next.stalled_turns.val ≤ limits.max_stalled_turns.val ∧
      next.stalled_loc.val ≤ limits.max_stalled_loc.val := by
  obtain ⟨_, _, _, _, _, _, _, hp, hu, hst, hsl⟩ := authorize_write_ok_bounds limits state deltaEntries deltaLoc hAuth
  have hp' : (core.num.U32.saturating_add state.pending_entries deltaEntries).val ≤
      limits.max_pending_entries.val :=
    le_trans (u32_sat_add_le_sum _ _) hp
  have hu' : (core.num.U64.saturating_add state.unreviewed_loc deltaLoc).val ≤
      limits.max_unreviewed_loc.val :=
    le_trans (u64_sat_add_le_sum _ _) hu
  have hst' : (core.num.U32.saturating_add state.stalled_turns 1#u32).val ≤
      limits.max_stalled_turns.val :=
    le_trans (u32_sat_add_le_sum _ _) hst
  have hsl' : (core.num.U64.saturating_add state.stalled_loc deltaLoc).val ≤
      limits.max_stalled_loc.val :=
    le_trans (u64_sat_add_le_sum _ _) hsl
  unfold step_record_producer_turn sat_add_u32 sat_add_u64 class_can_advance
  cases cls with
  | Equivalence =>
    simp only [bind_tc_ok, Bool.false_eq_true, ↓reduceIte]
    cases state.escalation_latch <;> cases state.phase <;>
      exact ⟨_, _, rfl, hp', hu', hst', hsl'⟩
  | UnconditionalAdvance =>
    by_cases hgt : newScore > state.headline_score
    · simp only [bind_tc_ok, ↓reduceIte, hgt, decide_true]
      obtain ⟨p', l', r', hpt, _, _⟩ :=
        post_turn_check_preserves_lock_and_latch limits state.phase state.escalation_latch
          (core.num.U32.saturating_add state.pending_entries deltaEntries)
          (core.num.U64.saturating_add state.unreviewed_loc deltaLoc)
          0#u32 0#u64
      rw [hpt]
      simp only [bind_tc_ok]
      exact ⟨_, r', rfl, hp', hu', Nat.zero_le _, Nat.zero_le _⟩
    · simp only [bind_tc_ok, ↓reduceIte, hgt, decide_false, Bool.false_eq_true]
      obtain ⟨p', l', r', hpt, _, _⟩ :=
        post_turn_check_preserves_lock_and_latch limits state.phase state.escalation_latch
          (core.num.U32.saturating_add state.pending_entries deltaEntries)
          (core.num.U64.saturating_add state.unreviewed_loc deltaLoc)
          (core.num.U32.saturating_add state.stalled_turns 1#u32)
          (core.num.U64.saturating_add state.stalled_loc deltaLoc)
      rw [hpt]
      simp only [bind_tc_ok]
      exact ⟨_, r', rfl, hp', hu', hst', hsl'⟩
  | Refutation | PaperDiagnostic | ConditionalReduction | ExceptionPruning | Scaffolding =>
    simp only [bind_tc_ok, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨p', l', r', hpt, _, _⟩ :=
      post_turn_check_preserves_lock_and_latch limits state.phase state.escalation_latch
        (core.num.U32.saturating_add state.pending_entries deltaEntries)
        (core.num.U64.saturating_add state.unreviewed_loc deltaLoc)
        (core.num.U32.saturating_add state.stalled_turns 1#u32)
        (core.num.U64.saturating_add state.stalled_loc deltaLoc)
    rw [hpt]
    simp only [bind_tc_ok]
    exact ⟨_, r', rfl, hp', hu', hst', hsl'⟩

/-- `k` consecutive producer write turns from `s` to `s₂`, each authorized under the same `limits`
    and none advancing the headline (an `UnconditionalAdvance` with `newScore ≤ headline_score`
    counts as non-advancing). No other transition is interleaved. -/
inductive NonAdvancingWriteTrace (limits : CampaignLimits) :
    CampaignState → Nat → CampaignState → Prop
  | nil (s : CampaignState) : NonAdvancingWriteTrace limits s 0 s
  | cons {s s₁ s₂ : CampaignState} {k : Nat}
      (cls : ArtifactClass) (newScore : Std.U64)
      (hNonAdv : isNonAdvancingTurn cls s.headline_score newScore)
      (de : Std.U32) (dl : Std.U64) (ref : Option CampaignRefusal)
      (hAuth : step_authorize_write limits s de dl = ok (core.result.Result.Ok ()))
      (hStep : step_record_producer_turn limits s cls newScore de dl = ok (s₁, ref))
      (hRest : NonAdvancingWriteTrace limits s₁ k s₂) :
      NonAdvancingWriteTrace limits s (k + 1) s₂

/-- Along such a trace `stalled_turns` grows by exactly `k`, and stays within
    `limits.max_stalled_turns` once any turn is taken. -/
theorem non_advancing_write_trace_stalled_turns
    (limits : CampaignLimits) {s₀ sN : CampaignState} {k : Nat}
    (hTrace : NonAdvancingWriteTrace limits s₀ k sN) :
    sN.stalled_turns.val = s₀.stalled_turns.val + k ∧
    (0 < k → sN.stalled_turns.val ≤ limits.max_stalled_turns.val) := by
  induction hTrace with
  | nil s =>
    exact ⟨by omega, fun h => False.elim (Nat.lt_irrefl 0 h)⟩
  | @cons s s₁ s₂ k cls newScore hNonAdv de dl ref hAuth hStep hRest ih =>
    obtain ⟨_, _, _, _, _, _, _, _, _, hst, _⟩ := authorize_write_ok_bounds limits s de dl hAuth
    obtain ⟨next, ref', hStep', _, hNextStall, _⟩ :=
      non_advancing_turn_never_resets_stall limits s cls newScore hNonAdv de dl
    rw [hStep] at hStep'
    have hEq : s₁ = next := by
      injection hStep' with hPair
      exact (Prod.mk.inj hPair).1
    subst hEq
    have hMax : limits.max_stalled_turns.val ≤ UScalar.max UScalarTy.U32 := by scalar_tac
    have hSumLeMax : s.stalled_turns.val + (1#u32).val ≤ UScalar.max UScalarTy.U32 := by
      change s.stalled_turns.val + 1 ≤ UScalar.max UScalarTy.U32
      omega
    have hStepVal : s₁.stalled_turns.val = s.stalled_turns.val + 1 := by
      rw [hNextStall, u32_sat_add_eq_sum_of_le _ _ hSumLeMax]
      rfl
    constructor
    · omega
    · intro _
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · cases hRest
        omega
      · exact ih.2 hk

/-- Multi-turn anti-spiral bound: under fixed `limits`, at most
    `max_stalled_turns - s₀.stalled_turns` consecutive non-advancing producer turns are authorized,
    with no other transition interleaved. -/
theorem bounded_non_advancing_writes_before_halt
    (limits : CampaignLimits) {s₀ sN : CampaignState} {k : Nat}
    (hTrace : NonAdvancingWriteTrace limits s₀ k sN) :
    k ≤ limits.max_stalled_turns.val - s₀.stalled_turns.val := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · omega
  · obtain ⟨hEq, hBound⟩ := non_advancing_write_trace_stalled_turns limits hTrace
    have hLe := hBound hk
    omega

/-! ## Invariant 5: Owner formalization unlock precondition -/

/-- `step_owner_transition ... UnlockFormalize` succeeds only if `role = Owner`,
    `state.escalation_latch = none`, `state.paper_revisions_used < limits.max_paper_revisions`,
    `state.red_team_passed = true`, and
    `(limits.required_obstructions_mask &&& ~~~ state.discharged_obstructions_mask) = 0`. -/
theorem unlock_requires_red_team_and_complete_obstructions
    (limits : CampaignLimits) (state : CampaignState) (role : GovernanceRole)
    (next : CampaignState)
    (hOk : step_owner_transition limits state role OwnerDecision.UnlockFormalize =
      ok (core.result.Result.Ok next)) :
    role = GovernanceRole.Owner ∧
    state.escalation_latch = none ∧
    state.paper_revisions_used.val < limits.max_paper_revisions.val ∧
    state.red_team_passed = true ∧
    (limits.required_obstructions_mask &&& ~~~ state.discharged_obstructions_mask) = 0#u64 ∧
    next.phase = CampaignPhase.Formalize := by
  unfold step_owner_transition at hOk
  cases role with
  | Producer | Adjudicator => simp at hOk
  | Owner =>
    cases hPhase : state.phase with
    | Triage | Formalize | Escalated _ | Retired =>
      rw [hPhase] at hOk; simp [bind_tc_ok] at hOk
    | PaperRedTeam r =>
      rw [hPhase] at hOk
      simp only [bind_tc_ok] at hOk
      cases hLatch : state.escalation_latch with
      | some k => rw [hLatch] at hOk; simp at hOk
      | none =>
        rw [hLatch] at hOk
        by_cases hRev : state.paper_revisions_used >= limits.max_paper_revisions
        · simp [hRev] at hOk
        rw [if_neg hRev] at hOk
        cases hRT : state.red_team_passed with
        | false => rw [hRT] at hOk; simp at hOk
        | true =>
          rw [hRT] at hOk
          dsimp only at hOk
          simp only [↓reduceIte, lift, bind_tc_ok] at hOk
          by_cases hMiss :
              (limits.required_obstructions_mask &&& ~~~ state.discharged_obstructions_mask) = 0#u64
          · simp [hMiss] at hOk
            subst hOk
            exact ⟨rfl, rfl, by scalar_tac, rfl, hMiss, rfl⟩
          · have hbne :
                ((limits.required_obstructions_mask &&& ~~~ state.discharged_obstructions_mask) != 0#u64) = true := by
              simp [bne, hMiss]
            simp [hbne] at hOk

/-- Once `state.paper_revisions_used ≥ limits.max_paper_revisions`, `step_owner_transition`
    refuses `ResumeToPhase` to `PaperRedTeam _` or `Formalize`, for every role. -/
theorem paper_revisions_exhausted_blocks_resume_to_paper_or_formalize
    (limits : CampaignLimits) (state : CampaignState) (role : GovernanceRole)
    (target : CampaignPhase)
    (hTarget : match target with
      | CampaignPhase.PaperRedTeam _ => True
      | CampaignPhase.Formalize => True
      | _ => False)
    (hExh : limits.max_paper_revisions.val ≤ state.paper_revisions_used.val) :
    ∃ ref, step_owner_transition limits state role (OwnerDecision.ResumeToPhase target) =
      ok (core.result.Result.Err ref) := by
  unfold step_owner_transition
  cases role with
  | Producer => exact ⟨_, rfl⟩
  | Adjudicator => exact ⟨_, rfl⟩
  | Owner =>
    have hge : state.paper_revisions_used >= limits.max_paper_revisions := by scalar_tac
    cases state.phase with
    | Retired => exact ⟨_, rfl⟩
    | Triage | PaperRedTeam _ | Formalize | Escalated _ =>
      cases state.escalation_latch with
      | none =>
        cases target with
        | Triage | Escalated _ | Retired => exact False.elim hTarget
        | PaperRedTeam _ | Formalize =>
          simp [hge]
      | some _ =>
        cases target with
        | Triage | Escalated _ | Retired => exact False.elim hTarget
        | PaperRedTeam _ | Formalize =>
          simp [hge]

/-! ## Invariant 6: Terminal retirement & sticky signal invalidation -/

/-- From `state.phase = Retired`, `step_owner_transition` refuses every decision by every role. -/
theorem retired_owner_transition_always_rejected
    (limits : CampaignLimits) (state : CampaignState) (role : GovernanceRole)
    (decision : OwnerDecision) (hRet : state.phase = CampaignPhase.Retired) :
    ∃ ref, step_owner_transition limits state role decision =
      ok (core.result.Result.Err ref) := by
  unfold step_owner_transition
  cases role with
  | Producer => exact ⟨_, rfl⟩
  | Adjudicator => exact ⟨_, rfl⟩
  | Owner =>
    rw [hRet]
    exact ⟨_, rfl⟩

/-- Recording any explicit escalation signal sets `escalation_latch = some kind`, exits
    `Formalize`, preserves `Retired` if already retired, and refuses any write in the
    immediate post-signal state (until an authorized owner transition clears the latch). -/
theorem signal_always_latches_and_blocks_write
    (limits : CampaignLimits) (state : CampaignState) (kind : EscalationKind)
    (de : Std.U32) (dl : Std.U64) :
    ∃ next,
      step_record_signal state kind = ok next ∧
      next.escalation_latch = some kind ∧
      next.phase ≠ CampaignPhase.Formalize ∧
      (state.phase = CampaignPhase.Retired → next.phase = CampaignPhase.Retired) ∧
      (∃ ref, step_authorize_write limits next de dl = ok (core.result.Result.Err ref)) := by
  unfold step_record_signal
  cases kind with
  | FallbackRefuted fid =>
    cases hPhase : state.phase <;>
      refine ⟨_, rfl, rfl, by simp, by simp, sticky_escalation_blocks_write limits _ de dl _ rfl⟩
  | EquivalenceCollapse =>
    cases hPhase : state.phase <;>
      refine ⟨_, rfl, rfl, by simp, by simp, sticky_escalation_blocks_write limits _ de dl _ rfl⟩
  | PaperRevisionsExhausted =>
    cases hPhase : state.phase <;>
      refine ⟨_, rfl, rfl, by simp, by simp, sticky_escalation_blocks_write limits _ de dl _ rfl⟩
  | ReviewDebtLimit =>
    cases hPhase : state.phase <;>
      refine ⟨_, rfl, rfl, by simp, by simp, sticky_escalation_blocks_write limits _ de dl _ rfl⟩
  | StallLimit =>
    cases hPhase : state.phase <;>
      refine ⟨_, rfl, rfl, by simp, by simp, sticky_escalation_blocks_write limits _ de dl _ rfl⟩
  | NewObstruction bit =>
    by_cases hlt : bit < 64#u8
    · have hsh : ∃ s : Std.U64, (1#u64 <<< bit) = ok s := by
        have hspec := U64.ShiftLeft_spec 1#u64 bit (by scalar_tac)
        rcases hres : (1#u64 <<< bit) with s | e | _ <;> simp [hres] at hspec
        exact ⟨s, rfl⟩
      obtain ⟨s, hs⟩ := hsh
      simp only [hlt, ↓reduceIte, hs, lift, bind_tc_ok]
      cases hPhase : state.phase <;>
        refine ⟨_, rfl, rfl, by simp, by simp, sticky_escalation_blocks_write limits _ de dl _ rfl⟩
    · simp only [hlt, ↓reduceIte, bind_tc_ok]
      cases hPhase : state.phase <;>
        refine ⟨_, rfl, rfl, by simp, by simp, sticky_escalation_blocks_write limits _ de dl _ rfl⟩

/-- Structural failure signals (`FallbackRefuted`, `EquivalenceCollapse`, `NewObstruction`) clear
    `red_team_passed`, which `UnlockFormalize` requires
    (`unlock_requires_red_team_and_complete_obstructions`). -/
theorem structural_signal_invalidates_red_team
    (state : CampaignState) (kind : EscalationKind)
    (hStruct : match kind with
      | EscalationKind.FallbackRefuted _ => True
      | EscalationKind.EquivalenceCollapse => True
      | EscalationKind.NewObstruction _ => True
      | _ => False) :
    ∃ next, step_record_signal state kind = ok next ∧ next.red_team_passed = false := by
  unfold step_record_signal
  cases kind with
  | FallbackRefuted fid =>
    cases state.phase <;> exact ⟨_, rfl, rfl⟩
  | EquivalenceCollapse =>
    cases state.phase <;> exact ⟨_, rfl, rfl⟩
  | NewObstruction bit =>
    by_cases hlt : bit < 64#u8
    · have hsh : ∃ s : Std.U64, (1#u64 <<< bit) = ok s := by
        have hspec := U64.ShiftLeft_spec 1#u64 bit (by scalar_tac)
        rcases hres : (1#u64 <<< bit) with s | e | _ <;> simp [hres] at hspec
        exact ⟨s, rfl⟩
      obtain ⟨s, hs⟩ := hsh
      simp only [hlt, ↓reduceIte, hs, lift, bind_tc_ok]
      cases state.phase <;> exact ⟨_, rfl, rfl⟩
    · simp only [hlt, ↓reduceIte, bind_tc_ok]
      cases state.phase <;> exact ⟨_, rfl, rfl⟩
  | PaperRevisionsExhausted | ReviewDebtLimit | StallLimit =>
    exact False.elim hStruct

end LoupCampaign.Proofs

/-! ## Exact standard-axiom guards -/

/-- info: 'LoupCampaign.Proofs.no_write_while_lean_locked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LoupCampaign.Proofs.no_write_while_lean_locked

/-- info: 'LoupCampaign.Proofs.sticky_escalation_blocks_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LoupCampaign.Proofs.sticky_escalation_blocks_write

/-- info: 'LoupCampaign.Proofs.producer_cannot_red_team' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LoupCampaign.Proofs.producer_cannot_red_team

/-- info: 'LoupCampaign.Proofs.owner_cannot_red_team' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LoupCampaign.Proofs.owner_cannot_red_team

/-- info: 'LoupCampaign.Proofs.producer_cannot_clear_review_debt' does not depend on any axioms -/
#guard_msgs in
#print axioms LoupCampaign.Proofs.producer_cannot_clear_review_debt

/-- info: 'LoupCampaign.Proofs.owner_cannot_clear_review_debt' does not depend on any axioms -/
#guard_msgs in
#print axioms LoupCampaign.Proofs.owner_cannot_clear_review_debt

/-- info: 'LoupCampaign.Proofs.producer_cannot_owner_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LoupCampaign.Proofs.producer_cannot_owner_transition

/-- info: 'LoupCampaign.Proofs.producer_turn_cannot_self_license' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LoupCampaign.Proofs.producer_turn_cannot_self_license

/-- info: 'LoupCampaign.Proofs.non_advancing_turn_never_resets_stall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LoupCampaign.Proofs.non_advancing_turn_never_resets_stall

/-- info: 'LoupCampaign.Proofs.equivalence_always_latches_escalation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LoupCampaign.Proofs.equivalence_always_latches_escalation

/-- info: 'LoupCampaign.Proofs.authorize_write_ok_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LoupCampaign.Proofs.authorize_write_ok_bounds

/-- info: 'LoupCampaign.Proofs.authorized_write_preserves_debt_and_stall_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms LoupCampaign.Proofs.authorized_write_preserves_debt_and_stall_bounds

/-- info: 'LoupCampaign.Proofs.non_advancing_write_trace_stalled_turns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LoupCampaign.Proofs.non_advancing_write_trace_stalled_turns

/-- info: 'LoupCampaign.Proofs.bounded_non_advancing_writes_before_halt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms LoupCampaign.Proofs.bounded_non_advancing_writes_before_halt

/-- info: 'LoupCampaign.Proofs.unlock_requires_red_team_and_complete_obstructions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms LoupCampaign.Proofs.unlock_requires_red_team_and_complete_obstructions

/-- info: 'LoupCampaign.Proofs.paper_revisions_exhausted_blocks_resume_to_paper_or_formalize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms LoupCampaign.Proofs.paper_revisions_exhausted_blocks_resume_to_paper_or_formalize

/-- info: 'LoupCampaign.Proofs.retired_owner_transition_always_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms LoupCampaign.Proofs.retired_owner_transition_always_rejected

/-- info: 'LoupCampaign.Proofs.signal_always_latches_and_blocks_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LoupCampaign.Proofs.signal_always_latches_and_blocks_write

/-- info: 'LoupCampaign.Proofs.structural_signal_invalidates_red_team' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LoupCampaign.Proofs.structural_signal_invalidates_red_team
