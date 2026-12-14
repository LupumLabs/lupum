import ExactHistory.ReplayRefinement
import ResultModel.Dependent

/-! A proof-dependent composition of the two generated validators. The first
return supplies the validity premise of the second proof. This Lean composition
does not assert that a new Rust pipeline or ledger producer has been extracted. -/

namespace ExactHistory.Sequencing

open Aeneas Aeneas.Std Result exact_history physical
open MinervaExtract.ResultModel.Dependent

inductive Refusal where
  | physical : TableError → Refusal
  | replay : replay.ReplayError → Refusal

abbrev Output := physical.Configuration × replay.CheckedReplay × Std.Usize

def First (tables : Tables) (budget : Std.Usize)
    (p : physical.Configuration × Std.Usize) : Prop :=
  p.1.tables = tables ∧ Physical.Valid p.1.tables ∧
    Physical.work tables + p.2.val = budget.val

/-- Evidence names the actual configuration, word, and remaining counter. -/
def Accepted (tables : Tables) (word : Slice Std.Usize) (budget : Std.Usize)
    (out : Output) : Prop :=
  out.1.tables = tables ∧ Physical.Valid out.1.tables ∧ out.2.1.word = word ∧
    Replay.Legal out.1.tables word.val ∧
    Physical.work tables + Replay.work out.1.tables word.val + out.2.2.val = budget.val

def first (tables : Tables) (budget : Std.Usize) :=
  mapError Refusal.physical (Tables.check tables budget)

def finish (word : Slice Std.Usize) (p : physical.Configuration × Std.Usize) :
    Computation Output Refusal :=
  chain (mapError Refusal.replay (replay.CheckedReplay.check p.1 word p.2))
    (fun q => ok (.Ok (p.1, q)))

/-- Both generated calls share one counter. Each refusal keeps its origin. -/
def raw (tables : Tables) (word : Slice Std.Usize) (budget : Std.Usize) :=
  chain (first tables budget) (finish word)

theorem first_sound (tables : Tables) (budget : Std.Usize)
    (p : physical.Configuration × Std.Usize) (h : first tables budget = ok (.Ok p)) :
    First tables budget p := by
  have accepted := (mapError_success Refusal.physical _ p).mp h
  obtain ⟨r, hr, hp⟩ := Physical.check tables budget
  have same := Result.ok.inj (hr.symm.trans accepted)
  subst r
  exact ⟨hp.1, hp.1.symm ▸ hp.2.1, hp.2.2⟩

theorem finish_sound (tables : Tables) (word : Slice Std.Usize) (budget : Std.Usize)
    (p : {p // First tables budget p}) (out : Output)
    (h : finish word p.val = ok (.Ok out)) : Accepted tables word budget out := by
  obtain ⟨q, hq, hout⟩ := (chain_success _ _ out).mp h
  have accepted := (mapError_success Refusal.replay _ q).mp hq
  have same : (p.val.1, q) = out := core.result.Result.Ok.inj (Result.ok.inj hout)
  subst out
  obtain ⟨r, hr, hp⟩ := Replay.check p.val.1 p.property.2.1 word p.val.2
  have same := Result.ok.inj (hr.symm.trans accepted)
  subst r
  exact ⟨p.property.1, p.property.2.1, hp.1, hp.2.1, by
    have first_cost := p.property.2.2
    have second_cost := hp.2.2
    dsimp only at first_cost second_cost ⊢
    omega⟩

/-- Replay's proof is available only after certification of this first return. -/
def check (tables : Tables) (word : Slice Std.Usize) (budget : Std.Usize) :
    Computation {out // Accepted tables word budget out} Refusal :=
  chain (certify (First tables budget) (first tables budget) (first_sound tables budget))
    (fun p => certify (Accepted tables word budget) (finish word p.val)
      (finish_sound tables word budget p))

/-- Proof erasure recovers the composed generated calls on every effect branch. -/
theorem check_erases (tables : Tables) (word : Slice Std.Usize) (budget : Std.Usize) :
    chain (check tables word budget) (fun out => ok (.Ok out.val)) = raw tables word budget := by
  unfold check raw
  rw [chain_assoc]
  apply chain_certify
  intro p
  exact certify_erases _ _ _

theorem raw_sound (tables : Tables) (word : Slice Std.Usize) (budget : Std.Usize)
    (out : Output) (h : raw tables word budget = ok (.Ok out)) :
    Accepted tables word budget out := by
  obtain ⟨p, hp, hq⟩ := (chain_success _ _ out).mp h
  exact finish_sound tables word budget ⟨p, first_sound tables budget p hp⟩ out hq

/-- Acceptance is exactly physical validity, legality, and the combined cost. -/
theorem raw_accepts_iff (tables : Tables) (word : Slice Std.Usize) (budget : Std.Usize) :
    (∃ out, raw tables word budget = ok (.Ok out)) ↔
      Physical.Valid tables ∧ Replay.Legal tables word.val ∧
        Physical.work tables + Replay.work tables word.val ≤ budget.val := by
  constructor
  · rintro ⟨out, h⟩
    obtain ⟨same, valid, _, legal, cost⟩ := raw_sound tables word budget out h
    rw [same] at valid legal cost
    exact ⟨valid, legal, by omega⟩
  · rintro ⟨valid, legal, enough⟩
    obtain ⟨configuration, remaining, hfirst⟩ :=
      (Physical.check_accepts_iff tables budget).mpr ⟨valid, by omega⟩
    have hp := first_sound tables budget (configuration, remaining)
      ((mapError_success Refusal.physical _ _).mpr hfirst)
    have ready : Replay.Legal configuration.tables word.val ∧
        Replay.work configuration.tables word.val ≤ remaining.val := by
      rw [hp.1]
      exact ⟨legal, by
        have cost := hp.2.2
        dsimp only at cost
        omega⟩
    obtain ⟨checked, rest, hsecond⟩ :=
      (Replay.check_iff configuration hp.2.1 word remaining).mpr ready
    refine ⟨(configuration, checked, rest), ?_⟩
    simp [raw, first, finish, hfirst, hsecond, mapError, chain]

/-- The generated validators are total normal returns, including typed refusal. -/
theorem raw_normal (tables : Tables) (word : Slice Std.Usize) (budget : Std.Usize) :
    ∃ r, raw tables word budget = ok r := by
  obtain ⟨r, hr, hp⟩ := Physical.check tables budget
  cases r with
  | Err e => exact ⟨.Err (.physical e), by simp [raw, first, hr, mapError, chain]⟩
  | Ok p =>
      have valid : Physical.Valid p.1.tables := hp.1.symm ▸ hp.2.1
      obtain ⟨q, hq, _⟩ := Replay.check p.1 valid word p.2
      cases q with
      | Err e => exact ⟨.Err (.replay e), by simp [raw, first, finish, hr, hq, mapError, chain]⟩
      | Ok q => exact ⟨.Ok (p.1, q), by simp [raw, first, finish, hr, hq, mapError, chain]⟩

theorem check_accepts_iff (tables : Tables) (word : Slice Std.Usize) (budget : Std.Usize) :
    (∃ out, check tables word budget = ok (.Ok out)) ↔
      Physical.Valid tables ∧ Replay.Legal tables word.val ∧
        Physical.work tables + Replay.work tables word.val ≤ budget.val := by
  rw [← raw_accepts_iff, ← check_erases]
  constructor
  · rintro ⟨out, h⟩
    exact ⟨out.val, by simp [h, chain]⟩
  · rintro ⟨out, h⟩
    obtain ⟨certified, hc, _⟩ := (chain_success _ _ out).mp h
    exact ⟨certified, hc⟩

/-- Actual execution data belongs to this certified generated return. -/
structure ExecutionEvidence {tables : Tables} {word : Slice Std.Usize} {budget : Std.Usize}
    (out : {out // Accepted tables word budget out}) where
  events : List (Replay.Event out.val.1.tables)
  encoded : Replay.encode out.val.1.tables events = out.val.2.1.word.val
  ledger : MinervaOrder.CommunicationHistory.Ledger
    (Physical.configuration out.val.1.tables out.property.2.1)
  replayed : (Physical.configuration out.val.1.tables out.property.2.1).replay events
    (Physical.configuration out.val.1.tables out.property.2.1).initial =
      some (events.toFinset, ledger)

def executionEvidence {tables : Tables} {word : Slice Std.Usize} {budget : Std.Usize}
    (out : {out // Accepted tables word budget out}) : ExecutionEvidence out := by
  let C := Physical.configuration out.val.1.tables out.property.2.1
  let events := Replay.decode out.val.1.tables word.val out.property.2.2.2.1
  have encoded : Replay.encode out.val.1.tables events = word.val := Replay.encode_decode _ _ _
  have exists_ledger : ∃ ledger, C.replay events C.initial = some (events.toFinset, ledger) :=
    Replay.replay_encoded _ out.property.2.1 events (by simpa only [encoded] using out.property.2.2.2.1)
  have live : (C.replay events C.initial).isSome := by
    obtain ⟨ledger, h⟩ := exists_ledger
    simp [h]
  let ledger := ((C.replay events C.initial).get live).2
  refine ⟨events, ?_, ledger, ?_⟩
  · rw [out.property.2.2.1]
    exact encoded
  · change C.replay events C.initial = some (events.toFinset, ledger)
    obtain ⟨expected, h⟩ := exists_ledger
    simp only [ledger, h, Option.get_some]

abbrev ExecutionOutput (tables : Tables) (word : Slice Std.Usize) (budget : Std.Usize) :=
  Σ out : {out // Accepted tables word budget out}, ExecutionEvidence out

def checkWithExecution (tables : Tables) (word : Slice Std.Usize) (budget : Std.Usize) :
    Computation (ExecutionOutput tables word budget) Refusal :=
  certifyType ExecutionEvidence (check tables word budget) (fun out _ => executionEvidence out)

theorem checkWithExecution_erases (tables : Tables) (word : Slice Std.Usize) (budget : Std.Usize) :
    chain (checkWithExecution tables word budget) (fun out => ok (.Ok out.fst)) =
      check tables word budget := certifyType_erases _ _ _

theorem checkWithExecution_raw (tables : Tables) (word : Slice Std.Usize) (budget : Std.Usize) :
    chain (checkWithExecution tables word budget) (fun out => ok (.Ok out.fst.val)) =
      raw tables word budget := by
  rw [← check_erases tables word budget, ← checkWithExecution_erases tables word budget]
  rw [chain_assoc]
  rfl

/-- The certified return determines a semantic execution in its own event type. -/
theorem execution (tables : Tables) (word : Slice Std.Usize) (budget : Std.Usize)
    (out : {out // Accepted tables word budget out}) :
    ∃ events : List (Replay.Event out.val.1.tables),
      Replay.encode out.val.1.tables events = out.val.2.1.word.val ∧
      ∃ ledger, (Physical.configuration out.val.1.tables out.property.2.1).replay events
        (Physical.configuration out.val.1.tables out.property.2.1).initial =
          some (events.toFinset, ledger) := by
  let evidence := executionEvidence out
  exact ⟨evidence.events, evidence.encoded, evidence.ledger, evidence.replayed⟩

theorem checkWithExecution_accepts_iff (tables : Tables) (word : Slice Std.Usize)
    (budget : Std.Usize) :
    (∃ out, checkWithExecution tables word budget = ok (.Ok out)) ↔
      Physical.Valid tables ∧ Replay.Legal tables word.val ∧
        Physical.work tables + Replay.work tables word.val ≤ budget.val := by
  rw [← raw_accepts_iff, ← checkWithExecution_raw]
  constructor
  · rintro ⟨out, h⟩
    exact ⟨out.fst.val, by simp [h, chain]⟩
  · rintro ⟨out, h⟩
    obtain ⟨certified, hc, _⟩ := (chain_success _ _ out).mp h
    exact ⟨certified, hc⟩

/-- Evidence construction preserves each labelled refusal and its payload. -/
theorem checkWithExecution_refusal (tables : Tables) (word : Slice Std.Usize)
    (budget : Std.Usize) (e : Refusal) :
    checkWithExecution tables word budget = ok (.Err e) ↔
      raw tables word budget = ok (.Err e) := by
  rw [← checkWithExecution_raw]
  cases checkWithExecution tables word budget with
  | ok inner => cases inner <;> simp [chain]
  | fail _ => simp [chain]
  | div => simp [chain]

end ExactHistory.Sequencing

/-- info: 'ExactHistory.Sequencing.first_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Sequencing.first_sound

/-- info: 'ExactHistory.Sequencing.finish_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Sequencing.finish_sound

/-- info: 'ExactHistory.Sequencing.check_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Sequencing.check_erases

/-- info: 'ExactHistory.Sequencing.raw_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Sequencing.raw_sound

/-- info: 'ExactHistory.Sequencing.raw_accepts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Sequencing.raw_accepts_iff

/-- info: 'ExactHistory.Sequencing.raw_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Sequencing.raw_normal

/-- info: 'ExactHistory.Sequencing.check_accepts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Sequencing.check_accepts_iff

/-- info: 'ExactHistory.Sequencing.execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Sequencing.execution

/-- info: 'ExactHistory.Sequencing.executionEvidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Sequencing.executionEvidence

/-- info: 'ExactHistory.Sequencing.checkWithExecution_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Sequencing.checkWithExecution_erases

/-- info: 'ExactHistory.Sequencing.checkWithExecution_raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Sequencing.checkWithExecution_raw

/-- info: 'ExactHistory.Sequencing.checkWithExecution_accepts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Sequencing.checkWithExecution_accepts_iff

/-- info: 'ExactHistory.Sequencing.checkWithExecution_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Sequencing.checkWithExecution_refusal
