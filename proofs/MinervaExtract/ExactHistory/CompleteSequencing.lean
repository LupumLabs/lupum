import ExactHistory.Completion
import ExactHistory.Sequencing

/-! Complete-run evidence is indexed by the actual generated return. -/

namespace ExactHistory.CompleteSequencing

open Aeneas Aeneas.Std Result exact_history physical replay completion
open MinervaOrder CommunicationHistory MinervaExtract.ResultModel.Dependent

inductive Refusal where
  | validation : Sequencing.Refusal → Refusal
  | incomplete : IncompleteExecution → Refusal

abbrev Output := physical.Configuration × CompletedReplay × Std.Usize

def Accepted (tables : Tables) (word : Slice Std.Usize) (budget : Std.Usize)
    (out : Output) : Prop :=
  Sequencing.Accepted tables word budget (out.1, out.2.1.execution, out.2.2) ∧
    out.2.1.execution.word.val.length = out.1.tables.events.val.length

def finish (out : Sequencing.Output) : Computation Output Refusal :=
  chain (mapError Refusal.incomplete (CompletedReplay.check out.1 out.2.1))
    (fun completed => ok (.Ok (out.1, completed, out.2.2)))

def raw (tables : Tables) (word : Slice Std.Usize) (budget : Std.Usize) :=
  chain (mapError Refusal.validation (Sequencing.raw tables word budget)) finish

theorem raw_sound (tables : Tables) (word : Slice Std.Usize) (budget : Std.Usize)
    (out : Output) (h : raw tables word budget = ok (.Ok out)) :
    Accepted tables word budget out := by
  obtain ⟨replayed, hr, hf⟩ := (chain_success _ _ out).mp h
  have checked := (mapError_success Refusal.validation _ replayed).mp hr
  have prior := Sequencing.raw_sound tables word budget replayed checked
  obtain ⟨completed, hc, same⟩ := (chain_success _ _ out).mp hf
  have complete := (mapError_success Refusal.incomplete _ completed).mp hc
  have same := core.result.Result.Ok.inj (Result.ok.inj same)
  subst out
  have properties := (Completion.check_iff replayed.1 replayed.2.1 completed).mp complete
  exact ⟨by simpa [properties.1] using prior, by simpa [properties.1] using properties.2⟩

theorem raw_accepts_iff (tables : Tables) (word : Slice Std.Usize) (budget : Std.Usize) :
    (∃ out, raw tables word budget = ok (.Ok out)) ↔
      Physical.Valid tables ∧ Replay.Legal tables word.val ∧
        Physical.work tables + Replay.work tables word.val ≤ budget.val ∧
        word.val.length = tables.events.val.length := by
  constructor
  · rintro ⟨out, h⟩
    obtain ⟨prior, complete⟩ := raw_sound tables word budget out h
    obtain ⟨same, valid, original, legal, cost⟩ := prior
    rw [same] at valid legal cost
    rw [original, same] at complete
    exact ⟨valid, legal, by omega, complete⟩
  · rintro ⟨valid, legal, enough, complete⟩
    obtain ⟨replayed, hr⟩ := (Sequencing.raw_accepts_iff tables word budget).mpr
      ⟨valid, legal, enough⟩
    have prior := Sequencing.raw_sound tables word budget replayed hr
    have length : replayed.2.1.word.val.length = replayed.1.tables.events.val.length := by
      rw [prior.2.2.1, prior.1]
      exact complete
    have hc : CompletedReplay.check replayed.1 replayed.2.1 = ok (.Ok ⟨replayed.2.1⟩) :=
      (Completion.check_iff _ _ _).mpr ⟨rfl, length⟩
    refine ⟨(replayed.1, ⟨replayed.2.1⟩, replayed.2.2), ?_⟩
    simp only [raw, mapError, hr, chain, finish, hc]

theorem raw_normal (tables : Tables) (word : Slice Std.Usize) (budget : Std.Usize) :
    ∃ r, raw tables word budget = ok r := by
  obtain ⟨r, hr⟩ := Sequencing.raw_normal tables word budget
  cases r with
  | Err error => exact ⟨.Err (.validation error), by simp [raw, hr, mapError, chain]⟩
  | Ok out =>
      have normal : ∃ r, CompletedReplay.check out.1 out.2.1 = ok r := by
        rw [Completion.check]
        split <;> exact ⟨_, rfl⟩
      obtain ⟨completed, hc⟩ := normal
      cases completed with
      | Err error =>
          exact ⟨.Err (.incomplete error), by simp [raw, hr, finish, mapError, chain, hc]⟩
      | Ok completed =>
          exact ⟨.Ok (out.1, completed, out.2.2), by simp [raw, hr, finish, mapError, chain, hc]⟩

def check (tables : Tables) (word : Slice Std.Usize) (budget : Std.Usize) :
    Computation {out // Accepted tables word budget out} Refusal :=
  certify (Accepted tables word budget) (raw tables word budget) (raw_sound tables word budget)

theorem check_erases (tables : Tables) (word : Slice Std.Usize) (budget : Std.Usize) :
    chain (check tables word budget) (fun out => ok (.Ok out.val)) = raw tables word budget :=
  certify_erases _ _ _

theorem check_accepts_iff (tables : Tables) (word : Slice Std.Usize) (budget : Std.Usize) :
    (∃ out, check tables word budget = ok (.Ok out)) ↔
      Physical.Valid tables ∧ Replay.Legal tables word.val ∧
        Physical.work tables + Replay.work tables word.val ≤ budget.val ∧
        word.val.length = tables.events.val.length := by
  rw [← raw_accepts_iff, ← check_erases]
  constructor
  · rintro ⟨out, h⟩
    exact ⟨out.val, by simp [h, chain]⟩
  · rintro ⟨out, h⟩
    obtain ⟨certified, hc, _⟩ := (chain_success _ _ out).mp h
    exact ⟨certified, hc⟩

structure ExecutionEvidence {tables : Tables} {word : Slice Std.Usize} {budget : Std.Usize}
    (out : {out // Accepted tables word budget out}) where
  run : CompleteRun (Physical.configuration out.val.1.tables out.property.1.2.1)
  encoded : Replay.encode out.val.1.tables run.word = out.val.2.1.execution.word.val

def executionEvidence {tables : Tables} {word : Slice Std.Usize} {budget : Std.Usize}
    (out : {out // Accepted tables word budget out}) : ExecutionEvidence out := by
  have legal : Replay.Legal out.val.1.tables out.val.2.1.execution.word.val := by
    rw [out.property.1.2.2.1]
    exact out.property.1.2.2.2.1
  have accepted : CompletedReplay.check out.val.1 out.val.2.1.execution = ok (.Ok out.val.2.1) :=
    (Completion.check_iff _ _ _).mpr ⟨rfl, out.property.2⟩
  exact ⟨Completion.completeRun out.val.1 out.property.1.2.1 _ legal _ accepted,
    Completion.completeRun_word out.val.1 out.property.1.2.1 _ legal _ accepted⟩

abbrev ExecutionOutput (tables : Tables) (word : Slice Std.Usize) (budget : Std.Usize) :=
  Σ out : {out // Accepted tables word budget out}, ExecutionEvidence out

def checkWithExecution (tables : Tables) (word : Slice Std.Usize) (budget : Std.Usize) :
    Computation (ExecutionOutput tables word budget) Refusal :=
  certifyType ExecutionEvidence (check tables word budget)
    (fun out _ => executionEvidence out)

theorem checkWithExecution_erases (tables : Tables) (word : Slice Std.Usize) (budget : Std.Usize) :
    chain (checkWithExecution tables word budget) (fun out => ok (.Ok out.1)) =
      check tables word budget := certifyType_erases _ _ _

theorem checkWithExecution_raw (tables : Tables) (word : Slice Std.Usize) (budget : Std.Usize) :
    chain (checkWithExecution tables word budget) (fun out => ok (.Ok out.1.val)) =
      raw tables word budget := by
  rw [← check_erases tables word budget, ← checkWithExecution_erases tables word budget]
  rw [chain_assoc]
  rfl

theorem checkWithExecution_accepts_iff (tables : Tables) (word : Slice Std.Usize)
    (budget : Std.Usize) :
    (∃ out, checkWithExecution tables word budget = ok (.Ok out)) ↔
      Physical.Valid tables ∧ Replay.Legal tables word.val ∧
        Physical.work tables + Replay.work tables word.val ≤ budget.val ∧
        word.val.length = tables.events.val.length := by
  rw [← raw_accepts_iff, ← checkWithExecution_raw]
  constructor
  · rintro ⟨out, h⟩
    exact ⟨out.1.val, by simp [h, chain]⟩
  · rintro ⟨out, h⟩
    obtain ⟨certified, hc, _⟩ := (chain_success _ _ out).mp h
    exact ⟨certified, hc⟩

theorem checkWithExecution_refusal (tables : Tables) (word : Slice Std.Usize)
    (budget : Std.Usize) (error : Refusal) :
    checkWithExecution tables word budget = ok (.Err error) ↔
      raw tables word budget = ok (.Err error) := by
  rw [← checkWithExecution_raw]
  cases checkWithExecution tables word budget with
  | ok inner => cases inner <;> simp [chain]
  | fail _ => simp [chain]
  | div => simp [chain]

end ExactHistory.CompleteSequencing

/-- info: 'ExactHistory.CompleteSequencing.raw_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.CompleteSequencing.raw_sound

/-- info: 'ExactHistory.CompleteSequencing.raw_accepts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.CompleteSequencing.raw_accepts_iff

/-- info: 'ExactHistory.CompleteSequencing.raw_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.CompleteSequencing.raw_normal

/-- info: 'ExactHistory.CompleteSequencing.check_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.CompleteSequencing.check_erases

/-- info: 'ExactHistory.CompleteSequencing.check_accepts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.CompleteSequencing.check_accepts_iff

/-- info: 'ExactHistory.CompleteSequencing.checkWithExecution_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.CompleteSequencing.checkWithExecution_erases

/-- info: 'ExactHistory.CompleteSequencing.checkWithExecution_raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.CompleteSequencing.checkWithExecution_raw

/-- info: 'ExactHistory.CompleteSequencing.checkWithExecution_accepts_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.CompleteSequencing.checkWithExecution_accepts_iff

/-- info: 'ExactHistory.CompleteSequencing.checkWithExecution_refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.CompleteSequencing.checkWithExecution_refusal

/-- info: 'ExactHistory.CompleteSequencing.executionEvidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.CompleteSequencing.executionEvidence

/-- info: 'ExactHistory.CompleteSequencing.checkWithExecution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.CompleteSequencing.checkWithExecution
