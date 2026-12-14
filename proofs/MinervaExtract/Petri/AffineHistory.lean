import Petri.AffineSupport

/-! Finite composition retains actual affine returns and typed interruptions. -/

namespace Petri.AffineHistory

open MinervaOrder.PetriNet
open Petri.AffineExecution Petri.AffineSupport

variable {places : ℕ} {tokens : Net (Fin places) Aeneas.Std.Usize}

inductive History : ValidState tokens → ValidState tokens → Type where
  | nil (source : ValidState tokens) : History source source
  | cons {source target : ValidState tokens} {request : Request} {commit : Bool}
      (first : Supported source request commit) (rest : History first.target target) :
      History source target

/-- Counts public commits, including delays; this is not a firing budget. -/
def History.length {source target : ValidState tokens} : History source target → ℕ
  | .nil _ => 0
  | .cons _ rest => rest.length + 1

noncomputable def History.labels {source target : ValidState tokens} :
    History source target → List (Hybrid.Label Aeneas.Std.Usize)
  | .nil _ => []
  | .cons (request := request) _ rest => label request.val request.property :: rest.labels

def History.append {source middle target : ValidState tokens}
    (first : History source middle) (second : History middle target) : History source target :=
  match first with
  | .nil _ => second
  | .cons step rest => .cons step (rest.append second)

theorem History.path {source target : ValidState tokens} (history : History source target) :
    (Hybrid.Affine.profile tokens).system.Path history.labels source.physical target.physical := by
  induction history with
  | nil source => exact .nil source.physical
  | cons first rest ih => exact .cons first.accepted.step ih

theorem History.nil_append {source target : ValidState tokens} (history : History source target) :
    (History.nil source).append history = history := rfl

theorem History.append_nil {source target : ValidState tokens} (history : History source target) :
    history.append (.nil target) = history := by
  induction history with
  | nil => rfl
  | cons first rest ih => simp only [append, ih]

theorem History.append_assoc {source first second target : ValidState tokens}
    (left : History source first) (middle : History first second) (right : History second target) :
    (left.append middle).append right = left.append (middle.append right) := by
  induction left with
  | nil => rfl
  | cons step rest ih => simp only [append, ih]

theorem History.append_labels {source middle target : ValidState tokens}
    (first : History source middle) (second : History middle target) :
    (first.append second).labels = first.labels ++ second.labels := by
  induction first with
  | nil => rfl
  | cons step rest ih => simp only [append, labels, ih, List.cons_append]

/-- A cut retains its intermediate owner; counts beyond length yield an empty suffix. -/
def History.split {source target : ValidState tokens} (history : History source target) (count : ℕ) :
    Σ middle : ValidState tokens, History source middle × History middle target :=
  match count, history with
  | 0, history => ⟨source, .nil source, history⟩
  | _ + 1, .nil source => ⟨source, .nil source, .nil source⟩
  | count + 1, .cons first rest =>
    let cut := rest.split count
    ⟨cut.1, .cons first cut.2.1, cut.2.2⟩

theorem History.split_join {source target : ValidState tokens} (history : History source target)
    (count : ℕ) :
    (history.split count).2.1.append (history.split count).2.2 = history := by
  induction history generalizing count with
  | nil source => cases count <;> rfl
  | cons first rest ih =>
    cases count with
    | zero => rfl
    | succ count => simp only [split, append, ih]

theorem History.split_append {source middle target : ValidState tokens}
    (first : History source middle) (second : History middle target) :
    (first.append second).split first.length = ⟨middle, first, second⟩ := by
  induction first with
  | nil => simp only [append, length, split]
  | cons step rest ih =>
    simp only [append, length, split]
    rw [ih second]

inductive Execution : ValidState tokens → ValidState tokens → Type where
  | returned {source target : ValidState tokens} (history : History source target) :
      Execution source target
  | stopped {source middle : ValidState tokens} {request : Request} {commit : Bool}
      (prior : History source middle) (last : Interrupted middle request commit) :
      Execution source last.target

noncomputable def Execution.labels {source target : ValidState tokens} :
    Execution source target → List (Hybrid.Label Aeneas.Std.Usize)
  | .returned history => history.labels
  | .stopped prior _ => prior.labels

/-- Counts represented calls, including a final interruption; this does not bound machine work. -/
def Execution.attempts {source target : ValidState tokens} :
    Execution source target → ℕ
  | .returned history => history.length
  | .stopped prior _ => prior.length + 1

theorem Execution.path {source target : ValidState tokens} (execution : Execution source target) :
    (Hybrid.Affine.profile tokens).system.Path execution.labels source.physical target.physical := by
  cases execution with
  | returned history => exact history.path
  | stopped prior last =>
    change (Hybrid.Affine.profile tokens).system.Path prior.labels source.physical last.target.physical
    rw [last.physical]
    exact prior.path

/-- Only a committed history can supply the source of a continuation. -/
def Execution.prepend {source middle target : ValidState tokens}
    (prior : History source middle) (execution : Execution middle target) : Execution source target :=
  match execution with
  | .returned history => .returned (prior.append history)
  | .stopped history last => .stopped (prior.append history) last

theorem Execution.prepend_assoc {source first second target : ValidState tokens}
    (left : History source first) (right : History first second) (execution : Execution second target) :
    execution.prepend (left.append right) = (execution.prepend right).prepend left := by
  cases execution <;> simp only [prepend, History.append_assoc]

def Execution.split {source target : ValidState tokens} (execution : Execution source target)
    (count : ℕ) : Σ middle : ValidState tokens, History source middle × Execution middle target :=
  match execution with
  | .returned history =>
    let cut := history.split count
    ⟨cut.1, cut.2.1, .returned cut.2.2⟩
  | .stopped history last =>
    let cut := history.split count
    ⟨cut.1, cut.2.1, .stopped cut.2.2 last⟩

theorem Execution.split_join {source target : ValidState tokens} (execution : Execution source target)
    (count : ℕ) :
    (execution.split count).2.2.prepend (execution.split count).2.1 = execution := by
  cases execution <;> simp only [split, prepend, History.split_join]

theorem Execution.split_prepend {source middle target : ValidState tokens}
    (prior : History source middle) (execution : Execution middle target) :
    (execution.prepend prior).split prior.length = ⟨middle, prior, execution⟩ := by
  cases execution <;> simp only [prepend, split] <;> rw [History.split_append]

end Petri.AffineHistory

/-- info: 'Petri.AffineHistory.History.path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineHistory.History.path

/-- info: 'Petri.AffineHistory.History.nil_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineHistory.History.nil_append

/-- info: 'Petri.AffineHistory.History.append_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineHistory.History.append_nil

/-- info: 'Petri.AffineHistory.History.append_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineHistory.History.append_assoc

/-- info: 'Petri.AffineHistory.History.append_labels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineHistory.History.append_labels

/-- info: 'Petri.AffineHistory.History.split_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineHistory.History.split_join

/-- info: 'Petri.AffineHistory.History.split_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineHistory.History.split_append

/-- info: 'Petri.AffineHistory.Execution.path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineHistory.Execution.path

/-- info: 'Petri.AffineHistory.Execution.prepend_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineHistory.Execution.prepend_assoc

/-- info: 'Petri.AffineHistory.Execution.split_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineHistory.Execution.split_join

/-- info: 'Petri.AffineHistory.Execution.split_prepend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.AffineHistory.Execution.split_prepend
