import Init.Data.List.Lemmas

/-!
# Checked alignment of finite receipt joins

The experiment declares source arms, their typed transport, and both qualification
tests. Target arms are the exact list images. Each accepted lookup selects a
source triple with one shared middle and the same protected caller as its image.
The tables describe a finite experiment. Realization by a runtime requires an
adequacy premise for that experiment.
-/

namespace Minerva.Verification.FiniteReceiptAlignment

universe u

structure Fibres (Caller : Type u) where
  middle : Caller → Type u
  left : (caller : Caller) → middle caller → Type u
  right : (caller : Caller) → middle caller → Type u

variable {Caller : Type u}

namespace Fibres

abbrev Middle (F : Fibres Caller) := Sigma F.middle
abbrev Left (F : Fibres Caller) (m : F.Middle) := F.left m.1 m.2
abbrev Right (F : Fibres Caller) (m : F.Middle) := F.right m.1 m.2
abbrev LeftRow (F : Fibres Caller) := Sigma F.Left
abbrev RightRow (F : Fibres Caller) := Sigma F.Right
abbrev Triple (F : Fibres Caller) := Σ m : F.Middle, F.Left m × F.Right m

end Fibres

variable {S T U : Fibres Caller}

/-- Only the data in the caller's fibre can change under this transport. -/
structure Transport (S T : Fibres Caller) where
  middle : ∀ caller, S.middle caller → T.middle caller
  left : ∀ caller m, S.left caller m → T.left caller (middle caller m)
  right : ∀ caller m, S.right caller m → T.right caller (middle caller m)

def Transport.mapMiddle (f : Transport S T) (m : S.Middle) : T.Middle :=
  ⟨m.1, f.middle m.1 m.2⟩

def Transport.mapLeft (f : Transport S T) (row : S.LeftRow) : T.LeftRow :=
  ⟨f.mapMiddle row.1, f.left row.1.1 row.1.2 row.2⟩

def Transport.mapRight (f : Transport S T) (row : S.RightRow) : T.RightRow :=
  ⟨f.mapMiddle row.1, f.right row.1.1 row.1.2 row.2⟩

def Transport.mapTriple (f : Transport S T) (row : S.Triple) : T.Triple :=
  ⟨f.mapMiddle row.1, f.left row.1.1 row.1.2 row.2.1, f.right row.1.1 row.1.2 row.2.2⟩

theorem Transport.mapTriple_caller (f : Transport S T) (row : S.Triple) :
    (f.mapTriple row).1.1 = row.1.1 := rfl

structure Table (F : Fibres Caller) where
  left : List F.LeftRow
  right : List F.RightRow
  qualifies : F.Triple → Bool

namespace Table

def Eligible (table : Table S) (row : S.Triple) : Prop :=
  (⟨row.1, row.2.1⟩ : S.LeftRow) ∈ table.left ∧
  (⟨row.1, row.2.2⟩ : S.RightRow) ∈ table.right ∧ table.qualifies row = true

private def combine [DecidableEq S.Middle] (left : S.LeftRow) (right : S.RightRow) :
    Option S.Triple :=
  if same : right.1 = left.1 then
    some ⟨left.1, left.2, cast (congrArg S.Right same) right.2⟩
  else none

private theorem combine_eq_some [DecidableEq S.Middle] {left : S.LeftRow}
    {right : S.RightRow} {row : S.Triple} :
    combine left right = some row ↔ left = ⟨row.1, row.2.1⟩ ∧ right = ⟨row.1, row.2.2⟩ := by
  constructor
  · rcases left with ⟨lm, a⟩
    rcases right with ⟨rm, b⟩
    by_cases same : rm = lm
    · subst rm
      intro found
      have joined : (⟨lm, a, b⟩ : S.Triple) = row := Option.some.inj (by simpa [combine] using found)
      cases joined
      exact ⟨rfl, rfl⟩
    · simp [combine, same]
  · rintro ⟨rfl, rfl⟩
    simp [combine]

def join [DecidableEq S.Middle] (table : Table S) : List S.Triple :=
  (table.left.flatMap (fun left => table.right.filterMap (combine left))).filter table.qualifies

/-- Exhaustiveness for the declared arms and qualification predicate. -/
theorem mem_join_iff [DecidableEq S.Middle] (table : Table S) (row : S.Triple) :
    row ∈ table.join ↔ table.Eligible row := by
  simp only [join, List.mem_filter, List.mem_flatMap, List.mem_filterMap, combine_eq_some, Eligible]
  constructor
  · rintro ⟨⟨_, hl, _, hr, rfl, rfl⟩, hq⟩
    exact ⟨hl, hr, hq⟩
  · rintro ⟨hl, hr, hq⟩
    exact ⟨⟨_, hl, _, hr, rfl, rfl⟩, hq⟩

def image (table : Table S) (f : Transport S T) (qualifies : T.Triple → Bool) : Table T :=
  ⟨table.left.map f.mapLeft, table.right.map f.mapRight, qualifies⟩

end Table

structure Experiment (S T : Fibres Caller) where
  source : Table S
  transport : Transport S T
  targetQualifies : T.Triple → Bool

namespace Experiment

def target (experiment : Experiment S T) : Table T :=
  experiment.source.image experiment.transport experiment.targetQualifies

/-- The two obligations refer to this experiment and the supplied selection. -/
structure Alignment (experiment : Experiment S T) (select : T.Triple → Option S.Triple) : Prop where
  forward : ∀ s, experiment.source.Eligible s → experiment.target.Eligible (experiment.transport.mapTriple s)
  replay : ∀ t, experiment.target.Eligible t →
    ∃ s, select t = some s ∧ experiment.source.Eligible s ∧ experiment.transport.mapTriple s = t

section Checker

variable [DecidableEq S.Middle] [DecidableEq T.Middle]
variable [DecidableEq T.Triple]

def forwardCheck (experiment : Experiment S T) : Bool :=
  let targets := experiment.target.join
  experiment.source.join.all fun s => decide (experiment.transport.mapTriple s ∈ targets)

theorem forwardCheck_iff (experiment : Experiment S T) :
    experiment.forwardCheck = true ↔
      ∀ s, experiment.source.Eligible s → experiment.target.Eligible (experiment.transport.mapTriple s) := by
  simp only [forwardCheck, List.all_eq_true, decide_eq_true_eq, Table.mem_join_iff]

variable [DecidableEq S.Triple]

/-- Check the selected source for every eligible target in the finite image. -/
def replayCheck (experiment : Experiment S T) (select : T.Triple → Option S.Triple) : Bool :=
  let sources := experiment.source.join
  experiment.target.join.all fun t =>
    match select t with
    | none => false
    | some s => decide (s ∈ sources ∧ experiment.transport.mapTriple s = t)

def check (experiment : Experiment S T) (select : T.Triple → Option S.Triple) : Bool :=
  experiment.forwardCheck && experiment.replayCheck select

theorem replayCheck_iff (experiment : Experiment S T) (select : T.Triple → Option S.Triple) :
    experiment.replayCheck select = true ↔ ∀ t, experiment.target.Eligible t →
      ∃ s, select t = some s ∧ experiment.source.Eligible s ∧ experiment.transport.mapTriple s = t := by
  simp only [replayCheck, List.all_eq_true, Table.mem_join_iff]
  refine forall_congr' fun t => imp_congr_right fun _ => ?_
  cases select t <;> simp [Table.mem_join_iff]

theorem check_iff (experiment : Experiment S T) (select : T.Triple → Option S.Triple) :
    experiment.check select = true ↔ experiment.Alignment select := by
  rw [check, Bool.and_eq_true, forwardCheck_iff, replayCheck_iff]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.forward, h.replay⟩⟩

end Checker

theorem Alignment.exact {experiment : Experiment S T} {select : T.Triple → Option S.Triple}
    (aligned : experiment.Alignment select) (t : T.Triple) :
    experiment.target.Eligible t ↔ ∃ s, experiment.source.Eligible s ∧ experiment.transport.mapTriple s = t := by
  constructor
  · intro eligible
    obtain ⟨s, _, source, mapped⟩ := aligned.replay t eligible
    exact ⟨s, source, mapped⟩
  · rintro ⟨s, source, rfl⟩
    exact aligned.forward s source

/-- Replay follows the two stored selections through the shared experiment. -/
theorem Alignment.replay_comp {first : Experiment S T} {second : Experiment T U}
    {pickFirst : T.Triple → Option S.Triple} {pickSecond : U.Triple → Option T.Triple}
    (firstAligned : first.Alignment pickFirst) (secondAligned : second.Alignment pickSecond)
    (shared : second.source = first.target) (u : U.Triple) (eligible : second.target.Eligible u) :
    ∃ s, (pickSecond u).bind pickFirst = some s ∧ first.source.Eligible s ∧
      second.transport.mapTriple (first.transport.mapTriple s) = u := by
  obtain ⟨t, ht, mid, mappedT⟩ := secondAligned.replay u eligible
  obtain ⟨s, hs, source, mappedS⟩ := firstAligned.replay t (shared ▸ mid)
  exact ⟨s, by rw [ht]; exact hs, source, (congrArg second.transport.mapTriple mappedS).trans mappedT⟩

/-- External source soundness and target coverage suffice for a legal selected replay. -/
theorem Alignment.replay_legal {experiment : Experiment S T} {select : T.Triple → Option S.Triple}
    (aligned : experiment.Alignment select) {SourceLegal : S.Triple → Prop} {TargetLegal : T.Triple → Prop}
    (sourceSound : ∀ s, experiment.source.Eligible s → SourceLegal s)
    (targetComplete : ∀ t, TargetLegal t → experiment.target.Eligible t)
    (t : T.Triple) (legal : TargetLegal t) :
    ∃ s, select t = some s ∧ SourceLegal s ∧ experiment.transport.mapTriple s = t := by
  obtain ⟨s, selected, source, mapped⟩ := aligned.replay t (targetComplete t legal)
  exact ⟨s, selected, sourceSound s source, mapped⟩

end Experiment

end Minerva.Verification.FiniteReceiptAlignment

/-- info: 'Minerva.Verification.FiniteReceiptAlignment.Transport.mapTriple_caller' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.FiniteReceiptAlignment.Transport.mapTriple_caller

/-- info: 'Minerva.Verification.FiniteReceiptAlignment.Table.mem_join_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.FiniteReceiptAlignment.Table.mem_join_iff

/-- info: 'Minerva.Verification.FiniteReceiptAlignment.Experiment.forwardCheck_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.FiniteReceiptAlignment.Experiment.forwardCheck_iff

/-- info: 'Minerva.Verification.FiniteReceiptAlignment.Experiment.replayCheck_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.FiniteReceiptAlignment.Experiment.replayCheck_iff

/-- info: 'Minerva.Verification.FiniteReceiptAlignment.Experiment.check_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.FiniteReceiptAlignment.Experiment.check_iff

/-- info: 'Minerva.Verification.FiniteReceiptAlignment.Experiment.Alignment.exact' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.FiniteReceiptAlignment.Experiment.Alignment.exact

/-- info: 'Minerva.Verification.FiniteReceiptAlignment.Experiment.Alignment.replay_comp' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.FiniteReceiptAlignment.Experiment.Alignment.replay_comp

/-- info: 'Minerva.Verification.FiniteReceiptAlignment.Experiment.Alignment.replay_legal' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.FiniteReceiptAlignment.Experiment.Alignment.replay_legal
