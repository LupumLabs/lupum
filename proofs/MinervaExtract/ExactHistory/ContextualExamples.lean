import ExactHistory.Contextual

namespace ExactHistory.Contextual.Examples

open Aeneas Aeneas.Std Result exact_history physical MinervaOrder

def tables : Tables where
  outputs := ⟨[⟨0#usize, .Event 0#usize⟩, ⟨0#usize, .Event 1#usize⟩,
    ⟨0#usize, .Event 2#usize⟩], by scalar_tac⟩
  inputs := ⟨[⟨0#usize, .Seed⟩], by scalar_tac⟩
  events := ⟨List.replicate 3 .Silent, by scalar_tac⟩
  prerequisites := ⟨[], by simp⟩

theorem tables_valid : Physical.Valid tables := by
  simp [Physical.Valid, tables, Physical.BirthValid, Physical.SelectionValid,
    Physical.Distinct, Physical.EdgeValid]
  intro a b
  fin_cases a <;> fin_cases b <;> simp

def source : Source tables tables_valid where
  contextOutputs := 0
  subject _ := 0#usize
  context := CommunicationHistory.Contextual.probe 0#usize
  indexing := {
    index := finSumFinEquiv
    outputSubject := by
      intro output
      rcases output with event | impossible
      · fin_cases event <;> rfl
      · exact Fin.elim0 impossible
    outputBirth := by
      intro output
      rcases output with event | impossible
      · fin_cases event <;> rfl
      · exact Fin.elim0 impossible
    inputSubject := by funext i; fin_cases i; rfl
    inputBirth := by funext i; fin_cases i; rfl
    selected := by intro b; fin_cases b <;> rfl
    prerequisites := by
      funext b
      ext a
      simp [Physical.configuration, tables, CommunicationHistory.Contextual.assembly] }

theorem table_checker_accepts :
    Tables.check tables 10#usize = ok (.Ok (⟨tables⟩, 0#usize)) := by
  obtain ⟨r, hr, hp⟩ := Physical.check tables 10#usize
  cases r with
  | Err error => exact False.elim (hp ⟨tables_valid, by decide⟩)
  | Ok pair =>
      obtain ⟨configuration, remaining⟩ := pair
      have same : configuration = ⟨tables⟩ := by cases configuration; cases hp.1; rfl
      have rest : remaining = 0#usize := by
        apply UScalar.eq_of_val_eq
        have cost : Physical.work tables = 10 := by decide
        have := hp.2.2
        rw [cost] at this
        scalar_tac
      simpa only [same, rest] using hr

def facts (first : Std.Usize) : Slice exact_history.Fact :=
  ⟨[.Offer (.Pair 0#usize 0#usize) (.Event 0#usize),
    .Offer (.OutputSite 0#usize) (.Event 0#usize),
    .Offer (.Pair 1#usize 0#usize) (.Event 1#usize),
    .Offer (.OutputSite 1#usize) (.Event 1#usize),
    .Offer (.Pair 2#usize 0#usize) (.Event 2#usize),
    .Offer (.OutputSite 2#usize) (.Event 2#usize),
    .Offer (.InputSite 0#usize) (.Event first)], by scalar_tac⟩

def left : source.Record Finset.univ where
  raw := ⟨facts 0#usize⟩
  word := (show List (Fin 3) from [0, 1, 2])
  unique := by decide
  support := by decide
  faithful := by
    unfold Source.Encodes Communication.Represents
    decide

def sameHead : source.Record Finset.univ where
  raw := ⟨facts 0#usize⟩
  word := (show List (Fin 3) from [0, 2, 1])
  unique := by decide
  support := by decide
  faithful := by
    unfold Source.Encodes Communication.Represents
    decide

def differentHead : source.Record Finset.univ where
  raw := ⟨facts 1#usize⟩
  word := (show List (Fin 3) from [1, 0, 2])
  unique := by decide
  support := by decide
  faithful := by
    unfold Source.Encodes Communication.Represents
    decide

theorem generated_facts_accept :
    IdentitySpace.check_facts (Physical.space tables) (facts 0#usize) 7#usize =
      ok (.Ok (⟨facts 0#usize⟩, 0#usize)) :=
  source.check_encoded left.word (facts 0#usize) 7#usize 0#usize left.faithful (by decide)

private theorem generated_comparison {tables : Tables} {valid : Physical.Valid tables}
    (model : Source tables valid) {done : Finset (Fin (Physical.space tables).events.val)}
    (a b : model.Record done) (budget : Std.Usize) (answer : Bool)
    (heads : decide (CommunicationHistory.Contextual.heads model.subject model.context a.word =
      CommunicationHistory.Contextual.heads model.subject model.context b.word) = answer)
    (work : comparisonWork a.raw.facts.val b.raw.facts.val = budget.val) :
    exact_history.Checked.equal_facts a.raw b.raw budget = ok (.Ok (answer, 0#usize)) := by
  obtain ⟨r, hr, hp⟩ := model.comparison a b budget
  simp only [work, le_refl, ite_true, heads, Nat.sub_self] at hp
  cases r with
  | Err error => cases hp
  | Ok pair =>
      have same : pair.1 = answer ∧ pair.2.val = 0 := by simpa only [erase, Except.ok.injEq,
        Prod.mk.injEq] using hp
      have rest : pair.2 = 0#usize := UScalar.eq_of_val_eq same.2
      have pairEq : pair = (answer, 0#usize) := Prod.ext same.1 rest
      simpa only [pairEq] using hr

theorem generated_same_head :
    exact_history.Checked.equal_facts left.raw sameHead.raw 112#usize =
      ok (.Ok (true, 0#usize)) :=
  generated_comparison source left sameHead 112#usize true (by decide) (by decide)

theorem generated_different_head :
    exact_history.Checked.equal_facts left.raw differentHead.raw 112#usize =
      ok (.Ok (false, 0#usize)) :=
  generated_comparison source left differentHead 112#usize false (by decide) (by decide)

theorem generated_exhaustion :
    exact_history.Checked.equal_facts left.raw differentHead.raw 111#usize =
      ok (.Err .WorkBudget) := by
  obtain ⟨r, hr, hp⟩ := source.comparison left differentHead 111#usize
  have insufficient : ¬comparisonWork left.raw.facts.val differentHead.raw.facts.val ≤
      (111#usize).val := by decide
  simp only [insufficient, ite_false] at hp
  cases r with
  | Err error =>
      have same : error = .WorkBudget := Except.error.inj hp
      simpa only [same] using hr
  | Ok pair => cases hp

namespace Seeded

def tables : Tables := { Examples.tables with
  outputs := ⟨[⟨0#usize, .Seed⟩, ⟨0#usize, .Event 1#usize⟩,
    ⟨0#usize, .Event 2#usize⟩, ⟨0#usize, .Event 0#usize⟩], by scalar_tac⟩ }

theorem tables_valid : Physical.Valid tables := by
  simp [Physical.Valid, tables, Examples.tables, Physical.BirthValid, Physical.SelectionValid,
    Physical.Distinct, Physical.EdgeValid]
  intro a b
  fin_cases a <;> fin_cases b <;> simp

def source : Source tables tables_valid where
  contextOutputs := 1
  subject _ := 0#usize
  context := ⟨fun _ => 0#usize, fun _ => 0#usize⟩
  indexing := {
    index := finSumFinEquiv.trans (Equiv.swap (0 : Fin 4) 3)
    outputSubject := by
      intro output
      rcases output with event | seed
      · fin_cases event <;> rfl
      · fin_cases seed; rfl
    outputBirth := by
      intro output
      rcases output with event | seed
      · fin_cases event <;> rfl
      · fin_cases seed; rfl
    inputSubject := by funext i; fin_cases i; rfl
    inputBirth := by funext i; fin_cases i; rfl
    selected := by intro b; fin_cases b <;> rfl
    prerequisites := by
      funext b
      ext a
      simp [Physical.configuration, tables, Examples.tables, CommunicationHistory.Contextual.assembly] }

theorem table_checker_accepts :
    ∃ configuration remaining, Tables.check tables 11#usize = ok (.Ok (configuration, remaining)) :=
  (Physical.check_accepts_iff tables 11#usize).mpr ⟨tables_valid, by decide⟩

def facts : Slice exact_history.Fact :=
  ⟨[.Offer (.Pair 0#usize 0#usize) .Seed,
    .Offer (.OutputSite 0#usize) .Seed,
    .Offer (.InputSite 0#usize) .Seed,
    .Offer (.Pair 3#usize 0#usize) (.Event 0#usize),
    .Offer (.OutputSite 3#usize) (.Event 0#usize),
    .Offer (.Pair 1#usize 0#usize) (.Event 1#usize),
    .Offer (.OutputSite 1#usize) (.Event 1#usize),
    .Offer (.Pair 2#usize 0#usize) (.Event 2#usize),
    .Offer (.OutputSite 2#usize) (.Event 2#usize)], by scalar_tac⟩

def left : source.Record Finset.univ where
  raw := ⟨facts⟩
  word := (show List (Fin 3) from [0, 1, 2])
  unique := by decide
  support := by decide
  faithful := by
    unfold Source.Encodes Communication.Represents
    decide

def differentHead : source.Record Finset.univ where
  raw := ⟨facts⟩
  word := (show List (Fin 3) from [1, 0, 2])
  unique := by decide
  support := by decide
  faithful := by
    unfold Source.Encodes Communication.Represents
    decide

theorem generated_facts_accept :
    IdentitySpace.check_facts (Physical.space tables) facts 9#usize =
      ok (.Ok (⟨facts⟩, 0#usize)) :=
  source.check_encoded left.word facts 9#usize 0#usize left.faithful (by decide)

theorem generated_seeded_compression :
    exact_history.Checked.equal_facts left.raw differentHead.raw 180#usize =
      ok (.Ok (true, 0#usize)) :=
  generated_comparison source left differentHead 180#usize true (by decide) (by decide)

end Seeded

end ExactHistory.Contextual.Examples

/-- info: 'ExactHistory.Contextual.Examples.tables_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Contextual.Examples.tables_valid

/-- info: 'ExactHistory.Contextual.Examples.table_checker_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Contextual.Examples.table_checker_accepts

/-- info: 'ExactHistory.Contextual.Examples.generated_facts_accept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Contextual.Examples.generated_facts_accept

/-- info: 'ExactHistory.Contextual.Examples.generated_same_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Contextual.Examples.generated_same_head

/-- info: 'ExactHistory.Contextual.Examples.generated_different_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Contextual.Examples.generated_different_head

/-- info: 'ExactHistory.Contextual.Examples.generated_exhaustion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Contextual.Examples.generated_exhaustion

/-- info: 'ExactHistory.Contextual.Examples.Seeded.tables_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Contextual.Examples.Seeded.tables_valid

/-- info: 'ExactHistory.Contextual.Examples.Seeded.table_checker_accepts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Contextual.Examples.Seeded.table_checker_accepts

/-- info: 'ExactHistory.Contextual.Examples.Seeded.generated_facts_accept' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Contextual.Examples.Seeded.generated_facts_accept

/-- info: 'ExactHistory.Contextual.Examples.Seeded.generated_seeded_compression' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Contextual.Examples.Seeded.generated_seeded_compression
