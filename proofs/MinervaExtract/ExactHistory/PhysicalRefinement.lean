import ExactHistory.PhysicalValidation

/-! Accepted tables determine their physical interpretation, including every identity. -/

namespace ExactHistory.Physical

open Aeneas Aeneas.Std Result exact_history physical MinervaOrder

def space (tables : Tables) : IdentitySpace where
  outputs := Slice.len tables.outputs
  inputs := Slice.len tables.inputs
  events := Slice.len tables.events

theorem identity_space (raw : physical.Configuration) :
    raw.identity_space = ok (space raw.tables) := rfl

def birth (n : ℕ) (b : Birth) (valid : BirthValid n b) : Option (Fin n) :=
  match b with
  | .Seed => none
  | .Event event => some ⟨event.val, valid⟩

def selected (outputs inputs : Slice Endpoint) (s : Selection)
    (valid : SelectionValid outputs inputs s) : Option (Fin outputs.val.length × Fin inputs.val.length) :=
  match s with
  | .Silent => none
  | .Pair o i => some (⟨o.val, by obtain ⟨ho, _, _⟩ := valid; exact ho⟩,
      ⟨i.val, by obtain ⟨_, hi, _⟩ := valid; exact hi⟩)

theorem selected_values (outputs inputs : Slice Endpoint) (s : Selection)
    (valid : SelectionValid outputs inputs s) {o : Fin outputs.val.length} {i : Fin inputs.val.length}
    (chosen : selected outputs inputs s valid = some (o, i)) :
    ∃ ro ri, s = .Pair ro ri ∧ ro.val = o.val ∧ ri.val = i.val := by
  cases s with
  | Silent => cases chosen
  | Pair ro ri =>
      obtain ⟨ho, hi⟩ := Prod.mk.inj (Option.some.inj chosen)
      exact ⟨ro, ri, rfl, congrArg Fin.val ho, congrArg Fin.val hi⟩

theorem selected_complementary (outputs inputs : Slice Endpoint) (s : Selection)
    (valid : SelectionValid outputs inputs s) {o : Fin outputs.val.length} {i : Fin inputs.val.length}
    (chosen : selected outputs inputs s valid = some (o, i)) :
    outputs.val[o.val].subject = inputs.val[i.val].subject := by
  obtain ⟨ro, ri, same, ho, hi⟩ := selected_values outputs inputs s valid chosen
  subst s
  obtain ⟨hro, hri, complementary⟩ := valid
  simpa only [ho, hi] using complementary

private theorem selected_unique (tables : Tables) (valid : Valid tables)
    (b c : Fin tables.events.val.length)
    {o p : Fin tables.outputs.val.length} {i j : Fin tables.inputs.val.length}
    (left : selected tables.outputs tables.inputs tables.events.val[b.val]
      (valid.2.2.1 _ (List.getElem_mem b.isLt)) = some (o, i))
    (right : selected tables.outputs tables.inputs tables.events.val[c.val]
      (valid.2.2.1 _ (List.getElem_mem c.isLt)) = some (p, j))
    (shared : o = p ∨ i = j) : b = c := by
  obtain ⟨ro, ri, hb, ho, hi⟩ := selected_values _ _ _ _ left
  obtain ⟨so, si, hc, hp, hj⟩ := selected_values _ _ _ _ right
  have shared_raw : ro = so ∨ ri = si := by
    rcases shared with same | same
    · exact Or.inl (UScalar.eq_of_val_eq (ho.trans ((congrArg Fin.val same).trans hp.symm)))
    · exact Or.inr (UScalar.eq_of_val_eq (hi.trans ((congrArg Fin.val same).trans hj.symm)))
  by_contra different
  have hne : b.val ≠ c.val := fun same => different (Fin.ext same)
  rcases lt_or_gt_of_ne hne with before | after
  · have distinct := valid.2.2.2.1 b c before
    simp only [hb, hc, Distinct] at distinct
    exact shared_raw.elim distinct.1 distinct.2
  · have distinct := valid.2.2.2.1 c b after
    simp only [hb, hc, Distinct] at distinct
    exact shared_raw.elim (fun h => distinct.1 h.symm) (fun h => distinct.2 h.symm)

def configuration (tables : Tables) (valid : Valid tables) :
    CommunicationHistory.Configuration (Fin (space tables).outputs.val) (Fin (space tables).inputs.val)
      (Fin (space tables).events.val) Std.Usize where
  outputSubject o := tables.outputs.val[o.val].subject
  inputSubject i := tables.inputs.val[i.val].subject
  outputBirth o := birth tables.events.val.length tables.outputs.val[o.val].birth
    (valid.1 _ (List.getElem_mem o.isLt))
  inputBirth i := birth tables.events.val.length tables.inputs.val[i.val].birth
    (valid.2.1 _ (List.getElem_mem i.isLt))
  selected b := selected tables.outputs tables.inputs tables.events.val[b.val]
    (valid.2.2.1 _ (List.getElem_mem b.isLt))
  prerequisites b := Finset.univ.filter fun a => ∃ edge ∈ tables.prerequisites.val,
    edge.before.val = a.val ∧ edge.after.val = b.val
  complementary b _ _ chosen := selected_complementary _ _ _ _ chosen
  output_once b c _ _ _ left right := selected_unique tables valid b c left right (Or.inl rfl)
  input_once b c _ _ _ left right := selected_unique tables valid b c left right (Or.inr rfl)

theorem prerequisites (tables : Tables) (valid : Valid tables)
    (a b : Fin tables.events.val.length) :
    a ∈ (configuration tables valid).prerequisites b ↔ ∃ edge ∈ tables.prerequisites.val,
      edge.before.val = a.val ∧ edge.after.val = b.val := by
  change a ∈ Finset.univ.filter (fun e : Fin tables.events.val.length =>
    ∃ edge ∈ tables.prerequisites.val, edge.before.val = e.val ∧ edge.after.val = b.val) ↔ _
  exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ a))

theorem check_valid {tables : Tables} {budget : Std.Usize} {raw : physical.Configuration}
    {remaining : Std.Usize} (accepted : Tables.check tables budget = ok (.Ok (raw, remaining))) :
    raw.tables = tables ∧ Valid raw.tables ∧ work tables + remaining.val = budget.val := by
  obtain ⟨r, hr, hp⟩ := check tables budget
  have same := Result.ok.inj (hr.symm.trans accepted)
  subst r
  exact ⟨hp.1, hp.1 ▸ hp.2.1, hp.2.2⟩

theorem record_interpretation {tables : Tables} {budget : Std.Usize} {raw : physical.Configuration}
    {remaining : Std.Usize} (accepted : Tables.check tables budget = ok (.Ok (raw, remaining)))
    (facts : Slice exact_history.Fact) (fact_budget : Std.Usize)
    {record : exact_history.Checked} {rest : Std.Usize}
    (checked : IdentitySpace.check_facts (space raw.tables) facts fact_budget = ok (.Ok (record, rest))) :
    ∃ valid : Valid raw.tables, ∃! ledger,
      Communication.Represents (space raw.tables) (configuration raw.tables valid) record ledger := by
  have valid := (check_valid accepted).2.1
  exact ⟨valid, Communication.check_interpretation (space raw.tables)
    (configuration raw.tables valid) facts fact_budget checked⟩

end ExactHistory.Physical

/-- info: 'ExactHistory.Physical.identity_space' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Physical.identity_space

/-- info: 'ExactHistory.Physical.selected_values' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ExactHistory.Physical.selected_values

/-- info: 'ExactHistory.Physical.selected_complementary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Physical.selected_complementary

/-- info: 'ExactHistory.Physical.prerequisites' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Physical.prerequisites

/-- info: 'ExactHistory.Physical.check_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Physical.check_valid

/-- info: 'ExactHistory.Physical.record_interpretation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Physical.record_interpretation
