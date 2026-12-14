import ExactHistory.ReplayExecution
import MinervaOrder.CommunicationOrder

/-! Checked words use the canonical event identities of their validated tables. -/

namespace ExactHistory.Replay

open Aeneas Aeneas.Std Result exact_history physical MinervaOrder CommunicationHistory Configuration

abbrev Event (tables : Tables) := Fin (Physical.space tables).events.val

def encode (tables : Tables) (word : List (Event tables)) : List Std.Usize :=
  word.map Communication.index

private theorem member_index {n : Std.Usize} (word : List (Fin n.val)) (event : Fin n.val) :
    Communication.index event ∈ word.map Communication.index ↔ event ∈ word := by
  constructor
  · intro member
    obtain ⟨original, member, same⟩ := List.mem_map.mp member
    exact Communication.index_injective same ▸ member
  · intro member
    exact List.mem_map.mpr ⟨event, member, rfl⟩

theorem born_encoded (tables : Tables) (word : List (Event tables)) (b : Birth)
    (valid : Physical.BirthValid tables.events.val.length b) :
    Born (encode tables word) b ↔ born word.toFinset (Physical.birth tables.events.val.length b valid) := by
  cases b with
  | Seed => simp [Born, born, Physical.birth]
  | Event event =>
      let id : Event tables := ⟨event.val, valid⟩
      have same : Communication.index id = event := Communication.index_back (n := (Physical.space tables).events) event valid
      change event ∈ word.map Communication.index ↔ id ∈ word.toFinset
      rw [← same, member_index]
      simp

theorem prerequisites_encoded (tables : Tables) (valid : Physical.Valid tables)
    (word : List (Event tables)) (event : Event tables) :
    (∀ edge ∈ tables.prerequisites.val, edge.after = Communication.index event →
      edge.before ∈ encode tables word) ↔
      (Physical.configuration tables valid).prerequisites event ⊆ word.toFinset := by
  constructor
  · intro all before member
    obtain ⟨edge, member, first, last⟩ := (Physical.prerequisites tables valid before event).mp member
    have last_eq : edge.after = Communication.index event := UScalar.eq_of_val_eq (by simpa using last)
    have first_eq : edge.before = Communication.index before := UScalar.eq_of_val_eq (by simpa using first)
    have prior := all edge member last_eq
    rw [first_eq] at prior
    exact List.mem_toFinset.mpr ((member_index word before).mp prior)
  · intro all edge member same
    have bound := (valid.2.2.2.2 edge member).1
    let before : Event tables := ⟨edge.before.val, bound⟩
    have prior : before ∈ (Physical.configuration tables valid).prerequisites event :=
      (Physical.prerequisites tables valid before event).mpr
        ⟨edge, member, rfl, by simpa using congrArg UScalar.val same⟩
    have encoded := (member_index word before).mpr (List.mem_toFinset.mp (all prior))
    simpa [encode, before] using encoded

private theorem selected_born (outputs inputs : Slice Endpoint) (history : List Std.Usize)
    (selection : Selection) (valid : Physical.SelectionValid outputs inputs selection) :
    SelectedBorn outputs.val inputs.val history selection ↔
      match Physical.selected outputs inputs selection valid with
      | none => True
      | some (o, i) => Born history outputs.val[o.val].birth ∧ Born history inputs.val[i.val].birth := by
  cases selection with
  | Silent => rfl
  | Pair output input =>
      obtain ⟨ho, hi, _⟩ := valid
      simp [SelectedBorn, Physical.selected, ho, hi]

theorem step_encoded (tables : Tables) (valid : Physical.Valid tables)
    (word : List (Event tables)) (event : Event tables) :
    LegalStep tables (encode tables word) (Communication.index event) ↔
      (Physical.configuration tables valid).Enabled word.toFinset event := by
  let C := Physical.configuration tables valid
  have raw : LegalStep tables (encode tables word) (Communication.index event) ↔
      event ∉ word.toFinset ∧ C.prerequisites event ⊆ word.toFinset ∧
        SelectedBorn tables.outputs.val tables.inputs.val (encode tables word) tables.events.val[event.val] := by
    constructor
    · rintro ⟨_, fresh, deps, selected⟩
      exact ⟨fun h => fresh ((member_index word event).mpr (List.mem_toFinset.mp h)),
        (prerequisites_encoded tables valid word event).mp deps, selected⟩
    · rintro ⟨fresh, deps, selected⟩
      exact ⟨event.isLt, fun h => fresh (List.mem_toFinset.mpr ((member_index word event).mp h)),
        (prerequisites_encoded tables valid word event).mpr deps, selected⟩
  rw [raw]
  erw [selected_born _ _ _ _ (valid.2.2.1 _ (List.getElem_mem event.isLt))]
  have chosen_raw : Physical.selected tables.outputs tables.inputs tables.events.val[event.val]
      (valid.2.2.1 _ (List.getElem_mem event.isLt)) = C.selected event := rfl
  erw [chosen_raw]
  change _ ↔ C.Enabled word.toFinset event
  rw [Configuration.Enabled]
  cases chosen : C.selected event with
  | none => rfl
  | some pair =>
      rcases pair with ⟨o, i⟩
      have output_born : Born (encode tables word) tables.outputs.val[o.val].birth ↔
          born word.toFinset (C.outputBirth o) :=
        born_encoded tables word _ (valid.1 _ (List.getElem_mem o.isLt))
      have input_born : Born (encode tables word) tables.inputs.val[i.val].birth ↔
          born word.toFinset (C.inputBirth i) :=
        born_encoded tables word _ (valid.2.1 _ (List.getElem_mem i.isLt))
      simp only [output_born, input_born, C.selected_pair_available chosen]
      tauto

theorem legal_bound (tables : Tables) (word : List Std.Usize) (legal : Legal tables word)
    (event : Std.Usize) (member : event ∈ word) : event.val < tables.events.val.length := by
  obtain ⟨position, inside, same⟩ := List.getElem_of_mem member
  have checked := legal position inside
  rw [same] at checked
  exact checked.1

def decode (tables : Tables) (word : List Std.Usize) (legal : Legal tables word) : List (Event tables) :=
  word.attach.map fun event => ⟨event.val.val, legal_bound tables word legal event.val event.property⟩

theorem encode_decode (tables : Tables) (word : List Std.Usize) (legal : Legal tables word) :
    encode tables (decode tables word legal) = word := by
  simp [encode, decode, List.map_map, Communication.index_back]

theorem replay_encoded (tables : Tables) (valid : Physical.Valid tables) (word : List (Event tables))
    (legal : Legal tables (encode tables word)) :
    ∃ ledger, (Physical.configuration tables valid).replay word
      (Physical.configuration tables valid).initial = some (word.toFinset, ledger) := by
  let C := Physical.configuration tables valid
  have enabled (position : ℕ) (inside : position < word.length) :
      C.Enabled (word.take position).toFinset word[position] := by
    apply (step_encoded tables valid (word.take position) word[position]).mp
    have checked := legal position (by simpa [encode] using inside)
    simpa [encode] using checked
  have prefixes (n : ℕ) : n ≤ word.length →
      ∃ ledger, C.replay (word.take n) C.initial = some ((word.take n).toFinset, ledger) := by
    induction n with
    | zero =>
        intro _
        exact ⟨C.initialLedger, rfl⟩
    | succ n ih =>
        intro bound
        have inside : n < word.length := by omega
        obtain ⟨ledger, replayed⟩ := ih (by omega)
        rw [List.take_succ_eq_append_getElem inside, C.replay_append, replayed]
        simp only [Option.bind_some, Configuration.replay, if_pos (enabled n inside)]
        refine ⟨C.update (word.take n).toFinset ledger word[n], ?_⟩
        simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.union_insert, Finset.union_empty]
  simpa using prefixes word.length (Nat.le_refl _)

theorem accepted_execution (configuration : physical.Configuration)
    (valid : Physical.Valid configuration.tables) (word : Slice Std.Usize) (budget : Std.Usize)
    {checked : replay.CheckedReplay} {remaining : Std.Usize}
    (accepted : replay.CheckedReplay.check configuration word budget = ok (.Ok (checked, remaining))) :
    ∃ events : List (Event configuration.tables),
      encode configuration.tables events = checked.word.val ∧
      ∃ ledger, (Physical.configuration configuration.tables valid).replay events
        (Physical.configuration configuration.tables valid).initial = some (events.toFinset, ledger) := by
  obtain ⟨r, hr, hp⟩ := check configuration valid word budget
  have same := Result.ok.inj (hr.symm.trans accepted)
  subst r
  let events := decode configuration.tables word.val hp.2.1
  have encoded : encode configuration.tables events = word.val := encode_decode _ _ _
  refine ⟨events, hp.1 ▸ encoded, replay_encoded configuration.tables valid events ?_⟩
  simpa only [encoded] using hp.2.1

end ExactHistory.Replay

/-- info: 'ExactHistory.Replay.born_encoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Replay.born_encoded

/-- info: 'ExactHistory.Replay.prerequisites_encoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Replay.prerequisites_encoded

/-- info: 'ExactHistory.Replay.step_encoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Replay.step_encoded

/-- info: 'ExactHistory.Replay.legal_bound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ExactHistory.Replay.legal_bound

/-- info: 'ExactHistory.Replay.encode_decode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Replay.encode_decode

/-- info: 'ExactHistory.Replay.replay_encoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Replay.replay_encoded

/-- info: 'ExactHistory.Replay.accepted_execution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.Replay.accepted_execution
