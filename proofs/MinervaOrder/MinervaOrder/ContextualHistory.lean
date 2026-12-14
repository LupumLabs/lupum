import MinervaOrder.CommunicationBaseline

/-!
# Idle contextual histories of independent activations

The component activates one output per event on a publicly usable subject.
Context endpoints are present at the episode seed and never execute. Their
continuations are outside this model. Subjects and occurrence identities are
fixed throughout each comparison.
-/

namespace MinervaOrder.CommunicationHistory.Contextual

variable {E O I Name : Type*}

structure Context (O I Name : Type*) where
  outputSubject : O → Name
  inputSubject : I → Name

def assembly (subject : E → Name) (context : Context O I Name) :
    Configuration (E ⊕ O) I E Name where
  outputSubject := Sum.elim subject context.outputSubject
  inputSubject := context.inputSubject
  outputBirth := Sum.elim some (fun _ => none)
  inputBirth _ := none
  selected _ := none
  prerequisites _ := ∅
  complementary := by simp
  output_once := by simp
  input_once := by simp

variable (subject : E → Name) (context : Context O I Name)

@[simp] theorem component_pair (done : Finset E) (e : E) (i : I) :
    (assembly subject context).pairAvailable done (.inl e) i ↔
      e ∈ done ∧ subject e = context.inputSubject i := by
  simp [Configuration.pairAvailable, Configuration.activeOutput, Configuration.activeInput,
    Configuration.born, assembly]

@[simp] theorem context_pair (done : Finset E) (o : O) (i : I) :
    (assembly subject context).pairAvailable done (.inr o) i ↔
      context.outputSubject o = context.inputSubject i := by
  simp [Configuration.pairAvailable, Configuration.activeOutput, Configuration.activeInput,
    Configuration.born, assembly]

@[simp] theorem component_site (done : Finset E) (e : E) :
    (assembly subject context).Available done (.site (.inl (.inl e))) ↔
      e ∈ done ∧ ∃ i, subject e = context.inputSubject i := by
  simp [Configuration.Available]

@[simp] theorem context_site (done : Finset E) (o : O) :
    (assembly subject context).Available done (.site (.inl (.inr o))) ↔
      ∃ i, context.outputSubject o = context.inputSubject i := by
  simp [Configuration.Available]

variable [DecidableEq E] [DecidableEq O] [DecidableEq I] [DecidableEq Name]
variable [Fintype E] [Fintype O] [Fintype I]

def partners (i : I) : Finset E := Finset.univ.filter fun e => subject e = context.inputSubject i

def Seeded (i : I) : Prop := ∃ o, context.outputSubject o = context.inputSubject i

instance (i : I) : Decidable (Seeded context i) :=
  inferInstanceAs (Decidable (∃ _, _))

omit [DecidableEq E] [DecidableEq O] [DecidableEq I] [Fintype O] [Fintype I] in
@[simp] theorem input_site (done : Finset E) (i : I) :
    (assembly subject context).Available done (.site (.inr i)) ↔
      Seeded context i ∨ ∃ e ∈ partners subject context i, e ∈ done := by
  simp only [Configuration.Available, Sum.exists, component_pair, context_pair]
  simp [Seeded, partners, and_comm, or_comm]

theorem available_mono {lower upper : Finset E} (included : lower ⊆ upper) :
    (assembly subject context).available lower ⊆ (assembly subject context).available upper := by
  intro u hu
  simp only [Configuration.mem_available] at *
  cases u with
  | pair o i =>
      cases o <;> simp only [Configuration.Available, component_pair, context_pair] at *
      exacts [⟨included hu.1, hu.2⟩, hu]
  | site e =>
      cases e with
      | inl o =>
          cases o <;> simp only [component_site, context_site] at *
          exacts [⟨included hu.1, hu.2⟩, hu]
      | inr i =>
          simp only [input_site] at *
          rcases hu with seed | ⟨e, he, hd⟩
          · exact Or.inl seed
          · exact Or.inr ⟨e, he, included hd⟩

def fixedFacts (done : Finset E) : Ledger (assembly subject context) :=
  (done.biUnion fun e =>
    (Finset.univ.filter fun i => subject e = context.inputSubject i).image fun i =>
      .offer (.pair (.inl e) i) (some e)) ∪
  ((done.filter fun e => ∃ i, subject e = context.inputSubject i).image fun e =>
    .offer (.site (.inl (.inl e))) (some e))

def heads (word : List E) (i : I) : Option E :=
  if Seeded context i then none else HistoryFibers.first word (partners subject context i)

def receiverFacts (word : List E) : Ledger (assembly subject context) :=
  Finset.univ.biUnion fun i : I =>
    (heads subject context word i).toFinset.image fun b => .offer (.site (.inr i)) (some b)

def record (word : List E) : Ledger (assembly subject context) :=
  (assembly subject context).initialLedger ∪ fixedFacts subject context word.toFinset ∪
    receiverFacts subject context word

@[simp] theorem record_component_pair (word : List E) (e : E) (i : I) (b : Option E) :
    .offer (.pair (.inl e) i) b ∈ record subject context word ↔
      e ∈ word ∧ subject e = context.inputSubject i ∧ b = some e := by
  simp [record, fixedFacts, receiverFacts, Configuration.initialLedger,
    Configuration.Available, eq_comm, and_comm]

@[simp] theorem record_context_pair (word : List E) (o : O) (i : I) (b : Option E) :
    .offer (.pair (.inr o) i) b ∈ record subject context word ↔
      context.outputSubject o = context.inputSubject i ∧ b = none := by
  simp [record, fixedFacts, receiverFacts, Configuration.initialLedger,
    Configuration.Available, eq_comm, and_comm]

@[simp] theorem record_component_site (word : List E) (e : E) (b : Option E) :
    .offer (.site (.inl (.inl e))) b ∈ record subject context word ↔
      e ∈ word ∧ (∃ i, subject e = context.inputSubject i) ∧ b = some e := by
  simp [record, fixedFacts, receiverFacts, Configuration.initialLedger,
    eq_comm, and_left_comm, and_comm]

@[simp] theorem record_context_site (word : List E) (o : O) (b : Option E) :
    .offer (.site (.inl (.inr o))) b ∈ record subject context word ↔
      (∃ i, context.outputSubject o = context.inputSubject i) ∧ b = none := by
  simp [record, fixedFacts, receiverFacts, Configuration.initialLedger, eq_comm, and_comm]

@[simp] theorem record_input_seed (word : List E) (i : I) :
    .offer (.site (.inr i)) none ∈ record subject context word ↔ Seeded context i := by
  simp [record, fixedFacts, receiverFacts, Configuration.initialLedger]

@[simp] theorem record_input_event (word : List E) (i : I) (b : E) :
    .offer (.site (.inr i)) (some b) ∈ record subject context word ↔
      heads subject context word i = some b := by
  simp [record, fixedFacts, receiverFacts, Configuration.initialLedger, eq_comm]

@[simp] theorem record_loss (word : List E) (u : Opportunity (assembly subject context)) (b : E) :
    .lost u b ∉ record subject context word := by
  simp [record, fixedFacts, receiverFacts, Configuration.initialLedger]

private theorem delta_eq (done : Finset E) (b : E) :
    (assembly subject context).delta done b =
      (((assembly subject context).available (insert b done) \
        (assembly subject context).available done).image fun u => .offer u (some b)) := by
  have gone : (assembly subject context).available done \
      (assembly subject context).available (insert b done) = ∅ :=
    Finset.sdiff_eq_empty_iff_subset.mpr (available_mono subject context (Finset.subset_insert _ _))
  simp [Configuration.delta, gone]

omit [DecidableEq O] [DecidableEq I] [Fintype O] [Fintype I] in
private theorem first_none (word : List E) (i : I) :
    HistoryFibers.first word (partners subject context i) = none ↔
      ¬∃ e ∈ partners subject context i, e ∈ word := by
  simp only [HistoryFibers.first, List.find?_eq_none, decide_eq_true_eq]
  aesop

theorem record_append (word : List E) (b : E) :
    (assembly subject context).update word.toFinset (record subject context word) b =
      record subject context (word ++ [b]) := by
  ext fact
  cases fact with
  | lost u c => simp [Configuration.update, delta_eq]
  | offer u boundary =>
      cases u with
      | pair o i =>
          cases o <;> simp [Configuration.update, delta_eq, Configuration.Available]
          grind
      | site endpoint =>
          cases endpoint with
          | inl o =>
              cases o <;> simp [Configuration.update, delta_eq]
              grind
          | inr i =>
              cases boundary with
              | none => simp [Configuration.update, delta_eq]
              | some c =>
                  by_cases seed : Seeded context i
                  · simp [Configuration.update, delta_eq, heads, seed]
                  · have appended : HistoryFibers.first (word ++ [b]) (partners subject context i) =
                        (HistoryFibers.first word (partners subject context i)).or
                          (HistoryFibers.first [b] (partners subject context i)) := by
                      simp [HistoryFibers.first]
                    simp only [Configuration.update, Finset.mem_union, record_input_event,
                      heads, seed, ite_false, appended]
                    cases h : HistoryFibers.first word (partners subject context i) with
                    | none =>
                        have absent := (first_none subject context word i).mp h
                        simp [delta_eq, seed, HistoryFibers.first, absent]
                        aesop
                    | some a =>
                        have present := (HistoryFibers.first_eq_some_iff word
                          (partners subject context i) a).mp h
                        have available : ∃ e ∈ partners subject context i, e ∈ word :=
                          ⟨a, present.1, present.2.1⟩
                        simp [delta_eq, seed, available]

@[simp] theorem record_nil : record subject context [] = (assembly subject context).initialLedger := by
  simp [record, fixedFacts, receiverFacts, heads, HistoryFibers.first]

theorem replay_record (word : List E) (unique : word.Nodup) :
    (assembly subject context).replay word (assembly subject context).initial =
      some (word.toFinset, record subject context word) := by
  induction word using List.reverseRecOn with
  | nil => simp [Configuration.replay, Configuration.initial]
  | append_singleton word b ih =>
      have facts : word.Nodup ∧ b ∉ word := by
        have split := List.nodup_append.mp unique
        exact ⟨split.1, fun hb => split.2.2 b hb b (by simp) rfl⟩
      rw [Configuration.replay_append, ih facts.1]
      have enabled : (assembly subject context).Enabled word.toFinset b := by
        simp [Configuration.Enabled, assembly, facts.2]
      simp [Configuration.replay, enabled, record_append]

theorem replay_iff_record (word : List E) (q : Finset E × Ledger (assembly subject context)) :
    (assembly subject context).replay word (assembly subject context).initial = some q ↔
      word.Nodup ∧ q = (word.toFinset, record subject context word) := by
  constructor
  · intro h
    exact ⟨((assembly subject context).replay_fresh h).1,
      Option.some.inj (h.symm.trans (replay_record subject context word
        ((assembly subject context).replay_fresh h).1))⟩
  · rintro ⟨unique, rfl⟩
    exact replay_record subject context word unique

theorem replay_invalid_iff (word : List E) :
    (assembly subject context).replay word (assembly subject context).initial = none ↔
      ¬word.Nodup := by
  constructor
  · intro invalid unique
    rw [replay_record subject context word unique] at invalid
    cases invalid
  · intro repeated
    cases result : (assembly subject context).replay word (assembly subject context).initial with
    | none => rfl
    | some q => exact False.elim (repeated ((replay_iff_record subject context word q).mp result).1)

theorem record_eq_iff_heads (left right : List E) (sameEvents : left.toFinset = right.toFinset) :
    record subject context left = record subject context right ↔
      heads subject context left = heads subject context right := by
  constructor
  · intro same
    funext i
    apply Option.ext
    intro b
    simpa only [Option.mem_def, ← record_input_event subject context left i b,
      ← record_input_event subject context right i b] using
      (show (.offer (.site (.inr i)) (some b) ∈ record subject context left ↔
        .offer (.site (.inr i)) (some b) ∈ record subject context right) from by rw [same])
  · intro same
    have receivers : receiverFacts subject context left = receiverFacts subject context right := by
      unfold receiverFacts
      simp only [same]
    simp only [record, sameEvents, receivers]

end MinervaOrder.CommunicationHistory.Contextual

/-- info: 'MinervaOrder.CommunicationHistory.Contextual.component_pair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Contextual.component_pair

/-- info: 'MinervaOrder.CommunicationHistory.Contextual.context_pair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Contextual.context_pair

/-- info: 'MinervaOrder.CommunicationHistory.Contextual.component_site' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Contextual.component_site

/-- info: 'MinervaOrder.CommunicationHistory.Contextual.context_site' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Contextual.context_site

/-- info: 'MinervaOrder.CommunicationHistory.Contextual.input_site' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Contextual.input_site

/-- info: 'MinervaOrder.CommunicationHistory.Contextual.available_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Contextual.available_mono

/-- info: 'MinervaOrder.CommunicationHistory.Contextual.record_component_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Contextual.record_component_pair

/-- info: 'MinervaOrder.CommunicationHistory.Contextual.record_context_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Contextual.record_context_pair

/-- info: 'MinervaOrder.CommunicationHistory.Contextual.record_component_site' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Contextual.record_component_site

/-- info: 'MinervaOrder.CommunicationHistory.Contextual.record_context_site' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Contextual.record_context_site

/-- info: 'MinervaOrder.CommunicationHistory.Contextual.record_input_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Contextual.record_input_seed

/-- info: 'MinervaOrder.CommunicationHistory.Contextual.record_input_event' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Contextual.record_input_event

/-- info: 'MinervaOrder.CommunicationHistory.Contextual.record_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Contextual.record_loss

/-- info: 'MinervaOrder.CommunicationHistory.Contextual.record_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Contextual.record_append

/-- info: 'MinervaOrder.CommunicationHistory.Contextual.record_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Contextual.record_nil

/-- info: 'MinervaOrder.CommunicationHistory.Contextual.replay_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Contextual.replay_record

/-- info: 'MinervaOrder.CommunicationHistory.Contextual.replay_iff_record' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Contextual.replay_iff_record

/-- info: 'MinervaOrder.CommunicationHistory.Contextual.record_eq_iff_heads' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Contextual.record_eq_iff_heads

/-- info: 'MinervaOrder.CommunicationHistory.Contextual.replay_invalid_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Contextual.replay_invalid_iff
