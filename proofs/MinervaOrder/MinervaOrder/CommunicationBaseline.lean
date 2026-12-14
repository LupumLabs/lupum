import MinervaOrder.CommunicationHistory
import MinervaOrder.HistoryFibers

/-!
# Full ledgers of independent first-arrival assemblies

Each family owns a channel and a seed receiver. An activation exposes its
incident outputs; every communication remains pending. Output identities retain
both their channel and activation, including overlapping or repeated families.
-/

namespace MinervaOrder.CommunicationHistory.Baseline

variable {E K : Type*}

abbrev Output (families : K → Finset E) := (k : K) × {e // e ∈ families k}

def assembly (families : K → Finset E) : Configuration (Output families) K E K where
  outputSubject o := o.1
  inputSubject k := k
  outputBirth o := some o.2.1
  inputBirth _ := none
  selected _ := none
  prerequisites _ := ∅
  complementary := by simp
  output_once := by simp
  input_once := by simp

variable (families : K → Finset E)

@[simp] theorem pair_available (done : Finset E) (o : Output families) (k : K) :
    (assembly families).pairAvailable done o k ↔ o.2.1 ∈ done ∧ o.1 = k := by
  simp [Configuration.pairAvailable, Configuration.activeOutput, Configuration.activeInput,
    Configuration.born, assembly]

@[simp] theorem output_available (done : Finset E) (o : Output families) :
    (assembly families).Available done (.site (.inl o)) ↔ o.2.1 ∈ done := by
  simp [Configuration.Available]

@[simp] theorem input_available (done : Finset E) (k : K) :
    (assembly families).Available done (.site (.inr k)) ↔ ∃ e ∈ families k, e ∈ done := by
  simp only [Configuration.Available, pair_available]
  constructor
  · rintro ⟨⟨j, e, he⟩, hd, rfl⟩
    exact ⟨e, he, hd⟩
  · rintro ⟨e, he, hd⟩
    exact ⟨⟨k, e, he⟩, hd, rfl⟩

variable [DecidableEq E] [DecidableEq K] [Fintype K]

theorem available_mono {lower upper : Finset E} (included : lower ⊆ upper) :
    (assembly families).available lower ⊆ (assembly families).available upper := by
  intro u hu
  simp only [Configuration.mem_available] at *
  cases u with
  | pair o k =>
    obtain ⟨hd, hk⟩ := (pair_available families lower o k).mp hu
    exact (pair_available families upper o k).mpr ⟨included hd, hk⟩
  | site e =>
    cases e with
    | inl o =>
      exact (output_available families upper o).mpr
        (included ((output_available families lower o).mp hu))
    | inr k =>
      obtain ⟨e, he, hd⟩ := (input_available families lower k).mp hu
      exact (input_available families upper k).mpr ⟨e, he, included hd⟩

def fixedFacts (done : Finset E) : Ledger (assembly families) :=
  let outputs := Finset.univ.filter fun o : Output families => o.2.1 ∈ done
  (outputs.image fun o => .offer (.pair o o.1) (some o.2.1)) ∪
    (outputs.image fun o => .offer (.site (.inl o)) (some o.2.1))

def receiverFacts (word : List E) : Ledger (assembly families) :=
  Finset.univ.biUnion fun k : K =>
    (HistoryFibers.first word (families k)).toFinset.image fun b =>
      .offer (.site (.inr k)) (some b)

def record (word : List E) : Ledger (assembly families) :=
  fixedFacts families word.toFinset ∪ receiverFacts families word

@[simp] theorem record_pair (word : List E) (o : Output families) (k : K) (b : Option E) :
    .offer (.pair o k) b ∈ record families word ↔
      o.2.1 ∈ word ∧ o.1 = k ∧ b = some o.2.1 := by
  rcases o with ⟨j, e, he⟩
  by_cases hk : k = j
  · subst k
    simp [record, fixedFacts, receiverFacts, eq_comm, and_left_comm, and_comm, he]
  · simp [record, fixedFacts, receiverFacts, eq_comm, and_left_comm, and_comm, hk]

@[simp] theorem record_output (word : List E) (o : Output families) (b : Option E) :
    .offer (.site (.inl o)) b ∈ record families word ↔
      o.2.1 ∈ word ∧ b = some o.2.1 := by
  rcases o with ⟨j, e, he⟩
  simp [record, fixedFacts, receiverFacts, eq_comm, and_comm]

@[simp] theorem record_input (word : List E) (k : K) (b : E) :
    .offer (.site (.inr k)) (some b) ∈ record families word ↔
      HistoryFibers.first word (families k) = some b := by
  simp [record, fixedFacts, receiverFacts, eq_comm]

@[simp] theorem record_seed (word : List E) (u : Opportunity (assembly families)) :
    .offer u none ∉ record families word := by
  simp [record, fixedFacts, receiverFacts]

@[simp] theorem record_loss (word : List E) (u : Opportunity (assembly families)) (b : E) :
    .lost u b ∉ record families word := by
  simp [record, fixedFacts, receiverFacts]

private theorem delta_eq (done : Finset E) (b : E) :
    (assembly families).delta done b =
      (((assembly families).available (insert b done) \ (assembly families).available done).image
        fun u => .offer u (some b)) := by
  have gone : (assembly families).available done \ (assembly families).available (insert b done) = ∅ :=
    Finset.sdiff_eq_empty_iff_subset.mpr (available_mono families (Finset.subset_insert _ _))
  simp [Configuration.delta, gone]

omit [DecidableEq K] [Fintype K] in
private theorem first_none (word : List E) (k : K) :
    HistoryFibers.first word (families k) = none ↔ ¬∃ e ∈ families k, e ∈ word := by
  simp only [HistoryFibers.first, List.find?_eq_none, decide_eq_true_eq]
  aesop

theorem record_append (word : List E) (b : E) :
    (assembly families).update word.toFinset (record families word) b =
      record families (word ++ [b]) := by
  ext fact
  cases fact with
  | lost u c => simp [Configuration.update, delta_eq]
  | offer u boundary =>
    cases boundary with
    | none => simp [Configuration.update, delta_eq]
    | some c =>
      cases u with
      | pair o k =>
        simp [Configuration.update, delta_eq, Configuration.Available]
        grind
      | site endpoint =>
        cases endpoint with
        | inl o =>
          simp [Configuration.update, delta_eq]
          grind
        | inr k =>
          have appended : HistoryFibers.first (word ++ [b]) (families k) =
              (HistoryFibers.first word (families k)).or
                (HistoryFibers.first [b] (families k)) := by
            simp [HistoryFibers.first]
          simp only [Configuration.update, Finset.mem_union, record_input, appended]
          cases h : HistoryFibers.first word (families k) with
          | none =>
            have absent := (first_none families word k).mp h
            simp [delta_eq, HistoryFibers.first, absent]
            aesop
          | some a =>
            have present := (HistoryFibers.first_eq_some_iff word (families k) a).mp h
            have available : ∃ e ∈ families k, e ∈ word := ⟨a, present.1, present.2.1⟩
            simp [delta_eq, available]

@[simp] theorem record_nil : record families [] = ∅ := by
  ext fact
  simp [record, fixedFacts, receiverFacts, HistoryFibers.first]

@[simp] theorem initial_eq : (assembly families).initial = (∅, record families []) := by
  have empty : (assembly families).available ∅ = ∅ := by
    ext u
    cases u with
    | pair o k => simp [Configuration.Available]
    | site e => cases e <;> simp
  simp [Configuration.initial, Configuration.initialLedger, empty]

theorem replay_record (word : List E) (unique : word.Nodup) :
    (assembly families).replay word (assembly families).initial =
      some (word.toFinset, record families word) := by
  induction word using List.reverseRecOn with
  | nil => simp [Configuration.replay]
  | append_singleton word b ih =>
    have facts : word.Nodup ∧ b ∉ word := by
      have split := List.nodup_append.mp unique
      exact ⟨split.1, fun hb => split.2.2 b hb b (by simp) rfl⟩
    rw [Configuration.replay_append, ih facts.1]
    have enabled : (assembly families).Enabled word.toFinset b := by
      simp [Configuration.Enabled, assembly, facts.2]
    simp [Configuration.replay, enabled, record_append]

theorem replay_iff_record (word : List E) (q : Finset E × Ledger (assembly families)) :
    (assembly families).replay word (assembly families).initial = some q ↔
      word.Nodup ∧ q = (word.toFinset, record families word) := by
  constructor
  · intro h
    have unique := ((assembly families).replay_fresh h).1
    exact ⟨unique, Option.some.inj (h.symm.trans (replay_record families word unique))⟩
  · rintro ⟨unique, rfl⟩
    exact replay_record families word unique

theorem record_eq_iff_heads (left right : List E) (sameEvents : left.toFinset = right.toFinset) :
    record families left = record families right ↔
      HistoryFibers.HeadRecord families left = HistoryFibers.HeadRecord families right := by
  constructor
  · intro same
    funext k
    apply Option.ext
    intro b
    simpa only [Option.mem_def, HistoryFibers.HeadRecord, ← record_input families left k b,
      ← record_input families right k b] using
      (show (.offer (.site (.inr k)) (some b) ∈ record families left ↔
        .offer (.site (.inr k)) (some b) ∈ record families right) from by rw [same])
  · intro heads
    have receivers : receiverFacts families left = receiverFacts families right := by
      unfold receiverFacts
      congr 1
      funext k
      rw [show HistoryFibers.first left (families k) = HistoryFibers.first right (families k)
        from congrFun heads k]
    simp only [record, sameEvents, receivers]

theorem replay_eq_iff_heads (left right : List E) (leftUnique : left.Nodup)
    (rightUnique : right.Nodup) (sameEvents : left.toFinset = right.toFinset) :
    (assembly families).replay left (assembly families).initial =
      (assembly families).replay right (assembly families).initial ↔
    HistoryFibers.HeadRecord families left = HistoryFibers.HeadRecord families right := by
  rw [replay_record families left leftUnique, replay_record families right rightUnique]
  simp only [Option.some.injEq, Prod.mk.injEq, sameEvents, true_and]
  exact record_eq_iff_heads families left right sameEvents

/-- The witness establishes realizability; the fiber law is derived from replay. -/
structure Certificate where
  heads : K → E
  representative : List E
  unique : representative.Nodup
  support : ∀ e, e ∈ representative
  realizes : HistoryFibers.HeadRecord families representative = fun k => some (heads k)

namespace Certificate

variable {families} (certificate : Certificate families)

def ledger : Ledger (assembly families) := record families certificate.representative

def order : E → E → Prop := HistoryFibers.HeadArcs families certificate.heads

instance : DecidableRel certificate.order :=
  inferInstanceAs (DecidableRel (HistoryFibers.HeadArcs families certificate.heads))

omit [DecidableEq K] [Fintype K] in
theorem selected (k : K) : certificate.heads k ∈ families k :=
  ((HistoryFibers.first_eq_some_iff certificate.representative (families k)
    (certificate.heads k)).mp (congrFun certificate.realizes k)).1

theorem exact (word : List E) (unique : word.Nodup) (support : ∀ e, e ∈ word) :
    (assembly families).replay word (assembly families).initial =
      some (word.toFinset, certificate.ledger) ↔ HistoryFibers.Respects certificate.order word := by
  rw [replay_record families word unique]
  simp only [Option.some.injEq, Prod.mk.injEq, true_and, ledger]
  have sameEvents : word.toFinset = certificate.representative.toFinset := by
    ext e
    simp [support, certificate.support]
  rw [record_eq_iff_heads families word certificate.representative sameEvents, certificate.realizes]
  exact HistoryFibers.head_fiber_iff families certificate.heads certificate.selected word
    (fun k => support (certificate.heads k))

theorem ledger_eq_iff_aggregate (other : Certificate families) :
    certificate.ledger = other.ledger ↔
      HistoryFibers.aggregate certificate.heads = HistoryFibers.aggregate other.heads := by
  have sameEvents : certificate.representative.toFinset = other.representative.toFinset := by
    ext e
    simp [certificate.support, other.support]
  have heads_iff := record_eq_iff_heads families certificate.representative
    other.representative sameEvents
  rw [certificate.realizes, other.realizes] at heads_iff
  constructor
  · intro same
    have heads : certificate.heads = other.heads := by
      funext k
      exact Option.some.inj (congrFun (heads_iff.mp same) k)
    rw [heads]
  · intro same
    have heads := HistoryFibers.aggregate_injective_on_realizable families certificate.heads
      other.heads certificate.representative certificate.realizes other.selected same
    exact heads_iff.mpr (by rw [heads])

variable [Fintype E]

theorem connected (word : List E) (unique : word.Nodup) (support : ∀ e, e ∈ word)
    (sameLedger : (assembly families).replay word (assembly families).initial =
      some (word.toFinset, certificate.ledger)) :
    ∃ n, FiberConnectivity.Path
      (CanonicalWords.linext certificate.order Finset.univ) n word certificate.representative ∧
      n ≤ word.length.choose 2 := by
  have order := (certificate.exact word unique support).mp sameLedger
  exact HistoryFibers.head_fiber_connected families certificate.heads certificate.selected
    word certificate.representative unique certificate.unique support certificate.support
    ((HistoryFibers.head_fiber_iff families certificate.heads certificate.selected word
      (fun k => support (certificate.heads k))).mpr order) certificate.realizes

theorem path_exact {word : List E} {n : ℕ}
    (path : FiberConnectivity.Path (CanonicalWords.linext certificate.order Finset.univ)
      n certificate.representative word) :
    (assembly families).replay word (assembly families).initial =
      some (word.toFinset, certificate.ledger) := by
  have support (e : E) : e ∈ word := path.perm.mem_iff.mp (certificate.support e)
  have initialOrder := (HistoryFibers.head_fiber_iff families certificate.heads
    certificate.selected certificate.representative (fun k => certificate.support _)).mp
      certificate.realizes
  have initialBasic := (HistoryFibers.basic_iff_respects certificate.order
    certificate.representative certificate.support).mpr ⟨certificate.unique, initialOrder⟩
  exact (certificate.exact word (path.perm.nodup certificate.unique) support).mpr
    ((HistoryFibers.basic_iff_respects certificate.order word support).mp
      (path.basic_right initialBasic)).2

end Certificate

variable [Fintype E]

def check (heads : K → E) (representative : List E) : Option (Certificate families) :=
  if h : representative.Nodup ∧ (∀ e, e ∈ representative) ∧
      (∀ k, HistoryFibers.first representative (families k) = some (heads k)) then
    some { heads, representative, unique := h.1, support := h.2.1, realizes := funext h.2.2 }
  else none

omit [DecidableEq K] in
theorem check_accepts_iff (heads : K → E) (representative : List E) :
    (check families heads representative).isSome ↔
      representative.Nodup ∧ (∀ e, e ∈ representative) ∧
        HistoryFibers.HeadRecord families representative = fun k => some (heads k) := by
  simp [check, funext_iff, HistoryFibers.HeadRecord]

/-- A claimed ledger is checked as well as the order's realizing word. -/
def checkLedger (claimed : Ledger (assembly families)) (heads : K → E)
    (representative : List E) : Option (Certificate families) :=
  match check families heads representative with
  | none => none
  | some certificate => if certificate.ledger = claimed then some certificate else none

theorem checkLedger_complete (certificate : Certificate families) :
    checkLedger families certificate.ledger certificate.heads certificate.representative =
      some certificate := by
  rcases certificate with ⟨heads, representative, unique, support, realizes⟩
  have valid : representative.Nodup ∧ (∀ e, e ∈ representative) ∧
      (∀ k, HistoryFibers.first representative (families k) = some (heads k)) :=
    ⟨unique, support, fun k => congrFun realizes k⟩
  simp [checkLedger, check, dif_pos valid, Certificate.ledger]

theorem checkLedger_sound {claimed : Ledger (assembly families)} {heads : K → E}
    {representative : List E} {certificate : Certificate families}
    (accepted : checkLedger families claimed heads representative = some certificate)
    (word : List E) (unique : word.Nodup) (support : ∀ e, e ∈ word) :
    (assembly families).replay word (assembly families).initial = some (word.toFinset, claimed) ↔
      HistoryFibers.Respects certificate.order word := by
  unfold checkLedger at accepted
  cases checked : check families heads representative with
  | none => simp [checked] at accepted
  | some witness =>
    simp only [checked] at accepted
    split at accepted
    · next equal =>
      have same : witness = certificate := Option.some.inj accepted
      subst witness
      rw [← equal]
      exact certificate.exact word unique support
    · simp at accepted

end MinervaOrder.CommunicationHistory.Baseline

/-- info: 'MinervaOrder.CommunicationHistory.Baseline.pair_available' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Baseline.pair_available

/-- info: 'MinervaOrder.CommunicationHistory.Baseline.output_available' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Baseline.output_available

/-- info: 'MinervaOrder.CommunicationHistory.Baseline.input_available' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Baseline.input_available

/-- info: 'MinervaOrder.CommunicationHistory.Baseline.available_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Baseline.available_mono

/-- info: 'MinervaOrder.CommunicationHistory.Baseline.record_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Baseline.record_pair

/-- info: 'MinervaOrder.CommunicationHistory.Baseline.record_output' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Baseline.record_output

/-- info: 'MinervaOrder.CommunicationHistory.Baseline.record_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Baseline.record_input

/-- info: 'MinervaOrder.CommunicationHistory.Baseline.record_seed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Baseline.record_seed

/-- info: 'MinervaOrder.CommunicationHistory.Baseline.record_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Baseline.record_loss

/-- info: 'MinervaOrder.CommunicationHistory.Baseline.record_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Baseline.record_append

/-- info: 'MinervaOrder.CommunicationHistory.Baseline.record_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Baseline.record_nil

/-- info: 'MinervaOrder.CommunicationHistory.Baseline.initial_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Baseline.initial_eq

/-- info: 'MinervaOrder.CommunicationHistory.Baseline.replay_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Baseline.replay_record

/-- info: 'MinervaOrder.CommunicationHistory.Baseline.replay_iff_record' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Baseline.replay_iff_record

/-- info: 'MinervaOrder.CommunicationHistory.Baseline.record_eq_iff_heads' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Baseline.record_eq_iff_heads

/-- info: 'MinervaOrder.CommunicationHistory.Baseline.replay_eq_iff_heads' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Baseline.replay_eq_iff_heads

/-- info: 'MinervaOrder.CommunicationHistory.Baseline.Certificate.selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Baseline.Certificate.selected

/-- info: 'MinervaOrder.CommunicationHistory.Baseline.Certificate.exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Baseline.Certificate.exact

/-- info: 'MinervaOrder.CommunicationHistory.Baseline.Certificate.ledger_eq_iff_aggregate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Baseline.Certificate.ledger_eq_iff_aggregate

/-- info: 'MinervaOrder.CommunicationHistory.Baseline.Certificate.connected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Baseline.Certificate.connected

/-- info: 'MinervaOrder.CommunicationHistory.Baseline.Certificate.path_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Baseline.Certificate.path_exact

/-- info: 'MinervaOrder.CommunicationHistory.Baseline.check_accepts_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Baseline.check_accepts_iff

/-- info: 'MinervaOrder.CommunicationHistory.Baseline.checkLedger_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Baseline.checkLedger_complete

/-- info: 'MinervaOrder.CommunicationHistory.Baseline.checkLedger_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Baseline.checkLedger_sound

/--
error: Type mismatch
  certificate
has type
  Certificate families
but is expected to have type
  Certificate other
-/
#guard_msgs in
open MinervaOrder.CommunicationHistory.Baseline in
example {E K : Type} [DecidableEq E] (families other : K → Finset E)
    (certificate : Certificate families) : Certificate other := certificate
