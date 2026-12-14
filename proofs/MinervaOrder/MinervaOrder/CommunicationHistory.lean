import MinervaOrder.SpineOccurrences
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.DeriveFintype

/-!
# Exact opportunity histories of a selected communication configuration

Births and a conflict-free matching fix occurrence identities. States record
executed boundaries; availability is derived from actual endpoint lifetimes.
Source syntax, binding, and extraction fidelity are separate obligations.
-/

namespace MinervaOrder.CommunicationHistory

variable (O I B Name : Type*)

structure Configuration where
  outputSubject : O → Name
  inputSubject : I → Name
  outputBirth : O → Option B
  inputBirth : I → Option B
  selected : B → Option (O × I)
  prerequisites : B → Finset B
  complementary : ∀ b o i, selected b = some (o, i) → outputSubject o = inputSubject i
  output_once : ∀ b c o i j, selected b = some (o, i) → selected c = some (o, j) → b = c
  input_once : ∀ b c o p i, selected b = some (o, i) → selected c = some (p, i) → b = c

variable {O I B Name}

inductive Opportunity (C : Configuration O I B Name)
  | pair (output : O) (input : I)
  | site (endpoint : O ⊕ I)
  deriving DecidableEq

instance (C : Configuration O I B Name) [Fintype O] [Fintype I] : Fintype (Opportunity C) :=
  Fintype.ofEquiv ((O × I) ⊕ (O ⊕ I))
    { toFun := fun x => match x with
        | .inl (o, i) => .pair o i
        | .inr e => .site e
      invFun := fun u => match u with
        | .pair o i => .inl (o, i)
        | .site e => .inr e
      left_inv := by intro x; rcases x with ⟨o, i⟩ | e <;> rfl
      right_inv := by intro u; cases u <;> rfl }

inductive Fact (C : Configuration O I B Name)
  | offer (opportunity : Opportunity C) (boundary : Option B)
  | lost (opportunity : Opportunity C) (boundary : B)
  deriving DecidableEq

abbrev Ledger (C : Configuration O I B Name) := Finset (Fact C)

variable [DecidableEq O] [DecidableEq I] [DecidableEq B] [DecidableEq Name]
variable [Fintype O] [Fintype I]

namespace Configuration

variable (C : Configuration O I B Name)

def born (done : Finset B) : Option B → Prop
  | none => True
  | some b => b ∈ done

instance (done : Finset B) (birth : Option B) : Decidable (born done birth) := by
  cases birth <;> unfold born <;> infer_instance

def activeOutput (done : Finset B) (o : O) : Prop :=
  born done (C.outputBirth o) ∧ ∀ b ∈ done, (C.selected b).map Prod.fst ≠ some o

def activeInput (done : Finset B) (i : I) : Prop :=
  born done (C.inputBirth i) ∧ ∀ b ∈ done, (C.selected b).map Prod.snd ≠ some i

instance (done : Finset B) (o : O) : Decidable (C.activeOutput done o) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance (done : Finset B) (i : I) : Decidable (C.activeInput done i) :=
  inferInstanceAs (Decidable (_ ∧ _))

def pairAvailable (done : Finset B) (o : O) (i : I) : Prop :=
  C.activeOutput done o ∧ C.activeInput done i ∧ C.outputSubject o = C.inputSubject i

instance (done : Finset B) (o : O) (i : I) : Decidable (C.pairAvailable done o i) :=
  inferInstanceAs (Decidable (_ ∧ _))

def Available (done : Finset B) : Opportunity C → Prop
  | .pair o i => C.pairAvailable done o i
  | .site (.inl o) => ∃ i, C.pairAvailable done o i
  | .site (.inr i) => ∃ o, C.pairAvailable done o i

instance (done : Finset B) (u : Opportunity C) : Decidable (C.Available done u) := by
  cases u with
  | pair o i => unfold Available; infer_instance
  | site e => cases e <;> unfold Available <;> infer_instance

def available (done : Finset B) : Finset (Opportunity C) :=
  Finset.univ.filter (C.Available done)

def consumed (b : B) : Finset (Opportunity C) :=
  match C.selected b with
  | none => ∅
  | some (o, i) => {.pair o i, .site (.inl o), .site (.inr i)}

def Enabled (done : Finset B) (b : B) : Prop :=
  b ∉ done ∧ C.prerequisites b ⊆ done ∧
    match C.selected b with
    | none => True
    | some (o, i) => C.pairAvailable done o i

instance (done : Finset B) (b : B) : Decidable (C.Enabled done b) := by
  unfold Enabled
  cases C.selected b <;> dsimp <;> infer_instance

def occurrences : Spine.OccurrenceSystem (Finset B) B where
  Step done := {b // C.Enabled done b}
  target := fun {done} b => insert b.1 done
  label b := b.1

def initialLedger : Ledger C :=
  (C.available ∅).image fun u => .offer u none

def delta (done : Finset B) (b : B) : Ledger C :=
  ((C.available (insert b done) \ C.available done).image fun u => .offer u (some b)) ∪
  (((C.available done \ C.available (insert b done)) \ C.consumed b).image
    fun u => .lost u b)

def update (done : Finset B) (L : Ledger C) (b : B) : Ledger C := L ∪ C.delta done b

def observed : Spine.OccurrenceSystem (Finset B × Ledger C) B :=
  C.occurrences.withMonitor fun done L b => C.update done L b.1

def replay : List B → Finset B × Ledger C → Option (Finset B × Ledger C)
  | [], q => some q
  | b :: rest, q =>
    if C.Enabled q.1 b then
      replay rest (insert b q.1, C.update q.1 q.2 b)
    else none

def initial : Finset B × Ledger C := (∅, C.initialLedger)

@[simp] theorem mem_available (done : Finset B) (u : Opportunity C) :
    u ∈ C.available done ↔ C.Available done u := by
  simp [available]

theorem consumption_not_loss (done : Finset B) (b : B) (u : Opportunity C)
    (hu : u ∈ C.consumed b) : .lost u b ∉ C.delta done b := by
  simp [delta, hu]

theorem update_mono (done : Finset B) (L : Ledger C) (b : B) : L ⊆ C.update done L b :=
  Finset.subset_union_left

theorem observed_bisimulation :
    Spine.Bisimulation C.observed.system C.occurrences.system (fun q done => q.1 = done) :=
  C.occurrences.withMonitor_bisimulation _

theorem replay_iff (word : List B) (p q : Finset B × Ledger C) :
    C.replay word p = some q ↔ C.observed.system.Path word p q := by
  induction word generalizing p with
  | nil => simp [replay, Spine.LTS.Path.nil_iff]
  | cons b rest ih =>
    rw [Spine.LTS.Path.cons_iff]
    by_cases hb : C.Enabled p.1 b
    · simp only [replay, if_pos hb, ih]
      constructor
      · intro h
        exact ⟨_, ⟨⟨b, hb⟩, rfl, rfl⟩, h⟩
      · rintro ⟨_, ⟨⟨c, hc⟩, rfl, rfl⟩, h⟩
        exact h
    · simp only [replay, if_neg hb, reduceCtorEq, false_iff]
      rintro ⟨_, ⟨⟨c, hc⟩, rfl, _⟩, _⟩
      exact hb hc

/-- Reachability is required before a state/ledger pair is a history. -/
def History := {q : Finset B × Ledger C // C.observed.system.Reach C.initial q}

theorem replay_append (first rest : List B) (p : Finset B × Ledger C) :
    C.replay (first ++ rest) p = (C.replay first p).bind (C.replay rest) := by
  induction first generalizing p with
  | nil => rfl
  | cons b first ih =>
    by_cases hb : C.Enabled p.1 b
    · simp only [List.cons_append, replay, if_pos hb, ih]
    · simp only [List.cons_append, replay, if_neg hb, Option.bind_none]

theorem replay_done {word : List B} {p q : Finset B × Ledger C}
    (h : C.replay word p = some q) : q.1 = p.1 ∪ word.toFinset := by
  induction word generalizing p with
  | nil =>
    have hp : p = q := Option.some.inj h
    subst q
    simp
  | cons b rest ih =>
    by_cases hb : C.Enabled p.1 b
    · simp only [replay, if_pos hb] at h
      simpa [Finset.insert_union, Finset.union_insert] using ih h
    · simp [replay, hb] at h

theorem replay_fresh {word : List B} {p q : Finset B × Ledger C}
    (h : C.replay word p = some q) : word.Nodup ∧ ∀ b ∈ word, b ∉ p.1 := by
  induction word generalizing p with
  | nil => simp
  | cons b rest ih =>
    by_cases hb : C.Enabled p.1 b
    · simp only [replay, if_pos hb] at h
      obtain ⟨hn, hf⟩ := ih h
      refine ⟨List.nodup_cons.mpr ⟨?_, hn⟩, ?_⟩
      · exact fun hm => hf b hm (Finset.mem_insert_self _ _)
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hb.1
        · exact fun hd => hf c hc (Finset.mem_insert_of_mem hd)
    · simp [replay, hb] at h

theorem replay_ledger_mono {word : List B} {p q : Finset B × Ledger C}
    (h : C.replay word p = some q) : p.2 ⊆ q.2 := by
  induction word generalizing p with
  | nil =>
    have hp : p = q := Option.some.inj h
    subst q
    exact Finset.Subset.refl _
  | cons b rest ih =>
    by_cases hb : C.Enabled p.1 b
    · simp only [replay, if_pos hb] at h
      exact (C.update_mono _ _ _).trans (ih h)
    · simp [replay, hb] at h

omit [DecidableEq O] [DecidableEq I] [DecidableEq B] [DecidableEq Name]
    [Fintype O] [Fintype I] in
theorem born_mono {lower upper : Finset B} (included : lower ⊆ upper) (birth : Option B)
    (h : born lower birth) : born upper birth := by
  cases birth with
  | none => trivial
  | some b => exact included h

omit [DecidableEq O] [DecidableEq I] [DecidableEq B] [DecidableEq Name]
    [Fintype O] [Fintype I] in
theorem activeOutput_between {lower middle upper : Finset B}
    (lm : lower ⊆ middle) (mu : middle ⊆ upper) {o : O}
    (hl : C.activeOutput lower o) (hu : C.activeOutput upper o) :
    C.activeOutput middle o :=
  ⟨born_mono lm _ hl.1, fun b hb => hu.2 b (mu hb)⟩

omit [DecidableEq O] [DecidableEq I] [DecidableEq B] [DecidableEq Name]
    [Fintype O] [Fintype I] in
theorem activeInput_between {lower middle upper : Finset B}
    (lm : lower ⊆ middle) (mu : middle ⊆ upper) {i : I}
    (hl : C.activeInput lower i) (hu : C.activeInput upper i) :
    C.activeInput middle i :=
  ⟨born_mono lm _ hl.1, fun b hb => hu.2 b (mu hb)⟩

omit [DecidableEq O] [DecidableEq I] [DecidableEq B] [DecidableEq Name]
    [Fintype O] [Fintype I] in
theorem pairAvailable_between {lower middle upper : Finset B}
    (lm : lower ⊆ middle) (mu : middle ⊆ upper) {o : O} {i : I}
    (hl : C.pairAvailable lower o i) (hu : C.pairAvailable upper o i) :
    C.pairAvailable middle o i :=
  ⟨C.activeOutput_between lm mu hl.1 hu.1,
    C.activeInput_between lm mu hl.2.1 hu.2.1, hl.2.2⟩

omit [DecidableEq O] [DecidableEq I] [DecidableEq B] [DecidableEq Name]
    [Fintype O] [Fintype I] in
theorem pair_not_restored {lower middle upper : Finset B}
    (lm : lower ⊆ middle) (mu : middle ⊆ upper) {o : O} {i : I}
    (hl : C.pairAvailable lower o i) (hm : ¬C.pairAvailable middle o i) :
    ¬C.pairAvailable upper o i :=
  fun hu => hm (C.pairAvailable_between lm mu hl hu)

omit [DecidableEq O] [DecidableEq I] [DecidableEq B] [DecidableEq Name]
    [Fintype O] [Fintype I] in
theorem consumed_output_inactive (done : Finset B) {b : B} {o : O} {i : I}
    (hb : b ∈ done) (hs : C.selected b = some (o, i)) : ¬C.activeOutput done o := by
  intro h
  exact h.2 b hb (by simp [hs])

omit [DecidableEq O] [DecidableEq I] [DecidableEq B] [DecidableEq Name]
    [Fintype O] [Fintype I] in
theorem consumed_input_inactive (done : Finset B) {b : B} {o : O} {i : I}
    (hb : b ∈ done) (hs : C.selected b = some (o, i)) : ¬C.activeInput done i := by
  intro h
  exact h.2 b hb (by simp [hs])

end Configuration

end MinervaOrder.CommunicationHistory

/--
error: Type mismatch
  L
has type
  Ledger C
but is expected to have type
  Ledger D
-/
#guard_msgs in
open MinervaOrder.CommunicationHistory in
example {O I B Name : Type} (C D : Configuration O I B Name) (L : Ledger C) : Ledger D := L

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.mem_available' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.mem_available

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.consumption_not_loss' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.consumption_not_loss

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.update_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.update_mono

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.observed_bisimulation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.observed_bisimulation

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.replay_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.replay_iff

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.replay_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.replay_append

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.replay_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.replay_done

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.replay_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.replay_fresh

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.replay_ledger_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.replay_ledger_mono

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.consumed_output_inactive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.consumed_output_inactive

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.consumed_input_inactive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.consumed_input_inactive

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.born_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.born_mono

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.activeOutput_between' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.activeOutput_between

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.activeInput_between' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.activeInput_between

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.pairAvailable_between' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.pairAvailable_between

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.pair_not_restored' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.pair_not_restored
