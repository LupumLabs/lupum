import MinervaOrder.CommunicationOrder
import Mathlib.Order.WithBot

/-!
# Endpoint lifetimes in complete communication runs

Birth and consumption identities belong to the configuration. A complete run
only assigns their positions. Seeds start at zero; persistent endpoints have
infinite death. Prefixes may end after the final event without changing state.
-/

namespace MinervaOrder.CommunicationHistory

variable {O I B Name : Type*}

namespace Configuration

variable (C : Configuration O I B Name)

def endpointSubject : O ⊕ I → Name
  | .inl o => C.outputSubject o
  | .inr i => C.inputSubject i

def endpointBirth : O ⊕ I → Option B
  | .inl o => C.outputBirth o
  | .inr i => C.inputBirth i

def ConsumesEndpoint (b : B) : O ⊕ I → Prop
  | .inl o => (C.selected b).map Prod.fst = some o
  | .inr i => (C.selected b).map Prod.snd = some i

def activeEndpoint (done : Finset B) : O ⊕ I → Prop
  | .inl o => C.activeOutput done o
  | .inr i => C.activeInput done i

def Partners : O ⊕ I → O ⊕ I → Prop
  | .inl o, .inr i => C.outputSubject o = C.inputSubject i
  | .inr i, .inl o => C.outputSubject o = C.inputSubject i
  | _, _ => False

theorem partners_symm {e f : O ⊕ I} (h : C.Partners e f) : C.Partners f e := by
  cases e <;> cases f <;> exact h

theorem partners_subject {e f : O ⊕ I} (h : C.Partners e f) :
    C.endpointSubject e = C.endpointSubject f := by
  cases e <;> cases f <;> simp_all [Partners, endpointSubject]

theorem consumesEndpoint_once {b c : B} {e : O ⊕ I}
    (hb : C.ConsumesEndpoint b e) (hc : C.ConsumesEndpoint c e) : b = c := by
  cases sb : C.selected b with
  | none => cases e <;> simp [ConsumesEndpoint, sb] at hb
  | some pair =>
    obtain ⟨o, i⟩ := pair
    cases sc : C.selected c with
    | none => cases e <;> simp [ConsumesEndpoint, sc] at hc
    | some pair =>
      obtain ⟨p, j⟩ := pair
      cases e with
      | inl e =>
        have he : o = e := by simpa [ConsumesEndpoint, sb] using hb
        have hp : p = e := by simpa [ConsumesEndpoint, sc] using hc
        subst o; subst p
        exact C.output_once b c e i j sb sc
      | inr e =>
        have he : i = e := by simpa [ConsumesEndpoint, sb] using hb
        have hj : j = e := by simpa [ConsumesEndpoint, sc] using hc
        subst i; subst j
        exact C.input_once b c o p e sb sc

theorem consumed_partner {b : B} {e : O ⊕ I} (death : C.ConsumesEndpoint b e) :
    ∃ f, C.Partners e f ∧ C.ConsumesEndpoint b f := by
  cases hs : C.selected b with
  | none => cases e <;> simp [ConsumesEndpoint, hs] at death
  | some pair =>
    obtain ⟨o, i⟩ := pair
    cases e with
    | inl e =>
      have same : o = e := by simpa [ConsumesEndpoint, hs] using death
      subst o
      exact ⟨.inr i, C.complementary b e i hs, by simp [ConsumesEndpoint, hs]⟩
    | inr e =>
      have same : i = e := by simpa [ConsumesEndpoint, hs] using death
      subst i
      exact ⟨.inl o, C.complementary b o e hs, by simp [ConsumesEndpoint, hs]⟩

theorem activeEndpoint_iff (done : Finset B) (e : O ⊕ I) :
    C.activeEndpoint done e ↔ born done (C.endpointBirth e) ∧
      ∀ b ∈ done, ¬C.ConsumesEndpoint b e := by
  cases e <;> rfl

theorem site_available_iff (done : Finset B) (e : O ⊕ I) :
    C.Available done (.site e) ↔
      C.activeEndpoint done e ∧ ∃ f, C.Partners e f ∧ C.activeEndpoint done f := by
  cases e <;>
    simp only [Available, pairAvailable, activeEndpoint, Sum.exists, Partners,
      false_and, exists_false, false_or, or_false]
  · constructor
    · rintro ⟨i, ho, hi, same⟩
      exact ⟨ho, i, same, hi⟩
    · rintro ⟨ho, i, same, hi⟩
      exact ⟨i, ho, hi, same⟩
  · constructor
    · rintro ⟨o, ho, hi, same⟩
      exact ⟨hi, o, same, ho⟩
    · rintro ⟨hi, o, same, ho⟩
      exact ⟨o, ho, hi, same⟩

variable [DecidableEq B]

theorem consumed_birth_precedes {e : O ⊕ I} {b d : B}
    (birth : C.endpointBirth e = some b) (death : C.ConsumesEndpoint d e) :
    C.PhysicalBefore b d := by
  apply Relation.TransGen.single
  cases hs : C.selected d with
  | none => cases e <;> simp [ConsumesEndpoint, hs] at death
  | some pair =>
    obtain ⟨o, i⟩ := pair
    cases e with
    | inl e =>
      have eq : o = e := by simpa [ConsumesEndpoint, hs] using death
      subst o
      simp [predecessors, hs, endpointBirth] at birth ⊢
      exact Or.inr (Or.inl birth)
    | inr e =>
      have eq : i = e := by simpa [ConsumesEndpoint, hs] using death
      subst i
      simp [predecessors, hs, endpointBirth] at birth ⊢
      exact Or.inr (Or.inr birth)

variable [DecidableEq O] [DecidableEq I]

instance (done : Finset B) (e : O ⊕ I) : Decidable (C.activeEndpoint done e) := by
  cases e <;> unfold activeEndpoint <;> infer_instance

theorem consumed_site_iff [DecidableEq Name] (b : B) (e : O ⊕ I) :
    .site e ∈ C.consumed b ↔ C.ConsumesEndpoint b e := by
  cases hs : C.selected b with
  | none => cases e <;> simp [consumed, ConsumesEndpoint, hs]
  | some pair =>
    obtain ⟨o, i⟩ := pair
    cases e <;> simp [consumed, ConsumesEndpoint, hs, eq_comm]

instance (b : B) (e : O ⊕ I) : Decidable (C.ConsumesEndpoint b e) := by
  cases e <;> unfold ConsumesEndpoint <;> infer_instance

instance (e f : O ⊕ I) [DecidableEq Name] : Decidable (C.Partners e f) := by
  cases e <;> cases f <;> unfold Partners <;> infer_instance

variable [Fintype B]

omit [DecidableEq B] [DecidableEq O] [DecidableEq I] in
private theorem unique_consumer (e : O ⊕ I) (h : ∃ b, C.ConsumesEndpoint b e) :
    ∃! b, b ∈ (Finset.univ : Finset B) ∧ C.ConsumesEndpoint b e := by
  obtain ⟨b, hb⟩ := h
  exact ⟨b, ⟨Finset.mem_univ _, hb⟩,
    fun c hc => C.consumesEndpoint_once hc.2 hb⟩

def endpointDeath (e : O ⊕ I) : Option B :=
  if h : ∃ b, C.ConsumesEndpoint b e then
    some (Finset.univ.choose (fun b => C.ConsumesEndpoint b e) (C.unique_consumer e h))
  else none

omit [DecidableEq B] in
theorem endpointDeath_eq_some (e : O ⊕ I) (b : B) :
    C.endpointDeath e = some b ↔ C.ConsumesEndpoint b e := by
  unfold endpointDeath
  split
  · simp [Finset.choose_eq_iff]
  · rename_i absent
    simp only [reduceCtorEq, false_iff]
    exact fun hb => absent ⟨b, hb⟩

omit [DecidableEq B] in
theorem endpointDeath_eq_none (e : O ⊕ I) :
    C.endpointDeath e = none ↔ ∀ b, ¬C.ConsumesEndpoint b e := by
  simp [endpointDeath]

end Configuration

variable [DecidableEq O] [DecidableEq I] [DecidableEq B] [DecidableEq Name]
variable [Fintype O] [Fintype I]

structure CompleteRun (C : Configuration O I B Name) where
  word : List B
  support : ∀ b, b ∈ word
  legal : (C.replay word C.initial).isSome

namespace CompleteRun

variable {C : Configuration O I B Name} (run : CompleteRun C)

theorem unique : run.word.Nodup :=
  ((C.complete_replay_iff run.word run.support).mp run.legal).1

theorem before {a b : B} (h : C.PhysicalBefore a b) :
    run.word.idxOf a < run.word.idxOf b :=
  ((C.complete_replay_iff run.word run.support).mp run.legal).2 a b h

def done (t : ℕ) : Finset B := (run.word.take t).toFinset

def birthTime (e : O ⊕ I) : ℕ :=
  (C.endpointBirth e).elim 0 fun b => run.word.idxOf b + 1

theorem prefix_replay (t : ℕ) :
    (C.replay (run.word.take t) C.initial).isSome := by
  have legal := run.legal
  have split : run.word = run.word.take t ++ run.word.drop t :=
    (List.take_append_drop t run.word).symm
  rw [split, C.replay_append] at legal
  cases replayed : C.replay (run.word.take t) C.initial with
  | none => simp [replayed] at legal
  | some q => simp

theorem mem_done (t : ℕ) (b : B) :
    b ∈ run.done t ↔ run.word.idxOf b < t := by
  exact List.mem_toFinset.trans (List.mem_take_iff_idxOf_lt (run.support b))

theorem born_iff (t : ℕ) (e : O ⊕ I) :
    Configuration.born (run.done t) (C.endpointBirth e) ↔ run.birthTime e ≤ t := by
  cases birth : C.endpointBirth e with
  | none => simp [Configuration.born, birthTime, birth]
  | some b => simp [Configuration.born, birthTime, birth, run.mem_done]

theorem birthTime_le_length (e : O ⊕ I) : run.birthTime e ≤ run.word.length := by
  cases birth : C.endpointBirth e with
  | none => simp [birthTime, birth]
  | some b =>
    have h := List.idxOf_lt_length_iff.mpr (run.support b)
    simpa [birthTime, birth] using h

variable [Fintype B]

def deathTime (e : O ⊕ I) : WithTop ℕ :=
  (C.endpointDeath e).elim ⊤ fun b => ↑(run.word.idxOf b + 1)

theorem active_iff (t : ℕ) (e : O ⊕ I) :
    C.activeEndpoint (run.done t) e ↔
      run.birthTime e ≤ t ∧ (t : WithTop ℕ) < run.deathTime e := by
  rw [C.activeEndpoint_iff, run.born_iff]
  apply and_congr_right
  intro _
  cases death : C.endpointDeath e with
  | none =>
    have absent := (C.endpointDeath_eq_none e).mp death
    simp [deathTime, death, absent]
  | some d =>
    have dies b : C.ConsumesEndpoint b e ↔ b = d := by
      rw [← C.endpointDeath_eq_some, death, Option.some.injEq, eq_comm]
    simp only [deathTime, death, Option.elim_some, dies, run.mem_done]
    norm_cast
    constructor
    · intro h
      have absent : ¬run.word.idxOf d < t := fun hd => h d hd rfl
      omega
    · intro h b hb same
      subst b
      omega

theorem birth_before_death (e : O ⊕ I) :
    (run.birthTime e : WithTop ℕ) < run.deathTime e := by
  cases death : C.endpointDeath e with
  | none => simp [deathTime, death]
  | some d =>
    cases birth : C.endpointBirth e with
    | none => simp [birthTime, deathTime, birth, death]
    | some b =>
      have h := run.before (C.consumed_birth_precedes birth
        ((C.endpointDeath_eq_some e d).mp death))
      simpa [birthTime, deathTime, birth, death] using h

theorem pair_available_iff (t : ℕ) (o : O) (i : I) :
    C.pairAvailable (run.done t) o i ↔
      C.outputSubject o = C.inputSubject i ∧
      max (run.birthTime (.inl o)) (run.birthTime (.inr i)) ≤ t ∧
      (t : WithTop ℕ) < min (run.deathTime (.inl o)) (run.deathTime (.inr i)) := by
  change C.activeEndpoint (run.done t) (.inl o) ∧
    C.activeEndpoint (run.done t) (.inr i) ∧ _ ↔ _
  rw [run.active_iff, run.active_iff]
  simp only [max_le_iff, lt_min_iff]
  tauto

end CompleteRun

end MinervaOrder.CommunicationHistory

/--
error: Type mismatch
  run
has type
  CompleteRun C
but is expected to have type
  CompleteRun D
-/
#guard_msgs in
open MinervaOrder.CommunicationHistory in
example {O I B Name : Type} [DecidableEq O] [DecidableEq I] [DecidableEq B]
    [DecidableEq Name] [Fintype O] [Fintype I]
    (C D : Configuration O I B Name) (run : CompleteRun C) : CompleteRun D := run

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.partners_symm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.partners_symm

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.partners_subject' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.partners_subject

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.consumesEndpoint_once' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.consumesEndpoint_once

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.consumed_partner' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.consumed_partner

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.activeEndpoint_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.activeEndpoint_iff

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.site_available_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.site_available_iff

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.consumed_birth_precedes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.consumed_birth_precedes

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.consumed_site_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.consumed_site_iff

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.endpointDeath_eq_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.endpointDeath_eq_some

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.endpointDeath_eq_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.endpointDeath_eq_none

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.unique

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.before' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.before

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.prefix_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.prefix_replay

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.mem_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.mem_done

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.born_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.born_iff

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.birthTime_le_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.birthTime_le_length

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.active_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.active_iff

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.birth_before_death' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.birth_before_death

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.pair_available_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.pair_available_iff
