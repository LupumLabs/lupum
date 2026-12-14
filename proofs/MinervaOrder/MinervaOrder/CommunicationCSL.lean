import MinervaOrder.CommunicationLifetimes

/-!
# Channel-wise separated lifetimes

Every event birth precedes every selected death on the same subject. The
condition uses physical dependencies, independent of observed ledger equality.
Under this condition, a Site's changing support still forms one interval.
-/

namespace MinervaOrder.CommunicationHistory

variable {O I B Name : Type*}

private theorem max_time_lt {a b : ℕ} {d : WithTop ℕ}
    (ha : (a : WithTop ℕ) < d) (hb : (b : WithTop ℕ) < d) :
    ((max a b : ℕ) : WithTop ℕ) < d := by
  rcases le_total a b with h | h
  · simpa only [max_eq_right h] using hb
  · simpa only [max_eq_left h] using ha

namespace Configuration

variable (C : Configuration O I B Name)

def CSL [DecidableEq B] : Prop :=
  ∀ e f, C.endpointSubject e = C.endpointSubject f →
    ∀ b, C.endpointBirth e = some b →
      ∀ d, C.ConsumesEndpoint d f → C.PhysicalBefore b d

variable [DecidableEq Name] [Fintype O] [Fintype I]

def partners (e : O ⊕ I) : Finset (O ⊕ I) :=
  Finset.univ.filter (C.Partners e)

@[simp] theorem mem_partners (e f : O ⊕ I) : f ∈ C.partners e ↔ C.Partners e f := by
  simp [partners]

theorem site_unavailable_of_no_partners {e : O ⊕ I} (empty : C.partners e = ∅)
    (done : Finset B) : ¬C.Available done (.site e) := by
  rw [C.site_available_iff]
  rintro ⟨_, f, hf, _⟩
  have member := (C.mem_partners e f).mpr hf
  simp [empty] at member

end Configuration

variable [DecidableEq O] [DecidableEq I] [DecidableEq B] [DecidableEq Name]
variable [Fintype O] [Fintype I] [Fintype B]

namespace CompleteRun

variable {C : Configuration O I B Name} (run : CompleteRun C)

theorem separated_lifetimes (separated : C.CSL) {e f : O ⊕ I}
    (same : C.endpointSubject e = C.endpointSubject f) :
    (run.birthTime e : WithTop ℕ) < run.deathTime f := by
  cases death : C.endpointDeath f with
  | none => simp [deathTime, death]
  | some d =>
    cases birth : C.endpointBirth e with
    | none => simp [birthTime, deathTime, birth, death]
    | some b =>
      have h := run.before (separated e f same b birth d
        ((C.endpointDeath_eq_some f d).mp death))
      simpa [birthTime, deathTime, birth, death] using h

theorem pair_coexists (separated : C.CSL) (o : O) (i : I)
    (same : C.outputSubject o = C.inputSubject i) :
    C.pairAvailable
      (run.done (max (run.birthTime (.inl o)) (run.birthTime (.inr i)))) o i := by
  rw [run.pair_available_iff]
  refine ⟨same, le_rfl, ?_⟩
  have oi := run.separated_lifetimes separated
    (e := Sum.inl o) (f := Sum.inr i) same
  have io := run.separated_lifetimes separated
    (e := Sum.inr i) (f := Sum.inl o) same.symm
  have oo := run.birth_before_death (.inl o)
  have ii := run.birth_before_death (.inr i)
  exact lt_min (max_time_lt oo io) (max_time_lt oi ii)

def siteBirthTime (e : O ⊕ I) (supported : (C.partners e).Nonempty) : ℕ :=
  max (run.birthTime e) ((C.partners e).inf' supported run.birthTime)

def siteDeathTime (e : O ⊕ I) (supported : (C.partners e).Nonempty) : WithTop ℕ :=
  min (run.deathTime e) ((C.partners e).sup' supported run.deathTime)

theorem siteDeathTime_of_consumed (e : O ⊕ I) (supported : (C.partners e).Nonempty)
    {d : B} (death : C.endpointDeath e = some d) :
    run.siteDeathTime e supported = run.deathTime e := by
  obtain ⟨f, partner, consumed⟩ := C.consumed_partner ((C.endpointDeath_eq_some e d).mp death)
  have dies := (C.endpointDeath_eq_some f d).mpr consumed
  have same : run.deathTime f = run.deathTime e := by simp [deathTime, death, dies]
  have bound := Finset.le_sup' run.deathTime ((C.mem_partners e f).mpr partner)
  rw [same] at bound
  exact min_eq_left bound

private theorem partner_active_iff (separated : C.CSL) (e : O ⊕ I)
    (supported : (C.partners e).Nonempty) (t : ℕ) :
    (∃ f ∈ C.partners e, run.birthTime f ≤ t ∧ (t : WithTop ℕ) < run.deathTime f) ↔
      (C.partners e).inf' supported run.birthTime ≤ t ∧
      (t : WithTop ℕ) < (C.partners e).sup' supported run.deathTime := by
  constructor
  · rintro ⟨f, hf, birth, death⟩
    exact ⟨(Finset.inf'_le _ hf).trans birth,
      death.trans_le (Finset.le_sup' _ hf)⟩
  · rintro ⟨birth, death⟩
    obtain ⟨f, hf, early⟩ := (Finset.inf'_le_iff supported).mp birth
    obtain ⟨g, hg, late⟩ := (Finset.lt_sup'_iff supported).mp death
    by_cases alive : (t : WithTop ℕ) < run.deathTime f
    · exact ⟨f, hf, early, alive⟩
    · have same : C.endpointSubject g = C.endpointSubject f :=
        (C.partners_subject ((C.mem_partners e g).mp hg)).symm.trans
          (C.partners_subject ((C.mem_partners e f).mp hf))
      have started := (run.separated_lifetimes separated same).trans_le (le_of_not_gt alive)
      have started' : run.birthTime g ≤ t := by exact_mod_cast started.le
      exact ⟨g, hg, started', late⟩

theorem site_available_iff (separated : C.CSL) (e : O ⊕ I)
    (supported : (C.partners e).Nonempty) (t : ℕ) :
    C.Available (run.done t) (.site e) ↔
      run.siteBirthTime e supported ≤ t ∧ (t : WithTop ℕ) < run.siteDeathTime e supported := by
  rw [C.site_available_iff, run.active_iff]
  have partner : (∃ f, C.Partners e f ∧ C.activeEndpoint (run.done t) f) ↔
      (∃ f ∈ C.partners e, run.birthTime f ≤ t ∧ (t : WithTop ℕ) < run.deathTime f) := by
    simp [run.active_iff]
  rw [partner, run.partner_active_iff separated e supported t]
  simp only [siteBirthTime, siteDeathTime, max_le_iff, lt_min_iff]
  tauto

theorem site_birth_before_death (separated : C.CSL) (e : O ⊕ I)
    (supported : (C.partners e).Nonempty) :
    (run.siteBirthTime e supported : WithTop ℕ) < run.siteDeathTime e supported := by
  obtain ⟨f, hf, first⟩ := Finset.exists_mem_eq_inf' supported run.birthTime
  have same := C.partners_subject ((C.mem_partners e f).mp hf)
  have ef := run.separated_lifetimes separated same
  have fe := run.separated_lifetimes separated same.symm
  have own := run.birth_before_death e
  have partner := run.birth_before_death f
  have last := Finset.le_sup' run.deathTime hf
  rw [siteBirthTime, first, siteDeathTime]
  exact lt_min (max_time_lt own fe)
    (max_time_lt (ef.trans_le last) (partner.trans_le last))

theorem site_coexists (separated : C.CSL) (e : O ⊕ I)
    (supported : (C.partners e).Nonempty) :
    C.Available (run.done (run.siteBirthTime e supported)) (.site e) :=
  (run.site_available_iff separated e supported _).mpr
    ⟨le_rfl, run.site_birth_before_death separated e supported⟩

omit [Fintype B] in
theorem siteBirthTime_le_length (e : O ⊕ I) (supported : (C.partners e).Nonempty) :
    run.siteBirthTime e supported ≤ run.word.length := by
  obtain ⟨f, hf⟩ := supported
  exact max_le (run.birthTime_le_length e)
    ((Finset.inf'_le _ hf).trans (run.birthTime_le_length f))

theorem site_available_between (separated : C.CSL) (e : O ⊕ I)
    {lower middle upper : ℕ} (lm : lower ≤ middle) (mu : middle ≤ upper)
    (early : C.Available (run.done lower) (.site e))
    (late : C.Available (run.done upper) (.site e)) :
    C.Available (run.done middle) (.site e) := by
  obtain ⟨_, f, partner, _⟩ := (C.site_available_iff (run.done lower) e).mp early
  have supported : (C.partners e).Nonempty := ⟨f, (C.mem_partners e f).mpr partner⟩
  rw [run.site_available_iff separated e supported] at early late ⊢
  exact ⟨early.1.trans lm, lt_of_le_of_lt (by exact_mod_cast mu) late.2⟩

theorem site_not_restored (separated : C.CSL) (e : O ⊕ I)
    {lower middle upper : ℕ} (lm : lower ≤ middle) (mu : middle ≤ upper)
    (early : C.Available (run.done lower) (.site e))
    (absent : ¬C.Available (run.done middle) (.site e)) :
    ¬C.Available (run.done upper) (.site e) :=
  fun late => absent (run.site_available_between separated e lm mu early late)

end CompleteRun

end MinervaOrder.CommunicationHistory

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.mem_partners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.mem_partners

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.site_unavailable_of_no_partners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.site_unavailable_of_no_partners

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.separated_lifetimes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.separated_lifetimes

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.pair_coexists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.pair_coexists

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.siteDeathTime_of_consumed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.siteDeathTime_of_consumed

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.site_available_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.site_available_iff

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.site_birth_before_death' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.site_birth_before_death

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.site_coexists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.site_coexists

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.siteBirthTime_le_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.siteBirthTime_le_length

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.site_available_between' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.site_available_between

/-- info: 'MinervaOrder.CommunicationHistory.CompleteRun.site_not_restored' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.CompleteRun.site_not_restored
