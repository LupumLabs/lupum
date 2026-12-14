import MinervaOrder.IntuitionisticCertificateCheck

/-! Search follows world and recorded-slot order, retaining duplicate targets. -/

namespace MinervaOrder.Intuitionistic.Finite.CertificateCheck.CaseSelection

open BoundaryAssignment

variable {a n k : ℕ} {F : Frame n}

def rowReasons (P : Presentation F) (world : Fin n) : List (CaseReason n) :=
  .invalidLocal world :: .excluded world ::
    (P.rows world).slots.filterMap (fun target => target.map (.nonpersistent world))

def candidates (P : Presentation F) : List (CaseReason n) :=
  .conclusion :: (List.finRange n).flatMap (rowReasons P)

def select (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (world : Fin n) (root : Fin k) (request : RootClaim) (table : ExclusionTable code)
    (assignment : Assignment P code) : Option (CaseReason n) :=
  (candidates P).find? (checkCase P M code world root request table assignment)

theorem mem_rowReasons (P : Presentation F) (world : Fin n) (reason : CaseReason n) :
    reason ∈ rowReasons P world ↔ reason = .invalidLocal world ∨ reason = .excluded world ∨
      ∃ target, some target ∈ (P.rows world).slots ∧ reason = .nonpersistent world target := by
  simp [rowReasons, List.mem_filterMap, eq_comm]

theorem valid_mem_candidates (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (world : Fin n) (root : Fin k) (request : RootClaim) (table : ExclusionTable code)
    (assignment : Assignment P code) (reason : CaseReason n)
    (valid : ValidCase P M code world root request (records code table) assignment reason) :
    reason ∈ candidates P := by
  cases reason with
  | conclusion => exact List.mem_cons_self
  | invalidLocal source =>
    apply List.mem_cons_of_mem
    exact List.mem_flatMap.mpr ⟨source, List.mem_finRange source, (mem_rowReasons P source _).mpr (Or.inl rfl)⟩
  | excluded source =>
    apply List.mem_cons_of_mem
    exact List.mem_flatMap.mpr ⟨source, List.mem_finRange source, (mem_rowReasons P source _).mpr (Or.inr (Or.inl rfl))⟩
  | nonpersistent source target =>
    apply List.mem_cons_of_mem
    exact List.mem_flatMap.mpr ⟨source, List.mem_finRange source,
      (mem_rowReasons P source _).mpr (Or.inr (Or.inr ⟨target, valid.1, rfl⟩))⟩

theorem selected_valid (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (world : Fin n) (root : Fin k) (request : RootClaim) (table : ExclusionTable code)
    (assignment : Assignment P code) (reason : CaseReason n)
    (selected : select P M code world root request table assignment = some reason) :
    ValidCase P M code world root request (records code table) assignment reason :=
  (check_case_iff P M code world root request table assignment reason).mp (List.find?_some selected)

theorem none_iff (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (world : Fin n) (root : Fin k) (request : RootClaim) (table : ExclusionTable code)
    (assignment : Assignment P code) :
    select P M code world root request table assignment = none ↔
      ∀ reason, ¬ValidCase P M code world root request (records code table) assignment reason := by
  rw [select, List.find?_eq_none]
  constructor
  · intro exhausted reason valid
    exact exhausted reason (valid_mem_candidates P M code world root request table assignment reason valid)
      ((check_case_iff P M code world root request table assignment reason).mpr valid)
  · intro absent reason _ checked
    exact absent reason ((check_case_iff P M code world root request table assignment reason).mp checked)

theorem selected_first (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (world : Fin n) (root : Fin k) (request : RootClaim) (table : ExclusionTable code)
    (assignment : Assignment P code) (reason : CaseReason n)
    (selected : select P M code world root request table assignment = some reason) :
    ∃ before after, candidates P = before ++ reason :: after ∧
      (∀ earlier ∈ before, ¬ValidCase P M code world root request (records code table) assignment earlier) := by
  obtain ⟨_, before, after, same, absent⟩ := List.find?_eq_some_iff_append.mp selected
  refine ⟨before, after, same, ?_⟩
  intro earlier member valid
  have checked := (check_case_iff P M code world root request table assignment earlier).mpr valid
  simpa only [checked, Bool.not_true, Bool.false_eq_true] using absent earlier member

theorem conclusion_first (P : Presentation F) (M : Model F (Fin a)) (code : Program (Fin a) k)
    (world : Fin n) (root : Fin k) (request : RootClaim) (table : ExclusionTable code)
    (assignment : Assignment P code) (conclusion : rows P M code assignment root world = request.value) :
    select P M code world root request table assignment = some .conclusion := by
  apply List.find?_cons_of_pos
  simpa only [checkCase, beq_iff_eq] using conclusion

theorem rowReasons_bound (P : Presentation F) (world : Fin n) :
    (rowReasons P world).length ≤ 2 + (P.rows world).slots.length := by
  have := List.length_filterMap_le (f := fun target : Option (Fin n) => target.map (CaseReason.nonpersistent world))
    (l := (P.rows world).slots)
  simp only [rowReasons, List.length_cons]
  omega

theorem candidates_bound (P : Presentation F) :
    (candidates P).length ≤ 1 + 2 * n + ((List.finRange n).map (fun world => (P.rows world).slots.length)).sum := by
  have bound : ∀ worlds : List (Fin n),
      (worlds.flatMap (rowReasons P)).length ≤ 2 * worlds.length + (worlds.map (fun w => (P.rows w).slots.length)).sum := by
    intro worlds
    induction worlds with
    | nil => simp
    | cons world rest ih =>
      have := rowReasons_bound P world
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.map_cons, List.sum_cons]
      omega
  have := bound (List.finRange n)
  simp only [candidates, List.length_cons, List.length_finRange] at *
  omega

end MinervaOrder.Intuitionistic.Finite.CertificateCheck.CaseSelection

/-- info: 'MinervaOrder.Intuitionistic.Finite.CertificateCheck.CaseSelection.mem_rowReasons' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CertificateCheck.CaseSelection.mem_rowReasons

/-- info: 'MinervaOrder.Intuitionistic.Finite.CertificateCheck.CaseSelection.valid_mem_candidates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CertificateCheck.CaseSelection.valid_mem_candidates

/-- info: 'MinervaOrder.Intuitionistic.Finite.CertificateCheck.CaseSelection.selected_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CertificateCheck.CaseSelection.selected_valid

/-- info: 'MinervaOrder.Intuitionistic.Finite.CertificateCheck.CaseSelection.none_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CertificateCheck.CaseSelection.none_iff

/-- info: 'MinervaOrder.Intuitionistic.Finite.CertificateCheck.CaseSelection.selected_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CertificateCheck.CaseSelection.selected_first

/-- info: 'MinervaOrder.Intuitionistic.Finite.CertificateCheck.CaseSelection.conclusion_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CertificateCheck.CaseSelection.conclusion_first

/-- info: 'MinervaOrder.Intuitionistic.Finite.CertificateCheck.CaseSelection.rowReasons_bound' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CertificateCheck.CaseSelection.rowReasons_bound

/-- info: 'MinervaOrder.Intuitionistic.Finite.CertificateCheck.CaseSelection.candidates_bound' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.CertificateCheck.CaseSelection.candidates_bound
