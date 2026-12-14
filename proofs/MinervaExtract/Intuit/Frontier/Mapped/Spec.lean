import Intuit.Frontier.Map.Spec
import Intuit.Frontier.Negation.CoverageSpec

/-! Representative-prefix obligations defer semantic transfer until full traversal. -/

namespace Intuit.Frontier.Mapped

open Aeneas Aeneas.Std Result intuit MinervaOrder.Intuitionistic.Finite

def At (Q : frontier.FrontierQuery) (valid : Query.Valid Q) (mapping : Map.Table)
    (source : Encoding.World Q.observation) : Prop :=
  (source ∈ Map.representatives Q.observation mapping →
    CNF.Unsatisfiable (Encoding.pendingCNF (Negation.sourceSubject Q valid) source)) ∧
  (Encoding.Sealed Q.observation (Negation.root Q valid) source →
    (Evaluation.rootFormula (Negation.sourceSubject Q valid)).classicalValue
      (Encoding.known Q.observation source) = false)

def Before (Q : frontier.FrontierQuery) (valid : Query.Valid Q) (mapping : Map.Table)
    (stop : ℕ) : Prop :=
  ∀ source : Encoding.World Q.observation, source.val < stop → At Q valid mapping source

def selected (mapping : Map.Table) (source : ℕ) : Bool :=
  decide ((mapping.val.getD source none).map UScalar.val = some source)

def selectedBefore (mapping : Map.Table) (stop : ℕ) : List ℕ :=
  (List.range stop).filter (selected mapping)

theorem selected_step (mapping : Map.Table) (source : ℕ) :
    selectedBefore mapping (source + 1) = selectedBefore mapping source ++
      if selected mapping source then [source] else [] := by
  simp only [selectedBefore, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]

theorem selected_member (P : presentation.Presentation) (mapping : Map.Table)
    (source : Encoding.World P) :
    selected mapping source.val = true ↔ source ∈ Map.representatives P mapping := by
  simp only [selected, Map.representatives, List.mem_filter, List.mem_finRange, true_and]

theorem selected_once (mapping : Map.Table) (stop : ℕ) :
    (selectedBefore mapping stop).Nodup :=
  List.nodup_range.filter _

theorem selected_before_iff (mapping : Map.Table) (stop source : ℕ) :
    source ∈ selectedBefore mapping stop ↔ source < stop ∧ selected mapping source = true := by
  simp [selectedBefore]

theorem initial (Q : frontier.FrontierQuery) (valid : Query.Valid Q) (mapping : Map.Table) :
    Before Q valid mapping 0 := by
  intro source before
  omega

theorem advance (Q : frontier.FrontierQuery) (valid : Query.Valid Q) (mapping : Map.Table)
    (source : Encoding.World Q.observation)
    (prior : Before Q valid mapping source.val) (current : At Q valid mapping source) :
    Before Q valid mapping (source.val + 1) := by
  intro world before
  by_cases earlier : world.val < source.val
  · exact prior world earlier
  · have same : world = source := Fin.ext (by omega)
    subst world
    exact current

theorem defer_pending (Q : frontier.FrontierQuery) (valid : Query.Valid Q) (mapping : Map.Table)
    (source : Encoding.World Q.observation)
    (pending : Encoding.Pending Q.observation (Negation.root Q valid) source)
    (nonrepresentative : source ∉ Map.representatives Q.observation mapping) :
    At Q valid mapping source :=
  ⟨fun member => False.elim (nonrepresentative member),
    fun sealed => False.elim (Negation.pending_sealed_disjoint Q valid source pending sealed)⟩

theorem defer_entry (Q : frontier.FrontierQuery) (valid : Query.Valid Q) (mapping : Map.Table)
    (admitted : Map.Admitted Q.observation (Negation.root Q valid) mapping)
    (source : Encoding.World Q.observation) (representative : Std.Usize)
    (entry : mapping.val.getD source.val none = some representative)
    (different : representative.val ≠ source.val) : At Q valid mapping source := by
  have sourceEntry := admitted.2 source
  simp only [Map.Entry, entry] at sourceEntry
  apply defer_pending Q valid mapping source sourceEntry.choose_spec.1
  intro member
  have fixed := (selected_member Q.observation mapping source).mpr member
  simp only [selected, entry, Option.map_some, Option.some.injEq, decide_eq_true_eq] at fixed
  exact different fixed

theorem of_discharged (Q : frontier.FrontierQuery) (valid : Query.Valid Q) (mapping : Map.Table)
    (admitted : Map.Admitted Q.observation (Negation.root Q valid) mapping)
    (source : Encoding.World Q.observation) (checked : Negation.Discharged Q valid source) :
    At Q valid mapping source :=
  ⟨fun member => checked.1 ((Map.checked admitted).pending source member), checked.2⟩

theorem complete (Q : frontier.FrontierQuery) (valid : Query.Valid Q) (mapping : Map.Table)
    (admitted : Map.Admitted Q.observation (Negation.root Q valid) mapping)
    (covered : Before Q valid mapping Q.observation.reachability.frame.worlds.val) :
    Encoding.Obligations (Negation.sourceSubject Q valid) :=
  (Cover.obligations_iff (Negation.sourceSubject Q valid) (Map.checked admitted)).mpr
    ⟨fun source member => (covered source source.isLt).1 member,
      fun source sealed => (covered source source.isLt).2 sealed⟩

def deferred (mapping : Map.Table) (source : ℕ) : Bool :=
  match mapping.val.getD source none with
  | none => false
  | some representative => decide (representative.val ≠ source)

theorem decision (mapping : Map.Table) (source : Std.Usize) :
    Option.casesOn (mapping.val.getD source.val none) (ok false)
      (fun representative => if representative != source then ok true else ok false) =
      ok (deferred mapping source.val) := by
  unfold deferred
  cases entry : mapping.val.getD source.val none with
  | none => rfl
  | some representative =>
    by_cases same : representative = source
    · simp [same]
    · have different : representative.val ≠ source.val := fun equal => same (UScalar.eq_of_val_eq equal)
      simp [same, different]

theorem deferred_at (Q : frontier.FrontierQuery) (valid : Query.Valid Q) (mapping : Map.Table)
    (admitted : Map.Admitted Q.observation (Negation.root Q valid) mapping)
    (source : Encoding.World Q.observation) (defer : deferred mapping source.val = true) :
    At Q valid mapping source ∧ selected mapping source.val = false := by
  unfold deferred at defer
  cases entry : mapping.val.getD source.val none with
  | none => simp only [entry, Bool.false_eq_true] at defer
  | some representative =>
    have different : representative.val ≠ source.val := by simpa only [entry, decide_eq_true_eq] using defer
    refine ⟨defer_entry Q valid mapping admitted source representative entry different, ?_⟩
    simp only [selected, entry, Option.map_some, Option.some.injEq, decide_eq_false_iff_not, different, not_false_eq_true]

theorem selected_iff_pending (Q : frontier.FrontierQuery) (valid : Query.Valid Q) (mapping : Map.Table)
    (admitted : Map.Admitted Q.observation (Negation.root Q valid) mapping)
    (source : Encoding.World Q.observation) (visit : deferred mapping source.val = false) :
    selected mapping source.val = true ↔ Encoding.Pending Q.observation (Negation.root Q valid) source := by
  have checked := admitted.2 source
  cases entry : mapping.val.getD source.val none with
  | none =>
    simp only [Map.Entry, entry] at checked
    simp only [selected, entry, Option.map_none, reduceCtorEq, decide_false, Bool.false_eq_true, checked]
  | some representative =>
    simp only [Map.Entry, entry] at checked
    have same : representative.val = source.val := by simpa only [deferred, entry, decide_eq_false_iff_not, not_not] using visit
    simp only [selected, entry, Option.map_some, same, decide_true, true_iff]
    exact checked.choose_spec.1

def CoveragePost (encoding : cnf.Cnf) (Q : frontier.FrontierQuery) (valid : Query.Valid Q)
    (mapping : Map.Table) (proofs : frontier.negation.FrontierProofs)
    (scratch : frontier.negation.NegationScratch) (limits : error.Limits)
    (result : core.result.Result frontier.negation.Coverage frontier.negation.NegationError)
    (afterAssignments afterTrail afterEvaluation : frontier.negation.NegationScratch) : Prop :=
  Negation.SourceFrame encoding Q scratch afterAssignments afterTrail afterEvaluation ∧
    match result with
    | .Err _ => True
    | .Ok (.Complete used) => used.val ≤ limits.work.val ∧
        Encoding.Obligations (Negation.sourceSubject Q valid) ∧
        Negation.consumedSources proofs proofs.entries.val.length =
          selectedBefore mapping Q.observation.reachability.frame.worlds.val
    | .Ok (.Witness source used) => used.val ≤ limits.work.val ∧
        ∃ inside : source.val < Q.observation.reachability.frame.worlds.val,
          Encoding.Sealed Q.observation (Negation.root Q valid) ⟨source.val, inside⟩ ∧
            (Evaluation.rootFormula (Negation.sourceSubject Q valid)).classicalValue
              (Encoding.known Q.observation ⟨source.val, inside⟩) = true

end Intuit.Frontier.Mapped

/-- info: 'Intuit.Frontier.Mapped.selected_step' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Frontier.Mapped.selected_step
/-- info: 'Intuit.Frontier.Mapped.selected_member' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Frontier.Mapped.selected_member
/-- info: 'Intuit.Frontier.Mapped.selected_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Mapped.selected_once
/-- info: 'Intuit.Frontier.Mapped.selected_before_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Mapped.selected_before_iff
/-- info: 'Intuit.Frontier.Mapped.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Mapped.initial
/-- info: 'Intuit.Frontier.Mapped.advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Mapped.advance
/-- info: 'Intuit.Frontier.Mapped.defer_pending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Mapped.defer_pending
/-- info: 'Intuit.Frontier.Mapped.defer_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Mapped.defer_entry
/-- info: 'Intuit.Frontier.Mapped.of_discharged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Mapped.of_discharged
/-- info: 'Intuit.Frontier.Mapped.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Mapped.complete
/-- info: 'Intuit.Frontier.Mapped.deferred_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Mapped.deferred_at
/-- info: 'Intuit.Frontier.Mapped.selected_iff_pending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Frontier.Mapped.selected_iff_pending
/-- info: 'Intuit.Frontier.Mapped.decision' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Frontier.Mapped.decision
