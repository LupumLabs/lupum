import MinervaOrder.PetriClauseRealization
import MinervaOrder.OccurrenceHistoryExamples
import MinervaOrder.OccurrenceCoherenceExamples

/-!
# Clause constructor regressions

The finite enumeration proves guard evidence for these concrete inputs only.
The constructor and its reachable-marking certificate remain universally
quantified. Existing histories retain their exact first-offer attribution.
-/

namespace MinervaOrder.PetriClauses.Examples

open OccurrenceHistory Clauses

local instance stateFintype {ι : Type*} [DecidableEq ι] [Fintype ι] {h : ι → ℕ}
    (C : Context h) : Fintype (State C) :=
  Fintype.ofEquiv ((i : ι) → {k : Fin (h i + 1) // C.seed.1 i ≤ k.val})
    { toFun f := ⟨⟨fun i => (f i).1.val, fun i => Nat.le_of_lt_succ (f i).1.isLt⟩,
        fun i => (f i).2⟩
      invFun s i := ⟨⟨s.1.1 i, Nat.lt_succ_of_le (s.1.2 i)⟩, s.2 i⟩
      left_inv f := by funext i; rfl
      right_inv s := by apply Subtype.ext; apply Subtype.ext; rfl }

def repairClauses (eager : Bool) : Clauses (OccurrenceHistory.Examples.repair eager) where
  size e := if e.coordinate = 0 ∧ eager = false then 1 else 0
  clause _ _ i := match i.1 with
    | 0 => ∅
    | 1 => {0, 2}
    | 2 => ∅

theorem repair_valid (eager : Bool) : (repairClauses eager).GuardEvidence := by
  cases eager <;> constructor <;> decide

noncomputable def repairCertificate (eager : Bool) :=
  (repairClauses eager).certificate (repair_valid eager)

def independentClauses : Clauses (OccurrenceHistory.Examples.drivers
    OccurrenceHistory.Examples.freeGuard) where
  size _ := 0
  clause _ j := j.elim0

theorem independent_valid : independentClauses.GuardEvidence := by constructor; decide

def orClauses : Clauses (OccurrenceHistory.Examples.drivers
    OccurrenceHistory.Examples.orGuard) where
  size e := if e.coordinate = 2 then 1 else 0
  clause _ _ i := if i.1 = 0 ∨ i.1 = 1 then {1} else ∅

theorem or_valid : orClauses.GuardEvidence := by constructor; decide

def doubleRepairClauses : Clauses CoherenceExamples.doubleRepair where
  size e := if e.coordinate = 0 then 2 else 0
  clause _ j i := match i.1 with
    | 0 => ∅
    | 1 => if j.val = 0 then {0, 2} else ∅
    | 2 => if j.val = 1 then {0, 2} else ∅

theorem double_repair_valid : doubleRepairClauses.GuardEvidence := by constructor; decide

def falseContext : Context (fun _ : Unit => 1) := ⟨0, id, ⟨fun _ => 0, by decide⟩⟩

def falseClauses : Clauses falseContext where
  size _ := 1
  clause _ _ _ := ∅

theorem false_valid : falseClauses.GuardEvidence := by constructor; decide

def saturatedClauses : Clauses OccurrenceHistory.Examples.saturated where
  size _ := 0
  clause _ j := j.elim0

theorem saturated_valid : saturatedClauses.GuardEvidence := by constructor; decide

def emptyClauses : Clauses OccurrenceHistory.Examples.empty where
  size _ := 0
  clause _ j := j.elim0

theorem empty_valid : emptyClauses.GuardEvidence := by constructor; decide

noncomputable def independentCertificate := independentClauses.certificate independent_valid
noncomputable def orCertificate := orClauses.certificate or_valid
noncomputable def doubleRepairCertificate := doubleRepairClauses.certificate double_repair_valid
noncomputable def falseCertificate := falseClauses.certificate false_valid
noncomputable def saturatedCertificate := saturatedClauses.certificate saturated_valid
noncomputable def emptyCertificate := emptyClauses.certificate empty_valid

theorem fixture_capacities :
    (repairClauses false).capacity = 1 ∧ (repairClauses true).capacity = 1 ∧
    independentClauses.capacity = 1 ∧ orClauses.capacity = 2 ∧
    doubleRepairClauses.capacity = 1 ∧ falseClauses.capacity = 1 ∧
    saturatedClauses.capacity = 1 ∧ emptyClauses.capacity = 1 := by decide

open OccurrenceHistory.Examples in
theorem repaired_history_separation :
    ∃ early late : OccurrenceNet.Represented (repairCertificate false),
      early.history = earlyHistory ∧ late.history = lateHistory ∧ early ≠ late := by
  obtain ⟨early, he⟩ := OccurrenceNet.Represented.history_surjective
    (repairCertificate false) earlyHistory
  obtain ⟨late, hl⟩ := OccurrenceNet.Represented.history_surjective
    (repairCertificate false) lateHistory
  refine ⟨early, late, he, hl, ?_⟩
  intro same
  exact same_state_distinct_histories.2 (he.symm.trans (same ▸ hl))

open OccurrenceHistory.Examples in
theorem double_repair_runs :
    PetriNet.Runs doubleRepairClauses.net doubleRepairClauses.net.initial
      CoherenceExamples.leftWord (doubleRepairClauses.encode CoherenceExamples.endpoint.1) ∧
    PetriNet.Runs doubleRepairClauses.net doubleRepairClauses.net.initial
      CoherenceExamples.rightWord (doubleRepairClauses.encode CoherenceExamples.endpoint.1) := by
  constructor
  · exact doubleRepairClauses.path_runs double_repair_valid
      (Spine.LTS.withMonitor_path_project ((replay_iff _ _ _).mp CoherenceExamples.two_repair_orders.1))
  · exact doubleRepairClauses.path_runs double_repair_valid
      (Spine.LTS.withMonitor_path_project ((replay_iff _ _ _).mp CoherenceExamples.two_repair_orders.2))

def falseIncrement : Increment falseContext := ⟨(), 1, by decide⟩

def missingReader : PetriNet.Net falseClauses.Place (Increment falseContext) :=
  { falseClauses.net with pre := fun _ _ => 0 }

theorem missing_reader_adds_step :
    PetriNet.Enabled missingReader missingReader.initial falseIncrement ∧
      ¬Available falseContext (seed falseContext) falseIncrement := by
  change (∀ p, missingReader.pre p falseIncrement ≤ missingReader.initial p) ∧ _
  decide

def wrongSeed : (repairClauses false).Place → ℕ := fun _ => 0

theorem wrong_seed_not_encoding : wrongSeed ≠ (repairClauses false).net.initial := by
  intro same
  have point := congrFun same (.inl (before (OccurrenceHistory.Examples.X false)))
  change 0 = 1 at point
  omega

def repairReader : (repairClauses false).Place :=
  .inr ⟨OccurrenceHistory.Examples.X false, ⟨0, by decide⟩⟩

def wrongMaintenance : PetriNet.Net (repairClauses false).Place
    (Increment (OccurrenceHistory.Examples.repair false)) :=
  { (repairClauses false).net with
    pre := fun p a => if p = repairReader ∧ a = OccurrenceHistory.Examples.Y₁ false then 0
      else (repairClauses false).net.pre p a
    post := fun p a => if p = repairReader ∧ a = OccurrenceHistory.Examples.Y₁ false then 1
      else (repairClauses false).net.post p a }

theorem wrong_maintenance_enabled : PetriNet.Enabled wrongMaintenance wrongMaintenance.initial
    (OccurrenceHistory.Examples.Y₁ false) := by
  change ∀ p, wrongMaintenance.pre p _ ≤ wrongMaintenance.initial p
  decide

theorem wrong_maintenance_breaks_encoding :
    PetriNet.fire wrongMaintenance wrongMaintenance.initial
      (OccurrenceHistory.Examples.Y₁ false) wrong_maintenance_enabled ≠
      (repairClauses false).encode (advance _ (seed _) 1) := by
  intro same
  have point := congrFun same repairReader
  change 2 = 0 at point
  omega

def missingChainPost : PetriNet.Net (repairClauses false).Place
    (Increment (OccurrenceHistory.Examples.repair false)) :=
  { (repairClauses false).net with post := fun p a =>
      if p = (Sum.inl (after (OccurrenceHistory.Examples.Y₁ false))) then 0
      else (repairClauses false).net.post p a }

theorem missing_chain_post_enabled : PetriNet.Enabled missingChainPost missingChainPost.initial
    (OccurrenceHistory.Examples.Y₁ false) := by
  change ∀ p, missingChainPost.pre p _ ≤ missingChainPost.initial p
  decide

theorem missing_chain_post_loses_state :
    PetriNet.fire missingChainPost missingChainPost.initial
      (OccurrenceHistory.Examples.Y₁ false) missing_chain_post_enabled ≠
      (repairClauses false).encode (advance _ (seed _) 1) := by
  intro same
  have point := congrFun same (.inl (after (OccurrenceHistory.Examples.Y₁ false)))
  change 0 = 1 at point
  omega

#guard_msgs (drop info) in
#check_failure (repairClauses false : Clauses (OccurrenceHistory.Examples.repair true))

#guard_msgs (drop info) in
#check_failure ((repairClauses false).clause (OccurrenceHistory.Examples.X false)
  ⟨0, by decide⟩ ⟨0, by decide⟩)

open OccurrenceHistory.Examples in
def orLedger (reverse : Bool) : Ledger (drivers orGuard) :=
  initialLedger (drivers orGuard) ∪
    {.offer (bitIncrement orGuard 2) (some (bitIncrement orGuard (if reverse then 1 else 0)))}

open OccurrenceHistory.Examples in
theorem or_first_offer_attribution (reverse : Bool) :
    ∃ z : PetriNet.ReachableMarking orClauses.net × Ledger (drivers orGuard),
      (orCertificate.observed (update (drivers orGuard))).Path
        (if reverse then [bitIncrement orGuard 1, bitIncrement orGuard 0]
          else [bitIncrement orGuard 0, bitIncrement orGuard 1])
        (OccurrenceNet.initial orCertificate) z ∧ z.2 = orLedger reverse := by
  have path : (observed (drivers orGuard)).Path
      (if reverse then [bitIncrement orGuard 1, bitIncrement orGuard 0]
        else [bitIncrement orGuard 0, bitIncrement orGuard 1])
      (initial (drivers orGuard)) (bits orGuard 1 1 0, orLedger reverse) := by
    apply (replay_iff _ _ _).mp
    cases reverse <;> decide
  have start : orCertificate.observe (OccurrenceNet.initial orCertificate) =
      initial (drivers orGuard) := orCertificate.observed_initial _
  rw [← start] at path
  obtain ⟨z, lifted, same⟩ := orCertificate.observed_lift (update (drivers orGuard))
    (OccurrenceNet.initial orCertificate) path
  exact ⟨z, lifted, congrArg Prod.snd same⟩

open OccurrenceHistory.Examples in
theorem or_attributions_differ : orLedger false ≠ orLedger true := by decide

end MinervaOrder.PetriClauses.Examples

/-- info: 'MinervaOrder.PetriClauses.Examples.repair_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriClauses.Examples.repair_valid

/-- info: 'MinervaOrder.PetriClauses.Examples.repairCertificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriClauses.Examples.repairCertificate

/-- info: 'MinervaOrder.PetriClauses.Examples.independent_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriClauses.Examples.independent_valid

/-- info: 'MinervaOrder.PetriClauses.Examples.or_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriClauses.Examples.or_valid

/-- info: 'MinervaOrder.PetriClauses.Examples.double_repair_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriClauses.Examples.double_repair_valid

/-- info: 'MinervaOrder.PetriClauses.Examples.false_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriClauses.Examples.false_valid

/-- info: 'MinervaOrder.PetriClauses.Examples.saturated_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriClauses.Examples.saturated_valid

/-- info: 'MinervaOrder.PetriClauses.Examples.empty_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriClauses.Examples.empty_valid

/-- info: 'MinervaOrder.PetriClauses.Examples.independentCertificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriClauses.Examples.independentCertificate

/-- info: 'MinervaOrder.PetriClauses.Examples.orCertificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriClauses.Examples.orCertificate

/-- info: 'MinervaOrder.PetriClauses.Examples.doubleRepairCertificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriClauses.Examples.doubleRepairCertificate

/-- info: 'MinervaOrder.PetriClauses.Examples.falseCertificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriClauses.Examples.falseCertificate

/-- info: 'MinervaOrder.PetriClauses.Examples.saturatedCertificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriClauses.Examples.saturatedCertificate

/-- info: 'MinervaOrder.PetriClauses.Examples.emptyCertificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriClauses.Examples.emptyCertificate

/-- info: 'MinervaOrder.PetriClauses.Examples.fixture_capacities' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriClauses.Examples.fixture_capacities

/-- info: 'MinervaOrder.PetriClauses.Examples.repaired_history_separation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriClauses.Examples.repaired_history_separation

/-- info: 'MinervaOrder.PetriClauses.Examples.double_repair_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriClauses.Examples.double_repair_runs

/-- info: 'MinervaOrder.PetriClauses.Examples.missing_reader_adds_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriClauses.Examples.missing_reader_adds_step

/-- info: 'MinervaOrder.PetriClauses.Examples.wrong_seed_not_encoding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriClauses.Examples.wrong_seed_not_encoding

/-- info: 'MinervaOrder.PetriClauses.Examples.wrong_maintenance_enabled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriClauses.Examples.wrong_maintenance_enabled

/-- info: 'MinervaOrder.PetriClauses.Examples.wrong_maintenance_breaks_encoding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriClauses.Examples.wrong_maintenance_breaks_encoding

/-- info: 'MinervaOrder.PetriClauses.Examples.missing_chain_post_enabled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriClauses.Examples.missing_chain_post_enabled

/-- info: 'MinervaOrder.PetriClauses.Examples.missing_chain_post_loses_state' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriClauses.Examples.missing_chain_post_loses_state

/-- info: 'MinervaOrder.PetriClauses.Examples.or_first_offer_attribution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriClauses.Examples.or_first_offer_attribution

/-- info: 'MinervaOrder.PetriClauses.Examples.or_attributions_differ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriClauses.Examples.or_attributions_differ
