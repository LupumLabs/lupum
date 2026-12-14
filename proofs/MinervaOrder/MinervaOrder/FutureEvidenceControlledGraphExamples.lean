import MinervaOrder.FutureEvidenceControlledGraph
import MinervaOrder.FutureEvidenceCurrentWitness

/-! Late complete records retain distinct modes, lengths, and stopping provenance. -/

namespace MinervaOrder.FutureEvidence.RecordControl.Examples

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement Assignment FreeTransport
  DependentExtension

abbrev records : Fin 2 ⥤ Type := (Functor.const (Fin 2)).obj ((Nat × Bool) ⊕ Bool)

private def endpoint : ((Nat × Bool) ⊕ Bool) → ULift (Option Nat)
  | .inl (n, _) => ⟨some n⟩
  | .inr _ => ⟨none⟩

def readout : Readout records where
  app _ := ↾endpoint
  naturality _ _ _ := rfl

def lateRecords : Behavior records 0 where
  app {d} _ := if d = 1 then
    ({Sum.inl (7, false), Sum.inl (7, true), Sum.inr false, Sum.inr true} :
      Finset ((Nat × Bool) ⊕ Bool)) else ∅
  transport := by
    intro d e f g r member
    by_cases hd : d = 1
    · subst hd
      have he : e = 1 := le_antisymm (Fin.le_last e) (leOfHom g)
      subst he
      exact member
    · rw [if_neg hd] at member
      exact absurd member (Finset.notMem_empty r)

private def mode : ((Nat × Bool) ⊕ Bool) → Nat
  | .inl (_, b) => b.toNat
  | .inr _ => 0

def modes : Assignment lateRecords where
  app _ r _ := mode r
  coherent _ _ _ _ := rfl

def controls : Control readout lateRecords :=
  ⟨{ values := modes
     bounded _ r _ := by
       rcases r with ⟨n, b⟩ | b
       · change b.toNat ≤ 1
         cases b <;> decide
       · exact Nat.le_refl 0 }, Selection.diagonal modes⟩

def root : (totalFunctor (context readout)).Elements := ⟨0, ⟨lateRecords, controls⟩⟩

def future : (totalFunctor (context readout)).Elements :=
  ⟨1, (totalFunctor (context readout)).map (toLast 0) root.2⟩

def step : root ⟶ future := CategoryOfElements.homMk root future (toLast 0) rfl

def success (mode : Bool) : (MembershipTransport.generators (context readout)).obj future :=
  ⟨.inl (7, mode), by
    change Sum.inl (7, mode) ∈
      ({Sum.inl (7, false), Sum.inl (7, true), Sum.inr false, Sum.inr true} :
        Finset ((Nat × Bool) ⊕ Bool))
    cases mode <;> decide⟩

def stopped (kind : Bool) : (MembershipTransport.generators (context readout)).obj future :=
  ⟨.inr kind, by
    change Sum.inr kind ∈
      ({Sum.inl (7, false), Sum.inl (7, true), Sum.inr false, Sum.inr true} :
        Finset ((Nat × Bool) ⊕ Bool))
    cases kind <;> decide⟩

theorem no_root_record (r : (record readout).obj root) : False :=
  Finset.notMem_empty _ r.1.property

theorem false_mode_length : lookup (lengths readout future.2.2) (success false) = 7 := rfl

theorem true_mode_length : lookup (lengths readout future.2.2) (success true) = 8 := rfl

theorem false_mode_choice : (future.2.2.2.read (success false) : Fin 1) = 0 := rfl

theorem true_mode_choice : (future.2.2.2.read (success true) : Fin 2) = 1 := rfl

def filled (mode : Bool) : (record readout).obj future := ⟨success mode, fun _ => ⟨false⟩⟩

theorem complemented_entry (mode : Bool)
    (i : Fin (lookup (lengths readout future.2.2) (success mode))) :
    (((complement readout).app future (filled mode)).2 i).down = true := rfl

theorem stop_unchanged (kind : Bool) :
    (complement readout).app future (stoppedRecord readout future (stopped kind) rfl) =
      stoppedRecord readout future (stopped kind) rfl :=
  complement_stop readout future _ rfl

theorem distinct_stops :
    stoppedRecord readout future (stopped false) rfl ≠
      stoppedRecord readout future (stopped true) rfl := by
  intro same
  have records := congrArg (fun r => r.1.val) same
  cases records

def entry : records ⟶ bits (Fin 2) where
  app _ := ↾fun _ => ⟨false⟩
  naturality _ _ _ := rfl

theorem root_evidence_empty :
    (evidence (motive readout) (fillBody readout entry)).app root = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro Z member
  obtain ⟨w, _⟩ := (mem_fill_evidence_iff readout entry root Z).mp member
  exact no_root_record ((fill readout entry).app root w)

theorem future_filled_member (mode : Bool) :
    Behavior.pure (B := record readout) (filled mode) ∈
      (evidence (motive readout) (fillBody readout entry)).app future :=
  (mem_fill_evidence_iff readout entry future _).mpr ⟨success mode, rfl⟩

theorem future_stopped_member (kind : Bool) :
    Behavior.pure (B := record readout) (stoppedRecord readout future (stopped kind) rfl) ∈
      (evidence (motive readout) (fillBody readout entry)).app future := by
  apply (mem_fill_evidence_iff readout entry future _).mpr
  refine ⟨stopped kind, congrArg (Behavior.pure (B := record readout)) ?_⟩
  exact Sigma.ext rfl (heq_of_eq (stop_payload_unique readout future (stopped kind) rfl _ _))

theorem extension_future_member (r : (record readout).obj future)
    (member : Behavior.pure (B := record readout) r ∈
      (evidence (motive readout) (fillBody readout entry)).app future) :
    r ∈ ((extend (motive readout) (fillBody readout entry)).app root PUnit.unit).app step := by
  classical
  refine Finset.mem_biUnion.mpr ⟨_, member, ?_⟩
  change r ∈ ({(record readout).map (𝟙 future) r} : Finset _)
  rw [(record readout).map_id_apply]
  exact Finset.mem_singleton_self r

theorem root_extension_success (mode : Bool) :
    filled mode ∈
      ((extend (motive readout) (fillBody readout entry)).app root PUnit.unit).app step :=
  extension_future_member (filled mode) (future_filled_member mode)

theorem root_extension_stop (kind : Bool) :
    stoppedRecord readout future (stopped kind) rfl ∈
      ((extend (motive readout) (fillBody readout entry)).app root PUnit.unit).app step :=
  extension_future_member _ (future_stopped_member kind)

theorem target_extension_success (mode : Bool) :
    (complement readout).app future (filled mode) ∈
      (target readout ((extend (motive readout) (fillBody readout entry)).app root PUnit.unit)).app
        step := by
  classical
  rw [target_future]
  exact Finset.mem_image.mpr ⟨filled mode, root_extension_success mode, rfl⟩

end MinervaOrder.FutureEvidence.RecordControl.Examples

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.Examples.records' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.Examples.records

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.Examples.readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.Examples.readout

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.Examples.lateRecords' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.Examples.lateRecords

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.Examples.modes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.Examples.modes

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.Examples.controls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.Examples.controls

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.Examples.root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.Examples.root

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.Examples.future' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.Examples.future

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.Examples.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.Examples.step

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.Examples.success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.Examples.success

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.Examples.stopped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.Examples.stopped

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.Examples.no_root_record' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.Examples.no_root_record

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.Examples.false_mode_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.Examples.false_mode_length

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.Examples.true_mode_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.Examples.true_mode_length

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.Examples.false_mode_choice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.Examples.false_mode_choice

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.Examples.true_mode_choice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.Examples.true_mode_choice

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.Examples.filled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.Examples.filled

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.Examples.complemented_entry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.Examples.complemented_entry

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.Examples.stop_unchanged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.Examples.stop_unchanged

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.Examples.distinct_stops' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.Examples.distinct_stops

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.Examples.entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.Examples.entry

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.Examples.root_evidence_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.Examples.root_evidence_empty

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.Examples.future_filled_member' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.Examples.future_filled_member

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.Examples.future_stopped_member' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.Examples.future_stopped_member

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.Examples.extension_future_member' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.Examples.extension_future_member

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.Examples.root_extension_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.Examples.root_extension_success

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.Examples.root_extension_stop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.Examples.root_extension_stop

/-- info: 'MinervaOrder.FutureEvidence.RecordControl.Examples.target_extension_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RecordControl.Examples.target_extension_success
