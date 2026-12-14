import Minerva.Experiments.FutureEvidence.GrammarDemandGate

/-!
# Coverage of original signed uses by full-row checks

An exposure retains the displayed use and the demand test on the signed
restriction of its producer's actual tail. Its competitors may be born at
any later world. Both row membership and equality use the original typed
diagram, even when a comparison is made at a different cut.
-/

namespace Minerva.Experiments.FutureEvidence.SignedGateCoverage

open CategoryTheory
open MinervaOrder.FutureEvidence
open MinervaOrder.FutureEvidence.Refinement (NegativeTail)
open ReceiptDemandGate (PureDemand Exposed DemandSafe)

universe u v

variable {W : Type u} [PartialOrder W] {A X : W ⥤ Type u}
variable {Θ : (diagram A).Elements ⥤ Type u} {c : W} {R : Behavior A c}

/-- The original activation, including support and its test on this producer and tail. -/
structure Exposure (π : X ⟶ A) (N : NegativeTail Θ) (D : PureDemand π Θ)
    (δ : Θ.obj ⟨c, R⟩) where
  world : W
  fromRoot : c ⟶ world
  value : X.obj world
  supported : π.app world value ∈ R.app fromRoot
  active : Exposed π N D δ fromRoot value supported

variable {π : X ⟶ A} {N : NegativeTail Θ} {D : PureDemand π Θ} {δ : Θ.obj ⟨c, R⟩}

namespace Exposure

variable (e : Exposure π N D δ)

abbrev anchor : A.obj e.world := π.app e.world e.value

/-- A complete original row disagrees with the anchored pure return. -/
def BadPair {w : W} (g : e.world ⟶ w) (b : A.obj w) : Prop :=
  b ∈ R.app (e.fromRoot ≫ g) ∧ b ≠ A.map g e.anchor

/-- The full row at this future consists of exactly the transported anchor. -/
def ExactRow {w : W} (g : e.world ⟶ w) : Prop :=
  R.app (e.fromRoot ≫ g) = {A.map g e.anchor}

theorem exactRow_iff_no_badPair {w : W} (g : e.world ⟶ w) :
    e.ExactRow g ↔ ∀ b : A.obj w, ¬ e.BadPair g b := by
  constructor
  · intro exactRow b ⟨member, different⟩
    exact different (Finset.mem_singleton.mp (exactRow ▸ member))
  · intro exclude
    apply Finset.ext
    intro b
    rw [Finset.mem_singleton]
    constructor
    · intro member
      by_contra different
      exact exclude b ⟨member, different⟩
    · rintro rfl
      exact R.transport e.fromRoot g e.supported

theorem suffix_eq_iff_exactRow :
    R.restrict e.fromRoot = Behavior.pure e.anchor ↔ ∀ (w : W) (g : e.world ⟶ w), e.ExactRow g :=
  ⟨fun eq _ g => congrArg (fun S : Behavior A e.world => S.app g) eq, fun rows => Behavior.ext (fun w g => rows w g)⟩

/-- The distinction survives transport to this comparison world. -/
def InWindow {w z : W} (g : e.world ⟶ w) (b : A.obj w) (k : w ⟶ z) : Prop :=
  A.map k b ≠ A.map (g ≫ k) e.anchor

/-- Both members persist in the full checked row while this distinction survives. -/
theorem wide_of_inWindow {w z : W} {g : e.world ⟶ w} {b : A.obj w}
    (member : b ∈ R.app (e.fromRoot ≫ g)) (k : w ⟶ z) (survives : e.InWindow g b k) :
    1 < (R.app (e.fromRoot ≫ g ≫ k)).card := by
  apply lt_of_not_ge
  intro thin
  exact survives (Finset.card_le_one.mp thin _ (R.transport (e.fromRoot ≫ g) k member)
    _ (R.transport e.fromRoot (g ≫ k) e.supported))

/-- Only equality with this anchor, on members of this source row, must reflect. -/
def Reflects {w z : W} (g : e.world ⟶ w) (k : w ⟶ z) : Prop :=
  ∀ b ∈ R.app (e.fromRoot ≫ g), A.map k b = A.map (g ≫ k) e.anchor → b = A.map g e.anchor

/-- A successful full-row check proves original-row exactness on its certified region. -/
theorem row_eq_singleton_of_reflects {w z : W} (g : e.world ⟶ w) (k : w ⟶ z)
    (reflects : e.Reflects g k) (thin : (R.app (e.fromRoot ≫ g ≫ k)).card ≤ 1) : e.ExactRow g := by
  apply (e.exactRow_iff_no_badPair g).mpr
  rintro b ⟨member, different⟩
  exact (not_lt_of_ge thin) (e.wide_of_inWindow member k (fun eq => different (reflects b member eq)))

end Exposure

/-- Exact characterization at the actual signed point, quantified over all original exposures. -/
theorem demandSafe_iff_no_badPair :
    DemandSafe π N D δ ↔ ∀ (e : Exposure π N D δ) (w : W) (g : e.world ⟶ w) (b : A.obj w),
      ¬ e.BadPair g b := by
  constructor
  · intro safe e w g
    apply (e.exactRow_iff_no_badPair g).mp
    exact e.suffix_eq_iff_exactRow.mp (safe _ e.fromRoot e.value e.supported e.active) w g
  · intro exclude d f x hx active
    let e : Exposure π N D δ := ⟨d, f, x, hx, active⟩
    exact e.suffix_eq_iff_exactRow.mpr (fun w g => (e.exactRow_iff_no_badPair g).mpr (exclude e w g))

theorem not_demandSafe_iff_exists_badPair :
    ¬ DemandSafe π N D δ ↔ ∃ (e : Exposure π N D δ) (w : W) (g : e.world ⟶ w) (b : A.obj w),
      e.BadPair g b := by
  rw [GrammarDemandGate.not_demandSafe_iff_witness δ]
  constructor
  · rintro ⟨w⟩
    let e : Exposure π N D δ := ⟨w.useWorld, w.useArrow, w.display, w.member, w.active⟩
    exact ⟨e, w.challengerWorld, w.future, w.challenger, w.challengerMember, w.distinct⟩
  · rintro ⟨e, w, g, b, member, different⟩
    exact ⟨⟨e.world, e.fromRoot, e.value, e.supported, e.active, w, g, b, member, different⟩⟩

/-- The represented cuts of one signed run. Missing indices may be skipped or beyond termination.
Each recorded use carries its original activation. A relevant check is an event at a reached cut. -/
structure Trace (π : X ⟶ A) (N : NegativeTail Θ) (D : PureDemand π Θ) (δ : Θ.obj ⟨c, R⟩) where
  cuts : Set ℕ
  world : cuts →o W
  rooted : ∀ i, c ≤ world i
  uses : cuts → Finset (Exposure π N D δ)
  use_world : ∀ i e, e ∈ uses i → e.world = world i
  checked : cuts → Exposure π N D δ → Prop

namespace Trace

variable (r : Trace π N D δ)

/-- The arrow from an original use to a later represented row on this trace. -/
abbrev fromUse {e : Exposure π N D δ} {i j : r.cuts}
    (atWorld : e.world = r.world i) (later : i ≤ j) : e.world ⟶ r.world j :=
  homOfLE (atWorld.le.trans (r.world.monotone later))

/-- Success is a claim about all relevant events and the complete rows of the given producer. -/
def ChecksSucceedFor (e : Exposure π N D δ) : Prop :=
  ∀ t : r.cuts, r.checked t e → (R.app (homOfLE (r.rooted t))).card ≤ 1

/-- An original exposure on this run has a later reached check in the comparison window.
The source witness world may lie between represented cuts. -/
def ChecksWindow (e : Exposure π N D δ) {w : W} (g : e.world ⟶ w) (b : A.obj w) : Prop :=
  ∃ i t : r.cuts, e ∈ r.uses i ∧ i ≤ t ∧ r.checked t e ∧
    ∃ k : w ⟶ r.world t, e.InWindow g b k

theorem exists_failedCheck_of_checksWindow {e : Exposure π N D δ} {w : W} {g : e.world ⟶ w}
    {b : A.obj w} (bad : e.BadPair g b) (covered : r.ChecksWindow e g b) :
    ∃ t : r.cuts, r.checked t e ∧ 1 < (R.app (homOfLE (r.rooted t))).card := by
  obtain ⟨_, t, _, _, checked, k, survives⟩ := covered
  exact ⟨t, checked, e.wide_of_inWindow bad.1 k survives⟩

/-- The selected exposures and later represented rows delimit this path judgment. Selecting all
exposures at their worlds gives semantic path safety. Selecting the recorded uses gives T1's
actual-use scope. -/
def PathSafeFor (selected : r.cuts → Exposure π N D δ → Prop) : Prop :=
  ∀ (i : r.cuts) (e : Exposure π N D δ), selected i e → ∀ (atWorld : e.world = r.world i)
    (j : r.cuts) (later : i ≤ j), e.ExactRow (r.fromUse atWorld later)

/-- Coverage on this very run for each offending member at a represented later row. -/
def CoversPath (selected : r.cuts → Exposure π N D δ → Prop) : Prop :=
  ∀ (i : r.cuts) (e : Exposure π N D δ), selected i e → ∀ (atWorld : e.world = r.world i)
    (j : r.cuts) (later : i ≤ j) (b : A.obj (r.world j)), e.BadPair (r.fromUse atWorld later) b →
    ∃ (t : r.cuts) (afterWitness : j ≤ t), r.checked t e ∧
      e.InWindow (r.fromUse atWorld later) b (homOfLE (r.world.monotone afterWitness))

/-- T1 detection. The exhibited event has a natural-number cut index on this trace. -/
theorem exists_failedCheck_of_not_pathSafeFor {selected : r.cuts → Exposure π N D δ → Prop}
    (cover : r.CoversPath selected) (violated : ¬ r.PathSafeFor selected) :
    ∃ (i : r.cuts) (e : Exposure π N D δ), selected i e ∧ e.world = r.world i ∧
      ∃ t : r.cuts, i ≤ t ∧ r.checked t e ∧ 1 < (R.app (homOfLE (r.rooted t))).card := by
  by_contra none
  apply violated
  intro i e chosen atWorld j later
  apply (e.exactRow_iff_no_badPair _).mpr
  intro b bad
  obtain ⟨t, afterWitness, checked, survives⟩ := cover i e chosen atWorld j later b bad
  exact none ⟨i, e, chosen, atWorld, t, later.trans afterWitness, checked,
    e.wide_of_inWindow bad.1 (homOfLE (r.world.monotone afterWitness)) survives⟩

/-- T1 authorization in the selected scope additionally requires successful checks. -/
theorem pathSafeFor_of_coverage {selected : r.cuts → Exposure π N D δ → Prop}
    (cover : r.CoversPath selected)
    (succeeds : ∀ i e, selected i e → e.world = r.world i → r.ChecksSucceedFor e) : r.PathSafeFor selected := by
  by_contra violated
  obtain ⟨i, e, chosen, atWorld, t, _, checked, wide⟩ := r.exists_failedCheck_of_not_pathSafeFor cover violated
  exact (not_lt_of_ge (succeeds i e chosen atWorld t checked)) wide

theorem pathSafeFor_of_demandSafe (safe : DemandSafe π N D δ)
    (selected : r.cuts → Exposure π N D δ → Prop) : r.PathSafeFor selected := by
  intro i e _ atWorld j later
  exact e.suffix_eq_iff_exactRow.mp (safe _ e.fromRoot e.value e.supported e.active) _ (r.fromUse atWorld later)

/-- Every bounded observation has finitely many represented cuts, including on an unbounded trace. -/
theorem finite_prefix_cuts (n : ℕ) : {i : r.cuts | (i : ℕ) ≤ n}.Finite :=
  (Set.finite_le_nat n).preimage Subtype.val_injective.injOn

/-- Finite observation through index `n`. Both the original use and the later complete row
occur among the represented cuts through `n`, with the same signed profile and activation. -/
def PrefixSafe (n : ℕ) : Prop :=
  ∀ (i : r.cuts) (e : Exposure π N D δ) (used : e ∈ r.uses i) (j : r.cuts) (later : i ≤ j),
    (j : ℕ) ≤ n → e.ExactRow (r.fromUse (r.use_world i e used) later)

/-- T5 on one run. The scope records actual uses and every represented later full row. -/
theorem actualUseSafe_iff_all_prefixes :
    r.PathSafeFor (fun i e => e ∈ r.uses i) ↔ ∀ n : ℕ, r.PrefixSafe n := by
  constructor
  · intro safe _ i e used j later _
    exact safe i e used (r.use_world i e used) j later
  · intro prefixes i e used _ j later
    exact prefixes j.val i e used j later le_rfl

/-- This finite observation contains both the original use and the witness world, in order. -/
def RepresentsThrough (n : ℕ) (e : Exposure π N D δ) (w : W) : Prop :=
  ∃ i j : r.cuts, e ∈ r.uses i ∧ i ≤ j ∧ (j : ℕ) ≤ n ∧ r.world j = w

end Trace

/-- The semantic core of T2. The family and its admission relation are parameters. Each
original witness selects a compatible member, while success ranges over every relevant check
on every admitted member for that exposure. The run index can include a history and its
continuation. Feasibility at an actual cut and native correspondence are separate obligations. -/
theorem demandSafe_of_checked_coverage {Run : Type v} (observe : Run → Trace π N D δ)
    (admitted : Exposure π N D δ → Run → Prop)
    (cover : ∀ (e : Exposure π N D δ) (w : W) (g : e.world ⟶ w) (b : A.obj w), e.BadPair g b →
      ∃ r : Run, admitted e r ∧ (observe r).ChecksWindow e g b)
    (succeeds : ∀ e r, admitted e r → (observe r).ChecksSucceedFor e) : DemandSafe π N D δ := by
  apply demandSafe_iff_no_badPair.mpr
  intro e w g b bad
  obtain ⟨r, allowed, checkedWindow⟩ := cover e w g b bad
  obtain ⟨t, checked, wide⟩ := (observe r).exists_failedCheck_of_checksWindow bad checkedWindow
  exact (not_lt_of_ge (succeeds e r allowed t checked)) wide

/-- T5 for a whole frame. The finite observations belong to the same signed point. Every
frame disagreement must occur together with its actual original exposure in one admitted
observation, even if it lies off a particular execution path. -/
theorem demandSafe_iff_all_finite_observations {Index : Type v} (observe : Index → Trace π N D δ)
    (through : Index → ℕ) (admitted : Set Index)
    (cover : ∀ (e : Exposure π N D δ) (w : W) (g : e.world ⟶ w) (b : A.obj w), e.BadPair g b →
      ∃ s ∈ admitted, (observe s).RepresentsThrough (through s) e w) :
    DemandSafe π N D δ ↔ ∀ s ∈ admitted, (observe s).PrefixSafe (through s) := by
  constructor
  · intro safe s _
    apply (observe s).actualUseSafe_iff_all_prefixes.mp _ (through s)
    exact (observe s).pathSafeFor_of_demandSafe safe _
  · intro prefixes
    apply demandSafe_iff_no_badPair.mpr
    intro e w g b bad
    obtain ⟨s, allowed, i, j, used, later, observed, rfl⟩ := cover e w g b bad
    have exactRow := prefixes s allowed i e used j later observed
    exact (e.exactRow_iff_no_badPair g).mp exactRow b bad

end Minerva.Experiments.FutureEvidence.SignedGateCoverage

/-- info: 'Minerva.Experiments.FutureEvidence.SignedGateCoverage.Exposure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedGateCoverage.Exposure

/-- info: 'Minerva.Experiments.FutureEvidence.SignedGateCoverage.Exposure.anchor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedGateCoverage.Exposure.anchor

/-- info: 'Minerva.Experiments.FutureEvidence.SignedGateCoverage.Exposure.BadPair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedGateCoverage.Exposure.BadPair

/-- info: 'Minerva.Experiments.FutureEvidence.SignedGateCoverage.Exposure.ExactRow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedGateCoverage.Exposure.ExactRow

/-- info: 'Minerva.Experiments.FutureEvidence.SignedGateCoverage.Exposure.exactRow_iff_no_badPair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedGateCoverage.Exposure.exactRow_iff_no_badPair

/-- info: 'Minerva.Experiments.FutureEvidence.SignedGateCoverage.Exposure.suffix_eq_iff_exactRow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedGateCoverage.Exposure.suffix_eq_iff_exactRow

/-- info: 'Minerva.Experiments.FutureEvidence.SignedGateCoverage.Exposure.InWindow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedGateCoverage.Exposure.InWindow

/-- info: 'Minerva.Experiments.FutureEvidence.SignedGateCoverage.Exposure.wide_of_inWindow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedGateCoverage.Exposure.wide_of_inWindow

/-- info: 'Minerva.Experiments.FutureEvidence.SignedGateCoverage.Exposure.Reflects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedGateCoverage.Exposure.Reflects

/-- info: 'Minerva.Experiments.FutureEvidence.SignedGateCoverage.Exposure.row_eq_singleton_of_reflects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedGateCoverage.Exposure.row_eq_singleton_of_reflects

/-- info: 'Minerva.Experiments.FutureEvidence.SignedGateCoverage.demandSafe_iff_no_badPair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedGateCoverage.demandSafe_iff_no_badPair

/-- info: 'Minerva.Experiments.FutureEvidence.SignedGateCoverage.not_demandSafe_iff_exists_badPair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedGateCoverage.not_demandSafe_iff_exists_badPair

/-- info: 'Minerva.Experiments.FutureEvidence.SignedGateCoverage.Trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedGateCoverage.Trace

/-- info: 'Minerva.Experiments.FutureEvidence.SignedGateCoverage.Trace.fromUse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedGateCoverage.Trace.fromUse

/-- info: 'Minerva.Experiments.FutureEvidence.SignedGateCoverage.Trace.ChecksSucceedFor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedGateCoverage.Trace.ChecksSucceedFor

/-- info: 'Minerva.Experiments.FutureEvidence.SignedGateCoverage.Trace.ChecksWindow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedGateCoverage.Trace.ChecksWindow

/-- info: 'Minerva.Experiments.FutureEvidence.SignedGateCoverage.Trace.exists_failedCheck_of_checksWindow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedGateCoverage.Trace.exists_failedCheck_of_checksWindow

/-- info: 'Minerva.Experiments.FutureEvidence.SignedGateCoverage.Trace.PathSafeFor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedGateCoverage.Trace.PathSafeFor

/-- info: 'Minerva.Experiments.FutureEvidence.SignedGateCoverage.Trace.CoversPath' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedGateCoverage.Trace.CoversPath

/-- info: 'Minerva.Experiments.FutureEvidence.SignedGateCoverage.Trace.exists_failedCheck_of_not_pathSafeFor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedGateCoverage.Trace.exists_failedCheck_of_not_pathSafeFor

/-- info: 'Minerva.Experiments.FutureEvidence.SignedGateCoverage.Trace.pathSafeFor_of_coverage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedGateCoverage.Trace.pathSafeFor_of_coverage

/-- info: 'Minerva.Experiments.FutureEvidence.SignedGateCoverage.Trace.pathSafeFor_of_demandSafe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedGateCoverage.Trace.pathSafeFor_of_demandSafe

/-- info: 'Minerva.Experiments.FutureEvidence.SignedGateCoverage.Trace.finite_prefix_cuts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedGateCoverage.Trace.finite_prefix_cuts

/-- info: 'Minerva.Experiments.FutureEvidence.SignedGateCoverage.Trace.PrefixSafe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedGateCoverage.Trace.PrefixSafe

/-- info: 'Minerva.Experiments.FutureEvidence.SignedGateCoverage.Trace.actualUseSafe_iff_all_prefixes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedGateCoverage.Trace.actualUseSafe_iff_all_prefixes

/-- info: 'Minerva.Experiments.FutureEvidence.SignedGateCoverage.Trace.RepresentsThrough' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedGateCoverage.Trace.RepresentsThrough

/-- info: 'Minerva.Experiments.FutureEvidence.SignedGateCoverage.demandSafe_of_checked_coverage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedGateCoverage.demandSafe_of_checked_coverage

/-- info: 'Minerva.Experiments.FutureEvidence.SignedGateCoverage.demandSafe_iff_all_finite_observations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.SignedGateCoverage.demandSafe_iff_all_finite_observations
