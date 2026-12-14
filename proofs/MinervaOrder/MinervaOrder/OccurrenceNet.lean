import MinervaOrder.PetriRealization
import MinervaOrder.OccurrenceHistory

/-!
# Resource nets carrying the scoped opportunity observer

Reachable decorated states denote existing selected histories. Markings may
represent the same history, and transition copies keep their logical label.
No constructor, finite checker, or source-extraction claim is introduced.
-/

namespace MinervaOrder.OccurrenceNet

open Spine OccurrenceHistory PetriNet

variable {ι P T : Type*} [DecidableEq ι] [Fintype ι] {h : ι → ℕ}
  {C : Context h} {N : PetriNet.Net P T}

abbrev Certificate (N : PetriNet.Net P T) (C : Context h) :=
  ResourceCertificate N (OccurrenceHistory.system C) (seed C)

def initial (_E : Certificate N C) : ReachableMarking N × Ledger C :=
  (ReachableMarking.start N, initialLedger C)

def Represented (E : Certificate N C) :=
  {z : ReachableMarking N × Ledger C // (E.observed (update C)).Reach (initial E) z}

namespace Represented

variable {E : Certificate N C}

def start (E : Certificate N C) : Represented E := ⟨initial E, LTS.Reach.refl _ _⟩

def history (z : Represented E) : History C :=
  ⟨E.observe z.1, by
    obtain ⟨q, hq, heq⟩ := (E.observed_bisimulation (update C)).1.reach
      (E.observed_initial (initialLedger C)) z.2
    exact heq ▸ hq⟩

def system (E : Certificate N C) : LTS (Represented E) (Increment C) :=
  ⟨fun z a z' => (E.observed (update C)).step z.1 a z'.1⟩

theorem history_start (E : Certificate N C) : (start E).history = History.start C :=
  Subtype.ext (E.observed_initial (initialLedger C))

theorem bisimulation (E : Certificate N C) :
    Bisimulation (system E) (History.transition C) (fun z q => z.history = q) := by
  constructor
  · rintro z q rfl a z' step
    obtain ⟨q', hq, heq⟩ := (E.observed_bisimulation (update C)).1 rfl step
    refine ⟨z'.history, ?_, rfl⟩
    change (observed C).step (E.observe z.1) a (E.observe z'.1)
    rw [heq]
    exact hq
  · rintro q z rfl a q' step
    obtain ⟨z', hz, heq⟩ := (E.observed_bisimulation (update C)).2 rfl step
    exact ⟨⟨z', z.2.tail hz⟩, hz, Subtype.ext heq⟩

theorem continuation_lift (z : Represented E) {q : History C} {w : List (Increment C)}
    (path : (History.transition C).Path w z.history q) :
    ∃ z', (system E).Path w z z' ∧ z'.history = q :=
  (bisimulation E).2.path rfl path

theorem history_surjective (E : Certificate N C) :
    Function.Surjective (history (E := E)) := by
  intro q
  obtain ⟨z, _, heq⟩ := (bisimulation E).2.reach (history_start E) (History.start_reach q)
  exact ⟨z, heq⟩

theorem terminal_iff (z : Represented E) :
    (system E).Terminal z ↔ (History.transition C).Terminal z.history :=
  (bisimulation E).terminal_iff rfl

theorem history_eq_iff (z z' : Represented E) :
    z.history = z'.history ↔ E.decode z.1.1 = E.decode z'.1.1 ∧ z.1.2 = z'.1.2 := by
  constructor
  · intro heq
    have hv : (E.decode z.1.1, z.1.2) = (E.decode z'.1.1, z'.1.2) :=
      congrArg Subtype.val heq
    exact Prod.mk.inj hv
  · rintro ⟨hs, hL⟩
    exact Subtype.ext (Prod.ext hs hL)

theorem path_length_bound {z z' : Represented E} {w : List (Increment C)}
    (path : (system E).Path w z z') : w.length ≤ Fintype.card (Increment C) := by
  obtain ⟨q, hq, _⟩ := (bisimulation E).1.path rfl path
  obtain ⟨s, hs, _⟩ := History.projection.1.path rfl hq
  exact OccurrenceHistory.path_length_bound hs

end Represented

/-- info: 'MinervaOrder.OccurrenceNet.Represented.history_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceNet.Represented.history_start
/-- info: 'MinervaOrder.OccurrenceNet.Represented.bisimulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceNet.Represented.bisimulation
/-- info: 'MinervaOrder.OccurrenceNet.Represented.continuation_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceNet.Represented.continuation_lift
/-- info: 'MinervaOrder.OccurrenceNet.Represented.history_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceNet.Represented.history_surjective
/-- info: 'MinervaOrder.OccurrenceNet.Represented.terminal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceNet.Represented.terminal_iff
/-- info: 'MinervaOrder.OccurrenceNet.Represented.history_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceNet.Represented.history_eq_iff
/-- info: 'MinervaOrder.OccurrenceNet.Represented.path_length_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceNet.Represented.path_length_bound

end MinervaOrder.OccurrenceNet
