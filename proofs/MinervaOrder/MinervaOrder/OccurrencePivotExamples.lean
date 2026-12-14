import MinervaOrder.OccurrenceHistory

/-!
# Positive guards retain a hidden assignment in first offers

Drivers T₁, F₁, T₂, F₂, P are free. Lower, upper, and clause readers require
their first offer from P. The two terminal executions encode 00 and 11.
-/

namespace MinervaOrder.OccurrenceHistory.PivotExamples

open SignedEnvelope Spine

def guard (s : Fin 11 → ℕ) (i : Fin 11) : Bool := match i.val with
  | 5 => s 4 == 1 && (s 0 == 1 || s 1 == 1)
  | 6 => s 4 == 1 || (s 0 == 1 && s 1 == 1)
  | 7 => s 4 == 1 && (s 2 == 1 || s 3 == 1)
  | 8 => s 4 == 1 || (s 2 == 1 && s 3 == 1)
  | 9 => s 4 == 1 && (s 1 == 1 || s 2 == 1)
  | 10 => s 4 == 1 && (s 0 == 1 || s 3 == 1)
  | _ => true

def context : Context (fun _ : Fin 11 => 1) :=
  ⟨0, fun s => ⟨fun i => if guard s.1 i then 1 else s.1 i, by
    intro i
    change (if guard s.1 i then 1 else s.1 i) ≤ 1
    split
    · exact le_rfl
    · exact s.2 i⟩, ⟨fun _ => 0, by decide⟩⟩

def event (i : Fin 11) : Increment context := ⟨i, 1, Nat.zero_lt_one⟩

def leftWord : List (Increment context) := [1, 3, 4, 0, 2, 5, 6, 7, 8, 9, 10].map event
def rightWord : List (Increment context) := [0, 2, 4, 1, 3, 5, 6, 7, 8, 9, 10].map event

def endpoint : State context × Ledger context :=
  (⟨⟨fun _ => 1, by decide⟩, by decide⟩,
    {.offer (event 0) none, .offer (event 1) none, .offer (event 2) none,
     .offer (event 3) none, .offer (event 4) none,
     .offer (event 5) (some (event 4)), .offer (event 6) (some (event 4)),
     .offer (event 7) (some (event 4)), .offer (event 8) (some (event 4)),
     .offer (event 9) (some (event 4)), .offer (event 10) (some (event 4))})

theorem equal_terminal_ledgers :
    replay context leftWord (initial context) = some endpoint ∧
    replay context rightWord (initial context) = some endpoint := by
  constructor <;> decide

theorem endpoint_has_no_losses (a b : Increment context) : .lost a b ∉ endpoint.2 := by
  simp [endpoint]

theorem endpoint_terminal : (system context).Terminal endpoint.1 := by
  intro a s step
  have enabled := step.1.1
  change 1 < (context.network endpoint.1.1).1 a.coordinate at enabled
  have bound := (context.network endpoint.1.1).2 a.coordinate
  change (context.network endpoint.1.1).1 a.coordinate ≤ 1 at bound
  omega

end MinervaOrder.OccurrenceHistory.PivotExamples

/-- info: 'MinervaOrder.OccurrenceHistory.PivotExamples.equal_terminal_ledgers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.PivotExamples.equal_terminal_ledgers

/-- info: 'MinervaOrder.OccurrenceHistory.PivotExamples.endpoint_has_no_losses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.PivotExamples.endpoint_has_no_losses

/-- info: 'MinervaOrder.OccurrenceHistory.PivotExamples.endpoint_terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.PivotExamples.endpoint_terminal
