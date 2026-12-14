import Minerva.Transition.PairedRowObservation
import Minerva.Verification.Desc.OnceTwoSlot

set_option autoImplicit false

/-!
# The reachable information at the two native ports

Only offered suspensions can be called. A retired cell can still differ in
the generated Store after discard. The key retains its public view and just
the private bits a remaining force can return.
-/

open Aeneas Aeneas.Std affectio

namespace Minerva.Verification.Desc.OnceTwoSlot

open Minerva.Transition.TypedExitTesting (Client Ending)
open Minerva.Transition.PairedRowSpend (Runs Safe initial ends_iff_exists_runs)
open Minerva.Transition.PairedRowObservation (Match)

def Residual : View → Type
  | .both => Option (Bool × Bool)
  | .one _ _ => Option Bool
  | .done _ _ _ => Unit

def residual : (v : View) → Entrance → Residual v
  | .both, .home left right => some (left, right)
  | .both, .foreign => none
  | .one used _, i => answer .force used.other i
  | .done _ _ _, _ => ()

private theorem initial_key_injective {i j : Entrance}
    (same : residual .both i = residual .both j) : i = j := by
  cases i with
  | home l r =>
    cases j with
    | home l' r' =>
      change some (l, r) = some (l', r') at same
      obtain ⟨hl, hr⟩ := Prod.mk.inj (Option.some.inj same)
      rw [hl, hr]
    | foreign => cases same
  | foreign =>
    cases j with
    | home _ _ => cases same
    | foreign => rfl

private theorem same_row {v : View} (a : Command v) (i j : Entrance)
    (same : residual v i = residual v j) :
    answer a.port a.pick.side i = answer a.port a.pick.side j ∧
    fee a.port i = fee a.port j ∧
    residual (next a (answer a.port a.pick.side i)) i =
      residual (next a (answer a.port a.pick.side i)) j := by
  obtain ⟨pick, port⟩ := a
  cases pick with
  | first side =>
    obtain rfl := initial_key_injective same
    exact ⟨rfl, rfl, rfl⟩
  | last side prior =>
    cases i <;> cases j <;> cases side <;> cases port <;>
      simp_all [residual, answer, fee, next, Pick.side, Pick.finish, Side.other]

/-- The actual paired row at the second Store delivers the same reply and
charge, and its writeback has the same residual key. -/
theorem residual_match :
    Match pricing (fun {v} i j => residual v i = residual v j) where
  continuing := by
    intro v i j a q i' k same paid
    obtain ⟨rfl, h, rfl⟩ := (step_iff ..).1 paid
    change Entrance at i'
    subst i'
    obtain ⟨reply, cost, successor⟩ := same_row a i j same
    exact ⟨j, fee a.port i, (step_iff ..).2 ⟨reply, rfl, cost⟩, successor, Nat.le_refl _⟩
  terminalReason := by
    intro _ _ _ _ reason
    exact reason.elim
  terminalSpend := by
    intro _ _ _ _ reason
    exact reason.elim

private def forceProbe {v : View} (pick : Pick v) (want : Option Bool) : Client interface 1 v :=
  .act ⟨pick, .force⟩ fun r => .halt (decide ((show Option Bool from r) = want))

private theorem forceProbe_ends {v : View} (pick : Pick v) (want : Option Bool) (i : Entrance) :
    (forceProbe pick want).Ends i (.verdict true) ↔ answer .force pick.side i = want := by
  constructor
  · rintro (⟨reason, _⟩ | ⟨r, j, ⟨k, paid⟩, ending⟩)
    · exact reason.elim
    · obtain ⟨rfl, _, _⟩ := (step_iff ..).1 paid
      change Ending.verdict true =
        Ending.verdict (decide ((show Option Bool from answer .force pick.side i) = want)) at ending
      exact of_decide_eq_true (p := (show Option Bool from answer .force pick.side i) = want)
        (Ending.verdict.inj ending.symm)
  · intro hit
    refine Or.inr ⟨answer .force pick.side i, i, ⟨fee .force i, (step_iff ..).2 ⟨rfl, rfl, rfl⟩⟩, ?_⟩
    change Ending.verdict true =
      Ending.verdict (decide ((show Option Bool from answer .force pick.side i) = want))
    simp [hit]

/-- Every distinction in the residual key has a one-command force test.
Equal keys preserve all finite-depth endings and all budget caps. -/
theorem residual_eq_iff_observations {v : View} (i j : Entrance) :
    residual v i = residual v j ↔
      ∀ (d : Nat) (c : Client interface d v),
        (∀ e, c.Ends i e ↔ c.Ends j e) ∧
        (∀ b, Safe pricing c (initial (· = i)) b ↔ Safe pricing c (initial (· = j)) b) := by
  refine ⟨fun same _ c => residual_match.observations (fun eq => eq.symm) c same, ?_⟩
  intro obs
  have same (pick : Pick v) : answer .force pick.side i = answer .force pick.side j := by
    let want : Option Bool := answer .force pick.side i
    have hit := (forceProbe_ends pick want i).mpr rfl
    have seen := ((obs 1 (forceProbe pick want)).1 (.verdict true)).mp hit
    exact ((forceProbe_ends pick want j).mp seen).symm
  cases v with
  | both =>
    have left := same (.first .left)
    have right := same (.first .right)
    cases i <;> cases j
    · change some _ = some _ at left right
      exact congrArg some (Prod.ext (Option.some.inj left) (Option.some.inj right))
    · cases left
    · cases left
    · rfl
  | one used first => exact same (.last used first)
  | done => rfl

/-- Both worlds reach the view by a generated discard row. Their remaining
calls agree in every typed client's endings and budget, despite distinct Stores. -/
theorem erase_retired_allowance :
    let a : Command .both := ⟨.first .left, .discard⟩
    let v := View.one .left .discard
    let i := Entrance.home false true
    let j := Entrance.home true true
    Step i a (some ()) i 0 ∧ Step j a (some ()) j 0 ∧
    store v i ≠ store v j ∧
    ∀ (d : Nat) (c : Client interface d v),
      (∀ e, c.Ends i e ↔ c.Ends j e) ∧
      (∀ b, Safe pricing c (initial (· = i)) b ↔ Safe pricing c (initial (· = j)) b) := by
  dsimp only
  refine ⟨(step_iff ..).2 ⟨rfl, rfl, rfl⟩, (step_iff ..).2 ⟨rfl, rfl, rfl⟩, ?_, ?_⟩
  · intro same
    have allowanceEq := congrArg (fun s : desc.Store => s.resources.val[0]?.map (·.allowance)) same
    change some (0#u64) = some (1#u64) at allowanceEq
    have different : ¬ some (0#u64) = some (1#u64) := by decide
    exact different allowanceEq
  · intro d c
    exact residual_match.observations (fun same => same.symm) c rfl

private def forceRemaining : Client interface 1 (.one .left .discard) :=
  forceProbe (.last .left .discard) (some true)

/-- Erasing the remaining allowance would identify worlds separated by a
single force, even with the same holdings and the same fee. -/
theorem live_allowance_observable :
    Runs pricing forceRemaining (.home false false) (.verdict false) 1 ∧
    Runs pricing forceRemaining (.home false true) (.verdict true) 1 ∧
    ¬ forceRemaining.Ends (.home false false) (.verdict true) := by
  refine ⟨?_, ?_, ?_⟩
  · exact Or.inr ⟨some false, .home false false, 1, 0,
      (step_iff ..).2 ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
  · exact Or.inr ⟨some true, .home false true, 1, 0,
      (step_iff ..).2 ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
  · intro ending
    have impossible := (forceProbe_ends ..).1 ending
    cases impossible

end Minerva.Verification.Desc.OnceTwoSlot

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.Residual' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.Residual

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.residual' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.residual

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.residual_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.residual_match

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.residual_eq_iff_observations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.residual_eq_iff_observations

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.erase_retired_allowance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.erase_retired_allowance

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.live_allowance_observable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.live_allowance_observable
