import Minerva.Transition.PairedRowBudgetSolver
import Minerva.Verification.Desc.OnceTwoSlotBudget

set_option autoImplicit false

/-!
# Fixed budgets for the two suspension ports

The enumeration admits exactly the rows witnessed by the two-slot adapter.
The classifier sees the same replies and inventory as the budget proof.
-/

namespace Minerva.Verification.Desc.OnceTwoSlot

open Minerva.Transition.PairedRowBudget (Table Goal solve checkLosing)

deriving instance DecidableEq for View, Entrance
deriving instance Hashable for Side, Port, View, Entrance

local instance : DecidableEq interface.View := inferInstanceAs (DecidableEq View)
local instance : Hashable interface.View := inferInstanceAs (Hashable View)
local instance (v : interface.View) : DecidableEq (interface.State v) :=
  inferInstanceAs (DecidableEq Entrance)
local instance (v : interface.View) : Hashable (interface.State v) :=
  inferInstanceAs (Hashable Entrance)

local instance {v : interface.View} (a : interface.Command v) :
    DecidableEq (interface.Response a) := by
  obtain ⟨pick, port⟩ := a
  cases port with
  | force => exact inferInstanceAs (DecidableEq (Option Bool))
  | discard => exact inferInstanceAs (DecidableEq (Option Unit))

local instance {v : interface.View} (a : interface.Command v) :
    Hashable (interface.Response a) := by
  obtain ⟨pick, port⟩ := a
  cases port with
  | force => exact inferInstanceAs (Hashable (Option Bool))
  | discard => exact inferInstanceAs (Hashable (Option Unit))

private def commands : (v : View) → List (Command v)
  | .both => [⟨.first .left, .force⟩, ⟨.first .right, .force⟩,
      ⟨.first .left, .discard⟩, ⟨.first .right, .discard⟩]
  | .one side prior => [⟨.last side prior, .force⟩, ⟨.last side prior, .discard⟩]
  | .done _ _ _ => []

private def replies : (port : Port) → List (Reply port)
  | .force => [none, some false, some true]
  | .discard => [none, some ()]

private def table : Table pricing where
  views := [.both,
    .one .left .force, .one .right .force, .one .left .discard, .one .right .discard,
    .done .left .force .force, .done .left .force .discard,
    .done .left .discard .force, .done .left .discard .discard,
    .done .right .force .force, .done .right .force .discard,
    .done .right .discard .force, .done .right .discard .discard]
  states _ := [.home false false, .home true false, .home false true, .home true true, .foreign]
  commands := commands
  responses a := replies a.port
  allViews := by
    intro v
    cases v with
    | both => simp
    | one side prior => cases side <;> cases prior <;> simp
    | done side prior last => cases side <;> cases prior <;> cases last <;> simp
  allStates := by
    intro v s
    cases s with
    | home left right => cases left <;> cases right <;> simp
    | foreign => simp
  allCommands := by
    intro v a
    obtain ⟨pick, port⟩ := a
    cases pick with
    | first side =>
      cases side <;> cases port <;> simp only [commands] <;>
        repeat first | apply List.Mem.head | apply List.Mem.tail
    | last side prior =>
      cases port <;> simp only [commands] <;>
        repeat first | apply List.Mem.head | apply List.Mem.tail
  allResponses := by
    intro v a r
    obtain ⟨pick, port⟩ := a
    cases port with
    | force =>
      change Option Bool at r
      cases r with
      | none => exact List.Mem.head _
      | some bit => cases bit <;>
          repeat first | apply List.Mem.head | apply List.Mem.tail
    | discard =>
      change Option Unit at r
      cases r with
      | none => exact List.Mem.head _
      | some value =>
        cases value
        exact List.Mem.tail _ (List.Mem.head _)
  rows s a := [(.inl ⟨answer a.port a.pick.side s, s⟩, fee a.port s)]
  exactRow := by
    intro v s a o inc
    constructor
    · intro hit
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.1 hit)
      exact (step_iff ..).2 ⟨rfl, rfl, rfl⟩
    · intro hit
      cases o with
      | inr reason => exact reason.elim
      | inl delivered =>
        obtain ⟨r, t⟩ := delivered
        change Step s a r t inc at hit
        obtain ⟨rfl, same, rfl⟩ := (step_iff ..).1 hit
        change Entrance at t
        subst t
        exact List.mem_singleton.2 rfl

private def start (b : Nat) : Goal interface b .both :=
  Goal.initial b {.home true true} {.home false false, .home false true, .home true false, .foreign}
    (table.states .both).toFinset

private def budgetOneLoses : Bool :=
  match solve table Empty.elim (start 1) with
  | .client _ => false
  | .losing loss _ => checkLosing table Empty.elim (start 1) loss

private def budgetTwoWins : Bool :=
  match solve table Empty.elim (start 2) with
  | .losing _ _ => false
  | .client witness =>
    (evaluate witness.client (.home true true)).2 == 2 &&
      (table.states .both).all fun s =>
        let (verdict, spend) := evaluate witness.client s
        verdict == target s && decide (spend ≤ 2)

#guard budgetOneLoses
#guard budgetTwoWins

end Minerva.Verification.Desc.OnceTwoSlot
