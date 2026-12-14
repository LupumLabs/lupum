import Minerva.Transition.FixedCapTableEvaluation

set_option autoImplicit false

namespace Minerva.Transition.FixedCapTableEvaluationExamples

open TypedExitTesting PairedRowSpend PairedRowBudget FixedCapHistory FixedCapNormal
open FixedCapTableEvaluation (eval)

private def Reply (a : Bool) : Type :=
  if a then Option Bool else Empty

private def rows : (a : Bool) → List (((Σ _ : Reply a, Unit) ⊕ Nat) × Nat)
  | false => [(.inr 7, 2)]
  | true => [(.inl ⟨some false, ()⟩, 0), (.inl ⟨some true, ()⟩, 2), (.inr 7, 0)]

private def control : Interface where
  View := Unit
  State _ := Unit
  Command _ := Bool
  Response := Reply
  next _ := ()
  Terminal := Nat
  row _ a o := ∃ k, (o, k) ∈ rows a
  total _ a := by
    cases a
    · exact ⟨.inr 7, 2, List.Mem.head _⟩
    · exact ⟨.inl ⟨some false, ()⟩, 0, List.Mem.head _⟩

private def price : Pricing control where
  priced _ a o k := (o, k) ∈ rows a
  project _ _ _ := Iff.rfl

private def responses : (a : Bool) → List (Reply a)
  | false => []
  | true => [none, some false, some true]

private def table : Table price where
  views := [()]
  states _ := [()]
  commands _ := [false, true]
  responses := responses
  allViews w := by cases w; simp
  allStates s := by cases s; simp
  allCommands a := by cases a <;> simp
  allResponses := by
    intro w a r
    cases a
    · exact nomatch r
    · change Option Bool at r
      cases r with
      | none => exact .head _
      | some bit =>
        cases bit with
        | false => exact .tail _ (.head _)
        | true => exact .tail _ (.tail _ (.head _))
  rows _ a := rows a
  exactRow _ _ _ _ := Iff.rfl

local instance (w : control.View) : DecidableEq (control.State w) :=
  inferInstanceAs (DecidableEq Unit)

local instance (w : control.View) : Hashable (control.State w) :=
  inferInstanceAs (Hashable Unit)

local instance {w : control.View} (a : control.Command w) : DecidableEq (control.Response a) := by
  change DecidableEq (Reply a)
  cases a
  · change DecidableEq Empty
    infer_instance
  · change DecidableEq (Option Bool)
    infer_instance

local instance {w : control.View} (a : control.Command w) : Hashable (control.Response a) := by
  change Hashable (Reply a)
  cases a
  · exact ⟨fun r => nomatch r⟩
  · exact inferInstanceAs (Hashable (Option Bool))

local instance : Hashable control.Terminal := inferInstanceAs (Hashable Nat)

local instance : DecidableEq control.Terminal :=
  inferInstanceAs (DecidableEq Nat)

private def start (b : Nat) : Node control b () :=
  (fun z => decide (z = (9 : Nat)), .inr (fun _ => some ⟨0, Nat.zero_lt_succ _⟩))

-- Terminal-only command at caps one and two.
#guard ([eval table (start 1) (.withinAfter false), eval table (start 1) (.sourceAt false (7 : Nat)),
  eval table (start 2) (.withinAfter false)] == [false, true, true])

-- The expensive unselected alternative still saturates the live cheap reply.
#guard ([eval table (start 1) (.follow true (some false) .live),
  eval table (start 1) (.follow true (some false) .within)] == [true, false])

-- An empty selected reply keeps the old and new source reasons and the overflow.
#guard ([eval table (start 1) (.follow true none .live),
  eval table (start 1) (.follow true none (.seen (7 : Nat))),
  eval table (start 1) (.follow true none (.seen (9 : Nat))),
  eval table (start 1) (.follow true none (.withinAfter false))] == [false, true, true, false])

-- The affordable derivative uses the selected row's fee.
#guard ([eval table (start 2) (.follow true (some true) .within),
  eval table (start 2) (.follow true (some false) (.withinAfter false)),
  eval table (start 2) (.follow true (some true) (.withinAfter false))] == [true, true, false])

private def commandScanChecks : Bool :=
  let safe := FixedCapTableEvaluation.scan table (start 2) true
  let overflowed := FixedCapTableEvaluation.scan table (start 1) true
  safe.fits && !overflowed.fits &&
    eval table (safe.child (some false)) (.withinAfter false) &&
    !(eval table (safe.child (some true)) (.withinAfter false)) &&
    !(eval table (overflowed.child none) .live) &&
    eval table (overflowed.child none) (.seen (9 : Nat)) &&
    eval table (overflowed.child none) (.seen (7 : Nat))

#guard commandScanChecks

namespace RepeatedReplay

private def width : Nat := 1024
private def depth : Nat := 1024

private def loopRows : List (((Σ _ : Bool, Unit) ⊕ Nat) × Nat) :=
  (.inl ⟨false, ()⟩, 0) :: (.inl ⟨true, ()⟩, 2) ::
    (List.range width).map (fun z => (.inr z, 0))

private def loopControl : Interface where
  View := Unit
  State _ := Unit
  Command _ := Unit
  Response _ := Bool
  next _ := ()
  Terminal := Nat
  row _ _ o := ∃ k, (o, k) ∈ loopRows
  total _ _ := ⟨.inl ⟨false, ()⟩, 0, .head _⟩

private def loopPrice : Pricing loopControl where
  priced _ _ o k := (o, k) ∈ loopRows
  project _ _ _ := Iff.rfl

private def loopTable : Table loopPrice where
  views := [()]
  states _ := [()]
  commands _ := [()]
  responses _ := [false, true]
  allViews w := by cases w; simp
  allStates s := by cases s; simp
  allCommands a := by cases a; simp
  allResponses r := by cases r <;> simp
  rows _ _ := loopRows
  exactRow _ _ _ _ := Iff.rfl

local instance (w : loopControl.View) : DecidableEq (loopControl.State w) :=
  inferInstanceAs (DecidableEq Unit)

local instance (w : loopControl.View) : Hashable (loopControl.State w) :=
  inferInstanceAs (Hashable Unit)

local instance {w : loopControl.View} (a : loopControl.Command w) :
    DecidableEq (loopControl.Response a) := inferInstanceAs (DecidableEq Bool)

local instance : DecidableEq loopControl.Terminal := inferInstanceAs (DecidableEq Nat)
local instance : Hashable loopControl.Terminal := inferInstanceAs (Hashable Nat)

private def loopStart : Node loopControl 1 () :=
  (fun z => decide (z = width), .inr (fun _ => some 0))

private def replay (q : Query loopControl ()) : Bool :=
  eval loopTable loopStart (Nat.rec q (fun _ tail => .follow () false tail) depth)

-- Each zero-fee selected reply repeats the same labels. The unselected reply saturates the cap.
#guard ([replay .live, replay .within] == [true, false])

-- Replay keeps the initial reason and a repeated row reason, and rejects a missing label.
#guard ([replay (.seen width), replay (.seen (width - 1)), replay (.seen (width + 1))] ==
  [true, true, false])

end RepeatedReplay

end Minerva.Transition.FixedCapTableEvaluationExamples
