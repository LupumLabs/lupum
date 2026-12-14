import Minerva.Transition.SharedCallbackCredit

set_option autoImplicit false

namespace Minerva.Transition.SharedCallbackCreditExamples

open TypedExitTesting (Interface Client Ending)
open PairedRowSpend (Pricing Runs)
open PairedRowBudget (Table Peaks preparePeaks)
open SharedCallbackCredit (Credit Goal ofBounded ofPeaks merge_bounded_fits_iff)

private abbrev Reply : Bool → Type
  | false => Unit
  | true => Empty

private abbrev Outcome (v : Bool) := (Σ _ : Reply v, Bool) ⊕ Bool

private def rows : (v : Bool) → Bool → List (Outcome v × Nat)
  | false, false => [(.inl ⟨(), false⟩, 0), (.inl ⟨(), false⟩, 5), (.inl ⟨(), true⟩, 4)]
  | false, true => [(.inl ⟨(), true⟩, 10)]
  | true, _ => [(.inr true, 3)]

private abbrev interface : Interface where
  View := Bool
  State _ := Bool
  Command _ := Unit
  Response {v} _ := Reply v
  next _ := true
  Terminal := Bool
  row {v} s _ o := ∃ k, (o, k) ∈ rows v s
  total {v} s _ := by
    cases v <;> cases s
    · exact ⟨.inl ⟨(), false⟩, 0, List.Mem.head _⟩
    · exact ⟨.inl ⟨(), true⟩, 10, List.Mem.head _⟩
    · exact ⟨.inr true, 3, List.Mem.head _⟩
    · exact ⟨.inr true, 3, List.Mem.head _⟩

private def pricing : Pricing interface where
  priced {v} s _ o k := (o, k) ∈ rows v s
  project _ _ _ := Iff.rfl

private def table : Table pricing where
  views := [false, true]
  states _ := [false, true]
  commands _ := [()]
  responses {v} _ := match v with
    | false => [()]
    | true => []
  allViews v := by cases v <;> simp
  allStates s := by cases s <;> simp
  allCommands a := by cases a; exact List.Mem.head _
  allResponses := by
    intro v _ r
    cases v with
    | false => cases r; exact List.Mem.head _
    | true => exact r.elim
  rows {v} s _ := rows v s
  exactRow _ _ _ _ := Iff.rfl

local instance (v : interface.View) : DecidableEq (interface.State v) :=
  inferInstanceAs (DecidableEq Bool)
local instance (v : interface.View) : Hashable (interface.State v) :=
  inferInstanceAs (Hashable Bool)

private abbrev rootCommand : interface.Command false := ()
local instance : DecidableEq (interface.Response rootCommand) :=
  inferInstanceAs (DecidableEq Unit)
local instance : Hashable (interface.Response rootCommand) :=
  inferInstanceAs (Hashable Unit)

private abbrev replied : interface.Response rootCommand := ()

private def atFalse {b : Nat} {v : Bool} (past : Fin (b + 1)) : Peaks interface b v :=
  fun s => if s then none else some past

private def rootLeft : Peaks interface 10 false := atFalse 0
private def rootRight : Peaks interface 8 false := atFalse 3
private theorem payLeft : PairedRowBudget.affordable table rootLeft rootCommand = true := by decide
private theorem payRight : PairedRowBudget.affordable table rootRight rootCommand = true := by decide

-- Repeated arrival at false and a cheaper arrival at true yield different credit.
#guard decide (ofPeaks (preparePeaks table rootLeft rootCommand payLeft replied) false = (5 : Credit))
#guard decide (ofPeaks (preparePeaks table rootLeft rootCommand payLeft replied) true = (6 : Credit))
#guard decide (ofPeaks (preparePeaks table rootRight rootCommand payRight replied) false = (0 : Credit))
#guard decide (ofPeaks (preparePeaks table rootRight rootCommand payRight replied) true = (1 : Credit))
#guard decide (ofPeaks rootLeft true = (⊤ : Credit))
#guard !(PairedRowBudget.affordable table (atFalse (b := 10) (v := false) 10) rootCommand)

private def request {b : Nat} (past : Fin (b + 1)) (positive negative : Finset Bool) :
    PairedRowBudget.Goal interface b true :=
  ⟨positive, negative, atFalse past⟩

private abbrev test : Client interface 1 true := .act () fun r => r.elim

private theorem test_run (s : Bool) (e : Ending Bool) (k : Nat) (run : Runs pricing test s e k) :
    e = .source true ∧ k = 3 := by
  rcases run with ⟨reason, row, rfl⟩ | ⟨r, _, _, _, _, _, _⟩
  · change (.inr reason, k) ∈ [(Sum.inr true, 3)] at row
    simp only [List.mem_singleton, Prod.mk.injEq, Sum.inr.injEq] at row
    exact ⟨congrArg Ending.source row.1, row.2⟩
  · exact r.elim

private theorem test_fits {b : Nat} (past : Fin (b + 1)) (pay : past.val + 3 ≤ b) :
    (request past {false} ∅).Fits pricing id test := by
  constructor
  · apply (PairedRowSpend.signed_iff_priced ..).2
    refine ⟨fun s _ e k run => ?_, by simp [request]⟩
    obtain ⟨rfl, _⟩ := test_run s e k run
    rfl
  · intro s spent hit e k run
    obtain ⟨_, rfl⟩ := test_run s e k run
    cases s <;> simp [request, atFalse, Peaks.history] at hit
    simpa only [hit] using pay

example : ((ofBounded (request (b := 4) 1 {false} ∅)).merge
    (ofBounded (request (b := 9) 3 {false} ∅))).Fits pricing id test :=
  (merge_bounded_fits_iff (I := interface) (v := true) pricing id _ _ test).2 ⟨test_fits 1 (by decide), test_fits 3 (by decide)⟩

-- Using the larger cap and larger peak would admit this fee for both entries.
example : ¬ ((ofBounded (request (b := 4) 2 {false} ∅)).merge
    (ofBounded (request (b := 9) 3 {false} ∅))).Fits pricing id test := by
  intro fits
  have fee := (merge_bounded_fits_iff (I := interface) (v := true) pricing id _ _ test).1 fits |>.1.2 false 2 rfl (.source true) 3
    (Or.inl ⟨true, List.Mem.head _, rfl⟩)
  exact (by decide : ¬ 2 + 3 ≤ 4) fee

-- Both polarized requests admit independent halts. They conflict at a common callback.
example :
    (request (b := 4) 1 {false} ∅).Fits pricing id (.halt (depth := 0) true) ∧
    (request (b := 9) 3 ∅ {false}).Fits pricing id (.halt (depth := 0) false) :=
  ⟨PairedRowBudget.halt_sound _ _ _ (by decide), PairedRowBudget.halt_sound _ _ _ (by decide)⟩

example {d : Nat} (c : Client interface d true) :
    ¬ ((ofBounded (request (b := 4) 1 {false} ∅)).merge
      (ofBounded (request (b := 9) 3 ∅ {false}))).Fits pricing id c :=
  Goal.conflict pricing id (s := false) (by decide) (by decide) c

end Minerva.Transition.SharedCallbackCreditExamples
