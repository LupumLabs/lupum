import Minerva.Transition.NormalizedRowPeaks

set_option autoImplicit false

/-! # Exact peak ray controls

Two distinct replies land in the same view. Repeated fees, tied arrivals,
terminal exposure and absent versus reached-zero coordinates all exercise
normalization on the same exact typed table.
-/

namespace Minerva.Transition.NormalizedRowPeaksExamples

open TypedExitTesting (Interface)
open PairedRowSpend (Pricing)
open PairedRowBudget (Peaks Table affordable preparePeaks)
open NormalizedRowPeaks

private inductive Command
  | stage
  | test

private abbrev Response : Command → Type
  | .stage => Bool
  | .test => Empty

private abbrev Outcome (a : Command) := (Σ _ : Response a, Fin 6) ⊕ Bool

private def cells (s : Fin 6) : (a : Command) → List (Outcome a × Nat)
  | .stage => (.inr false, 0) ::
      (match s.val with
      | 0 => [(.inl ⟨false, 3⟩, 0), (.inl ⟨false, 3⟩, 2), (.inl ⟨true, 3⟩, 0)]
      | 1 => [(.inl ⟨false, 3⟩, 0), (.inl ⟨false, 1⟩, 0), (.inr false, 4)]
      | 2 => [(.inl ⟨false, 4⟩, 2), (.inl ⟨true, 5⟩, 0)]
      | _ => [])
  | .test => [(.inr false, if s.val = 3 then 1 else 0)]

private abbrev interface : Interface where
  View := Unit
  State _ := Fin 6
  Command _ := Command
  Response := Response
  next _ := ()
  Terminal := Bool
  row s a o := ∃ k, (o, k) ∈ cells s a
  total s a := by
    cases a
    · exact ⟨.inr false, 0, List.Mem.head _⟩
    · exact ⟨.inr false, if s.val = 3 then 1 else 0, List.Mem.head _⟩

private def pricing : Pricing interface where
  priced s a o k := (o, k) ∈ cells s a
  project _ _ _ := Iff.rfl

private def table : Table pricing where
  views := [()]
  states _ := List.finRange 6
  commands _ := [.stage, .test]
  responses a := match a with
    | .stage => [false, true]
    | .test => []
  allViews := by intro v; cases v; exact List.Mem.head _
  allStates s := List.mem_finRange s
  allCommands := by
    intro _ a
    cases a
    · exact List.Mem.head _
    · exact List.Mem.tail _ (List.Mem.head _)
  allResponses := by
    intro _ a r
    cases a
    · cases r
      · exact List.Mem.head _
      · exact List.Mem.tail _ (List.Mem.head _)
    · cases r
  rows s a := cells s a
  exactRow _ _ _ _ := Iff.rfl

local instance (v : interface.View) : DecidableEq (interface.State v) :=
  inferInstanceAs (DecidableEq (Fin 6))
local instance (v : interface.View) : Hashable (interface.State v) :=
  inferInstanceAs (Hashable (Fin 6))
local instance {v : interface.View} : DecidableEq (interface.Response (view := v) Command.stage) := inferInstanceAs (DecidableEq Bool)
local instance {v : interface.View} : Hashable (interface.Response (view := v) Command.stage) := inferInstanceAs (Hashable Bool)

private def singleton (b : Nat) (source : Fin 6) : Peaks interface b () :=
  fun s => if s = source then some ⟨0, Nat.zero_lt_succ _⟩ else none

private def stageAtTwo : affordable table (singleton 2 0) .stage = true := by decide

private def singleChild (r : Bool) : Peaks interface 2 () :=
  PairedRowBudget.preparePeaks table (singleton 2 0) .stage stageAtTwo r

-- Both replies reach state 3. Only the false tag has the repeated fee of two.
theorem repeatedFeesAndDistinctTags : (ofPeaks table (singleChild false)).offset = 2 ∧
    (ofPeaks table (singleChild true)).offset = 0 ∧
    (ofPeaks table (singleChild false)).profile.delta 3 = some 0 ∧
    (ofPeaks table (singleChild true)).profile.delta 3 = some 0 ∧
    (ofPeaks table (singleChild true)).profile.delta 4 = none := by
  unfold singleChild
  simp only [ofPeaks_preparePeaks, reply, replyAmounts_eq_list_max]
  decide

-- The same terminal test is blocked for one tag and affordable for the other.
theorem repeatedFeeBlocksTerminal : affordable table (singleChild false) .test = false ∧
    affordable table (singleChild true) .test = true := by
  constructor
  · apply Bool.eq_false_iff.2
    intro ok
    have bound := (affordable_iff_requirement table (singleChild false) .test).1 ok
    simp only [singleChild, ofPeaks_preparePeaks, reply, replyAmounts_eq_list_max] at bound
    exact Nat.not_succ_le_self 2 bound
  · apply (affordable_iff_requirement table (singleChild true) .test).2
    simp only [singleChild, ofPeaks_preparePeaks, reply, replyAmounts_eq_list_max]
    decide

-- A cheap actual row coexists with an unaffordable alternative under the other tag.
theorem cheapReplyLeavesCommandUnaffordable : pricing.priced (v := ()) 0 .stage (.inl ⟨true, 3⟩) 0 ∧
    affordable table (singleton 1 0) .stage = false := by
  refine ⟨?_, by decide⟩
  exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))

-- A free rejecting row and an expensive row with the same reason both count.
theorem rejectingAlternativeStillCharges : pricing.priced (v := ()) 1 .stage (.inr false) 0 ∧
    requirement table (ofPeaks table (singleton 3 1)).profile .stage = 4 ∧
    affordable table (singleton 3 1) .stage = false ∧
    affordable table (singleton 4 1) .stage = true := by
  exact ⟨List.Mem.head _, by decide, by decide, by decide⟩

private def stageAtFour : affordable table (singleton 4 1) .stage = true := by decide

private def emptyChild : Ray (Fin 6) := ofPeaks table
  (preparePeaks table (singleton 4 1) .stage stageAtFour true)

-- The true reply is declared but has no arrivals from source 1.
theorem emptyDeclaredReply : emptyChild.profile = .empty ∧ emptyChild.offset = 0 := by
  unfold emptyChild
  simp only [ofPeaks_preparePeaks, reply, replyAmounts_eq_list_max]
  constructor <;> rfl

private def threePeaks : Peaks interface 9 () :=
  fun s => match s.val with
    | 0 => some 3
    | 1 => some 5
    | 2 => some 4
    | _ => none

private def stageAtNine : affordable table threePeaks .stage = true := by decide

private def threeChild : Ray (Fin 6) := ofPeaks table
  (preparePeaks table threePeaks .stage stageAtNine false)

-- The source 0 fee-two arrival ties the source 1 fee-zero arrival at state 3.
-- The common offset rises from three to five and state 4 keeps difference one.
theorem tiedArrivalsKeepSharedOffset : (ofPeaks table threePeaks).offset = 3 ∧
    requirement table (ofPeaks table threePeaks).profile .stage = 6 ∧
    replyAmounts (v := ()) (a := Command.stage) table
      (ofPeaks table threePeaks).profile false 3 = some 2 ∧
    threeChild.offset = 5 ∧ threeChild.profile.delta 1 = some 0 ∧
    threeChild.profile.delta 3 = some 0 ∧ threeChild.profile.delta 4 = some 1 := by
  unfold threeChild
  simp only [ofPeaks_preparePeaks, reply, replyAmounts_eq_list_max]
  decide

-- A wide view with only two arrivals under the selected tag. Repeated
-- amounts at the second target exercise a maximum, and 4094 targets stay absent.
private abbrev WideState := Fin 4096
private abbrev WideOutcome := (Σ _ : Bool, WideState) ⊕ Unit

private def wideRows (s : WideState) : List (WideOutcome × Nat) :=
  (.inr (), 11) :: if s = 7 then
    [(.inl ⟨false, 0⟩, 0), (.inl ⟨false, 2048⟩, 3), (.inl ⟨false, 2048⟩, 8),
      (.inl ⟨true, 2048⟩, 9)] else []

private abbrev wideInterface : Interface where
  View := Unit
  State _ := WideState
  Command _ := Unit
  Response _ := Bool
  next _ := ()
  Terminal := Unit
  row s _ o := ∃ k, (o, k) ∈ wideRows s
  total _ _ := ⟨.inr (), 11, List.Mem.head _⟩

private def widePricing : Pricing wideInterface where
  priced s _ o k := (o, k) ∈ wideRows s
  project _ _ _ := Iff.rfl

private def wideTable : Table widePricing where
  views := [()]
  states _ := List.finRange 4096
  commands _ := [()]
  responses _ := [false, true]
  allViews v := by cases v; exact List.Mem.head _
  allStates s := List.mem_finRange s
  allCommands a := by cases a; exact List.Mem.head _
  allResponses r := by cases r <;> simp
  rows s _ := wideRows s
  exactRow _ _ _ _ := Iff.rfl

local instance (v : wideInterface.View) : DecidableEq (wideInterface.State v) :=
  inferInstanceAs (DecidableEq WideState)
local instance (v : wideInterface.View) : Hashable (wideInterface.State v) :=
  inferInstanceAs (Hashable WideState)

private def wideSource : Profile WideState :=
  .supported (fun s => if s = 7 then some 0 else none) ⟨7, by simp⟩

private def sparseReplyHasExactSupport : Bool :=
  let child := reply (v := ()) (a := ()) wideTable wideSource false
  let present := (List.finRange 4096).filterMap fun t =>
    (child.profile.delta t).map fun gap => (t.val, gap)
  child.offset == 0 && present == [(0, 0), (2048, 8)]

#guard sparseReplyHasExactSupport

end Minerva.Transition.NormalizedRowPeaksExamples

/--
info: 'Minerva.Transition.NormalizedRowPeaksExamples.repeatedFeesAndDistinctTags' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedRowPeaksExamples.repeatedFeesAndDistinctTags

/--
info: 'Minerva.Transition.NormalizedRowPeaksExamples.repeatedFeeBlocksTerminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedRowPeaksExamples.repeatedFeeBlocksTerminal

/-- info: 'Minerva.Transition.NormalizedRowPeaksExamples.cheapReplyLeavesCommandUnaffordable' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedRowPeaksExamples.cheapReplyLeavesCommandUnaffordable

/--
info: 'Minerva.Transition.NormalizedRowPeaksExamples.rejectingAlternativeStillCharges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedRowPeaksExamples.rejectingAlternativeStillCharges

/--
info: 'Minerva.Transition.NormalizedRowPeaksExamples.emptyDeclaredReply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedRowPeaksExamples.emptyDeclaredReply

/--
info: 'Minerva.Transition.NormalizedRowPeaksExamples.tiedArrivalsKeepSharedOffset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedRowPeaksExamples.tiedArrivalsKeepSharedOffset
