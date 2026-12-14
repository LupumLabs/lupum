import Minerva.Transition.SignedCoverCertificate

set_option autoImplicit false

/-!
# Exact-table controls for structural signed covers

The anchor can route to two different typed destinations. Both replies are
needed by the certificate, and each fixed reply fails on a legal route.
The terminal controls distinguish a pending source with no tag from a source
already discharged by its rejecting terminal.
-/

namespace Minerva.Transition.PairedRowBudget.SignedCoverCertificateExamples

open Minerva.Transition.TypedExitTesting (Interface Client)
open Minerva.Transition.PairedRowSpend (Pricing)
open SignedCoverCertificate

private def singletonCover {S : Type} (s : S) : Cover S :=
  ⟨{s}, ⟨s, Finset.mem_singleton_self s⟩⟩

private def marked (extra : Nat) : Active (Fin (extra + 2)) :=
  ⟨⟨singletonCover 0, []⟩, ⟨singletonCover 1, []⟩⟩

private inductive View where
  | start
  | left
  | right

private abbrev width : View → Nat
  | .start | .left => 2
  | .right => 3

private abbrev State (w : View) := Fin (width w)

private abbrev Command : View → Type
  | .start => Unit
  | .left | .right => Empty

private abbrev next : Bool → View
  | false => .left
  | true => .right

private def anchor (r : Bool) : State (next r) :=
  ⟨1, by cases r <;> decide⟩

private abbrev RouteOutcome := (Σ r : Bool, State (next r)) ⊕ Bool

private inductive RowMode where
  | both
  | brokenRight
  | leftAnchorOnly
  | repeatedFees
  | uncoveredTarget
deriving DecidableEq

private def repeatedRightRows : List (RouteOutcome × Nat) :=
  (List.range 32).map fun fee => (.inl ⟨true, anchor true⟩, fee)

private def routeRows (mode : RowMode) :
    {w : View} → State w → Command w → List (RouteOutcome × Nat)
  | .start, s, _ =>
    if s = 0 then
      let rightMarker : State .right := if mode = .brokenRight then 2 else 0
      [(.inl ⟨false, 0⟩, 0), (.inl ⟨true, rightMarker⟩, 0)]
    else
      (.inl ⟨false, anchor false⟩, 0) ::
        match mode with
        | .leftAnchorOnly => []
        | .repeatedFees => repeatedRightRows
        | .uncoveredTarget => repeatedRightRows ++ [(.inl ⟨true, 2⟩, 32)]
        | _ => [(.inl ⟨true, anchor true⟩, 3)]
  | .left, _, a => nomatch a
  | .right, _, a => nomatch a

private abbrev routeModel (mode : RowMode) : Interface where
  View := View
  State := State
  Command := Command
  Response _ := Bool
  next := next
  Terminal := Bool
  row s a o := ∃ fee, (o, fee) ∈ routeRows mode s a
  total := by
    intro w s a
    cases w with
    | start =>
      by_cases marker : s = 0
      · exact ⟨.inl ⟨false, 0⟩, 0, by simp [routeRows, marker]⟩
      · exact ⟨.inl ⟨false, anchor false⟩, 0, by simp [routeRows, marker]⟩
    | left => exact a.elim
    | right => exact a.elim

private def routePricing (mode : RowMode) : Pricing (routeModel mode) where
  priced s a o fee := (o, fee) ∈ routeRows mode s a
  project _ _ _ := Iff.rfl

private def routeCommands : (w : View) → List (Command w)
  | .start => [()]
  | .left | .right => []

private def routeTable (mode : RowMode) : Table (routePricing mode) where
  views := [View.start, View.left, View.right]
  states w := List.finRange (width w)
  commands := routeCommands
  responses _ := [false, true]
  allViews w := by cases w <;> simp
  allStates s := List.mem_finRange s
  allCommands := by
    intro w a
    cases w with
    | start => cases a; exact List.mem_cons_self
    | left => exact a.elim
    | right => exact a.elim
  allResponses r := by
    change r ∈ [false, true]
    cases r <;> simp
  rows s a := routeRows mode s a
  exactRow _ _ _ _ := Iff.rfl

local instance {mode : RowMode} (w : (routeModel mode).View) :
    DecidableEq ((routeModel mode).State w) :=
  inferInstanceAs (DecidableEq (Fin (width w)))

local instance {mode : RowMode} (w : (routeModel mode).View) :
    Hashable ((routeModel mode).State w) :=
  inferInstanceAs (Hashable (Fin (width w)))

local instance {mode : RowMode} {w : (routeModel mode).View} (a : (routeModel mode).Command w) :
    DecidableEq ((routeModel mode).Response a) := inferInstanceAs (DecidableEq Bool)

local instance {mode : RowMode} {w : (routeModel mode).View} (a : (routeModel mode).Command w) :
    Hashable ((routeModel mode).Response a) := inferInstanceAs (Hashable Bool)

private def routeCandidate {mode : RowMode} : Candidate (routeModel mode)
  | .start => .active (marked 0)
  | .left => .active (marked 0)
  | .right => .active (marked 1)

private def inactiveRight {mode : RowMode} : Candidate (routeModel mode)
  | .right => .inactive
  | w => routeCandidate w

private def routedEvidence {mode : RowMode} : Evidence (routeModel mode)
  | .start, _ => some (.routed 0)
  | .left, a => nomatch a
  | .right, a => nomatch a

private def uniformEvidence {mode : RowMode} (r : Bool) : Evidence (routeModel mode)
  | .start, _ => some (.uniform r)
  | .left, a => nomatch a
  | .right, a => nomatch a

private def routeRoot (mode : RowMode) : Goal (routeModel mode) 0 .start :=
  Goal.initial 0 {0} {1} ∅

theorem routed_checked :
    check (routeTable .both) id routeCandidate routedEvidence (routeRoot .both) = true := by
  decide

theorem routed_losing {d : Nat} (client : Client (routeModel .both) d .start) :
    ¬ (routeRoot .both).Fits (routePricing .both) id client :=
  check_sound routeCandidate routed_checked client

theorem missing_row_rejected :
    check (routeTable .brokenRight) id routeCandidate routedEvidence
      (routeRoot .brokenRight) = false := by
  decide

#guard (routeRows .repeatedFees (w := .start) 1 ()).length == 33
#guard check (routeTable .repeatedFees) id routeCandidate routedEvidence (routeRoot .repeatedFees)
#guard !check (routeTable .uncoveredTarget) id routeCandidate routedEvidence (routeRoot .uncoveredTarget)

private def twoSourceCandidate : Candidate (routeModel .both)
  | .start => .active ⟨(marked 0).positive, ⟨⟨{1, 0}, ⟨1, by simp⟩⟩, []⟩⟩
  | w => routeCandidate w

-- The root hits the cover at source one. Source zero contributes uncovered targets.
#guard checkCovered twoSourceCandidate (routeRoot .both)
#guard !check (routeTable .both) id twoSourceCandidate routedEvidence (routeRoot .both)

theorem repeated_fees_checked :
    check (routeTable .repeatedFees) id routeCandidate routedEvidence
      (routeRoot .repeatedFees) = true := by
  decide

theorem distinct_target_rejected :
    check (routeTable .uncoveredTarget) id routeCandidate routedEvidence
      (routeRoot .uncoveredTarget) = false := by
  decide

theorem missing_command_rejected :
    check (routeTable .both) id routeCandidate (fun _ _ => none) (routeRoot .both) = false := by
  decide

theorem inactive_child_rejected :
    check (routeTable .both) id inactiveRight routedEvidence (routeRoot .both) = false := by
  decide

theorem uniform_checked :
    check (routeTable .leftAnchorOnly) id inactiveRight (uniformEvidence false)
      (routeRoot .leftAnchorOnly) = true := by
  decide

theorem uniform_rejected_on_two_routes (r : Bool) :
    check (routeTable .both) id routeCandidate (uniformEvidence r) (routeRoot .both) = false := by
  cases r <;> decide

private theorem noStartTerminal (s : State .start) (reason : Bool) :
    ¬ (routeModel .both).row s () (.inr reason) := by
  change ¬ ∃ fee, ((.inr reason, fee) : RouteOutcome × Nat) ∈ routeRows .both s ()
  by_cases marker : s = 0 <;> simp [routeRows, marker]

private def routeStep (r : Bool) : Action (routeTable .both) id (routeRoot .both) () := by
  let x : Target (I := routeModel .both) (v := .start) () := ⟨r, anchor r⟩
  refine ⟨{x}, by decide, fun s _ reason row => (noStartTerminal s reason row).elim, ?_⟩
  refine ⟨fun _ => some x, ?_, ?_⟩
  · intro s pending
    have eq : s = (1 : State .start) := Finset.mem_singleton.1 pending.1
    subst s
    refine ⟨x, rfl, ?_⟩
    change ∃ fee, ((.inl x, fee) : RouteOutcome × Nat) ∈ routeRows .both (1 : State .start) ()
    cases r
    · exact ⟨0, by simp [routeRows, x]⟩
    · exact ⟨3, by simp [routeRows, x]⟩
  · intro y
    constructor
    · intro listed
      have eq : y = x := Finset.mem_singleton.1 listed
      subst y
      exact ⟨1, ⟨Finset.mem_singleton_self _, fun ⟨reason, row, _⟩ =>
        noStartTerminal 1 reason row⟩, rfl⟩
    · rintro ⟨_, _, selected⟩
      exact Finset.mem_singleton.2 (Option.some.inj selected).symm

private theorem anchorRequired {r : Bool} {goal : Goal (routeModel .both) 0 (next r)}
    (covered : Covered routeCandidate goal) : anchor r ∈ goal.negative := by
  cases r with
  | false =>
    change (marked 0).Contains goal.positive goal.negative at covered
    obtain ⟨s, hs, negative⟩ := covered.2 _ List.mem_cons_self
    have eq : s = (1 : Fin 2) := Finset.mem_singleton.1 hs
    subst s
    exact negative
  | true =>
    change (marked 1).Contains goal.positive goal.negative at covered
    obtain ⟨s, hs, negative⟩ := covered.2 _ List.mem_cons_self
    have eq : s = (1 : Fin 3) := Finset.mem_singleton.1 hs
    subst s
    exact negative

/-- Each reply can miss the candidate on a legal action at the same root. -/
theorem no_uniform_reply (r : Bool) :
    ∃ step : Action (routeTable .both) id (routeRoot .both) (),
      ¬ Covered routeCandidate (step.child r) := by
  refine ⟨routeStep (!r), ?_⟩
  intro covered
  have chosen := ((routeStep (!r)).mem_child_negative r (anchor r)).1
    (anchorRequired covered)
  have tag : (⟨r, anchor r⟩ : Target (I := routeModel .both) (v := .start) ()) =
      ⟨!r, anchor (!r)⟩ := Finset.mem_singleton.1 chosen
  have sameReply : r = !r := congrArg Sigma.fst tag
  cases r <;> contradiction

private def verdict (hasWitness : Bool) (s : Fin 2) (a : Bool) : Bool :=
  a && !(hasWitness && s == 1)

private abbrev endModel (hasWitness : Bool) : Interface where
  View := Unit
  State _ := Fin 2
  Command _ := Bool
  Response _ := Empty
  next _ := ()
  Terminal := Bool
  row s a o := o = .inr (verdict hasWitness s a)
  total s a := ⟨.inr (verdict hasWitness s a), rfl⟩

private abbrev endPricing (hasWitness : Bool) : Pricing (endModel hasWitness) where
  priced s a o fee := o = .inr (verdict hasWitness s a) ∧ fee = 0
  project _ _ _ := by simp [endModel]

private def endTable (hasWitness : Bool) : Table (endPricing hasWitness) where
  views := [()]
  states _ := List.finRange 2
  commands _ := [false, true]
  responses _ := []
  allViews w := by cases w; exact List.mem_cons_self
  allStates s := List.mem_finRange s
  allCommands a := by change a ∈ [false, true]; cases a <;> simp
  allResponses r := r.elim
  rows s a := [(.inr (verdict hasWitness s a), 0)]
  exactRow _ _ _ _ := by simp

local instance {hasWitness : Bool} (w : (endModel hasWitness).View) :
    DecidableEq ((endModel hasWitness).State w) := inferInstanceAs (DecidableEq (Fin 2))

local instance {hasWitness : Bool} (w : (endModel hasWitness).View) :
    Hashable ((endModel hasWitness).State w) := inferInstanceAs (Hashable (Fin 2))

local instance {hasWitness : Bool} {w : (endModel hasWitness).View} (a : (endModel hasWitness).Command w) :
    DecidableEq ((endModel hasWitness).Response a) := inferInstanceAs (DecidableEq Empty)

local instance {hasWitness : Bool} {w : (endModel hasWitness).View} (a : (endModel hasWitness).Command w) :
    Hashable ((endModel hasWitness).Response a) := ⟨Empty.elim⟩

private def endCandidate {hasWitness : Bool} : Candidate (endModel hasWitness) :=
  fun _ => .active (marked 0)

private def endEvidence {hasWitness : Bool} : Evidence (endModel hasWitness) :=
  fun _ command => if command then some (.dead 0) else some (.terminal 0)

private def endRoot (hasWitness : Bool) : Goal (endModel hasWitness) 0 () :=
  Goal.initial 0 {0} {1} ∅

theorem terminal_and_dead_checked :
    check (endTable false) id endCandidate endEvidence (endRoot false) = true := by
  decide

theorem discharged_source_rejected :
    check (endTable true) id endCandidate endEvidence (endRoot true) = false := by
  decide

private def endStep : Action (endTable true) id (endRoot true) true := by
  refine ⟨∅, by decide, ?_, ?_⟩
  · intro s positive reason row
    have marker : s = (0 : Fin 2) := Finset.mem_singleton.1 positive
    subst s
    change (Sum.inr reason : Outcome (I := endModel true) (v := ()) true) =
      .inr (verdict true 0 true) at row
    exact Sum.inr.inj row
  · refine ⟨fun _ => none, ?_, ?_⟩
    · intro s pending
      have witness : s = (1 : Fin 2) := Finset.mem_singleton.1 pending.1
      subst s
      exact (pending.2 ⟨false, rfl, by change ¬ false = true; decide⟩).elim
    · intro x
      exact x.1.elim

theorem zero_premise_fits :
    (endRoot true).Fits (endPricing true) id (.act (depth := 0) true (fun r => r.elim)) :=
  endStep.sound (fun r => r.elim) (fun r => r.elim)

namespace Expansion

private inductive Command where
  | flip (pair : Bool)
  | test (pair : Bool)

private abbrev Reply : Command → Type
  | .flip _ => Unit
  | .test _ => Empty

private abbrev Outcome (a : Command) := (Σ _ : Reply a, Fin 9) ⊕ Bool

private def flipState (pair : Bool) (s : Fin 9) : Fin 9 :=
  if pair then
    if s = 3 then 4 else if s = 4 then 3 else s
  else
    if s = 1 then 2 else if s = 2 then 1 else s

private def flipTargets (pair : Bool) (s : Fin 9) : Fin 9 × List (Fin 9) :=
  if 7 ≤ s.val then (7, [8])
  else if 5 ≤ s.val then (5, [6])
  else (flipState pair s, [])

private def testPass (pair : Bool) (s : Fin 9) : Bool :=
  s != 0 && s.val < 5 && (if pair then s.val < 3 else 3 ≤ s.val)

private def rows : (a : Command) → Fin 9 → List (Outcome a × Nat)
  | .flip pair, s =>
    let targets := flipTargets pair s
    (.inl ⟨(), targets.1⟩, 0) :: targets.2.map (fun t => (.inl ⟨(), t⟩, 0))
  | .test pair, s => [(.inr (testPass pair s), 0)]

private abbrev model : Interface where
  View := Unit
  State _ := Fin 9
  Command _ := Command
  Response := Reply
  next _ := ()
  Terminal := Bool
  row s a o := ∃ fee, (o, fee) ∈ rows a s
  total s a := by
    cases a with
    | flip pair => exact ⟨.inl ⟨(), (flipTargets pair s).1⟩, 0, List.mem_cons_self⟩
    | test pair => exact ⟨.inr (testPass pair s), 0, List.mem_cons_self⟩

private def pricing : Pricing model where
  priced s a o fee := (o, fee) ∈ rows a s
  project _ _ _ := Iff.rfl

private def replies : (a : Command) → List (Reply a)
  | .flip _ => [()]
  | .test _ => []

private def table : Table pricing where
  views := [()]
  states _ := List.finRange 9
  commands _ := [.flip false, .flip true, .test false, .test true]
  responses := replies
  allViews w := by cases w; exact List.mem_cons_self
  allStates s := List.mem_finRange s
  allCommands a := by cases a <;> rename_i pair <;> cases pair <;> simp
  allResponses := by
    intro _ a r
    cases a
    · cases r
      exact List.mem_cons_self
    · exact r.elim
  rows s a := rows a s
  exactRow _ _ _ _ := Iff.rfl

local instance (a : Command) : DecidableEq (Reply a) := by
  cases a
  · exact inferInstanceAs (DecidableEq Unit)
  · exact inferInstanceAs (DecidableEq Empty)

local instance (a : Command) : Hashable (Reply a) := by
  cases a
  · exact inferInstanceAs (Hashable Unit)
  · exact ⟨Empty.elim⟩

private def pairCover (first second : Fin 9) : Cover (Fin 9) :=
  ⟨{first, second}, ⟨first, Finset.mem_insert_self _ _⟩⟩

private def candidate : Candidate model :=
  fun _ => .active ⟨⟨pairCover 1 2, [pairCover 3 4]⟩, ⟨singletonCover 0, []⟩⟩

private def evidence : Evidence model
  | _, .flip _ => some (.routed 0)
  | _, .test pair => some (.terminal (if pair then 1 else 0))

private def root : Goal model 0 () :=
  Goal.initial 0 {1, 3} {0, 5, 7} ∅

theorem checked : check table id candidate evidence root = true := by decide

theorem losing {d : Nat} (client : Client model d ()) : ¬ root.Fits pricing id client :=
  check_sound candidate checked client

private def flipUnions (pair : Bool) : List (Finset (Fin 9)) :=
  (rules table id root).filterMap fun
    | .act (.flip which) step =>
      if which == pair then some (step.child ()).negative else none
    | _ => none

-- These controls run the exact enumerator only to count its output.
#guard (flipUnions false).toFinset.card == 4
#guard (flipUnions true).toFinset.card == 4

private def children (g : Goal model 0 ()) : List (Goal model 0 ()) :=
  (rules table id g).flatMap fun rule => rule.children.map Sigma.snd

private def marker (bits : Bool × Bool) : Bool → Fin 9
  | false => if bits.1 then 2 else 1
  | true => if bits.2 then 4 else 3

private def minimum (bits : Bool × Bool) : Goal model 0 () :=
  Goal.initial 0 {marker bits false, marker bits true} {0} ∅

#guard (([root] ++ children root ++ (children root).flatMap children).map
  (·.positive)).toFinset =
  ([(false, false), (false, true), (true, false), (true, true)].map
    (fun bits => (minimum bits).positive)).toFinset

theorem distinct_minima : Function.Injective (fun bits => (minimum bits).positive) := by
  rintro ⟨first, second⟩ ⟨first', second'⟩
  cases first <;> cases second <;> cases first' <;> cases second' <;> decide

theorem minimum_losing (bits : Bool × Bool) {d : Nat} (client : Client model d ()) :
    ¬ (minimum bits).Fits pricing id client := by
  have accepted : check table id candidate evidence (minimum bits) = true := by
    obtain ⟨first, second⟩ := bits
    cases first <;> cases second <;> decide
  exact check_sound candidate accepted client

private theorem testFits (pair : Bool) (g : Goal model 0 ())
    (absent : ∀ s, g.peaks s = none)
    (positive : ∀ s ∈ g.positive, testPass pair s = true)
    (negative : g.negative ⊆ {0}) :
    g.Fits pricing id (.act (depth := 0) (.test pair) (fun r => r.elim)) := by
  let step : Action table id g (.test pair) := {
    negative := ∅
    pay := by simp [affordable, absent]
    terminal := by
      intro s member reason row
      obtain ⟨fee, listed⟩ := row
      have verdict := Sum.inr.inj (congrArg Prod.fst (List.mem_singleton.1 listed))
      exact verdict.trans (positive s member)
    routing := by
      refine ⟨fun _ => none, ?_, fun x => x.1.elim⟩
      intro s pending
      have eq : s = (0 : Fin 9) := Finset.mem_singleton.1 (negative pending.1)
      subst s
      have row : model.row (view := ()) 0 (.test pair) (.inr false) :=
        ⟨0, by simp [rows, testPass]⟩
      exact (pending.2 ⟨false, row, by change ¬ false = true; decide⟩).elim
  }
  exact step.sound (fun r => r.elim) (fun r => r.elim)

/-- Each proper easier goal has a halt or an actual terminal test. Since the
minimum has absent peaks, every easier goal also has absent peaks. -/
theorem minimum_is_minimal (bits : Bool × Bool) (g : Goal model 0 ())
    (positive : g.positive ⊆ (minimum bits).positive)
    (negative : g.negative ⊆ (minimum bits).negative)
    (absent : ∀ s, g.peaks s = none)
    (proper : g.positive ≠ (minimum bits).positive ∨ g.negative ≠ (minimum bits).negative) :
    ∃ d, ∃ client : Client model d (), g.Fits pricing id client := by
  by_cases anchorPresent : (0 : Fin 9) ∈ g.negative
  · have sameNegative : g.negative = (minimum bits).negative :=
      Finset.Subset.antisymm negative (Finset.singleton_subset_iff.2 anchorPresent)
    have differentPositive := proper.resolve_right (fun unequal => unequal sameNegative)
    have missing : ∃ pair, marker bits pair ∉ g.positive := by
      by_cases firstPresent : marker bits false ∈ g.positive
      · refine ⟨true, fun secondPresent => differentPositive ?_⟩
        exact Finset.Subset.antisymm positive
          (Finset.insert_subset_iff.2 ⟨firstPresent, Finset.singleton_subset_iff.2 secondPresent⟩)
      · exact ⟨false, firstPresent⟩
    obtain ⟨pair, omitted⟩ := missing
    refine ⟨1, _, testFits pair g absent ?_ negative⟩
    intro s member
    have listed := positive member
    change s ∈ ({marker bits false, marker bits true} : Finset (Fin 9)) at listed
    rcases Finset.mem_insert.1 listed with first | second
    · subst s
      cases pair
      · exact (omitted member).elim
      · obtain ⟨bit, other⟩ := bits
        cases bit <;> cases other <;> decide
    · obtain rfl := Finset.mem_singleton.1 second
      cases pair
      · obtain ⟨other, bit⟩ := bits
        cases bit <;> cases other <;> decide
      · exact (omitted member).elim
  · have empty : g.negative = ∅ := Finset.eq_empty_iff_forall_notMem.2 (fun s member => by
      have eq : s = (0 : Fin 9) := Finset.mem_singleton.1 (negative member)
      subst s
      exact anchorPresent member)
    exact ⟨0, .halt true, halt_sound pricing id g (by simp [haltAllowed, empty])⟩

end Expansion
end Minerva.Transition.PairedRowBudget.SignedCoverCertificateExamples

/-- info: 'Minerva.Transition.PairedRowBudget.SignedCoverCertificateExamples.routed_checked' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowBudget.SignedCoverCertificateExamples.routed_checked

/-- info: 'Minerva.Transition.PairedRowBudget.SignedCoverCertificateExamples.routed_losing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowBudget.SignedCoverCertificateExamples.routed_losing

/-- info: 'Minerva.Transition.PairedRowBudget.SignedCoverCertificateExamples.missing_row_rejected' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowBudget.SignedCoverCertificateExamples.missing_row_rejected

/-- info: 'Minerva.Transition.PairedRowBudget.SignedCoverCertificateExamples.repeated_fees_checked' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowBudget.SignedCoverCertificateExamples.repeated_fees_checked

/-- info: 'Minerva.Transition.PairedRowBudget.SignedCoverCertificateExamples.distinct_target_rejected' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowBudget.SignedCoverCertificateExamples.distinct_target_rejected

/-- info: 'Minerva.Transition.PairedRowBudget.SignedCoverCertificateExamples.missing_command_rejected' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowBudget.SignedCoverCertificateExamples.missing_command_rejected

/-- info: 'Minerva.Transition.PairedRowBudget.SignedCoverCertificateExamples.inactive_child_rejected' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowBudget.SignedCoverCertificateExamples.inactive_child_rejected

/-- info: 'Minerva.Transition.PairedRowBudget.SignedCoverCertificateExamples.uniform_checked' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowBudget.SignedCoverCertificateExamples.uniform_checked

/-- info: 'Minerva.Transition.PairedRowBudget.SignedCoverCertificateExamples.uniform_rejected_on_two_routes' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowBudget.SignedCoverCertificateExamples.uniform_rejected_on_two_routes

/-- info: 'Minerva.Transition.PairedRowBudget.SignedCoverCertificateExamples.no_uniform_reply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowBudget.SignedCoverCertificateExamples.no_uniform_reply

/-- info: 'Minerva.Transition.PairedRowBudget.SignedCoverCertificateExamples.terminal_and_dead_checked' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowBudget.SignedCoverCertificateExamples.terminal_and_dead_checked

/-- info: 'Minerva.Transition.PairedRowBudget.SignedCoverCertificateExamples.discharged_source_rejected' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowBudget.SignedCoverCertificateExamples.discharged_source_rejected

/-- info: 'Minerva.Transition.PairedRowBudget.SignedCoverCertificateExamples.zero_premise_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowBudget.SignedCoverCertificateExamples.zero_premise_fits

/-- info: 'Minerva.Transition.PairedRowBudget.SignedCoverCertificateExamples.Expansion.checked' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowBudget.SignedCoverCertificateExamples.Expansion.checked

/-- info: 'Minerva.Transition.PairedRowBudget.SignedCoverCertificateExamples.Expansion.losing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowBudget.SignedCoverCertificateExamples.Expansion.losing

/-- info: 'Minerva.Transition.PairedRowBudget.SignedCoverCertificateExamples.Expansion.distinct_minima' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowBudget.SignedCoverCertificateExamples.Expansion.distinct_minima

/-- info: 'Minerva.Transition.PairedRowBudget.SignedCoverCertificateExamples.Expansion.minimum_losing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowBudget.SignedCoverCertificateExamples.Expansion.minimum_losing

/-- info: 'Minerva.Transition.PairedRowBudget.SignedCoverCertificateExamples.Expansion.minimum_is_minimal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowBudget.SignedCoverCertificateExamples.Expansion.minimum_is_minimal
