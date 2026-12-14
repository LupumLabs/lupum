import Minerva.Transition.PairedRowBudgetSolver

set_option autoImplicit false

/-!
# Fixed-budget search controls

A free retry changes the public phase and preserves the hidden bit. Testing
can reject a negative cheaply, but another terminal on that same input
exceeds budget one. The free cycle alone cannot classify either input.

A deep chain carries two distinct reached states through each public phase
at budget zero. The single-reply control executes the resulting client on
both states. The two-reply variant delivers distinct replies with the same
concrete successors. Repeated declarations exercise exact shared premises.

A fixed public phase can classify both signs even when a paid retry would
generate many different prefix spends. The terminal command can declare an
unused reply, and a free step can lead into the classifying phase. A legal
halt or a direct classifier avoids combining the independent routes of
twenty negatives. Two free preparations can put the classifier and the
routing action in distinct child views. Shared targets test merging equal
routing sets, and forced targets can absorb twenty binary choices. A paid
retry with no classifier exercises a large losing list and a wide view
with two reachable states. A wide response alphabet with one shared reply
forces a second command to classify both signs at that reply.
-/

namespace Minerva.Transition.PairedRowBudgetExamples

open Minerva.Transition.TypedExitTesting (Interface Client Ending)
open Minerva.Transition.PairedRowSpend (Pricing)
open Minerva.Transition.PairedRowBudget (Table Goal rules solve checkLosing)

private abbrev Outcome := (Σ _ : Unit, Bool) ⊕ Bool

private def rows (extraSuccessor : Bool) : Bool → Bool → List (Outcome × Nat)
  | s, false => (.inl ⟨(), s⟩, 0) ::
      if extraSuccessor then [(.inl ⟨(), !s⟩, 0)] else []
  | true, true => [(.inr true, 0)]
  | false, true => [(.inr false, 0), (.inr true, 2)]

private def interface (extraSuccessor : Bool) : Interface where
  View := Bool
  State _ := Bool
  Command _ := Bool
  Response _ := Unit
  next {v} {_} _ := !v
  Terminal := Bool
  row s a result := ∃ charge, (result, charge) ∈ rows extraSuccessor s a
  total := by
    intro v s a
    cases a
    · exact ⟨.inl ⟨(), s⟩, 0, List.Mem.head _⟩
    · cases s
      · exact ⟨.inr false, 0, List.Mem.head _⟩
      · exact ⟨.inr true, 0, List.Mem.head _⟩

private def pricing (extraSuccessor : Bool) : Pricing (interface extraSuccessor) where
  priced s a o k := (o, k) ∈ rows extraSuccessor s a
  project _ _ _ := Iff.rfl

variable {extraSuccessor : Bool}

local instance : DecidableEq (interface extraSuccessor).View :=
  inferInstanceAs (DecidableEq Bool)
local instance : Hashable (interface extraSuccessor).View := inferInstanceAs (Hashable Bool)
local instance (v : (interface extraSuccessor).View) :
    DecidableEq ((interface extraSuccessor).State v) := inferInstanceAs (DecidableEq Bool)
local instance (v : (interface extraSuccessor).View) :
    Hashable ((interface extraSuccessor).State v) := inferInstanceAs (Hashable Bool)
local instance {v : (interface extraSuccessor).View} (a : (interface extraSuccessor).Command v) :
    DecidableEq ((interface extraSuccessor).Response a) := inferInstanceAs (DecidableEq Unit)
local instance {v : (interface extraSuccessor).View} (a : (interface extraSuccessor).Command v) :
    Hashable ((interface extraSuccessor).Response a) := inferInstanceAs (Hashable Unit)

private def table (extraSuccessor : Bool) : Table (pricing extraSuccessor) where
  views := [false, true]
  states _ := [false, true]
  commands _ := [false, true]
  responses _ := [()]
  allViews := by
    intro v
    cases v
    · exact List.Mem.head _
    · exact List.Mem.tail _ (List.Mem.head _)
  allStates := by
    intro v s
    cases s
    · exact List.Mem.head _
    · exact List.Mem.tail _ (List.Mem.head _)
  allCommands := by
    intro v a
    cases a
    · exact List.Mem.head _
    · exact List.Mem.tail _ (List.Mem.head _)
  allResponses := by intro v a r; cases r; exact List.Mem.head _
  rows s a := rows extraSuccessor s a
  exactRow _ _ _ _ := Iff.rfl

private def start (extraSuccessor : Bool) (b : Nat) : Goal (interface extraSuccessor) b false :=
  Goal.initial b {true} {false} {false, true}

private def cheapWitnessOutsideCap : Bool :=
  match solve (table false) id (start false 1) with
  | .client _ => false
  | .losing loss _ => checkLosing (table false) id (start false 1) loss &&
      !checkLosing (table false) id (start false 1) [⟨false, start false 1⟩]

#guard cheapWitnessOutsideCap

private def acceptedAtCap : Bool :=
  match solve (table false) id (start false 2) with
  | .client _ => true
  | .losing _ _ => false

#guard acceptedAtCap

-- The negative has two actual continuing targets at the same reply.
-- Each generated rule chooses one target for that negative.
#guard (rules (table true) id (start true 1)).length == 2

private def chainRows {steps : Nat} (extraReplies : Nat) (v : Fin (steps + 1)) (s : Bool) :
    List (((Σ _ : Fin (extraReplies + 1), Bool) ⊕ Bool) × Nat) :=
  if v.val < steps then (List.finRange (extraReplies + 1)).map fun r => (.inl ⟨r, s⟩, 0)
  else [(.inr s, 0)]

private def chain (steps extraReplies : Nat) : Interface where
  View := Fin (steps + 1)
  State _ := Bool
  Command _ := Unit
  Response _ := Fin (extraReplies + 1)
  next {v} {_} _ := if more : v.val < steps then ⟨v.val + 1, Nat.succ_lt_succ more⟩ else v
  Terminal := Bool
  row {v} s _ o := ∃ k, (o, k) ∈ chainRows extraReplies v s
  total := by
    intro v s _
    by_cases more : v.val < steps
    · exact ⟨.inl ⟨0, s⟩, 0, by
        rw [chainRows, if_pos more]
        exact List.mem_map_of_mem (List.mem_finRange (0 : Fin (extraReplies + 1)))⟩
    · exact ⟨.inr s, 0, by simp [chainRows, more]⟩

private def chainPricing (steps extraReplies : Nat) : Pricing (chain steps extraReplies) where
  priced {v} s _ o k := (o, k) ∈ chainRows extraReplies v s
  project _ _ _ := Iff.rfl

variable {steps extraReplies : Nat}

local instance : DecidableEq (chain steps extraReplies).View :=
  inferInstanceAs (DecidableEq (Fin (steps + 1)))
local instance : Hashable (chain steps extraReplies).View :=
  inferInstanceAs (Hashable (Fin (steps + 1)))
local instance (v : (chain steps extraReplies).View) :
    DecidableEq ((chain steps extraReplies).State v) :=
  inferInstanceAs (DecidableEq Bool)
local instance (v : (chain steps extraReplies).View) :
    Hashable ((chain steps extraReplies).State v) := inferInstanceAs (Hashable Bool)
local instance {v : (chain steps extraReplies).View} (a : (chain steps extraReplies).Command v) :
    DecidableEq ((chain steps extraReplies).Response a) :=
  inferInstanceAs (DecidableEq (Fin (extraReplies + 1)))
local instance {v : (chain steps extraReplies).View} (a : (chain steps extraReplies).Command v) :
    Hashable ((chain steps extraReplies).Response a) :=
  inferInstanceAs (Hashable (Fin (extraReplies + 1)))

private def chainTable (steps extraReplies : Nat) (repeatReplies : Bool) :
    Table (chainPricing steps extraReplies) where
  views := List.finRange (steps + 1)
  states _ := [false, true]
  commands _ := [()]
  responses _ := (List.finRange (extraReplies + 1)).flatMap fun r =>
    if repeatReplies then [r, r] else [r]
  allViews v := List.mem_finRange v
  allStates := by intro v s; cases s <;> simp
  allCommands := by intro v a; cases a; exact List.mem_cons_self
  allResponses r := List.mem_flatMap.2 ⟨r, List.mem_finRange r, by split <;> simp⟩
  rows {v} s _ := chainRows extraReplies v s
  exactRow _ _ _ _ := Iff.rfl

-- Follow the selected actual replies. The hidden bit is preserved until the terminal.
private def chainVerdict (reply : Fin (extraReplies + 1)) (hidden : Bool) :
    {d : Nat} → {v : (chain steps extraReplies).View} → Client (chain steps extraReplies) d v → Bool
  | _, _, .halt pass => pass
  | _, v, .act _ branch =>
    if v.val < steps then chainVerdict reply hidden (branch reply) else hidden

private def chainRejects :
    {d : Nat} → {v : (chain steps extraReplies).View} → Client (chain steps extraReplies) d v → Bool
  | _, _, .halt pass => !pass
  | _, v, .act _ branch =>
    if v.val < steps then
      (List.finRange (extraReplies + 1)).any fun r => chainRejects (branch r)
    else true

private def chainGoal (steps extraReplies : Nat) :
    Goal (chain steps extraReplies) 0 ⟨0, Nat.zero_lt_succ _⟩ :=
  Goal.initial 0 {true} {false} {false, true}

private def checkChain (steps extraReplies : Nat) (repeatReplies : Bool) : Bool :=
  match solve (chainTable steps extraReplies repeatReplies) id (chainGoal steps extraReplies) with
  | .client winner => winner.depth == steps + 1 &&
      chainVerdict 0 true winner.client && chainVerdict (Fin.last extraReplies) true winner.client &&
      chainRejects winner.client
  | .losing _ _ => false

private def deepZeroCostChain : Bool := checkChain 32 0 false
private def sharedPremiseChain : Bool := checkChain 32 1 true

private def longNarrowChain : Bool :=
  let steps := 1024
  match solve (chainTable steps 0 false) id (chainGoal steps 0) with
  | .client winner => winner.depth == steps + 1 &&
      chainVerdict 0 true winner.client && !(chainVerdict 0 false winner.client)
  | .losing _ _ => false

#guard deepZeroCostChain
#guard sharedPremiseChain
#guard longNarrowChain

private abbrev wideReplyCount := 4096

private abbrev WideReply (terminal : Bool) := if terminal then Empty else Fin wideReplyCount

private def wideReplyRows : (v : Bool) → Bool → List (((Σ _ : WideReply v, Bool) ⊕ Bool) × Nat)
  | false, true => (List.finRange wideReplyCount).map fun r => (.inl ⟨r, true⟩, 1)
  | false, false => [(.inl ⟨(0 : Fin wideReplyCount), false⟩, 1)]
  | true, s => [(.inr s, 1)]

private abbrev wideReplyInterface : Interface where
  View := Bool
  State _ := Bool
  Command _ := Unit
  Response {v} _ := WideReply v
  next _ := true
  Terminal := Bool
  row {v} s _ o := ∃ k, (o, k) ∈ wideReplyRows v s
  total := by
    intro v s _
    cases v <;> cases s
    case false.true =>
      exact ⟨.inl ⟨(0 : Fin wideReplyCount), true⟩, 1, List.mem_map_of_mem (List.mem_finRange _)⟩
    all_goals exact ⟨_, 1, List.mem_cons_self⟩

private def wideReplyPricing : Pricing wideReplyInterface where
  priced {v} s _ o k := (o, k) ∈ wideReplyRows v s
  project _ _ _ := Iff.rfl

local instance {v : wideReplyInterface.View} (a : wideReplyInterface.Command v) :
    DecidableEq (wideReplyInterface.Response a) := by
  cases v
  · exact inferInstanceAs (DecidableEq (Fin wideReplyCount))
  · exact fun r => nomatch r
local instance {v : wideReplyInterface.View} (a : wideReplyInterface.Command v) :
    Hashable (wideReplyInterface.Response a) := by
  cases v
  · exact inferInstanceAs (Hashable (Fin wideReplyCount))
  · exact ⟨fun r => nomatch r⟩

private def wideReplyTable : Table wideReplyPricing where
  views := [false, true]
  states _ := [false, true]
  commands _ := [()]
  responses {v} _ := match v with | false => List.finRange wideReplyCount | true => []
  allViews := by intro v; cases v <;> simp
  allStates := by intro v s; cases s <;> simp
  allCommands := by intro v a; cases a; exact List.mem_cons_self
  allResponses := by intro v a r; cases v; exact List.mem_finRange r; exact nomatch r
  rows {v} s _ := wideReplyRows v s
  exactRow _ _ _ _ := Iff.rfl

private def wideReplyRuns : {d : Nat} → {v : wideReplyInterface.View} →
    Client wideReplyInterface d v → Bool → List (Ending Bool × Nat)
  | _, _, .halt pass, _ => [(.verdict pass, 0)]
  | _, _, .act a branch, s => (wideReplyTable.rows s a).flatMap fun
    | (.inr reason, inc) => [(.source reason, inc)]
    | (.inl ⟨r, t⟩, inc) => (wideReplyRuns (branch r) t).map fun (e, rest) => (e, inc + rest)

-- Reply zero is the only routing for the negative and a positive can also emit it.
private def wideSharedReply : Bool :=
  let cap := 2
  let start : Goal wideReplyInterface cap false := Goal.initial cap {true} {false} {false, true}
  match solve wideReplyTable id start with
  | .client winner =>
    let positive := wideReplyRuns winner.client true
    winner.depth == 2 && positive.length == wideReplyCount &&
      positive.all (fun
        | (.source true, spend) | (.verdict true, spend) => decide (spend ≤ cap)
        | _ => false) &&
      match wideReplyRuns winner.client false with
      | [(.source false, spend)] => spend == cap
      | _ => false
  | .losing _ _ => false

#guard wideSharedReply

private inductive TerminalMode
  | direct
  | unusedReply
  | afterPreparation

private def retryReply : TerminalMode → Bool → Type
  | _, false => Unit
  | .direct, true => Empty
  | _, true => Unit

private def terminalOrRetryRows : (mode : TerminalMode) → (phase s a : Bool) →
    List (((Σ _ : retryReply mode a, Bool) ⊕ Bool) × Nat)
  | _, _, s, false => [(.inl ⟨(), s⟩, 1)]
  | .afterPreparation, false, s, true => [(.inl ⟨(), s⟩, 0)]
  | _, _, s, true => [(.inr s, 0)]

private def terminalOrRetry (mode : TerminalMode) : Interface where
  View := Bool
  State _ := Bool
  Command _ := Bool
  Response := retryReply mode
  next {v} {a} _ := v || a
  Terminal := Bool
  row {v} s a o := ∃ k, (o, k) ∈ terminalOrRetryRows mode v s a
  total := by
    intro v s a
    cases a
    · exact ⟨_, _, List.mem_cons_self⟩
    · cases mode <;> cases v <;> exact ⟨_, _, List.mem_cons_self⟩

private def terminalOrRetryPricing (mode : TerminalMode) : Pricing (terminalOrRetry mode) where
  priced {v} s a o k := (o, k) ∈ terminalOrRetryRows mode v s a
  project _ _ _ := Iff.rfl

variable {mode : TerminalMode}

local instance : DecidableEq (terminalOrRetry mode).View := inferInstanceAs (DecidableEq Bool)
local instance : Hashable (terminalOrRetry mode).View := inferInstanceAs (Hashable Bool)
local instance (v : (terminalOrRetry mode).View) : DecidableEq ((terminalOrRetry mode).State v) :=
  inferInstanceAs (DecidableEq Bool)
local instance (v : (terminalOrRetry mode).View) : Hashable ((terminalOrRetry mode).State v) :=
  inferInstanceAs (Hashable Bool)
local instance {v : (terminalOrRetry mode).View} (a : (terminalOrRetry mode).Command v) :
    DecidableEq ((terminalOrRetry mode).Response a) := by
  cases a
  · exact inferInstanceAs (DecidableEq Unit)
  · cases mode
    · exact fun x => nomatch x
    all_goals exact inferInstanceAs (DecidableEq Unit)

local instance {v : (terminalOrRetry mode).View} (a : (terminalOrRetry mode).Command v) :
    Hashable ((terminalOrRetry mode).Response a) := by
  cases a
  · exact inferInstanceAs (Hashable Unit)
  · cases mode
    · exact ⟨fun x => nomatch x⟩
    all_goals exact inferInstanceAs (Hashable Unit)

private def terminalOrRetryTable (mode : TerminalMode) : Table (terminalOrRetryPricing mode) where
  views := [false, true]
  states _ := [false, true]
  commands _ := [false, true]
  responses
    | false => [()]
    | true => match mode with
      | .direct => []
      | .unusedReply => [()]
      | .afterPreparation => [()]
  allViews := by intro v; cases v <;> simp
  allStates := by intro v s; cases s <;> simp
  allCommands := by intro v a; cases a <;> simp
  allResponses := by
    intro v a r
    cases a
    · cases r
      exact List.mem_cons_self
    · cases mode
      · exact nomatch r
      all_goals
        cases r
        exact List.mem_cons_self
  rows {v} s a := terminalOrRetryRows mode v s a
  exactRow _ _ _ _ := Iff.rfl

private def checkTerminalSkipsPaidRetry (mode : TerminalMode) (depth : Nat) : Bool :=
  let cap := 32768
  let start : Goal (terminalOrRetry mode) cap false :=
    Goal.initial cap {true} {false} {false, true}
  match solve (terminalOrRetryTable mode) id start with
  | .client winner => winner.depth == depth
  | .losing _ _ => false

private def terminalSkipsPaidRetry : Bool := checkTerminalSkipsPaidRetry .direct 1
private def unusedTerminalReplySkipsPaidRetry : Bool := checkTerminalSkipsPaidRetry .unusedReply 1
private def preparedTerminalSkipsPaidRetry : Bool :=
  checkTerminalSkipsPaidRetry .afterPreparation 2

#guard terminalSkipsPaidRetry
#guard unusedTerminalReplySkipsPaidRetry
#guard preparedTerminalSkipsPaidRetry

private def paidRetry (extraStates : Nat) : Interface where
  View := Unit
  State _ := Fin (extraStates + 2)
  Command _ := Unit
  Response _ := Unit
  next _ := ()
  Terminal := Bool
  row s _ o := o = .inl ⟨(), s⟩
  total := fun _ _ => ⟨_, rfl⟩

private def retryCharge {extraStates : Nat} (s : Fin (extraStates + 2)) : Nat :=
  if s.val < 2 then 1 else extraStates + 1

private def paidRetryPricing (extraStates : Nat) : Pricing (paidRetry extraStates) where
  priced s _ o k := o = .inl ⟨(), s⟩ ∧ k = retryCharge s
  project s _ _ := ⟨fun row => ⟨retryCharge s, row, rfl⟩, fun ⟨_, row, _⟩ => row⟩

variable {extraStates : Nat}

local instance : DecidableEq (paidRetry extraStates).View := inferInstanceAs (DecidableEq Unit)
local instance : Hashable (paidRetry extraStates).View := inferInstanceAs (Hashable Unit)
local instance (v : (paidRetry extraStates).View) : DecidableEq ((paidRetry extraStates).State v) :=
  inferInstanceAs (DecidableEq (Fin (extraStates + 2)))
local instance (v : (paidRetry extraStates).View) : Hashable ((paidRetry extraStates).State v) :=
  inferInstanceAs (Hashable (Fin (extraStates + 2)))
local instance {v : (paidRetry extraStates).View} (a : (paidRetry extraStates).Command v) :
    DecidableEq ((paidRetry extraStates).Response a) := inferInstanceAs (DecidableEq Unit)
local instance {v : (paidRetry extraStates).View} (a : (paidRetry extraStates).Command v) :
    Hashable ((paidRetry extraStates).Response a) := inferInstanceAs (Hashable Unit)

private def paidRetryTable (extraStates : Nat) : Table (paidRetryPricing extraStates) where
  views := [()]
  states _ := List.finRange (extraStates + 2)
  commands _ := [()]
  responses _ := [()]
  allViews := by intro v; cases v; exact List.mem_cons_self
  allStates s := List.mem_finRange s
  allCommands := by intro _ a; cases a; exact List.mem_cons_self
  allResponses := by intro _ _ r; cases r; exact List.mem_cons_self
  rows s _ := [(.inl ⟨(), s⟩, retryCharge s)]
  exactRow := by
    intro _ s _ o k
    change (o, k) ∈ [(.inl ⟨(), s⟩, retryCharge s)] ↔
      o = .inl ⟨(), s⟩ ∧ k = retryCharge s
    simp

private def paidRetryLosesAtCap (extraStates cap : Nat) : Bool :=
  let table := paidRetryTable extraStates
  let no : Fin (extraStates + 2) := 0
  let yes : Fin (extraStates + 2) := 1
  let start : Goal (paidRetry extraStates) cap () := Goal.initial cap {yes} {no} {no, yes}
  match solve table id start with
  | .losing loss _ => loss.length == cap + 1 && checkLosing table id start loss
  | .client _ => false

-- In the wide view each extra state would exceed the cap if it acquired a peak.
#guard paidRetryLosesAtCap 0 32768 && paidRetryLosesAtCap 1022 64

private abbrev RoutingState := Fin 20 × Bool

private def routingReply : Bool → Type
  | false => Unit
  | true => Empty

private def sharedIndices : List (Fin 20) := (List.finRange 20).take 16

private def routingRows (shared : Bool) (s : RoutingState) :
    (a : Bool) → List (((Σ _ : routingReply a, RoutingState) ⊕ Bool) × Nat)
  | false =>
    if shared then sharedIndices.map fun i => (.inl ⟨(), (i, true)⟩, 0)
    else [(.inl ⟨(), (s.1, false)⟩, 0), (.inl ⟨(), (s.1, true)⟩, 0)]
  | true => [(.inr s.2, 0)]

private def routingInterface (shared : Bool) : Interface where
  View := Unit
  State _ := RoutingState
  Command _ := Bool
  Response := routingReply
  next _ := ()
  Terminal := Bool
  row s a o := ∃ k, (o, k) ∈ routingRows shared s a
  total := by
    intro _ s a
    cases a
    · cases shared
      · exact ⟨_, 0, List.mem_cons_self⟩
      · exact ⟨.inl ⟨(), (0, true)⟩, 0, List.mem_map_of_mem
          (show (0 : Fin 20) ∈ sharedIndices by decide)⟩
    · exact ⟨_, 0, List.mem_cons_self⟩

private def routingPricing (shared : Bool) : Pricing (routingInterface shared) where
  priced s a o k := (o, k) ∈ routingRows shared s a
  project _ _ _ := Iff.rfl

variable {shared : Bool}

local instance : DecidableEq (routingInterface shared).View := inferInstanceAs (DecidableEq Unit)
local instance : Hashable (routingInterface shared).View := inferInstanceAs (Hashable Unit)
local instance (v : (routingInterface shared).View) :
    DecidableEq ((routingInterface shared).State v) :=
  inferInstanceAs (DecidableEq RoutingState)
local instance (v : (routingInterface shared).View) :
    Hashable ((routingInterface shared).State v) := inferInstanceAs (Hashable RoutingState)
local instance {v : (routingInterface shared).View} (a : (routingInterface shared).Command v) :
    DecidableEq ((routingInterface shared).Response a) := by
  cases a
  · exact inferInstanceAs (DecidableEq Unit)
  · exact fun x => nomatch x

local instance {v : (routingInterface shared).View} (a : (routingInterface shared).Command v) :
    Hashable ((routingInterface shared).Response a) := by
  cases a
  · exact inferInstanceAs (Hashable Unit)
  · exact ⟨fun x => nomatch x⟩

private def routingStates : List RoutingState :=
  (List.finRange 20).flatMap fun i => [(i, false), (i, true)]

private theorem mem_routingStates (s : RoutingState) : s ∈ routingStates := by
  rcases s with ⟨i, bit⟩
  exact List.mem_flatMap.2 ⟨i, List.mem_finRange i, by cases bit <;> simp⟩

private def routingTable (shared : Bool) : Table (routingPricing shared) where
  views := [()]
  states _ := routingStates
  commands _ := [true, false]
  responses
    | false => [()]
    | true => []
  allViews := by intro v; cases v; exact List.mem_cons_self
  allStates := mem_routingStates
  allCommands := by intro _ a; cases a <;> simp
  allResponses := by
    intro _ a r
    cases a
    · cases r
      exact List.mem_cons_self
    · exact nomatch r
  rows s a := routingRows shared s a
  exactRow _ _ _ _ := Iff.rfl

private def independentNegatives : Finset RoutingState :=
  ((List.finRange 20).map fun i => (i, false)).toFinset

private def haltSkipsIndependentRoutes : Bool :=
  let start : Goal (routingInterface false) 0 () :=
    Goal.initial 0 ∅ independentNegatives independentNegatives
  independentNegatives.card == 20 &&
    !(checkLosing (routingTable false) id start [⟨(), start⟩]) &&
    match solve (routingTable false) id start with
    | .client ⟨0, .halt false, _⟩ => true
    | _ => false

#guard haltSkipsIndependentRoutes

private def terminalSkipsIndependentRoutes : Bool :=
  let positives : Finset RoutingState := {(0, true)}
  let start : Goal (routingInterface false) 0 () :=
    Goal.initial 0 positives independentNegatives (positives ∪ independentNegatives)
  !(checkLosing (routingTable false) id start [⟨(), start⟩]) &&
  match solve (routingTable false) id start with
  | .client ⟨1, .act true _, _⟩ => true
  | _ => false

#guard terminalSkipsIndependentRoutes

private def sharedRoutesDedup : Bool :=
  let negatives : Finset RoutingState := (sharedIndices.map fun i => (i, false)).toFinset
  let start : Goal (routingInterface true) 0 () := Goal.initial 0 ∅ negatives negatives
  let continuingCount := (rules (routingTable true) id start).countP fun rule =>
    match rule with
    | .act a _ => !a
    | .halt _ _ => false
  negatives.card == 16 && continuingCount == 2 ^ 16 - 1

#guard sharedRoutesDedup

private abbrev ForcedState := Fin 20 × (Bool ⊕ Unit)

private def forcedRows (s : ForcedState) :
    List (((Σ _ : Unit, ForcedState) ⊕ Bool) × Nat) :=
  match s.2 with
  | .inl _ => [(.inl ⟨(), s⟩, 0)]
  | .inr _ => [(.inl ⟨(), (s.1, .inl false)⟩, 0), (.inl ⟨(), (s.1, .inl true)⟩, 0)]

private def forcedInterface : Interface where
  View := Unit
  State _ := ForcedState
  Command _ := Unit
  Response _ := Unit
  next _ := ()
  Terminal := Bool
  row s _ o := ∃ k, (o, k) ∈ forcedRows s
  total := by
    rintro _ ⟨i, kind⟩ _
    cases kind <;> exact ⟨_, 0, List.mem_cons_self⟩

private def forcedPricing : Pricing forcedInterface where
  priced s _ o k := (o, k) ∈ forcedRows s
  project _ _ _ := Iff.rfl

local instance (v : forcedInterface.View) : DecidableEq (forcedInterface.State v) :=
  inferInstanceAs (DecidableEq ForcedState)
local instance {v : forcedInterface.View} (a : forcedInterface.Command v) :
    DecidableEq (forcedInterface.Response a) := inferInstanceAs (DecidableEq Unit)

-- List forty singleton witnesses before the twenty independent binary groups.
private def forcedStates : List ForcedState :=
  let indices := List.finRange 20
  (indices.flatMap fun i => [(i, .inl false), (i, .inl true)]) ++
    (indices.map fun i => (i, .inr ()))

private theorem mem_forcedStates (s : ForcedState) : s ∈ forcedStates := by
  rcases s with ⟨i, bit | flag⟩
  · apply List.mem_append_left
    exact List.mem_flatMap.2 ⟨i, List.mem_finRange i, by cases bit <;> simp⟩
  · cases flag
    apply List.mem_append_right
    exact List.mem_map_of_mem (List.mem_finRange i)

private def forcedTable : Table forcedPricing where
  views := [()]
  states _ := forcedStates
  commands _ := [()]
  responses _ := [()]
  allViews := by intro w; cases w; exact List.mem_cons_self
  allStates := mem_forcedStates
  allCommands := by intro _ a; cases a; exact List.mem_cons_self
  allResponses := by intro _ _ r; cases r; exact List.mem_cons_self
  rows s _ := forcedRows s
  exactRow _ _ _ _ := Iff.rfl

private def forcedPrefixSingleUnion : Bool :=
  let negatives := forcedStates.toFinset
  let start : Goal forcedInterface 0 () := Goal.initial 0 ∅ negatives negatives
  let targetCounts := (rules forcedTable id start).filterMap fun rule =>
    match rule with
    | .act _ action => some action.negative.card
    | .halt _ _ => none
  negatives.card == 60 && targetCounts == [40]

#guard forcedPrefixSingleUnion

private inductive PreparationView
  | prepare
  | classifier
  | wide
  deriving DecidableEq, Hashable

private abbrev preparationCommand : PreparationView → Type
  | .prepare => Bool
  | _ => Unit

private def preparationReply : PreparationView → Type
  | .classifier => Empty
  | _ => Unit

private def preparationNext : (v : PreparationView) → preparationCommand v → PreparationView
  | .prepare, false => .wide
  | .prepare, true => .classifier
  | v, _ => v

private def preparationRows : (v : PreparationView) → RoutingState →
    List (((Σ _ : preparationReply v, RoutingState) ⊕ Bool) × Nat)
  | .prepare, s => [(.inl ⟨(), s⟩, 0)]
  | .classifier, s => routingRows false s true
  | .wide, s => routingRows false s false

private def preparationInterface : Interface where
  View := PreparationView
  State _ := RoutingState
  Command := preparationCommand
  Response {v} _ := preparationReply v
  next {v} {a} _ := preparationNext v a
  Terminal := Bool
  row {v} s _ o := ∃ k, (o, k) ∈ preparationRows v s
  total := by intro v s _; cases v <;> exact ⟨_, 0, List.mem_cons_self⟩

private def preparationPricing : Pricing preparationInterface where
  priced {v} s _ o k := (o, k) ∈ preparationRows v s
  project _ _ _ := Iff.rfl

local instance : DecidableEq preparationInterface.View :=
  inferInstanceAs (DecidableEq PreparationView)
local instance : Hashable preparationInterface.View :=
  inferInstanceAs (Hashable PreparationView)
local instance (v : preparationInterface.View) : DecidableEq (preparationInterface.State v) :=
  inferInstanceAs (DecidableEq RoutingState)
local instance (v : preparationInterface.View) : Hashable (preparationInterface.State v) :=
  inferInstanceAs (Hashable RoutingState)
local instance {v : preparationInterface.View} (a : preparationInterface.Command v) :
    DecidableEq (preparationInterface.Response a) := by
  cases v with
  | classifier => exact fun x => nomatch x
  | prepare | wide => exact inferInstanceAs (DecidableEq Unit)

local instance {v : preparationInterface.View} (a : preparationInterface.Command v) :
    Hashable (preparationInterface.Response a) := by
  cases v with
  | classifier => exact ⟨fun x => nomatch x⟩
  | prepare | wide => exact inferInstanceAs (Hashable Unit)

private def preparationTable : Table preparationPricing where
  views := [.prepare, .classifier, .wide]
  states _ := routingStates
  commands
    | .prepare => [false, true]
    | .classifier | .wide => [()]
  responses {v} _ :=
    match v with
    | .classifier => []
    | .prepare | .wide => [()]
  allViews := by intro v; cases v <;> simp
  allStates := mem_routingStates
  allCommands := by
    intro v a
    cases v with
    | prepare => cases a <;> simp
    | classifier | wide => cases a; exact List.mem_cons_self
  allResponses := by
    intro v _ r
    cases v with
    | classifier => exact nomatch r
    | prepare | wide => cases r; exact List.mem_cons_self
  rows {v} s _ := preparationRows v s
  exactRow _ _ _ _ := Iff.rfl

private def preparationSkipsWideSibling : Bool :=
  let positives : Finset RoutingState := {(0, true)}
  let start : Goal preparationInterface 0 PreparationView.prepare :=
    Goal.initial 0 positives independentNegatives (positives ∪ independentNegatives)
  match solve preparationTable id start with
  | .client ⟨2, .act true branch, _⟩ =>
    match branch () with
    | .act _ _ => true
    | .halt _ => false
  | _ => false

#guard preparationSkipsWideSibling

private def orderedPremiseRules (count : Nat) (loseLast : Bool) :
    FiniteRuleSearch.Rules (Fin (count + 1)) where
  Rule _ := Unit
  choices n := if loseLast && n.val == count then [] else [()]
  premises {n} _ :=
    if n.val = 0 then (List.finRange count).map Fin.succ
    else if n.val = 1 then []
    else [⟨n.val - 1, (Nat.sub_le ..).trans_lt n.isLt⟩]

-- Each child requires its predecessor, so the root's missing premises
-- become available in order across separate wakeups.
private def orderedPremisesResume : Bool :=
  let count := 2048
  let rules := orderedPremiseRules count false
  let build {n} (r : rules.Rule n) (_ : r ∈ rules.choices n)
      (children : (m : Fin (count + 1)) → m ∈ rules.premises r → Nat) : Nat :=
    (rules.premises r).attach.foldl (fun depth child =>
      max depth (children child.val child.property)) 0 + 1
  match FiniteRuleSearch.solveWith (W := fun _ => Nat) rules build 0 with
  | .inr _ => false
  | .inl depth =>
    depth == count + 1 &&
      let losingRules := orderedPremiseRules count true
      match FiniteRuleSearch.solveWith (W := fun _ => Unit) losingRules (fun _ _ _ => ()) 0 with
      | .inl _ => false
      | .inr loss => FiniteRuleSearch.checkLosing losingRules 0 loss.val

#guard orderedPremisesResume

end Minerva.Transition.PairedRowBudgetExamples
