import Minerva.Transition.FixedCapHistory

set_option autoImplicit false

/-!
# Controls for fixed-cap spine observations

Two pairs use the same public protocol. In the first all rows cost zero and
an earlier source reason masks a later one. The other has no terminals and
the other public reply already exceeds the cap before the selected free reply.
-/

namespace Minerva.Transition.FixedCapHistoryExamples

open TypedExitTesting PairedRowSpend FixedCapHistory

inductive Mode | reasons | costs deriving DecidableEq
inductive Phase | start | body deriving DecidableEq

abbrev Hidden := Phase × Bool
abbrev Output := (Σ _ : Bool, Hidden) ⊕ Unit

def row (m : Mode) (s : Hidden) : Output → Prop
  | .inl ⟨_, t⟩ => t = (.body, s.2)
  | .inr _ => m = .reasons ∧ (s.1 = .start ∨ s.2 = true)

def table (m : Mode) : Interface where
  View := Unit
  State _ := Hidden
  Command _ := Unit
  Response _ := Bool
  next _ := ()
  Terminal := Unit
  row s _ := row m s
  total s _ := ⟨.inl ⟨false, (.body, s.2)⟩, rfl⟩

instance (m : Mode) {v : (table m).View} (a : (table m).Command v) :
    DecidableEq ((table m).Response a) := inferInstanceAs (DecidableEq Bool)

def fee : Mode → Hidden → Output → Nat
  | .costs, s, .inl ⟨true, _⟩ => if s.1 = .start ∨ s.2 = true then 3 else 0
  | _, _, _ => 0

def price (m : Mode) : Pricing (table m) where
  priced s _ o k := row m s o ∧ k = fee m s o
  project _ _ _ := ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩

def point {I : Interface} {v : I.View} (s : I.State v) (k : Nat) : History I v :=
  fun t j => t = s ∧ j = k

private theorem possible_point {I : Interface} {v : I.View} {d : Nat} (s : I.State v)
    (k : Nat) (c : Client I d v) (e : Ending I.Terminal) :
    Possible (point s k) c e ↔ c.Ends s e := by
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl⟩, h⟩
    exact h
  · exact fun h => ⟨s, k, ⟨rfl, rfl⟩, h⟩

def start (m : Mode) (side : Bool) (k : Nat := 0) : History (table m) () :=
  point (.start, side) k

private theorem advance_start (m : Mode) (side reply : Bool) (k : Nat) (t : Hidden) (n : Nat) :
    advance (price m) (start m side k) () reply t n ↔
      t = (.body, side) ∧ n = k + fee m (.start, side) (.inl ⟨reply, (.body, side)⟩) := by
  constructor
  · rintro ⟨_, _, _, ⟨rfl, rfl⟩, ⟨h, rfl⟩, rfl⟩
    obtain rfl : t = (.body, side) := h
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, _, _, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩

/-- Both replies are always possible from each state. Hidden side, terminal
options, and row fees do not change which Boolean verdicts a client can reach. -/
private theorem verdict_replay (m : Mode) {d : Nat} {v : (table m).View}
    (c : Client (table m) d v) (t : Bool) (s u : Hidden) :
    c.Ends s (.verdict t) → c.Ends u (.verdict t) := by
  induction c generalizing s u with
  | halt verdict => exact id
  | act a branch ih =>
    rintro (⟨_, _, eq⟩ | ⟨r, next, _, h⟩)
    · exact nomatch eq
    · exact Or.inr ⟨r, (.body, u.2), rfl, ih r next (.body, u.2) h⟩

private theorem free_runs {d : Nat} {v : (table .reasons).View}
    (c : Client (table .reasons) d v) (s : Hidden) (e : Ending Unit) (k : Nat)
    (run : Runs (price .reasons) c s e k) : k = 0 := by
  induction c generalizing k s with
  | halt _ => exact run.2
  | act a branch ih =>
    rcases run with ⟨_, ⟨_, h⟩, _⟩ | ⟨r, next, inc, rest, ⟨_, h⟩, tail, rfl⟩
    · exact h
    · have hinc : inc = 0 := h
      rw [hinc, ih r next rest tail]

private theorem free_safe (b : Nat) {d : Nat} {v : (table .reasons).View}
    (s : Hidden) (c : Client (table .reasons) d v) :
    Safe (price .reasons) c (point s 0) b := by
  rintro _ _ ⟨rfl, rfl⟩ e k run
  rw [free_runs c _ e k run]
  exact Nat.zero_le _

private theorem start_reason_ends {d : Nat} {v : (table .reasons).View}
    (c : Client (table .reasons) d v) (z : Unit) :
    c.Ends (.start, true) (.source z) ↔ c.Ends (.start, false) (.source z) := by
  cases c with
  | halt _ => rfl
  | act a branch =>
    exact ⟨fun _ => Or.inl ⟨z, ⟨rfl, Or.inl rfl⟩, rfl⟩,
      fun _ => Or.inl ⟨z, ⟨rfl, Or.inl rfl⟩, rfl⟩⟩

theorem reason_roots_equivalent (b : Nat) :
    Contextual (price .reasons) b (start .reasons true) (start .reasons false) := by
  intro d c
  refine ⟨fun e => ?_, ⟨fun _ => free_safe b _ c, fun _ => free_safe b _ c⟩⟩
  unfold start
  rw [possible_point, possible_point]
  cases e with
  | verdict t => exact ⟨verdict_replay .reasons c t _ _, verdict_replay .reasons c t _ _⟩
  | source z => exact start_reason_ends c z

theorem raw_reasons_differ :
    LocalReason (advance (price .reasons) (start .reasons true) () false) () () ∧
    ¬ LocalReason (advance (price .reasons) (start .reasons false) () false) () () := by
  constructor
  · exact ⟨(.body, true), 0, (advance_start ..).2 ⟨rfl, rfl⟩, ⟨rfl, Or.inr rfl⟩⟩
  · rintro ⟨s, n, h, row⟩
    obtain ⟨rfl, _⟩ := (advance_start ..).1 h
    rcases row.2 with eq | eq <;> cases eq

private theorem costs_no_terminal {d : Nat} {v : (table .costs).View}
    (c : Client (table .costs) d v) (s : Hidden) (z : Unit) : ¬ c.Ends s (.source z) := by
  induction c generalizing s with
  | halt _ => intro h; cases h
  | act a branch ih =>
    rintro (⟨_, row, _⟩ | ⟨r, next, _, h⟩)
    · exact nomatch row.1
    · exact ih r next h

private theorem start_overspend {d : Nat} {v : (table .costs).View} (side : Bool)
    (a : (table .costs).Command v) (branch : (r : (table .costs).Response a) →
      Client (table .costs) d ()) :
    ¬ Safe (price .costs) (.act a branch) (start .costs side) 1 := by
  intro safe
  have child := ((safe_act_iff ..).1 safe).2 true
  have reached : advance (price .costs) (start .costs side) a true (.body, side) 3 :=
    (advance_start ..).2 ⟨rfl, by simp [fee]⟩
  have le := reached_spend_le _ _ child reached
  exact (by decide : ¬ 3 ≤ 1) le

private theorem cost_roots_safe {d : Nat} {v : (table .costs).View}
    (c : Client (table .costs) d v) :
    Safe (price .costs) c (start .costs true) 1 ↔ Safe (price .costs) c (start .costs false) 1 := by
  cases c with
  | halt t =>
    constructor <;> intro _ <;> rintro _ _ ⟨rfl, rfl⟩ _ _ ⟨_, rfl⟩ <;> decide
  | act a branch => exact iff_of_false (start_overspend true a branch) (start_overspend false a branch)

theorem cost_roots_equivalent :
    Contextual (price .costs) 1 (start .costs true) (start .costs false) := by
  intro d c
  refine ⟨fun e => ?_, ?_⟩
  · unfold start
    rw [possible_point, possible_point]
    cases e with
    | verdict t => exact ⟨verdict_replay .costs c t _ _, verdict_replay .costs c t _ _⟩
    | source z => exact iff_of_false (costs_no_terminal c _ z) (costs_no_terminal c _ z)
  · exact cost_roots_safe c

theorem raw_costs_differ :
    ¬ WithinAfter (price .costs) 1 (root (advance (price .costs) (start .costs true) () false)) () ∧
    WithinAfter (price .costs) 1 (root (advance (price .costs) (start .costs false) () false)) () := by
  constructor
  · intro within
    have reached := (advance_start .costs true false 0 (.body, true) 0).2 ⟨rfl, rfl⟩
    have second : advance (price .costs) (advance (price .costs) (start .costs true) () false)
        () true (.body, true) 3 := ⟨_, 0, 3, reached, ⟨rfl, rfl⟩, rfl⟩
    exact (by decide : ¬ 3 ≤ 1) (within.2.2 true _ _ second)
  · refine ⟨True.intro, ?_, ?_⟩
    · rintro _ _ _ _ _ ⟨row, _⟩
      exact nomatch row.1
    · rintro r t n ⟨s, k, inc, reached, ⟨row, rfl⟩, rfl⟩
      obtain ⟨rfl, rfl⟩ := (advance_start ..).1 reached
      cases r <;> simp [fee]

/-- A free self-loop exists on each hidden side in both fixtures. -/
theorem zero_cost_self_loop (m : Mode) (side : Bool) :
    (price m).priced (v := ()) (.body, side) () (.inl ⟨false, (.body, side)⟩) 0 := by
  cases m <;> exact ⟨rfl, rfl⟩

/-- Immediate halt distinguishes a reachable zero-spend state from the empty
history even though both histories fit the zero cap. -/
theorem empty_history_separated_by_verdict :
    let H := start .reasons true
    let E : History (table .reasons) () := fun _ _ => False
    (Query.live.Holds (price .reasons) 0 (root H) ∧
      ¬ Query.live.Holds (price .reasons) 0 (root E)) ∧
    (Query.within.Holds (price .reasons) 0 (root H) ∧
      Query.within.Holds (price .reasons) 0 (root E)) := by
  exact ⟨⟨⟨_, 0, rfl, rfl⟩, fun ⟨_, _, h⟩ => h⟩,
    ⟨⟨True.intro, fun _ _ ⟨_, eq⟩ => eq ▸ Nat.le_refl _⟩,
      ⟨True.intro, fun _ _ h => h.elim⟩⟩⟩

/-- Ordinary ending support ignores the prefix charge. A root halt detects a
previous spend that crossed the threshold even if every later row is free. -/
theorem nonzero_prefix_separated_by_halt :
    (∀ (d : Nat) (c : Client (table .reasons) d ()) e,
      Possible (start .reasons true 2) c e ↔ Possible (start .reasons true 3) c e) ∧
    Query.within.Holds (price .reasons) 2 (root (start .reasons true 2)) ∧
    ¬ Query.within.Holds (price .reasons) 2 (root (start .reasons true 3)) := by
  refine ⟨fun _ c e => (possible_point _ _ c e).trans (possible_point _ _ c e).symm,
    ⟨True.intro, fun _ _ ⟨_, eq⟩ => eq ▸ Nat.le_refl _⟩, ?_⟩
  intro h
  exact (by decide : ¬ 3 ≤ 2) (h.2 _ 3 ⟨rfl, rfl⟩)

def terminalOnly : Interface where
  View := Unit
  State _ := Bool
  Command _ := Unit
  Response _ := Empty
  next r := nomatch r
  Terminal := Bool
  row s _ o := match o with
    | .inl x => nomatch x.1
    | .inr z => z = s
  total s _ := ⟨.inr s, rfl⟩

instance {v : terminalOnly.View} (a : terminalOnly.Command v) :
    DecidableEq (terminalOnly.Response a) := inferInstanceAs (DecidableEq Empty)

def terminalPrice : Pricing terminalOnly where
  priced s a o k := terminalOnly.row s a o ∧ k = 2
  project _ _ _ := ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩

def terminalRoot (s : Bool) (k : Nat) : Residual terminalOnly () := root (point s k)

/-- The two histories have the same state and ending support. Issuing a terminal-only
command separates spends 2+2 and 3+2 at threshold four. -/
theorem terminal_fee_without_reply :
    (Query.within.Holds terminalPrice 4 (terminalRoot true 2) ∧
      Query.within.Holds terminalPrice 4 (terminalRoot true 3)) ∧
    (Query.withinAfter ()).Holds terminalPrice 4 (terminalRoot true 2) ∧
    ¬ (Query.withinAfter ()).Holds terminalPrice 4 (terminalRoot true 3) := by
  refine ⟨⟨⟨True.intro, fun _ _ ⟨_, h⟩ => h ▸ (by decide : 2 ≤ 4)⟩,
      ⟨True.intro, fun _ _ ⟨_, h⟩ => h ▸ (by decide : 3 ≤ 4)⟩⟩, ?_, ?_⟩
  · refine ⟨True.intro, ?_, fun r => nomatch r⟩
    rintro _ _ ⟨_, rfl⟩ _ _ ⟨_, rfl⟩
    decide
  · intro fits
    exact (by decide : ¬ 3 + 2 ≤ 4) (fits.2.1 true 3 ⟨rfl, rfl⟩ true 2 ⟨rfl, rfl⟩)

/-- A saturated cap observation still leaves terminal reasons observable. -/
theorem saturated_cap_keeps_reasons :
    (¬ Query.within.Holds terminalPrice 4 (terminalRoot true 5) ∧
      ¬ Query.within.Holds terminalPrice 4 (terminalRoot false 5)) ∧
    (Query.sourceAt () true).Holds terminalPrice 4 (terminalRoot true 5) ∧
    ¬ (Query.sourceAt () true).Holds terminalPrice 4 (terminalRoot false 5) := by
  refine ⟨⟨fun h => (by decide : ¬ 5 ≤ 4) (h.2 _ 5 ⟨rfl, rfl⟩),
      fun h => (by decide : ¬ 5 ≤ 4) (h.2 _ 5 ⟨rfl, rfl⟩)⟩,
    Or.inr ⟨true, 5, ⟨rfl, rfl⟩, rfl⟩, ?_⟩
  rintro (h | ⟨_, _, ⟨rfl, _⟩, h⟩)
  · exact h
  · exact nomatch h

/-- Run the generated last-command spine against both histories, including its
empty family of fallback children. -/
theorem terminal_fee_spine_separates :
    let q : Query terminalOnly () := .withinAfter ()
    Observes terminalPrice 4 (terminalRoot true 2) (q.spine.toClient false) .cap ∧
    ¬ Observes terminalPrice 4 (terminalRoot true 3) (q.spine.toClient false) .cap :=
  Query.separates terminalPrice 4 (.withinAfter ()) _ _
    terminal_fee_without_reply.2.1 terminal_fee_without_reply.2.2

private def group : Interface where
  View := Unit
  State _ := Bool
  Command _ := Unit
  Response _ := Empty
  next reply := nomatch reply
  Terminal := Bool
  row s _
    | .inr reason => s = true → reason = true
    | .inl ⟨reply, _⟩ => nomatch reply
  total _ _ := ⟨.inr true, fun _ => rfl⟩

private def groupPrice : Pricing group := uniform fun _ => 0

private def groupProbe : Client group 1 () := .act () fun reply => nomatch reply

private theorem group_ends {d : Nat} {v : group.View} (c : Client group d v) (s : Bool) (e : Ending Bool)
    (ends : c.Ends s e) : c.Ends false e := by
  cases c with
  | halt _ => exact ends
  | act _ _ =>
    rcases ends with ⟨reason, _, ending⟩ | ⟨reply, _⟩
    · exact Or.inl ⟨reason, fun impossible => Bool.noConfusion impossible, ending⟩
    · exact reply.elim

private theorem group_safe {d : Nat} {v : group.View} (c : Client group d v) (H : Bool → Prop) (b : Nat) :
    Safe groupPrice c (initial H) b := by
  apply (safe_initial_iff ..).2
  intro s _ e k run
  cases c with
  | halt _ =>
    obtain ⟨_, rfl⟩ := run
    exact Nat.zero_le _
  | act _ _ =>
    rcases run with ⟨_, ⟨_, rfl⟩, _⟩ | ⟨reply, _⟩
    · exact Nat.zero_le _
    · exact reply.elim

/-- Pooling the negative starts preserves every ending and cap but can hide
an input with no rejecting run. -/
theorem pooled_endings_hide_a_negative :
    (∀ b, Contextual groupPrice (v := ()) b (initial (· = false)) (initial fun _ => True)) ∧
    AffineProbeBudget.Signed id groupProbe (fun _ => False) (· = false) ∧
    ¬ AffineProbeBudget.Signed id groupProbe (fun _ => False) (fun _ => True) := by
  refine ⟨?_, ?_, ?_⟩
  · intro b d c
    refine ⟨fun e => ⟨?_, ?_⟩, ⟨fun _ => group_safe c _ b, fun _ => group_safe c _ b⟩⟩
    · rintro ⟨s, past, ⟨_, atStart⟩, ends⟩
      exact ⟨s, past, ⟨trivial, atStart⟩, ends⟩
    · rintro ⟨s, _, _, ends⟩
      exact ⟨false, 0, ⟨rfl, rfl⟩, group_ends c s e ends⟩
  · refine ⟨fun _ impossible => impossible.elim, ?_⟩
    rintro s rfl
    exact ⟨.source false, Or.inl ⟨false, fun impossible => Bool.noConfusion impossible, rfl⟩,
      Bool.noConfusion⟩
  · intro signed
    obtain ⟨e, ends, rejected⟩ := signed.2 true trivial
    rcases ends with ⟨reason, allowed, rfl⟩ | ⟨reply, _⟩
    · exact rejected (allowed rfl)
    · exact reply.elim

end Minerva.Transition.FixedCapHistoryExamples
/-- info: 'Minerva.Transition.FixedCapHistoryExamples.reason_roots_equivalent' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapHistoryExamples.reason_roots_equivalent

/-- info: 'Minerva.Transition.FixedCapHistoryExamples.raw_reasons_differ' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapHistoryExamples.raw_reasons_differ

/-- info: 'Minerva.Transition.FixedCapHistoryExamples.cost_roots_equivalent' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapHistoryExamples.cost_roots_equivalent

/-- info: 'Minerva.Transition.FixedCapHistoryExamples.raw_costs_differ' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapHistoryExamples.raw_costs_differ

/-- info: 'Minerva.Transition.FixedCapHistoryExamples.zero_cost_self_loop' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapHistoryExamples.zero_cost_self_loop

/-- info: 'Minerva.Transition.FixedCapHistoryExamples.empty_history_separated_by_verdict' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapHistoryExamples.empty_history_separated_by_verdict

/-- info: 'Minerva.Transition.FixedCapHistoryExamples.nonzero_prefix_separated_by_halt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapHistoryExamples.nonzero_prefix_separated_by_halt

/-- info: 'Minerva.Transition.FixedCapHistoryExamples.terminal_fee_without_reply' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapHistoryExamples.terminal_fee_without_reply

/-- info: 'Minerva.Transition.FixedCapHistoryExamples.saturated_cap_keeps_reasons' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapHistoryExamples.saturated_cap_keeps_reasons

/-- info: 'Minerva.Transition.FixedCapHistoryExamples.terminal_fee_spine_separates' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapHistoryExamples.terminal_fee_spine_separates

/-- info: 'Minerva.Transition.FixedCapHistoryExamples.pooled_endings_hide_a_negative' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapHistoryExamples.pooled_endings_hide_a_negative
