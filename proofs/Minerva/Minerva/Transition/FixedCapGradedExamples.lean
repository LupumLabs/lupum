import Minerva.Transition.FixedCapGraded
import Minerva.Transition.FixedCapNormalExamples

set_option autoImplicit false

namespace Minerva.Transition.FixedCapGradedExamples

open TypedExitTesting PairedRowSpend FixedCapHistory FixedCapNormal FixedCapJoin
open FixedCapHistoryExamples FixedCapGraded
open FixedCapCover (Horizon Family Ref Local)

private theorem bit_of_eval {I : Interface} {p : Pricing I} {v : I.View} {b : Nat}
    {x y : Node I b v} {q : Query I v} (h : Eval p x q ↔ Eval p y q) :
    Bit p x q ↔ Bit p y q := by
  cases hc : q.channel <;> simp only [Bit, hc, propext h]

/-- This actual unit-reply loop costs one on every delivery. -/
abbrev tick : Interface where
  View := Unit
  State _ := Unit
  Command _ := Unit
  Response _ := Unit
  next _ := ()
  Terminal := Empty
  row _ _ o := match o with
    | .inl _ => True
    | .inr z => nomatch z
  total _ _ := ⟨.inl ⟨(), ()⟩, trivial⟩

abbrev tickPrice : Pricing tick where
  priced s a o n := tick.row s a o ∧ n = 1
  project _ _ _ := ⟨fun h => ⟨1, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩

def tickRoot (k : Nat) : Residual tick () := root (point () k)
noncomputable def spend (k : Nat) : Node tick 4 () := normalize 4 (tickRoot k)

private theorem after (k : Nat) : WithinAfter tickPrice 4 (tickRoot k) () ↔ k + 1 ≤ 4 := by
  rw [withinAfter_iff_rows]
  constructor
  · exact fun h => h.2 () k ⟨rfl, rfl⟩ (.inl ⟨(), ()⟩) 1 ⟨trivial, rfl⟩
  · intro le
    refine ⟨trivial, ?_⟩
    rintro _ _ ⟨_, rfl⟩ _ _ ⟨_, rfl⟩
    exact le

private theorem take_tick {k : Nat} (safe : k + 1 ≤ 4) :
    next tickPrice (spend k) () () = spend (k + 1) := by
  unfold spend
  rw [← normalize_step]
  congr 1
  unfold step tickRoot root
  congr 1
  · funext s n
    apply propext
    constructor
    · rintro ⟨_, _, _, ⟨_, rfl⟩, ⟨_, rfl⟩, rfl⟩
      exact ⟨Subsingleton.elim _ _, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨(), k, 1, ⟨rfl, rfl⟩, ⟨trivial, rfl⟩, rfl⟩
  · funext z
    exact nomatch z
  · exact propext (iff_true_intro ((after k).2 safe))

private theorem zero_eq {v : tick.View} {k m : Nat} (hk : k ≤ 4) (hm : m ≤ 4)
    (q : Query tick v) (zero : q.depth ≤ 0) :
    Eval (v := v) tickPrice (spend k) q ↔ Eval (v := v) tickPrice (spend m) q := by
  unfold spend
  rw [← eval_normalize, ← eval_normalize]
  cases q with
  | live => exact ⟨fun _ => ⟨(), m, rfl, rfl⟩, fun _ => ⟨(), k, rfl, rfl⟩⟩
  | seen z | sourceAt _ z => exact nomatch z
  | within =>
    exact ⟨fun _ => ⟨trivial, fun _ _ ⟨_, rfl⟩ => hm⟩,
      fun _ => ⟨trivial, fun _ _ ⟨_, rfl⟩ => hk⟩⟩
  | withinAfter _ | follow _ _ _ => exact False.elim (Nat.not_succ_le_zero _ zero)

private theorem entry_outputs {v : tick.View} (q : Query tick v) (localQ : Local q) :
    Bit (v := v) tickPrice (spend 2) q ↔ Bit (v := v) tickPrice (spend 3) q := by
  apply bit_of_eval
  cases q with
  | live | within => exact zero_eq (by decide) (by decide) _ (Nat.le_refl 0)
  | seen z | sourceAt _ z => exact nomatch z
  | follow _ _ _ => exact False.elim localQ
  | withinAfter a =>
    obtain rfl : a = () := Subsingleton.elim _ _
    unfold spend
    rw [← eval_normalize, ← eval_normalize]
    exact ⟨fun _ => (after 3).2 (by decide), fun _ => (after 2).2 (by decide)⟩

noncomputable def badFamily : Family tick 4 where
  count := 2
  view _ := ()
  pair i := if i.val = 0 then (spend 2, spend 3) else (spend 3, spend 4)
  horizon i := if i.val = 0 then .bounded 2 else .bounded 0

def entry : Ref badFamily () := ⟨(0 : Fin 2), rfl⟩
def child : Ref badFamily () := ⟨(1 : Fin 2), rfl⟩

/-- Every local probe is checked at its true depth. A flawed derivative rule
spends an extra unit, certifying only zero at the parent whose horizon is two. -/
theorem insufficient_derivative_grade :
    (∀ {v : tick.View} (ref : Ref badFamily v) (q : Query tick v),
      Local q → ref.horizon.Allows q.depth → (Bit tickPrice ref.pair.1 q ↔ Bit tickPrice ref.pair.2 q)) ∧
    (∀ {v : tick.View} (ref : Ref badFamily v) (a : tick.Command v) (r : tick.Response a),
      ref.horizon.Allows 1 → Nonempty (Trace badFamily (.bounded 0)
        (next tickPrice ref.pair.1 a r) (next tickPrice ref.pair.2 a r))) ∧
    (¬ Horizon.Enough entry.horizon.afterCommand child.horizon) ∧
    (∃ q : Query tick (), entry.horizon.Allows q.depth ∧ q.depth = 2 ∧
      Eval tickPrice entry.pair.1 q ∧ ¬ Eval tickPrice entry.pair.2 q) ∧
    ¬ Nonempty (Certificate tickPrice badFamily) := by
  have sep : Eval tickPrice (spend 2) (.follow () () (.withinAfter ())) ∧
      ¬ Eval tickPrice (spend 3) (.follow () () (.withinAfter ())) := by
    rw [eval_follow, eval_follow, take_tick (k := 2) (by decide), take_tick (k := 3) (by decide)]
    unfold spend
    rw [← eval_normalize, ← eval_normalize]
    exact ⟨(after 3).2 (by decide), fun h => (by decide : ¬ 4 + 1 ≤ 4) ((after 4).1 h)⟩
  refine ⟨?_, ?_, ?_, ⟨.follow () () (.withinAfter ()), by exact Nat.le_refl 2, rfl, sep⟩, ?_⟩
  · intro v ref q localQ ok
    obtain rfl : () = v := ref.sameView
    by_cases first : ref.index.val = 0
    · simpa only [Ref.pair, badFamily, if_pos first] using entry_outputs q localQ
    · have zero : q.depth ≤ 0 := by simpa only [Ref.horizon, badFamily, if_neg first, Horizon.Allows] using ok
      simpa only [Ref.pair, badFamily, if_neg first] using
        bit_of_eval (zero_eq (k := 3) (m := 4) (by decide) (by decide) q zero)
  · intro v ref a r issue
    obtain rfl : () = v := ref.sameView
    obtain rfl : a = () := Subsingleton.elim _ _
    obtain rfl : r = () := Subsingleton.elim _ _
    by_cases first : ref.index.val = 0
    · simp only [Ref.pair, badFamily, if_pos first]
      rw [take_tick (k := 2) (by decide), take_tick (k := 3) (by decide)]
      exact ⟨.single (.use child (fun h => h))⟩
    · simp [Ref.horizon, badFamily, first, Horizon.Allows] at issue
  · intro enough
    exact (by decide : ¬ 1 ≤ 0) (enough (depth := 1) (Nat.le_refl 1))
  · rintro ⟨cert⟩
    have eq := cert.agree (.single (.use entry (fun h => h)) : Trace badFamily (.bounded 2) _ _)
      (.follow () () (.withinAfter ())) (Nat.le_refl 2)
    exact sep.2 (eq.1 sep.1)

noncomputable def terminalFamily (d : Nat) : Family terminalOnly 4 where
  count := 1
  view _ := ()
  pair _ := (normalize 4 (terminalRoot true 2), normalize 4 (terminalRoot true 3))
  horizon _ := .bounded d

def terminalRef (d : Nat) : Ref (terminalFamily d) () := ⟨(0 : Fin 1), rfl⟩

private noncomputable def terminalZero : Certificate terminalPrice (terminalFamily 0) where
  outputs := by
    intro v ref q _ ok
    obtain rfl : () = v := ref.sameView
    have raw := FixedCapNormalExamples.final_action_attains_bound.2.1 q (Nat.eq_zero_of_le_zero ok)
    apply bit_of_eval
    exact (eval_normalize ..).symm.trans (raw.trans (eval_normalize ..))
  derivatives := fun _ _ r => nomatch r

/-- A terminal-only command is an available local probe of depth one. Checking
it at depth zero would reject a valid certificate. Omitting it at depth one
would accept a false claim because every reply obligation is vacuous. -/
theorem terminal_probe_grade :
    let q : Query terminalOnly () := .withinAfter ()
    Nonempty (Certificate terminalPrice (terminalFamily 0)) ∧
    (∀ (a : terminalOnly.Command ()) (_ : terminalOnly.Response a), False) ∧
    Local q ∧ q.depth = 1 ∧ ¬ (terminalRef 0).horizon.Allows q.depth ∧
    Eval terminalPrice (terminalRef 0).pair.1 q ∧ ¬ Eval terminalPrice (terminalRef 0).pair.2 q ∧
    ¬ Nonempty (Certificate terminalPrice (terminalFamily 1)) := by
  dsimp only
  let q : Query terminalOnly () := .withinAfter ()
  have yes : Eval terminalPrice (terminalRef 0).pair.1 q :=
    (eval_normalize ..).1 terminal_fee_without_reply.2.1
  have no : ¬ Eval terminalPrice (terminalRef 0).pair.2 q :=
    fun h => terminal_fee_without_reply.2.2 ((eval_normalize ..).2 h)
  refine ⟨⟨terminalZero⟩, (fun _ r => nomatch r), trivial, rfl, Nat.not_succ_le_zero _, yes, no, ?_⟩
  rintro ⟨cert⟩
  have eq := cert.agree (.single (.use (terminalRef 1) (fun h => h)) :
    Trace (terminalFamily 1) (.bounded 1) _ _) q (Nat.le_refl 1)
  exact no (eq.1 yes)

open FixedCapCutoff (pair Reachable reachable_invariant)

private def emptyNode := bottom terminalOnly 4 ()
private def flagged : Node terminalOnly 4 () := (fun _ => true, .inr fun _ => none)

/-- The unreachable harder pair has a concrete local hit. Every actual query
agrees at the goal pair and its sole reachable state is itself. A cover only
transfers a hit from the goal to the harder pair. -/
theorem auxiliary_hit_is_not_a_separator :
    FixedCapCover.Covers (emptyNode, emptyNode) (flagged, emptyNode) ∧
    FixedCapCover.Differs terminalPrice (flagged, emptyNode) (.seen true) ∧
    (∀ q : Query terminalOnly (), ¬ FixedCapCover.Differs terminalPrice (emptyNode, emptyNode) q) ∧
    (∀ x : Reachable terminalPrice (pair emptyNode emptyNode), x.val ≠ pair flagged emptyNode) := by
  refine ⟨⟨bottom_le _, nodeLE_refl _⟩, ⟨rfl, fun h => Bool.noConfusion h⟩, ?_, ?_⟩
  · intro q
    unfold FixedCapCover.Differs Witness
    cases q.channel with
    | cap => exact fun h => h.1 h.2
    | verdictTrue | source => exact fun h => h.2 h.1
  · intro x contra
    have actual := reachable_invariant terminalPrice (pair emptyNode emptyNode)
      (fun n => n = pair emptyNode emptyNode) rfl (fun _ _ _ ⟨_, r, _⟩ => nomatch r) x
    have eq := congrArg (fun n : FixedCapCutoff.StatePair terminalOnly 4 => n.2.1.1 true)
      (actual.symm.trans contra)
    exact Bool.noConfusion eq

/-- Each delivery may keep its hidden state or move to the common extra state.
All deliveries are free. -/
abbrev branch : Interface where
  View := Unit
  State _ := Option Bool
  Command _ := Unit
  Response _ := Unit
  next _ := ()
  Terminal := Empty
  row s _ o := match o with
    | .inl ⟨_, t⟩ => t = s ∨ t = none
    | .inr z => nomatch z
  total s _ := ⟨.inl ⟨(), s⟩, Or.inl rfl⟩

abbrev free : Pricing branch where
  priced s a o fee := branch.row s a o ∧ fee = 0
  project _ _ _ := ⟨fun h => ⟨0, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩

def startAt (s : Option Bool) : Residual branch () := root (point s 0)
noncomputable def stateNode (s : Option Bool) : Node branch 0 () := normalize 0 (startAt s)

private theorem free_after (s : Option Bool) : WithinAfter free 0 (startAt s) () := by
  apply (withinAfter_iff_rows ..).2
  refine ⟨trivial, ?_⟩
  rintro _ _ ⟨_, rfl⟩ _ _ ⟨_, rfl⟩
  decide

private theorem adds_common (s : Option Bool) :
    next free (stateNode s) () () = join (stateNode s) (stateNode none) := by
  unfold stateNode
  rw [← normalize_step, ← normalize_merge]
  congr 1
  unfold step merge startAt root
  congr 1
  · funext t n
    apply propext
    constructor
    · rintro ⟨_, _, _, ⟨rfl, rfl⟩, ⟨row, rfl⟩, rfl⟩
      exact row.elim (fun h => .inl ⟨h, rfl⟩) (fun h => .inr ⟨h, rfl⟩)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨_, 0, 0, ⟨rfl, rfl⟩, ⟨.inl rfl, rfl⟩, rfl⟩
      · exact ⟨s, 0, 0, ⟨rfl, rfl⟩, ⟨.inr rfl, rfl⟩, rfl⟩
  · funext z
    exact nomatch z
  · exact propext ⟨fun _ => ⟨trivial, trivial⟩, fun _ => free_after s⟩

private theorem branchLocal {v : branch.View} (q : Query branch v) (hq : Local q) :
    Bit (v := v) free (stateNode (some false)) q ↔ Bit (v := v) free (stateNode (some true)) q := by
  apply bit_of_eval
  unfold stateNode
  rw [← eval_normalize, ← eval_normalize]
  cases q with
  | live => exact ⟨fun _ => ⟨_, _, rfl, rfl⟩, fun _ => ⟨_, _, rfl, rfl⟩⟩
  | seen z | sourceAt _ z => exact nomatch z
  | within =>
    have fits (s : Option Bool) : (Query.within (v := ())).Holds free 0 (startAt s) := by
      refine ⟨trivial, ?_⟩
      rintro _ _ ⟨_, rfl⟩
      decide
    exact ⟨fun _ => fits _, fun _ => fits _⟩
  | withinAfter a => cases a; exact ⟨fun _ => free_after _, fun _ => free_after _⟩
  | follow _ _ _ => exact False.elim hq

noncomputable def cycleFamily : Family branch 0 where
  count := 1
  view _ := ()
  pair _ := (stateNode (some false), stateNode (some true))
  horizon _ := .unbounded

def cycleRef : Ref cycleFamily () := ⟨(0 : Fin 1), rfl⟩

noncomputable def cycleCertificate : Certificate free cycleFamily where
  outputs := by
    intro v ref q hq _
    obtain rfl : () = v := ref.sameView
    exact branchLocal q hq
  derivatives := by
    intro v ref a r _
    obtain rfl : () = v := ref.sameView
    cases a
    cases r
    change Trace cycleFamily .unbounded (next free (stateNode (some false)) () ())
      (next free (stateNode (some true)) () ())
    rw [adds_common, adds_common]
    exact .single (.under (.use cycleRef (fun ok => ok)) (stateNode none))

/-- A one-generator unbounded certificate calls itself underneath a nonempty
join context. Its endpoints differ even in concrete support. -/
theorem nontrivial_join_cycle :
    Nonempty (Certificate free cycleFamily) ∧
    stateNode (some false) ≠ stateNode (some true) ∧
    stateNode none ≠ bottom branch 0 () ∧
    (∀ side, next free (stateNode (some side)) () () = join (stateNode (some side)) (stateNode none)) ∧
    (∀ side other, next free (stateNode (some side)) () () ≠ stateNode (some other)) ∧
    Contextual (v := ()) free 0 (point (some false) 0) (point (some true) 0) := by
  refine ⟨⟨cycleCertificate⟩, ?_, ?_, fun side => adds_common (some side), ?_, ?_⟩
  · intro eq
    have sub := (normalize_eq_iff ..).1 eq |>.1
    obtain ⟨_, contra, _⟩ := sub.support (some false) ⟨0, rfl, rfl⟩
    cases contra
  · intro eq
    have hit : Eval free (stateNode none) (Query.live (I := branch) (v := ())) :=
      (eval_normalize (startAt none) (.live (I := branch) (v := ()))).1 ⟨none, 0, rfl, rfl⟩
    rw [eq] at hit
    have impossible := (eval_bottom ..).1 hit
    cases impossible
  · intro side other eq
    rw [adds_common] at eq
    have le := le_join_right (stateNode (some side)) (stateNode none)
    rw [eq] at le
    have actual := ((normalize_same (b := 0) (startAt none)).1.trans le).trans
      (normalize_same (b := 0) (startAt (some other))).2
    obtain ⟨_, impossible, _⟩ := actual.support none ⟨0, rfl, rfl⟩
    cases impossible
  · exact cycleCertificate.contextual (.single (.use cycleRef (fun ok => ok)))

end Minerva.Transition.FixedCapGradedExamples

/-- info: 'Minerva.Transition.FixedCapGradedExamples.tick' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapGradedExamples.tick

/-- info: 'Minerva.Transition.FixedCapGradedExamples.tickPrice' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapGradedExamples.tickPrice

/-- info: 'Minerva.Transition.FixedCapGradedExamples.tickRoot' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapGradedExamples.tickRoot

/-- info: 'Minerva.Transition.FixedCapGradedExamples.spend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapGradedExamples.spend

/-- info: 'Minerva.Transition.FixedCapGradedExamples.badFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapGradedExamples.badFamily

/-- info: 'Minerva.Transition.FixedCapGradedExamples.entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapGradedExamples.entry

/-- info: 'Minerva.Transition.FixedCapGradedExamples.child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapGradedExamples.child

/-- info: 'Minerva.Transition.FixedCapGradedExamples.insufficient_derivative_grade' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapGradedExamples.insufficient_derivative_grade

/-- info: 'Minerva.Transition.FixedCapGradedExamples.terminalFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapGradedExamples.terminalFamily

/-- info: 'Minerva.Transition.FixedCapGradedExamples.terminalRef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapGradedExamples.terminalRef

/-- info: 'Minerva.Transition.FixedCapGradedExamples.terminal_probe_grade' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapGradedExamples.terminal_probe_grade

/-- info: 'Minerva.Transition.FixedCapGradedExamples.auxiliary_hit_is_not_a_separator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapGradedExamples.auxiliary_hit_is_not_a_separator

/-- info: 'Minerva.Transition.FixedCapGradedExamples.branch' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapGradedExamples.branch

/-- info: 'Minerva.Transition.FixedCapGradedExamples.free' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapGradedExamples.free

/-- info: 'Minerva.Transition.FixedCapGradedExamples.startAt' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapGradedExamples.startAt

/-- info: 'Minerva.Transition.FixedCapGradedExamples.stateNode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapGradedExamples.stateNode

/-- info: 'Minerva.Transition.FixedCapGradedExamples.cycleFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapGradedExamples.cycleFamily

/-- info: 'Minerva.Transition.FixedCapGradedExamples.cycleRef' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapGradedExamples.cycleRef

/-- info: 'Minerva.Transition.FixedCapGradedExamples.cycleCertificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapGradedExamples.cycleCertificate

/-- info: 'Minerva.Transition.FixedCapGradedExamples.nontrivial_join_cycle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapGradedExamples.nontrivial_join_cycle
