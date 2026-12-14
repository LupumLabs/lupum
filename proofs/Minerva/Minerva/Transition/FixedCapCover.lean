import Minerva.Transition.FixedCapNormal

set_option autoImplicit false

/-!
# Directed covers at a fixed cap

A cover can link a derivative to a harder pair in the same public view.
The linked pair must allow the remaining query depth. Soundness descends
through the query, so the supplied links can contain cycles.
-/

namespace Minerva.Transition.FixedCapCover

open TypedExitTesting PairedRowSpend FixedCapHistory FixedCapNormal

universe i
variable {I : Interface.{i}} {b : Nat} {v : I.View} {p : Pricing I}

abbrev Pair (I : Interface.{i}) (b : Nat) (v : I.View) :=
  Node I b v × Node I b v

def Differs (p : Pricing I) (pair : Pair I b v) (q : Query I v) : Prop :=
  Witness p b (decode pair.1) (decode pair.2) q

/-- Increasing the left residual and decreasing the right preserve witnesses. -/
structure Covers (goal harder : Pair I b v) : Prop where
  left : Sub b (decode goal.1) (decode harder.1)
  right : Sub b (decode harder.2) (decode goal.2)

theorem Covers.transfer {goal harder : Pair I b v} (cover : Covers goal harder)
    (q : Query I v) (hit : Differs p goal q) : Differs p harder q :=
  witness_of_sub cover.left cover.right q hit

noncomputable def derivative (p : Pricing I) (pair : Pair I b v)
    (a : I.Command v) (r : I.Response a) : Pair I b (I.next r) :=
  (FixedCapNormal.next p pair.1 a r, FixedCapNormal.next p pair.2 a r)

theorem differs_follow (p : Pricing I) (pair : Pair I b v)
    (a : I.Command v) (r : I.Response a) (q : Query I (I.next r)) :
    Differs p pair (.follow a r q) ↔ Differs p (derivative p pair a r) q := by
  have l := eval_follow (p := p) pair.1 a r q
  have r' := eval_follow (p := p) pair.2 a r q
  unfold Differs Witness
  change (match q.channel with
    | .cap => ¬ Eval p pair.1 (.follow a r q) ∧ Eval p pair.2 (.follow a r q)
    | _ => Eval p pair.1 (.follow a r q) ∧ ¬ Eval p pair.2 (.follow a r q)) ↔
    (match q.channel with
    | .cap => ¬ Eval p (derivative p pair a r).1 q ∧ Eval p (derivative p pair a r).2 q
    | _ => Eval p (derivative p pair a r).1 q ∧ ¬ Eval p (derivative p pair a r).2 q)
  rw [l, r']
  rfl

inductive Horizon
  | bounded (commands : Nat)
  | unbounded

def Horizon.Allows : Horizon → Nat → Prop
  | .bounded n, d => d ≤ n
  | .unbounded, _ => True

def Horizon.afterCommand : Horizon → Horizon
  | .bounded n => .bounded (n - 1)
  | .unbounded => .unbounded

def Horizon.Enough (required supplied : Horizon) : Prop :=
  ∀ {depth : Nat}, required.Allows depth → supplied.Allows depth

theorem Horizon.allows_le {h : Horizon} {m n : Nat} (hm : m ≤ n)
    (allows : h.Allows n) : h.Allows m := by
  cases h
  · exact hm.trans allows
  · trivial

theorem Horizon.allows_suffix {h : Horizon} {d : Nat} (allows : h.Allows (d + 1)) :
    h.afterCommand.Allows d := by
  cases h
  · exact Nat.le_sub_of_add_le allows
  · trivial

def Local : {v : I.View} → Query I v → Prop
  | _, .follow .. => False
  | _, _ => True

/-- Entries are finite data even when a checked horizon is unbounded. -/
structure Family (I : Interface.{i}) (b : Nat) where
  count : Nat
  view : Fin count → I.View
  pair : (i : Fin count) → Pair I b (view i)
  horizon : Fin count → Horizon

/-- The view equality transports the indexed pair to the goal's view. -/
structure Ref (family : Family I b) (v : I.View) where
  index : Fin family.count
  sameView : family.view index = v

def Ref.pair {family : Family I b} (ref : Ref family v) : Pair I b v :=
  ref.sameView ▸ family.pair ref.index

def Ref.horizon {family : Family I b} (ref : Ref family v) : Horizon :=
  family.horizon ref.index

structure Link (family : Family I b) (goal : Pair I b v) (required : Horizon) where
  target : Ref family v
  covers : Covers goal target.pair
  enough : required.Enough target.horizon

/-- Local tests cost zero or one command. Derivatives are required whenever
the horizon permits issuing a command, including for unused declared replies. -/
structure Certificate (p : Pricing I) (family : Family I b) where
  checkLocal {w : I.View} (ref : Ref family w) (q : Query I w) :
    Local q → ref.horizon.Allows q.depth → ¬ Differs p ref.pair q
  next {w : I.View} (ref : Ref family w) (a : I.Command w) (r : I.Response a) :
    ref.horizon.Allows 1 → Link family (derivative p ref.pair a r) ref.horizon.afterCommand

theorem Certificate.noDifference {family : Family I b} (cert : Certificate p family)
    (q : Query I v) (ref : Ref family v) (allows : ref.horizon.Allows q.depth) :
    ¬ Differs p ref.pair q := by
  induction q with
  | follow a r q ih =>
    intro hit
    have canIssue := ref.horizon.allows_le (Nat.succ_le_succ (Nat.zero_le q.depth)) allows
    let link := cert.next ref a r canIssue
    have childHit := (differs_follow p ref.pair a r q).1 hit
    exact ih link.target (link.enough (Horizon.allows_suffix allows)) (link.covers.transfer q childHit)
  | _ =>
    exact cert.checkLocal ref _ trivial allows

theorem Certificate.noDifference_of_link {family : Family I b} (cert : Certificate p family)
    {pair : Pair I b v} {horizon : Horizon} (link : Link family pair horizon)
    (q : Query I v) (allows : horizon.Allows q.depth) : ¬ Differs p pair q :=
  fun hit => cert.noDifference q link.target (link.enough allows) (link.covers.transfer q hit)

private theorem iff_of_no_difference {left right : Prop}
    (noLeft : ¬ (left ∧ ¬ right)) (noRight : ¬ (right ∧ ¬ left)) : left ↔ right :=
  ⟨fun yes => Classical.byContradiction (fun no => noLeft ⟨yes, no⟩),
    fun yes => Classical.byContradiction (fun no => noRight ⟨yes, no⟩)⟩

theorem Certificate.agree {family : Family I b} (cert : Certificate p family)
    {left right : Node I b v} {horizon : Horizon}
    (forward : Link family ⟨left, right⟩ horizon)
    (reverse : Link family ⟨right, left⟩ horizon)
    (q : Query I v) (allows : horizon.Allows q.depth) : Eval p left q ↔ Eval p right q := by
  have f := cert.noDifference_of_link forward q allows
  have r := cert.noDifference_of_link reverse q allows
  unfold Differs Witness at f r
  cases channel : q.channel with
  | cap =>
    simp only [channel] at f r
    exact iff_of_no_difference (fun h => r ⟨h.2, h.1⟩) (fun h => f ⟨h.2, h.1⟩)
  | verdictTrue | source =>
    simp only [channel] at f r
    exact iff_of_no_difference f r

/-- Agreement on all bounded queries suffices for arbitrary branching typed
clients and arbitrary earlier masks. No enumeration of replies is needed. -/
theorem client_of_bounded_queries {d : Nat} (F G : Residual I v) (c : Client I d v)
    (agree : ∀ q : Query I v, q.depth ≤ d → (q.Holds p b F ↔ q.Holds p b G)) :
    ClientAgree p b F G c := by
  classical
  have transfer {A B : Residual I v}
      (implies : ∀ q : Query I v, q.depth ≤ d → q.Holds p b A → q.Holds p b B) :
      (∀ t, Possible A.history c (.verdict t) → Possible B.history c (.verdict t)) ∧
      (∀ z, Source A c z → Source B c z) ∧ (Fits p b A c → Fits p b B c) := by
    refine ⟨?_, ?_, ?_⟩
    · intro t hit
      by_contra miss
      obtain ⟨q, _, bound, yes, no⟩ := verdict_query p b c A B t hit miss
      exact no (implies q bound yes)
    · intro z hit
      by_contra miss
      obtain ⟨q, _, bound, yes, no⟩ := source_query p b c A B z hit miss
      exact no (implies q bound yes)
    · intro fits
      have within : (Query.within (v := v)).Holds p b A :=
        ⟨fits.1, fun _ _ hs => reached_spend_le p c fits.2 hs⟩
      refine ⟨(implies .within (Nat.zero_le _) within).1, ?_⟩
      intro s k atB e rest run
      by_contra over
      obtain ⟨q, _, bound, yes, no⟩ := cap_query_of_run p b c B A atB run
        (Nat.lt_of_not_ge over) fits
      exact no (implies q bound yes)
  have f := transfer (fun q h => (agree q h).1)
  have g := transfer (fun q h => (agree q h).2)
  exact ⟨fun t => ⟨f.1 t, g.1 t⟩, fun z => ⟨f.2.1 z, g.2.1 z⟩, ⟨f.2.2, g.2.2⟩⟩

variable {d : Nat} {H G : History I v}

/-- Both root links certify agreement of every typed client through the
supplied horizon. A client discrepancy would give a query no deeper than it. -/
theorem Certificate.agreeOnClients {family : Family I b} (cert : Certificate p family)
    {horizon : Horizon}
    (forward : Link family ⟨normalize b (root H), normalize b (root G)⟩ horizon)
    (reverse : Link family ⟨normalize b (root G), normalize b (root H)⟩ horizon)
    (c : Client I d v) (allows : horizon.Allows d) : ClientAgree p b (root H) (root G) c := by
  have queries (q : Query I v) (depth : q.depth ≤ d) :
      q.Holds p b (root H) ↔ q.Holds p b (root G) :=
    (eval_normalize ..).trans ((cert.agree forward reverse q (horizon.allows_le depth allows)).trans
      (eval_normalize ..).symm)
  exact client_of_bounded_queries (root H) (root G) c queries

theorem Certificate.contextual_of_cover {family : Family I b} (cert : Certificate p family)
    (forward : Link family ⟨normalize b (root H), normalize b (root G)⟩ .unbounded)
    (reverse : Link family ⟨normalize b (root G), normalize b (root H)⟩ .unbounded) :
    Contextual p b H G := by
  intro depth client
  obtain ⟨verdict, source, within⟩ := cert.agreeOnClients forward reverse client trivial
  refine ⟨fun e => ?_, ?_⟩
  · cases e with
    | verdict t => exact verdict t
    | source z => simpa only [Source, root, false_or] using source z
  · simpa only [Fits, root, true_and] using within

theorem separates_of_differs
    [∀ {w} (a : I.Command w), DecidableEq (I.Response a)]
    (q : Query I v)
    (hit : Differs p ⟨normalize b (root H), normalize b (root G)⟩ q) :
    ¬ ClientAgree p b (root H) (root G) (q.spine.toClient false) := by
  intro same
  have observeLeft : Eval p (normalize b (root H)) q ↔
      Observes p b (root H) (q.spine.toClient false) q.channel :=
    (eval_normalize ..).symm.trans (q.observes_spine ..).symm
  have observeRight : Eval p (normalize b (root G)) q ↔
      Observes p b (root G) (q.spine.toClient false) q.channel :=
    (eval_normalize ..).symm.trans (q.observes_spine ..).symm
  have eq := observeLeft.trans ((same.observes p b q.channel).trans observeRight.symm)
  unfold Differs Witness at hit
  cases channel : q.channel with
  | cap =>
    simp only [channel] at hit
    exact hit.1 (eq.2 hit.2)
  | verdictTrue | source =>
    simp only [channel] at hit
    exact hit.2 (eq.1 hit.1)

/-- A checked probe and two covers through the preceding depth give a
minimum-depth typed separator. Depth zero requires no lower-bound cover. -/
theorem Certificate.minimalClient {family : Family I b} (cert : Certificate p family)
    [∀ {w} (a : I.Command w), DecidableEq (I.Response a)]
    (q : Query I v)
    (hit : Differs p ⟨normalize b (root H), normalize b (root G)⟩ q)
    (earlier : 0 < q.depth →
      Link family ⟨normalize b (root H), normalize b (root G)⟩ (.bounded (q.depth - 1)) ×
      Link family ⟨normalize b (root G), normalize b (root H)⟩ (.bounded (q.depth - 1))) :
    (¬ ClientAgree p b (root H) (root G) (q.spine.toClient false)) ∧
      ∀ (depth : Nat) (client : Client I depth v),
        ¬ ClientAgree p b (root H) (root G) client → q.depth ≤ depth := by
  refine ⟨separates_of_differs q hit, ?_⟩
  intro depth client different
  by_contra missing
  have less := Nat.lt_of_not_ge missing
  obtain ⟨forward, reverse⟩ := earlier (Nat.zero_lt_of_lt less)
  exact different (cert.agreeOnClients forward reverse client
    (Nat.le_sub_of_add_le (Nat.succ_le_of_lt less)))

end Minerva.Transition.FixedCapCover
/-- info: 'Minerva.Transition.FixedCapCover.Covers.transfer' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapCover.Covers.transfer

/-- info: 'Minerva.Transition.FixedCapCover.differs_follow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapCover.differs_follow

/-- info: 'Minerva.Transition.FixedCapCover.Horizon.allows_le' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapCover.Horizon.allows_le

/-- info: 'Minerva.Transition.FixedCapCover.Horizon.allows_suffix' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapCover.Horizon.allows_suffix

/-- info: 'Minerva.Transition.FixedCapCover.Certificate.noDifference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapCover.Certificate.noDifference

/-- info: 'Minerva.Transition.FixedCapCover.Certificate.noDifference_of_link' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapCover.Certificate.noDifference_of_link

/-- info: 'Minerva.Transition.FixedCapCover.Certificate.agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapCover.Certificate.agree

/-- info: 'Minerva.Transition.FixedCapCover.client_of_bounded_queries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapCover.client_of_bounded_queries

/-- info: 'Minerva.Transition.FixedCapCover.Certificate.agreeOnClients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapCover.Certificate.agreeOnClients

/-- info: 'Minerva.Transition.FixedCapCover.Certificate.contextual_of_cover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapCover.Certificate.contextual_of_cover

/-- info: 'Minerva.Transition.FixedCapCover.separates_of_differs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapCover.separates_of_differs

/-- info: 'Minerva.Transition.FixedCapCover.Certificate.minimalClient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapCover.Certificate.minimalClient
