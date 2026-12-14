import Minerva.Transition.FixedCapCover

set_option autoImplicit false

/-! # Depth-qualified pruning of directed fixed-cap comparisons

A retained entry carries its typed public route from the same root. Replaying
that route determines the residual pair and charges each selected command
once, including commands with fee zero.
-/

namespace Minerva.Transition.FixedCapCoverDepth

open TypedExitTesting PairedRowSpend FixedCapHistory FixedCapNormal FixedCapCover

universe i
variable {I : Interface.{i}} {u v w : I.View} {b : Nat} {p : Pricing I}

/-- A public route selects a typed reply at each issued command. -/
inductive Route (I : Interface.{i}) : I.View → I.View → Type i where
  | nil {v : I.View} : Route I v v
  | cons {v w : I.View} (a : I.Command v) (r : I.Response a) (tail : Route I (I.next r) w) : Route I v w

def Route.length : {u v : I.View} → Route I u v → Nat
  | _, _, .nil => 0
  | _, _, .cons _ _ tail => tail.length + 1

def Route.prepend : {u v : I.View} → Route I u v → Query I v → Query I u
  | _, _, .nil, q => q
  | _, _, .cons a r tail, q => .follow a r (tail.prepend q)

noncomputable def Route.arrival (p : Pricing I) :
    {u v : I.View} → Route I u v → Pair I b u → Pair I b v
  | _, _, .nil, rootPair => rootPair
  | _, _, .cons a r tail, rootPair => tail.arrival p (derivative p rootPair a r)

theorem Route.depth_prepend (path : Route I u v) (q : Query I v) :
    (path.prepend q).depth = path.length + q.depth := by
  induction path with
  | nil => exact (Nat.zero_add _).symm
  | cons _ _ _ ih =>
    simp only [prepend, Query.depth, length, ih, Nat.succ_add]

theorem Route.channel_prepend (path : Route I u v) (q : Query I v) :
    (path.prepend q).channel = q.channel := by
  induction path with
  | nil => rfl
  | cons _ _ _ ih => exact ih q

/-- Replaying a route preserves both endpoint observations of every suffix. -/
theorem Route.eval_prepend (rootPair : Pair I b u) (path : Route I u v) (q : Query I v) :
    (Eval p rootPair.1 (path.prepend q) ↔ Eval p (path.arrival p rootPair).1 q) ∧
    (Eval p rootPair.2 (path.prepend q) ↔ Eval p (path.arrival p rootPair).2 q) := by
  induction path with
  | nil => exact ⟨Iff.rfl, Iff.rfl⟩
  | cons a r tail ih =>
    obtain ⟨left, right⟩ := ih (derivative p rootPair a r) q
    exact ⟨(eval_follow rootPair.1 a r (tail.prepend q)).trans left,
      (eval_follow rootPair.2 a r (tail.prepend q)).trans right⟩

theorem Route.differs_prepend (rootPair : Pair I b u) (path : Route I u v) (q : Query I v) :
    Differs p rootPair (path.prepend q) ↔ Differs p (path.arrival p rootPair) q := by
  induction path with
  | nil => rfl
  | cons a r tail ih => exact (differs_follow ..).trans (ih (derivative p rootPair a r) q)

/-- Replacing a route by a harder actual arrival of no greater depth
preserves a separator's suffix, channel, orientation and root-depth bound. -/
theorem prune_route (rootPair : Pair I b u) (old kept : Route I u v)
    (covers : Covers (old.arrival p rootPair) (kept.arrival p rootPair))
    (early : kept.length ≤ old.length) (q : Query I v)
    (hit : Differs p rootPair (old.prepend q)) :
    Differs p rootPair (kept.prepend q) ∧
    (kept.prepend q).channel = (old.prepend q).channel ∧
    (kept.prepend q).depth ≤ (old.prepend q).depth := by
  exact ⟨(kept.differs_prepend rootPair q).2 (covers.transfer q ((old.differs_prepend rootPair q).1 hit)),
    (kept.channel_prepend q).trans (old.channel_prepend q).symm,
    by simpa only [Route.depth_prepend] using Nat.add_le_add_right early q.depth⟩

/-- If the old root witness was globally shortest, a harder route arriving
no later must attain the same root minimum. -/
theorem prune_shortest_route (rootPair : Pair I b u) (old kept : Route I u v)
    (covers : Covers (old.arrival p rootPair) (kept.arrival p rootPair))
    (early : kept.length ≤ old.length) (q : Query I v)
    (hit : Differs p rootPair (old.prepend q))
    (least : ∀ other, Differs p rootPair other → (old.prepend q).depth ≤ other.depth) :
    kept.length = old.length ∧ Differs p rootPair (kept.prepend q) ∧
    (kept.prepend q).depth = (old.prepend q).depth ∧
    (kept.prepend q).channel = (old.prepend q).channel := by
  obtain ⟨keptHit, chan, le⟩ := prune_route rootPair old kept covers early q hit
  have eq := Nat.le_antisymm le (least _ keptHit)
  refine ⟨?_, keptHit, eq, chan⟩
  exact Nat.add_right_cancel (by simpa only [Route.depth_prepend] using eq)

/-- A channel-specific search result below a root horizon, with an actual
prefix in the current frontier and a separating suffix at that arrival. -/
def FrontierHit (p : Pricing I) (rootPair : Pair I b u)
    (frontier : ∀ v, Route I u v → Prop) (ch : Channel I.Terminal) (horizon : Nat) : Prop :=
  ∃ (v : I.View) (path : Route I u v) (q : Query I v), frontier v path ∧
    q.channel = ch ∧ (path.prepend q).depth ≤ horizon ∧ Differs p rootPair (path.prepend q)

/-- Every root horizon has exactly the same feasible channels after pruning.
Thus the first feasible horizon is preserved, including at depth zero. -/
theorem frontier_prune_iff (rootPair : Pair I b u) (before kept : ∀ v, Route I u v → Prop)
    (subset : ∀ v path, kept v path → before v path)
    (replace : ∀ v old, before v old → ∃ path, kept v path ∧ path.length ≤ old.length ∧
      Covers (old.arrival p rootPair) (path.arrival p rootPair))
    (ch : Channel I.Terminal) (horizon : Nat) :
    FrontierHit p rootPair before ch horizon ↔ FrontierHit p rootPair kept ch horizon := by
  constructor
  · rintro ⟨v, old, q, member, chan, within, hit⟩
    obtain ⟨path, member', early, dominates⟩ := replace v old member
    obtain ⟨hit', _, smaller⟩ := prune_route rootPair old path dominates early q hit
    exact ⟨v, path, q, member', chan, smaller.trans within, hit'⟩
  · rintro ⟨v, path, q, member, chan, within, hit⟩
    exact ⟨v, path, q, subset v path member, chan, within, hit⟩

/-- Every query is precisely a typed route followed by a local probe. -/
theorem split_query (q : Query I u) :
    ∃ (v : I.View) (path : Route I u v) (probe : Query I v), Local probe ∧ path.prepend probe = q := by
  induction q with
  | follow a r q ih =>
    obtain ⟨v, path, probe, localProbe, rfl⟩ := ih
    exact ⟨v, .cons a r path, probe, localProbe, rfl⟩
  | live => exact ⟨_, .nil, .live, trivial, rfl⟩
  | seen z => exact ⟨_, .nil, .seen z, trivial, rfl⟩
  | within => exact ⟨_, .nil, .within, trivial, rfl⟩
  | withinAfter a => exact ⟨_, .nil, .withinAfter a, trivial, rfl⟩
  | sourceAt a z => exact ⟨_, .nil, .sourceAt a z, trivial, rfl⟩

/-- Checking all local probes whose *total* depth is strictly below a
candidate suffices to certify its minimality among directed root witnesses. -/
theorem least_of_earlier_probes (rootPair : Pair I b u) (candidate : Query I u)
    (hit : Differs p rootPair candidate)
    (checked : ∀ v (path : Route I u v) (probe : Query I v), Local probe →
      path.length + probe.depth < candidate.depth → ¬ Differs p (path.arrival p rootPair) probe) :
    Differs p rootPair candidate ∧ ∀ other, Differs p rootPair other → candidate.depth ≤ other.depth := by
  refine ⟨hit, fun other found => Nat.le_of_not_lt (fun earlier => ?_)⟩
  obtain ⟨v, path, probe, localProbe, rfl⟩ := split_query other
  rw [Route.depth_prepend] at earlier
  exact checked v path probe localProbe earlier ((path.differs_prepend rootPair probe).1 found)

/-- A producer may discharge all earlier probes on a retained set of routes.
Every discarded prefix before the candidate must have an actual representative
of no greater depth. The remaining local probes use their total root depth. -/
theorem least_of_retained_earlier_probes (rootPair : Pair I b u) (candidate : Query I u)
    (hit : Differs p rootPair candidate) (kept : ∀ v, Route I u v → Prop)
    (represented : ∀ v (old : Route I u v), old.length < candidate.depth →
      ∃ path, kept v path ∧ path.length ≤ old.length ∧ Covers (old.arrival p rootPair) (path.arrival p rootPair))
    (checked : ∀ v (path : Route I u v), kept v path → ∀ probe : Query I v, Local probe →
      path.length + probe.depth < candidate.depth → ¬ Differs p (path.arrival p rootPair) probe) :
    Differs p rootPair candidate ∧ ∀ other, Differs p rootPair other → candidate.depth ≤ other.depth := by
  apply least_of_earlier_probes rootPair candidate hit
  intro v old probe localProbe earlier separates
  have prefixEarlier : old.length < candidate.depth := by omega
  obtain ⟨path, member, noLonger, cover⟩ := represented v old prefixEarlier
  exact checked v path member probe localProbe (by omega) (cover.transfer probe separates)

end Minerva.Transition.FixedCapCoverDepth

/-- info: 'Minerva.Transition.FixedCapCoverDepth.Route.depth_prepend' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapCoverDepth.Route.depth_prepend

/-- info: 'Minerva.Transition.FixedCapCoverDepth.Route.channel_prepend' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapCoverDepth.Route.channel_prepend

/-- info: 'Minerva.Transition.FixedCapCoverDepth.Route.differs_prepend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapCoverDepth.Route.differs_prepend

/-- info: 'Minerva.Transition.FixedCapCoverDepth.prune_route' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapCoverDepth.prune_route

/-- info: 'Minerva.Transition.FixedCapCoverDepth.frontier_prune_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapCoverDepth.frontier_prune_iff

/-- info: 'Minerva.Transition.FixedCapCoverDepth.split_query' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapCoverDepth.split_query

/-- info: 'Minerva.Transition.FixedCapCoverDepth.least_of_earlier_probes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapCoverDepth.least_of_earlier_probes

/-- info: 'Minerva.Transition.FixedCapCoverDepth.least_of_retained_earlier_probes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapCoverDepth.least_of_retained_earlier_probes

/-- info: 'Minerva.Transition.FixedCapCoverDepth.Route.eval_prepend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapCoverDepth.Route.eval_prepend

/-- info: 'Minerva.Transition.FixedCapCoverDepth.prune_shortest_route' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapCoverDepth.prune_shortest_route
