import Minerva.Transition.PairedRowSpend

set_option autoImplicit false

/-!
# Rejection at an empty positive posterior

A returning observation with no compatible positive state allows a rejecting
halt. Positive runs keep their actual rows. Negative rejecting witnesses can
end earlier at the cut. With posted prices the last action before any cut is
already paid on a positive run, so bounding positive runs suffices after pruning.
Source terminals still use the verdict and charge of the actual terminal row.
Executable clients need an emptiness decision for the reachable posteriors and
admission of the rewritten policy.

Actual row prices can vary below a posted envelope. Equality on a closed
invariant containing the positive starts suffices to use the same pruning.
-/

namespace Minerva.Transition.PostedPricePruning

open TypedExitTesting
open AffineProbeBudget (Charge Feasible Post Signed Within within_act_iff)
open PairedRowSpend (Pricing Runs Safe initial)

universe i
variable {I : Interface.{i}} {v : I.View} {d : Nat}

open scoped Classical in
/-- The posterior contains all actual positive successors at the common reply. -/
noncomputable def prune : {d : Nat} → {v : I.View} →
    (I.State v → Prop) → Client I d v → Client I d v
  | _, _, P, c =>
    if ∃ s, P s then
      match c with
      | .halt pass => .halt pass
      | .act a branch => .act a (fun r => prune (Post P a r) (branch r))
    else .halt false

/-- Each priced positive run can use the same rows before and after pruning. -/
theorem runs_prune_iff (p : Pricing I) (c : Client I d v) (P : I.State v → Prop)
    {s : I.State v} (hs : P s) (e : Ending I.Terminal) (k : Nat) :
    Runs p (prune P c) s e k ↔ Runs p c s e k := by
  induction c generalizing k with
  | halt pass => rw [prune, if_pos ⟨s, hs⟩]
  | act a branch ih =>
    rw [prune, if_pos ⟨s, hs⟩]
    constructor
    · rintro (terminal | ⟨r, t, inc, rest, row, tail, rfl⟩)
      · exact Or.inl terminal
      · have reached : Post P a r t := ⟨s, hs, (p.project s a _).2 ⟨inc, row⟩⟩
        exact Or.inr ⟨r, t, inc, rest, row, (ih r (Post P a r) reached rest).1 tail, rfl⟩
    · rintro (terminal | ⟨r, t, inc, rest, row, tail, rfl⟩)
      · exact Or.inl terminal
      · have reached : Post P a r t := ⟨s, hs, (p.project s a _).2 ⟨inc, row⟩⟩
        exact Or.inr ⟨r, t, inc, rest, row, (ih r (Post P a r) reached rest).2 tail, rfl⟩

/-- A rejecting witness follows its original rows until it ends or is cut.
Costs of rows already taken remain in its spend. -/
theorem rejected_run_prune (p : Pricing I) (conv : I.Terminal → Bool)
    (c : Client I d v) (P : I.State v → Prop) {s : I.State v} {e : Ending I.Terminal} {k : Nat}
    (run : Runs p c s e k) (rejected : ¬ e.Accepted conv) :
    ∃ e' k', Runs p (prune P c) s e' k' ∧ ¬ e'.Accepted conv ∧ k' ≤ k := by
  induction c generalizing k with
  | halt pass =>
    rw [prune]
    split
    · exact ⟨e, k, run, rejected, Nat.le_refl _⟩
    · exact ⟨.verdict false, 0, ⟨rfl, rfl⟩, Bool.noConfusion, Nat.zero_le _⟩
  | act a branch ih =>
    rw [prune]
    split
    · rcases run with terminal | ⟨r, t, inc, rest, row, tail, rfl⟩
      · exact ⟨e, k, Or.inl terminal, rejected, Nat.le_refl _⟩
      · obtain ⟨ending, cost, child, fails, le⟩ := ih r (Post P a r) tail
        exact ⟨ending, inc + cost, Or.inr ⟨r, t, inc, cost, row, child, rfl⟩, fails,
          Nat.add_le_add_left le inc⟩
    · exact ⟨.verdict false, 0, ⟨rfl, rfl⟩, Bool.noConfusion, Nat.zero_le _⟩

theorem signed_prune (conv : I.Terminal → Bool) (c : Client I d v) (P N : I.State v → Prop)
    (signed : Signed conv c P N) : Signed conv (prune P c) P N := by
  let p : Pricing I := PairedRowSpend.uniform (fun _ => 0)
  rw [PairedRowSpend.signed_iff_priced p] at signed ⊢
  obtain ⟨positive, negative⟩ := signed
  refine ⟨fun s hs e k run => positive s hs e k ((runs_prune_iff p c P hs e k).1 run), ?_⟩
  intro s hs
  obtain ⟨e, k, run, rejects⟩ := negative s hs
  obtain ⟨ending, spend, trimmed, rejected, _⟩ := rejected_run_prune p conv c P run rejects
  exact ⟨ending, spend, trimmed, rejected⟩

/-- A posted action has the same price on every row. An inhabited positive
posterior pays for that action, including when another state takes a terminal
row or produces the first incompatible returning observation. -/
theorem within_prune (charge : Charge I) (c : Client I d v) (P : I.State v → Prop)
    {b : Nat} (bound : ∀ s, P s → Within charge c s b) (s : I.State v) :
    Within charge (prune P c) s b := by
  induction c generalizing b with
  | halt pass =>
    rw [prune]
    split <;> rintro _ _ ⟨_, rfl⟩ <;> exact Nat.zero_le _
  | act a branch ih =>
    rw [prune]
    split
    next live =>
      obtain ⟨positive, hp⟩ := live
      have affordable := ((within_act_iff ..).1 (bound positive hp)).1
      apply (within_act_iff ..).2
      refine ⟨affordable, ?_⟩
      intro r t _
      apply ih r (Post P a r) _ t
      rintro successor ⟨before, hb, reached⟩
      exact ((within_act_iff ..).1 (bound before hb)).2 r successor reached
    next =>
      rintro _ _ ⟨_, rfl⟩
      exact Nat.zero_le _

/-- Both domains have the same signed obligation. Only the charged starts
change, and the reverse implication supplies a potentially different client. -/
theorem feasible_iff_positive (charge : Charge I) (conv : I.Terminal → Bool)
    (P N U : I.State v → Prop) (b : Nat) (covers : ∀ s, P s → U s) :
    Feasible charge conv P N U b ↔ Feasible charge conv P N P b := by
  constructor
  · rintro ⟨depth, client, signed, bound⟩
    exact ⟨depth, client, signed, fun s hs => bound s (covers s hs)⟩
  · rintro ⟨depth, client, signed, bound⟩
    exact ⟨depth, prune P client, signed_prune conv client P N signed,
      fun s _ => within_prune charge client P bound s⟩

/-- Every actual row fits under the posted charge. On the invariant the
charge is exact, and actual returning rows preserve the invariant. -/
structure PriceEnvelope (p : Pricing I) (charge : Charge I)
    (Inv : (v : I.View) → I.State v → Prop) : Prop where
  upper : ∀ {v} {s : I.State v} {a : I.Command v} {o k}, p.priced s a o k → k ≤ charge a
  exact_on : ∀ {v} {s : I.State v} {a : I.Command v} {o k},
    Inv v s → p.priced s a o k → k = charge a
  closed : ∀ {v} {s : I.State v} {a : I.Command v} {r : I.Response a} {t : I.State (I.next r)} {k},
    Inv v s → p.priced s a (.inl ⟨r, t⟩) k → Inv (I.next r) t

namespace PriceEnvelope

variable {p : Pricing I} {charge : Charge I} {Inv : (v : I.View) → I.State v → Prop}

private theorem row_iff_uniform (envelope : PriceEnvelope p charge Inv) {s : I.State v}
    {a : I.Command v} {o k} (invariant : Inv v s) :
    p.priced s a o k ↔ (PairedRowSpend.uniform charge).priced s a o k := by
  constructor
  · intro row
    exact ⟨(p.project s a o).2 ⟨k, row⟩, envelope.exact_on invariant row⟩
  · rintro ⟨row, rfl⟩
    obtain ⟨inc, paid⟩ := (p.project s a o).1 row
    obtain rfl := envelope.exact_on invariant paid
    exact paid

/-- A concrete run can use the same paired rows under the posted envelope.
The simulated ending is exact and its posted spend bounds the actual spend. -/
theorem runs_le_uniform (envelope : PriceEnvelope p charge Inv) (c : Client I d v)
    {s : I.State v} {e : Ending I.Terminal} {k : Nat} (run : Runs p c s e k) :
    ∃ posted, Runs (PairedRowSpend.uniform charge) c s e posted ∧ k ≤ posted := by
  induction c generalizing k with
  | halt pass => exact ⟨k, run, Nat.le_refl _⟩
  | act a branch ih =>
    rcases run with ⟨reason, row, rfl⟩ | ⟨r, t, inc, rest, row, tail, rfl⟩
    · exact ⟨charge a, Or.inl ⟨reason, ⟨(p.project s a _).2 ⟨k, row⟩, rfl⟩, rfl⟩,
        envelope.upper row⟩
    · obtain ⟨posted, child, le⟩ := ih r tail
      exact ⟨charge a + posted,
        Or.inr ⟨r, t, charge a, posted, ⟨(p.project s a _).2 ⟨inc, row⟩, rfl⟩, child, rfl⟩,
        Nat.add_le_add (envelope.upper row) le⟩

/-- Starting on the invariant, both price relations realize the same runs at
the same spend. A source terminal retains its actual reason and charge. -/
theorem runs_iff_uniform (envelope : PriceEnvelope p charge Inv) (c : Client I d v)
    {s : I.State v} (invariant : Inv v s) (e : Ending I.Terminal) (k : Nat) :
    Runs p c s e k ↔ Runs (PairedRowSpend.uniform charge) c s e k := by
  induction c generalizing k with
  | halt pass => rfl
  | act a branch ih =>
    constructor
    · rintro (⟨reason, row, rfl⟩ | ⟨r, t, inc, rest, row, tail, rfl⟩)
      · exact Or.inl ⟨reason, (envelope.row_iff_uniform invariant).1 row, rfl⟩
      · exact Or.inr ⟨r, t, inc, rest, (envelope.row_iff_uniform invariant).1 row,
          (ih r (envelope.closed invariant row) rest).1 tail, rfl⟩
    · rintro (⟨reason, row, rfl⟩ | ⟨r, t, inc, rest, row, tail, rfl⟩)
      · exact Or.inl ⟨reason, (envelope.row_iff_uniform invariant).2 row, rfl⟩
      · have actual := (envelope.row_iff_uniform invariant).2 row
        exact Or.inr ⟨r, t, inc, rest, actual, (ih r (envelope.closed invariant actual) rest).2 tail,
          rfl⟩

/-- Exact positive prices transfer the bound to the posted policy. Prune
at those prices, then use domination on every remaining actual row. -/
theorem safe_prune (envelope : PriceEnvelope p charge Inv) (c : Client I d v)
    (P U : I.State v → Prop) {b : Nat} (starts : ∀ s, P s → Inv v s)
    (bound : Safe p c (initial P) b) : Safe p (prune P c) (initial U) b := by
  have positiveWithin : ∀ s, P s → Within charge c s b := by
    intro s hs e k run
    have uniformRun := (PairedRowSpend.runs_uniform_iff charge c s e k).2 run
    have actual := (envelope.runs_iff_uniform c (starts s hs) e k).2 uniformRun
    exact (PairedRowSpend.safe_initial_iff ..).1 bound s hs e k actual
  apply (PairedRowSpend.safe_initial_iff ..).2
  intro s _ e k run
  obtain ⟨posted, uniformRun, le⟩ := envelope.runs_le_uniform (prune P c) run
  have postedRun := (PairedRowSpend.runs_uniform_iff charge (prune P c) s e posted).1 uniformRun
  exact le.trans (within_prune charge c P positiveWithin s e posted postedRun)

end PriceEnvelope

/-- Upper envelopes can preserve the threshold even when the actual price
varies with a negative row. All negative alternatives still count after pruning. -/
theorem priced_feasible_iff_positive_of_envelope (p : Pricing I) (charge : Charge I)
    {Inv : (v : I.View) → I.State v → Prop} (envelope : PriceEnvelope p charge Inv)
    (conv : I.Terminal → Bool) (P N U : I.State v → Prop) (b : Nat)
    (starts : ∀ s, P s → Inv v s) (covers : ∀ s, P s → U s) :
    (∃ (depth : Nat) (client : Client I depth v), Signed conv client P N ∧
      Safe p client (initial U) b) ↔
    (∃ (depth : Nat) (client : Client I depth v), Signed conv client P N ∧
      Safe p client (initial P) b) := by
  constructor
  · rintro ⟨depth, client, signed, bound⟩
    refine ⟨depth, client, signed, ?_⟩
    apply (PairedRowSpend.safe_initial_iff ..).2
    intro s hs e k run
    exact (PairedRowSpend.safe_initial_iff ..).1 bound s (covers s hs) e k run
  · rintro ⟨depth, client, signed, bound⟩
    exact ⟨depth, prune P client, signed_prune conv client P N signed,
      envelope.safe_prune client P U starts bound⟩

/-- A witness about each actual priced row licenses posted-price pruning on
that relation. Its projection law ensures that every declared outcome lifts. -/
theorem priced_feasible_iff_positive (p : Pricing I) (charge : Charge I)
    (posted : ∀ {v} {s : I.State v} {a : I.Command v} {o k}, p.priced s a o k → k = charge a)
    (conv : I.Terminal → Bool) (P N U : I.State v → Prop) (b : Nat)
    (covers : ∀ s, P s → U s) :
    (∃ (depth : Nat) (client : Client I depth v), Signed conv client P N ∧
      Safe p client (initial U) b) ↔
    (∃ (depth : Nat) (client : Client I depth v), Signed conv client P N ∧
      Safe p client (initial P) b) := by
  exact priced_feasible_iff_positive_of_envelope p charge (Inv := fun _ _ => True)
    ⟨fun row => Nat.le_of_eq (posted row), fun _ row => posted row, fun _ _ => trivial⟩
    conv P N U b (fun _ _ => trivial) covers

end Minerva.Transition.PostedPricePruning

/-- info: 'Minerva.Transition.PostedPricePruning.prune' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PostedPricePruning.prune

/-- info: 'Minerva.Transition.PostedPricePruning.runs_prune_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PostedPricePruning.runs_prune_iff

/-- info: 'Minerva.Transition.PostedPricePruning.rejected_run_prune' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PostedPricePruning.rejected_run_prune

/-- info: 'Minerva.Transition.PostedPricePruning.signed_prune' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PostedPricePruning.signed_prune

/-- info: 'Minerva.Transition.PostedPricePruning.within_prune' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PostedPricePruning.within_prune

/-- info: 'Minerva.Transition.PostedPricePruning.feasible_iff_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PostedPricePruning.feasible_iff_positive

/-- info: 'Minerva.Transition.PostedPricePruning.PriceEnvelope' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.PostedPricePruning.PriceEnvelope

/-- info: 'Minerva.Transition.PostedPricePruning.PriceEnvelope.runs_le_uniform' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.PostedPricePruning.PriceEnvelope.runs_le_uniform

/-- info: 'Minerva.Transition.PostedPricePruning.PriceEnvelope.runs_iff_uniform' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.PostedPricePruning.PriceEnvelope.runs_iff_uniform

/-- info: 'Minerva.Transition.PostedPricePruning.PriceEnvelope.safe_prune' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PostedPricePruning.PriceEnvelope.safe_prune

/-- info: 'Minerva.Transition.PostedPricePruning.priced_feasible_iff_positive_of_envelope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PostedPricePruning.priced_feasible_iff_positive_of_envelope

/-- info: 'Minerva.Transition.PostedPricePruning.priced_feasible_iff_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PostedPricePruning.priced_feasible_iff_positive
