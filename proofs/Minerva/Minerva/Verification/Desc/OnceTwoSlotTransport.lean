import Minerva.Verification.Desc.OnceTwoSlotBudget
import Minerva.Transition.PricedClientTransport

set_option autoImplicit false

/-!
# Swapping the two native returning suspensions

The addressed sides and home-store allowances move together. A refusal keeps
the current inventory. A delivery advances the corresponding addressed view.
The paired invocations retain their individual generated stores and holdings.
-/

open Aeneas Aeneas.Std Result affectio

namespace Minerva.Verification.Desc.OnceTwoSlot.Transport

open Minerva.Transition.TypedExitTesting (Client Ending)
open Minerva.Transition.PricedClientTransport
open Minerva.Transition.PairedRowSpend (Runs)

def swapEntrance : Entrance → Entrance
  | .home l r => .home r l
  | .foreign => .foreign

def swapView : View → View
  | .both => .both
  | .one s op => .one s.other op
  | .done s op op' => .done s.other op op'

def swapPick : {v : View} → Pick v → Pick (swapView v)
  | _, .first s => .first s.other
  | _, .last s op => .last s.other op

def swapCommand {v : View} (a : Command v) : Command (swapView v) :=
  ⟨swapPick a.pick, a.port⟩

theorem swapEntrance_twice (i : Entrance) : swapEntrance (swapEntrance i) = i := by
  cases i <;> rfl

theorem swap_side {v : View} (p : Pick v) : (swapPick p).side = p.side.other := by
  cases p <;> rfl

theorem swap_next {v : View} (a : Command v) (q : Reply a.port) :
    swapView (next a q) = next (swapCommand a) q := by
  obtain ⟨p, op⟩ := a
  cases p <;> cases op <;> cases q <;> rfl

private theorem swap_answer (op : Port) (s : Side) (i : Entrance) :
    answer op s.other (swapEntrance i) = answer op s i := by
  cases i <;> cases op <;> cases s <;> rfl

private theorem swap_fee (op : Port) (i : Entrance) : fee op (swapEntrance i) = fee op i := by
  cases op <;> cases i <;> rfl

/-- The concrete endpoint owns the corresponding original suspension or
the corresponding renewed generation at the renamed physical slot. -/
inductive HoldingSwap (s : Side) :
    Option _root_.Desc.FrameSchedule.Holding → Option _root_.Desc.FrameSchedule.Holding → Prop where
  | offered : HoldingSwap s (some (.suspended (suspension s)))
      (some (.suspended (suspension s.other)))
  | renewed : HoldingSwap s (some (.handle (generation s 2#u64)))
      (some (.handle (generation s.other 2#u64)))
  | released : HoldingSwap s none none

theorem holdings_swap (v : View) (s : Side) :
    HoldingSwap s (holding v s) (holding (swapView v) s.other) := by
  cases v with
  | both => exact .offered
  | one used op =>
    cases used <;> cases op <;> cases s <;> first | exact .offered | exact .renewed | exact .released
  | done used op op' =>
    cases used <;> cases op <;> cases op' <;> cases s <;> first | exact .renewed | exact .released

/-- The private data behind a matched successor also tracks the actual
per-slot allowance, liveness and lease under the physical key permutation. -/
theorem store_slots_swap (v : View) (i : Entrance) (s : Side) :
    let a := store v i
    let b := store (swapView v) (swapEntrance i)
    (a.resources.val[(key s).val]?).map (fun cell => (cell.allowance, cell.live)) =
      (b.resources.val[(key s.other).val]?).map (fun cell => (cell.allowance, cell.live)) ∧
    a.leases.val[(key s).val]? = b.leases.val[(key s.other).val]? := by
  cases i with
  | foreign => cases s <;> exact ⟨rfl, rfl⟩
  | home l r =>
    cases v with
    | both => cases s <;> exact ⟨rfl, rfl⟩
    | one used op => cases used <;> cases s <;> exact ⟨rfl, rfl⟩
    | done used op op' => cases used <;> cases s <;> exact ⟨rfl, rfl⟩

/-- An arbitrary actual row transports in both directions with its reply,
successor entrance and exact fee. -/
theorem step_swap_iff {v : View} (i : Entrance) (a : Command v) (q : Reply a.port)
    (j : Entrance) (k : Nat) :
    Step i a q j k ↔ Step (swapEntrance i) (swapCommand a) q (swapEntrance j) k := by
  rw [step_iff, step_iff]
  change _ ↔ q = answer a.port (swapPick a.pick).side (swapEntrance i) ∧
    swapEntrance j = swapEntrance i ∧ k = fee a.port (swapEntrance i)
  rw [swap_side, swap_answer, swap_fee]
  have inj : Function.Injective swapEntrance :=
    Function.LeftInverse.injective swapEntrance_twice
  rw [inj.eq_iff]

/-- Exact generated-call evidence, including the resources and lease at the
other physical slot. The successor inventory retains the addressed output
holding, and the next invocation uses this return's exact Store. -/
def Generated {v : View} (i : Entrance) (a : Command v) (q : Reply a.port)
    (j : Entrance) (k : Nat) : Prop :=
  let s := a.pick.side
  let before := store v i
  let after := store (next a q) j
  holding v s = some (.suspended (suspension s)) ∧
    holding (next a q) s.other = holding v s.other ∧
    (∃ raw, root a.port (suspension s) before = ok (raw, after) ∧
      project a.port raw = q ∧ Call a.port (suspension s) before raw after (holding (next a q) s) k) ∧
    after.resources.val[(key s.other).val]? = before.resources.val[(key s.other).val]? ∧
    after.leases.val[(key s.other).val]? = before.leases.val[(key s.other).val]?

private theorem generated_of_step {v : View} {i j : Entrance} {a : Command v}
    {q : Reply a.port} {k : Nat} (row : Step i a q j k) : Generated i a q j k := by
  obtain ⟨rq, ji, _⟩ := (step_iff ..).1 row
  obtain ⟨offer, framed, raw⟩ := row.generated
  refine ⟨offer, framed, raw, ?_⟩
  subst j q
  exact (generated_return a i).2.2.2.2

theorem step_swap_generated {v : View} {i j : Entrance} {a : Command v}
    {q : Reply a.port} {k : Nat} (row : Step i a q j k) :
    Generated i a q j k ∧ Generated (swapEntrance i) (swapCommand a) q (swapEntrance j) k :=
  ⟨generated_of_step row, generated_of_step ((step_swap_iff ..).1 row)⟩

def related : StateRel interface interface :=
  fun {v w} i j => w = swapView v ∧ j = swapEntrance i

inductive RelatedCommand : {v w : View} → Command v → Command w → Prop where
  | swap {v : View} (a : Command v) : RelatedCommand a (swapCommand a)

def observe (cap : Nat) : Observation interface := Observation.scalar pricing Empty.elim cap

/-- At every related invocation the reply equivalence is the identity on the
actual port's reply type. Its two target *views* are matched by swap_next. -/
theorem alternatives (cap : Nat) {d : Nat} {v : View} (a : Command v)
    (left : (r : Reply a.port) → Client interface d (next a r))
    (right : (r : Reply a.port) → Client interface d (next (swapCommand a) r))
    (s t : Entrance) (rel : @related v (swapView v) s t) :
    Alternatives (observe cap) (observe cap) (@related) (a := a) (b := swapCommand a) left right (Equiv.refl _) s t := by
  obtain ⟨_, rfl⟩ := rel
  constructor
  · rintro (⟨r, j⟩ | z) k paid
    · refine ⟨.inl ⟨r, swapEntrance j⟩, k, (step_swap_iff ..).1 paid, ?_⟩
      exact .deliver ⟨(swap_next a r).symm, rfl⟩ rfl
    · exact z.elim
  · rintro (⟨r, j⟩ | z) k paid
    · refine ⟨.inl ⟨r, swapEntrance j⟩, k, ?_, ?_⟩
      · change Step (swapEntrance s) (swapCommand a) r j k at paid
        apply (step_swap_iff ..).2
        simpa only [swapEntrance_twice] using paid
      · exact .deliver ⟨(swap_next a r).symm, (swapEntrance_twice j).symm⟩ rfl
    · exact z.elim

private def changeView {d : Nat} {v w : View} (h : v = w) (c : Client interface d v) :
    Client interface d w := h ▸ c

/-- Rename the whole supplied typed client. A branch runs in the renamed
successor view determined by that very branch's public reply. -/
def swapClient : {d : Nat} → {v : View} → Client interface d v → Client interface d (swapView v)
  | _, _, .halt b => .halt b
  | _, _, .act a branch =>
    .act (swapCommand a) fun r => changeView (swap_next a r) (swapClient (branch r))

private theorem cast_match (cap : Nat) {d : Nat} {v w w' : View} (eq : w = w')
    (c : Client interface d v) (c' : Client interface d w)
    (h : ClientMatch (observe cap) (observe cap) (@related) (@RelatedCommand) c c') :
    ClientMatch (observe cap) (observe cap) (@related) (@RelatedCommand) c (changeView eq c') := by
  cases eq
  exact h

theorem client_match (cap : Nat) : {d : Nat} → {v : interface.View} → (c : Client interface d v) →
    ClientMatch (observe cap) (observe cap) (@related) (@RelatedCommand) c (swapClient c)
  | _, _, .halt b => .halt b
  | _, _, .act a branch =>
    .act (.swap a) (Equiv.refl _) (alternatives cap a branch _) fun r =>
      cast_match cap (swap_next a r) _ _ (client_match cap (branch r))

/-- Transport all three supports along the actual entrance involution. -/
def swapGoal {v : View} (g : Goal interface v) : Goal interface (swapView v) where
  positive j := g.positive (swapEntrance j)
  negative j := g.negative (swapEntrance j)
  history j k := g.history (swapEntrance j) k

private theorem covers {v : View} (p : Entrance → Prop) :
    Covers (@related v (swapView v)) p (fun j => p (swapEntrance j)) := by
  constructor
  · intro i hi
    refine ⟨swapEntrance i, ?_, rfl, rfl⟩
    simpa only [swapEntrance_twice] using (show p i from hi)
  · intro j hj
    exact ⟨swapEntrance j, hj, rfl, (swapEntrance_twice j).symm⟩

theorem fits_iff (cap : Nat) {d : Nat} {v : View} (g : Goal interface v)
    (c : Client interface d v) :
    g.Fits (observe cap) c ↔ (swapGoal g).Fits (observe cap) (swapClient c) := by
  apply (client_match cap c).fits_iff
  refine ⟨covers g.positive, covers g.negative, ?_⟩
  constructor
  · rintro ⟨i, k⟩ hi
    refine ⟨(swapEntrance i, k), ?_, ⟨rfl, rfl⟩, rfl⟩
    change g.history (swapEntrance (swapEntrance i)) k
    rwa [swapEntrance_twice]
  · rintro ⟨j, k⟩ hj
    exact ⟨(swapEntrance j, k), hj, ⟨rfl, (swapEntrance_twice j).symm⟩, rfl⟩

private def leftForce : Command .both := ⟨.first .left, .force⟩
private def remainingForce : Command (.one .left .force) := ⟨.last .left .force, .force⟩

/-- The short-circuit AND client proceeds on the first true delivery. Its
second generated invocation starts at the exact writeback from that first
force on each side, and reads the originally unaddressed suspension. -/
theorem two_generated_forces (other : Bool) :
    let i := Entrance.home true other
    let j := swapEntrance i
    Generated i leftForce (some true) i 1 ∧
    Generated j (swapCommand leftForce) (some true) j 1 ∧
    Generated i remainingForce (some other) i 1 ∧
    Generated j (swapCommand remainingForce) (some other) j 1 := by
  dsimp only
  have first : Step (.home true other) leftForce (some true) (.home true other) 1 :=
    (step_iff ..).2 ⟨rfl, rfl, rfl⟩
  have second : Step (.home true other) remainingForce (some other) (.home true other) 1 :=
    (step_iff ..).2 ⟨rfl, rfl, rfl⟩
  exact ⟨(step_swap_generated first).1, (step_swap_generated first).2, step_swap_generated second⟩

/-- A foreign startup returns the addressed still-callable suspension on
each side, at the unchanged foreign Store and fee zero. -/
theorem foreign_generated_refusals :
    Generated .foreign leftForce none .foreign 0 ∧
    Generated .foreign (swapCommand leftForce) none .foreign 0 ∧
    root .force (suspension .left) (store .both .foreign) =
      ok (.Err (.Foreign, suspension .left), store .both .foreign) ∧
    root .force (suspension .right) (store .both .foreign) =
      ok (.Err (.Foreign, suspension .right), store .both .foreign) := by
  have h : Step .foreign leftForce none .foreign 0 := (step_iff ..).2 ⟨rfl, rfl, rfl⟩
  exact ⟨(step_swap_generated h).1, (step_swap_generated h).2,
    (generated_return leftForce .foreign).2.1, (generated_return (swapCommand leftForce) .foreign).2.1⟩

/-- The renamed client inspects the opposite physical slot first. On the
asymmetric home Store this changes the cost if the input is held fixed;
renaming both input and client restores the original two-call run. -/
theorem asymmetric_and_costs :
    Runs pricing andClient (.home true false) (.verdict false) 2 ∧
    Runs pricing (swapClient andClient) (.home false true) (.verdict false) 2 ∧
    Runs pricing andClient (.home false true) (.verdict false) 1 ∧
    Runs pricing (swapClient andClient) .foreign (.verdict false) 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> exact (runs_iff_evaluate ..).2 ⟨rfl, rfl⟩

theorem and_fits_iff (cap : Nat) (g : Goal interface .both) :
    g.Fits (observe cap) andClient ↔ (swapGoal g).Fits (observe cap) (swapClient andClient) :=
  fits_iff cap g andClient

/-- Independent support for one passing world, two rejecting worlds and
one previously charged asymmetric world. -/
def asymmetricGoal (prior : Nat) : Goal interface .both where
  positive i := i = .home true true
  negative i := i = .home true false ∨ i = .foreign
  history i k := i = .home true false ∧ k = prior

/-- Both native clients fit exactly at the same cap, including the history
on the asymmetric world and the separately supported foreign rejection. -/
theorem asymmetric_fits_exact (prior cap : Nat) :
    ((asymmetricGoal prior).Fits (observe cap) andClient ↔ prior + 2 ≤ cap) ∧
    ((swapGoal (asymmetricGoal prior)).Fits (observe cap) (swapClient andClient) ↔ prior + 2 ≤ cap) := by
  have left : (asymmetricGoal prior).Fits (observe cap) andClient ↔ prior + 2 ≤ cap := by
    change (_ ∧ PrefixSafe pricing (Ceiling.constant cap) andClient (asymmetricGoal prior).history) ↔ _
    rw [prefixSafe_constant_iff]
    constructor
    · intro h
      exact h.2 _ prior ⟨rfl, rfl⟩ _ _ asymmetric_and_costs.1
    · intro enough
      obtain ⟨passing, rejecting⟩ := budget_two_witness.1
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rintro _ rfl
        exact passing (.home true true) rfl
      · rintro _ (rfl | rfl)
        · exact rejecting (.home true false) rfl
        · exact rejecting .foreign rfl
      · rintro _ _ ⟨rfl, rfl⟩ e rest run
        obtain ⟨_, hr⟩ := (and_runs_iff ..).1 run
        exact hr ▸ enough
  exact ⟨left, (and_fits_iff cap _).symm.trans left⟩

end Minerva.Verification.Desc.OnceTwoSlot.Transport

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.Transport.swapEntrance' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.Transport.swapEntrance

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.Transport.swapView' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.Transport.swapView

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.Transport.swapPick' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.Transport.swapPick

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.Transport.swapCommand' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.Transport.swapCommand

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.Transport.swapEntrance_twice' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.Transport.swapEntrance_twice

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.Transport.swap_side' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.Transport.swap_side

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.Transport.swap_next' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.Transport.swap_next

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.Transport.HoldingSwap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.Transport.HoldingSwap

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.Transport.holdings_swap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.Transport.holdings_swap

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.Transport.store_slots_swap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.Transport.store_slots_swap

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.Transport.step_swap_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.Transport.step_swap_iff

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.Transport.Generated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.Transport.Generated

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.Transport.step_swap_generated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.Transport.step_swap_generated

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.Transport.related' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.Transport.related

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.Transport.RelatedCommand' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.Transport.RelatedCommand

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.Transport.observe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.Transport.observe

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.Transport.alternatives' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.Transport.alternatives

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.Transport.swapClient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.Transport.swapClient

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.Transport.client_match' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.Transport.client_match

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.Transport.swapGoal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.Transport.swapGoal

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.Transport.fits_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.Transport.fits_iff

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.Transport.two_generated_forces' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.Transport.two_generated_forces

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.Transport.foreign_generated_refusals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.Transport.foreign_generated_refusals

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.Transport.asymmetric_and_costs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.Transport.asymmetric_and_costs

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.Transport.and_fits_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.Transport.and_fits_iff

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.Transport.asymmetricGoal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.Transport.asymmetricGoal

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.Transport.asymmetric_fits_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.Transport.asymmetric_fits_exact
