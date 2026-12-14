import Minerva.Transition.TypedExitTesting

set_option autoImplicit false

/-!
# Separating typed exit tests

Three hidden bit pairs share one public view. One coupon allows either bit to be
queried and separates every pair of points. The conjunction needs a second coupon.
The zero-coupon view makes a resolving module and a demonic module agree under
all typed tests although their full exit guarantees differ.

A public bit can be tested by Lean dispatch. The image of a two-program language
of uniform halts has only constant filters on those same views.

The shared-response example keeps two actual successors at the same response.
A separate source-only command tests that terminal acceptance uses the declared
convention. The private-loop example checks safety before the handoff independently
of whether the module ever hands off.
-/

namespace Minerva.Transition.TypedExitTestingExamples

open Minerva.Transition.TypedExitTesting
open MinervaOrder.Spine (LTS)

private abbrev allClients {I : Interface} : Test I → Prop := fun _ => True

private inductive Point
  | both
  | firstOnly
  | secondOnly

private def Point.bit (second : Bool) (point : Point) : Bool :=
  match second, point with
  | true, .firstOnly => false
  | false, .secondOnly => false
  | _, _ => true

private inductive Inventory
  | empty
  | one
  | two

private inductive Query : Inventory → Type
  | one (second : Bool) : Query .one
  | two (second : Bool) : Query .two

private def Query.bit {inventory : Inventory} : Query inventory → Bool
  | .one second | .two second => second

private def Query.remaining {inventory : Inventory} : Query inventory → Inventory
  | .one _ => .empty
  | .two _ => .one

private abbrev coupons : Interface where
  View := Inventory
  State _ := Point
  Command := Query
  Response _ := Bool
  next {_} {command} _ := command.remaining
  Terminal := Empty
  row point query
    | .inl ⟨bit, successor⟩ => bit = point.bit query.bit ∧ successor = point
    | .inr reason => nomatch reason
  total point query := ⟨.inl ⟨point.bit query.bit, point⟩, rfl, rfl⟩

private def deliverCoupons (inventory : Inventory) : Delivery coupons Point :=
  fun point => ⟨inventory, point⟩

private def noTerminal : Empty → Bool := Empty.elim

private theorem probe_mustPass {inventory : Inventory} {depth : Nat} (point : Point)
    (command : Query inventory) (branch : Bool → Client coupons depth command.remaining) :
    (Client.act (interface := coupons) command branch).MustPass noTerminal point ↔
      (branch (point.bit command.bit)).MustPass noTerminal point := by
  rw [Client.mustPass_act_iff]
  constructor
  · intro passes
    exact passes.2 _ _ ⟨rfl, rfl⟩
  · intro passes
    refine ⟨fun reason => Empty.elim reason, ?_⟩
    intro response successor row
    change response = point.bit command.bit ∧ successor = point at row
    obtain ⟨responseEq, successorEq⟩ := row
    change (branch response).MustPass noTerminal successor
    rw [responseEq, successorEq]
    exact passes

private theorem empty_constant {depth : Nat} (client : Client coupons depth Inventory.empty)
    (left right : Point) : client.MustPass noTerminal left ↔ client.MustPass noTerminal right := by
  refine Client.casesOn (motive := fun _ view program => view = Inventory.empty →
    (program.MustPass noTerminal left ↔ program.MustPass noTerminal right)) client ?_ ?_ rfl
  · intro _ _ _ _
    simp
  · intro _ _ command _ rfl
    cases command

private def bitTest (second want : Bool) : Test coupons where
  depth := 1
  client
    | .one => .act (Query.one second) (fun bit => .halt (if want then bit else !bit))
    | _ => .halt false

private theorem bitTest_iff (second want : Bool) (point : Point) :
    (bitTest second want).Filter noTerminal (deliverCoupons .one) point ↔ point.bit second = want := by
  change (Client.act (interface := coupons) (Query.one second)
    (fun bit => .halt (if want then bit else !bit))).MustPass
      noTerminal point ↔ _
  rw [probe_mustPass, Client.mustPass_halt_iff]
  change (if want then point.bit second else !point.bit second) = true ↔ point.bit second = want
  cases want <;> cases point.bit second <;> decide

theorem one_coupon_realizes_bit (second : Bool) :
    Realizable allClients noTerminal (deliverCoupons .one) (fun point => point.bit second = true) :=
  ⟨bitTest second true, trivial, fun point => (bitTest_iff second true point).symm⟩

theorem one_coupon_separates_points (left right : Point) (different : left ≠ right) :
    ∃ test : Test coupons, test.Filter noTerminal (deliverCoupons .one) left ∧
      ¬ test.Filter noTerminal (deliverCoupons .one) right := by
  have separates : ∃ second, left.bit second ≠ right.bit second := by
    cases left <;> cases right <;>
      first | exact (different rfl).elim | exact ⟨false, by decide⟩ | exact ⟨true, by decide⟩
  obtain ⟨second, distinguishes⟩ := separates
  refine ⟨bitTest second (left.bit second), (bitTest_iff second _ left).2 rfl, ?_⟩
  exact fun passes => distinguishes ((bitTest_iff second _ right).1 passes).symm

/-- Either possible first query identifies 11 with at least one non-11 point.
The shared bit goes to the same continuation with an empty inventory. -/
theorem one_coupon_cannot_realize_both :
    ¬ Realizable allClients noTerminal (deliverCoupons .one) (fun point => point = .both) := by
  rintro ⟨test, _, realizes⟩
  have shares {depth : Nat} (client : Client coupons depth Inventory.one) :
      client.MustPass noTerminal Point.both →
        client.MustPass noTerminal Point.firstOnly ∨ client.MustPass noTerminal Point.secondOnly := by
    refine Client.casesOn (motive := fun _ view program => view = Inventory.one →
      program.MustPass noTerminal Point.both →
      program.MustPass noTerminal Point.firstOnly ∨ program.MustPass noTerminal Point.secondOnly)
      client ?_ ?_ rfl
    · intro _ _ _ _
      simp
    · intro _ _ command branch rfl
      rw [probe_mustPass, probe_mustPass, probe_mustPass]
      cases command with
      | one second =>
          cases second
          · exact fun passes => Or.inl ((empty_constant (branch true) _ _).1 passes)
          · exact fun passes => Or.inr ((empty_constant (branch true) _ _).1 passes)
  have accepts : (test.client Inventory.one).MustPass noTerminal Point.both :=
    (realizes .both).1 rfl
  rcases shares (test.client Inventory.one) accepts with passes | passes
  · have impossible := (realizes .firstOnly).2 passes
    cases impossible
  · have impossible := (realizes .secondOnly).2 passes
    cases impossible

private def conjunction : Client coupons 2 Inventory.two :=
  .act (Query.two false) fun first =>
    .act (Query.one true) fun second =>
      .halt (first && second)

private def conjunctionTest : Test coupons where
  depth := 2
  client
    | .two => conjunction
    | _ => .halt false

theorem two_coupons_realize_both :
    Realizable allClients noTerminal (deliverCoupons .two) (fun point => point = .both) := by
  refine ⟨conjunctionTest, trivial, fun point => ?_⟩
  change point = Point.both ↔ conjunction.MustPass noTerminal point
  rw [conjunction, probe_mustPass]
  change point = Point.both ↔
    (Client.act (interface := coupons) (Query.one true)
      (fun second => .halt (point.bit false && second))).MustPass noTerminal point
  rw [probe_mustPass, Client.mustPass_halt_iff]
  cases point <;> simp [Query.bit, Point.bit]

theorem no_coupon_cannot_realize_both :
    ¬ Realizable allClients noTerminal (deliverCoupons .empty) (fun point => point = .both) := by
  rintro ⟨test, _, realizes⟩
  have accepts : (test.client Inventory.empty).MustPass noTerminal Point.both :=
    (realizes .both).1 rfl
  have passes := (empty_constant (test.client Inventory.empty) Point.both Point.firstOnly).1 accepts
  have impossible := (realizes .firstOnly).2 passes
  cases impossible

private abbrev publicBit : Interface where
  View := Bool
  State _ := Unit
  Command _ := Empty
  Response command := nomatch command
  next {_} {command} _ := nomatch command
  Terminal := Empty
  row _ command _ := nomatch command
  total _ command := nomatch command

private def deliverPublicBit : Delivery publicBit Bool := fun bit => ⟨bit, ()⟩

-- A Boolean program chooses one verdict before seeing the bit.
private def uniformHalt (verdict : Bool) : Test publicBit :=
  ⟨0, fun _ => .halt verdict⟩

private def uniformHaltOnly (test : Test publicBit) : Prop :=
  ∃ verdict, uniformHalt verdict = test

/-- The delivered bit is the same for both client languages. The uniform language
has only an unconditional pass and an unconditional reject. -/
theorem public_bit_requires_admitted_dispatch :
    Realizable allClients noTerminal deliverPublicBit (fun bit => bit = true) ∧
    ¬ Realizable uniformHaltOnly noTerminal deliverPublicBit (fun bit => bit = true) := by
  constructor
  · refine ⟨⟨0, fun bit => .halt bit⟩, trivial, fun bit => ?_⟩
    exact (Client.mustPass_halt_iff (I := publicBit) (view := bit) noTerminal () bit).symm
  · rintro ⟨_, ⟨verdict, rfl⟩, realizes⟩
    have passes (bit : Bool) :
        (uniformHalt verdict).Filter noTerminal deliverPublicBit bit ↔ verdict = true :=
      Client.mustPass_halt_iff (I := publicBit) (view := bit) noTerminal () verdict
    have passesTrue := (passes true).1 ((realizes true).1 rfl)
    exact Bool.noConfusion ((realizes false).2 ((passes false).2 passesTrue))

-- In the resolving module the selected policy identifies the exit.
-- In the demonic module every exit is a row for each selected policy.
private def handoffModule (resolves : Bool) : Module Unit Point where
  State := Unit
  Command := Point
  Terminal := Empty
  Policy := Point
  entry _ := ()
  choose choice _ := choice
  legal _ _ := True
  row _ choice
    | .handoff exit => resolves = false ∨ exit = choice
    | _ => False
  safe _ := True
  acceptTerminal := Empty.elim
  safeHandoff _ := True

private theorem outcome_handoff (resolves : Bool) (choice exit : Point)
    (row : resolves = false ∨ exit = choice) :
    ((handoffModule resolves).play choice).Reach (.inside ()) (.handoff exit) :=
  LTS.Reach.single (a := choice) ⟨rfl, trivial, row⟩

private theorem handoffModule_exitOK (resolves : Bool) (filter : Point → Prop) :
    (handoffModule resolves).ExitOK () filter ↔
      ∃ choice : Point, ∀ exit, (resolves = false ∨ exit = choice) → filter exit := by
  constructor
  · rintro ⟨choice, acceptable⟩
    exact ⟨choice, fun exit row => (acceptable (.handoff exit) (outcome_handoff resolves choice exit row)).2⟩
  · rintro ⟨choice, acceptable⟩
    refine ⟨choice, fun cut reached => ?_⟩
    induction reached with
    | refl => exact ⟨⟨trivial, trivial, ⟨.handoff choice, Or.inr rfl⟩⟩, trivial⟩
    | @tail previous cut _ step _ =>
        obtain ⟨command, row⟩ := step
        cases previous with
        | terminal _ => exact False.elim row
        | handoff _ => exact False.elim row
        | inside _ =>
            obtain ⟨rfl, _, row⟩ := row
            cases cut with
            | inside _ => exact False.elim row
            | terminal _ => exact False.elim row
            | handoff exit => exact ⟨trivial, acceptable exit row⟩

/-- Restricting to opaque typed tests loses a distinction present in the full exit table. -/
theorem opaque_handoff_loses_full_guarantee :
    (∀ test, (handoffModule true).SafeAccept () noTerminal (deliverCoupons .empty) test ↔
      (handoffModule false).SafeAccept () noTerminal (deliverCoupons .empty) test) ∧
    (handoffModule true).ExitOK () (fun exit => exit = Point.both) ∧
    ¬ (handoffModule false).ExitOK () (fun exit => exit = Point.both) := by
  refine ⟨fun test => ?_, (handoffModule_exitOK true _).2 ?_, ?_⟩
  · rw [Module.safeAccept_iff_exitOK, Module.safeAccept_iff_exitOK, handoffModule_exitOK, handoffModule_exitOK]
    constructor
    · rintro ⟨choice, accepts⟩
      exact ⟨choice, fun exit _ =>
        (empty_constant (test.client Inventory.empty) choice exit).1 (accepts choice (Or.inr rfl))⟩
    · rintro ⟨choice, accepts⟩
      exact ⟨choice, fun exit _ => accepts exit (Or.inl rfl)⟩
  · exact ⟨Point.both, fun _ good => good.resolve_left Bool.noConfusion⟩
  · intro guarantee
    obtain ⟨_, accepts⟩ := (handoffModule_exitOK false _).1 guarantee
    have impossible := accepts .firstOnly (Or.inl rfl)
    cases impossible

theorem affine_probe_separates_handoffs :
    ∃ test, (handoffModule true).SafeAccept () noTerminal (deliverCoupons .one) test ∧
      ¬ (handoffModule false).SafeAccept () noTerminal (deliverCoupons .one) test := by
  refine ⟨bitTest false true, ?_, ?_⟩
  · rw [Module.safeAccept_iff_exitOK, handoffModule_exitOK]
    refine ⟨Point.both, fun exit row => ?_⟩
    obtain rfl := row.resolve_left Bool.noConfusion
    exact (bitTest_iff false true Point.both).2 rfl
  · rw [Module.safeAccept_iff_exitOK, handoffModule_exitOK]
    rintro ⟨_, accepts⟩
    exact Bool.noConfusion ((bitTest_iff false true .secondOnly).1 (accepts .secondOnly (Or.inl rfl)))

private inductive Phase
  | awaiting
  | inspecting
  | spent
  | closing

private inductive Command : Phase → Type
  | await : Command .awaiting
  | read : Command .inspecting
  | close : Command .closing

private def Response : {phase : Phase} → Command phase → Type
  | _, .await => Unit
  | _, .read => Bool
  | _, .close => Empty

private def sharedRow {phase : Phase} (state : Bool) :
    (command : Command phase) → ((Σ _ : Response command, Bool) ⊕ Bool) → Prop
  | .await, .inl ⟨_, successor⟩ => state = false ∨ successor = true
  | .read, .inl ⟨bit, successor⟩ => bit = state ∧ successor = state
  | .close, .inr reason => reason = state
  | _, _ => False

private abbrev shared : Interface where
  View := Phase
  State _ := Bool
  Command := Command
  Response := Response
  next {_} {command} _ :=
    match command with
    | .await => .inspecting
    | .read | .close => .spent
  Terminal := Bool
  row := sharedRow
  total state command := by
    cases command with
    | await => exact ⟨.inl ⟨(), true⟩, Or.inr rfl⟩
    | read => exact ⟨.inl ⟨state, state⟩, rfl, rfl⟩
    | close => exact ⟨.inr state, rfl⟩

private def deliverShared (phase : Phase) : Delivery shared Bool := fun state => ⟨phase, state⟩

private theorem await_mustPass {depth : Nat}
    (branch : Unit → Client shared depth Phase.inspecting) (state : Bool) :
    (Client.act (interface := shared) Command.await branch).MustPass id state ↔
      ∀ successor : Bool, state = false ∨ successor = true → (branch ()).MustPass id successor := by
  rw [Client.mustPass_act_iff]
  constructor
  · exact fun passes successor row => passes.2 () successor row
  · intro passes
    refine ⟨fun _ row => False.elim row, ?_⟩
    rintro ⟨⟩ successor row
    exact passes successor row

/-- The mixed state has both successors at one observation. Its accepted
continuation at the true successor also accepts the other state's only successor. -/
theorem shared_response_cannot_accept_mixed_only :
    ¬ Realizable allClients id (deliverShared .awaiting) (fun state => state = false) := by
  rintro ⟨test, _, realizes⟩
  have propagates {depth : Nat} (client : Client shared depth Phase.awaiting) :
      client.MustPass id false → client.MustPass id true := by
    refine Client.casesOn (motive := fun _ view program => view = Phase.awaiting →
      program.MustPass id false → program.MustPass id true) client ?_ ?_ rfl
    · intro _ _ _ _
      simp
    · intro _ _ command branch rfl
      cases command
      rw [await_mustPass, await_mustPass]
      intro passes successor row
      obtain rfl := row.resolve_left Bool.noConfusion
      exact passes true (Or.inr rfl)
  have passes := propagates (test.client Phase.awaiting) ((realizes false).1 rfl)
  exact Bool.noConfusion ((realizes true).2 passes)

private def readTrue : Client shared 1 Phase.inspecting :=
  .act Command.read Client.halt

private def awaitRead : Client shared 2 Phase.awaiting :=
  .act Command.await (fun _ => readTrue)

theorem demonic_same_response_has_passing_and_failing_runs :
    awaitRead.MustPass id true ∧ awaitRead.MayPass id false ∧ ¬ awaitRead.MustPass id false := by
  have read (state : Bool) : readTrue.Ends state (.verdict state) :=
    Or.inr ⟨state, state, ⟨rfl, rfl⟩, rfl⟩
  have fromMixed (state : Bool) : awaitRead.Ends false (.verdict state) :=
    Or.inr ⟨(), state, Or.inl rfl, read state⟩
  refine ⟨?_, ⟨.verdict true, fromMixed true, rfl⟩, fun passes => Bool.noConfusion (passes _ (fromMixed false))⟩
  rw [awaitRead, await_mustPass]
  intro successor row
  obtain rfl := row.resolve_left Bool.noConfusion
  rw [readTrue, Client.mustPass_act_iff]
  refine ⟨fun _ impossible => False.elim impossible, ?_⟩
  intro bit next step
  change bit = true ∧ next = true at step
  obtain ⟨rfl, rfl⟩ := step
  exact (Client.mustPass_halt_iff _ _ _).2 rfl

private def close : Client shared 1 Phase.closing :=
  .act Command.close (fun response => Empty.elim response)

/-- The terminal-only command has an actual row even with no residual branch.
The source observation stays distinct from a client verdict. -/
theorem source_terminal_uses_declared_convention :
    close.Ends true (.source true) ∧
    (∀ verdict, ¬ close.Ends true (.verdict verdict)) ∧
    close.MustPass id true ∧ ¬ close.MustPass id false ∧ ¬ close.MustPass (fun _ => false) true := by
  have source (state : Bool) : close.Ends state (.source state) :=
    Or.inl ⟨state, rfl, rfl⟩
  refine ⟨source true, ?_, ?_, fun passes => Bool.noConfusion (passes _ (source false)),
    fun passes => Bool.noConfusion (passes _ (source true))⟩
  · intro verdict ending
    rcases ending with ⟨_, _, impossible⟩ | ⟨response, _, _, _⟩
    · cases impossible
    · cases response
  · rw [close, Client.mustPass_act_iff]
    refine ⟨fun reason row => row, fun response => nomatch response⟩

private def internal (safeAfter : Bool) : Module Unit Bool where
  State := Bool
  Command := Unit
  Terminal := Empty
  Policy := Unit
  entry _ := false
  choose _ _ := ()
  legal _ _ := True
  row _ _ next := next = .inside true
  safe state := state = false ∨ safeAfter = true
  acceptTerminal := Empty.elim
  safeHandoff _ := True

private def verdict (pass : Bool) : Test shared where
  depth := 0
  client _ := .halt pass

theorem safe_nonexit_and_unsafe_prefix :
    (internal true).SafeAccept () id (deliverShared .awaiting) (verdict false) ∧
    ¬ (internal false).SafeAccept () id (deliverShared .awaiting) (verdict true) := by
  constructor
  · rw [Module.safeAccept_iff_exitOK]
    refine ⟨(), fun cut reached => ?_⟩
    have inside : ∃ state : Bool, cut = .inside state := by
      induction reached with
      | refl => exact ⟨false, rfl⟩
      | tail _ step ih =>
          obtain ⟨state, rfl⟩ := ih
          obtain ⟨_, _, _, row⟩ := step
          exact ⟨true, row⟩
    obtain ⟨state, rfl⟩ := inside
    exact ⟨⟨Or.inr rfl, trivial, ⟨.inside true, rfl⟩⟩, trivial⟩
  · rw [Module.safeAccept_iff_exitOK]
    rintro ⟨⟨⟩, guarantee⟩
    have reaches : ((internal false).play ()).Reach (.inside false) (.inside true) :=
      LTS.Reach.single (a := ()) ⟨rfl, trivial, rfl⟩
    have bad : true = false ∨ false = true := (guarantee (.inside true) reaches).1.1
    exact bad.elim (fun contradiction => Bool.noConfusion contradiction)
      (fun contradiction => Bool.noConfusion contradiction)

-- The selected command has at most one reply, independent of its legality.
private def singleReply (permitted : Bool) (reply : Option (Position Unit Bool Bool)) :
    Module Unit Bool where
  State := Unit
  Command := Unit
  Terminal := Bool
  Policy := Unit
  entry _ := ()
  choose _ _ := ()
  legal _ _ := permitted = true
  row _ _ target := reply = some target
  safe _ := True
  acceptTerminal reason := reason = true
  safeHandoff exit := exit = true

private theorem singleReply_safeAccept_iff (permitted : Bool) (reply : Option (Position Unit Bool Bool)) :
    (singleReply permitted reply).SafeAccept () (fun _ => true) (deliverShared .awaiting) (verdict true) ↔
      permitted = true ∧ ∃ target, reply = some target ∧ (singleReply permitted reply).GoodCut () target := by
  rw [Module.safeAccept_iff_exitOK]
  constructor
  · rintro ⟨⟨⟩, accepts⟩
    obtain ⟨_, legal, target, row⟩ := (accepts (.inside ()) (.refl _ _)).1
    have reached : ((singleReply permitted reply).play ()).Reach (.inside ()) target :=
      LTS.Reach.single (a := ()) ⟨rfl, legal, row⟩
    exact ⟨legal, target, row, (accepts target reached).1⟩
  · rintro ⟨legal, target, row, good⟩
    refine ⟨(), fun cut reached => ⟨?_, ?_⟩⟩
    · cases reached with
      | refl => exact ⟨trivial, legal, target, row⟩
      | @tail before cut _ step =>
        obtain ⟨_, edge⟩ := step
        cases before with
        | inside _ =>
          have same : target = cut := Option.some.inj (row.symm.trans edge.2.2)
          exact same ▸ good
        | terminal _ | handoff _ => exact False.elim edge
    · cases cut with
      | inside _ | terminal _ => trivial
      | handoff exit =>
        exact (Client.mustPass_halt_iff (I := shared) (view := Phase.awaiting) (fun _ => true) exit true).2 rfl

/-- With a passing client, the selected command and its reached reply still
have to satisfy the module's own checks. -/
theorem single_reply_safety_controls :
    let accepts (permitted : Bool) (reply : Option (Position Unit Bool Bool)) :=
      (singleReply permitted reply).SafeAccept () (fun _ => true) (deliverShared .awaiting) (verdict true)
    (verdict true).Filter (fun _ => true) (deliverShared .awaiting) false ∧
      ¬ accepts false (some (.handoff true)) ∧
      ¬ accepts true none ∧
      ¬ accepts true (some (.handoff false)) ∧
      ¬ accepts true (some (.terminal false)) ∧
      accepts true (some (.handoff true)) ∧
      accepts true (some (.terminal true)) := by
  dsimp only
  refine ⟨(Client.mustPass_halt_iff (I := shared) (view := Phase.awaiting) _ false true).2 rfl,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro illegal
    exact Bool.noConfusion ((singleReply_safeAccept_iff _ _).1 illegal).1
  · intro blocked
    obtain ⟨_, _, row, _⟩ := (singleReply_safeAccept_iff _ _).1 blocked
    cases row
  · intro unsafeHandoff
    obtain ⟨_, _, row, safe⟩ := (singleReply_safeAccept_iff _ _).1 unsafeHandoff
    cases row
    exact Bool.noConfusion safe
  · intro rejectedTerminal
    obtain ⟨_, _, row, accepted⟩ := (singleReply_safeAccept_iff _ _).1 rejectedTerminal
    cases row
    exact Bool.noConfusion accepted
  · exact (singleReply_safeAccept_iff _ _).2 ⟨rfl, _, rfl, rfl⟩
  · exact (singleReply_safeAccept_iff _ _).2 ⟨rfl, _, rfl, rfl⟩

end Minerva.Transition.TypedExitTestingExamples

/-- info: 'Minerva.Transition.TypedExitTestingExamples.one_coupon_realizes_bit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.TypedExitTestingExamples.one_coupon_realizes_bit

/-- info: 'Minerva.Transition.TypedExitTestingExamples.one_coupon_separates_points' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.TypedExitTestingExamples.one_coupon_separates_points

/-- info: 'Minerva.Transition.TypedExitTestingExamples.one_coupon_cannot_realize_both' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.TypedExitTestingExamples.one_coupon_cannot_realize_both

/-- info: 'Minerva.Transition.TypedExitTestingExamples.two_coupons_realize_both' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.TypedExitTestingExamples.two_coupons_realize_both

/-- info: 'Minerva.Transition.TypedExitTestingExamples.no_coupon_cannot_realize_both' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.TypedExitTestingExamples.no_coupon_cannot_realize_both

/-- info: 'Minerva.Transition.TypedExitTestingExamples.public_bit_requires_admitted_dispatch' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.TypedExitTestingExamples.public_bit_requires_admitted_dispatch

/-- info: 'Minerva.Transition.TypedExitTestingExamples.opaque_handoff_loses_full_guarantee' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.TypedExitTestingExamples.opaque_handoff_loses_full_guarantee

/-- info: 'Minerva.Transition.TypedExitTestingExamples.affine_probe_separates_handoffs' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.TypedExitTestingExamples.affine_probe_separates_handoffs

/-- info: 'Minerva.Transition.TypedExitTestingExamples.shared_response_cannot_accept_mixed_only' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.TypedExitTestingExamples.shared_response_cannot_accept_mixed_only

/-- info: 'Minerva.Transition.TypedExitTestingExamples.demonic_same_response_has_passing_and_failing_runs' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.TypedExitTestingExamples.demonic_same_response_has_passing_and_failing_runs

/-- info: 'Minerva.Transition.TypedExitTestingExamples.source_terminal_uses_declared_convention' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.TypedExitTestingExamples.source_terminal_uses_declared_convention

/-- info: 'Minerva.Transition.TypedExitTestingExamples.safe_nonexit_and_unsafe_prefix' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.TypedExitTestingExamples.safe_nonexit_and_unsafe_prefix

/-- info: 'Minerva.Transition.TypedExitTestingExamples.single_reply_safety_controls' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.TypedExitTestingExamples.single_reply_safety_controls
