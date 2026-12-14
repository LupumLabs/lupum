import MinervaOrder.Spine

set_option autoImplicit false

/-!
# Typed exit tests for single-handoff safety

A client has a bounded tree of commands. The public view determines which commands
it can construct. Each continuing row pairs a delivered response with the actual
successor in that response's view. Source terminals have their own alphabet and no
client continuation. A declared command must have an actual row at every state in
its view. The supplied views and command types represent the authority needed for
each command. Initial dispatch and response branches are arbitrary Lean functions
of their declared views and responses and may be noncomputable. The restricted
signature takes a separate predicate specifying admitted tests. An executable
client language needs an interpretation whose image is that family, along with
correspondence for the actual rows and delivered states.

A module uses one policy from its supplied policy space. Its reachable private cuts
must be safe, with a legal selected command and at least one actual successor.
An explicit non-handoff terminal obeys a separate convention. The composite
attaches all client endings at the exact state delivered by each handoff. The
factorization uses reachability of finite prefixes, so an indefinitely internal
safe run is permitted. The suffix model assumes total atomic deliveries, a fresh
client, and a delivery map retaining everything that governs its future rows.

For finite alphabets the bounded trees are finite tests. The theorems also allow
infinite carriers and bounded-depth trees with infinitely many public branches.
The declarations take model rows and policy information as inputs.
-/

namespace Minerva.Transition.TypedExitTesting

open MinervaOrder.Spine (LTS)

universe u v w i

/-- A view includes the public data and authority inventory available at a decision.
The two row alternatives are a continuing delivery and a source terminal. -/
structure Interface where
  View : Type i
  State : View → Type i
  Command : View → Type i
  Response : {view : View} → Command view → Type i
  next : {view : View} → {command : Command view} → Response command → View
  Terminal : Type i
  row : {view : View} → State view → (command : Command view) →
    ((Σ response : Response command, State (next response)) ⊕ Terminal) → Prop
  total : ∀ {view : View} (state : State view) (command : Command view),
    ∃ result, row state command result

inductive Client (interface : Interface.{i}) : Nat → interface.View → Type i where
  | halt {depth : Nat} {view : interface.View} (pass : Bool) : Client interface depth view
  | act {depth : Nat} {view : interface.View} (command : interface.Command view)
      (branch : (response : interface.Response command) → Client interface depth (interface.next response)) :
      Client interface (depth + 1) view

inductive Ending (Terminal : Type i) : Type i where
  | verdict (pass : Bool)
  | source (reason : Terminal)

def Ending.Accepted {Terminal : Type i} (convention : Terminal → Bool) : Ending Terminal → Prop
  | .verdict pass => pass = true
  | .source reason => convention reason = true

namespace Client

variable {I : Interface.{i}} {depth : Nat} {view : I.View}

/-- The complete endings under all actual rows. Every occurrence of a response
selects the same child, even when the successors at that response differ. -/
def Ends : {depth : Nat} → {view : I.View} → Client I depth view → I.State view → Ending I.Terminal → Prop
  | _, _, .halt pass, _, ending => ending = .verdict pass
  | _, _, .act command branch, state, ending =>
      (∃ reason, I.row state command (.inr reason) ∧ ending = .source reason) ∨
      (∃ response successor, I.row state command (.inl ⟨response, successor⟩) ∧
        (branch response).Ends successor ending)

def MustPass (client : Client I depth view) (convention : I.Terminal → Bool)
    (state : I.State view) : Prop :=
  ∀ ending, client.Ends state ending → ending.Accepted convention

def MayPass (client : Client I depth view) (convention : I.Terminal → Bool)
    (state : I.State view) : Prop :=
  ∃ ending, client.Ends state ending ∧ ending.Accepted convention

theorem exists_ending (client : Client I depth view) (state : I.State view) :
    ∃ ending, client.Ends state ending := by
  induction client with
  | halt pass => exact ⟨.verdict pass, rfl⟩
  | act command branch ih =>
      obtain ⟨result, row⟩ := I.total state command
      rcases result with ⟨response, successor⟩ | reason
      · obtain ⟨ending, ends⟩ := ih response successor
        exact ⟨ending, Or.inr ⟨response, successor, row, ends⟩⟩
      · exact ⟨.source reason, Or.inl ⟨reason, row, rfl⟩⟩

theorem mustPass_implies_mayPass {client : Client I depth view} {convention : I.Terminal → Bool}
    {state : I.State view} (passes : client.MustPass convention state) :
    client.MayPass convention state := by
  obtain ⟨ending, ends⟩ := client.exists_ending state
  exact ⟨ending, ends, passes ending ends⟩

@[simp]
theorem mustPass_halt_iff (convention : I.Terminal → Bool) (state : I.State view) (pass : Bool) :
    (Client.halt (interface := I) (depth := depth) pass).MustPass convention state ↔ pass = true := by
  constructor
  · intro h
    exact h (.verdict pass) rfl
  · intro h ending ends
    change ending = .verdict pass at ends
    subst ending
    exact h

/-- The exact must predecessor tests every terminal and every actual successor,
with one continuation for each delivered response. -/
theorem mustPass_act_iff (convention : I.Terminal → Bool) (state : I.State view)
    (command : I.Command view)
    (branch : (response : I.Response command) → Client I depth (I.next response)) :
    (Client.act command branch).MustPass convention state ↔
      (∀ reason, I.row state command (.inr reason) → convention reason = true) ∧
      (∀ response successor, I.row state command (.inl ⟨response, successor⟩) →
        (branch response).MustPass convention successor) := by
  constructor
  · intro passes
    exact ⟨fun reason row => passes (.source reason) (Or.inl ⟨reason, row, rfl⟩),
      fun response successor row ending ends =>
        passes ending (Or.inr ⟨response, successor, row, ends⟩)⟩
  · intro ⟨terminal, continues⟩ ending ends
    change (∃ reason, I.row state command (.inr reason) ∧ ending = .source reason) ∨
      (∃ response successor, I.row state command (.inl ⟨response, successor⟩) ∧
        (branch response).Ends successor ending) at ends
    rcases ends with ⟨reason, row, rfl⟩ | ⟨response, successor, row, ends⟩
    · exact terminal reason row
    · exact continues response successor row ending ends

end Client

/-- Initial dispatch is an arbitrary function of the public view.
Every branch has a common depth bound. -/
structure Test (I : Interface.{i}) where
  depth : Nat
  client : (view : I.View) → Client I depth view

abbrev Delivery (I : Interface.{i}) (Exit : Type u) := Exit → (Σ view : I.View, I.State view)

def Test.Filter {I : Interface.{i}} {E : Type u} (test : Test I)
    (convention : I.Terminal → Bool) (deliver : Delivery I E) (exit : E) : Prop :=
  (test.client (deliver exit).1).MustPass convention (deliver exit).2

/-- One admitted test realizes the filter at every exit. For an interpreted client
language, admission can be the image of its interpretation into `Test I`. -/
def Realizable {I : Interface.{i}} {E : Type u} (admissible : Test I → Prop)
    (convention : I.Terminal → Bool) (deliver : Delivery I E) (filter : E → Prop) : Prop :=
  ∃ test, admissible test ∧ ∀ exit, filter exit ↔ test.Filter convention deliver exit

inductive Position (State Terminal : Type v) (Exit : Type u) : Type (max u v) where
  | inside (state : State)
  | terminal (reason : Terminal)
  | handoff (exit : Exit)

/-- A declared policy space can enforce restrictions on what the controller sees.
The private state can carry history when the selected policy needs it. -/
structure Module (Entrance Exit : Type u) where
  State : Type v
  Command : Type v
  Terminal : Type v
  Policy : Type v
  entry : Entrance → State
  choose : Policy → State → Command
  legal : State → Command → Prop
  row : State → Command → Position State Terminal Exit → Prop
  safe : State → Prop
  acceptTerminal : Terminal → Prop
  safeHandoff : Exit → Prop

namespace Module

variable {P E : Type u} {I : Interface.{i}} (M : Module.{u, v} P E)

abbrev Cut := Position M.State M.Terminal E

/-- Fix the policy first. Every actual row of each selected legal command is possible. -/
def play (policy : M.Policy) : LTS M.Cut M.Command where
  step
    | .inside state, command, target =>
        command = M.choose policy state ∧ M.legal state command ∧ M.row state command target
    | .terminal _, _, _ => False
    | .handoff _, _, _ => False

/-- A blocked or unauthorized choice fails at its private cut, including when it
has no successor in the labelled system. -/
def GoodCut (policy : M.Policy) : M.Cut → Prop
  | .inside state => M.safe state ∧ M.legal state (M.choose policy state) ∧
      ∃ target, M.row state (M.choose policy state) target
  | .terminal reason => M.acceptTerminal reason
  | .handoff exit => M.safeHandoff exit

def ExitOKWith (policy : M.Policy) (entrance : P) (filter : E → Prop) : Prop :=
  ∀ cut, (M.play policy).Reach (.inside (M.entry entrance)) cut →
    M.GoodCut policy cut ∧ match cut with
      | .handoff exit => filter exit
      | _ => True

/-- The full exit table admits predicates over the complete exit state. -/
def ExitOK (entrance : P) (filter : E → Prop) : Prop :=
  ∃ policy, M.ExitOKWith policy entrance filter

theorem exitOK_mono (entrance : P) {filter wider : E → Prop}
    (subset : ∀ exit, filter exit → wider exit) (accepts : M.ExitOK entrance filter) :
    M.ExitOK entrance wider := by
  obtain ⟨policy, accepts⟩ := accepts
  refine ⟨policy, fun cut reached => ⟨(accepts cut reached).1, ?_⟩⟩
  cases cut with
  | inside _ => trivial
  | terminal _ => trivial
  | handoff exit => exact subset exit (accepts (.handoff exit) reached).2

/-- Join the actual handoff to a complete client ending. The atomic suffix edge
uses the full delivered state and keeps every possible ending. -/
def withClient (policy : M.Policy) (deliver : Delivery I E) (test : Test I) :
    LTS (M.Cut ⊕ Ending I.Terminal) (Option M.Command) where
  step
    | .inl cut, some command, .inl target => (M.play policy).step cut command target
    | .inl (.handoff exit), none, .inr ending =>
        (test.client (deliver exit).1).Ends (deliver exit).2 ending
    | _, _, _ => False

theorem reach_withClient_iff (policy : M.Policy) (entrance : P)
    (deliver : Delivery I E) (test : Test I) (target : M.Cut ⊕ Ending I.Terminal) :
    (M.withClient policy deliver test).Reach (.inl (.inside (M.entry entrance))) target ↔
      match target with
      | .inl cut => (M.play policy).Reach (.inside (M.entry entrance)) cut
      | .inr ending => ∃ exit, (M.play policy).Reach (.inside (M.entry entrance)) (.handoff exit) ∧
          (test.client (deliver exit).1).Ends (deliver exit).2 ending := by
  constructor
  · intro reachable
    induction reachable with
    | refl => exact LTS.Reach.refl (M.play policy) _
    | @tail before target _ step ih =>
        obtain ⟨label, row⟩ := step
        cases before with
        | inr _ => cases label <;> cases target <;> cases row
        | inl cut =>
            cases target with
            | inl next =>
                cases label with
                | none => cases cut <;> cases row
                | some command => exact LTS.Reach.tail ih (a := command) row
            | inr ending =>
                cases label with
                | none =>
                    cases cut with
                    | inside _ => cases row
                    | terminal _ => cases row
                    | handoff exit => exact ⟨exit, ih, row⟩
                | some _ => cases cut <;> cases row
  · have lift : ∀ cut, (M.play policy).Reach (.inside (M.entry entrance)) cut →
        (M.withClient policy deliver test).Reach (.inl (.inside (M.entry entrance))) (.inl cut) := by
      intro cut reachable
      induction reachable with
      | refl => exact LTS.Reach.refl (M.withClient policy deliver test) _
      | tail _ step ih =>
          obtain ⟨command, row⟩ := step
          exact LTS.Reach.tail ih (a := some command) row
    cases target with
    | inl cut => exact lift cut
    | inr ending =>
        rintro ⟨exit, reached, ends⟩
        exact LTS.Reach.tail (lift (.handoff exit) reached) (a := none) ends

def SafeAcceptWith (policy : M.Policy) (entrance : P) (convention : I.Terminal → Bool)
    (deliver : Delivery I E) (test : Test I) : Prop :=
  ∀ target, (M.withClient policy deliver test).Reach (.inl (.inside (M.entry entrance))) target →
    match target with
    | .inl cut => M.GoodCut policy cut
    | .inr ending => ending.Accepted convention

def SafeAccept (entrance : P) (convention : I.Terminal → Bool)
    (deliver : Delivery I E) (test : Test I) : Prop :=
  ∃ policy, M.SafeAcceptWith policy entrance convention deliver test

/-- Fixed-policy factorization with private prefix safety and all legal suffix endings. -/
theorem safeAcceptWith_iff_exitOKWith (policy : M.Policy) (entrance : P)
    (convention : I.Terminal → Bool) (deliver : Delivery I E) (test : Test I) :
    M.SafeAcceptWith policy entrance convention deliver test ↔
      M.ExitOKWith policy entrance (test.Filter convention deliver) := by
  constructor
  · intro accepts cut reached
    have good := accepts (.inl cut) ((M.reach_withClient_iff policy entrance deliver test _).2 reached)
    refine ⟨good, ?_⟩
    cases cut with
    | inside _ => trivial
    | terminal _ => trivial
    | handoff exit =>
        exact fun ending ends => accepts (.inr ending)
          ((M.reach_withClient_iff policy entrance deliver test _).2 ⟨exit, reached, ends⟩)
  · intro guarantees target reached
    have parts := (M.reach_withClient_iff policy entrance deliver test target).1 reached
    cases target with
    | inl cut => exact (guarantees cut parts).1
    | inr ending =>
        obtain ⟨exit, reached, ends⟩ := parts
        exact (guarantees (.handoff exit) reached).2 ending ends

theorem safeAccept_iff_exitOK (entrance : P) (convention : I.Terminal → Bool)
    (deliver : Delivery I E) (test : Test I) :
    M.SafeAccept entrance convention deliver test ↔ M.ExitOK entrance (test.Filter convention deliver) :=
  exists_congr fun policy => M.safeAcceptWith_iff_exitOKWith policy entrance convention deliver test

def RestrictedSignature (entrance : P) (admissible : Test I → Prop) (convention : I.Terminal → Bool)
    (deliver : Delivery I E) (filter : E → Prop) : Prop :=
  Realizable admissible convention deliver filter ∧ M.ExitOK entrance filter

/-- Inclusion of the restricted tables is exactly preservation of one-handoff
safety feasibility against each fixed admitted test. Each module selects its own policy. -/
theorem restrictedSignature_iff_preserves (N : Module.{u, w} P E) (entrance : P)
    (admissible : Test I → Prop) (convention : I.Terminal → Bool) (deliver : Delivery I E) :
    (∀ filter, M.RestrictedSignature entrance admissible convention deliver filter →
      N.RestrictedSignature entrance admissible convention deliver filter) ↔
    (∀ test, admissible test → M.SafeAccept entrance convention deliver test →
      N.SafeAccept entrance convention deliver test) := by
  constructor
  · intro subset test admitted accepts
    have membership : M.RestrictedSignature entrance admissible convention deliver
        (test.Filter convention deliver) :=
      ⟨⟨test, admitted, fun _ => Iff.rfl⟩, (M.safeAccept_iff_exitOK entrance convention deliver test).1 accepts⟩
    exact (N.safeAccept_iff_exitOK entrance convention deliver test).2 (subset _ membership).2
  · rintro preserves filter ⟨⟨test, admitted, realizes⟩, guarantees⟩
    have tested := M.exitOK_mono entrance (fun exit => (realizes exit).1) guarantees
    have accepts := preserves test admitted ((M.safeAccept_iff_exitOK entrance convention deliver test).2 tested)
    have tested' := (N.safeAccept_iff_exitOK entrance convention deliver test).1 accepts
    exact ⟨⟨test, admitted, realizes⟩, N.exitOK_mono entrance (fun exit => (realizes exit).2) tested'⟩

end Module
end Minerva.Transition.TypedExitTesting

/-- info: 'Minerva.Transition.TypedExitTesting.Client.exists_ending' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.TypedExitTesting.Client.exists_ending

/-- info: 'Minerva.Transition.TypedExitTesting.Client.mustPass_implies_mayPass' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.TypedExitTesting.Client.mustPass_implies_mayPass

/-- info: 'Minerva.Transition.TypedExitTesting.Client.mustPass_halt_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.TypedExitTesting.Client.mustPass_halt_iff

/-- info: 'Minerva.Transition.TypedExitTesting.Client.mustPass_act_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.TypedExitTesting.Client.mustPass_act_iff

/-- info: 'Minerva.Transition.TypedExitTesting.Module.exitOK_mono' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.TypedExitTesting.Module.exitOK_mono

/-- info: 'Minerva.Transition.TypedExitTesting.Module.reach_withClient_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.TypedExitTesting.Module.reach_withClient_iff

/-- info: 'Minerva.Transition.TypedExitTesting.Module.safeAcceptWith_iff_exitOKWith' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.TypedExitTesting.Module.safeAcceptWith_iff_exitOKWith

/-- info: 'Minerva.Transition.TypedExitTesting.Module.safeAccept_iff_exitOK' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.TypedExitTesting.Module.safeAccept_iff_exitOK

/-- info: 'Minerva.Transition.TypedExitTesting.Module.restrictedSignature_iff_preserves' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.TypedExitTesting.Module.restrictedSignature_iff_preserves
