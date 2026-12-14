import Minerva.Transition.FeedbackHandoff

set_option autoImplicit false

/-!
# Controls for recurrent typed handoffs

Two completed deliveries lead to a common-view commit. Pairwise projections,
conditional marginals, and the existence of safe singleton choices all agree.
Only the original can choose one safe action at each delivered view.
-/

namespace Minerva.Transition.FeedbackHandoffExamples

open MinervaOrder.Spine (LTS)

namespace Parity

inductive Version
  | original
  | replacement

structure LoadState where
  tag : Bool
  left : Bool
  right : Bool

/-- Load is the only row-table difference. Both versions complete both deliveries. -/
def LoadState.Allowed (version : Version) (state : LoadState) : Prop :=
  match version with
  | .original => state.tag = Bool.xor state.left state.right
  | .replacement => True

inductive Pair
  | tagLeft
  | tagRight
  | registers

def Pair.project (pair : Pair) (state : LoadState) : Bool × Bool :=
  match pair with
  | .tagLeft => (state.tag, state.left)
  | .tagRight => (state.tag, state.right)
  | .registers => (state.left, state.right)

/-- The exact two-coordinate images of the first exit relation are identical. -/
theorem load_pair_images_agree (pair : Pair) (value : Bool × Bool) :
    (∃ state, state.Allowed .original ∧ pair.project state = value) ↔
    (∃ state, state.Allowed .replacement ∧ pair.project state = value) := by
  constructor
  · rintro ⟨state, _, projects⟩
    exact ⟨state, trivial, projects⟩
  · rintro _
    obtain ⟨a, b⟩ := value
    cases pair with
    | tagLeft =>
      refine ⟨⟨a, b, Bool.xor a b⟩, ?_, rfl⟩
      cases a <;> cases b <;> rfl
    | tagRight =>
      refine ⟨⟨a, Bool.xor a b, b⟩, ?_, rfl⟩
      cases a <;> cases b <;> rfl
    | registers => exact ⟨⟨Bool.xor a b, a, b⟩, rfl, rfl⟩

/-- The recorded events include the controller's own variable command, Commit.
Load, Publish and Cycle have only one command each. -/
inductive Event
  | loaded
  | published (tag : Bool)
  | committed (guess : Bool)
  | cycled

abbrev History := List Event
abbrev Policy := History → Bool

inductive Cut
  | load
  | publish (state : LoadState)
  | commit (left right : Bool)
  | cycle
  | bad

abbrev Config := Cut × History

def root : Config := (.load, [])

def seen (tag : Bool) : History := [.published tag, .loaded]

def CommitSafe (left right guess : Bool) : Prop :=
  left = false ∨ guess = Bool.xor left right

/-- Publish reveals the tag and carries both registers forward. A mismatching
commit crosses a bad cut. Safe commits enter a common recurrent tail. -/
inductive Segment (version : Version) (policy : Policy) : Config → Config → Prop
  | load {history : History} {state : LoadState} : state.Allowed version →
      Segment version policy (.load, history) (.publish state, .loaded :: history)
  | publish {history : History} {state : LoadState} :
      Segment version policy (.publish state, history)
        (.commit state.left state.right, .published state.tag :: history)
  | commit {history : History} {left right : Bool} :
      CommitSafe left right (policy history) →
      Segment version policy (.commit left right, history)
        (.cycle, .committed (policy history) :: history)
  | fail {history : History} {left right : Bool} :
      ¬ CommitSafe left right (policy history) →
      Segment version policy (.commit left right, history) (.bad, history)
  | cycle {history : History} :
      Segment version policy (.cycle, history) (.cycle, .cycled :: history)

def system (version : Version) (policy : Policy) : LTS Config Unit :=
  ⟨fun source _ target => Segment version policy source target⟩

/-- Every required action has an actual row, including a bad row when the
selected commit fails. -/
theorem live_cut_has_row (version : Version) (policy : Policy) (source : Config)
    (live : source.1 ≠ .bad) :
    ∃ target, (system version policy).step source () target := by
  obtain ⟨cut, history⟩ := source
  cases cut with
  | load =>
    have allowed : LoadState.Allowed version ⟨false, false, false⟩ := by
      cases version
      · rfl
      · trivial
    exact ⟨_, .load allowed⟩
  | publish _ => exact ⟨_, .publish⟩
  | commit left right =>
    let check : Decidable (CommitSafe left right (policy history)) :=
      inferInstanceAs (Decidable (left = false ∨ policy history = Bool.xor left right))
    cases check with
    | isFalse rejected => exact ⟨_, .fail rejected⟩
    | isTrue accepts => exact ⟨_, .commit accepts⟩
  | cycle => exact ⟨_, .cycle⟩
  | bad => exact (live rfl).elim

def Posterior (version : Version) (tag left right : Bool) : Prop :=
  LoadState.Allowed version ⟨tag, left, right⟩

/-- This posterior is exactly the finite image of the two actual deliveries.
The policy receives their shared delivered tag. -/
theorem posterior_iff_two_deliveries (version : Version) (policy : Policy)
    (tag left right : Bool) :
    Posterior version tag left right ↔
      (system version policy).Path [(), ()] root (.commit left right, seen tag) := by
  constructor
  · intro allowed
    exact .cons (.load allowed) (.cons .publish (.nil _))
  · intro path
    cases path with
    | cons load tail =>
      cases tail with
      | cons publish last =>
        cases last
        cases load
        rename_i state allowed
        cases state
        cases publish
        exact allowed

/-- Even conditional on the tag of the second delivery, both hidden register
marginals are full in both versions. -/
theorem posterior_marginals_full (version : Version) (tag bit : Bool) :
    (∃ right, Posterior version tag bit right) ∧
    (∃ left, Posterior version tag left bit) := by
  refine ⟨⟨Bool.xor tag bit, ?_⟩, ⟨Bool.xor tag bit, ?_⟩⟩ <;>
    cases version <;> cases tag <;> cases bit <;> first | rfl | trivial

/-- Each hidden state has a safe singleton choice. Each action has a safe
witness in each posterior. A uniform action would have to be safe at
every state in that posterior. -/
theorem singleton_and_action_witnesses (version : Version) (tag : Bool) :
    (∀ left right, Posterior version tag left right → ∃ guess, CommitSafe left right guess) ∧
    (∀ guess, ∃ left right, Posterior version tag left right ∧ CommitSafe left right guess) := by
  refine ⟨fun left right _ => ⟨Bool.xor left right, Or.inr rfl⟩, ?_⟩
  intro guess
  refine ⟨false, tag, ?_, Or.inl rfl⟩
  cases version <;> cases tag <;> first | rfl | trivial

private theorem loses_on_row (guess : Bool) : ¬ CommitSafe true guess guess := by
  unfold CommitSafe
  cases guess <;> decide

def SafeFrom (version : Version) (policy : Policy) (source : Config) : Prop :=
  ∀ history, ¬ (system version policy).Reach source (.bad, history)

private def guessFromTag : Policy
  | .published tag :: _ => tag
  | _ => false

private def preservesParity : Config → Prop
  | (.publish state, _) => state.Allowed .original
  | (.commit left right, history) => guessFromTag history = Bool.xor left right
  | (.bad, _) => False
  | _ => True

theorem original_wins : ∃ policy, SafeFrom .original policy root := by
  refine ⟨guessFromTag, fun history => LTS.not_reach_of_invariant
    (T := system .original guessFromTag) (I := preservesParity) trivial ?_ (fun bad => bad)⟩
  intro source label target holds step
  cases step with
  | load allowed => exact allowed
  | publish => exact holds
  | commit => trivial
  | fail rejected => exact rejected (Or.inr holds)
  | cycle => trivial

/-- Even a controller with arbitrary history memory chooses one guess after
the common two-delivery prefix. The replacement has an authentic Load row for
which that very guess reaches the first bad cut. -/
theorem replacement_has_bad_prefix (policy : Policy) :
    (system .replacement policy).Path [(), (), ()] root (.bad, seen false) := by
  let guess := policy (seen false)
  have prepare : Segment .replacement policy root (.publish ⟨false, true, guess⟩, [.loaded]) :=
    .load trivial
  exact .cons prepare (.cons .publish (.cons (.fail (loses_on_row guess)) (.nil _)))

theorem replacement_loses : ¬ ∃ policy, SafeFrom .replacement policy root := by
  rintro ⟨policy, safe⟩
  exact safe _ (replacement_has_bad_prefix policy).reach

/-- From a singleton initial commitment (whose prior is declared), its one
safe choice also wins the entire recurrent tail. -/
theorem every_commit_singleton_wins (version : Version) (left right : Bool)
    (history : History) :
    ∃ policy, SafeFrom version policy (.commit left right, history) := by
  let policy : Policy := fun _ => Bool.xor left right
  let invariant : Config → Prop := fun target =>
    target.1 = .commit left right ∨ target.1 = .cycle
  refine ⟨policy, fun trace => LTS.not_reach_of_invariant
    (T := system version policy) (I := invariant) (Or.inl rfl) ?_ ?_⟩
  · intro source label target holds step
    cases step with
    | load => cases holds <;> contradiction
    | publish => cases holds <;> contradiction
    | commit => exact Or.inr rfl
    | fail rejected =>
      rcases holds with eq | eq
      · cases eq
        exact (rejected (Or.inr rfl)).elim
      · contradiction
    | cycle => exact Or.inr rfl
  · rintro (eq | eq) <;> contradiction

/-- Load transfers the newly chosen frame. Publish returns its tag and
the wiring retains the actual publishing entrance's two registers. -/
inductive Handoff
  | loaded (state : LoadState)
  | published (tag : Bool)
  | committed (guess : Bool)
  | cycled

def Handoff.event : Handoff → Event
  | .loaded _ => .loaded
  | .published tag => .published tag
  | .committed guess => .committed guess
  | .cycled => .cycled

def Handoff.successor : Handoff → Cut → Option Cut
  | .loaded state, .load => some (.publish state)
  | .published _, .publish state => some (.commit state.left state.right)
  | .committed _, .commit _ _ => some .cycle
  | .cycled, .cycle => some .cycle
  | _, _ => none

private def completedRow (v : Version) (guess : Bool) (p : Cut) (exit : Handoff) : Prop :=
  ∃ dst, exit.successor p = some dst ∧ Segment v (fun _ => guess) (p, []) (dst, [exit.event])

private theorem handoff_of_segment {v : Version} {guess : Bool} {p dst : Cut} {o : Event}
    (row : Segment v (fun _ => guess) (p, []) (dst, [o])) :
    ∃ e : Handoff, e.event = o ∧ e.successor p = some dst := by
  cases row with
  | load => exact ⟨.loaded _, rfl, rfl⟩
  | publish => exact ⟨.published _, rfl, rfl⟩
  | commit => exact ⟨.committed _, rfl, rfl⟩
  | cycle => exact ⟨.cycled, rfl, rfl⟩

/-- Each visit takes an existing parity segment. Only Commit reads the selected
Bool. A failed commit reaches
a rejected private terminal without updating the public history. -/
def visit (version : Version) : TypedExitTesting.Module Cut Handoff where
  State := Cut
  Command := Bool
  Terminal := Unit
  Policy := Bool
  entry := id
  choose guess _ := guess
  legal _ _ := True
  row p guess dst := match dst with
    | .inside _ => False
    | .handoff e => completedRow version guess p e
    | .terminal () => Segment version (fun _ => guess) (p, []) (.bad, [])
  safe _ := True
  safeHandoff _ := True
  acceptTerminal _ := False

def delivery : FeedbackHandoff.Wiring Cut Handoff History Event where
  next h o := o :: h
  safeEntry _ _ := True
  row _ p e o dst := e.event = o ∧ e.successor p = some dst
  safeRow _ _ _ _ _ := True

def rooted (q : History) (p : Cut) : Prop := q = [] ∧ p = .load

private def privateShape (version : Version) (guess : Bool) (p : Cut)
    (dst : (visit version).Cut) : Prop :=
  match dst with
  | .inside p' => p' = p
  | .handoff e => completedRow version guess p e
  | .terminal _ => Segment version (fun _ => guess) (p, []) (.bad, [])

private theorem private_cut (version : Version) (guess : Bool) (p : Cut)
    (dst : (visit version).Cut) (reached : ((visit version).play guess).Reach (.inside p) dst) :
    privateShape version guess p dst := by
  induction reached with
  | refl => rfl
  | @tail before after _ step ih =>
    obtain ⟨cmd, step⟩ := step
    cases before with
    | handoff _ => exact False.elim step
    | terminal _ => exact False.elim step
    | inside src =>
      change src = p at ih
      subst src
      obtain ⟨rfl, _, row⟩ := step
      cases after with
      | inside _ => exact False.elim row
      | terminal reason => cases reason; exact row
      | handoff _ => exact row

private theorem feedback_post_iff (v : Version) (guess : Bool) (h : History) (B : Cut → Prop)
    (o : Event) (p' : Cut) :
    FeedbackHandoff.Post (visit v) delivery guess h B o p' ↔
      ∃ p, B p ∧ Segment v (fun _ => guess) (p, []) (p', [o]) := by
  constructor
  · rintro ⟨p, e, member, reached, event, succ⟩
    obtain ⟨dst, target, row⟩ := private_cut v guess p (.handoff e) reached
    obtain rfl := Option.some.inj (target.symm.trans succ)
    exact ⟨p, member, event ▸ row⟩
  · rintro ⟨p, member, row⟩
    obtain ⟨e, event, succ⟩ := handoff_of_segment row
    exact ⟨p, e, member, LTS.Reach.single (a := guess)
      ⟨rfl, trivial, p', succ, event ▸ row⟩, event, succ⟩

/-- From the single Load root, the generic two-delivery posterior consists
exactly of the Commit entrances with the allowed joint register pair. -/
theorem feedback_posterior_iff (version : Version) (select : Policy) (tag : Bool) (dst : Cut) :
    FeedbackHandoff.posterior (visit version) delivery select [] (rooted [])
      [.loaded, .published tag] dst ↔
    ∃ left right, dst = .commit left right ∧ Posterior version tag left right := by
  change FeedbackHandoff.Post _ _ _ _ (FeedbackHandoff.Post _ _ _ _ _ _) _ _ ↔ _
  rw [feedback_post_iff]
  constructor
  · rintro ⟨mid, first, last⟩
    obtain ⟨p, ⟨_, rfl⟩, load⟩ := (feedback_post_iff ..).1 first
    cases load with
    | load allowed =>
      rename_i state
      cases state
      cases last
      exact ⟨_, _, rfl, allowed⟩
  · rintro ⟨left, right, rfl, allowed⟩
    let state : LoadState := ⟨tag, left, right⟩
    exact ⟨.publish state,
      (feedback_post_iff ..).2 ⟨.load, ⟨rfl, rfl⟩, .load allowed⟩, .publish⟩

/-- Picking a tag producer and a register owner independently from the actual
one-delivery posterior fabricates a Commit entrance under the original table. -/
theorem independent_publish_fabricates (select : Policy) :
    let prior := FeedbackHandoff.Post (visit .original) delivery (select []) [] (rooted []) .loaded
    (∃ producer owner e, prior producer ∧ prior owner ∧
      FeedbackHandoff.Exits (visit .original) (select [.loaded]) producer e ∧
      delivery.row [.loaded] owner e (.published false) (.commit true false)) ∧
    ¬ FeedbackHandoff.posterior (visit .original) delivery select [] (rooted [])
      [.loaded, .published false] (.commit true false) := by
  constructor
  · refine ⟨.publish ⟨false, false, false⟩, .publish ⟨true, true, false⟩, .published false,
      (feedback_post_iff ..).2 ⟨.load, ⟨rfl, rfl⟩, .load rfl⟩,
      (feedback_post_iff ..).2 ⟨.load, ⟨rfl, rfl⟩, .load rfl⟩, ?_, rfl, rfl⟩
    exact LTS.Reach.single (a := select [.loaded]) ⟨rfl, trivial, _, rfl, Segment.publish⟩
  · intro reached
    obtain ⟨left, right, eq, allowed⟩ := (feedback_posterior_iff ..).1 reached
    cases eq
    exact Bool.noConfusion allowed

/-- Even with the entire delivery history, the chosen guess is shared across
the mixed posterior. A compatible private commit then reaches the bad terminal. -/
theorem feedback_replacement_loses :
    ¬ ∃ select : Policy, FeedbackHandoff.SafeFrom (visit .replacement) delivery select rooted := by
  rintro ⟨select, safe⟩
  let guess := select (seen false)
  have post := (feedback_posterior_iff .replacement select false (.commit true guess)).2
    ⟨true, guess, rfl, trivial⟩
  obtain ⟨p, ⟨_, rfl⟩, path⟩ := (FeedbackHandoff.posterior_iff_path ..).1 post
  have audit := safe [] .load ⟨rfl, rfl⟩ _ path.reach
  have failed : ((visit .replacement).play guess).Reach (.inside (.commit true guess)) (.terminal ()) :=
    LTS.Reach.single (a := guess) ⟨rfl, trivial, Segment.fail (loses_on_row guess)⟩
  exact audit.2.1 _ failed

private theorem original_has_exit (p : Cut) (h : History) (member : preservesParity (p, h)) :
    ∃ e, (visit .original).row p (guessFromTag h) (.handoff e) := by
  cases p with
  | load => exact ⟨.loaded ⟨false, false, false⟩, _, rfl, Segment.load rfl⟩
  | publish state => exact ⟨.published state.tag, _, rfl, Segment.publish⟩
  | commit left right => exact ⟨.committed (guessFromTag h), _, rfl, Segment.commit (Or.inr member)⟩
  | cycle => exact ⟨.cycled, _, rfl, Segment.cycle⟩
  | bad => exact False.elim member

/-- The original preserves parity behind the public tag. Its one public tag
selector safely completes every commit and every subsequent cycle. -/
theorem feedback_original_wins :
    ∃ select : Policy, FeedbackHandoff.SafeFrom (visit .original) delivery select rooted := by
  refine ⟨guessFromTag, (FeedbackHandoff.safeFrom_iff_invariant ..).2
    ⟨fun h p => preservesParity (p, h), ?_, ?_, ?_⟩⟩
  · rintro _ _ ⟨rfl, rfl⟩
    trivial
  · intro h p member
    refine ⟨trivial, ?_, ?_⟩
    · intro cut reached
      have shape := private_cut .original (guessFromTag h) p cut reached
      cases cut with
      | inside state =>
        change state = p at shape
        subst state
        obtain ⟨e, row⟩ := original_has_exit p h member
        exact ⟨trivial, trivial, .handoff e, row⟩
      | handoff e => trivial
      | terminal reason =>
        change Segment .original (fun _ => guessFromTag h) (p, []) (.bad, []) at shape
        cases shape with
        | fail rejected => exact rejected (Or.inr member)
    · intro e exited
      obtain ⟨dst, succ, _⟩ := private_cut .original _ p (.handoff e) exited
      exact ⟨⟨e.event, dst, rfl, succ⟩, fun _ _ _ => trivial⟩
  · intro h p o p' member post
    obtain ⟨_, rfl, row⟩ := (feedback_post_iff ..).1 post
    cases row with
    | load allowed => exact allowed
    | publish => exact member
    | commit => trivial
    | cycle => trivial

end Parity

namespace ThreeFrames

inductive Frame
  | first
  | second
  | third
  deriving DecidableEq

/-- The controller has one common initial view. Each required action has one
row, safe at exactly the frames other than the action's own index. -/
theorem pairs_have_uniform_choices :
    (∀ left right : Frame, ∃ choice : Frame, choice ≠ left ∧ choice ≠ right) ∧
    ¬ (∃ choice : Frame, ∀ hidden : Frame, choice ≠ hidden) := by
  constructor
  · intro left right
    cases left <;> cases right <;>
      first
      | exact ⟨.first, by decide, by decide⟩
      | exact ⟨.second, by decide, by decide⟩
      | exact ⟨.third, by decide, by decide⟩
  · rintro ⟨choice, safe⟩
    exact safe choice rfl

end ThreeFrames

namespace StrongerEnvelope

open FeedbackHandoff
open TypedExitTesting (Client Module Test Interface Delivery Realizable)

/-- Two concrete exits share the stamped view. The plain view hides the
distinction between a safe and an unsafe Cycle. -/
inductive Outcome
  | stampedOld
  | stampedNew
  | plainSafe
  | plainBad
  deriving DecidableEq

def stamp : Outcome → Bool
  | .stampedOld | .stampedNew => true
  | .plainSafe | .plainBad => false

private abbrev tests : Interface where
  View := Bool
  State _ := Outcome
  Command _ := Empty
  Response command := nomatch command
  next {_} {command} _ := nomatch command
  Terminal := Empty
  row _ command _ := nomatch command
  total _ command := nomatch command

private def deliver : Delivery tests Outcome := fun e => ⟨stamp e, e⟩

private def convention : Empty → Bool := Empty.elim

private def admitted (_ : Test tests) : Prop := True

private def stampTest : Test tests := ⟨0, fun view => .halt view⟩

def Filter (e : Outcome) : Prop := stamp e = true

private theorem stampTest_filter :
    Realizable admitted convention deliver Filter :=
  ⟨stampTest, trivial, fun e =>
    (Client.mustPass_halt_iff (I := tests) (depth := 0) convention e (stamp e)).symm⟩

private theorem client_same_view {depth : Nat} {view : Bool}
    (client : Client tests depth view) (a b : Outcome) :
    client.MustPass convention a ↔ client.MustPass convention b := by
  refine Client.casesOn (motive := fun n v (program : Client tests n v) =>
    program.MustPass convention a ↔ program.MustPass convention b) client ?_ ?_
  · intro _ _ _
    simp only [Client.mustPass_halt_iff]
  · intro _ _ command _
    cases command

private theorem test_same_stamp (test : Test tests) (a b : Outcome) (same : stamp a = stamp b) :
    test.Filter convention deliver a ↔ test.Filter convention deliver b := by
  change (test.client (stamp a)).MustPass convention a ↔
    (test.client (stamp b)).MustPass convention b
  rw [same]
  exact client_same_view _ a b

/-- A plain-safe entrance requires the old stamp. The frame rules out
a new stamp at precisely that entrance. -/
def Compatible (entrance exit : Outcome) : Prop :=
  entrance = .plainSafe → exit ≠ .stampedNew

private def chosenExit (outcome entrance : Outcome) : Outcome :=
  if entrance = .plainSafe then .stampedOld else outcome

/-- Prepare always completes. One policy works at every entrance, while
the row itself respects the actual frame. -/
def reply (outcome : Outcome) : Module Outcome Outcome where
  State := Outcome
  Command := Unit
  Terminal := Empty
  Policy := Unit
  entry := id
  choose _ _ := ()
  legal _ _ := True
  row entrance _ cut := cut = .handoff (chosenExit outcome entrance)
  safe _ := True
  acceptTerminal := Empty.elim
  safeHandoff _ := True

private theorem reaches_reply_or_entry (outcome entrance : Outcome)
    (cut : (reply outcome).Cut)
    (path : ((reply outcome).play ()).Reach (.inside ((reply outcome).entry entrance)) cut) :
    cut = .inside entrance ∨ cut = .handoff (chosenExit outcome entrance) := by
  induction path with
  | refl => exact Or.inl rfl
  | tail _ move ih =>
    obtain ⟨_, row⟩ := move
    rcases ih with rfl | rfl
    · exact Or.inr row.2.2
    · exact False.elim row

private theorem completes_reply (outcome entrance : Outcome) :
    Exits (reply outcome) () entrance (chosenExit outcome entrance) :=
  LTS.Reach.single (a := ()) ⟨rfl, trivial, rfl⟩

private theorem exits_iff (outcome entrance exit : Outcome) :
    Exits (reply outcome) () entrance exit ↔ exit = chosenExit outcome entrance := by
  constructor
  · intro reached
    rcases reaches_reply_or_entry outcome entrance (.handoff exit) reached with eq | eq
    · contradiction
    · cases eq
      rfl
  · intro eq
    subst exit
    exact completes_reply outcome entrance

private theorem guarantees_iff (outcome entrance : Outcome) (accept : Outcome → Prop) :
    (reply outcome).ExitOKWith () entrance accept ↔ accept (chosenExit outcome entrance) := by
  constructor
  · intro enforces
    exact (enforces (.handoff (chosenExit outcome entrance)) (completes_reply outcome entrance)).2
  · intro accepts cut reached
    rcases reaches_reply_or_entry outcome entrance cut reached with rfl | rfl
    · exact ⟨⟨trivial, trivial, ⟨.handoff (chosenExit outcome entrance), rfl⟩⟩, trivial⟩
    · exact ⟨trivial, accepts⟩

/-- Cycle is the required transfer after each completed Prepare. It preserves
the fixed inventory, stores the mode in the next entrance, and sends the
stamp. A plain-bad mode or an incompatible transfer crosses a bad cut. -/
def wiring : Wiring Outcome Outcome Bool Bool where
  next _ observation := observation
  safeEntry _ p := p ≠ .plainBad
  row _ _ exit observation next := observation = stamp exit ∧ next = exit
  safeRow _ p exit _ _ := exit ≠ .plainBad ∧ Compatible p exit

def envelope (observation : Bool) (state : Outcome) : Prop :=
  if observation then Filter state else state = .plainSafe

def roots (observation : Bool) (state : Outcome) : Prop :=
  observation = true ∧ state = .stampedOld

/-- The full target includes every exit whose actual Cycle can return safely
to the envelope. -/
def Target (q : Bool) (p e : Outcome) : Prop :=
  TransferOK wiring q p e ∧
    ∀ o p', wiring.row q p e o p' → envelope (wiring.next q o) p'

private theorem target_iff (q : Bool) (p e : Outcome) :
    Target q p e ↔ e ≠ .plainBad ∧ Compatible p e := by
  constructor
  · intro target
    exact target.1.2 (stamp e) e ⟨rfl, rfl⟩
  · intro good
    refine ⟨⟨⟨stamp e, e, rfl, rfl⟩, fun _ _ _ => good⟩, ?_⟩
    intro o p' row
    obtain ⟨obsEq, stateEq⟩ := row
    subst o
    subst p'
    cases e with
    | stampedOld => rfl
    | stampedNew => rfl
    | plainSafe => rfl
    | plainBad => exact (good.1 rfl).elim

private theorem accepted_target (q : Bool) (p e : Outcome)
    (passes : Filter e) (paired : Compatible p e) : Target q p e := by
  refine (target_iff _ _ _).2 ⟨?_, paired⟩
  rintro rfl
  exact Bool.noConfusion passes

/-- At the stamped root, the admitted stamp test realizes a proper subset
of the safe target. The full target separates the two indistinguishable plain exits. -/
theorem strict_target (q : Bool) :
    (∀ e, Filter e → Target q .stampedOld e) ∧
    (Target q .stampedOld .plainSafe ∧ ¬ Filter .plainSafe) ∧
    ¬ Realizable admitted convention deliver (Target q .stampedOld) := by
  have plain : Target q .stampedOld .plainSafe :=
    (target_iff _ _ _).2 ⟨by decide, fun _ => by decide⟩
  refine ⟨?_, ⟨plain, fun h => Bool.noConfusion h⟩, ?_⟩
  · intro e stamped
    apply accepted_target q _ e stamped
    intro impossible
    cases impossible
  · rintro ⟨test, _, realizes⟩
    have passed := (test_same_stamp test .plainSafe .plainBad rfl).mp ((realizes _).mp plain)
    exact ((target_iff _ _ _).mp ((realizes _).mpr passed)).1 rfl

/-- The accepted new stamp requires the compatible-pair check at the plain-safe
entrance. The actual Prepare row there returns the old stamp. -/
theorem frame_excludes_passing_exit :
    Filter .stampedNew ∧ ¬ Compatible .plainSafe .stampedNew ∧
    ¬ TransferOK wiring false .plainSafe .stampedNew := by
  have notPaired : ¬ Compatible .plainSafe .stampedNew := fun paired => paired rfl rfl
  exact ⟨rfl, notPaired, fun transfer => notPaired (transfer.2 true .stampedNew ⟨rfl, rfl⟩).2⟩

private theorem chosen_stamp (outcome entrance : Outcome) (stamped : Filter outcome) :
    Filter (chosenExit outcome entrance) := by
  unfold chosenExit
  split
  · rfl
  · exact stamped

private theorem enforces_stamp (outcome : Outcome) (stamped : Filter outcome) (q : Bool) :
    JointWith (reply outcome) () (envelope q) Filter :=
  fun p _ => (guarantees_iff _ p _).2 (chosen_stamp outcome p stamped)

private theorem reply_respects_pairs (outcome : Outcome) (q : Bool) :
    RespectsPairs (reply outcome) () (envelope q) Compatible := by
  intro p e _ exited
  rw [(exits_iff _ _ _).mp exited]
  intro plain
  simp [chosenExit, plain]

private def certificate :
    EnvelopeCertificate (reply .stampedOld) wiring admitted convention deliver roots where
  env := envelope
  filter _ := Filter
  compatible _ := Compatible
  root_mem := by
    rintro _ _ ⟨rfl, rfl⟩
    rfl
  entry_safe := by
    intro q _ member
    rintro rfl
    cases q <;> contradiction
  measured q := ⟨stampTest_filter, ⟨(), enforces_stamp .stampedOld rfl q⟩⟩
  transfer q p e _ stamped paired := (accepted_target q p e stamped paired).1
  closed q p e o p' _ stamped paired row := (accepted_target q p e stamped paired).2 o p' row

private theorem both_stamped_signatures (q : Bool) (accept : Outcome → Prop)
    (signature : JointSignature (reply .stampedOld) (envelope q) admitted convention deliver accept) :
    JointSignature (reply .stampedNew) (envelope q) admitted convention deliver accept := by
  obtain ⟨⟨test, isAdmitted, realizes⟩, ⟨⟨⟩, enforces⟩⟩ := signature
  refine ⟨⟨test, isAdmitted, realizes⟩, ⟨(), ?_⟩⟩
  intro p member
  have oldAccepted := (guarantees_iff _ p _).1 (enforces p member)
  have same : stamp (chosenExit .stampedOld p) = stamp (chosenExit .stampedNew p) :=
    (chosen_stamp .stampedOld p rfl).trans (chosen_stamp .stampedNew p rfl).symm
  have newAccepted := (realizes _).mpr
    ((test_same_stamp test _ _ same).mp ((realizes _).mp oldAccepted))
  exact (guarantees_iff _ p _).2 newAccepted

/-- The typed stamp filter transports safety at every finite prefix of
recurrent Prepare/Cycle, including visits entered in a new hidden mode. -/
theorem recurrent_replacement_wins :
    ∃ select : Bool → Unit, SafeFrom (reply .stampedNew) wiring select roots := by
  exact transport_safety certificate both_stamped_signatures
    (fun q ⟨⟩ _ => reply_respects_pairs .stampedNew q)

/-- The concrete selector used at both observations is the unique Unit policy. -/
theorem stamped_policy_safe (outcome : Outcome) (stamped : Filter outcome) :
    SafeFrom (reply outcome) wiring (fun _ => ()) roots :=
  safeFrom_of_enforces certificate (fun _ => ()) (enforces_stamp outcome stamped)
    (reply_respects_pairs outcome)

private theorem post_iff_reply (outcome state : Outcome) :
    Post (reply outcome) wiring () true (roots true) true state ↔
      stamp outcome = true ∧ state = outcome := by
  constructor
  · rintro ⟨p, e, ⟨_, entered⟩, exited, stampRow, sameState⟩
    subst p
    have same : e = outcome := (exits_iff outcome .stampedOld e).mp exited
    rw [same] at stampRow sameState
    exact ⟨stampRow.symm, sameState⟩
  · rintro ⟨stamped, same⟩
    subst state
    exact ⟨.stampedOld, outcome, ⟨rfl, rfl⟩, completes_reply _ _, stamped.symm, rfl⟩

/-- The replacement's exact first posterior contains a newly reachable mode
and is a proper subset of the envelope maintained after that observation. -/
theorem strict_reached_envelope :
    let afterOld := Post (reply .stampedOld) wiring () true (roots true) true
    let afterNew := Post (reply .stampedNew) wiring () true (roots true) true
    (∀ p, afterNew p → envelope true p) ∧
    (afterNew .stampedNew ∧ ¬ afterOld .stampedNew) ∧
    (envelope true .stampedOld ∧ ¬ afterNew .stampedOld) := by
  dsimp only
  refine ⟨?_, ⟨(post_iff_reply _ _).2 ⟨rfl, rfl⟩, ?_⟩, ⟨rfl, ?_⟩⟩
  · intro p post
    exact post_mem_envelope certificate (fun start root => certificate.root_mem true start root)
      (enforces_stamp .stampedNew rfl true) (reply_respects_pairs .stampedNew true) post
  · intro post
    have same := ((post_iff_reply _ _).1 post).2
    contradiction
  · intro post
    have same := ((post_iff_reply _ _).1 post).2
    contradiction

/-- Both implementations can complete any finite number of cycles with
the same initial view and the same forced commands. -/
theorem arbitrarily_many_cycles (outcome : Outcome) (stamped : Filter outcome) (n : Nat) :
    (boundary (reply outcome) wiring (fun _ => ())).Path (List.replicate (n + 1) true)
      (true, .stampedOld) (true, outcome) := by
  let trace := boundary (reply outcome) wiring (fun _ => ())
  have row (p : Outcome) (notPlain : p ≠ .plainSafe) : trace.step (true, p) true (true, outcome) := by
    have returned : chosenExit outcome p = outcome := if_neg notPlain
    exact ⟨rfl, outcome, (exits_iff _ _ _).2 returned.symm, stamped.symm, rfl⟩
  have notPlain : outcome ≠ .plainSafe := by
    rintro rfl
    exact Bool.noConfusion stamped
  have cycles : ∀ count, trace.Path (List.replicate count true) (true, outcome) (true, outcome) := by
    intro count
    induction count with
    | zero => exact .nil _
    | succ _ ih => exact .cons (row outcome notPlain) ih
  exact .cons (row .stampedOld (by decide)) (cycles n)

private def blockedTransfer : Wiring Outcome Outcome Bool Bool :=
  { wiring with
    row := fun _ _ _ _ _ => False
    safeRow := fun _ _ _ _ _ => True }

private def adverseTransfer : Wiring Outcome Outcome Bool Bool :=
  { wiring with
    row := fun _ _ _ observation next =>
      observation = true ∧ (next = .stampedOld ∨ next = .stampedNew)
    safeRow := fun _ _ _ _ next => next = .stampedOld }

private theorem reached_transfer_ok (W : Wiring Outcome Outcome Bool Bool)
    (select : Bool → Unit) (safe : SafeFrom (reply .stampedOld) W select roots) :
    TransferOK W true .stampedOld .stampedOld := by
  have atRoot := safe true .stampedOld ⟨rfl, rfl⟩ _ (.refl _ _)
  apply atRoot.2.2
  rw [show select true = () from Subsingleton.elim _ _]
  exact completes_reply .stampedOld .stampedOld

/-- A completed private visit still fails safety when its required transfer is blocked. -/
theorem reached_handoff_requires_transfer (select : Bool → Unit) :
    ¬ SafeFrom (reply .stampedOld) blockedTransfer select roots := by
  intro safe
  obtain ⟨⟨_, _, row⟩, _⟩ := reached_transfer_ok blockedTransfer select safe
  exact row

/-- Both transfer rows give the same public observation. One safe row cannot
cover the other adverse row, even though the latter reaches a safe entrance. -/
theorem reached_handoff_requires_every_transfer (select : Bool → Unit) :
    adverseTransfer.row true .stampedOld .stampedOld true .stampedOld ∧
      adverseTransfer.safeRow true .stampedOld .stampedOld true .stampedOld ∧
      adverseTransfer.row true .stampedOld .stampedOld true .stampedNew ∧
      adverseTransfer.safeEntry true .stampedNew ∧
      ¬ SafeFrom (reply .stampedOld) adverseTransfer select roots := by
  refine ⟨⟨rfl, Or.inl rfl⟩, rfl, ⟨rfl, Or.inr rfl⟩, ?_, ?_⟩
  · intro bad
    cases bad
  · intro safe
    have bad := (reached_transfer_ok adverseTransfer select safe).2
      true .stampedNew ⟨rfl, Or.inr rfl⟩
    contradiction

end StrongerEnvelope

end Minerva.Transition.FeedbackHandoffExamples

/-- info: 'Minerva.Transition.FeedbackHandoffExamples.Parity.load_pair_images_agree' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FeedbackHandoffExamples.Parity.load_pair_images_agree

/-- info: 'Minerva.Transition.FeedbackHandoffExamples.Parity.live_cut_has_row' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FeedbackHandoffExamples.Parity.live_cut_has_row

/-- info: 'Minerva.Transition.FeedbackHandoffExamples.Parity.posterior_iff_two_deliveries' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FeedbackHandoffExamples.Parity.posterior_iff_two_deliveries

/-- info: 'Minerva.Transition.FeedbackHandoffExamples.Parity.posterior_marginals_full' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FeedbackHandoffExamples.Parity.posterior_marginals_full

/-- info: 'Minerva.Transition.FeedbackHandoffExamples.Parity.singleton_and_action_witnesses' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FeedbackHandoffExamples.Parity.singleton_and_action_witnesses

/-- info: 'Minerva.Transition.FeedbackHandoffExamples.Parity.original_wins' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FeedbackHandoffExamples.Parity.original_wins

/-- info: 'Minerva.Transition.FeedbackHandoffExamples.Parity.replacement_has_bad_prefix' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FeedbackHandoffExamples.Parity.replacement_has_bad_prefix

/-- info: 'Minerva.Transition.FeedbackHandoffExamples.Parity.replacement_loses' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FeedbackHandoffExamples.Parity.replacement_loses

/-- info: 'Minerva.Transition.FeedbackHandoffExamples.Parity.every_commit_singleton_wins' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FeedbackHandoffExamples.Parity.every_commit_singleton_wins

/-- info: 'Minerva.Transition.FeedbackHandoffExamples.Parity.feedback_posterior_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FeedbackHandoffExamples.Parity.feedback_posterior_iff

/-- info: 'Minerva.Transition.FeedbackHandoffExamples.Parity.independent_publish_fabricates' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FeedbackHandoffExamples.Parity.independent_publish_fabricates

/-- info: 'Minerva.Transition.FeedbackHandoffExamples.Parity.feedback_replacement_loses' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FeedbackHandoffExamples.Parity.feedback_replacement_loses

/-- info: 'Minerva.Transition.FeedbackHandoffExamples.Parity.feedback_original_wins' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FeedbackHandoffExamples.Parity.feedback_original_wins

/-- info: 'Minerva.Transition.FeedbackHandoffExamples.ThreeFrames.pairs_have_uniform_choices' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FeedbackHandoffExamples.ThreeFrames.pairs_have_uniform_choices

/-- info: 'Minerva.Transition.FeedbackHandoffExamples.StrongerEnvelope.strict_target' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FeedbackHandoffExamples.StrongerEnvelope.strict_target

/-- info: 'Minerva.Transition.FeedbackHandoffExamples.StrongerEnvelope.frame_excludes_passing_exit' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FeedbackHandoffExamples.StrongerEnvelope.frame_excludes_passing_exit

/-- info: 'Minerva.Transition.FeedbackHandoffExamples.StrongerEnvelope.recurrent_replacement_wins' depends on axioms: [propext,
 Classical.choice] -/
#guard_msgs in
#print axioms Minerva.Transition.FeedbackHandoffExamples.StrongerEnvelope.recurrent_replacement_wins

/-- info: 'Minerva.Transition.FeedbackHandoffExamples.StrongerEnvelope.stamped_policy_safe' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FeedbackHandoffExamples.StrongerEnvelope.stamped_policy_safe

/-- info: 'Minerva.Transition.FeedbackHandoffExamples.StrongerEnvelope.strict_reached_envelope' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FeedbackHandoffExamples.StrongerEnvelope.strict_reached_envelope

/-- info: 'Minerva.Transition.FeedbackHandoffExamples.StrongerEnvelope.arbitrarily_many_cycles' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FeedbackHandoffExamples.StrongerEnvelope.arbitrarily_many_cycles

/-- info: 'Minerva.Transition.FeedbackHandoffExamples.StrongerEnvelope.reached_handoff_requires_transfer' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FeedbackHandoffExamples.StrongerEnvelope.reached_handoff_requires_transfer

/-- info: 'Minerva.Transition.FeedbackHandoffExamples.StrongerEnvelope.reached_handoff_requires_every_transfer' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FeedbackHandoffExamples.StrongerEnvelope.reached_handoff_requires_every_transfer
