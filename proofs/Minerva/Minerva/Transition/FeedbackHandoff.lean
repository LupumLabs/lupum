import Minerva.Transition.TypedExitTesting

set_option autoImplicit false

/-!
# Typed handoffs in a recurrent serial context

A public controller memory `Q` is initialized by the declared root view and updated
by each delivered observation. The private entrance `P` includes the hidden frame.
At a visit, a selector uses only the public memory to install one private policy for
all compatible entrances. Wiring pairs a reached exit at its actual entrance with
each possible observation and successor. A complete finite prefix consists of
completed visits followed by a prefix of the current visit or a transfer.

The model requires the selector to know its initial public memory and every delivered
observation used to update it. The supplied private policy space and choice function must
respect the acting controller's own declared view, including its initialization. Between
a completed handoff and the next visit, every allowed execution of the wiring must end in
a delivery; the rows must represent all of them, including every adverse scheduling
choice, with safety checked at every intermediate cut. Omitting a blocked, divergent,
or unsafe transfer execution invalidates this interpretation. A fixed ordinary controller
can supply the wiring choices. An accepted private terminal needs no transfer, and an
indefinitely internal legal visit is covered at every finite cut. Eventual handoff is
a separate objective.
-/

namespace Minerva.Transition.FeedbackHandoff

open MinervaOrder.Spine (LTS)
open TypedExitTesting (Interface Module Realizable Test Delivery)

universe u v w i j k
variable {P E : Type u} {Q : Type j} {O : Type k} {I : Interface.{i}}

/-- The row describes the full segment after a completed handoff. Its safety
predicate includes legality and every intermediate cut of that segment. -/
structure Wiring (P E : Type u) (Q : Type j) (O : Type k) where
  next : Q → O → Q
  safeEntry : Q → P → Prop
  row : Q → P → E → O → P → Prop
  safeRow : Q → P → E → O → P → Prop

def TransferOK (W : Wiring P E Q O) (q : Q) (p : P) (e : E) : Prop :=
  (∃ o p', W.row q p e o p') ∧ ∀ o p', W.row q p e o p' → W.safeRow q p e o p'

/-- A single private policy must meet the query at every compatible entrance. -/
def JointWith (J : Module.{u,v} P E) (σ : J.Policy) (B : P → Prop) (F : E → Prop) : Prop :=
  ∀ p, B p → J.ExitOKWith σ p F

def JointSignature (J : Module.{u,v} P E) (B : P → Prop) (admitted : Test I → Prop)
    (κ : I.Terminal → Bool) (deliver : Delivery I E) (F : E → Prop) : Prop :=
  Realizable admitted κ deliver F ∧ ∃ σ, JointWith J σ B F

def Exits (J : Module.{u,v} P E) (σ : J.Policy) (p : P) (e : E) : Prop :=
  (J.play σ).Reach (.inside (J.entry p)) (.handoff e)

/-- Each completed exit must be compatible with the entrance that produced it.
This obligation is checked even when the wiring has no row for the pair. -/
def RespectsPairs (J : Module.{u,v} P E) (σ : J.Policy) (B : P → Prop)
    (compatible : P → E → Prop) : Prop :=
  ∀ p e, B p → Exits J σ p e → compatible p e

/-- The observation fiber is formed using all actual exits under the selected policy. -/
def Post (J : Module.{u,v} P E) (W : Wiring P E Q O) (σ : J.Policy) (q : Q)
    (B : P → Prop) (o : O) (p' : P) : Prop :=
  ∃ p e, B p ∧ Exits J σ p e ∧ W.row q p e o p'

/-- The concrete serial semantics with delivery observations as labels. -/
def boundary (J : Module.{u,v} P E) (W : Wiring P E Q O) (select : Q → J.Policy) :
    LTS (Q × P) O where
  step src o dst := dst.1 = W.next src.1 o ∧
    ∃ e, Exits J (select src.1) src.2 e ∧ W.row src.1 src.2 e o dst.2

/-- Retain the initial public memory separately from the private root family. -/
def posterior (J : Module.{u,v} P E) (W : Wiring P E Q O) (select : Q → J.Policy) :
    Q → (P → Prop) → List O → P → Prop
  | _, B, [] => B
  | q, B, o :: word =>
      posterior J W select (W.next q o) (Post J W (select q) q B o) word

/-- The exact posterior contains precisely the endpoints of compatible rooted paths. -/
theorem posterior_iff_path (J : Module.{u,v} P E) (W : Wiring P E Q O)
    (select : Q → J.Policy) (q : Q) (B : P → Prop) (word : List O) (p' : P) :
    posterior J W select q B word p' ↔
      ∃ p, B p ∧ (boundary J W select).Path word (q,p) (word.foldl W.next q,p') := by
  induction word generalizing q B with
  | nil =>
      constructor
      · exact fun h => ⟨p', h, .nil _⟩
      · rintro ⟨p, h, path⟩
        cases path
        exact h
  | cons o word ih =>
      change posterior J W select (W.next q o) (Post J W (select q) q B o) word p' ↔ _
      rw [ih]
      constructor
      · rintro ⟨middle, ⟨p, e, h, exited, row⟩, tail⟩
        exact ⟨p, h, .cons ⟨rfl, e, exited, row⟩ tail⟩
      · rintro ⟨p, h, path⟩
        obtain ⟨⟨q',middle⟩, step, tail⟩ := (LTS.Path.cons_iff _).mp path
        obtain ⟨eq, e, exited, row⟩ := step
        change q' = W.next q o at eq
        subst q'
        exact ⟨middle, ⟨p, e, h, exited, row⟩, tail⟩

/-- Audit the current entrance, all finite private prefixes, and every transfer
which can actually follow a completed exit of this policy. -/
def VisitSafe (J : Module.{u,v} P E) (W : Wiring P E Q O) (σ : J.Policy) (q : Q) (p : P) : Prop :=
  W.safeEntry q p ∧
    (∀ cut, (J.play σ).Reach (.inside (J.entry p)) cut → J.GoodCut σ cut) ∧
    ∀ e, Exits J σ p e → TransferOK W q p e

def SafeFrom (J : Module.{u,v} P E) (W : Wiring P E Q O) (select : Q → J.Policy)
    (roots : Q → P → Prop) : Prop :=
  ∀ q₀ p₀, roots q₀ p₀ → ∀ (s : Q × P),
    (boundary J W select).Reach (q₀,p₀) s → VisitSafe J W (select s.1) s.1 s.2

/-- Every accepted exit compatible with the covered entrance must admit safe
transfer and keep each successor inside the envelope for the delivery. The frame
may tie exit data to an entrance, for example by the identity of a retained lease.
The replacement must establish this pairing on its own reached exits. -/
structure EnvelopeCertificate (M : Module.{u,v} P E) (W : Wiring P E Q O)
    (admitted : Test I → Prop) (κ : I.Terminal → Bool) (deliver : Delivery I E)
    (roots : Q → P → Prop) where
  env : Q → P → Prop
  filter : Q → E → Prop
  compatible : Q → P → E → Prop
  root_mem : ∀ q p, roots q p → env q p
  entry_safe : ∀ q p, env q p → W.safeEntry q p
  measured : ∀ q, JointSignature M (env q) admitted κ deliver (filter q)
  transfer : ∀ q p e, env q p → filter q e → compatible q p e → TransferOK W q p e
  closed : ∀ q p e o p', env q p → filter q e → compatible q p e → W.row q p e o p' →
    env (W.next q o) p'

/-- Characterize finite-prefix safety of a fixed public selector by a concrete
inductive invariant. Necessity takes the union of its actual rooted prefixes. -/
theorem safeFrom_iff_invariant (J : Module.{u,v} P E) (W : Wiring P E Q O)
    (select : Q → J.Policy) (roots : Q → P → Prop) :
    SafeFrom J W select roots ↔ ∃ inv : Q → P → Prop,
      (∀ q p, roots q p → inv q p) ∧
      (∀ q p, inv q p → VisitSafe J W (select q) q p) ∧
      (∀ q p o p', inv q p → Post J W (select q) q (fun x => x = p) o p' →
        inv (W.next q o) p') := by
  constructor
  · intro safe
    let inv := fun q p => ∃ q₀ p₀, roots q₀ p₀ ∧ (boundary J W select).Reach (q₀,p₀) (q,p)
    refine ⟨inv, fun q p root => ⟨q, p, root, .refl _ _⟩, ?_, ?_⟩
    · rintro q p ⟨q₀, p₀, root, path⟩
      exact safe q₀ p₀ root (q,p) path
    · rintro q p o p' ⟨q₀, p₀, root, path⟩ ⟨_, e, rfl, exited, row⟩
      exact ⟨q₀, p₀, root, LTS.Reach.tail path (a := o) ⟨rfl, e, exited, row⟩⟩
  · rintro ⟨inv, root_mem, audited, closed⟩ q₀ p₀ root s path
    apply audited
    induction path with
    | refl => exact root_mem q₀ p₀ root
    | @tail src dst _ step ih =>
        rcases step with ⟨o, eq, e, exited, row⟩
        rw [eq]
        exact closed src.1 src.2 o dst.2 ih ⟨src.2, e, rfl, exited, row⟩

variable {M : Module.{u,v} P E} {N : Module.{u,w} P E} {W : Wiring P E Q O}
variable {admitted : Test I → Prop} {κ : I.Terminal → Bool} {deliver : Delivery I E}
variable {roots : Q → P → Prop}

/-- One exact posterior update stays inside the certified envelope for its observation. -/
theorem post_mem_envelope (cert : EnvelopeCertificate M W admitted κ deliver roots)
    {q : Q} {B : P → Prop} {σ : N.Policy} (covered : ∀ p, B p → cert.env q p)
    (enforces : JointWith N σ (cert.env q) (cert.filter q))
    (paired : RespectsPairs N σ (cert.env q) (cert.compatible q)) {o : O} {p' : P}
    (post : Post N W σ q B o p') : cert.env (W.next q o) p' := by
  obtain ⟨p, e, prior, exited, row⟩ := post
  have member := covered p prior
  exact cert.closed q p e o p' member (enforces p member (.handoff e) exited).2
    (paired p e member exited) row

/-- An explicit public table can be checked directly and retained by the caller. -/
theorem safeFrom_of_enforces (cert : EnvelopeCertificate M W admitted κ deliver roots)
    (select : Q → N.Policy)
    (enforces : ∀ q, JointWith N (select q) (cert.env q) (cert.filter q))
    (paired : ∀ q, RespectsPairs N (select q) (cert.env q) (cert.compatible q)) :
    SafeFrom N W select roots := by
  refine (safeFrom_iff_invariant N W select roots).2 ⟨cert.env, cert.root_mem, ?_, ?_⟩
  · intro q p member
    have checked := enforces q p member
    exact ⟨cert.entry_safe q p member, fun cut reached => (checked cut reached).1,
      fun e exited => cert.transfer q p e member (checked (.handoff e) exited).2
        (paired q p e member exited)⟩
  · intro q p o p' member post
    exact post_mem_envelope cert (fun _ h => h ▸ member) (enforces q) (paired q) post

/-- Typed inclusion is required on the joint entrance family. The witness picked
at each public memory works for every hidden entrance and every adverse row. -/
theorem transport_safety (cert : EnvelopeCertificate M W admitted κ deliver roots)
    (inclusion : ∀ q F, JointSignature M (cert.env q) admitted κ deliver F →
      JointSignature N (cert.env q) admitted κ deliver F)
    (paired : ∀ q σ, JointWith N σ (cert.env q) (cert.filter q) →
      RespectsPairs N σ (cert.env q) (cert.compatible q)) :
    ∃ select : Q → N.Policy, SafeFrom N W select roots := by
  have witness := fun q => (inclusion q (cert.filter q) (cert.measured q)).2
  exact ⟨fun q => Classical.choose (witness q),
    safeFrom_of_enforces cert _ (fun q => Classical.choose_spec (witness q))
      (fun q => paired q _ (Classical.choose_spec (witness q)))⟩

/-! ## What can be deduced from the measurements at one obligation?

Fix the same entrance/exit compatibility relation used at a certificate node. For a
realizable old guarantee, its largest possible completed response relation contains
all compatible pairs in that filter at an admitted entrance. The following converse
uses a class permitting a module that returns every such pair and may safely idle.
Whether a particular implementation class admits this module, and whether a legal
context forces the obligation, are separate semantic questions.
-/

def Response (J : Module.{u,v} P E) (σ : J.Policy) (B : P → Prop) (p : P) (e : E) : Prop :=
  B p ∧ Exits J σ p e

/-- The full fiber of a proposed response relation, with the wiring correlation intact. -/
def image (W : Wiring P E Q O) (q : Q) (D : P → E → Prop) (o : O) (p' : P) : Prop :=
  ∃ p e, D p e ∧ W.row q p e o p'

theorem image_response_iff_post (J : Module.{u,v} P E) (σ : J.Policy) (q : Q)
    (B : P → Prop) (o : O) (p' : P) :
    image W q (Response J σ B) o p' ↔ Post J W σ q B o p' :=
  ⟨fun ⟨p, e, ⟨mem, reached⟩, row⟩ => ⟨p, e, mem, reached, row⟩,
   fun ⟨p, e, mem, reached, row⟩ => ⟨p, e, ⟨mem, reached⟩, row⟩⟩

/-- Only an observation with actual successors creates a continuation obligation. -/
def ReturnsTo (W : Wiring P E Q O) (q : Q) (winning : O → (P → Prop) → Prop)
    (D : P → E → Prop) : Prop :=
  (∀ p e, D p e → TransferOK W q p e) ∧
    ∀ o, (∃ p', image W q D o p') → winning o (image W q D o)

theorem returnsTo_downward (q : Q) {winning : O → (P → Prop) → Prop}
    (down : ∀ o (A B : P → Prop), (∃ p, A p) → (∀ p, A p → B p) → winning o B → winning o A)
    {D D' : P → E → Prop} (sub : ∀ p e, D p e → D' p e)
    (good : ReturnsTo W q winning D') : ReturnsTo W q winning D := by
  have smaller : ∀ o p', image W q D o p' → image W q D' o p' := by
    rintro o p' ⟨p, e, h, row⟩
    exact ⟨p, e, sub p e h, row⟩
  refine ⟨fun p e h => good.1 p e (sub p e h), ?_⟩
  intro o nonempty
  exact down o _ _ nonempty (smaller o) (good.2 o (nonempty.imp (smaller o)))

/-- Select a measured filter before the adverse response. Each authorized exit
in that filter is a real row. A self-loop permits safe nonexit even for an empty
response relation. -/
def saturated (measured : (E → Prop) → Prop) (compatible : P → E → Prop) : Module.{u,u} P E where
  State := P
  Command := E → Prop
  Policy := {F // measured F}
  Terminal := PEmpty
  entry := id
  choose σ _ := σ.val
  legal _ _ := True
  row p F
    | .inside p' => p' = p
    | .handoff e => compatible p e ∧ F e
    | .terminal _ => False
  safe _ := True
  acceptTerminal _ := False
  safeHandoff _ := True

private theorem saturated_reach {measured : (E → Prop) → Prop} {compatible : P → E → Prop}
    (σ : (saturated measured compatible).Policy) (p : P)
    (cut : (saturated measured compatible).Cut)
    (reached : ((saturated measured compatible).play σ).Reach (.inside p) cut) :
    match cut with
    | .inside p' => p' = p
    | .handoff e => compatible p e ∧ σ.val e
    | .terminal _ => False := by
  induction reached with
  | refl => rfl
  | @tail before after _ step ih =>
      obtain ⟨cmd, step⟩ := step
      cases before with
      | terminal _ => exact False.elim step
      | handoff _ => exact False.elim step
      | inside s =>
          change s = p at ih
          subst s
          obtain ⟨rfl, _, row⟩ := step
          cases after <;> exact row

theorem saturated_exits_iff {measured : (E → Prop) → Prop} {compatible : P → E → Prop}
    (σ : (saturated measured compatible).Policy) (p : P) (e : E) :
    Exits (saturated measured compatible) σ p e ↔ compatible p e ∧ σ.val e :=
  ⟨saturated_reach σ p (.handoff e), fun row => LTS.Reach.single (a := σ.val) ⟨rfl, trivial, row⟩⟩

private theorem saturated_jointWith {measured : (E → Prop) → Prop} {compatible : P → E → Prop}
    (σ : (saturated measured compatible).Policy) (B : P → Prop) :
    JointWith (saturated measured compatible) σ B σ.val := by
  intro p _ cut reached
  cases cut with
  | inside s => exact ⟨⟨trivial, trivial, .inside s, rfl⟩, trivial⟩
  | terminal why => cases why
  | handoff e => exact ⟨trivial, ((saturated_exits_iff σ p e).1 reached).2⟩

/-- When the original module respects the frame, saturating its measured filters
preserves its entire restricted joint signature at this obligation. -/
theorem saturated_signature_iff (M : Module.{u,v} P E) (B : P → Prop)
    (admitted : Test I → Prop) (κ : I.Terminal → Bool) (deliver : Delivery I E)
    (compatible : P → E → Prop)
    (paired : ∀ σ, RespectsPairs M σ B compatible) (F : E → Prop) :
    JointSignature (saturated (JointSignature M B admitted κ deliver) compatible)
      B admitted κ deliver F ↔ JointSignature M B admitted κ deliver F := by
  constructor
  · rintro ⟨realizes, σ, checked⟩
    obtain ⟨τ, enforces⟩ := σ.property.2
    refine ⟨realizes, τ, ?_⟩
    intro p member cut reached
    have atCut := enforces p member cut reached
    refine ⟨atCut.1, ?_⟩
    cases cut with
    | inside _ => trivial
    | terminal _ => trivial
    | handoff e =>
        exact (checked p member (.handoff e) ((saturated_exits_iff σ p e).2
          ⟨paired τ p e member reached, atCut.2⟩)).2
  · intro h
    exact ⟨h.1, ⟨F, h⟩, saturated_jointWith _ B⟩

/-- A stronger measurable filter is also necessary for transfer to *every*
module on this carrier respecting the declared compatible pairs. The target can
be `ReturnsTo` for a downward-closed family of observation-indexed posteriors.
The converse instantiates the quantifier with a concrete saturated module. -/
theorem stronger_filter_iff_universal (M : Module.{u,v} P E) (B : P → Prop)
    (admitted : Test I → Prop) (κ : I.Terminal → Bool) (deliver : Delivery I E)
    (compatible : P → E → Prop) (target : (P → E → Prop) → Prop)
    (down : ∀ D D', (∀ p e, D p e → D' p e) → target D' → target D) :
    (∃ F, JointSignature M B admitted κ deliver F ∧
      target (fun p e => B p ∧ compatible p e ∧ F e)) ↔
    ∀ N : Module.{u,u} P E,
      (∀ F, JointSignature M B admitted κ deliver F → JointSignature N B admitted κ deliver F) →
      (∀ σ, RespectsPairs N σ B compatible) →
      ∃ σ, JointWith N σ B (fun _ => True) ∧ target (Response N σ B) := by
  constructor
  · rintro ⟨F, measured, good⟩ N inclusion paired
    obtain ⟨σ, enforces⟩ := (inclusion F measured).2
    refine ⟨σ, ?_, down _ _ ?_ good⟩
    · intro p prior cut path
      refine ⟨(enforces p prior cut path).1, ?_⟩
      cases cut <;> trivial
    · rintro p e ⟨prior, reached⟩
      exact ⟨prior, paired σ p e prior reached, (enforces p prior (.handoff e) reached).2⟩
  · intro universal
    let measured := JointSignature M B admitted κ deliver
    let N := saturated measured compatible
    have inclusion : ∀ F, measured F → JointSignature N B admitted κ deliver F :=
      fun F h => ⟨h.1, ⟨F, h⟩, saturated_jointWith (⟨F, h⟩ : N.Policy) B⟩
    obtain ⟨σ, _, good⟩ := universal N inclusion
      (fun σ p e _ reached => ((saturated_exits_iff σ p e).1 reached).1)
    refine ⟨σ.val, σ.property, down _ _ ?_ good⟩
    rintro p e ⟨prior, allowed, accepted⟩
    exact ⟨prior, (saturated_exits_iff σ p e).2 ⟨allowed, accepted⟩⟩

end Minerva.Transition.FeedbackHandoff

/-- info: 'Minerva.Transition.FeedbackHandoff.posterior_iff_path' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FeedbackHandoff.posterior_iff_path

/-- info: 'Minerva.Transition.FeedbackHandoff.safeFrom_iff_invariant' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FeedbackHandoff.safeFrom_iff_invariant

/-- info: 'Minerva.Transition.FeedbackHandoff.post_mem_envelope' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FeedbackHandoff.post_mem_envelope

/-- info: 'Minerva.Transition.FeedbackHandoff.safeFrom_of_enforces' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FeedbackHandoff.safeFrom_of_enforces

/-- info: 'Minerva.Transition.FeedbackHandoff.transport_safety' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms Minerva.Transition.FeedbackHandoff.transport_safety

/-- info: 'Minerva.Transition.FeedbackHandoff.image_response_iff_post' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FeedbackHandoff.image_response_iff_post

/-- info: 'Minerva.Transition.FeedbackHandoff.returnsTo_downward' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FeedbackHandoff.returnsTo_downward

/-- info: 'Minerva.Transition.FeedbackHandoff.saturated_exits_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FeedbackHandoff.saturated_exits_iff

/-- info: 'Minerva.Transition.FeedbackHandoff.saturated_signature_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FeedbackHandoff.saturated_signature_iff

/-- info: 'Minerva.Transition.FeedbackHandoff.stronger_filter_iff_universal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FeedbackHandoff.stronger_filter_iff_universal
