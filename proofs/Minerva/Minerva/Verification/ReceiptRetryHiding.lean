import Minerva.Verification.ReceiptIndexedResume

/-! Serial comparison at one issued receipt and one protected wrapper cut. A public
handle has a fixed interpretation on each side throughout the comparison. The
surrounding owner may submit independently after publication. A client waiting
for a native reply can continue only when that reply actually returns. -/

namespace Minerva.Verification.ReceiptRetryHiding

open Aeneas Aeneas.Std Result affectio vav_core
open Vav.TelescopeSubstitution Minerva.Verification.ReceiptIndexedResume
open Minerva.Verification.VavTelescopeComposeChargeContract Minerva.Verification.VavTelescopeIteration

variable {I E Handle Answer : Type} {invoker : vave.continuation.protected.Invoker I E}
  {recipe : List Bool → Recipe} {c : Cut invoker recipe} {policy : Cut invoker recipe → Nat → Nat → Prop}

abbrev Release := Nat → List Bool → Substitution → desc.prepared.Limits

/-- Both interpretations authorize their grant at exactly `c` under the same
policy. They preserve credit, the submitted allowance and handle aliases.
Their assignment to previously issued handles is an external protocol premise.
The world covers its declared typed grants. A parser of raw tokens would
require its own coverage theorem. -/
structure World (Handle : Type) (c : Cut invoker recipe) (policy : Cut invoker recipe → Nat → Nat → Prop) where
  left : Handle → Grant c policy
  right : Handle → Grant c policy
  credit : ∀ h, (left h).credit = (right h).credit
  available : ∀ h, (left h).available = (right h).available
  aliases : ∀ a b, left a = left b ↔ right a = right b

/-- Restricting the public inputs keeps their original grant correspondence. -/
def World.restrict {Small : Type} (world : World Handle c policy) (includeHandle : Small → Handle) :
    World Small c policy where
  left h := world.left (includeHandle h)
  right h := world.right (includeHandle h)
  credit h := world.credit (includeHandle h)
  available h := world.available (includeHandle h)
  aliases a b := world.aliases (includeHandle a) (includeHandle b)

/-- The common cut index already fixes the entire source, receipt, held native
residual and committed map. The owner exposes its live balance and applied
credit, or its spent disposition. Its generation is compared through `World`. -/
def cutView (owner : Custody c policy) : Option (Usize × Nat) :=
  owner.current.map fun p => (p.ledger.balance, p.ledger.priorCredit)

/-- A semantic observation includes the exact publication before dispatch and
the entire typed worker outcome, including a pause with its residual, an
outer error, or divergence. Divergence supplies no returned reply. -/
structure Observation (I E : Type) where
  publication : Publication
  worker : Result (Reply I E)

/-- Both equations describe the same generated preparation. `attempt` uses that
preparation internally. Its published successor is independent of its worker. -/
structure Responds (release : Release) (owner : Custody c policy) (grant : Grant c policy)
    (next : Custody c policy) (seen : Observation I E) : Prop where
  published : prepare c release owner grant = ok (next, seen.publication)
  attempted : attempt c release owner grant = ok (next, seen.worker)

theorem Responds.total (release : Release) (owner : Custody c policy) (grant : Grant c policy) :
    ∃ next seen, Responds release owner grant next seen := by
  obtain ⟨next, decision, published⟩ := prepare_total c release owner grant
  obtain ⟨reply, returned⟩ : ∃ reply, attempt c release owner grant = ok (next, reply) := by
    simp [attempt, published]
  exact ⟨next, ⟨decision, reply⟩, published, returned⟩

theorem Responds.unique {release : Release} {owner next other : Custody c policy} {grant : Grant c policy}
    {a b : Observation I E} (left : Responds release owner grant next a)
    (right : Responds release owner grant other b) : next = other ∧ a = b := by
  have prepared := Result.ok.inj (left.published.symm.trans right.published)
  have actual := Result.ok.inj (left.attempted.symm.trans right.attempted)
  have p := congrArg Prod.snd prepared
  have w := congrArg Prod.snd actual
  cases a
  cases b
  exact ⟨congrArg Prod.fst prepared, by cases p; cases w; rfl⟩

theorem Responds.rejection {release : Release} {owner : Custody c policy} {grant : Grant c policy}
    (rejected : prepare c release owner grant = ok (owner, .rejected)) :
    Responds release owner grant owner ⟨.rejected, ok .rejected⟩ :=
  ⟨rejected, by simp only [attempt, rejected, bind_tc_ok]; rfl⟩

theorem Responds.refusal {release : Release} {owner next : Custody c policy} {grant : Grant c policy}
    {map : Substitution} {error : ContextualError}
    (refused : prepare c release owner grant = ok (next, .refused map error)) :
    Responds release owner grant next ⟨.refused map error, ok (.refused map error)⟩ :=
  ⟨refused, by simp only [attempt, refused, bind_tc_ok]; rfl⟩

variable {world : World Handle c policy} {left right : Release}
  {R : Custody c policy → Custody c policy → Prop}

/-- Every public input, including a rejected one, must have the same complete
response and related authoritative successors. Totality and determinism of
`Responds` make this direction sufficient for exact agreement. -/
structure Certificate (world : World Handle c policy) (left right : Release)
    (R : Custody c policy → Custody c policy → Prop) : Prop where
  view : ∀ {s t}, R s t → cutView s = cutView t
  row : ∀ {s t}, R s t → ∀ h {s' seen}, Responds left s (world.left h) s' seen →
    ∃ t', Responds right t (world.right h) t' seen ∧ R s' t'

def Hides (world : World Handle c policy) (left right : Release) (s t : Custody c policy) : Prop :=
  ∃ R, Certificate world left right R ∧ R s t

theorem distinguish {s t s' t' : Custody c policy} {a b : Observation I E} (h : Handle)
    (l : Responds left s (world.left h) s' a) (r : Responds right t (world.right h) t' b)
    (different : a ≠ b) : ¬ Hides world left right s t := by
  rintro ⟨_, cert, related⟩
  obtain ⟨_, matched, _⟩ := cert.row related h l
  exact different (matched.unique r).2

/-- A finite schedule of independent submissions to the published owner. The
worker outcome is recorded even if the native worker never returns. -/
inductive Schedule (release : Release) (grant : Handle → Grant c policy) :
    Custody c policy → List Handle → List (Observation I E) → Custody c policy → Prop where
  | nil (s) : Schedule release grant s [] [] s
  | cons {s next last h rest seen trace} (head : Responds release s (grant h) next seen)
      (tail : Schedule release grant next rest trace last) :
      Schedule release grant s (h :: rest) (seen :: trace) last

theorem Certificate.schedules (cert : Certificate world left right R) {s t : Custody c policy}
    (related : R s t) (inputs : List Handle) :
    ∃ trace s' t', Schedule left world.left s inputs trace s' ∧
      Schedule right world.right t inputs trace t' ∧ R s' t' := by
  induction inputs generalizing s t with
  | nil => exact ⟨[], s, t, .nil s, .nil t, related⟩
  | cons h rest ih =>
    obtain ⟨next, seen, l⟩ := Responds.total left s (world.left h)
    obtain ⟨other, r, states⟩ := cert.row related h l
    obtain ⟨trace, s', t', ls, rs, last⟩ := ih states
    exact ⟨seen :: trace, s', t', .cons l ls, .cons r rs, last⟩

/-- Every pair of actual runs on the declared schedule has exactly the same
observations, including invalid rows, and ends at related owner states. -/
theorem Certificate.compare_schedules (cert : Certificate world left right R)
    {s t s' t' : Custody c policy} {inputs : List Handle} {a b : List (Observation I E)}
    (ls : Schedule left world.left s inputs a s') (rs : Schedule right world.right t inputs b t')
    (states : R s t) : a = b ∧ R s' t' := by
  induction ls generalizing t t' b with
  | nil => cases rs; exact ⟨rfl, states⟩
  | cons head _ ih =>
    cases rs with
    | cons other tail =>
      obtain ⟨_, matched, next⟩ := cert.row states _ head
      obtain ⟨rfl, rfl⟩ := matched.unique other
      obtain ⟨rfl, last⟩ := ih tail next
      exact ⟨rfl, last⟩

/-- Finite adaptive clients can read the current disposition and choose their
next script from the actual publication and full returned reply. -/
inductive Client (Handle I E Answer : Type) where
  | finish (read : Option (Usize × Nat) → Answer)
  | ask (choose : Option (Usize × Nat) → Handle)
      (continueWith : Publication → Reply I E → Client Handle I E Answer)

/-- The reply-dependent branch runs on the published successor. An outer
error and divergence bypass that branch with different outcomes. -/
inductive ClientRun (release : Release) (grant : Handle → Grant c policy) :
    Custody c policy → Client Handle I E Answer → List (Observation I E) → Result Answer → Custody c policy → Prop where
  | finish (s read) : ClientRun release grant s (.finish read) [] (ok (read (cutView s))) s
  | returned {s next last choose k p r trace result}
      (head : Responds release s (grant (choose (cutView s))) next ⟨p, ok r⟩)
      (tail : ClientRun release grant next (k p r) trace result last) :
      ClientRun release grant s (.ask choose k) (⟨p, ok r⟩ :: trace) result last
  | failed {s next choose k p e} (head : Responds release s (grant (choose (cutView s))) next ⟨p, .fail e⟩) :
      ClientRun release grant s (.ask choose k) [⟨p, .fail e⟩] (.fail e) next
  | diverged {s next choose k p} (head : Responds release s (grant (choose (cutView s))) next ⟨p, .div⟩) :
      ClientRun release grant s (.ask choose k) [⟨p, .div⟩] .div next

/-- Every well-founded adaptive client has a semantic outcome at this cut. -/
theorem ClientRun.total (release : Release) (grant : Handle → Grant c policy)
    (s : Custody c policy) (client : Client Handle I E Answer) :
    ∃ trace result last, ClientRun release grant s client trace result last := by
  induction client generalizing s with
  | finish read => exact ⟨[], _, s, .finish s read⟩
  | ask choose k ih =>
    obtain ⟨next, ⟨p, w⟩, head⟩ := Responds.total release s (grant (choose (cutView s)))
    cases w with
    | ok reply =>
      obtain ⟨trace, result, last, tail⟩ := ih p reply next
      exact ⟨_ :: trace, result, last, .returned head tail⟩
    | fail e => exact ⟨[_], .fail e, next, .failed head⟩
    | div => exact ⟨[_], .div, next, .diverged head⟩

/-- Replay every given client derivation, including its actual reply-dependent
branch, full observation trace, final answer and authoritative successor. -/
theorem Certificate.replay (cert : Certificate world left right R) {s t last : Custody c policy}
    {client : Client Handle I E Answer} {trace : List (Observation I E)} {result : Result Answer}
    (given : ClientRun left world.left s client trace result last) (related : R s t) :
    ∃ last', ClientRun right world.right t client trace result last' ∧ R last last' := by
  induction given generalizing t with
  | finish s read => exact ⟨t, cert.view related ▸ .finish t read, related⟩
  | returned head _ ih =>
    obtain ⟨next, matched, states⟩ := cert.row related _ head
    rw [cert.view related] at matched
    obtain ⟨last', tail, ends⟩ := ih states
    exact ⟨last', .returned matched tail, ends⟩
  | failed head =>
    obtain ⟨next, matched, states⟩ := cert.row related _ head
    rw [cert.view related] at matched
    exact ⟨next, .failed matched, states⟩
  | diverged head =>
    obtain ⟨next, matched, states⟩ := cert.row related _ head
    rw [cert.view related] at matched
    exact ⟨next, .diverged matched, states⟩

theorem Certificate.clients (cert : Certificate world left right R) {s t : Custody c policy}
    (related : R s t) (client : Client Handle I E Answer) :
    ∃ trace result s' t', ClientRun left world.left s client trace result s' ∧
      ClientRun right world.right t client trace result t' ∧ R s' t' := by
  obtain ⟨trace, result, s', given⟩ := ClientRun.total left world.left s client
  obtain ⟨t', matched, last⟩ := cert.replay given related
  exact ⟨trace, result, s', t', given, matched, last⟩

/-- A specified finite private prelude. `canSubmit` describes the scheduler
only during the private phase. Each hidden call excludes every such input,
actually refuses, carries zero new credit and passes its exact successor
forward. `expose` opens the separate public interface at the end of the list. -/
inductive PrivatePrefix (canSubmit : Custody c policy → Handle → Prop) (release : Release) :
    Custody c policy → List (Grant c policy) → Custody c policy → Prop where
  | expose (s) : PrivatePrefix canSubmit release s [] s
  | deny {s next exposed grant rest error} (closed : ∀ h, ¬ canSubmit s h) (zero : grant.credit = 0)
      (actual : Responds release s grant next ⟨.refused c.current error, ok (.refused c.current error)⟩)
      (tail : PrivatePrefix canSubmit release next rest exposed) :
      PrivatePrefix canSubmit release s (grant :: rest) exposed

theorem PrivatePrefix.excludes_input {canSubmit : Custody c policy → Handle → Prop} {release : Release}
    {s t : Custody c policy} {grant : Grant c policy} {rest : List (Grant c policy)} (h : Handle)
    (steps : PrivatePrefix canSubmit release s (grant :: rest) t) : ¬ canSubmit s h := by
  cases steps with
  | deny closed _ _ _ => exact closed h

theorem PrivatePrefix.unique {canSubmit : Custody c policy → Handle → Prop} {release : Release}
    {s t u : Custody c policy} {grants : List (Grant c policy)}
    (first : PrivatePrefix canSubmit release s grants t) (second : PrivatePrefix canSubmit release s grants u) :
    t = u := by
  induction first generalizing u with
  | expose => cases second; rfl
  | deny _ _ actual _ ih =>
    cases second with
    | deny _ _ other tail =>
      cases (actual.unique other).1
      exact ih tail

/-- An entry is compared at the reached endpoints of its declared private
calls. The public world is fixed before either side accepts its first input. -/
def HidesAfter (world : World Handle c policy) (left right : Release)
    (leftOpen rightOpen : Custody c policy → Handle → Prop) (s t : Custody c policy)
    (ls rs : List (Grant c policy)) : Prop :=
  ∃ s' t', PrivatePrefix leftOpen left s ls s' ∧ PrivatePrefix rightOpen right t rs t' ∧
    Hides world left right s' t'

theorem HidesAfter.clients {ls rs : List (Grant c policy)} {s t : Custody c policy}
    {leftOpen rightOpen : Custody c policy → Handle → Prop}
    (hidden : HidesAfter world left right leftOpen rightOpen s t ls rs) (client : Client Handle I E Answer) :
    ∃ lcut rcut trace result slast rlast, PrivatePrefix leftOpen left s ls lcut ∧
      PrivatePrefix rightOpen right t rs rcut ∧ ClientRun left world.left lcut client trace result slast ∧
      ClientRun right world.right rcut client trace result rlast ∧ Hides world left right slast rlast := by
  obtain ⟨lcut, rcut, lp, rp, R, cert, related⟩ := hidden
  obtain ⟨trace, result, s', t', l, r, last⟩ := cert.clients related client
  exact ⟨lcut, rcut, trace, result, s', t', lp, rp, l, r, R, cert, last⟩

end Minerva.Verification.ReceiptRetryHiding

/-- info: 'Minerva.Verification.ReceiptRetryHiding.Release' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptRetryHiding.Release

/-- info: 'Minerva.Verification.ReceiptRetryHiding.World' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptRetryHiding.World

/-- info: 'Minerva.Verification.ReceiptRetryHiding.World.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptRetryHiding.World.restrict

/-- info: 'Minerva.Verification.ReceiptRetryHiding.cutView' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptRetryHiding.cutView

/-- info: 'Minerva.Verification.ReceiptRetryHiding.Observation' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptRetryHiding.Observation

/-- info: 'Minerva.Verification.ReceiptRetryHiding.Responds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptRetryHiding.Responds

/-- info: 'Minerva.Verification.ReceiptRetryHiding.Responds.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptRetryHiding.Responds.total

/-- info: 'Minerva.Verification.ReceiptRetryHiding.Responds.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptRetryHiding.Responds.unique

/-- info: 'Minerva.Verification.ReceiptRetryHiding.Responds.rejection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptRetryHiding.Responds.rejection

/-- info: 'Minerva.Verification.ReceiptRetryHiding.Responds.refusal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptRetryHiding.Responds.refusal

/-- info: 'Minerva.Verification.ReceiptRetryHiding.Certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptRetryHiding.Certificate

/-- info: 'Minerva.Verification.ReceiptRetryHiding.Hides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptRetryHiding.Hides

/-- info: 'Minerva.Verification.ReceiptRetryHiding.distinguish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptRetryHiding.distinguish

/-- info: 'Minerva.Verification.ReceiptRetryHiding.Schedule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptRetryHiding.Schedule

/-- info: 'Minerva.Verification.ReceiptRetryHiding.Certificate.schedules' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptRetryHiding.Certificate.schedules

/-- info: 'Minerva.Verification.ReceiptRetryHiding.Certificate.compare_schedules' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptRetryHiding.Certificate.compare_schedules

/-- info: 'Minerva.Verification.ReceiptRetryHiding.Client' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptRetryHiding.Client

/-- info: 'Minerva.Verification.ReceiptRetryHiding.ClientRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptRetryHiding.ClientRun

/-- info: 'Minerva.Verification.ReceiptRetryHiding.ClientRun.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptRetryHiding.ClientRun.total

/-- info: 'Minerva.Verification.ReceiptRetryHiding.Certificate.replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptRetryHiding.Certificate.replay

/-- info: 'Minerva.Verification.ReceiptRetryHiding.Certificate.clients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptRetryHiding.Certificate.clients

/-- info: 'Minerva.Verification.ReceiptRetryHiding.PrivatePrefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptRetryHiding.PrivatePrefix

/-- info: 'Minerva.Verification.ReceiptRetryHiding.PrivatePrefix.excludes_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptRetryHiding.PrivatePrefix.excludes_input

/-- info: 'Minerva.Verification.ReceiptRetryHiding.PrivatePrefix.unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptRetryHiding.PrivatePrefix.unique

/-- info: 'Minerva.Verification.ReceiptRetryHiding.HidesAfter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptRetryHiding.HidesAfter

/-- info: 'Minerva.Verification.ReceiptRetryHiding.HidesAfter.clients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptRetryHiding.HidesAfter.clients
