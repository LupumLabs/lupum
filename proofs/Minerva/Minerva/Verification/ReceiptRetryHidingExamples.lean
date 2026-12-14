import Minerva.Verification.ReceiptRetryHiding
import Minerva.Verification.ReceiptIndexedResumeExamples

/-! One closed experiment at an actual cap-five receipt-indexed cut. Only the
public handles declared below can be submitted. A retained handle extension
and a generation-sensitive native release test two different hiding premises. -/

namespace Minerva.Verification.ReceiptRetryHiding.Examples

open Aeneas Aeneas.Std Result affectio vav_core vave.continuation.sequence
open Vav.TelescopeSubstitution Minerva.Verification.ReceiptIndexedResume
open Minerva.Verification.ReceiptIndexedResume.Examples (copyRecipe copyLimits insufficient_retry_and_refill)
open Minerva.Verification.Vave.ReceiptIndexedBind.Examples (Replay invoker small large)
open Minerva.Verification.VavTelescopeComposeChargeContract
open Minerva.Verification.VavTelescopeIteration
open Minerva.Verification.VavTelescopeCommittedPrefixExamples (introduced completed vector2 duplicate_return duplicate_refusal)

/-- This cut uses the receipt, residual and store from the same generated
caller. The proof below extracts it from the public cap-five retry fixture. -/
structure CopyCase (bit useLast : Bool) where
  replay : Replay false bit useLast
  cut : Cut invoker copyRecipe
  first : cut.origin.first = replay.first
  paused : cut.origin.paused = replay.paused
  middle : cut.origin.middle = replay.middle
  fields : cut.origin.fields = [bit, !bit]
  map : cut.current = introduced bit (!bit)
  balance : cut.balance = 3#usize
  cap : cut.initialBalance = 5#usize

theorem copy_case (bit useLast : Bool) : Nonempty (CopyCase bit useLast) := by
  obtain ⟨r, one, _, _⟩ := insufficient_retry_and_refill bit useLast
  let cutOf {c : Cut invoker copyRecipe} {p : Cut invoker copyRecipe → Nat → Nat → Prop} (_ : Custody c p) := c
  exact ⟨⟨r, cutOf one, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The fixture authorizes zero or one entry at the named occurrence and at
its first two generations. The generated owner separately checks its ledger. -/
def permits (bound c : Cut invoker copyRecipe) (generation credit : Nat) : Prop :=
  c = bound ∧ generation ≤ 1 ∧ credit ≤ 1

/-- Both handles authorize one entry. At the pending balance of three, the
refill submits four available and the inconsistent request submits three. -/
inductive Input where
  | refill
  | inconsistent

inductive SavedInput where
  | current (handle : Input)
  | retained

private abbrev start (c : Cut invoker copyRecipe) := Custody.initial c (permits c)
private abbrev spent (c : Cut invoker copyRecipe) := Custody.spent c (permits c)

def oldGrant (c : Cut invoker copyRecipe) : Grant c (permits c) :=
  ⟨0, 0, 3#usize, rfl, by decide, by decide⟩

private def grantAt (c : Cut invoker copyRecipe) (generation : Nat) (young : generation ≤ 1) :
    SavedInput → Grant c (permits c)
  | .retained => oldGrant c
  | .current handle => ⟨generation, 1, match handle with | .refill => 4#usize | .inconsistent => 3#usize,
      rfl, young, by decide⟩

private def grantLabel {c : Cut invoker copyRecipe} (grant : Grant c (permits c)) : SavedInput :=
  if grant.credit = 0 then .retained
  else if grant.available = 4#usize then .current .refill else .current .inconsistent

private theorem grantLabel_at (c : Cut invoker copyRecipe) (g : Nat) (young : g ≤ 1) (h : SavedInput) :
    grantLabel (grantAt c g young h) = h := by
  cases h with
  | retained => rfl
  | current h => cases h <;> rfl

/-- The original zero-credit grant is identical on both sides. The public
refill always names generation one on the private-retry side and generation
zero on the direct side, even when resubmitted after dispatch. -/
def retainedWorld (c : Cut invoker copyRecipe) : World SavedInput c (permits c) where
  left := grantAt c 1 (by decide)
  right := grantAt c 0 (by decide)
  credit h := by cases h <;> rfl
  available h := by cases h <;> rfl
  aliases a b := by
    constructor <;> intro same
    · have h := congrArg grantLabel same
      simp only [grantLabel_at] at h
      rw [h]
    · have h := congrArg grantLabel same
      simp only [grantLabel_at] at h
      rw [h]

/-- The pre-exposure denial has exported no old handle in this protocol. -/
def refillWorld (c : Cut invoker copyRecipe) : World Input c (permits c) :=
  (retainedWorld c).restrict SavedInput.current

def denial : ContextualError := .Composition 1#usize 11#usize (.Entries 2#usize 2#usize 1#usize)

def completedAt {bit useLast : Bool} (f : CopyCase bit useLast) : Observation Unit Unit :=
  ⟨.dispatch (completed bit (!bit)) 0#usize large,
   ok (.native (completed bit (!bit)) 0#usize (.Stopped f.replay.execution) f.replay.after ())⟩

def pausedAt {bit useLast : Bool} (f : CopyCase bit useLast) : Observation Unit Unit :=
  ⟨.dispatch (completed bit (!bit)) 0#usize small,
   ok (.native (completed bit (!bit)) 0#usize (.Paused .PrefixLimit f.replay.paused) f.replay.middle ())⟩

def attemptLimits (g : Nat) (fields : List Bool) (map : Substitution) : desc.prepared.Limits :=
  if g = 0 then small else copyLimits g fields map

variable {bit useLast : Bool}

private theorem releasedAt (f : CopyCase bit useLast) (g : Nat) :
    copyLimits g f.cut.origin.fields (completed bit (!bit)) = large := by
  rw [f.fields]
  simp [copyLimits, completed, vector2]

private theorem refusedAt (f : CopyCase bit useLast) :
    advance_telescope_substitution (copyRecipe f.cut.origin.fields).duplicate.generator f.cut.current 3#usize
      (copyRecipe f.cut.origin.fields).duplicate.position (copyRecipe f.cut.origin.fields).duplicate.arrow =
      ok (f.cut.current, .Err denial) := by
  rw [f.map]
  exact duplicate_refusal bit (!bit) 1#usize 11#usize

private theorem chargedAt (f : CopyCase bit useLast) :
    advance_telescope_substitution (copyRecipe f.cut.origin.fields).duplicate.generator f.cut.current 4#usize
      (copyRecipe f.cut.origin.fields).duplicate.position (copyRecipe f.cut.origin.fields).duplicate.arrow =
      ok (completed bit (!bit), .Ok 0#usize) := by
  rw [f.map]
  exact duplicate_return bit (!bit) 4#usize 0#usize 1#usize 11#usize rfl

private theorem renewal (f : CopyCase bit useLast) (release : Release) :
    ∃ (next : Custody f.cut (permits f.cut)) (l : Ledger f.cut (permits f.cut)),
      next.current = some ⟨f.cut, rfl, l⟩ ∧ l.generation = 1 ∧ l.balance = 3#usize ∧ l.priorCredit = 0 ∧
      Responds release (start f.cut) (oldGrant f.cut) next
        ⟨.refused f.cut.current denial, ok (.refused f.cut.current denial)⟩ ∧
      Responds release next (oldGrant f.cut) next ⟨.rejected, ok .rejected⟩ := by
  let c := f.cut
  let initial := Ledger.initial c (permits c)
  have funded : initial.balance.val + (oldGrant c).credit = (oldGrant c).available.val := by
    change f.cut.balance.val + 0 = (3#usize).val
    rw [f.balance]
    rfl
  obtain ⟨_, next, held, first, stale⟩ := retry_refused c release (start c) initial rfl
    (oldGrant c) rfl funded c.current denial (refusedAt f)
  exact ⟨next, _, held, rfl, rfl, rfl, .refusal first, .rejection stale⟩

private theorem rejected_funding {c : Cut invoker copyRecipe} (release : Release)
    (owner : Custody c (permits c)) (l : Ledger c (permits c)) (held : owner.current = some ⟨c, rfl, l⟩)
    (g : Nat) (young : g ≤ 1) (balance : l.balance = 3#usize) :
    Responds release owner (grantAt c g young (.current .inconsistent)) owner ⟨.rejected, ok .rejected⟩ := by
  apply Responds.rejection
  rw [prepare, held]
  change (if _ : l.generation = g ∧ l.balance.val + 1 = (3#usize).val then _ else _) = _
  rw [dif_neg (fun h => (by decide : ¬ (3#usize : Usize).val + 1 = (3#usize).val) (balance ▸ h.2))]

private theorem publication (f : CopyCase bit useLast) (release : Release)
    (owner : Custody f.cut (permits f.cut)) (l : Ledger f.cut (permits f.cut))
    (held : owner.current = some ⟨f.cut, rfl, l⟩) (g : Nat) (young : g ≤ 1)
    (current : l.generation = g) (balance : l.balance = 3#usize) (limit : desc.prepared.Limits)
    (selected : release g f.cut.origin.fields (completed bit (!bit)) = limit) :
    prepare f.cut release owner (grantAt f.cut g young (.current .refill)) =
      ok (spent f.cut, .dispatch (completed bit (!bit)) 0#usize limit) ∧
    outputCost (completed bit (!bit)) + (0#usize).val = l.balance.val + 1 := by
  have funds : l.balance.val + 1 = (4#usize).val := by rw [balance]; rfl
  obtain ⟨published, _, _, _, debit⟩ := prepare_dispatch f.cut release owner l held
    (grantAt f.cut g young (.current .refill)) current funds _ _ (chargedAt f)
  change prepare _ _ _ _ = ok (_, .dispatch _ _ (release g _ _)) at published
  rw [selected] at published
  exact ⟨published, debit⟩

private theorem native_row (f : CopyCase bit useLast) (release : Release) {owner : Custody f.cut (permits f.cut)}
    {grant : Grant f.cut (permits f.cut)} {limit : desc.prepared.Limits} {progress : Progress Unit} {after : desc.Store}
    (published : prepare f.cut release owner grant = ok (spent f.cut, .dispatch (completed bit (!bit)) 0#usize limit))
    (native : Residual.resume_with invoker f.replay.paused f.replay.middle limit () = ok (progress, after, ())) :
    Responds release owner grant (spent f.cut)
      ⟨.dispatch (completed bit (!bit)) 0#usize limit, ok (.native (completed bit (!bit)) 0#usize progress after ())⟩ := by
  refine ⟨published, ?_⟩
  rw [dispatched_attempt f.cut release published, f.paused, f.middle, native]
  rfl

private inductive Related (c : Cut invoker copyRecipe) (renewed : Custody c (permits c)) :
    Custody c (permits c) → Custody c (permits c) → Prop where
  | waiting : Related c renewed renewed (start c)
  | finished : Related c renewed (spent c) (spent c)

private theorem matched_row {c : Cut invoker copyRecipe} {release : Release}
    {s t sl tl next : Custody c (permits c)} {l r : Grant c (permits c)} {actual seen : Observation Unit Unit}
    {R : Custody c (permits c) → Custody c (permits c) → Prop}
    (left : Responds release s l sl actual) (right : Responds release t r tl actual) (states : R sl tl)
    (given : Responds release s l next seen) : ∃ t', Responds release t r t' seen ∧ R next t' := by
  obtain ⟨rfl, rfl⟩ := given.unique left
  exact ⟨tl, right, states⟩

private theorem same_view (f : CopyCase bit useLast) {next : Custody f.cut (permits f.cut)}
    {l : Ledger f.cut (permits f.cut)} (held : next.current = some ⟨f.cut, rfl, l⟩)
    (balance : l.balance = 3#usize) (credit : l.priorCredit = 0) : cutView next = cutView (start f.cut) := by
  simp only [cutView, held, Option.map_some]
  change some (l.balance, l.priorCredit) = some (f.cut.balance, 0)
  rw [balance, credit, f.balance]

private theorem certificate (f : CopyCase bit useLast) {renewed : Custody f.cut (permits f.cut)}
    {l : Ledger f.cut (permits f.cut)} (held : renewed.current = some ⟨f.cut, rfl, l⟩)
    (balance : l.balance = 3#usize) (credit : l.priorCredit = 0)
    (retried : Responds copyLimits renewed ((refillWorld f.cut).left .refill) (spent f.cut) (completedAt f))
    (direct : Responds copyLimits (start f.cut) ((refillWorld f.cut).right .refill) (spent f.cut) (completedAt f)) :
    Hides (refillWorld f.cut) copyLimits copyLimits renewed (start f.cut) := by
  refine ⟨Related f.cut renewed, ⟨?_, ?_⟩, .waiting⟩
  · intro s t states
    cases states with
    | waiting => exact same_view f held balance credit
    | finished => rfl
  · intro s t states h next seen given
    cases states with
    | waiting =>
      cases h with
      | refill => exact matched_row retried direct .finished given
      | inconsistent =>
        exact matched_row (rejected_funding copyLimits renewed l held 1 (by decide) balance)
          (rejected_funding copyLimits (start f.cut) (Ledger.initial _ _) rfl 0 (by decide) f.balance) .waiting given
    | finished => exact matched_row (.rejection rfl) (.rejection rfl) .finished given

/-- The generated denial renews its actual owner before exposure. Either fresh
one-entry refill pays four to publish the same map, spends custody and returns
the same completed execution. Both receipt ordinals come from that execution. -/
theorem generated_refill (f : CopyCase bit useLast) :
    ∃ renewed, PrivatePrefix (fun _ (_ : Input) => False) copyLimits (start f.cut) [oldGrant f.cut] renewed ∧
      Hides (refillWorld f.cut) copyLimits copyLimits renewed (start f.cut) ∧
      Responds copyLimits renewed ((refillWorld f.cut).left .refill) (spent f.cut) (completedAt f) ∧
      Responds copyLimits (start f.cut) ((refillWorld f.cut).right .refill) (spent f.cut) (completedAt f) ∧
      outputCost (completed bit (!bit)) + (0#usize).val = f.cut.balance.val + 1 ∧
      f.replay.execution.stop = .Completed ∧
      f.cut.origin.first.owner = some f.cut.origin.paused.attempted ∧
      Journal.receipt f.replay.execution.journal 0#usize = ok (some f.cut.origin.first) ∧
      Journal.receipt f.replay.execution.journal 1#usize = ok (some f.replay.second) := by
  obtain ⟨renewed, l, held, generation, balance, credit, denied, _⟩ := renewal f copyLimits
  let initial := Ledger.initial f.cut (permits f.cut)
  obtain ⟨lp, _⟩ := publication f copyLimits renewed l held 1 (by decide) generation balance large (releasedAt f 1)
  obtain ⟨rp, debit⟩ := publication f copyLimits (start f.cut) initial rfl 0 (by decide) rfl f.balance large (releasedAt f 0)
  have direct := native_row f copyLimits rp f.replay.resumeRun.emitted
  have funds : l.balance.val + 1 = (4#usize).val := by rw [balance]; rfl
  have directFunds : initial.balance.val + 1 = (4#usize).val := by change f.cut.balance.val + 1 = _; rw [f.balance]; rfl
  have equal := stable_release f.cut copyLimits copyLimits renewed (start f.cut) l initial held rfl
    ((refillWorld f.cut).left .refill) ((refillWorld f.cut).right .refill) generation rfl funds directFunds
    rfl _ _ (chargedAt f) rfl
  have retried : Responds copyLimits renewed ((refillWorld f.cut).left .refill) (spent f.cut) (completedAt f) :=
    ⟨lp, equal.trans direct.attempted⟩
  exact ⟨renewed, .deny (fun _ h => h) rfl denied (.expose _), certificate f held balance credit retried direct,
    retried, direct, debit, f.replay.complete, f.cut.origin.owner_and_receipt.1, f.first ▸ f.replay.order.1, f.replay.order.2⟩

/-- One actual private denial versus the empty private plan. Both public
handles remain available to every later client at their original assignments. -/
theorem private_denial_hides (f : CopyCase bit useLast) :
    HidesAfter (refillWorld f.cut) copyLimits copyLimits (fun _ _ => False) (fun _ _ => False)
      (start f.cut) (start f.cut) [oldGrant f.cut] [] := by
  obtain ⟨renewed, prefixSteps, hidden, _⟩ := generated_refill f
  exact ⟨renewed, _, prefixSteps, .expose _, hidden⟩

/-- The inconsistent allowance is rejected at balance three. The fresh refill
commits, and submitting that same refill again reaches the spent owner. -/
theorem single_use_refill (f : CopyCase bit useLast) :
    ∃ renewed, PrivatePrefix (fun _ (_ : Input) => False) copyLimits (start f.cut) [oldGrant f.cut] renewed ∧
      let requests : List Input := [.inconsistent, .refill, .refill]
      let rejected : Observation Unit Unit := ⟨.rejected, ok .rejected⟩
      let seen := [rejected, completedAt f, rejected]
      Schedule copyLimits (refillWorld f.cut).left renewed requests seen (spent f.cut) ∧
      Schedule copyLimits (refillWorld f.cut).right (start f.cut) requests seen (spent f.cut) := by
  obtain ⟨renewed, prefixSteps, _, retried, direct, _⟩ := generated_refill f
  obtain ⟨next, l, held, _, balance, _, denied, _⟩ := renewal f copyLimits
  have same : renewed = next := prefixSteps.unique (.deny (fun _ h => h) rfl denied (.expose _))
  subst next
  have badLeft := rejected_funding copyLimits renewed l held 1 (by decide) balance
  have badRight := rejected_funding copyLimits (start f.cut) (Ledger.initial _ _) rfl 0 (by decide) f.balance
  exact ⟨renewed, prefixSteps, .cons badLeft (.cons retried (.cons (.rejection rfl) (.nil _))),
    .cons badRight (.cons direct (.cons (.rejection rfl) (.nil _)))⟩

private theorem no_hiding_after {Handle : Type} {c : Cut invoker copyRecipe} {release : Release}
    {world : World Handle c (permits c)} {s next : Custody c (permits c)} {grant : Grant c (permits c)}
    (prefixSteps : PrivatePrefix (fun _ (_ : Handle) => False) release s [grant] next)
    (separated : ¬ Hides world release release next s) :
    ¬ HidesAfter world release release (fun _ _ => False) (fun _ _ => False) s s [grant] [] := by
  rintro ⟨l, r, lp, rp, cert⟩
  rw [lp.unique prefixSteps, rp.unique (.expose s)] at cert
  exact separated cert

/-- Reintroducing the identical old grant distinguishes these very cuts. The
immutable receipt is indexed by the common cut, and the live balances and
credit totals agree. The direct side gives the exact refusal while the
renewed side rejects the stale submission and leaves its owner untouched. -/
theorem retained_handle_distinguishes (f : CopyCase bit useLast) :
    ∃ renewed, cutView renewed = cutView (start f.cut) ∧
      Responds copyLimits (start f.cut) ((retainedWorld f.cut).right .retained) renewed
        ⟨.refused f.cut.current denial, ok (.refused f.cut.current denial)⟩ ∧
      Responds copyLimits renewed ((retainedWorld f.cut).left .retained) renewed ⟨.rejected, ok .rejected⟩ ∧
      ¬ HidesAfter (retainedWorld f.cut) copyLimits copyLimits (fun _ _ => False) (fun _ _ => False)
        (start f.cut) (start f.cut) [oldGrant f.cut] [] := by
  obtain ⟨next, l, held, _, balance, credit, refused, stale⟩ := renewal f copyLimits
  have separated : ¬ Hides (retainedWorld f.cut) copyLimits copyLimits next (start f.cut) :=
    distinguish .retained stale refused (by intro same; cases same)
  exact ⟨next, same_view f held balance credit, refused, stale,
    no_hiding_after (.deny (fun _ h => h) rfl refused (.expose next)) separated⟩

/-- Even without the old handle, a generation-sensitive release distinguishes
the two fresh, equally funded requests. The published map, zero remainder and
spent custody agree. The actual worker pauses or finishes on the same source. -/
theorem attempt_sensitive_distinguishes (f : CopyCase bit useLast) :
    ∃ renewed, cutView renewed = cutView (start f.cut) ∧
      Responds attemptLimits renewed ((refillWorld f.cut).left .refill) (spent f.cut) (completedAt f) ∧
      Responds attemptLimits (start f.cut) ((refillWorld f.cut).right .refill) (spent f.cut) (pausedAt f) ∧
      (completedAt f).worker ≠ (pausedAt f).worker ∧ f.replay.execution.stop = .Completed ∧
      outputCost (completed bit (!bit)) + (0#usize).val = f.cut.balance.val + 1 ∧
      ¬ HidesAfter (refillWorld f.cut) attemptLimits attemptLimits (fun _ _ => False) (fun _ _ => False)
        (start f.cut) (start f.cut) [oldGrant f.cut] [] := by
  obtain ⟨renewed, l, held, generation, balance, credit, denied, _⟩ := renewal f attemptLimits
  obtain ⟨lp, _⟩ := publication f attemptLimits renewed l held 1 (by decide) generation balance large (releasedAt f 1)
  obtain ⟨rp, debit⟩ := publication f attemptLimits (start f.cut) (Ledger.initial _ _) rfl 0 (by decide) rfl f.balance small rfl
  have retried := native_row f attemptLimits lp f.replay.resumeRun.emitted
  have direct := native_row f attemptLimits rp f.replay.denied
  have different : (completedAt f).worker ≠ (pausedAt f).worker := by intro same; cases same
  have separated : ¬ Hides (refillWorld f.cut) attemptLimits attemptLimits renewed (start f.cut) :=
    distinguish .refill retried direct (fun same => different (congrArg Observation.worker same))
  exact ⟨renewed, same_view f held balance credit, retried, direct, different, f.replay.complete, debit,
    no_hiding_after (.deny (fun _ h => h) rfl denied (.expose renewed)) separated⟩

/-- The existing generated cap-six fixture can fail or diverge after it pays
for the context map. An independent replay goes to the already spent owner. -/
theorem outer_worker_rows (diverges : Bool) :
    ∃ (i : vave.continuation.protected.Invoker Unit Unit) (c : Cut i copyRecipe)
      (p : Cut i copyRecipe → Nat → Nat → Prop) (s : Custody c p) (grant : Grant c p),
      Responds copyLimits s grant (Custody.spent c p)
        ⟨.dispatch (completed true false) 0#usize large, if diverges then .div else .fail .panic⟩ ∧
      outputCost (completed true false) + (0#usize).val = c.balance.val + grant.credit ∧
      Responds copyLimits (Custody.spent c p) grant (Custody.spent c p) ⟨.rejected, ok .rejected⟩ := by
  obtain ⟨_, _, _, _, published, debit, _, worked, _⟩ :=
    Minerva.Verification.ReceiptIndexedResume.Examples.outer_native_spends diverges
  exact ⟨_, _, _, _, _, ⟨published, worked⟩, debit, .rejection rfl⟩

end Minerva.Verification.ReceiptRetryHiding.Examples

/-- info: 'Minerva.Verification.ReceiptRetryHiding.Examples.CopyCase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptRetryHiding.Examples.CopyCase

/-- info: 'Minerva.Verification.ReceiptRetryHiding.Examples.copy_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptRetryHiding.Examples.copy_case

/-- info: 'Minerva.Verification.ReceiptRetryHiding.Examples.permits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptRetryHiding.Examples.permits

/-- info: 'Minerva.Verification.ReceiptRetryHiding.Examples.Input' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptRetryHiding.Examples.Input

/-- info: 'Minerva.Verification.ReceiptRetryHiding.Examples.SavedInput' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptRetryHiding.Examples.SavedInput

/-- info: 'Minerva.Verification.ReceiptRetryHiding.Examples.oldGrant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptRetryHiding.Examples.oldGrant

/-- info: 'Minerva.Verification.ReceiptRetryHiding.Examples.retainedWorld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptRetryHiding.Examples.retainedWorld

/-- info: 'Minerva.Verification.ReceiptRetryHiding.Examples.refillWorld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptRetryHiding.Examples.refillWorld

/-- info: 'Minerva.Verification.ReceiptRetryHiding.Examples.denial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptRetryHiding.Examples.denial

/-- info: 'Minerva.Verification.ReceiptRetryHiding.Examples.completedAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptRetryHiding.Examples.completedAt

/-- info: 'Minerva.Verification.ReceiptRetryHiding.Examples.pausedAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptRetryHiding.Examples.pausedAt

/-- info: 'Minerva.Verification.ReceiptRetryHiding.Examples.attemptLimits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptRetryHiding.Examples.attemptLimits

/-- info: 'Minerva.Verification.ReceiptRetryHiding.Examples.generated_refill' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptRetryHiding.Examples.generated_refill

/-- info: 'Minerva.Verification.ReceiptRetryHiding.Examples.private_denial_hides' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptRetryHiding.Examples.private_denial_hides

/-- info: 'Minerva.Verification.ReceiptRetryHiding.Examples.single_use_refill' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptRetryHiding.Examples.single_use_refill

/-- info: 'Minerva.Verification.ReceiptRetryHiding.Examples.retained_handle_distinguishes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptRetryHiding.Examples.retained_handle_distinguishes

/-- info: 'Minerva.Verification.ReceiptRetryHiding.Examples.attempt_sensitive_distinguishes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptRetryHiding.Examples.attempt_sensitive_distinguishes

/-- info: 'Minerva.Verification.ReceiptRetryHiding.Examples.outer_worker_rows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ReceiptRetryHiding.Examples.outer_worker_rows
