/-!
# Verdict logic

Competing hypotheses about how a store of checker verdicts publishes, shows and combines
them, on core Lean 4.31 with no imports. What happened in a run (`Attempt`) is kept apart from
what the store observes of it (`Seen`, through an observation function); policies see only the
observation and the record. The README lists each statement with its theorem. Every statement
here is about the model. Nothing here runs any tool.
-/

namespace VerdictLogic

/-! ## What happened, what is observed, what is recorded -/

/-- What really happened in one run of a checker. Concluded: `pass`, `opened` (accepted with an
admitted gap), `fail` (rejected, including a non-zero exit). Not concluded: `cut` (a negative was
printed and the baseline runner, the one `draftSeen` models, recovers it), `lost` (a negative was
printed and the baseline runner does not recover it, whatever the reason: a stop without an exit
status of its own, a negative beyond the kept prefix of a truncated capture or only partly within
it, a deadline reached after a zero exit while a descendant holds the output open), `silent` (no
negative printed, the runner's own read error included). -/
inductive Truth where
  | pass | opened | fail | cut | lost | silent
  deriving DecidableEq, Repr

/-- The runs that count against a pass: everything but `pass` and `silent`. -/
def Truth.negative : Truth → Bool
  | .opened | .fail | .cut | .lost => true
  | .pass | .silent => false

/-- What the store observes as a run's result: a concluded outcome, or `stopped` (the runner
returned an error and no outcome). -/
inductive Result where
  | pass | opened | fail | stopped
  deriving DecidableEq, Repr

/-- The observed results that count against a pass. -/
def Result.negative : Result → Bool
  | .opened | .fail => true
  | .pass | .stopped => false

/-- A verdict a record can carry. -/
inductive Verdict where
  | pass | opened | fail
  deriving DecidableEq, Repr

/-- One run as it happened: the key read before it (`pre`), the key its checker read (`read`),
what it yielded (`truth`), the key a read after it would see (`post`, `none` if unreadable),
and whether a store update would take effect if the policy requested one (`writes`). A key is
an abstract value. -/
structure Attempt (K : Type) where
  pre : K
  read : K
  truth : Truth
  post : Option K
  writes : Bool
  deriving DecidableEq, Repr

/-- What the store observes of a run: the key read before, the result, and whether a read
after the run happened and found the key read before (`bound`). -/
structure Seen (K : Type) where
  pre : K
  result : Result
  bound : Bool
  deriving DecidableEq, Repr

/-- A record: the key it was published against, its verdict, and whether it is on hold. -/
structure Record (K : Type) where
  key : K
  verdict : Verdict
  held : Bool
  deriving DecidableEq, Repr

/-- At most one record per piece of evidence. -/
abbrev Store (K : Type) := Option (Record K)

/-- What is shown for a key. -/
inductive Status where
  | missing | stale | held | current (v : Verdict)
  deriving DecidableEq, Repr

section Model
variable {K : Type} [DecidableEq K]

/-- Steady: when the key a read after the run would see equals the key read before, the checker
read that key. A hypothesis on histories, never an input to a policy. -/
def Attempt.Steady (a : Attempt K) : Prop := a.post = some a.pre → a.read = a.pre

instance (a : Attempt K) : Decidable a.Steady := by unfold Attempt.Steady; exact inferInstance

/-- Every attempt of a history is steady. -/
def AllSteady (h : List (Attempt K)) : Prop := ∀ a ∈ h, a.Steady

instance (h : List (Attempt K)) : Decidable (AllSteady h) := by
  unfold AllSteady; exact inferInstance

/-- In every attempt of a history, a store update would take effect if the policy requested one. -/
def AllWritten (h : List (Attempt K)) : Prop := ∀ a ∈ h, a.writes = true

instance (h : List (Attempt K)) : Decidable (AllWritten h) := by
  unfold AllWritten; exact inferInstance

/-- What is shown for `k`, where `k` is the key in force at the time of the query, supplied by
the caller: missing without a record, stale when the record's key is not `k`, held when it is
on hold, otherwise its verdict as current. In the model freshness depends on the record's key
alone; there is no notion of a check's outputs. -/
def status : Store K → K → Status
  | none, _ => .missing
  | some r, k => if r.key = k then (if r.held then .held else .current r.verdict) else .stale

/-- A record's key and verdict, its hold flag forgotten. -/
def core : Store K → Option (K × Verdict)
  | none => none
  | some r => some (r.key, r.verdict)

/-- An observation function: what the store observes of a run. -/
abbrev Observe (K : Type) := Attempt K → Seen K

/-- A `pass`, `opened`, `fail` or `cut` attempt yields its outcome (`cut` as a failure), bound when
`post = some pre`; a `lost` or `silent` attempt yields `stopped`, unbound. -/
def draftSeen (a : Attempt K) : Seen K :=
  match a.truth with
  | .pass => ⟨a.pre, .pass, decide (a.post = some a.pre)⟩
  | .opened => ⟨a.pre, .opened, decide (a.post = some a.pre)⟩
  | .fail | .cut => ⟨a.pre, .fail, decide (a.post = some a.pre)⟩
  | .lost | .silent => ⟨a.pre, .stopped, false⟩

/-- A `lost` attempt yields a failure, bound when `post = some pre`; every other attempt is
observed as by `draftSeen`. -/
def captureSeen (a : Attempt K) : Seen K :=
  match a.truth with
  | .lost => ⟨a.pre, .fail, decide (a.post = some a.pre)⟩
  | _ => draftSeen a

/-- A publication rule: from a record and an observation, the next record. -/
abbrev Rule (K : Type) := Store K → Seen K → Store K

/-- One run: the rule applies to the observation when a store update would take effect; otherwise
the store is unchanged. -/
def step (r : Rule K) (o : Observe K) (s : Store K) (a : Attempt K) : Store K :=
  if a.writes then r s (o a) else s

/-- The record after a history, from no record. -/
def replay (r : Rule K) (o : Observe K) (h : List (Attempt K)) : Store K :=
  h.foldl (step r o) none

/-- One step of `lastTruth`: an attempt whose checker read `k` and that was not `silent`. -/
def noteTruth (k : K) (t : Option Truth) (a : Attempt K) : Option Truth :=
  if a.read = k ∧ a.truth ≠ .silent then some a.truth else t

/-- What really happened in the last attempt, `silent` ones excluded, whose checker read `k`. -/
def lastTruth (k : K) (h : List (Attempt K)) : Option Truth := h.foldl (noteTruth k) none

/-- One step of `lastSeen`: an attempt observed under `k` with an outcome. -/
def noteSeen (o : Observe K) (k : K) (t : Option Result) (a : Attempt K) : Option Result :=
  if (o a).pre = k ∧ (o a).result ≠ .stopped then some (o a).result else t

/-- The last observed outcome, `stopped` excluded, among the attempts observed under `k`. -/
def lastSeen (o : Observe K) (k : K) (h : List (Attempt K)) : Option Result :=
  h.foldl (noteSeen o k) none

/-! ## One parameterised rule -/

/-- What a rule does with one observation. -/
inductive Action where
  | keep | put (v : Verdict) | hold
  deriving DecidableEq, Repr

/-- A policy chooses an action from: does the record carry the observed `pre` key, the observed
result, and was the observation bound. Nothing else. -/
abbrev Policy := Bool → Result → Bool → Action

/-- The record carries key `k`. -/
def sameKey : Store K → K → Bool
  | none, _ => false
  | some r, k => decide (r.key = k)

/-- `keep` leaves the store; `put v` publishes `v` against key `k`, not held; `hold` puts the
record, if any, on hold. -/
def act : Action → Store K → K → Store K
  | .keep, s, _ => s
  | .put v, _, k => some ⟨k, v, false⟩
  | .hold, s, _ => s.map fun r => { r with held := true }

/-- The rule of a policy: it sees the record and the observation only. -/
def rule (p : Policy) : Rule K := fun s x => act (p (sameKey s x.pre) x.result x.bound) s x.pre

end Model

/-- A bound outcome publishes itself; an unbound outcome and `stopped` keep the store. -/
def merciAsRead : Policy := fun _ r b =>
  match r, b with
  | .pass, true => .put .pass
  | .opened, true => .put .opened
  | .fail, true => .put .fail
  | _, _ => .keep

/-- The cache rule: a run observed under the record's key changes nothing; otherwise a bound
outcome publishes itself. -/
def memo : Policy := fun same r b =>
  if same then .keep else
    match r, b with
    | .pass, true => .put .pass
    | .opened, true => .put .opened
    | .fail, true => .put .fail
    | _, _ => .keep

/-- Fail on any error: only a bound `pass` or `opened` publishes itself; everything else,
`stopped` included, publishes a failure. -/
def failClosed : Policy := fun _ r b =>
  match r, b with
  | .pass, true => .put .pass
  | .opened, true => .put .opened
  | _, _ => .put .fail

/-- Bind negatives to the pre-run key: every observed negative publishes, bound or not; a pass
only when bound; `stopped` keeps. -/
def bindNegatives : Policy := fun _ r b =>
  match r, b with
  | .pass, true => .put .pass
  | .pass, false => .keep
  | .opened, _ => .put .opened
  | .fail, _ => .put .fail
  | .stopped, _ => .keep

/-- `bindNegatives`, and `stopped` or an unbound pass under the record's key holds it. -/
def contest : Policy := fun same r b =>
  match r, b with
  | .stopped, _ => if same then .hold else .keep
  | .pass, false => if same then .hold else .keep
  | _, _ => bindNegatives same r b

/-- Bound outcomes publish; an unbound negative holds the record; an unbound pass and `stopped`
keep. -/
def holdKeep : Policy := fun _ r b =>
  match r, b with
  | .pass, true => .put .pass
  | .opened, true => .put .opened
  | .fail, true => .put .fail
  | .pass, false => .keep
  | .stopped, _ => .keep
  | _, false => .hold

/-- `holdKeep`, and `stopped` under the record's key holds it. -/
def holdHold : Policy := fun same r b =>
  match r with
  | .stopped => if same then .hold else .keep
  | _ => holdKeep same r b

/-- `holdKeep`, and every `stopped` holds the record, whatever key it was observed under. -/
def holdStopped : Policy := fun same r b =>
  match r with
  | .stopped => .hold
  | _ => holdKeep same r b

/-- Publish every outcome against `pre`, bound or not; `stopped` keeps. -/
def noReread : Policy := fun _ r _ =>
  match r with
  | .pass => .put .pass
  | .opened => .put .opened
  | .fail => .put .fail
  | .stopped => .keep

/-- The constant rule: never change the store. -/
def keepAll : Policy := fun _ _ _ => .keep

/-! ## Hypotheses, each relative to an observation function `o` -/

section Hypotheses
variable {K : Type} [DecidableEq K]

/-- V0: after any history, a run that passed, whose key reads back unchanged and whose store
update would take effect shows its key as a current pass. -/
def V0 (o : Observe K) (r : Rule K) : Prop :=
  ∀ (h : List (Attempt K)) (a : Attempt K), a.truth = .pass → a.post = some a.pre →
    a.writes = true → status (step r o (replay r o h) a) a.pre = .current .pass

/-- V1t, no hidden failure survives: in a steady history in which every store update would take
effect, if
among the attempts whose checker read `k` the last that was not `silent` was negative, `k` is
not shown as a current pass. -/
def V1t (o : Observe K) (r : Rule K) : Prop :=
  ∀ (h : List (Attempt K)) (k : K) (t : Truth), AllSteady h → AllWritten h →
    lastTruth k h = some t → t.negative = true → status (replay r o h) k ≠ .current .pass

/-- V1o, no observed failure survives: in a history in which every store update would take effect,
if among the attempts observed under `k` the last observed outcome was negative, `k` is not
shown as a current pass. -/
def V1o (o : Observe K) (r : Rule K) : Prop :=
  ∀ (h : List (Attempt K)) (k : K) (res : Result), AllWritten h →
    lastSeen o k h = some res → res.negative = true → status (replay r o h) k ≠ .current .pass

/-- V2, a `silent` run is never a verdict: after any history, a `silent` run leaves the record's
key and verdict as they were. It says nothing of `lost` or `cut` runs. -/
def V2 (o : Observe K) (r : Rule K) : Prop :=
  ∀ (h : List (Attempt K)) (a : Attempt K), a.truth = .silent →
    core (step r o (replay r o h) a) = core (replay r o h)

/-- V3, a `silent` rerun puts the record on hold: after any history whose record carries key
`a.pre`, a `silent` run `a` whose store update would take effect leaves `a.pre` shown as held.
It says nothing of `lost` or `cut` runs, which are unconcluded too. -/
def V3 (o : Observe K) (r : Rule K) : Prop :=
  ∀ (h : List (Attempt K)) (a : Attempt K) (rec : Record K), a.truth = .silent →
    a.writes = true → replay r o h = some rec → rec.key = a.pre →
      status (step r o (replay r o h) a) a.pre = .held

/-- V4, a `silent` rerun changes nothing: after any history, a `silent` run leaves the store as
it was. It says nothing of `lost` or `cut` runs, which are unconcluded too: a rule can meet V4
and still change the store on a `lost` run it observes as a failure. -/
def V4 (o : Observe K) (r : Rule K) : Prop :=
  ∀ (h : List (Attempt K)) (a : Attempt K), a.truth = .silent →
    step r o (replay r o h) a = replay r o h

/-- V5, a record speaks only for its key: in a steady history, a key shown as a current pass was
read by the checker of an attempt of the history that passed. -/
def V5 (o : Observe K) (r : Rule K) : Prop :=
  ∀ (h : List (Attempt K)) (k : K), AllSteady h → status (replay r o h) k = .current .pass →
    ∃ a ∈ h, a.read = k ∧ a.truth = .pass

/-- V9, a change of key or verdict is bound to the key the checker read: after any history,
whenever a steady attempt leaves a record, either the previous record had that key and verdict,
or the record's key is the key the attempt's checker read. Only the pair of key and verdict is
compared, so a step that keeps the pair and changes `held`, releasing a hold included, is exempt
whatever key the checker read. -/
def V9 (o : Observe K) (r : Rule K) : Prop :=
  ∀ (h : List (Attempt K)) (a : Attempt K) (rec : Record K), a.Steady →
    step r o (replay r o h) a = some rec →
      core (replay r o h) = some (rec.key, rec.verdict) ∨ rec.key = a.read

/-- The report's cache rule as a hypothesis: after any history whose record carries key `a.pre`,
a run `a` leaves the store as it was. -/
def Memo (o : Observe K) (r : Rule K) : Prop :=
  ∀ (h : List (Attempt K)) (a : Attempt K) (rec : Record K), replay r o h = some rec →
    rec.key = a.pre → step r o (replay r o h) a = replay r o h

end Hypotheses

/-! ## Lemmas -/

section Lemmas
variable {K : Type} [DecidableEq K]

theorem store_of_current_pass {s : Store K} {k : K} (h : status s k = .current .pass) :
    s = some ⟨k, .pass, false⟩ := by
  cases s with
  | none => simp [status] at h
  | some r =>
    obtain ⟨key, v, held⟩ := r
    simp only [status] at h
    by_cases hk : key = k
    · subst hk
      cases held <;> cases v <;> simp_all
    · simp [hk] at h

theorem status_hold_ne (s : Store K) (k' k : K) : status (act .hold s k') k ≠ .current .pass := by
  cases s with
  | none => simp [act, status]
  | some r =>
    simp only [act, Option.map, status]
    split <;> simp

theorem status_put_iff (v : Verdict) (s : Store K) (k' k : K) :
    status (act (.put v) s k') k = .current .pass ↔ v = .pass ∧ k' = k := by
  simp only [act, status]
  by_cases hk : k' = k
  · simp [hk]
  · simp [hk]

omit [DecidableEq K] in
theorem core_hold (s : Store K) (k : K) : core (act .hold s k) = core s := by
  cases s <;> rfl

omit [DecidableEq K] in
theorem step_of_writes {r : Rule K} {o : Observe K} {s : Store K} {a : Attempt K}
    (hw : a.writes = true) : step r o s a = r s (o a) := by
  simp [step, hw]

omit [DecidableEq K] in
theorem step_of_not_writes {r : Rule K} {o : Observe K} {s : Store K} {a : Attempt K}
    (hw : a.writes = false) : step r o s a = s := by
  simp [step, hw]

end Lemmas

/-! ## Properties of observation functions -/

section Observations
variable {K : Type} [DecidableEq K]

/-- What both modelled runners satisfy: the observed `pre` is the key read before; a bound
observation read the key back unchanged; an observed pass passed; a run that passed and reads
back unchanged is observed as a bound pass; a `silent` run is observed as `stopped`, unbound. -/
structure Observe.Std (o : Observe K) : Prop where
  pre : ∀ a, (o a).pre = a.pre
  bound : ∀ a, (o a).bound = true → a.post = some a.pre
  pass : ∀ a, (o a).result = .pass → a.truth = .pass
  boundPass : ∀ a, a.truth = .pass → a.post = some a.pre → (o a).result = .pass ∧ (o a).bound = true
  silent : ∀ a, a.truth = .silent → (o a).result = .stopped ∧ (o a).bound = false

theorem draftSeen_std : Observe.Std (K := K) draftSeen where
  pre a := by cases a with | mk pre read truth post writes => cases truth <;> rfl
  bound a := by cases a with | mk pre read truth post writes => cases truth <;> simp [draftSeen]
  pass a := by cases a with | mk pre read truth post writes => cases truth <;> simp [draftSeen]
  boundPass a := by
    cases a with | mk pre read truth post writes => cases truth <;> simp [draftSeen]
  silent a := by cases a with | mk pre read truth post writes => cases truth <;> simp [draftSeen]

theorem captureSeen_std : Observe.Std (K := K) captureSeen where
  pre a := by cases a with | mk pre read truth post writes => cases truth <;> rfl
  bound a := by
    cases a with | mk pre read truth post writes => cases truth <;> simp [captureSeen, draftSeen]
  pass a := by
    cases a with | mk pre read truth post writes => cases truth <;> simp [captureSeen, draftSeen]
  boundPass a := by
    cases a with | mk pre read truth post writes => cases truth <;> simp [captureSeen, draftSeen]
  silent a := by
    cases a with | mk pre read truth post writes => cases truth <;> simp [captureSeen, draftSeen]

/-- `draftSeen` cannot tell a `lost` run from a `silent` one with the same other fields. -/
theorem draftSeen_identifies_lost_with_silent (a : Attempt K) :
    draftSeen { a with truth := .lost } = draftSeen { a with truth := .silent } := rfl

/-- `captureSeen` observes every run that counts against a pass as a negative outcome. -/
theorem captureSeen_shows_negatives (a : Attempt K) (h : a.truth.negative = true) :
    (captureSeen a).result.negative = true := by
  cases a with | mk pre read truth post writes =>
    cases truth <;> simp [Truth.negative] at h <;> rfl

/-- Neither runner reads the key the checker read. -/
theorem draftSeen_ignores_read (a : Attempt K) (k : K) :
    draftSeen { a with read := k } = draftSeen a := rfl

theorem captureSeen_ignores_read (a : Attempt K) (k : K) :
    captureSeen { a with read := k } = captureSeen a := rfl

end Observations

/-! ## Local conditions on a policy, and what they give for every history -/

/-- A bound pass publishes a pass. -/
def Policy.PublishesBoundPass (p : Policy) : Prop := ∀ same, p same .pass true = .put .pass

/-- An observed negative neither keeps nor publishes a pass; a pass is published only for a
bound pass. -/
def Policy.KeepsNegatives (p : Policy) : Prop :=
  (∀ same r b, r.negative = true → p same r b ≠ .keep ∧ p same r b ≠ .put .pass) ∧
  (∀ same r b, p same r b = .put .pass → r = .pass ∧ b = true)

/-- `stopped` neither keeps nor publishes a pass. -/
def Policy.GuardsStopped (p : Policy) : Prop :=
  ∀ same, p same .stopped false ≠ .keep ∧ p same .stopped false ≠ .put .pass

/-- A pass is published only for a bound pass. -/
def Policy.PassOnlyBound (p : Policy) : Prop :=
  ∀ same r b, p same r b = .put .pass → r = .pass ∧ b = true

/-- Only bound observations publish. -/
def Policy.PutsOnlyBound (p : Policy) : Prop := ∀ same r b v, p same r b = .put v → b = true

/-- `stopped` keeps or holds. -/
def Policy.ErrorsNoVerdict (p : Policy) : Prop :=
  ∀ same, p same .stopped false = .keep ∨ p same .stopped false = .hold

/-- `stopped` under the record's key holds. -/
def Policy.HoldsOnError (p : Policy) : Prop := p true .stopped false = .hold

/-- `stopped` keeps. -/
def Policy.KeepsOnError (p : Policy) : Prop := ∀ same, p same .stopped false = .keep

/-- An observation under the record's key keeps. -/
def Policy.KeepsSameKey (p : Policy) : Prop := ∀ r b, p true r b = .keep

section Sufficient
variable {K : Type} [DecidableEq K]

/-- The policy takes the current pass off whatever a negative run is observed as, under `o`. -/
def Covers (o : Observe K) (p : Policy) : Prop :=
  ∀ a : Attempt K, a.truth.negative = true → a.Steady → a.writes = true →
    ∀ same, p same (o a).result (o a).bound ≠ .keep ∧ p same (o a).result (o a).bound ≠ .put .pass

theorem covers_captureSeen (p : Policy) (hp : p.KeepsNegatives) : Covers (K := K) captureSeen p :=
  fun a ha _ _ same => hp.1 same _ _ (captureSeen_shows_negatives a ha)

theorem covers_draftSeen (p : Policy) (hp : p.KeepsNegatives) (hs : p.GuardsStopped) :
    Covers (K := K) draftSeen p := by
  intro a ha _ _ same
  cases a with | mk pre read truth post writes =>
    cases truth <;> simp [Truth.negative] at ha
    · exact hp.1 same .opened _ rfl
    · exact hp.1 same .fail _ rfl
    · exact hp.1 same .fail _ rfl
    · exact hs same

theorem v0_of (o : Observe K) (ho : o.Std) (p : Policy) (hp : p.PublishesBoundPass) :
    V0 o (rule p) := by
  intro h a ht hpost hw
  rw [step_of_writes hw]
  obtain ⟨hr, hb⟩ := ho.boundPass a ht hpost
  show status (act (p _ (o a).result (o a).bound) _ (o a).pre) a.pre = _
  rw [hr, hb, hp, ho.pre]
  exact (status_put_iff .pass _ a.pre a.pre).2 ⟨rfl, rfl⟩

theorem v1t_step (o : Observe K) (ho : o.Std) (p : Policy) (hp : p.KeepsNegatives)
    (hc : Covers o p) (k : K) (s : Store K) (acc : Option Truth) (a : Attempt K)
    (ha : a.Steady) (hw : a.writes = true)
    (inv : ∀ t, acc = some t → t.negative = true → status s k ≠ .current .pass) :
    ∀ t, noteTruth k acc a = some t → t.negative = true →
      status (step (rule p) o s a) k ≠ .current .pass := by
  intro t hn hneg
  rw [step_of_writes hw]
  show status (act (p (sameKey s (o a).pre) (o a).result (o a).bound) s (o a).pre) k ≠ _
  generalize hact : p (sameKey s (o a).pre) (o a).result (o a).bound = action
  unfold noteTruth at hn
  by_cases hcase : a.read = k ∧ a.truth ≠ .silent
  · rw [if_pos hcase] at hn
    cases hn
    have h1 := hc a hneg ha hw (sameKey s (o a).pre)
    rw [hact] at h1
    cases action with
    | keep => exact absurd rfl h1.1
    | put v =>
      intro hcp
      have hv := ((status_put_iff v s _ k).1 hcp).1
      subst hv
      exact h1.2 rfl
    | hold => exact status_hold_ne s _ k
  · rw [if_neg hcase] at hn
    have hs := inv t hn hneg
    cases action with
    | keep => exact hs
    | hold => exact status_hold_ne s _ k
    | put v =>
      intro hcp
      obtain ⟨hv, hpre⟩ := (status_put_iff v s _ k).1 hcp
      subst hv
      obtain ⟨hres, hb⟩ := hp.2 _ _ _ hact
      have htruth := ho.pass a hres
      have hread := ha (ho.bound a hb)
      apply hcase
      exact ⟨hread.trans ((ho.pre a).symm.trans hpre), by rw [htruth]; decide⟩

theorem v1t_fold (o : Observe K) (ho : o.Std) (p : Policy) (hp : p.KeepsNegatives)
    (hc : Covers o p) (k : K) :
    ∀ (h : List (Attempt K)) (s : Store K) (acc : Option Truth), AllSteady h → AllWritten h →
      (∀ t, acc = some t → t.negative = true → status s k ≠ .current .pass) →
      ∀ t, h.foldl (noteTruth k) acc = some t → t.negative = true →
        status (h.foldl (step (rule p) o) s) k ≠ .current .pass := by
  intro h
  induction h with
  | nil => intro s acc _ _ inv; exact inv
  | cons a t ih =>
    intro s acc hs hw inv
    apply ih
    · intro b hb; exact hs b (List.mem_cons_of_mem _ hb)
    · intro b hb; exact hw b (List.mem_cons_of_mem _ hb)
    · exact v1t_step o ho p hp hc k s acc a (hs a (List.mem_cons_self ..))
        (hw a (List.mem_cons_self ..)) inv

/-- Under an observation function meeting `Std`, a policy that keeps negatives and covers every
negative run as `o` observes it meets V1t, for histories of every length. -/
theorem v1t_of (o : Observe K) (ho : o.Std) (p : Policy) (hp : p.KeepsNegatives)
    (hc : Covers o p) : V1t o (rule p) := by
  intro h k t hs hw hl hneg
  exact v1t_fold o ho p hp hc k h none none hs hw (by intro t' h'; cases h') t hl hneg

theorem v1o_step (o : Observe K) (p : Policy) (hp : p.KeepsNegatives) (k : K) (s : Store K)
    (acc : Option Result) (a : Attempt K) (hw : a.writes = true)
    (inv : ∀ res, acc = some res → res.negative = true → status s k ≠ .current .pass) :
    ∀ res, noteSeen o k acc a = some res → res.negative = true →
      status (step (rule p) o s a) k ≠ .current .pass := by
  intro res hn hneg
  rw [step_of_writes hw]
  show status (act (p (sameKey s (o a).pre) (o a).result (o a).bound) s (o a).pre) k ≠ _
  generalize hact : p (sameKey s (o a).pre) (o a).result (o a).bound = action
  unfold noteSeen at hn
  by_cases hcase : (o a).pre = k ∧ (o a).result ≠ .stopped
  · rw [if_pos hcase] at hn
    cases hn
    have h1 := hp.1 (sameKey s (o a).pre) _ (o a).bound hneg
    rw [hact] at h1
    cases action with
    | keep => exact absurd rfl h1.1
    | put v =>
      intro hcp
      have hv := ((status_put_iff v s _ k).1 hcp).1
      subst hv
      exact h1.2 rfl
    | hold => exact status_hold_ne s _ k
  · rw [if_neg hcase] at hn
    have hs := inv res hn hneg
    cases action with
    | keep => exact hs
    | hold => exact status_hold_ne s _ k
    | put v =>
      intro hcp
      obtain ⟨hv, hpre⟩ := (status_put_iff v s _ k).1 hcp
      subst hv
      obtain ⟨hres, _⟩ := hp.2 _ _ _ hact
      exact hcase ⟨hpre, by rw [hres]; decide⟩

theorem v1o_fold (o : Observe K) (p : Policy) (hp : p.KeepsNegatives) (k : K) :
    ∀ (h : List (Attempt K)) (s : Store K) (acc : Option Result), AllWritten h →
      (∀ res, acc = some res → res.negative = true → status s k ≠ .current .pass) →
      ∀ res, h.foldl (noteSeen o k) acc = some res → res.negative = true →
        status (h.foldl (step (rule p) o) s) k ≠ .current .pass := by
  intro h
  induction h with
  | nil => intro s acc _ inv; exact inv
  | cons a t ih =>
    intro s acc hw inv
    apply ih
    · intro b hb; exact hw b (List.mem_cons_of_mem _ hb)
    · exact v1o_step o p hp k s acc a (hw a (List.mem_cons_self ..)) inv

/-- Under every observation function, a policy that keeps negatives meets V1o, for histories of
every length. -/
theorem v1o_of (o : Observe K) (p : Policy) (hp : p.KeepsNegatives) : V1o o (rule p) := by
  intro h k res hw hl hneg
  exact v1o_fold o p hp k h none none hw (by intro r' h'; cases h') res hl hneg

theorem v2_of (o : Observe K) (ho : o.Std) (p : Policy) (hp : p.ErrorsNoVerdict) :
    V2 o (rule p) := by
  intro h a ht
  cases hw : a.writes
  · rw [step_of_not_writes hw]
  · rw [step_of_writes hw]
    obtain ⟨hr, hb⟩ := ho.silent a ht
    show core (act (p _ (o a).result (o a).bound) _ _) = _
    rw [hr, hb]
    rcases hp (sameKey (replay (rule p) o h) (o a).pre) with h1 | h1
    · rw [h1]; rfl
    · rw [h1]; exact core_hold _ _

theorem v3_of (o : Observe K) (ho : o.Std) (p : Policy) (hp : p.HoldsOnError) :
    V3 o (rule p) := by
  intro h a rec ht hw hr hk
  rw [step_of_writes hw]
  obtain ⟨hres, hb⟩ := ho.silent a ht
  show status (act (p (sameKey (replay (rule p) o h) (o a).pre) (o a).result (o a).bound)
    (replay (rule p) o h) (o a).pre) a.pre = _
  rw [hres, hb, hr, ho.pre]
  have : sameKey (some rec) a.pre = true := by simp [sameKey, hk]
  rw [this, hp]
  simp [act, Option.map, status, hk]

theorem v4_of (o : Observe K) (ho : o.Std) (p : Policy) (hp : p.KeepsOnError) :
    V4 o (rule p) := by
  intro h a ht
  cases hw : a.writes
  · exact step_of_not_writes hw
  · rw [step_of_writes hw]
    obtain ⟨hr, hb⟩ := ho.silent a ht
    show act (p _ (o a).result (o a).bound) _ _ = _
    rw [hr, hb, hp]
    rfl

theorem v5_step (o : Observe K) (ho : o.Std) (p : Policy) (hp : p.PassOnlyBound) (k : K)
    (s : Store K) (a : Attempt K) (ha : a.Steady)
    (h : status (step (rule p) o s a) k = .current .pass) :
    status s k = .current .pass ∨ (a.read = k ∧ a.truth = .pass) := by
  cases hw : a.writes
  · rw [step_of_not_writes hw] at h; exact Or.inl h
  · rw [step_of_writes hw] at h
    change status (act (p (sameKey s (o a).pre) (o a).result (o a).bound) s (o a).pre) k = _ at h
    generalize hact : p (sameKey s (o a).pre) (o a).result (o a).bound = action at h
    cases action with
    | keep => exact Or.inl h
    | hold => exact absurd h (status_hold_ne s _ k)
    | put v =>
      obtain ⟨hv, hpre⟩ := (status_put_iff v s _ k).1 h
      subst hv
      obtain ⟨hres, hb⟩ := hp _ _ _ hact
      exact Or.inr ⟨(ha (ho.bound a hb)).trans ((ho.pre a).symm.trans hpre), ho.pass a hres⟩

theorem v5_fold (o : Observe K) (ho : o.Std) (p : Policy) (hp : p.PassOnlyBound) (k : K) :
    ∀ (h : List (Attempt K)) (s : Store K), AllSteady h →
      status (h.foldl (step (rule p) o) s) k = .current .pass →
      status s k = .current .pass ∨ ∃ a ∈ h, a.read = k ∧ a.truth = .pass := by
  intro h
  induction h with
  | nil => intro s _ hcp; exact Or.inl hcp
  | cons a t ih =>
    intro s hs hcp
    rcases ih (step (rule p) o s a) (fun b hb => hs b (List.mem_cons_of_mem _ hb)) hcp with
      h1 | h1
    · rcases v5_step o ho p hp k s a (hs a (List.mem_cons_self ..)) h1 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr ⟨a, List.mem_cons_self .., h2⟩
    · obtain ⟨b, hb, hb'⟩ := h1
      exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, hb'⟩

/-- Under an observation function meeting `Std`, a policy that publishes a pass only for a bound
pass meets V5, for histories of every length. -/
theorem v5_of (o : Observe K) (ho : o.Std) (p : Policy) (hp : p.PassOnlyBound) :
    V5 o (rule p) := by
  intro h k hs hcp
  rcases v5_fold o ho p hp k h none hs hcp with h1 | h1
  · simp [status] at h1
  · exact h1

theorem v9_of (o : Observe K) (ho : o.Std) (p : Policy) (hp : p.PutsOnlyBound) :
    V9 o (rule p) := by
  intro h a rec ha hr
  cases hw : a.writes
  · rw [step_of_not_writes hw] at hr
    left; rw [hr]; rfl
  · rw [step_of_writes hw] at hr
    change act (p (sameKey (replay (rule p) o h) (o a).pre) (o a).result (o a).bound)
      (replay (rule p) o h) (o a).pre = some rec at hr
    generalize hact : p (sameKey (replay (rule p) o h) (o a).pre) (o a).result (o a).bound
      = action at hr
    cases action with
    | keep => left; simp only [act] at hr; rw [hr]; rfl
    | hold =>
      left
      revert hr
      cases replay (rule p) o h with
      | none => intro hr; simp [act] at hr
      | some r0 => intro hr; simp [act, Option.map] at hr; subst hr; rfl
    | put v =>
      right
      simp only [act, Option.some.injEq] at hr
      subst hr
      exact (ho.pre a).trans (ha (ho.bound a (hp _ _ _ _ hact))).symm

theorem memo_of (o : Observe K) (ho : o.Std) (p : Policy) (hp : p.KeepsSameKey) :
    Memo o (rule p) := by
  intro h a rec hr hk
  cases hw : a.writes
  · exact step_of_not_writes hw
  · rw [step_of_writes hw]
    show act (p _ (o a).result (o a).bound) _ _ = _
    have : sameKey (replay (rule p) o h) (o a).pre = true := by
      rw [hr, ho.pre]; simp [sameKey, hk]
    rw [this, hp]
    rfl

end Sufficient

/-! ## Impossibilities -/

section Impossible
variable {K : Type} [DecidableEq K]

/-- Under every observation function, no rule meets V0, V3 and V4, over any nonempty key type. -/
theorem no_rule_meets_v0_v3_v4 (o : Observe K) (r : Rule K) (k : K) :
    ¬ (V0 o r ∧ V3 o r ∧ V4 o r) := by
  rintro ⟨h0, h3, h4⟩
  let ap : Attempt K := ⟨k, k, .pass, some k, true⟩
  let as : Attempt K := ⟨k, k, .silent, some k, true⟩
  have hcp : status (step r o none ap) k = .current .pass := h0 [] ap rfl rfl rfl
  have hs := store_of_current_pass hcp
  have hrep : replay r o [ap] = step r o none ap := rfl
  have e4 := h4 [ap] as rfl
  have e3 := h3 [ap] as ⟨k, .pass, false⟩ rfl rfl (by rw [hrep, hs]) rfl
  rw [e4, hrep, hs] at e3
  simp [status, as] at e3

/-- Under every observation function, no rule meets V0, V1t and the report's cache rule, over any
nonempty key type. -/
theorem no_rule_meets_v0_v1t_memo (o : Observe K) (r : Rule K) (k : K) :
    ¬ (V0 o r ∧ V1t o r ∧ Memo o r) := by
  rintro ⟨h0, h1, hm⟩
  let ap : Attempt K := ⟨k, k, .pass, some k, true⟩
  let af : Attempt K := ⟨k, k, .fail, some k, true⟩
  have hcp : status (step r o none ap) k = .current .pass := h0 [] ap rfl rfl rfl
  have hs := store_of_current_pass hcp
  have hrep : replay r o [ap] = step r o none ap := rfl
  have em := hm [ap] af ⟨k, .pass, false⟩ (by rw [hrep, hs]) rfl
  have hrep2 : replay r o [ap, af] = step r o (replay r o [ap]) af := rfl
  have hsteady : AllSteady [ap, af] := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> intro _ <;> rfl
  have hwritten : AllWritten [ap, af] := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> rfl
  have hlast : lastTruth k [ap, af] = some .fail := by simp [lastTruth, noteTruth, ap, af]
  apply h1 _ k .fail hsteady hwritten hlast rfl
  rw [hrep2, em, hrep, hs]
  simp [status]

/-- Under every observation function, if some negative attempt that is steady and whose store
update would take effect is observed exactly as some `silent` attempt whose store update would
take effect, no rule meets V0, V1t and V4. -/
theorem no_rule_meets_v0_v1t_v4_when_a_failure_looks_silent (o : Observe K) (r : Rule K)
    (a b : Attempt K) (ha : a.truth.negative = true) (hb : b.truth = .silent)
    (hst : a.Steady) (hwa : a.writes = true) (hwb : b.writes = true) (heq : o a = o b) :
    ¬ (V0 o r ∧ V1t o r ∧ V4 o r) := by
  rintro ⟨h0, h1, h4⟩
  let ap : Attempt K := ⟨a.read, a.read, .pass, some a.read, true⟩
  have hcp : status (step r o none ap) a.read = .current .pass := h0 [] ap rfl rfl rfl
  have hs := store_of_current_pass hcp
  have hrep : replay r o [ap] = step r o none ap := rfl
  have e4 : step r o (replay r o [ap]) b = replay r o [ap] := h4 [ap] b hb
  have ea : step r o (replay r o [ap]) a = replay r o [ap] := by
    have h1' : step r o (replay r o [ap]) a = r (replay r o [ap]) (o a) := step_of_writes hwa
    have h2' : step r o (replay r o [ap]) b = r (replay r o [ap]) (o b) := step_of_writes hwb
    rw [h1', heq, ← h2']
    exact e4
  have hne : a.truth ≠ .silent := by intro h; rw [h] at ha; cases ha
  have hsteady : AllSteady [ap, a] := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · intro _; rfl
    · exact hst
  have hwritten : AllWritten [ap, a] := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · rfl
    · exact hwa
  have hlast : lastTruth a.read [ap, a] = some a.truth := by
    simp [lastTruth, noteTruth, ap, hne]
  apply h1 _ a.read a.truth hsteady hwritten hlast ha
  show status (step r o (replay r o [ap]) a) a.read = _
  rw [ea, hrep, hs]
  simp [status]

/-- Under every observation function that cannot tell a `lost` run from a `silent` one with the
same other fields, no rule meets V0, V1t and V4, over any nonempty key type. -/
theorem no_rule_meets_v0_v1t_v4_when_lost_looks_silent (o : Observe K)
    (hid : ∀ a : Attempt K, o { a with truth := .lost } = o { a with truth := .silent })
    (r : Rule K) (k : K) : ¬ (V0 o r ∧ V1t o r ∧ V4 o r) :=
  no_rule_meets_v0_v1t_v4_when_a_failure_looks_silent o r ⟨k, k, .lost, some k, true⟩
    ⟨k, k, .silent, some k, true⟩ rfl rfl (fun _ => rfl) rfl rfl
    (hid ⟨k, k, .silent, some k, true⟩)

/-- A `lost` attempt `a` with `recovers a = true` is observed as by `captureSeen`; every other
attempt as by `draftSeen`. Unlike `draftSeen` and `captureSeen`, which use `post` only through
`bound`, `boundedSeen` may use any field of the attempt, `post` included, through `recovers`; two
attempts with equal fields are observed alike. -/
def boundedSeen (recovers : Attempt K → Bool) (a : Attempt K) : Seen K :=
  if a.truth = .lost ∧ recovers a = true then captureSeen a else draftSeen a

theorem captureSeen_is_boundedSeen_recovering_every_failure (a : Attempt K) :
    captureSeen a = boundedSeen (fun _ => true) a := by
  cases a with | mk pre read truth post writes => cases truth <;> simp [boundedSeen, captureSeen]

theorem draftSeen_is_boundedSeen_recovering_no_failure (a : Attempt K) :
    draftSeen a = boundedSeen (fun _ => false) a := by
  simp [boundedSeen]

/-- Under `boundedSeen recovers`, if the runner does not recover the negative of some steady
`lost` attempt whose store update would take effect, no rule meets V0, V1t and V4. -/
theorem no_rule_meets_v0_v1t_v4_when_the_runner_misses_a_failure
    (recovers : Attempt K → Bool) (r : Rule K) (a : Attempt K) (hl : a.truth = .lost)
    (hk : recovers a = false) (hst : a.Steady) (hw : a.writes = true) :
    ¬ (V0 (boundedSeen recovers) r ∧ V1t (boundedSeen recovers) r ∧
      V4 (boundedSeen recovers) r) := by
  apply no_rule_meets_v0_v1t_v4_when_a_failure_looks_silent _ r a { a with truth := .silent }
    (by rw [hl]; rfl) rfl hst hw hw
  cases a with | mk pre read truth post writes =>
    simp only at hl
    subst hl
    simp [boundedSeen, hk, draftSeen]

/-- Under `boundedSeen`, whatever `recovers` is, a `stopped` observation is unbound; `draftSeen`
and `captureSeen` are instances (`draftSeen_is_boundedSeen_recovering_no_failure`,
`captureSeen_is_boundedSeen_recovering_every_failure`). -/
theorem boundedSeen_never_binds_stopped (recovers : Attempt K → Bool) (a : Attempt K)
    (h : (boundedSeen recovers a).result = .stopped) : (boundedSeen recovers a).bound = false := by
  cases a with | mk pre read truth post writes =>
    by_cases hk : recovers ⟨pre, read, truth, post, writes⟩ = true <;>
    cases truth <;> simp [boundedSeen, captureSeen, draftSeen, hk] at h ⊢

/-- `holdKeep`, and a bound `stopped` holds. It differs from `holdKeep` only on a bound
`stopped` observation, which `boundedSeen` never produces (`boundedSeen_never_binds_stopped`). -/
def holdKeepBound : Policy := fun same r b =>
  match r, b with
  | .stopped, true => .hold
  | _, _ => holdKeep same r b

theorem holdKeepBound_publishes_bound_pass : holdKeepBound.PublishesBoundPass := by
  intro same; cases same <;> rfl
theorem holdKeepBound_keeps_negatives : holdKeepBound.KeepsNegatives := by
  constructor
  · intro same r b; cases same <;> cases r <;> cases b <;> decide
  · intro same r b; cases same <;> cases r <;> cases b <;> decide
theorem holdKeepBound_keeps_on_error : holdKeepBound.KeepsOnError := by
  intro same; cases same <;> rfl

theorem holdKeepBound_differs_from_holdKeep_only_on_bound_stopped :
    ∀ same r b, holdKeepBound same r b ≠ holdKeep same r b → r = .stopped ∧ b = true := by
  intro same r b; cases same <;> cases r <;> cases b <;> decide

/-- Under an observation function meeting `Std`, if no steady negative attempt whose store update
would take effect is observed exactly as a `silent` attempt whose store update would take effect,
`holdKeepBound` meets V0, V1t and V4. -/
theorem holdKeepBound_meets_v0_v1t_v4_when_no_failure_looks_silent (o : Observe K)
    (ho : o.Std)
    (hno : ∀ a b : Attempt K, a.truth.negative = true → b.truth = .silent → a.Steady →
      a.writes = true → b.writes = true → o a ≠ o b) :
    V0 o (rule holdKeepBound) ∧ V1t o (rule holdKeepBound) ∧ V4 o (rule holdKeepBound) := by
  refine ⟨v0_of _ ho _ holdKeepBound_publishes_bound_pass,
    v1t_of _ ho _ holdKeepBound_keeps_negatives ?_, v4_of _ ho _ holdKeepBound_keeps_on_error⟩
  intro a ha hst hw same
  have hnotpass : (o a).result ≠ .pass := fun h => by
    have := ho.pass a h
    rw [this] at ha
    cases ha
  have hnot : ¬ ((o a).result = .stopped ∧ (o a).bound = false) := by
    rintro ⟨hr, hb⟩
    apply hno a { a with truth := .silent } ha rfl hst hw hw
    have hs := ho.silent { a with truth := .silent } rfl
    have hpa := ho.pre a
    have hps := ho.pre { a with truth := .silent }
    cases hoa : o a with
    | mk pa ra ba =>
      cases hos : o { a with truth := .silent } with
      | mk ps rs bs =>
        rw [hoa] at hr hb hpa
        rw [hos] at hs hps
        simp only at hr hb hpa hs hps
        obtain ⟨hrs, hbs⟩ := hs
        subst hr hb hrs hbs
        rw [hpa, hps]
  have hk := holdKeepBound_keeps_negatives.1 same
  revert hnotpass hnot
  generalize (o a).result = res
  generalize (o a).bound = bnd
  intro hnotpass hnot
  cases res with
  | pass => exact absurd rfl hnotpass
  | opened => exact hk .opened bnd rfl
  | fail => exact hk .fail bnd rfl
  | stopped =>
    cases bnd with
    | false => exact absurd ⟨rfl, rfl⟩ hnot
    | true => cases same <;> decide

/-- Under an observation function meeting `Std`, some rule meets V0, V1t and V4 if and only if
no steady negative attempt whose store update would take effect is observed exactly as a
`silent` attempt whose store update would take effect. -/
theorem v0_v1t_v4_attainable_iff_no_failure_looks_silent (o : Observe K) (ho : o.Std) :
    (∃ r : Rule K, V0 o r ∧ V1t o r ∧ V4 o r) ↔
      ∀ a b : Attempt K, a.truth.negative = true → b.truth = .silent → a.Steady →
        a.writes = true → b.writes = true → o a ≠ o b := by
  constructor
  · rintro ⟨r, hr⟩ a b ha hb hst hwa hwb heq
    exact no_rule_meets_v0_v1t_v4_when_a_failure_looks_silent o r a b ha hb hst hwa hwb heq hr
  · intro hno
    exact ⟨_, holdKeepBound_meets_v0_v1t_v4_when_no_failure_looks_silent o ho hno⟩

/-- Under every observation function meeting `Std` that does not read the key the checker read,
no policy that never chooses `hold` meets V0, V1t and V9, over a key type with two distinct
keys. -/
theorem no_holdless_policy_meets_v0_v1t_v9 (o : Observe K) (ho : o.Std)
    (hblind : ∀ (a : Attempt K) (k' : K), o { a with read := k' } = o a)
    (p : Policy) (hp : ∀ same r b, p same r b ≠ .hold) (k k' : K) (hk : k ≠ k') :
    ¬ (V0 o (rule p) ∧ V1t o (rule p) ∧ V9 o (rule p)) := by
  rintro ⟨h0, h1, h9⟩
  let ap : Attempt K := ⟨k, k, .pass, some k, true⟩
  let af : Attempt K := ⟨k, k, .fail, none, true⟩
  let af' : Attempt K := ⟨k, k', .fail, none, true⟩
  have hcp : status (step (rule p) o none ap) k = .current .pass := h0 [] ap rfl rfl rfl
  have hs := store_of_current_pass hcp
  have hrep : replay (rule p) o [ap] = step (rule p) o none ap := rfl
  have hsame : o af' = o af := hblind af k'
  have hstep : step (rule p) o (replay (rule p) o [ap]) af = some ⟨k, .pass, false⟩ := by
    have h9' := h9 [ap] af'
    rw [hrep, hs] at h9' ⊢
    rw [step_of_writes rfl]
    rw [step_of_writes rfl] at h9'
    rw [hsame] at h9'
    change ∀ rec, af'.Steady →
      act (p (sameKey (some (⟨k, .pass, false⟩ : Record K)) (o af).pre) (o af).result
        (o af).bound) (some ⟨k, .pass, false⟩) (o af).pre = some rec →
        core (some (⟨k, .pass, false⟩ : Record K)) = some (rec.key, rec.verdict) ∨
          rec.key = af'.read at h9'
    show act (p (sameKey (some (⟨k, .pass, false⟩ : Record K)) (o af).pre) (o af).result
      (o af).bound) (some ⟨k, .pass, false⟩) (o af).pre = _
    rw [ho.pre] at h9' ⊢
    generalize hact : p (sameKey (some (⟨k, .pass, false⟩ : Record K)) af.pre) (o af).result
      (o af).bound = action at h9' ⊢
    cases action with
    | keep => rfl
    | hold => exact absurd hact (hp _ _ _)
    | put v =>
      have := h9' ⟨af.pre, v, false⟩ (by intro h; cases h) rfl
      simp only [core, Option.some.injEq, Prod.mk.injEq] at this
      rcases this with ⟨_, hv⟩ | hkk
      · rw [← hv]; rfl
      · exact absurd hkk hk
  have hsteady : AllSteady [ap, af] := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · intro _; rfl
    · intro h; cases h
  have hwritten : AllWritten [ap, af] := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> rfl
  have hlast : lastTruth k [ap, af] = some .fail := by simp [lastTruth, noteTruth, ap, af]
  apply h1 _ k .fail hsteady hwritten hlast rfl
  show status (step (rule p) o (replay (rule p) o [ap]) af) k = _
  rw [hstep]
  simp [status]

/-- Under `draftSeen`, every rule meeting V0 and V1t takes a current pass on `k` off when shown a
`stopped` observation under any key `k'`, `k` itself included. -/
theorem draftSeen_v1t_takes_every_stopped_run_off_a_pass (r : Rule K) (h0 : V0 draftSeen r)
    (h1 : V1t draftSeen r) (k k' : K) :
    status (r (some ⟨k, .pass, false⟩) ⟨k', .stopped, false⟩) k ≠ .current .pass := by
  let ap : Attempt K := ⟨k, k, .pass, some k, true⟩
  let al : Attempt K := ⟨k', k, .lost, none, true⟩
  have hcp : status (step r draftSeen none ap) k = .current .pass := h0 [] ap rfl rfl rfl
  have hs := store_of_current_pass hcp
  have hrep : replay r draftSeen [ap, al] = step r draftSeen (step r draftSeen none ap) al := rfl
  have hsteady : AllSteady [ap, al] := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · intro _; rfl
    · intro h; cases h
  have hwritten : AllWritten [ap, al] := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> rfl
  have hlast : lastTruth k [ap, al] = some .lost := by simp [lastTruth, noteTruth, ap, al]
  have := h1 _ k .lost hsteady hwritten hlast rfl
  rw [hrep, hs, step_of_writes rfl] at this
  exact this

/-- Under `draftSeen`, every rule meeting V0, V1t and V2, given a current pass on `k` and an
unbound `stopped` observation under any key `k'` (`k` included), puts that pass on hold. -/
theorem draftSeen_v0_v1t_v2_hold_a_pass_on_every_stopped_run (r : Rule K)
    (h0 : V0 draftSeen r) (h1 : V1t draftSeen r) (h2 : V2 draftSeen r) (k k' : K) :
    r (some ⟨k, .pass, false⟩) ⟨k', .stopped, false⟩ = some ⟨k, .pass, true⟩ := by
  have hoff := draftSeen_v1t_takes_every_stopped_run_off_a_pass r h0 h1 k k'
  let ap : Attempt K := ⟨k, k, .pass, some k, true⟩
  let as : Attempt K := ⟨k', k', .silent, none, true⟩
  have hcp : status (step r draftSeen none ap) k = .current .pass := h0 [] ap rfl rfl rfl
  have hs := store_of_current_pass hcp
  have hc := h2 [ap] as rfl
  have hrep : replay r draftSeen [ap] = step r draftSeen none ap := rfl
  rw [hrep, hs, step_of_writes rfl] at hc
  change core (r (some ⟨k, .pass, false⟩) ⟨k', .stopped, false⟩) = some (k, .pass) at hc
  revert hoff hc
  cases r (some ⟨k, .pass, false⟩) ⟨k', .stopped, false⟩ with
  | none => intro _ hc; cases hc
  | some rec =>
    obtain ⟨key, v, held⟩ := rec
    intro hoff hc
    simp only [core, Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    cases held
    · exact absurd (by simp [status]) hoff
    · rfl

/-- Under every observation function, for every rule meeting V0: after a pass on `k` whose key
reads back unchanged and whose store update would take effect, then a failure on `k` whose key
would read back unchanged and whose store update would not take effect, `k` is shown as a current
pass; the history is steady and its last attempt that is not `silent` and read `k` is the
failure. -/
theorem an_unwritten_failure_survives_every_rule (o : Observe K) (r : Rule K) (k : K)
    (h0 : V0 o r) :
    AllSteady [(⟨k, k, .pass, some k, true⟩ : Attempt K), ⟨k, k, .fail, some k, false⟩] ∧
    lastTruth k [(⟨k, k, .pass, some k, true⟩ : Attempt K), ⟨k, k, .fail, some k, false⟩]
      = some .fail ∧
    status (replay r o [⟨k, k, .pass, some k, true⟩, ⟨k, k, .fail, some k, false⟩]) k
      = .current .pass := by
  refine ⟨?_, by simp [lastTruth, noteTruth], ?_⟩
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> intro _ <;> rfl
  · have hcp := h0 [] ⟨k, k, .pass, some k, true⟩ rfl rfl rfl
    exact hcp

end Impossible

/-! ## The rules, cell by cell -/

theorem merciAsRead_publishes_bound_pass : merciAsRead.PublishesBoundPass := by
  intro same; cases same <;> rfl
theorem merciAsRead_pass_only_bound : merciAsRead.PassOnlyBound := by
  intro same r b; cases same <;> cases r <;> cases b <;> decide
theorem merciAsRead_puts_only_bound : merciAsRead.PutsOnlyBound := by
  intro same r b v; cases same <;> cases r <;> cases b <;> cases v <;> decide
theorem merciAsRead_keeps_on_error : merciAsRead.KeepsOnError := by
  intro same; cases same <;> rfl

theorem memo_pass_only_bound : memo.PassOnlyBound := by
  intro same r b; cases same <;> cases r <;> cases b <;> decide
theorem memo_puts_only_bound : memo.PutsOnlyBound := by
  intro same r b v; cases same <;> cases r <;> cases b <;> cases v <;> decide
theorem memo_keeps_on_error : memo.KeepsOnError := by
  intro same; cases same <;> rfl
theorem memo_keeps_same_key : memo.KeepsSameKey := by
  intro r b; cases r <;> cases b <;> rfl

theorem failClosed_publishes_bound_pass : failClosed.PublishesBoundPass := by
  intro same; cases same <;> rfl
theorem failClosed_keeps_negatives : failClosed.KeepsNegatives := by
  constructor
  · intro same r b; cases same <;> cases r <;> cases b <;> decide
  · intro same r b; cases same <;> cases r <;> cases b <;> decide
theorem failClosed_guards_stopped : failClosed.GuardsStopped := by
  intro same; cases same <;> decide

theorem bindNegatives_publishes_bound_pass : bindNegatives.PublishesBoundPass := by
  intro same; cases same <;> rfl
theorem bindNegatives_keeps_negatives : bindNegatives.KeepsNegatives := by
  constructor
  · intro same r b; cases same <;> cases r <;> cases b <;> decide
  · intro same r b; cases same <;> cases r <;> cases b <;> decide
theorem bindNegatives_keeps_on_error : bindNegatives.KeepsOnError := by
  intro same; cases same <;> rfl

theorem contest_publishes_bound_pass : contest.PublishesBoundPass := by
  intro same; cases same <;> rfl
theorem contest_keeps_negatives : contest.KeepsNegatives := by
  constructor
  · intro same r b; cases same <;> cases r <;> cases b <;> decide
  · intro same r b; cases same <;> cases r <;> cases b <;> decide
theorem contest_errors_no_verdict : contest.ErrorsNoVerdict := by
  intro same; cases same <;> decide
theorem contest_holds_on_error : contest.HoldsOnError := rfl

theorem holdKeep_publishes_bound_pass : holdKeep.PublishesBoundPass := by
  intro same; cases same <;> rfl
theorem holdKeep_keeps_negatives : holdKeep.KeepsNegatives := by
  constructor
  · intro same r b; cases same <;> cases r <;> cases b <;> decide
  · intro same r b; cases same <;> cases r <;> cases b <;> decide
theorem holdKeep_puts_only_bound : holdKeep.PutsOnlyBound := by
  intro same r b v; cases same <;> cases r <;> cases b <;> cases v <;> decide
theorem holdKeep_keeps_on_error : holdKeep.KeepsOnError := by
  intro same; cases same <;> rfl

theorem holdHold_publishes_bound_pass : holdHold.PublishesBoundPass := by
  intro same; cases same <;> rfl
theorem holdHold_keeps_negatives : holdHold.KeepsNegatives := by
  constructor
  · intro same r b; cases same <;> cases r <;> cases b <;> decide
  · intro same r b; cases same <;> cases r <;> cases b <;> decide
theorem holdHold_puts_only_bound : holdHold.PutsOnlyBound := by
  intro same r b v; cases same <;> cases r <;> cases b <;> cases v <;> decide
theorem holdHold_errors_no_verdict : holdHold.ErrorsNoVerdict := by
  intro same; cases same <;> decide
theorem holdHold_holds_on_error : holdHold.HoldsOnError := rfl

theorem holdStopped_publishes_bound_pass : holdStopped.PublishesBoundPass := by
  intro same; cases same <;> rfl
theorem holdStopped_keeps_negatives : holdStopped.KeepsNegatives := by
  constructor
  · intro same r b; cases same <;> cases r <;> cases b <;> decide
  · intro same r b; cases same <;> cases r <;> cases b <;> decide
theorem holdStopped_puts_only_bound : holdStopped.PutsOnlyBound := by
  intro same r b v; cases same <;> cases r <;> cases b <;> cases v <;> decide
theorem holdStopped_errors_no_verdict : holdStopped.ErrorsNoVerdict := by
  intro same; cases same <;> decide
theorem holdStopped_holds_on_error : holdStopped.HoldsOnError := rfl
theorem holdStopped_guards_stopped : holdStopped.GuardsStopped := by
  intro same; cases same <;> decide

theorem errors_no_verdict_of_keeps (p : Policy) (hp : p.KeepsOnError) : p.ErrorsNoVerdict :=
  fun same => Or.inl (hp same)

/-- `holdKeep` differs from `merciAsRead` only on unbound negative observations, where
`merciAsRead` keeps. -/
theorem holdKeep_differs_from_merciAsRead_only_on_unbound_negatives :
    ∀ same r b, holdKeep same r b ≠ merciAsRead same r b →
      r.negative = true ∧ b = false ∧ merciAsRead same r b = .keep := by
  intro same r b; cases same <;> cases r <;> cases b <;> decide

/-- `holdStopped` differs from `holdKeep` only on `stopped`, which it holds and `holdKeep` keeps. -/
theorem holdStopped_differs_from_holdKeep_only_on_stopped :
    ∀ same r b, holdStopped same r b ≠ holdKeep same r b →
      r = .stopped ∧ holdStopped same r b = .hold ∧ holdKeep same r b = .keep := by
  intro same r b; cases same <;> cases r <;> cases b <;> decide

/-! ## The lattice, per observation function -/

section Lattice
variable {K : Type} [DecidableEq K]

/-- Under `draftSeen`, `holdStopped` meets V0, V1t, V1o, V2, V3, V5 and V9, for histories of
every length. -/
theorem holdStopped_under_draftSeen_meets_v0_v1t_v1o_v2_v3_v5_v9 :
    V0 draftSeen (rule (K := K) holdStopped) ∧ V1t draftSeen (rule (K := K) holdStopped) ∧
    V1o draftSeen (rule (K := K) holdStopped) ∧ V2 draftSeen (rule (K := K) holdStopped) ∧
    V3 draftSeen (rule (K := K) holdStopped) ∧ V5 draftSeen (rule (K := K) holdStopped) ∧
    V9 draftSeen (rule (K := K) holdStopped) :=
  ⟨v0_of _ draftSeen_std _ holdStopped_publishes_bound_pass,
   v1t_of _ draftSeen_std _ holdStopped_keeps_negatives
     (covers_draftSeen _ holdStopped_keeps_negatives holdStopped_guards_stopped),
   v1o_of _ _ holdStopped_keeps_negatives,
   v2_of _ draftSeen_std _ holdStopped_errors_no_verdict,
   v3_of _ draftSeen_std _ holdStopped_holds_on_error,
   v5_of _ draftSeen_std _ holdStopped_keeps_negatives.2,
   v9_of _ draftSeen_std _ holdStopped_puts_only_bound⟩

/-- Under `draftSeen`, `holdKeep` meets V0, V1o, V2, V4, V5 and V9, for histories of every
length. -/
theorem holdKeep_under_draftSeen_meets_v0_v1o_v2_v4_v5_v9 :
    V0 draftSeen (rule (K := K) holdKeep) ∧ V1o draftSeen (rule (K := K) holdKeep) ∧
    V2 draftSeen (rule (K := K) holdKeep) ∧ V4 draftSeen (rule (K := K) holdKeep) ∧
    V5 draftSeen (rule (K := K) holdKeep) ∧ V9 draftSeen (rule (K := K) holdKeep) :=
  ⟨v0_of _ draftSeen_std _ holdKeep_publishes_bound_pass, v1o_of _ _ holdKeep_keeps_negatives,
   v2_of _ draftSeen_std _ (errors_no_verdict_of_keeps _ holdKeep_keeps_on_error),
   v4_of _ draftSeen_std _ holdKeep_keeps_on_error,
   v5_of _ draftSeen_std _ holdKeep_keeps_negatives.2,
   v9_of _ draftSeen_std _ holdKeep_puts_only_bound⟩

/-- Under `captureSeen`, `holdHold` meets V0, V1t, V1o, V2, V3, V5 and V9, for histories of every
length. -/
theorem holdHold_under_captureSeen_meets_v0_v1t_v1o_v2_v3_v5_v9 :
    V0 captureSeen (rule (K := K) holdHold) ∧ V1t captureSeen (rule (K := K) holdHold) ∧
    V1o captureSeen (rule (K := K) holdHold) ∧ V2 captureSeen (rule (K := K) holdHold) ∧
    V3 captureSeen (rule (K := K) holdHold) ∧ V5 captureSeen (rule (K := K) holdHold) ∧
    V9 captureSeen (rule (K := K) holdHold) :=
  ⟨v0_of _ captureSeen_std _ holdHold_publishes_bound_pass,
   v1t_of _ captureSeen_std _ holdHold_keeps_negatives
     (covers_captureSeen _ holdHold_keeps_negatives),
   v1o_of _ _ holdHold_keeps_negatives,
   v2_of _ captureSeen_std _ holdHold_errors_no_verdict,
   v3_of _ captureSeen_std _ holdHold_holds_on_error,
   v5_of _ captureSeen_std _ holdHold_keeps_negatives.2,
   v9_of _ captureSeen_std _ holdHold_puts_only_bound⟩

/-- Under `captureSeen`, `holdKeep` meets V0, V1t, V1o, V2, V4, V5 and V9, for histories of every
length. -/
theorem holdKeep_under_captureSeen_meets_v0_v1t_v1o_v2_v4_v5_v9 :
    V0 captureSeen (rule (K := K) holdKeep) ∧ V1t captureSeen (rule (K := K) holdKeep) ∧
    V1o captureSeen (rule (K := K) holdKeep) ∧ V2 captureSeen (rule (K := K) holdKeep) ∧
    V4 captureSeen (rule (K := K) holdKeep) ∧ V5 captureSeen (rule (K := K) holdKeep) ∧
    V9 captureSeen (rule (K := K) holdKeep) :=
  ⟨v0_of _ captureSeen_std _ holdKeep_publishes_bound_pass,
   v1t_of _ captureSeen_std _ holdKeep_keeps_negatives
     (covers_captureSeen _ holdKeep_keeps_negatives),
   v1o_of _ _ holdKeep_keeps_negatives,
   v2_of _ captureSeen_std _ (errors_no_verdict_of_keeps _ holdKeep_keeps_on_error),
   v4_of _ captureSeen_std _ holdKeep_keeps_on_error,
   v5_of _ captureSeen_std _ holdKeep_keeps_negatives.2,
   v9_of _ captureSeen_std _ holdKeep_puts_only_bound⟩

/-- Under `draftSeen`, over a nonempty key type, among rules meeting V0: some rule meets V1t,
V1o, V2, V3, V5, V9; some rule meets V1o, V2, V4, V5, V9; no rule meets V3 and V4; no rule meets
V1t and V4. -/
theorem under_draftSeen_two_maximal_sets_split_on_v4 (k : K) :
    (∃ r : Rule K, V0 draftSeen r ∧ V1t draftSeen r ∧ V1o draftSeen r ∧ V2 draftSeen r ∧
      V3 draftSeen r ∧ V5 draftSeen r ∧ V9 draftSeen r) ∧
    (∃ r : Rule K, V0 draftSeen r ∧ V1o draftSeen r ∧ V2 draftSeen r ∧ V4 draftSeen r ∧
      V5 draftSeen r ∧ V9 draftSeen r) ∧
    (∀ r : Rule K, V0 draftSeen r → ¬ (V3 draftSeen r ∧ V4 draftSeen r)) ∧
    (∀ r : Rule K, V0 draftSeen r → ¬ (V1t draftSeen r ∧ V4 draftSeen r)) :=
  ⟨⟨_, holdStopped_under_draftSeen_meets_v0_v1t_v1o_v2_v3_v5_v9⟩,
   ⟨_, holdKeep_under_draftSeen_meets_v0_v1o_v2_v4_v5_v9⟩,
   fun r h0 h34 => no_rule_meets_v0_v3_v4 draftSeen r k ⟨h0, h34⟩,
   fun r h0 h14 => no_rule_meets_v0_v1t_v4_when_lost_looks_silent draftSeen
     draftSeen_identifies_lost_with_silent r k ⟨h0, h14⟩⟩

/-- Under `captureSeen`, over a nonempty key type, among rules meeting V0: some rule meets V1t,
V1o, V2, V3, V5, V9; some rule meets V1t, V1o, V2, V4, V5, V9; no rule meets V3 and V4. -/
theorem under_captureSeen_two_maximal_sets_split_on_v3_v4 (k : K) :
    (∃ r : Rule K, V0 captureSeen r ∧ V1t captureSeen r ∧ V1o captureSeen r ∧
      V2 captureSeen r ∧ V3 captureSeen r ∧ V5 captureSeen r ∧ V9 captureSeen r) ∧
    (∃ r : Rule K, V0 captureSeen r ∧ V1t captureSeen r ∧ V1o captureSeen r ∧
      V2 captureSeen r ∧ V4 captureSeen r ∧ V5 captureSeen r ∧ V9 captureSeen r) ∧
    (∀ r : Rule K, V0 captureSeen r → ¬ (V3 captureSeen r ∧ V4 captureSeen r)) :=
  ⟨⟨_, holdHold_under_captureSeen_meets_v0_v1t_v1o_v2_v3_v5_v9⟩,
   ⟨_, holdKeep_under_captureSeen_meets_v0_v1t_v1o_v2_v4_v5_v9⟩,
   fun r h0 h34 => no_rule_meets_v0_v3_v4 captureSeen r k ⟨h0, h34⟩⟩

end Lattice

/-! ## Refutation by witness -/

section Refute
variable {K : Type} [DecidableEq K]

theorem not_v0_of (o : Observe K) (r : Rule K) (h : List (Attempt K)) (a : Attempt K)
    (ht : a.truth = .pass) (hp : a.post = some a.pre) (hw : a.writes = true)
    (hc : status (step r o (replay r o h) a) a.pre ≠ .current .pass) : ¬ V0 o r :=
  fun hv => hc (hv h a ht hp hw)

theorem not_v1t_of (o : Observe K) (r : Rule K) (h : List (Attempt K)) (k : K) (t : Truth)
    (hs : AllSteady h) (hw : AllWritten h) (hl : lastTruth k h = some t) (hn : t.negative = true)
    (hc : status (replay r o h) k = .current .pass) : ¬ V1t o r :=
  fun hv => hv h k t hs hw hl hn hc

theorem not_v1o_of (o : Observe K) (r : Rule K) (h : List (Attempt K)) (k : K) (res : Result)
    (hw : AllWritten h) (hl : lastSeen o k h = some res) (hn : res.negative = true)
    (hc : status (replay r o h) k = .current .pass) : ¬ V1o o r :=
  fun hv => hv h k res hw hl hn hc

omit [DecidableEq K] in
theorem not_v2_of (o : Observe K) (r : Rule K) (h : List (Attempt K)) (a : Attempt K)
    (ht : a.truth = .silent) (hc : core (step r o (replay r o h) a) ≠ core (replay r o h)) :
    ¬ V2 o r :=
  fun hv => hc (hv h a ht)

theorem not_v3_of (o : Observe K) (r : Rule K) (h : List (Attempt K)) (a : Attempt K)
    (rec : Record K) (ht : a.truth = .silent) (hw : a.writes = true)
    (hr : replay r o h = some rec) (hk : rec.key = a.pre)
    (hc : status (step r o (replay r o h) a) a.pre ≠ .held) : ¬ V3 o r :=
  fun hv => hc (hv h a rec ht hw hr hk)

omit [DecidableEq K] in
theorem not_v4_of (o : Observe K) (r : Rule K) (h : List (Attempt K)) (a : Attempt K)
    (ht : a.truth = .silent) (hc : step r o (replay r o h) a ≠ replay r o h) : ¬ V4 o r :=
  fun hv => hc (hv h a ht)

theorem not_v5_of (o : Observe K) (r : Rule K) (h : List (Attempt K)) (k : K)
    (hs : AllSteady h) (hc : status (replay r o h) k = .current .pass)
    (hn : ∀ a ∈ h, ¬ (a.read = k ∧ a.truth = .pass)) : ¬ V5 o r := by
  intro hv
  obtain ⟨a, ha, h'⟩ := hv h k hs hc
  exact hn a ha h'

omit [DecidableEq K] in
theorem not_v9_of (o : Observe K) (r : Rule K) (h : List (Attempt K)) (a : Attempt K)
    (rec : Record K) (hs : a.Steady) (he : step r o (replay r o h) a = some rec)
    (hn : ¬ (core (replay r o h) = some (rec.key, rec.verdict) ∨ rec.key = a.read)) :
    ¬ V9 o r :=
  fun hv => hn (hv h a rec hs he)

end Refute

/-! ## Witness attempts, over natural-number keys -/

/-- A pass on key 0 whose key reads back unchanged. -/
def passAt0 : Attempt Nat := ⟨0, 0, .pass, some 0, true⟩
/-- A failure on key 0 whose key reads back unchanged. -/
def failAt0 : Attempt Nat := ⟨0, 0, .fail, some 0, true⟩
/-- A failure on key 0 whose inputs cannot be read back. -/
def failUnread0 : Attempt Nat := ⟨0, 0, .fail, none, true⟩
/-- A `lost` run on key 0, inputs unreadable after: for example a run that printed a failure and
was stopped without an exit status of its own. -/
def lostAt0 : Attempt Nat := ⟨0, 0, .lost, none, true⟩
/-- A `lost` run on key 0 whose inputs read back unchanged: for example a run that exited 0 with
its negative beyond the kept prefix of a truncated capture. -/
def lostPastPrefix0 : Attempt Nat := ⟨0, 0, .lost, some 0, true⟩
/-- A `silent` run on key 0, inputs unreadable after. -/
def silentAt0 : Attempt Nat := ⟨0, 0, .silent, none, true⟩
/-- A `lost` run whose key read before was 1 while its checker read key 0: the inputs changed
during the run. -/
def lostMoved : Attempt Nat := ⟨1, 0, .lost, some 0, true⟩
/-- A failure on key 0 whose checker read key 1, inputs unreadable after. -/
def failReadElsewhere : Attempt Nat := ⟨0, 1, .fail, none, true⟩
/-- A pass on key 0 whose checker read key 1 and whose inputs read back as key 1. -/
def passReadElsewhere : Attempt Nat := ⟨0, 1, .pass, some 1, true⟩

/-- Under `draftSeen` and `merciAsRead`, after a pass on key 0 and a failure on key 0 whose inputs
could not be read back, the record is the pass on key 0, so a status query for key 0 answers
current pass. -/
theorem merciAsRead_drops_unread_failure :
    AllSteady [passAt0, failUnread0] ∧ AllWritten [passAt0, failUnread0] ∧
    lastTruth 0 [passAt0, failUnread0] = some .fail ∧
    lastSeen draftSeen 0 [passAt0, failUnread0] = some .fail ∧
    replay (rule merciAsRead) draftSeen [passAt0, failUnread0] = some ⟨0, .pass, false⟩ ∧
    status (replay (rule merciAsRead) draftSeen [passAt0, failUnread0]) 0 = .current .pass := by
  decide +kernel

/-- Under `draftSeen` and `merciAsRead`, after a pass on key 0 and a `lost` run on key 0, the
record is the pass on key 0, so a status query for key 0 answers current pass; the last observed
outcome on key 0 is still the pass. -/
theorem merciAsRead_drops_lost_failure :
    AllSteady [passAt0, lostAt0] ∧ AllWritten [passAt0, lostAt0] ∧
    lastTruth 0 [passAt0, lostAt0] = some .lost ∧
    lastSeen draftSeen 0 [passAt0, lostAt0] = some .pass ∧
    replay (rule merciAsRead) draftSeen [passAt0, lostAt0] = some ⟨0, .pass, false⟩ ∧
    status (replay (rule merciAsRead) draftSeen [passAt0, lostAt0]) 0 = .current .pass := by
  decide +kernel

/-- Under `draftSeen`, after a pass on key 0 and a `lost` run on key 0 whose inputs read back
unchanged, the record is the pass on key 0 under `merciAsRead` and under `holdKeep`, so a status
query for key 0 answers current pass under both. -/
theorem lost_past_prefix_leaves_pass_current_under_merciAsRead_and_holdKeep :
    AllSteady [passAt0, lostPastPrefix0] ∧ AllWritten [passAt0, lostPastPrefix0] ∧
    lastTruth 0 [passAt0, lostPastPrefix0] = some .lost ∧
    replay (rule merciAsRead) draftSeen [passAt0, lostPastPrefix0] = some ⟨0, .pass, false⟩ ∧
    replay (rule holdKeep) draftSeen [passAt0, lostPastPrefix0] = some ⟨0, .pass, false⟩ ∧
    status (replay (rule merciAsRead) draftSeen [passAt0, lostPastPrefix0]) 0 = .current .pass ∧
    status (replay (rule holdKeep) draftSeen [passAt0, lostPastPrefix0]) 0 = .current .pass := by
  decide +kernel

/-- Under `draftSeen` and `merciAsRead`, after a pass on key 0 and a `silent` run on key 0, a
status query for key 0 answers current pass. -/
theorem merciAsRead_keeps_pass_after_silent_run :
    status (replay (rule merciAsRead) draftSeen [passAt0, silentAt0]) 0 = .current .pass := by
  decide +kernel

/-- Under `captureSeen`, after a pass on key 0, a `silent` run on key 0
leaves key 0 a current pass under `holdKeep` and held under `holdHold`; a `lost` run on key 0 is
held under both. -/
theorem captureSeen_silent_and_lost_after_pass :
    status (replay (rule holdKeep) captureSeen [passAt0, silentAt0]) 0 = .current .pass ∧
    status (replay (rule holdHold) captureSeen [passAt0, silentAt0]) 0 = .held ∧
    status (replay (rule holdKeep) captureSeen [passAt0, lostAt0]) 0 = .held ∧
    status (replay (rule holdHold) captureSeen [passAt0, lostAt0]) 0 = .held := by
  decide +kernel

/-! ## Profiles: each rule against V0, V1t, V1o, V2, V3, V4, V5, V9 per observation function,
over natural-number keys. A negative entry names its witness by the attempts it uses. -/

theorem merciAsRead_under_draftSeen_profile :
    V0 draftSeen (rule (K := Nat) merciAsRead) ∧ ¬ V1t draftSeen (rule (K := Nat) merciAsRead) ∧
    ¬ V1o draftSeen (rule (K := Nat) merciAsRead) ∧ V2 draftSeen (rule (K := Nat) merciAsRead) ∧
    ¬ V3 draftSeen (rule (K := Nat) merciAsRead) ∧ V4 draftSeen (rule (K := Nat) merciAsRead) ∧
    V5 draftSeen (rule (K := Nat) merciAsRead) ∧ V9 draftSeen (rule (K := Nat) merciAsRead) :=
  ⟨v0_of _ draftSeen_std _ merciAsRead_publishes_bound_pass,
   not_v1t_of _ _ [passAt0, lostAt0] 0 .lost (by decide) (by decide) (by decide +kernel) rfl
     (by decide +kernel),
   not_v1o_of _ _ [passAt0, failUnread0] 0 .fail (by decide) (by decide +kernel) rfl
     (by decide +kernel),
   v2_of _ draftSeen_std _ (errors_no_verdict_of_keeps _ merciAsRead_keeps_on_error),
   not_v3_of _ _ [passAt0] silentAt0 ⟨0, .pass, false⟩ rfl rfl (by decide +kernel) rfl
     (by decide +kernel),
   v4_of _ draftSeen_std _ merciAsRead_keeps_on_error,
   v5_of _ draftSeen_std _ merciAsRead_pass_only_bound,
   v9_of _ draftSeen_std _ merciAsRead_puts_only_bound⟩

theorem merciAsRead_under_captureSeen_profile :
    V0 captureSeen (rule (K := Nat) merciAsRead) ∧
    ¬ V1t captureSeen (rule (K := Nat) merciAsRead) ∧
    ¬ V1o captureSeen (rule (K := Nat) merciAsRead) ∧
    V2 captureSeen (rule (K := Nat) merciAsRead) ∧
    ¬ V3 captureSeen (rule (K := Nat) merciAsRead) ∧
    V4 captureSeen (rule (K := Nat) merciAsRead) ∧
    V5 captureSeen (rule (K := Nat) merciAsRead) ∧ V9 captureSeen (rule (K := Nat) merciAsRead) :=
  ⟨v0_of _ captureSeen_std _ merciAsRead_publishes_bound_pass,
   not_v1t_of _ _ [passAt0, failUnread0] 0 .fail (by decide) (by decide) (by decide +kernel) rfl
     (by decide +kernel),
   not_v1o_of _ _ [passAt0, failUnread0] 0 .fail (by decide) (by decide +kernel) rfl
     (by decide +kernel),
   v2_of _ captureSeen_std _ (errors_no_verdict_of_keeps _ merciAsRead_keeps_on_error),
   not_v3_of _ _ [passAt0] silentAt0 ⟨0, .pass, false⟩ rfl rfl (by decide +kernel) rfl
     (by decide +kernel),
   v4_of _ captureSeen_std _ merciAsRead_keeps_on_error,
   v5_of _ captureSeen_std _ merciAsRead_pass_only_bound,
   v9_of _ captureSeen_std _ merciAsRead_puts_only_bound⟩

theorem memo_under_draftSeen_profile :
    Memo draftSeen (rule (K := Nat) memo) ∧
    ¬ V0 draftSeen (rule (K := Nat) memo) ∧ ¬ V1t draftSeen (rule (K := Nat) memo) ∧
    ¬ V1o draftSeen (rule (K := Nat) memo) ∧ V2 draftSeen (rule (K := Nat) memo) ∧
    ¬ V3 draftSeen (rule (K := Nat) memo) ∧ V4 draftSeen (rule (K := Nat) memo) ∧
    V5 draftSeen (rule (K := Nat) memo) ∧ V9 draftSeen (rule (K := Nat) memo) :=
  ⟨memo_of _ draftSeen_std _ memo_keeps_same_key,
   not_v0_of _ _ [failAt0] passAt0 rfl rfl rfl (by decide +kernel),
   not_v1t_of _ _ [passAt0, failAt0] 0 .fail (by decide) (by decide) (by decide +kernel) rfl
     (by decide +kernel),
   not_v1o_of _ _ [passAt0, failAt0] 0 .fail (by decide) (by decide +kernel) rfl
     (by decide +kernel),
   v2_of _ draftSeen_std _ (errors_no_verdict_of_keeps _ memo_keeps_on_error),
   not_v3_of _ _ [passAt0] silentAt0 ⟨0, .pass, false⟩ rfl rfl (by decide +kernel) rfl
     (by decide +kernel),
   v4_of _ draftSeen_std _ memo_keeps_on_error,
   v5_of _ draftSeen_std _ memo_pass_only_bound,
   v9_of _ draftSeen_std _ memo_puts_only_bound⟩

theorem memo_under_captureSeen_profile :
    Memo captureSeen (rule (K := Nat) memo) ∧
    ¬ V0 captureSeen (rule (K := Nat) memo) ∧ ¬ V1t captureSeen (rule (K := Nat) memo) ∧
    ¬ V1o captureSeen (rule (K := Nat) memo) ∧ V2 captureSeen (rule (K := Nat) memo) ∧
    ¬ V3 captureSeen (rule (K := Nat) memo) ∧ V4 captureSeen (rule (K := Nat) memo) ∧
    V5 captureSeen (rule (K := Nat) memo) ∧ V9 captureSeen (rule (K := Nat) memo) :=
  ⟨memo_of _ captureSeen_std _ memo_keeps_same_key,
   not_v0_of _ _ [failAt0] passAt0 rfl rfl rfl (by decide +kernel),
   not_v1t_of _ _ [passAt0, failAt0] 0 .fail (by decide) (by decide) (by decide +kernel) rfl
     (by decide +kernel),
   not_v1o_of _ _ [passAt0, failAt0] 0 .fail (by decide) (by decide +kernel) rfl
     (by decide +kernel),
   v2_of _ captureSeen_std _ (errors_no_verdict_of_keeps _ memo_keeps_on_error),
   not_v3_of _ _ [passAt0] silentAt0 ⟨0, .pass, false⟩ rfl rfl (by decide +kernel) rfl
     (by decide +kernel),
   v4_of _ captureSeen_std _ memo_keeps_on_error,
   v5_of _ captureSeen_std _ memo_pass_only_bound,
   v9_of _ captureSeen_std _ memo_puts_only_bound⟩

theorem failClosed_under_draftSeen_profile :
    V0 draftSeen (rule (K := Nat) failClosed) ∧ V1t draftSeen (rule (K := Nat) failClosed) ∧
    V1o draftSeen (rule (K := Nat) failClosed) ∧ ¬ V2 draftSeen (rule (K := Nat) failClosed) ∧
    ¬ V3 draftSeen (rule (K := Nat) failClosed) ∧ ¬ V4 draftSeen (rule (K := Nat) failClosed) ∧
    V5 draftSeen (rule (K := Nat) failClosed) ∧ ¬ V9 draftSeen (rule (K := Nat) failClosed) :=
  ⟨v0_of _ draftSeen_std _ failClosed_publishes_bound_pass,
   v1t_of _ draftSeen_std _ failClosed_keeps_negatives
     (covers_draftSeen _ failClosed_keeps_negatives failClosed_guards_stopped),
   v1o_of _ _ failClosed_keeps_negatives,
   not_v2_of _ _ [] silentAt0 rfl (by decide +kernel),
   not_v3_of _ _ [passAt0] silentAt0 ⟨0, .pass, false⟩ rfl rfl (by decide +kernel) rfl
     (by decide +kernel),
   not_v4_of _ _ [passAt0] silentAt0 rfl (by decide +kernel),
   v5_of _ draftSeen_std _ failClosed_keeps_negatives.2,
   not_v9_of _ _ [] failReadElsewhere ⟨0, .fail, false⟩ (by decide) (by decide +kernel)
     (by decide +kernel)⟩

theorem failClosed_under_captureSeen_profile :
    V0 captureSeen (rule (K := Nat) failClosed) ∧ V1t captureSeen (rule (K := Nat) failClosed) ∧
    V1o captureSeen (rule (K := Nat) failClosed) ∧
    ¬ V2 captureSeen (rule (K := Nat) failClosed) ∧
    ¬ V3 captureSeen (rule (K := Nat) failClosed) ∧
    ¬ V4 captureSeen (rule (K := Nat) failClosed) ∧
    V5 captureSeen (rule (K := Nat) failClosed) ∧ ¬ V9 captureSeen (rule (K := Nat) failClosed) :=
  ⟨v0_of _ captureSeen_std _ failClosed_publishes_bound_pass,
   v1t_of _ captureSeen_std _ failClosed_keeps_negatives
     (covers_captureSeen _ failClosed_keeps_negatives),
   v1o_of _ _ failClosed_keeps_negatives,
   not_v2_of _ _ [] silentAt0 rfl (by decide +kernel),
   not_v3_of _ _ [passAt0] silentAt0 ⟨0, .pass, false⟩ rfl rfl (by decide +kernel) rfl
     (by decide +kernel),
   not_v4_of _ _ [passAt0] silentAt0 rfl (by decide +kernel),
   v5_of _ captureSeen_std _ failClosed_keeps_negatives.2,
   not_v9_of _ _ [] failReadElsewhere ⟨0, .fail, false⟩ (by decide) (by decide +kernel)
     (by decide +kernel)⟩

theorem bindNegatives_under_draftSeen_profile :
    V0 draftSeen (rule (K := Nat) bindNegatives) ∧
    ¬ V1t draftSeen (rule (K := Nat) bindNegatives) ∧
    V1o draftSeen (rule (K := Nat) bindNegatives) ∧ V2 draftSeen (rule (K := Nat) bindNegatives) ∧
    ¬ V3 draftSeen (rule (K := Nat) bindNegatives) ∧
    V4 draftSeen (rule (K := Nat) bindNegatives) ∧
    V5 draftSeen (rule (K := Nat) bindNegatives) ∧
    ¬ V9 draftSeen (rule (K := Nat) bindNegatives) :=
  ⟨v0_of _ draftSeen_std _ bindNegatives_publishes_bound_pass,
   not_v1t_of _ _ [passAt0, lostAt0] 0 .lost (by decide) (by decide) (by decide +kernel) rfl
     (by decide +kernel),
   v1o_of _ _ bindNegatives_keeps_negatives,
   v2_of _ draftSeen_std _ (errors_no_verdict_of_keeps _ bindNegatives_keeps_on_error),
   not_v3_of _ _ [passAt0] silentAt0 ⟨0, .pass, false⟩ rfl rfl (by decide +kernel) rfl
     (by decide +kernel),
   v4_of _ draftSeen_std _ bindNegatives_keeps_on_error,
   v5_of _ draftSeen_std _ bindNegatives_keeps_negatives.2,
   not_v9_of _ _ [] failReadElsewhere ⟨0, .fail, false⟩ (by decide) (by decide +kernel)
     (by decide +kernel)⟩

theorem bindNegatives_under_captureSeen_profile :
    V0 captureSeen (rule (K := Nat) bindNegatives) ∧
    V1t captureSeen (rule (K := Nat) bindNegatives) ∧
    V1o captureSeen (rule (K := Nat) bindNegatives) ∧
    V2 captureSeen (rule (K := Nat) bindNegatives) ∧
    ¬ V3 captureSeen (rule (K := Nat) bindNegatives) ∧
    V4 captureSeen (rule (K := Nat) bindNegatives) ∧
    V5 captureSeen (rule (K := Nat) bindNegatives) ∧
    ¬ V9 captureSeen (rule (K := Nat) bindNegatives) :=
  ⟨v0_of _ captureSeen_std _ bindNegatives_publishes_bound_pass,
   v1t_of _ captureSeen_std _ bindNegatives_keeps_negatives
     (covers_captureSeen _ bindNegatives_keeps_negatives),
   v1o_of _ _ bindNegatives_keeps_negatives,
   v2_of _ captureSeen_std _ (errors_no_verdict_of_keeps _ bindNegatives_keeps_on_error),
   not_v3_of _ _ [passAt0] silentAt0 ⟨0, .pass, false⟩ rfl rfl (by decide +kernel) rfl
     (by decide +kernel),
   v4_of _ captureSeen_std _ bindNegatives_keeps_on_error,
   v5_of _ captureSeen_std _ bindNegatives_keeps_negatives.2,
   not_v9_of _ _ [] failReadElsewhere ⟨0, .fail, false⟩ (by decide) (by decide +kernel)
     (by decide +kernel)⟩

theorem contest_under_draftSeen_profile :
    V0 draftSeen (rule (K := Nat) contest) ∧ ¬ V1t draftSeen (rule (K := Nat) contest) ∧
    V1o draftSeen (rule (K := Nat) contest) ∧ V2 draftSeen (rule (K := Nat) contest) ∧
    V3 draftSeen (rule (K := Nat) contest) ∧ ¬ V4 draftSeen (rule (K := Nat) contest) ∧
    V5 draftSeen (rule (K := Nat) contest) ∧ ¬ V9 draftSeen (rule (K := Nat) contest) :=
  ⟨v0_of _ draftSeen_std _ contest_publishes_bound_pass,
   not_v1t_of _ _ [passAt0, lostMoved] 0 .lost (by decide) (by decide) (by decide +kernel) rfl
     (by decide +kernel),
   v1o_of _ _ contest_keeps_negatives,
   v2_of _ draftSeen_std _ contest_errors_no_verdict,
   v3_of _ draftSeen_std _ contest_holds_on_error,
   not_v4_of _ _ [passAt0] silentAt0 rfl (by decide +kernel),
   v5_of _ draftSeen_std _ contest_keeps_negatives.2,
   not_v9_of _ _ [] failReadElsewhere ⟨0, .fail, false⟩ (by decide) (by decide +kernel)
     (by decide +kernel)⟩

theorem contest_under_captureSeen_profile :
    V0 captureSeen (rule (K := Nat) contest) ∧ V1t captureSeen (rule (K := Nat) contest) ∧
    V1o captureSeen (rule (K := Nat) contest) ∧ V2 captureSeen (rule (K := Nat) contest) ∧
    V3 captureSeen (rule (K := Nat) contest) ∧ ¬ V4 captureSeen (rule (K := Nat) contest) ∧
    V5 captureSeen (rule (K := Nat) contest) ∧ ¬ V9 captureSeen (rule (K := Nat) contest) :=
  ⟨v0_of _ captureSeen_std _ contest_publishes_bound_pass,
   v1t_of _ captureSeen_std _ contest_keeps_negatives
     (covers_captureSeen _ contest_keeps_negatives),
   v1o_of _ _ contest_keeps_negatives,
   v2_of _ captureSeen_std _ contest_errors_no_verdict,
   v3_of _ captureSeen_std _ contest_holds_on_error,
   not_v4_of _ _ [passAt0] silentAt0 rfl (by decide +kernel),
   v5_of _ captureSeen_std _ contest_keeps_negatives.2,
   not_v9_of _ _ [] failReadElsewhere ⟨0, .fail, false⟩ (by decide) (by decide +kernel)
     (by decide +kernel)⟩

theorem holdKeep_under_draftSeen_profile :
    V0 draftSeen (rule (K := Nat) holdKeep) ∧ ¬ V1t draftSeen (rule (K := Nat) holdKeep) ∧
    V1o draftSeen (rule (K := Nat) holdKeep) ∧ V2 draftSeen (rule (K := Nat) holdKeep) ∧
    ¬ V3 draftSeen (rule (K := Nat) holdKeep) ∧ V4 draftSeen (rule (K := Nat) holdKeep) ∧
    V5 draftSeen (rule (K := Nat) holdKeep) ∧ V9 draftSeen (rule (K := Nat) holdKeep) :=
  let h := holdKeep_under_draftSeen_meets_v0_v1o_v2_v4_v5_v9 (K := Nat)
  ⟨h.1,
   not_v1t_of _ _ [passAt0, lostAt0] 0 .lost (by decide) (by decide) (by decide +kernel) rfl
     (by decide +kernel),
   h.2.1, h.2.2.1,
   not_v3_of _ _ [passAt0] silentAt0 ⟨0, .pass, false⟩ rfl rfl (by decide +kernel) rfl
     (by decide +kernel),
   h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

theorem holdKeep_under_captureSeen_profile :
    V0 captureSeen (rule (K := Nat) holdKeep) ∧ V1t captureSeen (rule (K := Nat) holdKeep) ∧
    V1o captureSeen (rule (K := Nat) holdKeep) ∧ V2 captureSeen (rule (K := Nat) holdKeep) ∧
    ¬ V3 captureSeen (rule (K := Nat) holdKeep) ∧ V4 captureSeen (rule (K := Nat) holdKeep) ∧
    V5 captureSeen (rule (K := Nat) holdKeep) ∧ V9 captureSeen (rule (K := Nat) holdKeep) :=
  let h := holdKeep_under_captureSeen_meets_v0_v1t_v1o_v2_v4_v5_v9 (K := Nat)
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
   not_v3_of _ _ [passAt0] silentAt0 ⟨0, .pass, false⟩ rfl rfl (by decide +kernel) rfl
     (by decide +kernel),
   h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

theorem holdHold_under_draftSeen_profile :
    V0 draftSeen (rule (K := Nat) holdHold) ∧ ¬ V1t draftSeen (rule (K := Nat) holdHold) ∧
    V1o draftSeen (rule (K := Nat) holdHold) ∧ V2 draftSeen (rule (K := Nat) holdHold) ∧
    V3 draftSeen (rule (K := Nat) holdHold) ∧ ¬ V4 draftSeen (rule (K := Nat) holdHold) ∧
    V5 draftSeen (rule (K := Nat) holdHold) ∧ V9 draftSeen (rule (K := Nat) holdHold) :=
  ⟨v0_of _ draftSeen_std _ holdHold_publishes_bound_pass,
   not_v1t_of _ _ [passAt0, lostMoved] 0 .lost (by decide) (by decide) (by decide +kernel) rfl
     (by decide +kernel),
   v1o_of _ _ holdHold_keeps_negatives,
   v2_of _ draftSeen_std _ holdHold_errors_no_verdict,
   v3_of _ draftSeen_std _ holdHold_holds_on_error,
   not_v4_of _ _ [passAt0] silentAt0 rfl (by decide +kernel),
   v5_of _ draftSeen_std _ holdHold_keeps_negatives.2,
   v9_of _ draftSeen_std _ holdHold_puts_only_bound⟩

theorem holdHold_under_captureSeen_profile :
    V0 captureSeen (rule (K := Nat) holdHold) ∧ V1t captureSeen (rule (K := Nat) holdHold) ∧
    V1o captureSeen (rule (K := Nat) holdHold) ∧ V2 captureSeen (rule (K := Nat) holdHold) ∧
    V3 captureSeen (rule (K := Nat) holdHold) ∧ ¬ V4 captureSeen (rule (K := Nat) holdHold) ∧
    V5 captureSeen (rule (K := Nat) holdHold) ∧ V9 captureSeen (rule (K := Nat) holdHold) :=
  let h := holdHold_under_captureSeen_meets_v0_v1t_v1o_v2_v3_v5_v9 (K := Nat)
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
   not_v4_of _ _ [passAt0] silentAt0 rfl (by decide +kernel),
   h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

theorem holdStopped_under_draftSeen_profile :
    V0 draftSeen (rule (K := Nat) holdStopped) ∧ V1t draftSeen (rule (K := Nat) holdStopped) ∧
    V1o draftSeen (rule (K := Nat) holdStopped) ∧ V2 draftSeen (rule (K := Nat) holdStopped) ∧
    V3 draftSeen (rule (K := Nat) holdStopped) ∧ ¬ V4 draftSeen (rule (K := Nat) holdStopped) ∧
    V5 draftSeen (rule (K := Nat) holdStopped) ∧ V9 draftSeen (rule (K := Nat) holdStopped) :=
  let h := holdStopped_under_draftSeen_meets_v0_v1t_v1o_v2_v3_v5_v9 (K := Nat)
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
   not_v4_of _ _ [passAt0] silentAt0 rfl (by decide +kernel),
   h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

theorem holdStopped_under_captureSeen_profile :
    V0 captureSeen (rule (K := Nat) holdStopped) ∧
    V1t captureSeen (rule (K := Nat) holdStopped) ∧
    V1o captureSeen (rule (K := Nat) holdStopped) ∧
    V2 captureSeen (rule (K := Nat) holdStopped) ∧
    V3 captureSeen (rule (K := Nat) holdStopped) ∧
    ¬ V4 captureSeen (rule (K := Nat) holdStopped) ∧
    V5 captureSeen (rule (K := Nat) holdStopped) ∧ V9 captureSeen (rule (K := Nat) holdStopped) :=
  ⟨v0_of _ captureSeen_std _ holdStopped_publishes_bound_pass,
   v1t_of _ captureSeen_std _ holdStopped_keeps_negatives
     (covers_captureSeen _ holdStopped_keeps_negatives),
   v1o_of _ _ holdStopped_keeps_negatives,
   v2_of _ captureSeen_std _ holdStopped_errors_no_verdict,
   v3_of _ captureSeen_std _ holdStopped_holds_on_error,
   not_v4_of _ _ [passAt0] silentAt0 rfl (by decide +kernel),
   v5_of _ captureSeen_std _ holdStopped_keeps_negatives.2,
   v9_of _ captureSeen_std _ holdStopped_puts_only_bound⟩

/-- Under `draftSeen` (and `captureSeen`), `noReread` shows key 0 as a current pass after one pass
whose checker read key 1. -/
theorem noReread_fails_v5 : ¬ V5 draftSeen (rule (K := Nat) noReread) ∧
    ¬ V5 captureSeen (rule (K := Nat) noReread) :=
  ⟨not_v5_of _ _ [passReadElsewhere] 0 (by decide) (by decide +kernel) (by decide),
   not_v5_of _ _ [passReadElsewhere] 0 (by decide) (by decide +kernel) (by decide)⟩

theorem keepAll_fails_v0 : ¬ V0 draftSeen (rule (K := Nat) keepAll) ∧
    ¬ V0 captureSeen (rule (K := Nat) keepAll) :=
  ⟨not_v0_of _ _ [] passAt0 rfl rfl rfl (by decide +kernel),
   not_v0_of _ _ [] passAt0 rfl rfl rfl (by decide +kernel)⟩

/-! ## Combining supports into a claim's standing -/

/-- One support of a claim: a checked counterexample (`refuted`), a failure without one
(`failed`), evidence to rerun (`pending`), a theorem with `sorry` (`opened`), or `holds`. -/
inductive Sup where
  | refuted | failed | pending | opened | holds
  deriving DecidableEq, Repr

/-- A claim's standing, weakest first. -/
inductive Standing where
  | refuted | unsupported | opened | pending | supported
  deriving DecidableEq, Repr

def Standing.rank : Standing → Nat
  | .refuted => 0 | .unsupported => 1 | .opened => 2 | .pending => 3 | .supported => 4

def Standing.max (a b : Standing) : Standing := if a.rank ≤ b.rank then b else a

/-- A support's standing in `best`: `refuted` and `failed` are both unsupported. -/
def Sup.merci : Sup → Standing
  | .refuted | .failed => .unsupported
  | .opened => .opened
  | .pending => .pending
  | .holds => .supported

/-- The best support, unsupported for none. -/
def best : List Sup → Standing
  | [] => .unsupported
  | s :: t => s.merci.max (best t)

/-- A cascade over the list it is given: refuted if any support is refuted, else pending if any
is pending, else unsupported if any failed or is opened, else supported. -/
def ledger (l : List Sup) : Standing :=
  if l.contains .refuted then .refuted
  else if l.contains .pending then .pending
  else if l.contains .failed || l.contains .opened then .unsupported
  else .supported

/-- A refutation decides; otherwise the best support. -/
def guarded (l : List Sup) : Standing := if l.contains .refuted then .refuted else best l

/-- V6, a refutation blocks the claim: a list holding `refuted` is not supported. -/
def V6 (f : List Sup → Standing) : Prop := ∀ l, l.contains .refuted = true → f l ≠ .supported

/-- V7, one sound route suffices: a list holding `holds` and no `refuted` is supported. -/
def V7 (f : List Sup → Standing) : Prop :=
  ∀ l, l.contains .holds = true → l.contains .refuted = false → f l = .supported

/-- `best` by membership. -/
theorem best_eq (l : List Sup) : best l =
    if l.contains .holds then .supported
    else if l.contains .pending then .pending
    else if l.contains .opened then .opened
    else .unsupported := by
  induction l with
  | nil => rfl
  | cons s t ih =>
    simp only [best, ih, List.contains_cons]
    cases s <;>
    cases t.contains .holds <;> cases t.contains .pending <;> cases t.contains .opened <;> decide

theorem best_shows_refuted_and_holds_as_supported : best [.refuted, .holds] = .supported := by
  decide

theorem best_fails_v6 : ¬ V6 best :=
  fun h => h [.refuted, .holds] rfl best_shows_refuted_and_holds_as_supported

theorem ledger_shows_pending_and_holds_as_pending : ledger [.pending, .holds] = .pending := by
  decide

theorem ledger_fails_v7 : ¬ V7 ledger := fun h => by
  have := h [.pending, .holds] rfl rfl
  rw [ledger_shows_pending_and_holds_as_pending] at this
  cases this

theorem ne_true_of_false {b : Bool} (h : b = false) : ¬ (b = true) := by
  rw [h]; exact Bool.false_ne_true

theorem guarded_meets_v6 : V6 guarded := by
  intro l hl; unfold guarded; rw [if_pos hl]; decide

theorem guarded_meets_v7 : V7 guarded := by
  intro l hh hr; unfold guarded; rw [if_neg (ne_true_of_false hr), best_eq, if_pos hh]

theorem ledger_meets_v6 : V6 ledger := by
  intro l hl; unfold ledger; rw [if_pos hl]; decide

theorem best_meets_v7 : V7 best := by
  intro l hh _; rw [best_eq, if_pos hh]

/-- `guarded` depends on which supports occur, not on their order or number. -/
theorem guarded_of_same_members (l l' : List Sup) (h : ∀ x, l.contains x = l'.contains x) :
    guarded l = guarded l' := by
  unfold guarded
  rw [best_eq, best_eq, h .refuted, h .holds, h .pending, h .opened]

theorem guarded_append_comm (l₁ l₂ : List Sup) : guarded (l₁ ++ l₂) = guarded (l₂ ++ l₁) :=
  guarded_of_same_members _ _ (by
    intro x; rw [List.contains_append, List.contains_append, Bool.or_comm])

theorem guarded_append_self (l : List Sup) : guarded (l ++ l) = guarded l :=
  guarded_of_same_members _ _ (by intro x; rw [List.contains_append, Bool.or_self])

/-- Adding a support that is not a refutation never lowers `guarded`. -/
theorem guarded_mono_of_not_refuted (l : List Sup) (s : Sup) (hs : s ≠ .refuted) :
    (guarded l).rank ≤ (guarded (s :: l)).rank := by
  unfold guarded
  rw [best_eq, best_eq]
  simp only [List.contains_cons]
  generalize l.contains .refuted = a
  generalize l.contains .holds = b
  generalize l.contains .pending = c
  generalize l.contains .opened = d
  cases s
  · exact absurd rfl hs
  all_goals cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- What `guarded` gives up: adding a refutation lowers a supported claim, and a failure without
a counterexample beside a holding support is not shown. -/
theorem guarded_is_lowered_by_a_refutation_and_ignores_a_plain_failure :
    guarded [.holds] = .supported ∧ guarded [.refuted, .holds] = .refuted ∧
    guarded [.failed, .holds] = .supported := by decide

/-- A second combinator meeting V6 and V7, different from `guarded` on `[pending]`. -/
def strict (l : List Sup) : Standing :=
  if l.contains .refuted then .refuted else if l.contains .holds then .supported else .unsupported

theorem strict_meets_v6_v7 : V6 strict ∧ V7 strict := by
  constructor
  · intro l hl; unfold strict; rw [if_pos hl]; decide
  · intro l hh hr; unfold strict; rw [if_neg (ne_true_of_false hr), if_pos hh]

theorem strict_differs_from_guarded_on_pending : strict [.pending] ≠ guarded [.pending] := by decide

/-- `guarded` is the only combinator that returns `refuted` on every list holding `refuted` and
agrees with `best` on every other list. -/
theorem guarded_is_the_only_extension_of_best_where_a_refutation_decides (f : List Sup → Standing)
    (h1 : ∀ l, l.contains .refuted = true → f l = .refuted)
    (h2 : ∀ l, l.contains .refuted = false → f l = best l) : ∀ l, f l = guarded l := by
  intro l
  unfold guarded
  cases hr : l.contains .refuted
  · rw [if_neg (ne_true_of_false rfl), h2 l hr]
  · rw [if_pos rfl, h1 l hr]

/-- On the empty list `ledger` is supported, `best` and `guarded` unsupported. -/
theorem empty_support_list_is_supported_only_by_ledger :
    ledger [] = .supported ∧ best [] = .unsupported ∧ guarded [] = .unsupported := by
  decide

/-! ## V8: a Kani pass reports a positive count of checks -/

/-- A parsed Kani summary: the count of checks and of failed checks, whether the verification
line said success, and whether the exit status was 0. -/
structure KaniLine where
  checks : Nat
  failed : Nat
  successful : Bool
  exitZero : Bool
  deriving DecidableEq, Repr

/-- A reading of a parsed line: a pass iff success, no failed check, and exit 0. -/
def merciKani (l : KaniLine) : Verdict :=
  if l.successful && l.failed == 0 && l.exitZero then .pass else .fail

/-- A Kani result in which a pass carries a proof that the reported count of checks is positive;
the count says nothing of whether a check was reached. -/
inductive KaniResult where
  | pass (checks : Nat) (checked : 0 < checks)
  | vacuous
  | fail

def classify (l : KaniLine) : KaniResult :=
  if l.successful && l.failed == 0 && l.exitZero then
    if h : 0 < l.checks then .pass l.checks h else .vacuous
  else .fail

/-- Observed, not proved: Kani 0.62.0 on a harness with `kani::assume(x && !x)` and no
assertion printed `** 0 of 0 failed` and `VERIFICATION:- SUCCESSFUL`, exit 0 (README). -/
def observedAssumeFalse : KaniLine := ⟨0, 0, true, true⟩

/-- V8 for a reading: a pass is read only from a line reporting a positive count of checks. -/
def V8 (read : KaniLine → Verdict) : Prop := ∀ l, read l = .pass → 0 < l.checks

theorem merciKani_passes_the_observed_line : merciKani observedAssumeFalse = .pass := by decide

theorem merciKani_fails_v8 : ¬ V8 merciKani := fun h =>
  absurd (h observedAssumeFalse merciKani_passes_the_observed_line) (by decide)

theorem classify_calls_the_observed_line_vacuous : classify observedAssumeFalse = .vacuous :=
  rfl

/-- Every pass `classify` returns carries the line's count of checks (and, by its type, a proof
that the count is positive). -/
theorem classify_pass_counts_the_line_checks (l : KaniLine) (c : Nat) (hc : 0 < c) :
    classify l = .pass c hc → c = l.checks := by
  unfold classify
  split
  · split
    · intro h; cases h; rfl
    · intro h; cases h
  · intro h; cases h

/-- `classify` read as a verdict. -/
def classifyVerdict (l : KaniLine) : Verdict :=
  match classify l with
  | .pass _ _ => .pass
  | _ => .fail

theorem classify_meets_v8 : V8 classifyVerdict := by
  intro l
  unfold classifyVerdict
  generalize hc : classify l = c
  cases c with
  | pass c h => intro _; rw [classify_pass_counts_the_line_checks l c h hc] at h; exact h
  | vacuous => intro h; cases h
  | fail => intro h; cases h

/-! ## Agreement through a shared component -/

/-- Two records about one claim agree when each is shown as a current pass for its own key. -/
def RecordsAgree {K : Type} [DecidableEq K] (s₁ s₂ : Store K) (k₁ k₂ : K) : Prop :=
  status s₁ k₁ = .current .pass ∧ status s₂ k₂ = .current .pass

section Agreement
variable {S T : Type}

/-- Two routes agree on `s` when each kernel accepts what the shared front end `f` made of
`s`: the model of two records about one claim, each current and passing, both reached
through `f`. -/
def Agree (f : S → T) (b₁ b₂ : T → Bool) (s : S) : Prop := b₁ (f s) = true ∧ b₂ (f s) = true

/-- A kernel is sound when it accepts only true statements. -/
def KernelSound (truthT : T → Prop) (b : T → Bool) : Prop := ∀ t, b t = true → truthT t

/-- A front end is sound when a true image comes only from a true statement. -/
def FrontSound (truthS : S → Prop) (truthT : T → Prop) (f : S → T) : Prop :=
  ∀ s, truthT (f s) → truthS s

/-- A sound front end and one sound kernel make agreement sound. -/
theorem agree_sound_of_front_and_one_kernel (truthS : S → Prop) (truthT : T → Prop)
    (f : S → T) (b₁ b₂ : T → Bool) (hf : FrontSound truthS truthT f)
    (hb : KernelSound truthT b₁) (s : S) (h : Agree f b₁ b₂ s) : truthS s :=
  hf s (hb _ h.1)

/-- With both kernels exact, agreement of the two routes is sound iff the shared front end is
sound: agreement adds nothing to the shared component's own soundness. -/
theorem agreement_sound_iff_front_sound (truthS : S → Prop) (truthT : T → Prop) (f : S → T)
    (b₁ b₂ : T → Bool) (e₁ : ∀ t, b₁ t = true ↔ truthT t) (e₂ : ∀ t, b₂ t = true ↔ truthT t) :
    (∀ s, Agree f b₁ b₂ s → truthS s) ↔ FrontSound truthS truthT f := by
  constructor
  · intro h s ht; exact h s ⟨(e₁ _).2 ht, (e₂ _).2 ht⟩
  · intro hf s h; exact hf s ((e₁ _).1 h.1)

/-- Routes with their own front ends `f₁`, `f₂`: route 1 sound end to end makes agreement sound,
whatever `f₂` and `b₂` are. -/
theorem one_sound_route_suffices_whatever_the_other (truthS : S → Prop) (truthT : T → Prop)
    (f₁ f₂ : S → T) (b₁ b₂ : T → Bool) (hf : FrontSound truthS truthT f₁)
    (hb : KernelSound truthT b₁) (s : S) (h : b₁ (f₁ s) = true ∧ b₂ (f₂ s) = true) : truthS s :=
  hf s (hb _ h.1)

end Agreement

/-- A faulty shared front end makes two exact kernels agree on a false statement: on Booleans,
the front end sending everything to `true`, both kernels the identity, statement `false`. -/
theorem shared_faulty_front_passes_a_false_statement :
    Agree (fun _ : Bool => true) id id false ∧ ¬ (false = true) ∧
    (∀ t : Bool, id t = true ↔ t = true) := by
  refine ⟨⟨rfl, rfl⟩, by decide, fun t => Iff.rfl⟩


/-! ## V10: readings of output prefixes -/

section Prefixes

/-- A reading of output lines is prefix-monotone when every list of lines it reads as negative
stays negative after any lines are appended. -/
def PrefixMonotone {L : Type} (neg : List L → Bool) : Prop :=
  ∀ p q : List L, neg p = true → neg (p ++ q) = true

/-- A reading that is negative when some line is negative is prefix-monotone. -/
theorem lineLocal_prefixMonotone {L : Type} (isNeg : L → Bool) :
    PrefixMonotone (fun l : List L => l.any isNeg) := by
  intro p q h
  simp only [List.any_append, h, Bool.true_or]

/-- The reading "no line is negative" is not prefix-monotone when some line `x` is negative. -/
theorem noNegative_not_prefixMonotone {L : Type} (isNeg : L → Bool) (x : L)
    (hx : isNeg x = true) : ¬ PrefixMonotone (fun l : List L => !(l.any isNeg)) := by
  intro h
  have := h [] [x] rfl
  simp [hx] at this

/-- Negative when exactly one line is a summary and that summary failed. -/
def oneSummaryNeg {L : Type} (isSummary failed : L → Bool) (l : List L) : Bool :=
  match l.filter isSummary with
  | [x] => failed x
  | _ => false

/-- `oneSummaryNeg` is not prefix-monotone when `x` is a summary line that failed and `y` is a
summary line. -/
theorem oneSummary_not_prefixMonotone {L : Type} (isSummary failed : L → Bool) (x y : L)
    (hx : isSummary x = true) (hy : isSummary y = true) (hf : failed x = true) :
    ¬ PrefixMonotone (oneSummaryNeg isSummary failed) := by
  intro h
  have := h [x] [y] (by simp [oneSummaryNeg, List.filter, hx, hf])
  simp [oneSummaryNeg, List.filter, hx, hy] at this

end Prefixes

section MultiTargetVerdicts
variable {K : Type} [DecidableEq K]

/-! ## V11: a capture-bounded runner -/

theorem boundedSeen_std (recovers : Attempt K → Bool) : Observe.Std (boundedSeen recovers) where
  pre a := by
    cases a with | mk pre read truth post writes =>
      by_cases hk : recovers ⟨pre, read, truth, post, writes⟩ = true <;>
      cases truth <;> simp [boundedSeen, captureSeen, draftSeen, hk]
  bound a := by
    cases a with | mk pre read truth post writes =>
      by_cases hk : recovers ⟨pre, read, truth, post, writes⟩ = true <;>
      cases truth <;> simp [boundedSeen, captureSeen, draftSeen, hk]
  pass a := by
    cases a with | mk pre read truth post writes =>
      by_cases hk : recovers ⟨pre, read, truth, post, writes⟩ = true <;>
      cases truth <;> simp [boundedSeen, captureSeen, draftSeen, hk]
  boundPass a := by
    cases a with | mk pre read truth post writes =>
      by_cases hk : recovers ⟨pre, read, truth, post, writes⟩ = true <;>
      cases truth <;> simp [boundedSeen, captureSeen, draftSeen, hk]
  silent a := by
    cases a with | mk pre read truth post writes =>
      by_cases hk : recovers ⟨pre, read, truth, post, writes⟩ = true <;>
      cases truth <;> simp [boundedSeen, captureSeen, draftSeen, hk]

/-- Under `boundedSeen recovers`, some rule meets V0, V1t and V4 if and only if `recovers` is true
on every steady `lost` attempt whose store update would take effect. -/
theorem boundedSeen_v0_v1t_v4_iff_every_lost_recovered (recovers : Attempt K → Bool) :
    (∃ r : Rule K, V0 (boundedSeen recovers) r ∧ V1t (boundedSeen recovers) r ∧
        V4 (boundedSeen recovers) r) ↔
      ∀ a : Attempt K, a.truth = .lost → a.Steady → a.writes = true → recovers a = true := by
  constructor
  · rintro ⟨r, hr⟩ a hl hst hw
    cases hk : recovers a
    · exact absurd hr (no_rule_meets_v0_v1t_v4_when_the_runner_misses_a_failure
        recovers r a hl hk hst hw)
    · rfl
  · intro hall
    rw [v0_v1t_v4_attainable_iff_no_failure_looks_silent _ (boundedSeen_std recovers)]
    intro a b ha hb hst hwa hwb heq
    have hs := (boundedSeen_std recovers).silent b hb
    have hres : (boundedSeen recovers a).result = .stopped := by rw [heq]; exact hs.1
    cases a with | mk pre read truth post writes =>
      cases truth <;> simp [Truth.negative] at ha
      · simp [boundedSeen, draftSeen] at hres
      · simp [boundedSeen, draftSeen] at hres
      · simp [boundedSeen, draftSeen] at hres
      · have hk := hall ⟨pre, read, .lost, post, writes⟩ rfl hst hwa
        simp [boundedSeen, captureSeen, hk] at hres

/-! ## V12: registration before launch -/

/-- One run registered before launch: the record, if any, is put on hold first; then, when a store
update would take effect, the rule applies to the observation. -/
def stepReg (r : Rule K) (o : Observe K) (s : Store K) (a : Attempt K) : Store K :=
  if a.writes then r (act .hold s a.pre) (o a) else act .hold s a.pre

/-- The record after a history of registered runs, from no record. -/
def replayReg (r : Rule K) (o : Observe K) (h : List (Attempt K)) : Store K :=
  h.foldl (stepReg r o) none

/-- V0 with `stepReg` and `replayReg` in place of `step` and `replay`. -/
def V0reg (o : Observe K) (r : Rule K) : Prop :=
  ∀ (h : List (Attempt K)) (a : Attempt K), a.truth = .pass → a.post = some a.pre →
    a.writes = true → status (stepReg r o (replayReg r o h) a) a.pre = .current .pass

/-- V1t with `replayReg` in place of `replay` and without `AllWritten`. -/
def V1tReg (o : Observe K) (r : Rule K) : Prop :=
  ∀ (h : List (Attempt K)) (k : K) (t : Truth), AllSteady h →
    lastTruth k h = some t → t.negative = true → status (replayReg r o h) k ≠ .current .pass

/-- V4 with `stepReg` and `replayReg` in place of `step` and `replay`. -/
def V4reg (o : Observe K) (r : Rule K) : Prop :=
  ∀ (h : List (Attempt K)) (a : Attempt K), a.truth = .silent →
    stepReg r o (replayReg r o h) a = replayReg r o h

/-- V1t without `AllWritten`. -/
def V1tAll (o : Observe K) (r : Rule K) : Prop :=
  ∀ (h : List (Attempt K)) (k : K) (t : Truth), AllSteady h →
    lastTruth k h = some t → t.negative = true → status (replay r o h) k ≠ .current .pass

theorem v0reg_of (o : Observe K) (ho : o.Std) (p : Policy) (hp : p.PublishesBoundPass) :
    V0reg o (rule p) := by
  intro h a ht hpost hw
  simp only [stepReg, hw, if_true]
  obtain ⟨hr, hb⟩ := ho.boundPass a ht hpost
  show status (act (p _ (o a).result (o a).bound) _ (o a).pre) a.pre = _
  rw [hr, hb, hp, ho.pre]
  exact (status_put_iff .pass _ a.pre a.pre).2 ⟨rfl, rfl⟩

theorem v1treg_step (o : Observe K) (ho : o.Std) (p : Policy) (hp : p.PassOnlyBound) (k : K)
    (s : Store K) (acc : Option Truth) (a : Attempt K) (ha : a.Steady) :
    ∀ t, noteTruth k acc a = some t → t.negative = true →
      status (stepReg (rule p) o s a) k ≠ .current .pass := by
  intro t hn hneg
  unfold stepReg
  cases hw : a.writes with
  | false =>
    simp only [Bool.false_eq_true, if_false]
    exact status_hold_ne s a.pre k
  | true =>
    simp only [if_true]
    show status (act (p (sameKey (act .hold s a.pre) (o a).pre) (o a).result (o a).bound)
      (act .hold s a.pre) (o a).pre) k ≠ _
    generalize hact : p (sameKey (act .hold s a.pre) (o a).pre) (o a).result (o a).bound = action
    cases action with
    | keep => exact status_hold_ne s a.pre k
    | hold =>
      rw [show act .hold (act .hold s a.pre) (o a).pre = act .hold s a.pre by cases s <;> rfl]
      exact status_hold_ne s a.pre k
    | put v =>
      intro hcp
      obtain ⟨hv, hpre⟩ := (status_put_iff v _ _ k).1 hcp
      subst hv
      obtain ⟨hres, hb⟩ := hp _ _ _ hact
      have htruth := ho.pass a hres
      have hread := ha (ho.bound a hb)
      have hk : a.pre = k := (ho.pre a).symm.trans hpre
      unfold noteTruth at hn
      rw [if_pos ⟨hread.trans hk, by rw [htruth]; decide⟩, htruth] at hn
      cases hn
      cases hneg

theorem v1treg_fold (o : Observe K) (ho : o.Std) (p : Policy) (hp : p.PassOnlyBound) (k : K) :
    ∀ (h : List (Attempt K)) (s : Store K) (acc : Option Truth), AllSteady h →
      (∀ t, acc = some t → t.negative = true → status s k ≠ .current .pass) →
      ∀ t, h.foldl (noteTruth k) acc = some t → t.negative = true →
        status (h.foldl (stepReg (rule p) o) s) k ≠ .current .pass := by
  intro h
  induction h with
  | nil => intro s acc _ inv; exact inv
  | cons a t ih =>
    intro s acc hs _
    apply ih
    · intro b hb; exact hs b (List.mem_cons_of_mem _ hb)
    · exact v1treg_step o ho p hp k s acc a (hs a (List.mem_cons_self ..))

/-- Under an observation function meeting `Std`, a policy that publishes a pass only for a bound
pass meets `V1tReg`, for histories of every length. -/
theorem v1treg_of (o : Observe K) (ho : o.Std) (p : Policy) (hp : p.PassOnlyBound) :
    V1tReg o (rule p) := by
  intro h k t hs hl hneg
  exact v1treg_fold o ho p hp k h none none hs (fun _ h => by cases h) t hl hneg

/-- Under every observation function meeting `Std`, `merciAsRead` meets `V0reg` and `V1tReg`. -/
theorem registered_merciAsRead_meets_v0reg_v1treg (o : Observe K) (ho : o.Std) :
    V0reg o (rule merciAsRead) ∧ V1tReg o (rule merciAsRead) :=
  ⟨v0reg_of o ho _ merciAsRead_publishes_bound_pass,
   v1treg_of o ho _ merciAsRead_pass_only_bound⟩

/-- Under every observation function, over any nonempty key type, no rule meeting V0 meets
`V1tAll`. -/
theorem no_unregistered_rule_meets_v0_v1tAll (o : Observe K) (r : Rule K) (k : K) :
    V0 o r → ¬ V1tAll o r := by
  intro h0 h1
  obtain ⟨hs, hl, hc⟩ := an_unwritten_failure_survives_every_rule o r k h0
  exact h1 _ k .fail hs hl rfl hc

/-- Under every observation function, over any nonempty key type, no rule meets `V0reg` and
`V4reg`. -/
theorem no_registered_rule_meets_v0reg_v4reg (o : Observe K) (r : Rule K) (k : K) :
    ¬ (V0reg o r ∧ V4reg o r) := by
  rintro ⟨h0, h4⟩
  let ap : Attempt K := ⟨k, k, .pass, some k, true⟩
  let an : Attempt K := ⟨k, k, .silent, some k, false⟩
  let as : Attempt K := ⟨k, k, .silent, some k, true⟩
  have hcp : status (stepReg r o none ap) k = .current .pass := h0 [] ap rfl rfl rfl
  have hs := store_of_current_pass hcp
  have hrep : replayReg r o [ap] = stepReg r o none ap := rfl
  have e1 := h4 [ap] as rfl
  rw [hrep, hs] at e1
  have hrep2 : replayReg r o [ap, an] = some ⟨k, .pass, true⟩ := by
    show stepReg r o (stepReg r o none ap) an = _
    rw [hs]; rfl
  have e2 := h4 [ap, an] as rfl
  rw [hrep2] at e2
  simp only [stepReg, as, if_true, act, Option.map] at e1 e2
  rw [e1] at e2
  cases e2

/-! ## V14: releasing a hold -/

/-- V9 extended to a release: whenever a steady attempt turns a held record into an unheld one,
the new record's key is the key the attempt's checker read. -/
def V9r (o : Observe K) (r : Rule K) : Prop :=
  ∀ (h : List (Attempt K)) (a : Attempt K) (rec₀ rec : Record K), a.Steady →
    replay r o h = some rec₀ → rec₀.held = true →
    step r o (replay r o h) a = some rec → rec.held = false → rec.key = a.read

/-- Under an observation function meeting `Std`, a policy that publishes only bound observations
meets V9r. -/
theorem v9r_of (o : Observe K) (ho : o.Std) (p : Policy) (hp : p.PutsOnlyBound) :
    V9r o (rule p) := by
  intro h a rec₀ rec hst hrep hheld hstep hrel
  rw [hrep] at hstep
  unfold step at hstep
  cases hw : a.writes with
  | false =>
    rw [hw] at hstep
    simp only [Bool.false_eq_true, if_false, Option.some.injEq] at hstep
    subst hstep; rw [hheld] at hrel; cases hrel
  | true =>
    rw [hw] at hstep
    simp only [if_true] at hstep
    unfold rule at hstep
    generalize hact : p (sameKey (some rec₀) (o a).pre) (o a).result (o a).bound = action at hstep
    cases action with
    | keep =>
      simp only [act, Option.some.injEq] at hstep
      subst hstep; rw [hheld] at hrel; cases hrel
    | hold =>
      simp only [act, Option.map, Option.some.injEq] at hstep
      subst hstep; cases hrel
    | put v =>
      simp only [act, Option.some.injEq] at hstep
      subst hstep
      have hb := hp _ _ _ _ hact
      have hpost := ho.bound a hb
      have hread := hst hpost
      show (o a).pre = a.read
      rw [ho.pre a, hread]

/-- On an observed pass, bound or not, under the record's key: the record with `held` false;
otherwise `rule holdStopped`. -/
def releaseOnPass : Rule K := fun s x =>
  match s with
  | some r => if x.result = .pass ∧ r.key = x.pre then some { r with held := false }
              else rule holdStopped s x
  | none => rule holdStopped s x

end MultiTargetVerdicts

/-- Under `draftSeen` at `K = Nat`, for `releaseOnPass`: after `[passAt0, silentAt0]` the record
is a held pass on key 0; the attempt `⟨0, 1, .pass, none, true⟩` turns it into an unheld pass on
key 0; the two records have the same key and verdict; and `releaseOnPass` fails V9r. -/
theorem releaseOnPass_fails_v9r :
    replay (releaseOnPass (K := Nat)) draftSeen [passAt0, silentAt0] = some ⟨0, .pass, true⟩ ∧
    step (releaseOnPass (K := Nat)) draftSeen (some ⟨0, .pass, true⟩) ⟨0, 1, .pass, none, true⟩
      = some ⟨0, .pass, false⟩ ∧
    core (some (⟨0, .pass, true⟩ : Record Nat)) = core (some (⟨0, .pass, false⟩ : Record Nat)) ∧
    ¬ V9r draftSeen (releaseOnPass (K := Nat)) := by
  refine ⟨by decide +kernel, by decide +kernel, rfl, ?_⟩
  intro h
  have := h [passAt0, silentAt0] ⟨0, 1, .pass, none, true⟩ ⟨0, .pass, true⟩ ⟨0, .pass, false⟩
    (by intro h; cases h) (by decide +kernel) rfl (by decide +kernel) rfl
  cases this

section Classify
variable {K : Type} [DecidableEq K]

/-! ## V15: which sets of hypotheses some rule meets with V0 -/

/-- A choice of hypotheses among V1t, V1o, V2, V3, V4, V5, V9. -/
structure Clauses where
  v1t : Bool
  v1o : Bool
  v2 : Bool
  v3 : Bool
  v4 : Bool
  v5 : Bool
  v9 : Bool
  deriving DecidableEq, Repr

/-- `r` meets every hypothesis chosen in `c`, under `o`. -/
def Meets (o : Observe K) (r : Rule K) (c : Clauses) : Prop :=
  (c.v1t = true → V1t o r) ∧ (c.v1o = true → V1o o r) ∧ (c.v2 = true → V2 o r) ∧
    (c.v3 = true → V3 o r) ∧ (c.v4 = true → V4 o r) ∧ (c.v5 = true → V5 o r) ∧
    (c.v9 = true → V9 o r)

/-- Some steady negative attempt whose store update would take effect is observed exactly as some
`silent` attempt whose store update would take effect. -/
def Collision (o : Observe K) : Prop :=
  ∃ a b : Attempt K, a.truth.negative = true ∧ b.truth = .silent ∧ a.Steady ∧
    a.writes = true ∧ b.writes = true ∧ o a = o b

/-- A bound pass publishes a pass; every other observation holds the record. -/
def holdAll : Policy := fun _ r b =>
  match r, b with
  | .pass, true => .put .pass
  | _, _ => .hold

/-- Under an observation function meeting `Std`, `holdAll` meets V0, V1t, V1o, V2, V3, V5 and V9,
for histories of every length. -/
theorem holdAll_meets_v0_v1t_v1o_v2_v3_v5_v9 (o : Observe K) (ho : o.Std) :
    V0 o (rule holdAll) ∧ V1t o (rule holdAll) ∧ V1o o (rule holdAll) ∧ V2 o (rule holdAll) ∧
      V3 o (rule holdAll) ∧ V5 o (rule holdAll) ∧ V9 o (rule holdAll) := by
  have hpub : holdAll.PublishesBoundPass := by intro same; rfl
  have hkeep : holdAll.KeepsNegatives := by
    constructor
    · intro same r b; cases same <;> cases r <;> cases b <;> decide
    · intro same r b; cases same <;> cases r <;> cases b <;> decide
  have hcov : Covers o holdAll := by
    intro a ha _ _ same
    have hnp : (o a).result ≠ .pass := fun h => by
      have := ho.pass a h; rw [this] at ha; cases ha
    revert hnp
    generalize (o a).result = res
    generalize (o a).bound = bnd
    intro hnp
    cases same <;> cases res <;> cases bnd <;> first | exact absurd rfl hnp | decide
  refine ⟨v0_of o ho _ hpub, v1t_of o ho _ hkeep hcov, v1o_of o _ hkeep,
    v2_of o ho _ (fun same => Or.inr rfl), v3_of o ho _ rfl, v5_of o ho _ hkeep.2,
    v9_of o ho _ ?_⟩
  intro same r b v h
  cases r <;> cases b <;> simp [holdAll] at h ⊢

theorem holdKeepBound_puts_only_bound : holdKeepBound.PutsOnlyBound := by
  intro same r b v; cases same <;> cases r <;> cases b <;> cases v <;> decide

/-- Under an observation function meeting `Std`, over a nonempty key type: some rule meets V0 and
every hypothesis chosen in `c` if and only if `c` does not choose both V3 and V4, and does not
choose both V1t and V4 while `Collision o` holds. -/
theorem attainable_iff (o : Observe K) (ho : o.Std) (k : K) (c : Clauses) :
    (∃ r : Rule K, V0 o r ∧ Meets o r c) ↔
      ¬ (c.v3 = true ∧ c.v4 = true) ∧ ¬ (c.v1t = true ∧ c.v4 = true ∧ Collision o) := by
  constructor
  · rintro ⟨r, h0, h1t, -, -, h3, h4, -, -⟩
    refine ⟨fun ⟨e3, e4⟩ => no_rule_meets_v0_v3_v4 o r k ⟨h0, h3 e3, h4 e4⟩, ?_⟩
    rintro ⟨e1, e4, a, b, ha, hb, hst, hwa, hwb, heq⟩
    exact no_rule_meets_v0_v1t_v4_when_a_failure_looks_silent o r a b ha hb hst hwa hwb heq
      ⟨h0, h1t e1, h4 e4⟩
  · rintro ⟨h34, h14⟩
    cases hv4 : c.v4 with
    | false =>
      obtain ⟨a0, a1t, a1o, a2, a3, a5, a9⟩ := holdAll_meets_v0_v1t_v1o_v2_v3_v5_v9 o ho
      exact ⟨_, a0, fun _ => a1t, fun _ => a1o, fun _ => a2, fun _ => a3,
        fun e => absurd (hv4.symm.trans e) (by decide), fun _ => a5, fun _ => a9⟩
    | true =>
      have hkn := holdKeepBound_keeps_negatives
      refine ⟨rule holdKeepBound, v0_of o ho _ holdKeepBound_publishes_bound_pass, ?_,
        fun _ => v1o_of o _ hkn,
        fun _ => v2_of o ho _ (errors_no_verdict_of_keeps _ holdKeepBound_keeps_on_error),
        fun e3 => absurd ⟨e3, hv4⟩ h34, fun _ => v4_of o ho _ holdKeepBound_keeps_on_error,
        fun _ => v5_of o ho _ hkn.2, fun _ => v9_of o ho _ holdKeepBound_puts_only_bound⟩
      intro e1
      exact (holdKeepBound_meets_v0_v1t_v4_when_no_failure_looks_silent o ho
        (fun a b ha hb hst hwa hwb heq => h14 ⟨e1, hv4, a, b, ha, hb, hst, hwa, hwb, heq⟩)).2.1

/-- Over a nonempty key type, `Collision draftSeen` holds. -/
theorem draftSeen_collides (k : K) : Collision (draftSeen (K := K)) :=
  ⟨⟨k, k, .lost, some k, true⟩, ⟨k, k, .silent, some k, true⟩, rfl, rfl, fun _ => rfl, rfl, rfl,
    draftSeen_identifies_lost_with_silent ⟨k, k, .silent, some k, true⟩⟩

/-- `Collision captureSeen` does not hold. -/
theorem captureSeen_never_collides : ¬ Collision (captureSeen (K := K)) := by
  rintro ⟨a, b, ha, hb, -, -, -, heq⟩
  have hn := captureSeen_shows_negatives a ha
  have hs := (captureSeen_std (K := K)).silent b hb
  rw [heq, hs.1] at hn
  cases hn

end Classify

/-! ## V13: four axioms single out `guarded` -/

section Combine

/-- No support in the list is `refuted`. -/
def RefFree (l : List Sup) : Prop := l.contains .refuted = false

/-- The empty list is unsupported and each singleton other than `refuted` has its support's
standing in `best`. -/
def Calibration (f : List Sup → Standing) : Prop :=
  f [] = .unsupported ∧ ∀ x, x ≠ .refuted → f [x] = x.merci

/-- A list holding `refuted` is refuted. -/
def Veto (f : List Sup → Standing) : Prop := ∀ l, l.contains .refuted = true → f l = .refuted

/-- On a list without `refuted`, inserting a support other than `refuted` anywhere does not lower
the rank. -/
def NoDilution (f : List Sup → Standing) : Prop :=
  ∀ l₁ l₂ x, x ≠ .refuted → RefFree (l₁ ++ l₂) → (f (l₁ ++ l₂)).rank ≤ (f (l₁ ++ x :: l₂)).rank

/-- On a list without `refuted`, the result is unsupported or the `best` standing of a member. -/
def NoInvented (f : List Sup → Standing) : Prop :=
  ∀ l, RefFree l → f l = .unsupported ∨ ∃ x ∈ l, f l = x.merci

theorem refFree_append {l₁ l₂ : List Sup} : RefFree (l₁ ++ l₂) ↔ RefFree l₁ ∧ RefFree l₂ := by
  unfold RefFree; rw [List.contains_append]; cases l₁.contains .refuted <;> simp

theorem ne_refuted_of_mem {l : List Sup} (h : RefFree l) {x : Sup} (hx : x ∈ l) :
    x ≠ .refuted := by
  intro hr; subst hr
  unfold RefFree at h
  have : l.contains .refuted = true := List.contains_iff_mem.mpr hx
  rw [h] at this; cases this

theorem refFree_insert {l₁ l₂ : List Sup} {x : Sup} (hx : x ≠ .refuted)
    (h : RefFree (l₁ ++ l₂)) : RefFree (l₁ ++ x :: l₂) := by
  unfold RefFree at h ⊢
  simp only [List.contains_append, List.contains_cons] at h ⊢
  cases x <;> first | exact absurd rfl hx | simpa using h

theorem mem_insert_of_mem {l₁ l₂ : List Sup} {x y : Sup} (hy : y ∈ l₁ ++ l₂) :
    y ∈ l₁ ++ x :: l₂ := by
  rcases List.mem_append.mp hy with h1 | h2
  · exact List.mem_append_left _ h1
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)

theorem grow_right (f : List Sup → Standing) (hd : NoDilution f) :
    ∀ l₂ l₁, RefFree (l₁ ++ l₂) → (f l₁).rank ≤ (f (l₁ ++ l₂)).rank := by
  intro l₂
  induction l₂ with
  | nil => intro l₁ _; simp
  | cons z t ih =>
    intro l₁ h
    have hz : z ≠ .refuted := ne_refuted_of_mem h (by simp)
    have h1 : RefFree (l₁ ++ []) := by
      rw [List.append_nil]; exact (refFree_append.mp h).1
    have step1 := hd l₁ [] z hz h1
    rw [List.append_nil] at step1
    have h2 : RefFree ((l₁ ++ [z]) ++ t) := by rw [List.append_assoc]; exact h
    have step2 := ih (l₁ ++ [z]) h2
    rw [List.append_assoc] at step2
    exact Nat.le_trans step1 step2

theorem grow_left (f : List Sup → Standing) (hd : NoDilution f) :
    ∀ l₁ l₂, RefFree (l₁ ++ l₂) → (f l₂).rank ≤ (f (l₁ ++ l₂)).rank := by
  intro l₁
  induction l₁ with
  | nil => intro l₂ _; simp
  | cons z t ih =>
    intro l₂ h
    have hz : z ≠ .refuted := ne_refuted_of_mem h (by simp)
    have ht : RefFree (t ++ l₂) := by
      unfold RefFree at h ⊢; simp only [List.cons_append, List.contains_cons] at h
      cases hzr : (z == .refuted) <;> simp_all
    have step1 := ih l₂ ht
    have step2 := hd [] (t ++ l₂) z hz (by simpa using ht)
    simp only [List.nil_append] at step2
    exact Nat.le_trans step1 step2

theorem merci_rank_pos (x : Sup) : 1 ≤ x.merci.rank := by cases x <;> decide

theorem max_rank_left (a b : Standing) : a.rank ≤ (a.max b).rank := by
  unfold Standing.max; split <;> omega

theorem max_rank_right (a b : Standing) : b.rank ≤ (a.max b).rank := by
  unfold Standing.max; split <;> omega

theorem best_rank_pos (l : List Sup) : 1 ≤ (best l).rank := by
  induction l with
  | nil => decide
  | cons s t ih => exact Nat.le_trans ih (max_rank_right _ _)

theorem rank_le_best (l : List Sup) (x : Sup) (hx : x ∈ l) : x.merci.rank ≤ (best l).rank := by
  induction l with
  | nil => cases hx
  | cons s t ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · exact max_rank_left _ _
    · exact Nat.le_trans (ih h) (max_rank_right _ _)

theorem best_is_unsupported_or_member (l : List Sup) :
    best l = .unsupported ∨ ∃ x ∈ l, best l = x.merci := by
  induction l with
  | nil => left; rfl
  | cons s t ih =>
    unfold best Standing.max
    split
    · rcases ih with h | ⟨x, hx, h⟩
      · left; exact h
      · right; exact ⟨x, List.mem_cons_of_mem _ hx, h⟩
    · right; exact ⟨s, List.mem_cons_self, rfl⟩

theorem best_insert_rank (l₁ l₂ : List Sup) (x : Sup) :
    (best (l₁ ++ l₂)).rank ≤ (best (l₁ ++ x :: l₂)).rank := by
  rcases best_is_unsupported_or_member (l₁ ++ l₂) with hb | ⟨y, hy, hb⟩
  · rw [hb]; exact best_rank_pos _
  · rw [hb]; exact rank_le_best _ y (mem_insert_of_mem hy)

theorem rank_inj {a b : Standing} (h : a.rank = b.rank) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [Standing.rank] at h)

theorem best_calibration : Calibration best :=
  ⟨rfl, fun x _ => by cases x <;> decide +kernel⟩

theorem best_noDilution : NoDilution best := fun l₁ l₂ x _ _ => best_insert_rank l₁ l₂ x

theorem best_noInvented : NoInvented best := fun l _ => best_is_unsupported_or_member l

/-- `best` meets calibration, no dilution and no invented grade; `best [.refuted, .holds]` is
supported; `best` fails the veto. -/
theorem best_fails_only_veto :
    Calibration best ∧ NoDilution best ∧ NoInvented best ∧
      best [.refuted, .holds] = .supported ∧ ¬ Veto best :=
  ⟨best_calibration, best_noDilution, best_noInvented, by decide +kernel,
   fun h => absurd (h [.refuted, .holds] rfl) (by decide +kernel)⟩

theorem guarded_calibration : Calibration guarded :=
  ⟨rfl, fun x hx => by cases x <;> first | exact absurd rfl hx | decide +kernel⟩

theorem guarded_veto : Veto guarded := by
  intro l hl; unfold guarded; rw [if_pos hl]

theorem guarded_noDilution : NoDilution guarded := by
  intro l₁ l₂ x hx hfree
  have hfree' := refFree_insert hx hfree
  unfold guarded RefFree at *
  rw [hfree, hfree']
  simp only [Bool.false_eq_true, if_false]
  exact best_insert_rank l₁ l₂ x

theorem guarded_noInvented : NoInvented guarded := by
  intro l hfree
  unfold guarded RefFree at *; rw [hfree]; simp only [Bool.false_eq_true, if_false]
  exact best_is_unsupported_or_member l

/-- A function from support lists to standings meets calibration, veto, no dilution and no
invented grade if and only if it equals `guarded` on every list. -/
theorem guarded_iff_four_axioms (f : List Sup → Standing) :
    (Calibration f ∧ Veto f ∧ NoDilution f ∧ NoInvented f) ↔ ∀ l, f l = guarded l := by
  constructor
  · rintro ⟨⟨_, hc1⟩, hv, hd, hi⟩ l
    unfold guarded
    cases hr : l.contains .refuted
    · simp only [Bool.false_eq_true, if_false]
      have hfree : RefFree l := hr
      have lower : ∀ x ∈ l, x.merci.rank ≤ (f l).rank := by
        intro x hx
        obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hx
        have hxr : x ≠ .refuted := ne_refuted_of_mem hfree hx
        have hfree' : RefFree ([x] ++ l₂) := by
          have := (refFree_append.mp hfree).2; simpa using this
        have a1 := grow_right f hd l₂ [x] hfree'
        have a2 := grow_left f hd l₁ ([x] ++ l₂) (by simpa using hfree)
        rw [hc1 x hxr] at a1
        simp only [List.singleton_append] at a1 a2
        exact Nat.le_trans a1 a2
      apply rank_inj
      apply Nat.le_antisymm
      · rcases hi l hfree with h | ⟨x, hx, h⟩
        · rw [h]; exact best_rank_pos l
        · rw [h]; exact rank_le_best l x hx
      · rcases best_is_unsupported_or_member l with h | ⟨x, hx, h⟩
        · rw [h]
          rcases hi l hfree with h' | ⟨y, _, h'⟩
          · rw [h']; exact Nat.le_refl _
          · rw [h']; exact merci_rank_pos y
        · rw [h]; exact lower x hx
    · simp only [if_true]; exact hv l hr
  · intro h
    refine ⟨⟨by rw [h]; exact guarded_calibration.1,
        fun x hx => by rw [h]; exact guarded_calibration.2 x hx⟩,
      fun l hl => by rw [h]; exact guarded_veto l hl,
      fun l₁ l₂ x hx hf => by rw [h, h]; exact guarded_noDilution l₁ l₂ x hx hf,
      fun l hf => ?_⟩
    rcases guarded_noInvented l hf with e | ⟨x, hx, e⟩
    · left; rw [h]; exact e
    · right; exact ⟨x, hx, by rw [h]; exact e⟩

/-- A refutation decides; a list holding both `opened` and `pending` is supported; otherwise the
best support. -/
def promote (l : List Sup) : Standing :=
  if l.contains .refuted then .refuted
  else if l.contains .opened && l.contains .pending then .supported
  else best l

/-- `promote` meets calibration, veto and no dilution; `promote [.opened, .pending]` is
supported; `promote` fails no invented grade. -/
theorem promote_fails_only_noInvented :
    Calibration promote ∧ Veto promote ∧ NoDilution promote ∧
      promote [.opened, .pending] = .supported ∧ ¬ NoInvented promote := by
  refine ⟨⟨rfl, fun x hx => by cases x <;> first | exact absurd rfl hx | decide +kernel⟩,
    fun l hl => by unfold promote; rw [if_pos hl], ?_, by decide +kernel, ?_⟩
  · intro l₁ l₂ x hx hfree
    have hfree' := refFree_insert hx hfree
    unfold promote RefFree at *
    rw [hfree, hfree']
    simp only [Bool.false_eq_true, if_false]
    have hsub : ∀ y, (l₁ ++ l₂).contains y = true → (l₁ ++ x :: l₂).contains y = true :=
      fun y hy => List.contains_iff_mem.mpr (mem_insert_of_mem (List.contains_iff_mem.mp hy))
    by_cases hop : ((l₁ ++ l₂).contains .opened && (l₁ ++ l₂).contains .pending) = true
    · have hop' : ((l₁ ++ x :: l₂).contains .opened &&
          (l₁ ++ x :: l₂).contains .pending) = true := by
        simp only [Bool.and_eq_true] at hop ⊢
        exact ⟨hsub _ hop.1, hsub _ hop.2⟩
      rw [if_pos hop, if_pos hop']
      exact Nat.le_refl _
    · rw [if_neg hop]
      split
      · exact Nat.le_trans (best_insert_rank l₁ l₂ x)
          (by rw [best_eq]; split <;> (try split) <;> (try split) <;> decide)
      · exact best_insert_rank l₁ l₂ x
  · intro h
    rcases h [.opened, .pending] rfl with e | ⟨x, hx, e⟩
    · exact absurd e (by decide +kernel)
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl <;> exact absurd e (by decide +kernel)

/-- The lower of two standings by `rank`. -/
def Standing.lo (a b : Standing) : Standing := if a.rank ≤ b.rank then a else b

/-- The lowest `best` standing among `a` and the supports of the list. -/
def worstFrom (a : Standing) : List Sup → Standing
  | [] => a
  | s :: t => worstFrom (a.lo s.merci) t

/-- A refutation decides; otherwise the weakest support; unsupported for none. -/
def weakest (l : List Sup) : Standing :=
  if l.contains .refuted then .refuted
  else match l with
    | [] => .unsupported
    | s :: t => worstFrom s.merci t

theorem worstFrom_cases (a : Standing) (t : List Sup) :
    worstFrom a t = a ∨ ∃ x ∈ t, worstFrom a t = x.merci := by
  induction t generalizing a with
  | nil => left; rfl
  | cons s t ih =>
    simp only [worstFrom]
    rcases ih (a.lo s.merci) with h | ⟨x, hx, h⟩
    · rw [h]; unfold Standing.lo; split
      · left; rfl
      · right; exact ⟨s, List.mem_cons_self, rfl⟩
    · right; exact ⟨x, List.mem_cons_of_mem _ hx, h⟩

/-- `weakest` meets calibration, veto and no invented grade; `weakest [.holds]` is supported and
`weakest [.holds, .failed]` is unsupported; `weakest` fails no dilution. -/
theorem weakest_fails_only_noDilution :
    Calibration weakest ∧ Veto weakest ∧ NoInvented weakest ∧ weakest [.holds] = .supported ∧
      weakest [.holds, .failed] = .unsupported ∧ ¬ NoDilution weakest := by
  refine ⟨⟨rfl, fun x hx => by cases x <;> first | exact absurd rfl hx | decide +kernel⟩,
    fun l hl => by unfold weakest; rw [if_pos hl], ?_, by decide +kernel, by decide +kernel, ?_⟩
  · intro l hfree
    unfold weakest RefFree at *
    rw [hfree]; simp only [Bool.false_eq_true, if_false]
    cases l with
    | nil => left; rfl
    | cons s t =>
      right
      rcases worstFrom_cases s.merci t with h | ⟨x, hx, h⟩
      · exact ⟨s, List.mem_cons_self, h⟩
      · exact ⟨x, List.mem_cons_of_mem _ hx, h⟩
  · intro h
    have := h [.holds] [] .failed (by decide +kernel) rfl
    exact absurd this (by decide +kernel)

/-! ### The binary merge on the display chain is not a lattice polynomial -/

/-- The merge of two standings in the display order: refuted if either is, else the higher. -/
def Standing.merge (a b : Standing) : Standing :=
  if a = .refuted ∨ b = .refuted then .refuted else a.max b

/-- `guarded` of a concatenation is the merge of the two `guarded` values. -/
theorem guarded_append_merge (l₁ l₂ : List Sup) :
    guarded (l₁ ++ l₂) = (guarded l₁).merge (guarded l₂) := by
  unfold guarded
  rw [best_eq, best_eq, best_eq]
  simp only [List.contains_append]
  generalize l₁.contains .refuted = a1
  generalize l₁.contains .holds = b1
  generalize l₁.contains .pending = c1
  generalize l₁.contains .opened = d1
  generalize l₂.contains .refuted = a2
  generalize l₂.contains .holds = b2
  generalize l₂.contains .pending = c2
  generalize l₂.contains .opened = d2
  cases a1 <;> cases b1 <;> cases c1 <;> cases d1 <;> cases a2 <;> cases b2 <;> cases c2 <;>
    cases d2 <;> decide

/-- Lattice polynomials in two variables over `Standing`, ordered by `rank`. -/
inductive Poly2 where
  | x | y | const (c : Standing) | lo (p q : Poly2) | hi (p q : Poly2)

/-- Evaluation with `Standing.lo` as meet and `Standing.max` as join. -/
def Poly2.eval : Poly2 → Standing → Standing → Standing
  | .x, a, _ => a
  | .y, _, b => b
  | .const c, _, _ => c
  | .lo p q, a, b => (p.eval a b).lo (q.eval a b)
  | .hi p q, a, b => (p.eval a b).max (q.eval a b)

/-- Evaluation on ranks, with `min` and `max`. -/
def Poly2.evalN : Poly2 → Nat → Nat → Nat
  | .x, a, _ => a
  | .y, _, b => b
  | .const c, _, _ => c.rank
  | .lo p q, a, b => min (p.evalN a b) (q.evalN a b)
  | .hi p q, a, b => max (p.evalN a b) (q.evalN a b)

theorem lo_rank (a b : Standing) : (a.lo b).rank = min a.rank b.rank := by
  unfold Standing.lo; split <;> omega

theorem max_rank (a b : Standing) : (a.max b).rank = max a.rank b.rank := by
  unfold Standing.max; split <;> omega

theorem Poly2.eval_rank (p : Poly2) (a b : Standing) :
    (p.eval a b).rank = p.evalN a.rank b.rank := by
  induction p with
  | x => rfl
  | y => rfl
  | const c => rfl
  | lo p q ihp ihq => simp only [Poly2.eval, Poly2.evalN, lo_rank, ihp, ihq]
  | hi p q ihp ihq => simp only [Poly2.eval, Poly2.evalN, max_rank, ihp, ihq]

/-- With the second variable fixed, a polynomial on ranks `0` to `4` is
`max (value at 0) (min x (value at 4))`, and its value at 0 is at most its value at 4. -/
theorem Poly2.evalN_normal (p : Poly2) (b : Nat) :
    (∀ x, x ≤ 4 → p.evalN x b = max (p.evalN 0 b) (min x (p.evalN 4 b))) ∧
      p.evalN 0 b ≤ p.evalN 4 b := by
  induction p with
  | x => exact ⟨fun x hx => by simp only [Poly2.evalN]; omega, by simp only [Poly2.evalN]; omega⟩
  | y => exact ⟨fun x _ => by simp only [Poly2.evalN]; omega, by simp only [Poly2.evalN]; omega⟩
  | const c =>
    exact ⟨fun x _ => by simp only [Poly2.evalN]; omega, by simp only [Poly2.evalN]; omega⟩
  | lo p q ihp ihq =>
    obtain ⟨hp, mp⟩ := ihp
    obtain ⟨hq, mq⟩ := ihq
    refine ⟨fun x hx => ?_, ?_⟩
    · simp only [Poly2.evalN]; rw [hp x hx, hq x hx]; omega
    · simp only [Poly2.evalN]; omega
  | hi p q ihp ihq =>
    obtain ⟨hp, mp⟩ := ihp
    obtain ⟨hq, mq⟩ := ihq
    refine ⟨fun x hx => ?_, ?_⟩
    · simp only [Poly2.evalN]; rw [hp x hx, hq x hx]; omega
    · simp only [Poly2.evalN]; omega

/-- No lattice polynomial in two variables over `Standing` with `Standing.lo`, `Standing.max` and
constants equals `Standing.merge` on every pair. -/
theorem merge_not_lattice_polynomial : ¬ ∃ p : Poly2, ∀ a b, p.eval a b = a.merge b := by
  rintro ⟨p, hp⟩
  have e0 : p.evalN 0 4 = 0 := by
    rw [← show Standing.refuted.rank = 0 from rfl, ← show Standing.supported.rank = 4 from rfl,
      ← Poly2.eval_rank, hp]; decide +kernel
  have e4 : p.evalN 4 4 = 4 := by
    rw [← show Standing.supported.rank = 4 from rfl, ← Poly2.eval_rank, hp]; decide +kernel
  have e1 : p.evalN 1 4 = 4 := by
    rw [← show Standing.unsupported.rank = 1 from rfl, ← show Standing.supported.rank = 4 from rfl,
      ← Poly2.eval_rank, hp]; decide +kernel
  have := (p.evalN_normal 4).1 1 (by omega)
  rw [e0, e4, e1] at this
  omega

end Combine

/-! ## V16: a pass needs a reachable check -/

section Reach

/-- A parsed summary with the count of checks reported unreachable. -/
structure ReachLine where
  checks : Nat
  unreachable : Nat
  failed : Nat
  successful : Bool
  exitZero : Bool
  deriving DecidableEq, Repr

/-- The same summary without the unreachable count. -/
def ReachLine.line (l : ReachLine) : KaniLine := ⟨l.checks, l.failed, l.successful, l.exitZero⟩

/-- V16 for a reading: a pass is read only from a summary with fewer unreachable checks than
checks. -/
def V16 (read : ReachLine → Verdict) : Prop := ∀ l, read l = .pass → l.unreachable < l.checks

/-- `classifyVerdict` on the summary without the unreachable count. -/
def countRead (l : ReachLine) : Verdict := classifyVerdict l.line

/-- `classifyVerdict` when fewer checks are unreachable than reported, else a failure. -/
def reachRead (l : ReachLine) : Verdict :=
  if l.unreachable < l.checks then classifyVerdict l.line else .fail

/-- `countRead` reads one check, one unreachable, no failure, success and exit 0 as a pass, so it
fails V16. -/
theorem countRead_fails_v16 : countRead ⟨1, 1, 0, true, true⟩ = .pass ∧ ¬ V16 countRead :=
  ⟨by decide +kernel, fun h => absurd (h ⟨1, 1, 0, true, true⟩ (by decide +kernel))
    (by decide +kernel)⟩

theorem reachRead_meets_v16 : V16 reachRead := by
  intro l h
  unfold reachRead at h
  split at h
  · assumption
  · cases h

/-- A reading meeting V16 reads a pass only from a summary with a positive count of checks. -/
theorem positive_count_of_v16 (read : ReachLine → Verdict) (h : V16 read) :
    ∀ l, read l = .pass → 0 < l.checks := fun l hl => by have := h l hl; omega

end Reach
end VerdictLogic

#print axioms VerdictLogic.store_of_current_pass
#print axioms VerdictLogic.status_hold_ne
#print axioms VerdictLogic.status_put_iff
#print axioms VerdictLogic.core_hold
#print axioms VerdictLogic.step_of_writes
#print axioms VerdictLogic.step_of_not_writes
#print axioms VerdictLogic.draftSeen_std
#print axioms VerdictLogic.captureSeen_std
#print axioms VerdictLogic.draftSeen_identifies_lost_with_silent
#print axioms VerdictLogic.captureSeen_shows_negatives
#print axioms VerdictLogic.draftSeen_ignores_read
#print axioms VerdictLogic.captureSeen_ignores_read
#print axioms VerdictLogic.covers_captureSeen
#print axioms VerdictLogic.covers_draftSeen
#print axioms VerdictLogic.v0_of
#print axioms VerdictLogic.v1t_step
#print axioms VerdictLogic.v1t_fold
#print axioms VerdictLogic.v1t_of
#print axioms VerdictLogic.v1o_step
#print axioms VerdictLogic.v1o_fold
#print axioms VerdictLogic.v1o_of
#print axioms VerdictLogic.v2_of
#print axioms VerdictLogic.v3_of
#print axioms VerdictLogic.v4_of
#print axioms VerdictLogic.v5_step
#print axioms VerdictLogic.v5_fold
#print axioms VerdictLogic.v5_of
#print axioms VerdictLogic.v9_of
#print axioms VerdictLogic.memo_of
#print axioms VerdictLogic.no_rule_meets_v0_v3_v4
#print axioms VerdictLogic.no_rule_meets_v0_v1t_memo
#print axioms VerdictLogic.no_rule_meets_v0_v1t_v4_when_a_failure_looks_silent
#print axioms VerdictLogic.no_rule_meets_v0_v1t_v4_when_lost_looks_silent
#print axioms VerdictLogic.captureSeen_is_boundedSeen_recovering_every_failure
#print axioms VerdictLogic.draftSeen_is_boundedSeen_recovering_no_failure
#print axioms VerdictLogic.no_rule_meets_v0_v1t_v4_when_the_runner_misses_a_failure
#print axioms VerdictLogic.boundedSeen_never_binds_stopped
#print axioms VerdictLogic.holdKeepBound_publishes_bound_pass
#print axioms VerdictLogic.holdKeepBound_keeps_negatives
#print axioms VerdictLogic.holdKeepBound_keeps_on_error
#print axioms VerdictLogic.holdKeepBound_differs_from_holdKeep_only_on_bound_stopped
#print axioms VerdictLogic.holdKeepBound_meets_v0_v1t_v4_when_no_failure_looks_silent
#print axioms VerdictLogic.v0_v1t_v4_attainable_iff_no_failure_looks_silent
#print axioms VerdictLogic.no_holdless_policy_meets_v0_v1t_v9
#print axioms VerdictLogic.draftSeen_v1t_takes_every_stopped_run_off_a_pass
#print axioms VerdictLogic.draftSeen_v0_v1t_v2_hold_a_pass_on_every_stopped_run
#print axioms VerdictLogic.an_unwritten_failure_survives_every_rule
#print axioms VerdictLogic.merciAsRead_publishes_bound_pass
#print axioms VerdictLogic.merciAsRead_pass_only_bound
#print axioms VerdictLogic.merciAsRead_puts_only_bound
#print axioms VerdictLogic.merciAsRead_keeps_on_error
#print axioms VerdictLogic.memo_pass_only_bound
#print axioms VerdictLogic.memo_puts_only_bound
#print axioms VerdictLogic.memo_keeps_on_error
#print axioms VerdictLogic.memo_keeps_same_key
#print axioms VerdictLogic.failClosed_publishes_bound_pass
#print axioms VerdictLogic.failClosed_keeps_negatives
#print axioms VerdictLogic.failClosed_guards_stopped
#print axioms VerdictLogic.bindNegatives_publishes_bound_pass
#print axioms VerdictLogic.bindNegatives_keeps_negatives
#print axioms VerdictLogic.bindNegatives_keeps_on_error
#print axioms VerdictLogic.contest_publishes_bound_pass
#print axioms VerdictLogic.contest_keeps_negatives
#print axioms VerdictLogic.contest_errors_no_verdict
#print axioms VerdictLogic.contest_holds_on_error
#print axioms VerdictLogic.holdKeep_publishes_bound_pass
#print axioms VerdictLogic.holdKeep_keeps_negatives
#print axioms VerdictLogic.holdKeep_puts_only_bound
#print axioms VerdictLogic.holdKeep_keeps_on_error
#print axioms VerdictLogic.holdHold_publishes_bound_pass
#print axioms VerdictLogic.holdHold_keeps_negatives
#print axioms VerdictLogic.holdHold_puts_only_bound
#print axioms VerdictLogic.holdHold_errors_no_verdict
#print axioms VerdictLogic.holdHold_holds_on_error
#print axioms VerdictLogic.holdStopped_publishes_bound_pass
#print axioms VerdictLogic.holdStopped_keeps_negatives
#print axioms VerdictLogic.holdStopped_puts_only_bound
#print axioms VerdictLogic.holdStopped_errors_no_verdict
#print axioms VerdictLogic.holdStopped_holds_on_error
#print axioms VerdictLogic.holdStopped_guards_stopped
#print axioms VerdictLogic.errors_no_verdict_of_keeps
#print axioms VerdictLogic.holdKeep_differs_from_merciAsRead_only_on_unbound_negatives
#print axioms VerdictLogic.holdStopped_differs_from_holdKeep_only_on_stopped
#print axioms VerdictLogic.holdStopped_under_draftSeen_meets_v0_v1t_v1o_v2_v3_v5_v9
#print axioms VerdictLogic.holdKeep_under_draftSeen_meets_v0_v1o_v2_v4_v5_v9
#print axioms VerdictLogic.holdHold_under_captureSeen_meets_v0_v1t_v1o_v2_v3_v5_v9
#print axioms VerdictLogic.holdKeep_under_captureSeen_meets_v0_v1t_v1o_v2_v4_v5_v9
#print axioms VerdictLogic.under_draftSeen_two_maximal_sets_split_on_v4
#print axioms VerdictLogic.under_captureSeen_two_maximal_sets_split_on_v3_v4
#print axioms VerdictLogic.not_v0_of
#print axioms VerdictLogic.not_v1t_of
#print axioms VerdictLogic.not_v1o_of
#print axioms VerdictLogic.not_v2_of
#print axioms VerdictLogic.not_v3_of
#print axioms VerdictLogic.not_v4_of
#print axioms VerdictLogic.not_v5_of
#print axioms VerdictLogic.not_v9_of
#print axioms VerdictLogic.merciAsRead_drops_unread_failure
#print axioms VerdictLogic.merciAsRead_drops_lost_failure
#print axioms VerdictLogic.lost_past_prefix_leaves_pass_current_under_merciAsRead_and_holdKeep
#print axioms VerdictLogic.merciAsRead_keeps_pass_after_silent_run
#print axioms VerdictLogic.captureSeen_silent_and_lost_after_pass
#print axioms VerdictLogic.merciAsRead_under_draftSeen_profile
#print axioms VerdictLogic.merciAsRead_under_captureSeen_profile
#print axioms VerdictLogic.memo_under_draftSeen_profile
#print axioms VerdictLogic.memo_under_captureSeen_profile
#print axioms VerdictLogic.failClosed_under_draftSeen_profile
#print axioms VerdictLogic.failClosed_under_captureSeen_profile
#print axioms VerdictLogic.bindNegatives_under_draftSeen_profile
#print axioms VerdictLogic.bindNegatives_under_captureSeen_profile
#print axioms VerdictLogic.contest_under_draftSeen_profile
#print axioms VerdictLogic.contest_under_captureSeen_profile
#print axioms VerdictLogic.holdKeep_under_draftSeen_profile
#print axioms VerdictLogic.holdKeep_under_captureSeen_profile
#print axioms VerdictLogic.holdHold_under_draftSeen_profile
#print axioms VerdictLogic.holdHold_under_captureSeen_profile
#print axioms VerdictLogic.holdStopped_under_draftSeen_profile
#print axioms VerdictLogic.holdStopped_under_captureSeen_profile
#print axioms VerdictLogic.noReread_fails_v5
#print axioms VerdictLogic.keepAll_fails_v0
#print axioms VerdictLogic.best_eq
#print axioms VerdictLogic.best_shows_refuted_and_holds_as_supported
#print axioms VerdictLogic.best_fails_v6
#print axioms VerdictLogic.ledger_shows_pending_and_holds_as_pending
#print axioms VerdictLogic.ledger_fails_v7
#print axioms VerdictLogic.ne_true_of_false
#print axioms VerdictLogic.guarded_meets_v6
#print axioms VerdictLogic.guarded_meets_v7
#print axioms VerdictLogic.ledger_meets_v6
#print axioms VerdictLogic.best_meets_v7
#print axioms VerdictLogic.guarded_of_same_members
#print axioms VerdictLogic.guarded_append_comm
#print axioms VerdictLogic.guarded_append_self
#print axioms VerdictLogic.guarded_mono_of_not_refuted
#print axioms VerdictLogic.guarded_is_lowered_by_a_refutation_and_ignores_a_plain_failure
#print axioms VerdictLogic.strict_meets_v6_v7
#print axioms VerdictLogic.strict_differs_from_guarded_on_pending
#print axioms VerdictLogic.guarded_is_the_only_extension_of_best_where_a_refutation_decides
#print axioms VerdictLogic.empty_support_list_is_supported_only_by_ledger
#print axioms VerdictLogic.merciKani_passes_the_observed_line
#print axioms VerdictLogic.merciKani_fails_v8
#print axioms VerdictLogic.classify_calls_the_observed_line_vacuous
#print axioms VerdictLogic.classify_pass_counts_the_line_checks
#print axioms VerdictLogic.classify_meets_v8
#print axioms VerdictLogic.agree_sound_of_front_and_one_kernel
#print axioms VerdictLogic.agreement_sound_iff_front_sound
#print axioms VerdictLogic.one_sound_route_suffices_whatever_the_other
#print axioms VerdictLogic.shared_faulty_front_passes_a_false_statement
#print axioms VerdictLogic.lineLocal_prefixMonotone
#print axioms VerdictLogic.noNegative_not_prefixMonotone
#print axioms VerdictLogic.oneSummary_not_prefixMonotone
#print axioms VerdictLogic.boundedSeen_std
#print axioms VerdictLogic.boundedSeen_v0_v1t_v4_iff_every_lost_recovered
#print axioms VerdictLogic.v0reg_of
#print axioms VerdictLogic.v1treg_step
#print axioms VerdictLogic.v1treg_fold
#print axioms VerdictLogic.v1treg_of
#print axioms VerdictLogic.registered_merciAsRead_meets_v0reg_v1treg
#print axioms VerdictLogic.no_unregistered_rule_meets_v0_v1tAll
#print axioms VerdictLogic.no_registered_rule_meets_v0reg_v4reg
#print axioms VerdictLogic.v9r_of
#print axioms VerdictLogic.releaseOnPass_fails_v9r
#print axioms VerdictLogic.holdAll_meets_v0_v1t_v1o_v2_v3_v5_v9
#print axioms VerdictLogic.holdKeepBound_puts_only_bound
#print axioms VerdictLogic.attainable_iff
#print axioms VerdictLogic.draftSeen_collides
#print axioms VerdictLogic.captureSeen_never_collides
#print axioms VerdictLogic.refFree_append
#print axioms VerdictLogic.ne_refuted_of_mem
#print axioms VerdictLogic.refFree_insert
#print axioms VerdictLogic.mem_insert_of_mem
#print axioms VerdictLogic.grow_right
#print axioms VerdictLogic.grow_left
#print axioms VerdictLogic.merci_rank_pos
#print axioms VerdictLogic.max_rank_left
#print axioms VerdictLogic.max_rank_right
#print axioms VerdictLogic.best_rank_pos
#print axioms VerdictLogic.rank_le_best
#print axioms VerdictLogic.best_is_unsupported_or_member
#print axioms VerdictLogic.best_insert_rank
#print axioms VerdictLogic.rank_inj
#print axioms VerdictLogic.best_calibration
#print axioms VerdictLogic.best_noDilution
#print axioms VerdictLogic.best_noInvented
#print axioms VerdictLogic.best_fails_only_veto
#print axioms VerdictLogic.guarded_calibration
#print axioms VerdictLogic.guarded_veto
#print axioms VerdictLogic.guarded_noDilution
#print axioms VerdictLogic.guarded_noInvented
#print axioms VerdictLogic.guarded_iff_four_axioms
#print axioms VerdictLogic.promote_fails_only_noInvented
#print axioms VerdictLogic.worstFrom_cases
#print axioms VerdictLogic.weakest_fails_only_noDilution
#print axioms VerdictLogic.guarded_append_merge
#print axioms VerdictLogic.lo_rank
#print axioms VerdictLogic.max_rank
#print axioms VerdictLogic.Poly2.eval_rank
#print axioms VerdictLogic.Poly2.evalN_normal
#print axioms VerdictLogic.merge_not_lattice_polynomial
#print axioms VerdictLogic.countRead_fails_v16
#print axioms VerdictLogic.reachRead_meets_v16
#print axioms VerdictLogic.positive_count_of_v16
