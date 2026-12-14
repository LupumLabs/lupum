import Minerva.Experiments.OfflineHandoff

/-! One fixed authenticated incarnation, a dense acceptance log and a single
successor. Each durable transition is atomic. A crash discards a staged copy.
The storage authority cannot fork or restore an earlier durable state. -/

namespace Minerva.Experiments.OfflineCustody

open OfflineRetention OfflineHandoff

variable {Q R D : Type}

/-- Expired receipts can be forgotten. Delayed publications may still ask
about the complete body at any ordinal. -/
structure Archive (Q R D : Type) where
  journal : Window Q R
  bodies : List (Q × Finset D)
  deriving DecidableEq

abbrev Log (Q R D : Type) := List (Decision Q R D)

def encode (width : Nat) (log : Log Q R D) : Archive Q R D :=
  ⟨compact width (log.map Decision.retry), log.map Decision.body⟩

def Archive.append (width : Nat) (a : Archive Q R D) (e : Decision Q R D) : Archive Q R D :=
  ⟨a.journal.commit width e.retry, a.bodies ++ [e.body]⟩

theorem encode_append (width : Nat) (log : Log Q R D) (e : Decision Q R D) :
    (encode width log).append width e = encode width (log ++ [e]) := by
  simp [Archive.append, encode, commit_compact]

private theorem append_spent (width : Nat) (a : Archive Q R D) (e : Decision Q R D) :
    (a.append width e).journal.spent = a.journal.spent + 1 := by
  simp only [Archive.append, Window.commit, Window.spent, compact, List.length_append,
    List.length_drop, List.length_cons, List.length_nil]
  omega

variable [DecidableEq D]

/-- Rebuild removal support from the manifest. No second removal index needs
to be trusted after a restart. -/
def Archive.restore (a : Archive Q R D) : Image Q R D :=
  ⟨a.journal, (a.bodies.map Prod.snd).toFinset.biUnion id⟩

theorem restore_encode (width : Nat) (log : Log Q R D) :
    (encode width log).restore = image width log := by
  simp [Archive.restore, encode, image, Function.comp_def, Decision.body]

/-- The exact handoff key for this observation contract. Equal keys may have
different expired receipts. The decoder admits unrestricted body probes. -/
theorem key_iff [DecidableEq Q] [Nonempty Q] (width : Nat) (a b : Log Q R D) :
    encode width a = encode width b ↔
      Equivalent (image width a) (image width b) ∧
      ∀ i body, included a i body = included b i body := by
  rw [equivalent_iff, included_iff]
  constructor
  · intro same
    exact ⟨by rw [← restore_encode, ← restore_encode, same], congrArg Archive.bodies same⟩
  · rintro ⟨same, membership⟩
    exact (Archive.mk.injEq ..).mpr ⟨congrArg Image.journal same, membership⟩

/-- The first archive owns all answers until installation. Staged bytes are
volatile. A copied candidate survives restart but is still untrusted. -/
inductive State (Q R D : Type) where
  | writing (source : Archive Q R D)
  | sealed (source : Archive Q R D)
  | staged (source candidate : Archive Q R D)
  | copied (source durable : Archive Q R D)
  | installed (successor : Archive Q R D)
  deriving DecidableEq

def State.owner : State Q R D → Archive Q R D
  | .writing a | .sealed a | .staged a _ | .copied a _ | .installed a => a

/-- Staging and copying need not move an external authority floor. Neither
is a promise that the predecessor's only copy may be discarded. -/
inductive Role where
  | writer | frozen | successor
  deriving DecidableEq

def State.role : State Q R D → Role
  | .writing _ => .writer
  | .installed _ => .successor
  | _ => .frozen

def State.openForWrites (s : State Q R D) : Bool := decide (s.role = .writer)

inductive Event (Q R D : Type) where
  | accept (slot : Nat) (entry : Decision Q R D)
  | seal
  | stage (candidate : Archive Q R D)
  | persist
  | install
  | crash

variable [DecidableEq Q] [DecidableEq R]

/-- Admission and scope are checked before this serialized step. In this
append-only model a stale ordinal or a write after sealing has no effect. -/
def step (width : Nat) : State Q R D → Event Q R D → State Q R D
  | .writing a, .accept i e =>
      if i = a.journal.spent then .writing (a.append width e) else .writing a
  | .writing a, .seal => .sealed a
  | .sealed a, .stage b | .staged a _, .stage b | .copied a _, .stage b => .staged a b
  | .staged a b, .persist => .copied a b
  | .staged a _, .crash => .sealed a
  | .copied a b, .install => if a = b then .installed b else .copied a b
  | s, _ => s

/-- Full log specification. Transfer is invisible at this boundary. -/
structure Reference (Q R D : Type) where
  log : Log Q R D
  writable : Bool

def Reference.step (r : Reference Q R D) : Event Q R D → Reference Q R D
  | .accept i e =>
      if r.writable ∧ i = r.log.length then { r with log := r.log ++ [e] } else r
  | .seal => { r with writable := false }
  | _ => r

def Represents (width : Nat) (s : State Q R D) (r : Reference Q R D) : Prop :=
  s.owner = encode width r.log ∧ s.openForWrites = r.writable

theorem step_refines (width : Nat) {s : State Q R D} {r : Reference Q R D}
    (h : Represents width s r) (e : Event Q R D) :
    Represents width (step width s e) (r.step e) := by
  rcases r with ⟨log, writable⟩
  rcases h with ⟨owner, openEq⟩
  dsimp only at owner openEq
  subst writable
  cases s <;> simp only [State.owner] at owner <;> subst_vars
  all_goals
    cases e <;> simp [step, Reference.step, Represents, State.owner, State.openForWrites, State.role,
      show (encode width log).journal.spent = log.length by simp [encode, spent_compact]]
  all_goals split_ifs <;> simp_all [encode_append]

/-- Applied to any prefix, including a cut before or after a lost reply. -/
theorem run_refines (width : Nat) {s : State Q R D} {r : Reference Q R D}
    (h : Represents width s r) (events : List (Event Q R D)) :
    Represents width (events.foldl (step width) s) (events.foldl Reference.step r) := by
  induction events generalizing s r with
  | nil => exact h
  | cons e rest ih => exact ih (step_refines width h e)

/-- The seal is permanent even when an old writer learned the correct next
ordinal, and even if the acknowledgement of the seal was lost. -/
theorem sealed_forever (width : Nat) (a : Archive Q R D) (events : List (Event Q R D)) :
    let final := events.foldl (step width) (.sealed a)
    final.owner = a ∧ final.openForWrites = false := by
  suffices ∀ s : State Q R D, s.owner = a → s.openForWrites = false →
      (events.foldl (step width) s).owner = a ∧
      (events.foldl (step width) s).openForWrites = false from this (.sealed a) rfl rfl
  induction events with
  | nil => exact fun _ owns closed => ⟨owns, closed⟩
  | cons e rest ih =>
    intro s owns closed
    rw [List.foldl_cons]
    apply ih <;> cases s <;> cases e <;>
      simp_all [step, State.owner, State.openForWrites, State.role]
    all_goals split_ifs <;> simp_all

/-- Recovery can always finish from a closed cut if the owner is readable
and these actions can run in order. -/
theorem finish (width : Nat) (s : State Q R D) (closed : s.openForWrites = false) :
    ([.crash, .stage s.owner, .persist, .crash, .install, .crash] : List (Event Q R D)).foldl
      (step width) s = .installed s.owner := by
  cases s <;> simp_all [List.foldl, step, State.owner, State.openForWrites, State.role]

/-- A durable candidate can take over exactly when it preserves every
promised observation, even across logs that differ at expired receipts. -/
theorem install_exactly_when [Nonempty Q] (width : Nat) (a b : Log Q R D) :
    step width (.copied (encode width a) (encode width b)) .install =
      .installed (encode width b) ↔
    Equivalent (image width a) (image width b) ∧
      ∀ i body, included a i body = included b i body := by
  rw [← key_iff]
  simp only [step]
  split <;> simp_all

def State.mark (s : State Q R D) : Nat :=
  s.owner.journal.spent + match s.role with
    | .writer => 0
    | .frozen => 1
    | .successor => 2

private theorem step_progress (width : Nat) (s : State Q R D) (e : Event Q R D) :
    let t := step width s e
    s.mark + 1 = t.mark ∨ (s.owner = t.owner ∧ s.role = t.role) := by
  cases s <;> cases e <;> simp [step, State.owner, State.role]
  case writing.seal => rfl
  all_goals split_ifs <;> simp_all [State.mark, State.owner, State.role, append_spent]

/-- For two cuts of the same nonforking run, the mark detects exactly
rollback of the authoritative archive or its role. It need not detect
loss of an uninstalled candidate. A separate authority must retain it. -/
theorem rollback_criterion (width : Nat) (s : State Q R D) (events : List (Event Q R D)) :
    let t := events.foldl (step width) s
    s.mark ≤ t.mark ∧ (s.mark = t.mark ↔ s.owner = t.owner ∧ s.role = t.role) := by
  induction events generalizing s with
  | nil => simp
  | cons e rest ih =>
    dsimp only [List.foldl_cons]
    obtain ⟨mono, criterion⟩ := ih (step width s e)
    have next := step_progress width s e
    have unchanged (u v : State Q R D) (o : u.owner = v.owner) (r : u.role = v.role) :
        u.mark = v.mark := by simp only [State.mark, o, r]
    rcases next with moved | ⟨owner, role⟩
    · refine ⟨by omega, fun _ => by omega, fun h => unchanged _ _ h.1 h.2⟩
    · rw [unchanged _ _ owner role, owner, role]
      exact ⟨mono, criterion⟩

/-- Every monotone natural-valued floor detecting changes in owner data
or role must increase at least as much as the mark along each run. -/
theorem least_floor (width : Nat) (floor : State Q R D → Nat)
    (mono : ∀ s e, floor s ≤ floor (step width s e))
    (detects : ∀ s e, floor s = floor (step width s e) →
      s.owner = (step width s e).owner ∧ s.role = (step width s e).role)
    (s : State Q R D) (events : List (Event Q R D)) :
    let t := events.foldl (step width) s
    floor s + t.mark ≤ floor t + s.mark := by
  induction events generalizing s with
  | nil => simp
  | cons e rest ih =>
    dsimp only [List.foldl_cons]
    have tail := ih (step width s e)
    have weak := mono s e
    have unchanged (same : s.owner = (step width s e).owner ∧ s.role = (step width s e).role) :
        s.mark = (step width s e).mark := by simp only [State.mark, same.1, same.2]
    rcases step_progress width s e with moved | same
    · by_cases eq : floor s = floor (step width s e)
      · have := unchanged (detects s e eq)
        omega
      · omega
    · have := unchanged same
      omega

end Minerva.Experiments.OfflineCustody

/-- info: 'Minerva.Experiments.OfflineCustody.encode_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.OfflineCustody.encode_append

/-- info: 'Minerva.Experiments.OfflineCustody.restore_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.OfflineCustody.restore_encode

/-- info: 'Minerva.Experiments.OfflineCustody.key_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.OfflineCustody.key_iff

/-- info: 'Minerva.Experiments.OfflineCustody.step_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.OfflineCustody.step_refines

/-- info: 'Minerva.Experiments.OfflineCustody.run_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.OfflineCustody.run_refines

/-- info: 'Minerva.Experiments.OfflineCustody.sealed_forever' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.OfflineCustody.sealed_forever

/-- info: 'Minerva.Experiments.OfflineCustody.finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.OfflineCustody.finish

/-- info: 'Minerva.Experiments.OfflineCustody.install_exactly_when' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.OfflineCustody.install_exactly_when

/-- info: 'Minerva.Experiments.OfflineCustody.rollback_criterion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.OfflineCustody.rollback_criterion

/-- info: 'Minerva.Experiments.OfflineCustody.least_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.OfflineCustody.least_floor
