import Minerva.Experiments.FutureEvidence.FutureEvidenceGateSourceReceipt

/-!
# Return origin for the two-world gated source

This sequential syntax adds a journal to the checked source fragment. Each
append selects an enabled early branch and a display from its checked row.
Its return witness comes from that append. A dependent let remembers the
return in a lexical binding, and a read borrows the record at that binding.
An endpoint projection uses the same binding to read one ordered Boolean.

Journal invocation names are ghost inputs. This model does not allocate
fresh invocation names or authenticate receipts supplied by a native store.
-/

namespace Minerva.Experiments.FutureEvidence.GateSource.Origin

/-- The invocation is supplied by the enclosing semantics. The evaluator
allocates only the slot, from the current journal length. -/
structure Anchor where
  invocation : Nat
  slot : Nat
  deriving DecidableEq, Repr

structure Entry where
  early : Early
  display : Kind
  capture : Bool
  deriving DecidableEq, Repr

structure Commit where
  anchor : Anchor
  entry : Entry
  snapshot : List Entry
  deriving DecidableEq, Repr

structure Journal where
  invocation : Nat
  entries : List Entry
  deriving DecidableEq, Repr

namespace Journal

def append (j : Journal) (entry : Entry) : Journal :=
  ⟨j.invocation, j.entries ++ [entry]⟩

def issued (j : Journal) (entry : Entry) : Commit :=
  ⟨⟨j.invocation, j.entries.length⟩, entry, (j.append entry).entries⟩

def Contains (j : Journal) (commit : Commit) : Prop :=
  commit.anchor.invocation = j.invocation ∧
    commit.snapshot.length = commit.anchor.slot + 1 ∧
    commit.snapshot[commit.anchor.slot]? = some commit.entry ∧
    commit.snapshot <+: j.entries

def Extends (before after : Journal) : Prop :=
  after.invocation = before.invocation ∧ before.entries <+: after.entries

theorem extends_refl (j : Journal) : Extends j j :=
  ⟨rfl, ⟨[], by simp⟩⟩

theorem extends_trans {a b c : Journal} (ab : Extends a b) (bc : Extends b c) :
    Extends a c :=
  ⟨bc.1.trans ab.1, ab.2.trans bc.2⟩

theorem extends_append (j : Journal) (entry : Entry) : Extends j (j.append entry) :=
  ⟨rfl, ⟨[entry], rfl⟩⟩

theorem contains_issued (j : Journal) (entry : Entry) :
    (j.append entry).Contains (j.issued entry) := by
  refine ⟨rfl, by simp [issued, append], ?_, (extends_refl (j.append entry)).2⟩
  simp [issued, append]

theorem contains_extend {before after : Journal} {commit : Commit}
    (contained : before.Contains commit) (extension : Extends before after) :
    after.Contains commit :=
  ⟨contained.1.trans extension.1.symm, contained.2.1, contained.2.2.1,
    contained.2.2.2.trans extension.2⟩

/-- A subsequent append cannot issue the anchor of any already committed record. -/
theorem issued_ne_of_contains {j : Journal} {commit : Commit} (contained : j.Contains commit)
    (entry : Entry) : (j.issued entry).anchor ≠ commit.anchor := by
  intro same
  have length := List.IsPrefix.length_le contained.2.2.2
  have snapshotLength := contained.2.1
  have slot : j.entries.length = commit.anchor.slot := congrArg Anchor.slot same
  omega

end Journal

/-- The entries are dependent on the actual display and capture of the
selected commit. The witness remains in the returned package. -/
structure Readout (commit : Commit) where
  entries : Entries commit.entry.display commit.entry.capture
  ordered : entries.ordered = commit.entry.display.receiptEntries commit.entry.capture

abbrev Record := Σ commit : Commit, Readout commit

def borrowed (commit : Commit) : Record :=
  ⟨commit, ⟨commit.entry.display.entries commit.entry.capture, by
    cases commit.entry.display <;> rfl⟩⟩

inductive Endpoint where
  | first
  | last
  deriving DecidableEq, Repr

def Endpoint.ordinal : Endpoint → Kind → Nat
  | .first, _ => 0
  | .last, kind => kind.arity - 1

theorem Endpoint.ordinal_lt (endpoint : Endpoint) (kind : Kind) :
    endpoint.ordinal kind < kind.arity := by
  cases endpoint <;> cases kind <;> decide

/-- Select from the ordered entries of the checked record. Both display widths
contain the selected endpoint. -/
def Endpoint.select (endpoint : Endpoint) (record : Record) : Bool :=
  record.2.entries.ordered[endpoint.ordinal record.1.entry.display]'(by
    rw [record.2.entries.length]
    exact endpoint.ordinal_lt record.1.entry.display)

/-- The operation carries the complete admitted table, together with the
selected early branch and the actual display offered on that branch. -/
structure Selection where
  source : Source
  checked : source.Checked
  early : Early
  enabled : source.enabled early = true
  display : Kind
  offered : (source.late (collapse early)).has display = true

def Selection.entry (selection : Selection) (capture : Bool) : Entry :=
  ⟨selection.early, selection.display, capture⟩

theorem Selection.display_member (selection : Selection) :
    selection.display ∈ selection.source.lateOutputs := by
  have earlyMember : selection.early ∈ selection.source.alternatives := by
    apply List.mem_filter.mpr
    refine ⟨?_, selection.enabled⟩
    cases selection.early <;> simp
  have lateMember : collapse selection.early ∈ selection.source.lateInputs :=
    Finset.mem_image_of_mem collapse (List.mem_toFinset.mpr earlyMember)
  apply Finset.mem_biUnion.mpr
  refine ⟨collapse selection.early, lateMember, ?_⟩
  apply List.mem_toFinset.mpr
  apply List.mem_filter.mpr
  refine ⟨?_, selection.offered⟩
  cases selection.display <;> simp

theorem Selection.signed_readout (selection : Selection) (capture : Bool) :
    ((selection.checked.bindReceipt capture).app
      (selection.checked.displayArrow selection.display capture selection.display_member)).image
      Receipt.ordered = {selection.display.receiptEntries capture} :=
  selection.checked.bindReceipt_ordered selection.display capture selection.display_member

structure Binding where
  value : Kind
  origin : Option Commit

inductive Ty where
  | bit
  | display
  | binding
  | record

abbrev Ty.Value : Ty → Type
  | .bit => Bool
  | .display => Kind
  | .binding => Binding
  | .record => Record

inductive Ref : List Ty → Ty → Type where
  | here {context : List Ty} {sort : Ty} : Ref (sort :: context) sort
  | there {context : List Ty} {sort other : Ty} :
      Ref context sort → Ref (other :: context) sort

inductive Env : List Ty → Type where
  | empty : Env []
  | cons {context : List Ty} {sort : Ty} :
      sort.Value → Env context → Env (sort :: context)

def Ref.lookup {context : List Ty} {sort : Ty} (ref : Ref context sort) :
    Env context → sort.Value :=
  match ref with
  | .here => fun | .cons value _ => value
  | .there older => fun | .cons _ rest => older.lookup rest

inductive Expr (context : List Ty) : Ty → Type where
  | var {sort : Ty} : Ref context sort → Expr context sort
  | bit : Bool → Expr context .bit
  | display : Kind → Expr context .display
  | returned : Ref context .binding → Expr context .display

def Expr.eval {context : List Ty} {sort : Ty} (expression : Expr context sort)
    (environment : Env context) : sort.Value :=
  match expression with
  | .var ref => ref.lookup environment
  | .bit value => value
  | .display value => value
  | .returned ref => (ref.lookup environment).value

/-- The two bind forms use actual syntax in an extended context. Only
dependent let gives its continuation access to the producer's return witness. -/
inductive Code : List Ty → Ty → Type where
  | pure {context : List Ty} {sort : Ty} : Expr context sort → Code context sort
  | append {context : List Ty} : Selection → Expr context .bit → Code context .display
  | choose {context : List Ty} {sort : Ty} :
      Expr context .bit → Code context sort → Code context sort → Code context sort
  | bind {context : List Ty} {a b : Ty} :
      Code context a → Code (a :: context) b → Code context b
  | letOrigin {context : List Ty} {sort : Ty} :
      Code context .display → Code (.binding :: context) sort → Code context sort
  | read {context : List Ty} : Ref context .binding → Code context .record
  | project {context : List Ty} : Endpoint → Ref context .binding → Code context .bit
  | forward {context : List Ty} : Ref context .binding → Code context .display

structure Returned (sort : Ty) where
  value : sort.Value
  origin : Option Commit

def Returned.binding (result : Returned .display) : Binding :=
  ⟨result.value, result.origin⟩

def Returned.Matches : {sort : Ty} → Returned sort → Commit → Prop
  | .display, result, commit => result.value = commit.entry.display
  | .bit, _, _ | .binding, _, _ | .record, _, _ => True

/-- A valid ordered trace records every append at exactly its issued slot. -/
inductive Trace : Journal → List Commit → Journal → Prop where
  | nil (j : Journal) : Trace j [] j
  | cons {j endState : Journal} {suffix : List Commit} (entry : Entry) :
      Trace (j.append entry) suffix endState → Trace j (j.issued entry :: suffix) endState

namespace Trace

theorem append {start middle finish : Journal} {initialEvents suffix : List Commit}
    (first : Trace start initialEvents middle) (last : Trace middle suffix finish) :
    Trace start (initialEvents ++ suffix) finish := by
  induction first with
  | nil => exact last
  | cons entry _ ih => exact .cons entry (ih last)

theorem journal_extends {start finish : Journal} {events : List Commit} (trace : Trace start events finish) :
    start.Extends finish := by
  induction trace with
  | nil => exact Journal.extends_refl _
  | cons entry _ ih => exact Journal.extends_trans (Journal.extends_append _ entry) ih

theorem final_entries {start finish : Journal} {events : List Commit}
    (trace : Trace start events finish) :
    finish.entries = start.entries ++ events.map Commit.entry := by
  induction trace with
  | nil => simp
  | cons entry _ ih => simpa [Journal.issued, Journal.append, List.append_assoc] using ih

theorem contains {start finish : Journal} {events : List Commit} {commit : Commit}
    (trace : Trace start events finish) (member : commit ∈ events) : finish.Contains commit := by
  induction trace with
  | nil => simp at member
  | cons entry _ ih =>
    rcases List.mem_cons.mp member with rfl | tail
    · exact Journal.contains_extend (Journal.contains_issued _ entry)
        (Trace.journal_extends (by assumption))
    · exact ih tail

theorem head_anchor {start finish : Journal} {commit : Commit} {rest : List Commit}
    (trace : Trace start (commit :: rest) finish) :
    commit.anchor = ⟨start.invocation, start.entries.length⟩ := by
  cases trace
  rfl

end Trace

/-- Evaluation introduces commit witnesses only at append. Forwarding
requires an existing witness at a valid retained journal entry. -/
inductive Eval : {context : List Ty} → {sort : Ty} → Code context sort → Env context →
    Journal → Returned sort → Journal → List Commit → Prop where
  | pure {context sort} (expression : Expr context sort) (env : Env context) (j : Journal) :
      Eval (.pure expression) env j ⟨expression.eval env, none⟩ j []
  | append {context} (selection : Selection) (capture : Expr context .bit)
      (env : Env context) (j : Journal) :
      Eval (.append selection capture) env j
        ⟨selection.display, some (j.issued (selection.entry (capture.eval env)))⟩
        (j.append (selection.entry (capture.eval env))) [j.issued (selection.entry (capture.eval env))]
  | choose {context sort} {test : Expr context .bit} {left right : Code context sort}
      {env start result finish events} :
      Eval (if test.eval env = true then left else right) env start result finish events →
      Eval (.choose test left right) env start result finish events
  | bind {context a b} {producer : Code context a} {body : Code (a :: context) b}
      {env start first middle initialEvents result finish suffix} :
      Eval producer env start first middle initialEvents →
      Eval body (.cons first.value env) middle result finish suffix →
      Eval (.bind producer body) env start result finish (initialEvents ++ suffix)
  | letOrigin {context sort} {producer : Code context .display}
      {body : Code (.binding :: context) sort} {env start first middle initialEvents result finish suffix} :
      Eval producer env start first middle initialEvents →
      Eval body (.cons first.binding env) middle result finish suffix →
      Eval (.letOrigin producer body) env start result finish (initialEvents ++ suffix)
  | read {context} {ref : Ref context .binding} {env j commit} :
      (ref.lookup env).origin = some commit →
      (ref.lookup env).value = commit.entry.display →
      j.Contains commit →
      Eval (.read ref) env j ⟨borrowed commit, none⟩ j []
  | project {context} {endpoint : Endpoint} {ref : Ref context .binding} {env j commit} :
      (ref.lookup env).origin = some commit →
      (ref.lookup env).value = commit.entry.display →
      j.Contains commit →
      Eval (.project endpoint ref) env j ⟨endpoint.select (borrowed commit), none⟩ j []
  | forward {context} {ref : Ref context .binding} {env j commit} :
      (ref.lookup env).origin = some commit →
      (ref.lookup env).value = commit.entry.display →
      j.Contains commit →
      Eval (.forward ref) env j ⟨(ref.lookup env).value, some commit⟩ j []

namespace Eval

theorem trace {context sort} {code : Code context sort} {env start result finish events}
    (run : Eval code env start result finish events) : Trace start events finish := by
  induction run with
  | pure => exact .nil _
  | append => exact .cons _ (.nil _)
  | choose _ ih => exact ih
  | bind _ _ first last => exact first.append last
  | letOrigin _ _ first last => exact first.append last
  | read => exact .nil _
  | project => exact .nil _
  | forward => exact .nil _

/-- Any committed output is valid in the resulting journal. A committed
display agrees with the actual display of that receipt. -/
theorem return_origin_valid {context sort} {code : Code context sort} {env start result finish events}
    (run : Eval code env start result finish events) {commit : Commit}
    (selected : result.origin = some commit) :
    result.Matches commit ∧ finish.Contains commit := by
  induction run with
  | pure => cases selected
  | append =>
      cases selected
      exact ⟨rfl, Journal.contains_issued _ _⟩
  | choose _ ih => exact ih selected
  | bind _ _ _ last => exact last selected
  | letOrigin _ _ _ last => exact last selected
  | read => cases selected
  | project => cases selected
  | forward fromEnv display valid =>
      cases selected
      exact ⟨display, valid⟩

/-- The exact returned receipt can still be read after a prefix-preserving
extension. Both display agreement and journal validity come from evaluation. -/
theorem read_after_extension {context} {producer : Code context .display}
    {env start first middle prefixEvents later commit}
    (run : Eval producer env start first middle prefixEvents)
    (selected : first.origin = some commit) (extension : middle.Extends later) :
    Eval (.read .here) (.cons first.binding env) later ⟨borrowed commit, none⟩ later [] := by
  have valid := run.return_origin_valid selected
  exact .read selected valid.1 (Journal.contains_extend valid.2 extension)

/-- Invert a run at its actual lexical cut. The continuation starts at
the producer's end state with precisely its returned value and origin. -/
theorem letOrigin_iff {context sort} {producer : Code context .display}
    {body : Code (.binding :: context) sort} {env start result finish events} :
    Eval (.letOrigin producer body) env start result finish events ↔
      ∃ first middle initialEvents suffix,
        Eval producer env start first middle initialEvents ∧
        Eval body (.cons first.binding env) middle result finish suffix ∧
        events = initialEvents ++ suffix := by
  constructor
  · intro run
    cases run with
    | letOrigin left right => exact ⟨_, _, _, _, left, right, rfl⟩
  · rintro ⟨first, middle, initialEvents, suffix, left, right, rfl⟩
    exact .letOrigin left right

/-- No read of a purely returned display can produce a successful receipt. -/
theorem pure_let_read_refused {context} (display : Expr context .display)
    {env start result finish events} :
    ¬ Eval (.letOrigin (.pure display) (.read .here)) env start result finish events := by
  intro run
  obtain ⟨_, _, _, _, first, body, _⟩ := letOrigin_iff.mp run
  cases first
  cases body with
  | read selected => cases selected

/-- A read preserves the captured commit exactly, independent of the more
recent entries that are visible in the same journal. -/
theorem read_selected {context} {ref : Ref context .binding} {env j result finish events}
    (run : Eval (.read ref) env j result finish events) :
    (ref.lookup env).origin = some result.value.1 ∧ finish = j ∧ events = [] := by
  cases run with
  | read selected => exact ⟨selected, rfl, rfl⟩

/-- Weakening a read by a value that the read does not use keeps the same
lexically selected witness and the same empty commit trace. -/
theorem read_weaken {context : List Ty} {other : Ty} (unused : other.Value)
    {ref : Ref context .binding} {env j result finish events} :
    Eval (.read (.there ref)) (.cons unused env) j result finish events ↔
      Eval (.read ref) env j result finish events := by
  constructor <;> intro run <;> cases run with
  | read selected display contained => exact .read selected display contained

end Eval

/-- At a raw receipt boundary, the expected anchor and the validating
journal come from the context rather than from the candidate receipt. -/
def Compatible (expected : Anchor) (journal : Journal) (candidate : Commit) : Prop :=
  candidate.anchor = expected ∧ journal.Contains candidate

theorem no_factorization {View : Type} (erase : Commit → View)
    {expected : Anchor} {journal : Journal} {good bad : Commit}
    (same : erase good = erase bad) (accepts : Compatible expected journal good)
    (refuses : ¬ Compatible expected journal bad) :
    ¬ ∃ check : View → Bool, ∀ candidate,
      check (erase candidate) = true ↔ Compatible expected journal candidate := by
  rintro ⟨check, correct⟩
  have accepted := (correct good).mpr accepts
  rw [same] at accepted
  exact refuses ((correct bad).mp accepted)

end Minerva.Experiments.FutureEvidence.GateSource.Origin

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Selection.display_member' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Selection.display_member

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Selection.signed_readout' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Selection.signed_readout

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Code

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Eval

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Trace.final_entries' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Trace.final_entries

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Eval.trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Eval.trace

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Eval.return_origin_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Eval.return_origin_valid

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Eval.read_after_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Eval.read_after_extension

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Eval.letOrigin_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Eval.letOrigin_iff

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Eval.pure_let_read_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Eval.pure_let_read_refused

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Eval.read_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Eval.read_selected

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Eval.read_weaken' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Eval.read_weaken

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.no_factorization' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.no_factorization

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Endpoint.ordinal_lt' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Endpoint.ordinal_lt

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Endpoint.select' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Endpoint.select
