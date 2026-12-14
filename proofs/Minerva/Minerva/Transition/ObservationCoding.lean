import Std

/-! Finite observation supports and local updates for deterministic retained codes.
The tables consume only the keys available at the corresponding operation. -/

namespace Minerva.Transition.ObservationCoding

universe u v w x y z p k

section Tables

variable {Key : Type u} {Value : Type v}

/-- Listed rows with the same key agree on the required result. -/
def Functional (table : List (Key × Value)) : Prop :=
  ∀ ⦃key left right⦄, (key, left) ∈ table → (key, right) ∈ table → left = right

/-- Unlisted keys create no obligations. -/
def Fits (table : List (Key × Value)) (read : Key → Option Value) : Prop :=
  ∀ ⦃key value⦄, (key, value) ∈ table → read key = some value

def lookup [DecidableEq Key] (table : List (Key × Value)) (key : Key) : Option Value :=
  table.findSome? fun row => if row.1 = key then some row.2 else none

theorem Fits.functional {table : List (Key × Value)} {read : Key → Option Value}
    (fits : Fits table read) : Functional table := by
  intro key left right hleft hright
  exact Option.some.inj ((fits hleft).symm.trans (fits hright))

theorem lookup_correct [DecidableEq Key] {table : List (Key × Value)}
    (functional : Functional table) : Fits table (lookup table) := by
  intro key value member
  induction table with
  | nil => simp at member
  | cons row tail ih =>
    rcases row with ⟨rowKey, rowValue⟩
    by_cases same : rowKey = key
    · subst rowKey
      have equal := functional (List.mem_cons_self ..) member
      simp [lookup, equal]
    · have inTail : (key, value) ∈ tail := by
        rcases List.mem_cons.mp member with equal | present
        · exact False.elim (same (congrArg Prod.fst equal).symm)
        · exact present
      have tailFunctional : Functional tail := fun {_ _ _} left right =>
        functional (List.mem_cons_of_mem _ left) (List.mem_cons_of_mem _ right)
      simpa [lookup, same] using ih tailFunctional inTail

end Tables

/-- A required reply from one reached history under one supplied side input and query. -/
structure ObservationRow (State : Type u) (Side : Type v) (Query : Type w) (Reply : Type x) where
  state : State
  side : Side
  query : Query
  reply : Reply
  deriving DecidableEq

section Queries

variable {State : Type u} {Side : Type v} {Query : Type w} {Reply : Type x} {Symbol : Type y}

/-- Self-conflicts record two incompatible replies from the same issuer observation. -/
def Conflicts (support : List (ObservationRow State Side Query Reply)) (left right : State) : Prop :=
  ∃ side query first second,
    ⟨left, side, query, first⟩ ∈ support ∧ ⟨right, side, query, second⟩ ∈ support ∧ first ≠ second

def Separates (support : List (ObservationRow State Side Query Reply)) (encode : State → Symbol) : Prop :=
  ∀ ⦃left right⦄, Conflicts support left right → encode left ≠ encode right

def queryTable (support : List (ObservationRow State Side Query Reply)) (encode : State → Symbol) :
    List ((Symbol × Side × Query) × Reply) :=
  support.map fun row => ((encode row.state, row.side, row.query), row.reply)

def Decodes (support : List (ObservationRow State Side Query Reply)) (encode : State → Symbol)
    (decode : Symbol → Side → Query → Option Reply) : Prop :=
  ∀ row ∈ support, decode (encode row.state) row.side row.query = some row.reply

theorem queryTable_functional_iff [DecidableEq Reply] {support : List (ObservationRow State Side Query Reply)}
    {encode : State → Symbol} : Functional (queryTable support encode) ↔ Separates support encode := by
  constructor
  · intro functional left right ⟨side, query, first, second, hfirst, hsecond, different⟩ same
    have firstMember : ((encode left, side, query), first) ∈ queryTable support encode :=
      List.mem_map.mpr ⟨_, hfirst, rfl⟩
    have secondMember : ((encode left, side, query), second) ∈ queryTable support encode :=
      List.mem_map.mpr ⟨_, hsecond, by rw [same]⟩
    exact different (functional firstMember secondMember)
  · intro separates key first second hfirst hsecond
    rcases List.mem_map.mp hfirst with ⟨⟨s, d, q, o⟩, hs, hkey⟩
    rcases List.mem_map.mp hsecond with ⟨⟨t, d', q', o'⟩, ht, hkey'⟩
    have keys := (congrArg Prod.fst hkey).trans (congrArg Prod.fst hkey').symm
    have sameCode : encode s = encode t := congrArg Prod.fst keys
    have sameSide : d = d' := congrArg (fun key => key.2.1) keys
    have sameQuery : q = q' := congrArg (fun key => key.2.2) keys
    have sameReply : o = o' := by
      subst d'
      subst q'
      by_cases equal : o = o'
      · exact equal
      · exact False.elim (separates ⟨d, q, o, o', hs, ht, equal⟩ sameCode)
    exact (congrArg Prod.snd hkey).symm.trans (sameReply.trans (congrArg Prod.snd hkey'))

theorem Decodes.separates {support : List (ObservationRow State Side Query Reply)}
    {encode : State → Symbol} {decode : Symbol → Side → Query → Option Reply}
    (correct : Decodes support encode decode) : Separates support encode := by
  intro left right ⟨side, query, first, second, hfirst, hsecond, different⟩ equal
  exact different (Option.some.inj ((correct _ hfirst).symm.trans (equal ▸ correct _ hsecond)))

/-- The finite table is computed from the supplied rows and encoder. -/
def decoder [DecidableEq Symbol] [DecidableEq Side] [DecidableEq Query]
    (support : List (ObservationRow State Side Query Reply)) (encode : State → Symbol) :
    Symbol → Side → Query → Option Reply :=
  let table := queryTable support encode
  fun symbol side query => lookup table (symbol, side, query)

theorem decoder_correct [DecidableEq Symbol] [DecidableEq Side] [DecidableEq Query]
    [DecidableEq Reply]
    {support : List (ObservationRow State Side Query Reply)} {encode : State → Symbol}
    (separates : Separates support encode) : Decodes support encode (decoder support encode) := by
  intro row member
  exact lookup_correct (queryTable_functional_iff.mpr separates)
    (List.mem_map.mpr ⟨row, member, rfl⟩)

theorem decodes_iff [DecidableEq Symbol] [DecidableEq Side] [DecidableEq Query] [DecidableEq Reply]
    (support : List (ObservationRow State Side Query Reply)) (encode : State → Symbol) :
    (∃ decode, Decodes support encode decode) ↔ Separates support encode :=
  ⟨fun ⟨_, correct⟩ => correct.separates, fun separates => ⟨_, decoder_correct separates⟩⟩

end Queries

/-- A feasible transition and the input actually delivered to its updater. -/
structure TransitionRow (State : Type u) (Input : Type v) (Next : Type w) where
  source : State
  input : Input
  target : Next
  deriving DecidableEq

section Updates

variable {State : Type u} {Input : Type v} {Next : Type w} {Symbol : Type x} {NextSymbol : Type y}

def updateTable (steps : List (TransitionRow State Input Next))
    (encode : State → Symbol) (next : Next → NextSymbol) : List ((Symbol × Input) × NextSymbol) :=
  steps.map fun step => ((encode step.source, step.input), next step.target)

def Compatible (steps : List (TransitionRow State Input Next))
    (encode : State → Symbol) (next : Next → NextSymbol) : Prop :=
  ∀ ⦃left right⦄, left ∈ steps → right ∈ steps →
    encode left.source = encode right.source → left.input = right.input →
    next left.target = next right.target

def Updates (steps : List (TransitionRow State Input Next)) (encode : State → Symbol)
    (next : Next → NextSymbol) (update : Symbol → Input → Option NextSymbol) : Prop :=
  ∀ step ∈ steps, update (encode step.source) step.input = some (next step.target)

theorem Updates.compatible {steps : List (TransitionRow State Input Next)}
    {encode : State → Symbol} {next : Next → NextSymbol} {update : Symbol → Input → Option NextSymbol}
    (correct : Updates steps encode next update) : Compatible steps encode next := by
  intro left right hleft hright sameCode sameInput
  have first := correct left hleft
  rw [sameCode, sameInput, correct right hright] at first
  exact Option.some.inj first.symm

theorem updateTable_functional {steps : List (TransitionRow State Input Next)}
    {encode : State → Symbol} {next : Next → NextSymbol}
    (compatible : Compatible steps encode next) : Functional (updateTable steps encode next) := by
  intro key first second hfirst hsecond
  obtain ⟨left, hleft, firstKey⟩ := List.mem_map.mp hfirst
  obtain ⟨right, hright, secondKey⟩ := List.mem_map.mp hsecond
  have equal := (congrArg Prod.fst firstKey).trans (congrArg Prod.fst secondKey).symm
  have code := congrArg Prod.fst equal
  have input := congrArg Prod.snd equal
  exact (congrArg Prod.snd firstKey).symm.trans
    ((compatible hleft hright code input).trans (congrArg Prod.snd secondKey))

def updater [DecidableEq Symbol] [DecidableEq Input] (steps : List (TransitionRow State Input Next))
    (encode : State → Symbol) (next : Next → NextSymbol) :
    Symbol → Input → Option NextSymbol :=
  let table := updateTable steps encode next
  fun symbol input => lookup table (symbol, input)

theorem updater_correct [DecidableEq Symbol] [DecidableEq Input]
    {steps : List (TransitionRow State Input Next)} {encode : State → Symbol} {next : Next → NextSymbol}
    (compatible : Compatible steps encode next) : Updates steps encode next (updater steps encode next) := by
  intro step member
  exact lookup_correct (updateTable_functional compatible) (List.mem_map.mpr ⟨step, member, rfl⟩)

theorem updates_iff [DecidableEq Symbol] [DecidableEq Input] (steps : List (TransitionRow State Input Next))
    (encode : State → Symbol) (next : Next → NextSymbol) :
    (∃ update, Updates steps encode next update) ↔ Compatible steps encode next :=
  ⟨fun ⟨_, correct⟩ => correct.compatible, fun compatible => ⟨_, updater_correct compatible⟩⟩

end Updates

/-- The phase is public. A private choice of successor phase is not supplied to the updater. -/
structure Lifecycle (Phase : Type p) (State : Type u) (Initial : Type v)
    (Side : Type w) (Query : Type x) (Reply : Type y) (Input : Type z) where
  starts : List (Initial × (Phase × State))
  queries : List (ObservationRow (Phase × State) Side Query Reply)
  steps : List (TransitionRow (Phase × State) Input (Phase × State))

section Lifecycle

variable {Phase : Type p} {State : Type u} {Initial : Type v} {Side : Type w}
  {Query : Type x} {Reply : Type y} {Input : Type z} {Symbol : Type k}

structure Machine (Phase : Type p) (Initial : Type v)
    (Side : Type w) (Query : Type x) (Reply : Type y) (Input : Type z) (Symbol : Type k) where
  issue : Initial → Option Symbol
  query : (Phase × Symbol) → Side → Query → Option Reply
  update : (Phase × Symbol) → Input → Option Symbol

namespace Lifecycle

variable (model : Lifecycle Phase State Initial Side Query Reply Input)

def initialTable (encode : Phase × State → Symbol) : List (Initial × Symbol) :=
  model.starts.map fun start => (start.1, encode start.2)

def phased (encode : Phase × State → Symbol) (cut : Phase × State) : Phase × Symbol :=
  (cut.1, encode cut)

structure Valid (encode : Phase × State → Symbol) : Prop where
  initial : Functional (model.initialTable encode)
  queries : Separates model.queries (phased encode)
  steps : Compatible model.steps (phased encode) encode

structure Correct (encode : Phase × State → Symbol)
    (machine : Machine Phase Initial Side Query Reply Input Symbol) : Prop where
  initial : Fits (model.initialTable encode) machine.issue
  queries : Decodes model.queries (phased encode) machine.query
  steps : Updates model.steps (phased encode) encode machine.update

def synthesize [DecidableEq Phase] [DecidableEq Initial] [DecidableEq Side]
    [DecidableEq Query] [DecidableEq Input] [DecidableEq Symbol]
    (encode : Phase × State → Symbol) : Machine Phase Initial Side Query Reply Input Symbol where
  issue := lookup (model.initialTable encode)
  query := decoder model.queries (phased encode)
  update := updater model.steps (phased encode) encode

theorem synthesize_correct [DecidableEq Phase] [DecidableEq Initial] [DecidableEq Side]
    [DecidableEq Query] [DecidableEq Reply] [DecidableEq Input] [DecidableEq Symbol]
    {encode : Phase × State → Symbol} (valid : model.Valid encode) :
    model.Correct encode (model.synthesize encode) :=
  ⟨lookup_correct valid.initial, decoder_correct valid.queries, updater_correct valid.steps⟩

/-- A machine realizing the fixed state code exists exactly when that code
is valid on the supplied rows. The reverse direction builds all three tables. -/
theorem implements_iff [DecidableEq Phase] [DecidableEq Initial] [DecidableEq Side]
    [DecidableEq Query] [DecidableEq Reply] [DecidableEq Input] [DecidableEq Symbol]
    (encode : Phase × State → Symbol) :
    (∃ machine, model.Correct encode machine) ↔ model.Valid encode :=
  ⟨fun ⟨_, correct⟩ => ⟨correct.initial.functional, correct.queries.separates, correct.steps.compatible⟩,
    fun valid => ⟨_, model.synthesize_correct valid⟩⟩

/-- A path records the public phase and supplied input before each update. -/
inductive Path : (Phase × State) → List (Phase × Input) → (Phase × State) → Prop where
  | nil (cut) : Path cut [] cut
  | cons {step log finish} (member : step ∈ model.steps) (later : Path step.target log finish) :
      Path step.source ((step.source.1, step.input) :: log) finish

end Lifecycle

def Machine.advance (machine : Machine Phase Initial Side Query Reply Input Symbol) :
    Symbol → List (Phase × Input) → Option Symbol
  | symbol, [] => some symbol
  | symbol, (phase, input) :: rest =>
    (machine.update (phase, symbol) input).bind fun next => machine.advance next rest

/-- Issue a symbol and fold the supplied phase and input log. A `some` result
means that issuance and each update returned a symbol. Path support is a
separate premise of `Lifecycle.Correct.run` and `Lifecycle.Correct.run_answers`. -/
def Machine.run (machine : Machine Phase Initial Side Query Reply Input Symbol)
    (initial : Initial) (log : List (Phase × Input)) : Option Symbol :=
  (machine.issue initial).bind fun code => machine.advance code log

namespace Lifecycle

variable {model : Lifecycle Phase State Initial Side Query Reply Input} {encode : Phase × State → Symbol}
  {machine : Machine Phase Initial Side Query Reply Input Symbol}

theorem Correct.advance {source finish : Phase × State} {log : List (Phase × Input)}
    (correct : model.Correct encode machine) (path : model.Path source log finish) :
    machine.advance (encode source) log = some (encode finish) := by
  induction path with
  | nil => rfl
  | @cons step log finish member later ih =>
    have update := correct.steps step member
    change machine.update (step.source.1, encode step.source) step.input = some (encode step.target)
      at update
    simpa [Machine.advance, update] using ih

theorem Correct.run {initial : Initial} {source finish : Phase × State} {log : List (Phase × Input)}
    (correct : model.Correct encode machine) (start : (initial, source) ∈ model.starts)
    (path : model.Path source log finish) : machine.run initial log = some (encode finish) := by
  have issue := correct.initial (List.mem_map.mpr ⟨(initial, source), start, rfl⟩)
  simpa [Machine.run, issue] using correct.advance path

theorem Correct.run_answers {initial : Initial} {source : Phase × State} {log : List (Phase × Input)}
    {row : ObservationRow (Phase × State) Side Query Reply}
    (correct : model.Correct encode machine) (start : (initial, source) ∈ model.starts)
    (path : model.Path source log row.state) (query : row ∈ model.queries) :
    (machine.run initial log).bind (fun symbol => machine.query (row.state.1, symbol) row.side row.query) =
      some row.reply := by
  rw [correct.run start path]
  exact correct.queries row query

end Lifecycle

end Lifecycle

end Minerva.Transition.ObservationCoding

/-- info: 'Minerva.Transition.ObservationCoding.Fits.functional' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationCoding.Fits.functional

/-- info: 'Minerva.Transition.ObservationCoding.lookup_correct' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationCoding.lookup_correct

/-- info: 'Minerva.Transition.ObservationCoding.queryTable_functional_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationCoding.queryTable_functional_iff

/-- info: 'Minerva.Transition.ObservationCoding.Decodes.separates' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationCoding.Decodes.separates

/-- info: 'Minerva.Transition.ObservationCoding.decoder_correct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationCoding.decoder_correct

/-- info: 'Minerva.Transition.ObservationCoding.decodes_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationCoding.decodes_iff

/-- info: 'Minerva.Transition.ObservationCoding.Updates.compatible' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationCoding.Updates.compatible

/-- info: 'Minerva.Transition.ObservationCoding.updateTable_functional' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationCoding.updateTable_functional

/-- info: 'Minerva.Transition.ObservationCoding.updater_correct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationCoding.updater_correct

/-- info: 'Minerva.Transition.ObservationCoding.updates_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationCoding.updates_iff

/-- info: 'Minerva.Transition.ObservationCoding.Lifecycle.synthesize_correct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationCoding.Lifecycle.synthesize_correct

/-- info: 'Minerva.Transition.ObservationCoding.Lifecycle.implements_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationCoding.Lifecycle.implements_iff

/-- info: 'Minerva.Transition.ObservationCoding.Lifecycle.Correct.advance' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationCoding.Lifecycle.Correct.advance

/-- info: 'Minerva.Transition.ObservationCoding.Lifecycle.Correct.run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationCoding.Lifecycle.Correct.run

/-- info: 'Minerva.Transition.ObservationCoding.Lifecycle.Correct.run_answers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationCoding.Lifecycle.Correct.run_answers
