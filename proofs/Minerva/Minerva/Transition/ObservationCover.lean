import Minerva.Transition.ObservationCoding

/-! A deterministic retained symbol can represent several reached cuts. A cut
can in turn be reached with different symbols. Issuer, updater and decoder
inputs are those of the supplied lifecycle. -/

namespace Minerva.Transition.ObservationCover

open ObservationCoding

universe u v w x y z p k

section Covers

variable {Phase : Type p} {State : Type u} {Initial : Type v} {Side : Type w}
  {Query : Type x} {Reply : Type y} {Input : Type z} {Symbol : Type k}
  {model : Lifecycle Phase State Initial Side Query Reply Input}
  {machine : Machine Phase Initial Side Query Reply Input Symbol}
  {member : Phase × State → Symbol → Prop}

/-- For each supported issuer observation, the returned symbol must cover every
start in its fiber. One update result must cover all supported successors from
its source phase, old symbol and supplied input. Query obligations use only
the supported keys of cuts assigned to that symbol. -/
structure ClosedCover (model : Lifecycle Phase State Initial Side Query Reply Input)
    (machine : Machine Phase Initial Side Query Reply Input Symbol)
    (member : Phase × State → Symbol → Prop) : Prop where
  issue : ∀ ⦃initial cut⦄, (initial, cut) ∈ model.starts →
    ∃ symbol, machine.issue initial = some symbol ∧ member cut symbol
  update : ∀ step ∈ model.steps, ∀ ⦃symbol⦄, member step.source symbol →
    ∃ next, machine.update (step.source.1, symbol) step.input = some next ∧ member step.target next
  query : ∀ row ∈ model.queries, ∀ ⦃symbol⦄, member row.state symbol →
    machine.query (row.state.1, symbol) row.side row.query = some row.reply

/-- Every supported prefix issues and updates successfully and answers each
supported query at its final cut. Updates are required even without queries.
With no supported starts, the condition holds even for an empty symbol type. -/
def PathCorrect (model : Lifecycle Phase State Initial Side Query Reply Input)
    (machine : Machine Phase Initial Side Query Reply Input Symbol) : Prop :=
  ∀ ⦃initial source log finish⦄, (initial, source) ∈ model.starts → model.Path source log finish →
    ∃ symbol, machine.run initial log = some symbol ∧
      ∀ row ∈ model.queries, row.state = finish →
        machine.query (finish.1, symbol) row.side row.query = some row.reply

def Reachable (model : Lifecycle Phase State Initial Side Query Reply Input) (cut : Phase × State) :
    Prop :=
  ∃ initial source log, (initial, source) ∈ model.starts ∧ model.Path source log cut

def ReachedWith (model : Lifecycle Phase State Initial Side Query Reply Input)
    (machine : Machine Phase Initial Side Query Reply Input Symbol) (cut : Phase × State)
    (symbol : Symbol) : Prop :=
  ∃ initial source log, (initial, source) ∈ model.starts ∧ model.Path source log cut ∧
    machine.run initial log = some symbol

theorem PathCorrect.reachable_iff (correct : PathCorrect model machine) (cut : Phase × State) :
    Reachable model cut ↔ ∃ symbol, ReachedWith model machine cut symbol := by
  constructor
  · rintro ⟨initial, source, log, start, path⟩
    obtain ⟨symbol, run, _⟩ := correct start path
    exact ⟨symbol, initial, source, log, start, path, run⟩
  · rintro ⟨_, initial, source, log, start, path, _⟩
    exact ⟨initial, source, log, start, path⟩

theorem ClosedCover.advance {source finish : Phase × State} {log : List (Phase × Input)}
    (cover : ClosedCover model machine member) (path : model.Path source log finish)
    {symbol : Symbol} (assigned : member source symbol) :
    ∃ next, machine.advance symbol log = some next ∧ member finish next := by
  induction path generalizing symbol with
  | nil => exact ⟨symbol, rfl, assigned⟩
  | @cons step log finish present _ ih =>
    obtain ⟨next, move, nextMember⟩ := cover.update step present assigned
    obtain ⟨last, run, lastMember⟩ := ih nextMember
    exact ⟨last, by simpa [Machine.advance, move] using run, lastMember⟩

/-- On a supported path the machine produces a covering symbol and answers
every supported query at the final cut. The path supplies feasibility. -/
theorem ClosedCover.run_answers {initial : Initial} {source finish : Phase × State}
    {log : List (Phase × Input)} (cover : ClosedCover model machine member)
    (start : (initial, source) ∈ model.starts) (path : model.Path source log finish) :
    ∃ symbol, machine.run initial log = some symbol ∧ member finish symbol ∧
      ∀ row ∈ model.queries, row.state = finish →
        machine.query (finish.1, symbol) row.side row.query = some row.reply := by
  obtain ⟨symbol, issue, assigned⟩ := cover.issue start
  obtain ⟨next, run, finalMember⟩ := cover.advance path assigned
  refine ⟨next, by simpa [Machine.run, issue] using run, finalMember, ?_⟩
  intro row present sameCut
  cases sameCut
  exact cover.query row present finalMember

theorem ClosedCover.pathCorrect (cover : ClosedCover model machine member) :
    PathCorrect model machine := by
  intro initial source log finish start path
  obtain ⟨next, run, _, answers⟩ := cover.run_answers start path
  exact ⟨next, run, answers⟩

theorem ClosedCover.covers (cover : ClosedCover model machine member) {cut : Phase × State}
    (reach : Reachable model cut) : ∃ symbol, member cut symbol := by
  obtain ⟨_, _, _, start, path⟩ := reach
  obtain ⟨symbol, _, assigned, _⟩ := cover.run_answers start path
  exact ⟨symbol, assigned⟩

/-- Changes on other operation keys leave the cover certificate valid. -/
theorem ClosedCover.congr {other : Machine Phase Initial Side Query Reply Input Symbol}
    (cover : ClosedCover model machine member)
    (issue : ∀ start ∈ model.starts, other.issue start.1 = machine.issue start.1)
    (update : ∀ step ∈ model.steps, ∀ symbol, member step.source symbol →
      other.update (step.source.1, symbol) step.input = machine.update (step.source.1, symbol) step.input)
    (query : ∀ row ∈ model.queries, ∀ symbol, member row.state symbol →
      other.query (row.state.1, symbol) row.side row.query =
        machine.query (row.state.1, symbol) row.side row.query) :
    ClosedCover model other member := by
  constructor
  · intro initial cut start
    obtain ⟨symbol, result, assigned⟩ := cover.issue start
    exact ⟨symbol, (issue (initial, cut) start).trans result, assigned⟩
  · intro step present symbol assigned
    obtain ⟨next, result, target⟩ := cover.update step present assigned
    exact ⟨next, (update step present symbol assigned).trans result, target⟩
  · intro row present symbol assigned
    exact (query row present symbol assigned).trans (cover.query row present assigned)

private theorem appendPath {source middle target : Phase × State}
    {before after : List (Phase × Input)}
    (firstPath : model.Path source before middle) (lastPath : model.Path middle after target) :
    model.Path source (before ++ after) target := by
  induction firstPath with
  | nil => exact lastPath
  | cons first _ ih => exact .cons first (ih lastPath)

private theorem advanceSnoc (machine : Machine Phase Initial Side Query Reply Input Symbol)
    (symbol : Symbol) (log : List (Phase × Input)) (phase : Phase) (input : Input) :
    machine.advance symbol (log ++ [(phase, input)]) =
      (machine.advance symbol log).bind (fun current => machine.update (phase, current) input) := by
  induction log generalizing symbol with
  | nil => cases h : machine.update (phase, symbol) input <;> simp [Machine.advance, h]
  | cons entry tail ih =>
    rcases entry with ⟨p, a⟩
    simp only [List.cons_append, Machine.advance, Option.bind_assoc]
    congr 1
    funext next
    exact ih next

private theorem runSnoc (machine : Machine Phase Initial Side Query Reply Input Symbol)
    (initial : Initial) (log : List (Phase × Input)) (phase : Phase) (input : Input) :
    machine.run initial (log ++ [(phase, input)]) =
      (machine.run initial log).bind (fun current => machine.update (phase, current) input) := by
  simp only [Machine.run, advanceSnoc, Option.bind_assoc]

/-- Collect the cut-symbol pairs of successful supported prefixes. Each row
from such a cut extends the witnessing path. With a fixed updater key, every
such extension therefore uses the same successor symbol. -/
theorem PathCorrect.closedCover (correct : PathCorrect model machine) :
    ClosedCover model machine (ReachedWith model machine) := by
  constructor
  · intro initial cut start
    obtain ⟨symbol, run, _⟩ := correct start (.nil cut)
    have issued : machine.issue initial = some symbol := by
      cases h : machine.issue initial <;> simp_all [Machine.run, Machine.advance]
    exact ⟨symbol, issued, initial, cut, [], start, .nil cut, run⟩
  · intro step present symbol reached
    obtain ⟨initial, source, log, start, path, run⟩ := reached
    have extended := appendPath path (.cons present (.nil step.target))
    obtain ⟨next, continuation, _⟩ := correct start extended
    have updated : machine.update (step.source.1, symbol) step.input = some next := by
      simpa [runSnoc, run] using continuation
    exact ⟨next, updated, initial, source, _, start, extended, continuation⟩
  · intro row present symbol reached
    obtain ⟨_, _, _, start, path, run⟩ := reached
    obtain ⟨next, sameRun, answers⟩ := correct start path
    cases Option.some.inj (sameRun.symm.trans run)
    exact answers row present rfl

/-- Exact for the supplied arena and machine, with no constraints on unused
symbols. Requiring every declared cut to occur is a separate reachability
condition. A source interpretation must justify the supported path relation. -/
theorem pathCorrect_iff_closedCover :
    PathCorrect model machine ↔ ∃ relation, ClosedCover model machine relation :=
  ⟨fun correct => ⟨_, correct.closedCover⟩, fun ⟨_, cover⟩ => cover.pathCorrect⟩

/-- The graph of a state assignment gives exactly the existing fixed-code
obligations, even on supplied rows that never occur on a supported path. -/
theorem fixed_iff_closedCover (encode : Phase × State → Symbol) :
    model.Correct encode machine ↔ ClosedCover model machine (fun cut symbol => symbol = encode cut) := by
  constructor
  · intro correct
    constructor
    · intro initial cut start
      exact ⟨encode cut, correct.initial (List.mem_map.mpr ⟨(initial, cut), start, rfl⟩), rfl⟩
    · intro step present symbol assigned
      subst symbol
      exact ⟨encode step.target, correct.steps step present, rfl⟩
    · intro row present symbol assigned
      subst symbol
      exact correct.queries row present
  · intro cover
    constructor
    · intro initial symbol listed
      obtain ⟨⟨observed, cut⟩, start, same⟩ := List.mem_map.mp listed
      cases same
      obtain ⟨result, issue, assigned⟩ := cover.issue start
      simpa only [assigned] using issue
    · intro row present
      exact cover.query row present rfl
    · intro step present
      obtain ⟨result, update, assigned⟩ := cover.update step present rfl
      simpa only [Lifecycle.phased, assigned] using update

/-- If each listed step source and query cut is reachable, being correct on
paths with one fixed symbol for each reached cut is equivalent to the
existing fixed-code correctness condition on the listed supports. -/
theorem fixedHistory_iff_correct (encode : Phase × State → Symbol)
    (stepsReached : ∀ step ∈ model.steps, Reachable model step.source)
    (queriesReached : ∀ row ∈ model.queries, Reachable model row.state) :
    (PathCorrect model machine ∧
      ∀ ⦃cut symbol⦄, ReachedWith model machine cut symbol → symbol = encode cut) ↔
      model.Correct encode machine := by
  constructor
  · rintro ⟨correct, stable⟩
    have cover := correct.closedCover
    apply (fixed_iff_closedCover encode).mpr
    constructor
    · intro initial cut start
      obtain ⟨symbol, issued, reached⟩ := cover.issue start
      exact ⟨symbol, issued, stable reached⟩
    · intro step present symbol assigned
      obtain ⟨used, reached⟩ := (correct.reachable_iff step.source).mp (stepsReached step present)
      have same : used = symbol := (stable reached).trans assigned.symm
      subst used
      obtain ⟨next, updated, target⟩ := cover.update step present reached
      exact ⟨next, updated, stable target⟩
    · intro row present symbol assigned
      obtain ⟨used, reached⟩ := (correct.reachable_iff row.state).mp (queriesReached row present)
      have same : used = symbol := (stable reached).trans assigned.symm
      subst used
      exact cover.query row present reached
  · intro fixed
    refine ⟨((fixed_iff_closedCover encode).mp fixed).pathCorrect, ?_⟩
    intro cut symbol reached
    obtain ⟨_, _, _, start, path, run⟩ := reached
    exact Option.some.inj (run.symm.trans (fixed.run start path))

private def candidateCuts (model : Lifecycle Phase State Initial Side Query Reply Input) :
    List (Phase × State) :=
  model.starts.map Prod.snd ++ model.steps.map (·.target)

private theorem finish_mem_candidateCuts {source finish : Phase × State}
    {log : List (Phase × Input)} (path : model.Path source log finish) :
    source ∈ candidateCuts model → finish ∈ candidateCuts model := by
  induction path with
  | nil => exact id
  | @cons step _ _ present _ ih =>
    intro _
    exact ih (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨step, present, rfl⟩)))

private theorem reachable_mem_candidateCuts {cut : Phase × State} (reach : Reachable model cut) :
    cut ∈ candidateCuts model := by
  obtain ⟨initial, source, _, start, path⟩ := reach
  exact finish_mem_candidateCuts path
    (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨(initial, source), start, rfl⟩)))

end Covers

/-- Explicit cut memberships and chosen issuer and updater rows. Query rows
are derived by collecting the supported replies of the listed members. -/
structure Certificate (Phase : Type p) (State : Type u) (Initial : Type v) (Input : Type z)
    (Symbol : Type k) where
  members : List ((Phase × State) × Symbol)
  issues : List (Initial × Symbol)
  updates : List (((Phase × Symbol) × Input) × Symbol)

namespace Certificate

variable {Phase : Type p} {State : Type u} {Initial : Type v} {Side : Type w}
  {Query : Type x} {Reply : Type y} {Input : Type z} {Symbol : Type k}
  {model : Lifecycle Phase State Initial Side Query Reply Input}

variable (certificate : Certificate Phase State Initial Input Symbol)

def Member (cut : Phase × State) (symbol : Symbol) : Prop :=
  (cut, symbol) ∈ certificate.members

variable [DecidableEq Phase] [DecidableEq State] [DecidableEq Initial] [DecidableEq Side]
  [DecidableEq Query] [DecidableEq Input] [DecidableEq Symbol]

private def queryRows (model : Lifecycle Phase State Initial Side Query Reply Input) :
    List (((Phase × Symbol) × Side × Query) × Reply) :=
  certificate.members.flatMap fun (cut, symbol) =>
    (model.queries.filter fun row => decide (row.state = cut)).map fun row =>
      (((cut.1, symbol), row.side, row.query), row.reply)

/-- Derive the decoder table once when constructing the machine. Each lookup
returns the value in the first row matching its supplied key. -/
def machine (model : Lifecycle Phase State Initial Side Query Reply Input) :
    Machine Phase Initial Side Query Reply Input Symbol :=
  let table := certificate.queryRows model
  { issue := lookup certificate.issues
    update := fun key input => lookup certificate.updates (key, input)
    query := fun key side query => lookup table (key, side, query) }

private def accepts (cut : Phase × State) (result : Option Symbol) : Bool :=
  match result with
  | none => false
  | some symbol => decide ((cut, symbol) ∈ certificate.members)

omit [DecidableEq Initial] [DecidableEq Input] in
private theorem accepts_iff {cut : Phase × State} {result : Option Symbol} :
    certificate.accepts cut result = true ↔
      ∃ symbol, result = some symbol ∧ certificate.Member cut symbol := by
  cases result <;> simp [accepts, Member]

variable [DecidableEq Reply]

/-- Check every supported start, successor of every listed source membership,
and query on every listed membership. Unused symbols and entries with no
supported key need no checks. -/
def check (model : Lifecycle Phase State Initial Side Query Reply Input) : Bool :=
  let machine := certificate.machine model
  (model.starts.all fun (initial, cut) => certificate.accepts cut (machine.issue initial)) &&
  (model.steps.all fun step =>
    (certificate.members.filter fun entry => decide (entry.1 = step.source)).all fun entry =>
      certificate.accepts step.target (machine.update (step.source.1, entry.2) step.input)) &&
  (model.queries.all fun row =>
    (certificate.members.filter fun entry => decide (entry.1 = row.state)).all fun entry =>
      decide (machine.query (row.state.1, entry.2) row.side row.query = some row.reply))

theorem check_iff_closedCover :
    certificate.check model = true ↔ ClosedCover model (certificate.machine model) certificate.Member := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_filter, decide_eq_true_eq, accepts_iff]
  constructor
  · rintro ⟨⟨issues, updates⟩, queries⟩
    exact ⟨fun {initial cut} start => issues (initial, cut) start,
      fun step present {symbol} assigned => updates step present (step.source, symbol) ⟨assigned, rfl⟩,
      fun row present {symbol} assigned => queries row present (row.state, symbol) ⟨assigned, rfl⟩⟩
  · intro cover
    refine ⟨⟨fun (initial, cut) start => cover.issue start, ?_⟩, ?_⟩
    · rintro step present ⟨cut, symbol⟩ ⟨listed, same⟩
      change cut = step.source at same
      subst cut
      exact cover.update step present listed
    · rintro row present ⟨cut, symbol⟩ ⟨listed, same⟩
      change cut = row.state at same
      subst cut
      exact cover.query row present listed

theorem check_sound (accepted : certificate.check model = true) :
    PathCorrect model (certificate.machine model) :=
  ((certificate.check_iff_closedCover (model := model)).mp accepted).pathCorrect

private def tabulate {Key : Type u} {Value : Type v}
    (keys : List Key) (read : Key → Option Value) : List (Key × Value) :=
  keys.filterMap fun key => (read key).map fun value => (key, value)

private theorem mem_tabulate {Key : Type u} {Value : Type v} {keys : List Key}
    {read : Key → Option Value} {key : Key} {value : Value}
    (listed : key ∈ keys) (result : read key = some value) : (key, value) ∈ tabulate keys read :=
  List.mem_filterMap.mpr ⟨key, listed, by simp [result]⟩

private theorem fits_tabulate {Key : Type u} {Value : Type v}
    (keys : List Key) (read : Key → Option Value) : Fits (tabulate keys read) read := by
  intro key value listed
  obtain ⟨source, _, result⟩ := List.mem_filterMap.mp listed
  cases actual : read source with
  | none => simp [actual] at result
  | some out =>
    simp only [actual, Option.map_some, Option.some.injEq] at result
    cases result
    exact actual

/-- A supplied list containing every attained symbol gives a finite accepted
certificate whose membership is the exact reached relation. The proof uses
classical filtering of a finite carrier. The certificate checker itself is
executable. -/
theorem exists_of_pathCorrect {machine : Machine Phase Initial Side Query Reply Input Symbol}
    (correct : PathCorrect model machine) (alphabet : List Symbol)
    (enumerates : ∀ ⦃cut symbol⦄, ReachedWith model machine cut symbol → symbol ∈ alphabet) :
    ∃ certificate : Certificate Phase State Initial Input Symbol,
      certificate.check model = true ∧
        ∀ cut symbol, certificate.Member cut symbol ↔ ReachedWith model machine cut symbol := by
  classical
  let carrier := (candidateCuts model).flatMap fun cut => alphabet.map fun symbol => (cut, symbol)
  let issueKeys := model.starts.map Prod.fst
  let updateKeys := model.steps.flatMap fun step =>
    alphabet.map fun symbol => ((step.source.1, symbol), step.input)
  let originalUpdate := fun (key, input) => machine.update key input
  let checked : Certificate Phase State Initial Input Symbol :=
    ⟨carrier.filter (fun (cut, symbol) => decide (ReachedWith model machine cut symbol)),
      tabulate issueKeys machine.issue, tabulate updateKeys originalUpdate⟩
  have membership (cut : Phase × State) (symbol : Symbol) :
      checked.Member cut symbol ↔ ReachedWith model machine cut symbol := by
    change (cut, symbol) ∈ carrier.filter (fun (s, m) => decide (ReachedWith model machine s m)) ↔ _
    simp only [List.mem_filter, decide_eq_true_eq]
    refine ⟨And.right, fun reached => ⟨?_, reached⟩⟩
    have attained := enumerates reached
    obtain ⟨initial, source, log, start, path, _⟩ := reached
    have listed := reachable_mem_candidateCuts (⟨initial, source, log, start, path⟩ : Reachable model cut)
    exact List.mem_flatMap.mpr ⟨cut, listed, List.mem_map.mpr ⟨symbol, attained, rfl⟩⟩
  have cover : ClosedCover model machine checked.Member := by
    have equal : checked.Member = ReachedWith model machine :=
      funext fun cut => funext fun symbol => propext (membership cut symbol)
    rw [equal]
    exact correct.closedCover
  have queryFits : Fits (checked.queryRows model)
      (fun (key, side, query) => machine.query key side query) := by
    intro key reply listed
    obtain ⟨⟨cut, symbol⟩, assigned, inBlock⟩ := List.mem_flatMap.mp listed
    obtain ⟨row, supported, equal⟩ := List.mem_map.mp inBlock
    obtain ⟨present, same⟩ := List.mem_filter.mp supported
    have sameCut := of_decide_eq_true same
    subst cut
    cases equal
    exact cover.query row present assigned
  refine ⟨checked, (checked.check_iff_closedCover (model := model)).mpr (cover.congr ?_ ?_ ?_), membership⟩
  · intro start present
    obtain ⟨symbol, issued, _⟩ := cover.issue (show (start.1, start.2) ∈ model.starts from present)
    have keyListed : start.1 ∈ issueKeys := List.mem_map.mpr ⟨start, present, rfl⟩
    rw [issued]
    exact lookup_correct ((fits_tabulate issueKeys machine.issue).functional) (mem_tabulate keyListed issued)
  · intro step present symbol assigned
    obtain ⟨next, updated, _⟩ := cover.update step present assigned
    have listed := enumerates ((membership step.source symbol).mp assigned)
    have keyListed : ((step.source.1, symbol), step.input) ∈ updateKeys :=
      List.mem_flatMap.mpr ⟨step, present, List.mem_map.mpr ⟨symbol, listed, rfl⟩⟩
    rw [updated]
    exact lookup_correct ((fits_tabulate updateKeys originalUpdate).functional)
      (mem_tabulate keyListed updated)
  · intro row present symbol assigned
    rw [cover.query row present assigned]
    exact lookup_correct queryFits.functional
      (List.mem_flatMap.mpr ⟨(row.state, symbol), assigned,
        List.mem_map.mpr ⟨row, List.mem_filter.mpr ⟨present, by simp⟩, rfl⟩⟩)

/-- Existence of an accepted finite certificate is exact at any enumerated
symbol alphabet. This result does not decide which alphabet is smallest. -/
theorem exists_iff_pathCorrect (alphabet : List Symbol) (enumerates : ∀ symbol, symbol ∈ alphabet) :
    (∃ certificate : Certificate Phase State Initial Input Symbol, certificate.check model = true) ↔
      ∃ machine : Machine Phase Initial Side Query Reply Input Symbol, PathCorrect model machine := by
  constructor
  · rintro ⟨certificate, accepted⟩
    exact ⟨_, certificate.check_sound accepted⟩
  · rintro ⟨machine, correct⟩
    obtain ⟨certificate, accepted, _⟩ := exists_of_pathCorrect correct alphabet (fun {_ symbol} _ => enumerates symbol)
    exact ⟨certificate, accepted⟩

end Certificate

end Minerva.Transition.ObservationCover

/-- info: 'Minerva.Transition.ObservationCover.PathCorrect.reachable_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationCover.PathCorrect.reachable_iff

/-- info: 'Minerva.Transition.ObservationCover.ClosedCover.advance' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationCover.ClosedCover.advance

/-- info: 'Minerva.Transition.ObservationCover.ClosedCover.run_answers' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationCover.ClosedCover.run_answers

/-- info: 'Minerva.Transition.ObservationCover.ClosedCover.pathCorrect' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationCover.ClosedCover.pathCorrect

/-- info: 'Minerva.Transition.ObservationCover.ClosedCover.covers' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationCover.ClosedCover.covers

/-- info: 'Minerva.Transition.ObservationCover.ClosedCover.congr' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationCover.ClosedCover.congr

/-- info: 'Minerva.Transition.ObservationCover.PathCorrect.closedCover' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationCover.PathCorrect.closedCover

/-- info: 'Minerva.Transition.ObservationCover.pathCorrect_iff_closedCover' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationCover.pathCorrect_iff_closedCover

/-- info: 'Minerva.Transition.ObservationCover.fixed_iff_closedCover' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationCover.fixed_iff_closedCover

/-- info: 'Minerva.Transition.ObservationCover.fixedHistory_iff_correct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationCover.fixedHistory_iff_correct

/-- info: 'Minerva.Transition.ObservationCover.Certificate.check_iff_closedCover' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationCover.Certificate.check_iff_closedCover

/-- info: 'Minerva.Transition.ObservationCover.Certificate.check_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationCover.Certificate.check_sound

/-- info: 'Minerva.Transition.ObservationCover.Certificate.exists_of_pathCorrect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationCover.Certificate.exists_of_pathCorrect

/-- info: 'Minerva.Transition.ObservationCover.Certificate.exists_iff_pathCorrect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ObservationCover.Certificate.exists_iff_pathCorrect
