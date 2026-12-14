import Minerva.Transition.FixedCapCoverDepth
import Minerva.Transition.PricedLapInterpretation

set_option autoImplicit false

/-! # Local certificates for complete one-cycle query coverage

Check suffixes against every declared typed edge. Extending a suffix either
stays in the family or emits one complete lap before another suffix.
Induction gives coverage of every finite route, even through unused replies.
-/

namespace Minerva.Transition.SingleCycleQueryCoverage

open TypedExitTesting (Interface Client)
open PairedRowSpend (Pricing History Maxima)
open PairedRowBudget (Table)
open FixedCapHistory FixedCapCover
open FixedCapCoverDepth (Route split_query)
open PricedWordSummary (Keys Probe Replay Snapshot)
open PricedLapInterpretation (checkRootShift checkTailThrough)

universe i
variable {I : Interface.{i}} {p : Pricing I} {b : Nat}
variable {start u v w : I.View}

def append : {u v : I.View} → Route I u v → Route I v w → Route I u w
  | _, _, .nil, tail => tail
  | _, _, .cons a r initialRoute, tail => .cons a r (append initialRoute tail)

private theorem append_nil (word : Route I u v) : append word .nil = word := by
  induction word with
  | nil => rfl
  | cons a r tail ih => exact congrArg (Route.cons a r) ih

private theorem append_assoc {z : I.View} (first : Route I u v) (middle : Route I v w)
    (last : Route I w z) : append (append first middle) last = append first (append middle last) := by
  induction first with
  | nil => rfl
  | cons a r tail ih => exact congrArg (Route.cons a r) (ih middle)

private theorem length_append (first : Route I u v) (last : Route I v w) :
    (append first last).length = first.length + last.length := by
  induction first with
  | nil => simp [append, Route.length]
  | cons a r tail ih => simp only [append, Route.length, ih last, Nat.succ_add]

private theorem prepend_append (first : Route I u v) (last : Route I v w) (q : Query I w) :
    (append first last).prepend q = first.prepend (last.prepend q) := by
  induction first with
  | nil => rfl
  | cons a r tail ih => simp only [append, Route.prepend, ih last]

def laps (cycle : Route I start start) : Nat → Route I start start
  | 0 => .nil
  | n+1 => append (laps cycle n) cycle

private theorem append_laps (cycle : Route I start start) (n : Nat) :
    append cycle (laps cycle n) = append (laps cycle n) cycle := by
  induction n with
  | zero => simp only [laps, append_nil, append]
  | succ n ih => rw [laps, ← append_assoc, ih]

theorem length_laps (cycle : Route I start start) (n : Nat) :
    (laps cycle n).length = n * cycle.length := by
  induction n with
  | zero => simp [laps, Route.length]
  | succ n ih => simp only [laps, length_append, ih, Nat.succ_mul]

structure Family (I : Interface.{i}) (start : I.View) where
  count : Nat
  view : Fin count → I.View
  suffix : (entry : Fin count) → Route I start (view entry)

def Family.Contains (family : Family I start) {v : I.View} (word : Route I start v) : Prop :=
  ∃ (entry : Fin family.count) (same : family.view entry = v),
    (same ▸ family.suffix entry) = word

/-- The check may use any finite covering family. Its words need not be
shortest or have unique decompositions, and a lap must consume a command. -/
structure Coverage (cycle : Route I start start) (family : Family I start) : Prop where
  positive : 0 < cycle.length
  empty : family.Contains .nil
  extend : ∀ {v} {initialRoute : Route I start v}, family.Contains initialRoute →
    ∀ (a : I.Command v) (r : I.Response a),
      family.Contains (append initialRoute (.cons a r .nil)) ∨
        ∃ suffix : Route I start (I.next r), family.Contains suffix ∧
          append initialRoute (.cons a r .nil) = append cycle suffix

def HasForm (cycle : Route I start start) (family : Family I start) (word : Route I start v) : Prop :=
  ∃ (n : Nat) (suffix : Route I start v), family.Contains suffix ∧ word = append (laps cycle n) suffix

variable {cycle : Route I start start} {family : Family I start}

private theorem Coverage.extendForm (checked : Coverage cycle family) {initialRoute : Route I start v}
    (formed : HasForm cycle family initialRoute) (a : I.Command v) (r : I.Response a) :
    HasForm cycle family (append initialRoute (.cons a r .nil)) := by
  obtain ⟨n, word, member, rfl⟩ := formed
  rw [append_assoc]
  obtain next | ⟨suffix, listed, wrapped⟩ := checked.extend member a r
  · exact ⟨n, _, next, rfl⟩
  · exact ⟨n + 1, suffix, listed, by rw [wrapped, laps, append_assoc]⟩

private theorem Coverage.appendForm (checked : Coverage cycle family) {initialRoute : Route I start v}
    (formed : HasForm cycle family initialRoute) (tail : Route I v w) :
    HasForm cycle family (append initialRoute tail) := by
  induction tail with
  | nil => simpa only [append_nil] using formed
  | cons a r rest ih =>
    have next := checked.extendForm formed a r
    simpa only [append_assoc, append] using ih next

theorem Coverage.allRoutes (checked : Coverage cycle family) (word : Route I start v) :
    HasForm cycle family word := by
  exact checked.appendForm (initialRoute := .nil) ⟨0, .nil, checked.empty, rfl⟩ word

/-- A lower certificate checks the same lap count at both original roots.
Each local probe supplies its own command depth. -/
def Agreement (cycle : Route I start start) (family : Family I start)
    (p : Pricing I) (cap horizon : Nat) (left right : Residual I start) : Prop :=
  ∀ (entry : Fin family.count) (n : Nat) (probe : Query I (family.view entry)), Local probe →
    n * cycle.length + (family.suffix entry).length + probe.depth ≤ horizon →
      (((append (laps cycle n) (family.suffix entry)).prepend probe).Holds p cap left ↔
        ((append (laps cycle n) (family.suffix entry)).prepend probe).Holds p cap right)

theorem Coverage.clients (checked : Coverage cycle family)
    {left right : Residual I start} {horizon d : Nat}
    (agreement : Agreement cycle family p b horizon left right)
    (client : Client I d start) (bound : d ≤ horizon) : ClientAgree p b left right client := by
  apply client_of_bounded_queries
  intro query atDepth
  obtain ⟨target, word, probe, localProbe, rfl⟩ := split_query query
  obtain ⟨n, suffix, ⟨entry, same, hit⟩, rfl⟩ := checked.allRoutes word
  subst target
  subst suffix
  refine agreement entry n probe localProbe ?_
  simpa only [Route.depth_prepend, length_append, length_laps] using atDepth.trans bound

def Family.phases (family : Family I start) (cycle : Route I start start) (positive : 0 < cycle.length) :
    ReplayAffineLowerBound.Phases I start where
  Index := Σ entry : Fin family.count, {q : Query I (family.view entry) // Local q}
  suffix entry := (family.suffix entry.1).prepend entry.2.1
  wrap := cycle.prepend
  length := cycle.length
  positive := positive
  depth_wrap := cycle.depth_prepend

private theorem phases_word (positive : 0 < cycle.length) (entry : (family.phases cycle positive).Index) (n : Nat) :
    (family.phases cycle positive).word entry n =
      (append (laps cycle n) (family.suffix entry.1)).prepend entry.2.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ReplayAffineLowerBound.Phases.word, ih, laps, ← append_laps, append_assoc, prepend_append cycle]
    rfl

/-- Declared-edge closure discharges the coverage premise of the affine lower theorem. -/
theorem Coverage.phasesCover (checked : Coverage cycle family) :
    (family.phases cycle checked.positive).Covers := by
  intro q
  obtain ⟨target, route, probe, localProbe, rfl⟩ := split_query q
  obtain ⟨n, suffix, ⟨entry, same, hit⟩, rfl⟩ := checked.allRoutes route
  subst target
  subst suffix
  let index : (family.phases cycle checked.positive).Index := ⟨entry, probe, localProbe⟩
  exact ⟨index, n, (phases_word checked.positive index n).symm⟩

def asWord : {u v : I.View} → Route I u v → PricedWordSummary.Word I u v
  | _, _, .nil => .nil
  | _, _, .cons a r rest => .append (.edge a r) (asWord rest)

private theorem asWord_query (route : Route I u v) (probe : Query I v) :
    (asWord route).query probe = route.prepend probe := by
  induction route with
  | nil => rfl
  | cons a r rest ih => exact congrArg (Query.follow a r) (ih probe)

private def asProbe : {v : I.View} → (q : Query I v) → Local q → PricedWordSummary.Probe I v
  | _, .live, _ => .live
  | _, .seen z, _ => .seen z
  | _, .within, _ => .within
  | _, .sourceAt a z, _ => .sourceAt a z
  | _, .withinAfter a, _ => .withinAfter a
  | _, .follow .., impossible => impossible.elim

private theorem asProbe_query (probe : Query I v) (localProbe : Local probe) :
    (asProbe probe localProbe).query = probe := by
  cases probe <;> first | rfl | exact localProbe.elim

def Family.tail (family : Family I start) (cycle : Route I start start) (positive : 0 < cycle.length)
    (entry : (family.phases cycle positive).Index) : PricedLapInterpretation.Tail I start where
  endpoint := family.view entry.1
  word := asWord (family.suffix entry.1)
  probe := asProbe entry.2.1 entry.2.2

private theorem tail_query (positive : 0 < cycle.length) (entry : (family.phases cycle positive).Index) :
    (family.phases cycle positive).suffix entry = (family.tail cycle positive entry).query := by
  change (family.suffix entry.1).prepend entry.2.1 =
    (asWord (family.suffix entry.1)).query (asProbe entry.2.1 entry.2.2).query
  rw [asProbe_query, asWord_query]

/-- Interpret every covered suffix and complete lap from its actual priced rows. -/
def Coverage.interpretation [PricedWordSummary.Keys I] (checked : Coverage cycle family)
    (T : Table p) (cap : Nat) :
    ReplayAffineLowerBound.Interpretation (family.phases cycle checked.positive)
      (PricedLapInterpretation.wordLap T (asWord cycle)).toLap p cap :=
  PricedLapInterpretation.interpretation T (family.phases cycle checked.positive) (asWord cycle)
    (family.tail cycle checked.positive) (fun q => (asWord_query cycle q).symm)
    (tail_query checked.positive) cap

section Minimum

variable [Keys I]

local instance replyEquality : {v : I.View} → (a : I.Command v) → DecidableEq (I.Response a) :=
  fun {_} a => Keys.response a

theorem Coverage.minimum_client (checked : Coverage cycle family) (T : Table p)
    {left right : I.State start → Option Nat} {H G : History I start}
    (hH : Maxima H left) (hG : Maxima G right) (cap rateL rateR : Nat)
    (replay : Replay I start v) (probe : Probe I v)
    (upper : replay.checkSeparation T left right cap probe = true)
    (shifts : 0 < replay.length + probe.query.depth →
      checkRootShift T (asWord cycle) left rateL = true ∧ checkRootShift T (asWord cycle) right rateR = true)
    (lower : 0 < replay.length + probe.query.depth →
      ∀ j : (family.phases cycle checked.positive).Index,
        ((family.phases cycle checked.positive).suffix j).depth ≤ replay.length + probe.query.depth - 1 →
        checkTailThrough T (asWord cycle) (family.tail cycle checked.positive j)
          (Snapshot.root T left) (Snapshot.root T right) cap rateL rateR
          ((replay.length + probe.query.depth - 1 -
            ((family.phases cycle checked.positive).suffix j).depth) / cycle.length) = true) :
    (¬ ClientAgree p cap (root H) (root G) ((replay.expand.query probe.query).spine.toClient false)) ∧
      ∀ d (client : Client I d start), ¬ ClientAgree p cap (root H) (root G) client →
        replay.length + probe.query.depth ≤ d :=
  PricedLapInterpretation.minimum_client T (family.phases cycle checked.positive) checked.phasesCover (asWord cycle)
    (family.tail cycle checked.positive) (fun q => (asWord_query cycle q).symm) (tail_query checked.positive)
    hH hG cap rateL rateR replay probe upper shifts lower

end Minimum

namespace Examples

private def model (Action : Type) : Interface where
  View := Unit
  State _ := Unit
  Command _ := Action
  Response _ := Unit
  next _ := ()
  Terminal := Empty
  row _ _ o := o = .inl ⟨(), ()⟩
  total _ _ := ⟨.inl ⟨(), ()⟩, rfl⟩

private def singleton (Action : Type) : Family (model Action) () where
  count := 1
  view _ := ()
  suffix _ := .nil

private theorem empty_mem (Action : Type) : (singleton Action).Contains .nil :=
  ⟨⟨0, Nat.zero_lt_succ 0⟩, rfl, rfl⟩

private theorem only_empty {Action : Type} {path : Route (model Action) () ()}
    (listed : (singleton Action).Contains path) : path = .nil := by
  obtain ⟨entry, same, hit⟩ := listed
  exact hit.symm

private def oneLap {Action : Type} (a : Action) : Route (model Action) () () :=
  .cons a () .nil

theorem one_loop_covered : Coverage (oneLap ()) (singleton Unit) where
  positive := by decide
  empty := empty_mem Unit
  extend := by
    intro v initialRoute listed a r
    cases v
    obtain rfl := only_empty listed
    cases a
    cases r
    exact Or.inr ⟨.nil, empty_mem Unit, rfl⟩

/-- Two labels can share both the public target and the actual rows. A cover
that lists only one of those edges cannot justify syntactic coverage. -/
theorem omitted_parallel_label : ¬ Coverage (oneLap false) (singleton Bool) := by
  intro checked
  rcases checked.extend checked.empty true () with listed | ⟨suffix, listed, same⟩
  · have impossible := only_empty listed
    cases impossible
  · obtain rfl := only_empty listed
    cases same

private def unitPrice : Pricing (model Unit) := PairedRowSpend.uniform fun _ => 1

private def unitTable : Table unitPrice where
  views := [()]
  states _ := [()]
  commands _ := [()]
  responses _ := [()]
  allViews v := by cases v; simp
  allStates s := by cases s; simp
  allCommands a := by cases a; simp
  allResponses r := by cases r; simp
  rows _ _ := [(.inl ⟨(), ()⟩, 1)]
  exactRow _ _ o k := by
    change (o, k) ∈ [((.inl ⟨(), ()⟩ : (Σ _ : Unit, Unit) ⊕ Empty), 1)] ↔
      o = .inl ⟨(), ()⟩ ∧ k = 1
    constructor
    · intro found
      have pair := List.mem_singleton.mp found
      exact ⟨congrArg Prod.fst pair, congrArg Prod.snd pair⟩
    · rintro ⟨rfl, rfl⟩
      exact List.mem_singleton.mpr rfl

private instance : Keys (model Unit) where
  state _ := inferInstanceAs (DecidableEq Unit)
  stateHash _ := inferInstanceAs (Hashable Unit)
  response _ := inferInstanceAs (DecidableEq Unit)
  terminal := inferInstanceAs (DecidableEq Empty)
  terminalHash := ⟨Empty.elim⟩

private def prefixAt (paid : Nat) : History (model Unit) () := fun _ k => k = paid

private def peakAt (paid : Nat) : (model Unit).State () → Option Nat := fun _ => some paid

private theorem peakAt_exact (paid : Nat) : Maxima (prefixAt paid) (peakAt paid) :=
  ⟨fun _ _ h => (Option.some.inj h).symm, fun _ _ hit => ⟨paid, rfl, Nat.le_of_eq hit⟩⟩

private def loopReplay (count : Nat) : Replay (model Unit) () () := .power (.edge () ()) count

private def capProbe : Probe (model Unit) () := .within

private def probes : List (Probe (model Unit) ()) := [.live, .within, .withinAfter ()]

private theorem probe_mem (probe : Probe (model Unit) ()) : probe ∈ probes := by
  cases probe with
  | live | within => simp [probes]
  | seen reason => exact nomatch reason
  | sourceAt _ reason => exact nomatch reason
  | withinAfter a => cases a; simp [probes]

private def earlier (cap : Nat) (probe : Probe (model Unit) ()) : Bool :=
  checkTailThrough unitTable (asWord (oneLap ())) ⟨(), .nil, probe⟩
    (Snapshot.root unitTable (peakAt 0)) (Snapshot.root unitTable (peakAt 1)) cap 1 1
    ((cap - 1 - probe.query.depth) / 1)

private def checkLoopMinimum (cap : Nat) : Bool :=
  (loopReplay cap).checkSeparation unitTable (peakAt 0) (peakAt 1) cap capProbe &&
    probes.all (earlier cap)


private def atSpend {v : (model Unit).View} (paid : Nat) (prior : Prop) :
    Residual (model Unit) v := ⟨fun _ k => k = paid, fun _ => False, prior⟩

private theorem within_step {v : (model Unit).View} (paid cap : Nat) (prior : Prop)
    (a : (model Unit).Command v) :
    WithinAfter unitPrice cap (atSpend paid prior) a ↔ prior ∧ paid + 1 ≤ cap := by
  rw [withinAfter_iff_rows]
  refine and_congr_right fun _ => ⟨fun h => h () paid rfl (.inl ⟨(), ()⟩) 1 ⟨rfl, rfl⟩, ?_⟩
  rintro bound _ _ rfl _ _ ⟨_, rfl⟩
  exact bound

private theorem step_spend {v : (model Unit).View} (paid cap : Nat) (prior : Prop)
    (a : (model Unit).Command v) (r : (model Unit).Response a) :
    step unitPrice cap (atSpend paid prior) a r = atSpend (paid + 1) (prior ∧ paid + 1 ≤ cap) := by
  cases a
  cases r
  simp only [step, atSpend, Residual.mk.injEq]
  refine ⟨?_, funext (fun z => nomatch z), propext (within_step paid cap prior ())⟩
  funext t k
  apply propext
  constructor
  · rintro ⟨s, n, fee, rfl, ⟨_, rfl⟩, rfl⟩
    rfl
  · rintro rfl
    cases t
    exact ⟨(), paid, 1, rfl, ⟨rfl, rfl⟩, rfl⟩

/-- The only cost channel charges exactly once per command. A live query
continues to hold even when the current exposure exceeds the cap. -/
private theorem query_spend {v : (model Unit).View} (q : Query (model Unit) v) (paid cap : Nat)
    (prior : Prop) : q.Holds unitPrice cap (atSpend paid prior) ↔
      (q.channel = .cap → prior ∧ paid + q.depth ≤ cap) := by
  induction q generalizing paid prior with
  | live => simp [Query.Holds, Live, atSpend, Query.channel]; exact ⟨()⟩
  | seen z => exact nomatch z
  | sourceAt _ z => exact nomatch z
  | within =>
    simp only [Query.Holds, Within, atSpend, Query.channel, Query.depth, Nat.add_zero, forall_const]
    exact and_congr_right fun _ => ⟨fun h => h () paid rfl, fun le _ _ eq => eq ▸ le⟩
  | withinAfter a => simpa only [Query.Holds, Query.channel, Query.depth, forall_const]
      using within_step paid cap prior a
  | follow a r q ih =>
    rw [Query.Holds, step_spend, ih]
    simp only [Query.channel, Query.depth]
    constructor
    · intro h e
      obtain ⟨⟨pr, _⟩, le⟩ := h e
      exact ⟨pr, by omega⟩
    · intro h e
      obtain ⟨pr, le⟩ := h e
      exact ⟨⟨pr, by omega⟩, by omega⟩

private theorem within_channel {u v : (model Unit).View} (W : PricedWordSummary.Word (model Unit) u v)
    (q : Query (model Unit) v) : (W.query q).channel = q.channel := by
  induction W with
  | nil | edge => rfl
  | append _ _ h g => exact (h _).trans (g q)

private theorem upper_pass (cap : Nat) :
    (loopReplay cap).checkSeparation unitTable (peakAt 0) (peakAt 1) cap capProbe = true := by
  let R := loopReplay cap
  let q := R.expand.query capProbe.query
  have ch : q.channel = .cap := within_channel R.expand capProbe.query
  have depth : q.depth = cap := by
    rw [show q = R.expand.query capProbe.query from rfl, Replay.check_depth]
    simp [R, loopReplay, Replay.length, PricedWordSummary.Word.length, capProbe, Probe.query, Query.depth]
  have holds (paid : Nat) : q.Holds unitPrice cap (root (prefixAt paid)) ↔ paid + cap ≤ cap := by
    change q.Holds unitPrice cap (atSpend paid True) ↔ _
    rw [query_spend, ch, depth]
    simp
  change (R.check unitTable (peakAt 0) cap capProbe && !R.check unitTable (peakAt 1) cap capProbe) = true
  rw [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
  exact ⟨(R.check_correct unitTable (peakAt_exact 0) cap capProbe).2 ((holds 0).2 (by omega)),
    fun h => (by omega : ¬ 1 + cap ≤ cap) ((holds 1).1 ((R.check_correct unitTable (peakAt_exact 1) cap capProbe).1 h))⟩

private theorem lap_return (s t : (model Unit).State ()) :
    ((asWord (oneLap ())).summarize unitTable).returns s t = some 1 := by
  have h := ((asWord (oneLap ())).summarize_correct unitTable).1 s t
  obtain ⟨k, hk, _⟩ := h.2 1 ⟨(), 1, 0, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
  obtain ⟨m, f, g, ⟨_, rfl⟩, ⟨_, rfl⟩, rfl⟩ := h.1 k hk
  exact hk

private theorem lap_advance (paid : Nat) :
    ((asWord (oneLap ())).summarize unitTable).advance unitTable (peakAt paid) = peakAt (paid + 1) := by
  rw [PricedWordSummary.Summary.advance_eq]
  funext t
  simp only [lap_return]
  rfl

private theorem root_shift (paid : Nat) :
    checkRootShift unitTable (asWord (oneLap ())) (peakAt paid) 1 = true := by
  simp only [checkRootShift, lap_advance, List.all_eq_true, decide_eq_true_eq]
  intro t _
  rfl


private abbrev loopPhases := (singleton Unit).phases (oneLap ()) one_loop_covered.positive
private abbrev loopWord := asWord (oneLap ())
private abbrev rootSnap (paid : Nat) := Snapshot.root unitTable (peakAt paid)

private theorem loop_lower (cap : Nat) (j : loopPhases.Index) (positive : 0 < cap)
    (shorter : (loopPhases.suffix j).depth ≤ cap - 1) :
    checkTailThrough unitTable loopWord ((singleton Unit).tail (oneLap ()) one_loop_covered.positive j)
      (rootSnap 0) (rootSnap 1) cap 1 1 ((cap - 1 - (loopPhases.suffix j).depth) / 1) = true := by
  let A := one_loop_covered.interpretation unitTable cap
  let L := (PricedLapInterpretation.wordLap unitTable loopWord).toLap
  let s := fun paid => PricedLapInterpretation.affineState (rootSnap paid)
  have shifted (paid : Nat) : ReplayAffineLowerBound.RootShift L (s paid) 1 :=
    (PricedLapInterpretation.checkRootShift_exact unitTable loopWord (rootSnap paid) 1).1 (root_shift paid)
  apply (PricedLapInterpretation.checkTailThrough_exact _ _ _ _ _ _ _ _ _ (shifted 0) (shifted 1)).2
  apply (ReplayAffineLowerBound.checkThrough_exact ..).2
  intro n hn
  have corresponds (paid : Nat) :
      (ReplayAffineLowerBound.profile L (s paid) (A.probe j) cap 1).holds n ↔
        (loopPhases.word j n).Holds unitPrice cap (root (prefixAt paid)) := by
    exact (ReplayAffineLowerBound.profile_exact _ _ _ _ _ (shifted paid) _).trans
      ((ReplayAffineLowerBound.word_exact A
        (PricedLapInterpretation.root_related unitTable (peakAt_exact paid) cap) j n).symm.trans
          (PricedWordSummary.includeInitial_query ..))
  have depth : (loopPhases.word j n).depth = n + (loopPhases.suffix j).depth := by
    rw [ReplayAffineLowerBound.word_depth]
    change n * 1 + _ = _
    rw [Nat.mul_one]
  have under (paid : Nat) (small : paid ≤ 1) :
      (loopPhases.word j n).Holds unitPrice cap (root (prefixAt paid)) := by
    apply (query_spend _ paid cap True).2
    intro _
    refine ⟨True.intro, ?_⟩
    rw [depth]
    simp only [Nat.div_one] at hn
    omega
  exact ⟨fun _ => (corresponds 1).2 (under 1 (by decide)),
    fun _ => (corresponds 0).2 (under 0 (by decide))⟩

private theorem check_loop (cap : Nat) (enough : 2 ≤ cap) : checkLoopMinimum cap = true := by
  refine Bool.and_eq_true_iff.2 ⟨upper_pass cap, List.all_eq_true.2 ?_⟩
  intro probe listed
  simp only [probes, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl
  · exact loop_lower cap ⟨⟨0, Nat.zero_lt_succ 0⟩, .live, True.intro⟩ (by omega) (by change 0 ≤ cap - 1; omega)
  · exact loop_lower cap ⟨⟨0, Nat.zero_lt_succ 0⟩, .within, True.intro⟩ (by omega) (by change 0 ≤ cap - 1; omega)
  · exact loop_lower cap ⟨⟨0, Nat.zero_lt_succ 0⟩, .withinAfter (), True.intro⟩ (by omega) (by change 1 ≤ cap - 1; omega)

#guard checkLoopMinimum 2
#guard checkLoopMinimum (2 ^ 256 + 123)

private theorem loop_minimum (cap : Nat) (checked : checkLoopMinimum cap = true) :
    (¬ ClientAgree unitPrice cap (root (prefixAt 0)) (root (prefixAt 1))
      (((loopReplay cap).expand.query capProbe.query).spine.toClient false)) ∧
      ∀ d (client : Client (model Unit) d ()),
        ¬ ClientAgree unitPrice cap (root (prefixAt 0)) (root (prefixAt 1)) client → cap ≤ d := by
  have depth : (loopReplay cap).length + capProbe.query.depth = cap := by
    simp [loopReplay, Replay.length, PricedWordSummary.Word.length, capProbe, Probe.query, Query.depth]
  have tests := Bool.and_eq_true_iff.1 checked
  have result := one_loop_covered.minimum_client unitTable (peakAt_exact 0) (peakAt_exact 1) cap 1 1
    (loopReplay cap) capProbe tests.1 (fun _ => ⟨root_shift 0, root_shift 1⟩) (by
      rintro _ ⟨entry, probe, localProbe⟩ _
      have passed := List.all_eq_true.1 tests.2 (asProbe probe localProbe) (probe_mem _)
      unfold earlier at passed
      rw [asProbe_query] at passed
      simpa only [Family.tail, Family.phases, singleton, asWord, Route.prepend, Query.depth, depth,
        oneLap, Route.length] using passed)
  simpa only [depth] using result

theorem two_call_minimum :
    (¬ ClientAgree unitPrice 2 (root (prefixAt 0)) (root (prefixAt 1))
      (((loopReplay 2).expand.query capProbe.query).spine.toClient false)) ∧
      ∀ d (client : Client (model Unit) d ()),
        ¬ ClientAgree unitPrice 2 (root (prefixAt 0)) (root (prefixAt 1)) client → 2 ≤ d := by
  exact loop_minimum 2 (check_loop 2 (by decide))

set_option maxRecDepth 8192 in
theorem binary_loop_minimum :
    let cap := 2 ^ 256 + 123
    (¬ ClientAgree unitPrice cap (root (prefixAt 0)) (root (prefixAt 1))
      (((loopReplay cap).expand.query capProbe.query).spine.toClient false)) ∧
      ∀ d (client : Client (model Unit) d ()),
        ¬ ClientAgree unitPrice cap (root (prefixAt 0)) (root (prefixAt 1)) client → cap ≤ d := by
  exact loop_minimum _ (check_loop _ (by decide))

end Examples

end Minerva.Transition.SingleCycleQueryCoverage

/-- info: 'Minerva.Transition.SingleCycleQueryCoverage.length_laps' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.SingleCycleQueryCoverage.length_laps

/-- info: 'Minerva.Transition.SingleCycleQueryCoverage.Coverage.allRoutes' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.SingleCycleQueryCoverage.Coverage.allRoutes

/-- info: 'Minerva.Transition.SingleCycleQueryCoverage.Coverage.clients' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.SingleCycleQueryCoverage.Coverage.clients

/-- info: 'Minerva.Transition.SingleCycleQueryCoverage.Coverage.phasesCover' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.SingleCycleQueryCoverage.Coverage.phasesCover

/-- info: 'Minerva.Transition.SingleCycleQueryCoverage.Coverage.minimum_client' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.SingleCycleQueryCoverage.Coverage.minimum_client

/-- info: 'Minerva.Transition.SingleCycleQueryCoverage.Examples.one_loop_covered' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.SingleCycleQueryCoverage.Examples.one_loop_covered

/-- info: 'Minerva.Transition.SingleCycleQueryCoverage.Examples.omitted_parallel_label' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.SingleCycleQueryCoverage.Examples.omitted_parallel_label

/-- info: 'Minerva.Transition.SingleCycleQueryCoverage.Examples.two_call_minimum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.SingleCycleQueryCoverage.Examples.two_call_minimum

/-- info: 'Minerva.Transition.SingleCycleQueryCoverage.Examples.binary_loop_minimum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.SingleCycleQueryCoverage.Examples.binary_loop_minimum
