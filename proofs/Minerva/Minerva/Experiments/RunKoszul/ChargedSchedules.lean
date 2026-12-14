import Minerva.Experiments.RunKoszul.LabelExtension
import Minerva.Experiments.RunKoszul.PrefixReachability

/-!
# Charged schedules and marker separators

A progress triple records how many events each of three chains has executed.
A named event can execute only at its own ordinal. Its charge contribution
comes from the corresponding signed effect word. Both endpoints of a step and
all four corners of an exchange must be within the same capacity.

A marker records the progress immediately before one named event. The marker's
own coordinate is fixed by its ordinal, so the other two coordinates determine
its position in the slice. A closed set in this slice separates complete orders
whose marker contexts lie on opposite sides of the set.
-/

namespace Minerva.Experiments.RunKoszul.ChargedSchedules

open EndingCells

inductive Chain where
  | a | b | c
  deriving DecidableEq

def Chain.all : List Chain := [.a, .b, .c]

private theorem Chain.mem_all (chain : Chain) : chain ∈ Chain.all := by
  cases chain <;> simp [Chain.all]

/-- Ordinals are one-based. A zero or out-of-range ordinal cannot execute. -/
structure Event where
  chain : Chain
  ordinal : Nat
  deriving DecidableEq

structure Progress where
  a : Nat
  b : Nat
  c : Nat
  deriving DecidableEq

def Progress.origin : Progress := ⟨0, 0, 0⟩

def Progress.count (p : Progress) : Chain → Nat
  | .a => p.a
  | .b => p.b
  | .c => p.c

def Progress.advance (p : Progress) : Chain → Progress
  | .a => {p with a := p.a + 1}
  | .b => {p with b := p.b + 1}
  | .c => {p with c := p.c + 1}

private def Progress.retreat (p : Progress) : Chain → Progress
  | .a => {p with a := p.a - 1}
  | .b => {p with b := p.b - 1}
  | .c => {p with c := p.c - 1}

private theorem Progress.retreat_advance (p : Progress) (chain : Chain) :
    (p.advance chain).retreat chain = p := by
  cases p
  cases chain <;> rfl

private theorem Progress.advance_comm (p : Progress) (x y : Chain) :
    (p.advance x).advance y = (p.advance y).advance x := by
  cases x <;> cases y <;> rfl

/-- Signed effect words. The reconfiguration rules also apply to profiles with
negative prefix charges or nonzero final charges. -/
def Profiles := Chain → List Int

variable (profiles : Profiles) (cap : Nat)

def finish : Progress := ⟨(profiles .a).length, (profiles .b).length, (profiles .c).length⟩

def charge (p : Progress) : Int :=
  ((profiles .a).take p.a).sum + ((profiles .b).take p.b).sum + ((profiles .c).take p.c).sum

def Safe (p : Progress) : Prop :=
  p.a ≤ (profiles .a).length ∧ p.b ≤ (profiles .b).length ∧
    p.c ≤ (profiles .c).length ∧ charge profiles p ≤ (cap : Int)

instance (p : Progress) : Decidable (Safe profiles cap p) := by
  unfold Safe
  infer_instance

def LegalStep (p : Progress) (event : Event) : Prop :=
  event.ordinal = p.count event.chain + 1 ∧
    Safe profiles cap p ∧ Safe profiles cap (p.advance event.chain)

instance (p : Progress) (event : Event) : Decidable (LegalStep profiles cap p event) := by
  unfold LegalStep
  infer_instance

def step (p : Progress) (event : Event) : Option Progress :=
  if LegalStep profiles cap p event then some (p.advance event.chain) else none

theorem step_eq_some_iff {p next : Progress} {event : Event} :
    step profiles cap p event = some next ↔
      LegalStep profiles cap p event ∧ p.advance event.chain = next := by
  by_cases legal : LegalStep profiles cap p event <;> simp [step, legal]

/-- Both orders of two different chains must execute from the same base. -/
def Declared (p : Progress) (x y : Event) : Prop :=
  x.chain ≠ y.chain ∧
    LegalStep profiles cap p x ∧ LegalStep profiles cap p y ∧
    LegalStep profiles cap (p.advance x.chain) y ∧ LegalStep profiles cap (p.advance y.chain) x

instance (p : Progress) (x y : Event) : Decidable (Declared profiles cap p x y) := by
  unfold Declared
  infer_instance

def automaton : Automaton Progress Event where
  step := step profiles cap
  declared := Declared profiles cap
  symmetric := by
    rintro p x y ⟨distinct, firstX, firstY, secondY, secondX⟩
    exact ⟨distinct.symm, firstY, firstX, secondX, secondY⟩
  irreflexive _ _ declared := declared.1 rfl
  square := by
    rintro p x y ⟨_, firstX, firstY, secondY, secondX⟩
    refine ⟨(p.advance x.chain).advance y.chain, ?_, ?_⟩
    · simp [step, firstX, secondY]
    · simp [step, firstY, secondX, Progress.advance_comm p y.chain x.chain]

instance (p : Progress) (x y : Event) : Decidable ((automaton profiles cap).declared p x y) :=
  inferInstanceAs (Decidable (Declared profiles cap p x y))

/-- A complete word executes every chain to the declared length from the empty ideal. -/
def Complete (word : List Event) : Prop :=
  (automaton profiles cap).execute .origin word = some (finish profiles)

instance (word : List Event) : Decidable (Complete profiles cap word) := by
  unfold Complete
  infer_instance

abbrev CompleteRun :=
  {run : Run (automaton profiles cap) Progress.origin // run.target = finish profiles}

def Complete.toRun {word : List Event} (complete : Complete profiles cap word) :
    CompleteRun profiles cap :=
  ⟨⟨word, finish profiles, complete⟩, rfl⟩

def Connected (source target : List Event) : Prop :=
  ∃ left right : CompleteRun profiles cap, left.val.word = source ∧ right.val.word = target ∧
    Flips (automaton profiles cap) .origin left.val right.val

def checkRoute (source target : List Event) (trace : List Nat) : Bool :=
  decide (Complete profiles cap source ∧ Complete profiles cap target ∧
    PrefixReachability.replay (automaton profiles cap) .origin source trace = some target)

theorem checkRoute_sound {source target : List Event} {trace : List Nat}
    (checked : checkRoute profiles cap source target trace = true) :
    Connected profiles cap source target := by
  obtain ⟨sourceLegal, targetLegal, ran⟩ := of_decide_eq_true checked
  refine ⟨Complete.toRun profiles cap sourceLegal, Complete.toRun profiles cap targetLegal,
    rfl, rfl, ?_⟩
  exact PrefixReachability.flips_iff_exists_replay.mpr ⟨trace, ran⟩

/-- A zero-based position and the two named events expected at that position. -/
structure SwapEdit where
  position : Nat
  left : Event
  right : Event

private def replayAnchored : List Event → List SwapEdit → Option (List Event)
  | word, [] => some word
  | word, edit :: rest =>
    if word[edit.position]? = some edit.left ∧ word[edit.position + 1]? = some edit.right then
      PrefixReachability.swapAt (automaton profiles cap) .origin edit.position word >>=
        fun next => replayAnchored next rest
    else none

private theorem replayAnchored_sound {source target : List Event} {edits : List SwapEdit}
    (accepted : replayAnchored profiles cap source edits = some target) :
    PrefixReachability.replay (automaton profiles cap) .origin source (edits.map SwapEdit.position) =
      some target := by
  induction edits generalizing source with
  | nil => exact accepted
  | cons edit rest ih =>
    by_cases anchors :
        source[edit.position]? = some edit.left ∧ source[edit.position + 1]? = some edit.right
    · cases swapped :
        PrefixReachability.swapAt (automaton profiles cap) .origin edit.position source with
      | none => simp [replayAnchored, anchors, swapped] at accepted
      | some next =>
        have checked : replayAnchored profiles cap next rest = some target := by
          simpa [replayAnchored, anchors, swapped] using accepted
        simpa [PrefixReachability.replay, swapped] using ih checked
    · simp [replayAnchored, anchors] at accepted

def checkAnchoredRoute (source target : List Event) (edits : List SwapEdit) : Bool :=
  decide (Complete profiles cap source ∧ Complete profiles cap target ∧
    replayAnchored profiles cap source edits = some target)

theorem checkAnchoredRoute_sound {source target : List Event} {edits : List SwapEdit}
    (checked : checkAnchoredRoute profiles cap source target edits = true) :
    Connected profiles cap source target := by
  obtain ⟨sourceLegal, targetLegal, ran⟩ := of_decide_eq_true checked
  exact checkRoute_sound profiles cap (decide_eq_true
    ⟨sourceLegal, targetLegal, replayAnchored_sound profiles cap ran⟩)

section Capacity

variable {profiles} {cap bigger : Nat}

private theorem Safe.mono {p : Progress} (order : cap ≤ bigger) (legal : Safe profiles cap p) :
    Safe profiles bigger p :=
  ⟨legal.1, legal.2.1, legal.2.2.1, legal.2.2.2.trans (Int.ofNat_le.mpr order)⟩

private theorem LegalStep.mono {p : Progress} {event : Event} (order : cap ≤ bigger)
    (legal : LegalStep profiles cap p event) : LegalStep profiles bigger p event :=
  ⟨legal.1, Safe.mono order legal.2.1, Safe.mono order legal.2.2⟩

private theorem Declared.mono {p : Progress} {x y : Event} (order : cap ≤ bigger)
    (legal : Declared profiles cap p x y) : Declared profiles bigger p x y := by
  obtain ⟨distinct, firstX, firstY, secondY, secondX⟩ := legal
  exact ⟨distinct, LegalStep.mono order firstX, LegalStep.mono order firstY,
    LegalStep.mono order secondY, LegalStep.mono order secondX⟩

theorem capacityEnlargement (order : cap ≤ bigger) :
    LabelExtension.Enlargement (automaton profiles cap) (automaton profiles bigger) where
  step := by
    intro p event q ran
    obtain ⟨legal, reached⟩ := (step_eq_some_iff profiles cap).mp ran
    exact (step_eq_some_iff profiles bigger).mpr ⟨LegalStep.mono order legal, reached⟩
  declared := Declared.mono order

theorem connected_mono {source target : List Event} (order : cap ≤ bigger)
    (connected : Connected profiles cap source target) : Connected profiles bigger source target := by
  obtain ⟨left, right, leftWord, rightWord, path⟩ := connected
  let growth := capacityEnlargement (profiles := profiles) order
  exact ⟨⟨growth.mapRun left.val, left.property⟩, ⟨growth.mapRun right.val, right.property⟩,
    leftWord, rightWord, growth.mapFlips path⟩

end Capacity

namespace Marker

universe u v
variable {State : Type u} {Label : Type v} [DecidableEq Label]
variable (A : Automaton State Label) (marker : Label) (region : State → Prop)

/-- The prefix state of the first occurrence of the designated event. -/
def context (base : State) : List Label → Option State
  | [] => none
  | event :: tail =>
    if event = marker then some base
    else A.step base event >>= fun next => context next tail

def InRegion (base : State) (word : List Label) : Prop :=
  ∃ p, context A marker base word = some p ∧ region p

variable {A marker region}
variable {base next : State} {event : Label} {tail : List Label}

private theorem in_cons_marker :
    InRegion A marker region base (marker :: tail) ↔ region base := by
  simp [InRegion, context]

private theorem in_cons_other (different : event ≠ marker) (step : A.step base event = some next) :
    InRegion A marker region base (event :: tail) ↔ InRegion A marker region next tail := by
  simp [InRegion, context, different, step]

private theorem in_square {x y : Label}
    (closed : ∀ p other q, A.declared p marker other → A.step p other = some q →
      (region p ↔ region q))
    (declared : A.declared base x y) :
    InRegion A marker region base (x :: y :: tail) ↔
      InRegion A marker region base (y :: x :: tail) := by
  have incident (other : Label) (square : A.declared base marker other) :
      InRegion A marker region base (marker :: other :: tail) ↔
        InRegion A marker region base (other :: marker :: tail) := by
    have different : other ≠ marker := fun same => A.irreflexive base marker (same ▸ square)
    obtain ⟨_, _, ran⟩ := A.square square
    cases step : A.step base other with
    | none => simp [step] at ran
    | some next =>
      rw [in_cons_marker, in_cons_other different step, in_cons_marker]
      exact closed base other next square step
  by_cases hx : x = marker
  · subst x
    exact incident y declared
  by_cases hy : y = marker
  · subst y
    exact (incident x (A.symmetric declared)).symm
  obtain ⟨_, xy, yx⟩ := A.square declared
  have same : context A marker base (x :: y :: tail) = context A marker base (y :: x :: tail) := by
    simp only [context, hx, hy, if_false]
    change (Option.bind (A.step base x) fun p =>
      Option.bind (A.step p y) fun q => context A marker q tail) =
      (Option.bind (A.step base y) fun p =>
        Option.bind (A.step p x) fun q => context A marker q tail)
    rw [← Option.bind_assoc, ← Option.bind_assoc]
    exact congrArg (fun p => Option.bind p fun q => context A marker q tail) (xy.trans yx.symm)
  simp only [InRegion, same]

private theorem in_exchange {source : State} {head : List Label} {x y : Label}
    (closed : ∀ p other q, A.declared p marker other → A.step p other = some q →
      (region p ↔ region q))
    (ran : A.execute source head = some base) (declared : A.declared base x y) :
    InRegion A marker region source (head ++ x :: y :: tail) ↔
      InRegion A marker region source (head ++ y :: x :: tail) := by
  induction head generalizing source with
  | nil =>
    obtain rfl : source = base := Option.some.inj ran
    exact in_square closed declared
  | cons event head ih =>
    simp only [List.cons_append]
    by_cases same : event = marker
    · subst event
      simp only [in_cons_marker]
    · cases step : A.step source event with
      | none => simp [Automaton.execute, step] at ran
      | some next =>
        simp only [in_cons_other same step]
        exact ih (by simpa [Automaton.execute, step] using ran)

/-- Any context property preserved by the incident marker squares is preserved by a route. -/
theorem invariant {source : State} {left right : Run A source}
    (closed : ∀ p other q, A.declared p marker other → A.step p other = some q →
      (region p ↔ region q))
    (path : Flips A source left right) :
    InRegion A marker region source left.word ↔ InRegion A marker region source right.word := by
  induction path with
  | refl => rfl
  | tail _ flip ih =>
    apply ih.trans
    cases flip with
    | swap head x y tail declared oldWord newWord =>
      rw [oldWord, newWord]
      exact in_exchange closed head.executed declared

end Marker

/-- Check both directions of every incident marker square. Adjacent safe marker
edges on another chain give all four corners. On the marker's own chain the
ordinal check excludes every changed progress value. At progress zero the
saturating predecessor just repeats the current context. -/
def checkMarkerClosure (marker : Event) (region : List Progress) : Bool :=
  decide region.Nodup &&
    region.all fun p =>
      (step profiles cap p marker).isSome &&
        Chain.all.all fun chain =>
          [p.advance chain, p.retreat chain].all fun q =>
            !(step profiles cap q marker).isSome || decide (q ∈ region)

theorem checkMarkerClosure_sound {marker : Event} {region : List Progress}
    (checked : checkMarkerClosure profiles cap marker region = true)
    {p q : Progress} {other : Event} (declared : Declared profiles cap p marker other)
    (ran : step profiles cap p other = some q) : p ∈ region ↔ q ∈ region := by
  obtain ⟨_, atBase, _, _, atNext⟩ := declared
  obtain ⟨_, rfl⟩ := (step_eq_some_iff profiles cap).mp ran
  have checkNeighbor {state neighbor : Progress} (chain : Chain) (member : state ∈ region)
      (adjacent : neighbor ∈ [state.advance chain, state.retreat chain])
      (safe : LegalStep profiles cap neighbor marker) : neighbor ∈ region := by
    have atState := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 state member
    have allChains := (Bool.and_eq_true_iff.mp atState).2
    have onChain := List.all_eq_true.mp allChains chain (Chain.mem_all chain)
    have atNeighbor := List.all_eq_true.mp onChain neighbor adjacent
    simpa [step, safe] using atNeighbor
  exact ⟨fun member => checkNeighbor other.chain member (by simp) atNext,
    fun member => checkNeighbor other.chain member (by simp [Progress.retreat_advance]) atBase⟩

def checkMarker (source target : List Event) (marker : Event) (region : List Progress) : Bool :=
  decide (Complete profiles cap source ∧ Complete profiles cap target) &&
    match Marker.context (automaton profiles cap) marker .origin source,
      Marker.context (automaton profiles cap) marker .origin target with
    | some start, some finish =>
      decide (start ∈ region ∧ finish ∉ region) && checkMarkerClosure profiles cap marker region
    | _, _ => false

theorem checkMarker_sound {source target : List Event} {marker : Event} {region : List Progress}
    (checked : checkMarker profiles cap source target marker region = true) :
    Complete profiles cap source ∧ Complete profiles cap target ∧
      ¬ Connected profiles cap source target := by
  obtain ⟨valid, closed⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨sourceLegal, targetLegal⟩ := of_decide_eq_true valid
  refine ⟨sourceLegal, targetLegal, ?_⟩
  cases hs : Marker.context (automaton profiles cap) marker .origin source with
  | none => simp [hs] at closed
  | some start =>
    cases ht : Marker.context (automaton profiles cap) marker .origin target with
    | none => simp [hs, ht] at closed
    | some finish =>
      simp only [hs, ht, Bool.and_eq_true_iff, decide_eq_true_eq] at closed
      obtain ⟨⟨admitStart, rejectFinish⟩, checkedClosure⟩ := closed
      rintro ⟨left, right, leftWord, rightWord, path⟩
      have invariant := Marker.invariant (region := (· ∈ region))
        (fun _ _ _ declared ran => checkMarkerClosure_sound profiles cap checkedClosure declared ran)
        path
      rw [leftWord, rightWord] at invariant
      obtain ⟨p, reached, member⟩ := invariant.mp ⟨start, hs, admitStart⟩
      have same : p = finish := Option.some.inj (reached.symm.trans ht)
      exact rejectFinish (same ▸ member)

end Minerva.Experiments.RunKoszul.ChargedSchedules

/--
info: 'Minerva.Experiments.RunKoszul.ChargedSchedules.step_eq_some_iff' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.ChargedSchedules.step_eq_some_iff

/--
info: 'Minerva.Experiments.RunKoszul.ChargedSchedules.checkRoute_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.ChargedSchedules.checkRoute_sound

/--
info: 'Minerva.Experiments.RunKoszul.ChargedSchedules.checkAnchoredRoute_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.ChargedSchedules.checkAnchoredRoute_sound

/--
info: 'Minerva.Experiments.RunKoszul.ChargedSchedules.capacityEnlargement' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.ChargedSchedules.capacityEnlargement

/--
info: 'Minerva.Experiments.RunKoszul.ChargedSchedules.connected_mono' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.ChargedSchedules.connected_mono

/--
info: 'Minerva.Experiments.RunKoszul.ChargedSchedules.Marker.invariant' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.ChargedSchedules.Marker.invariant

/--
info: 'Minerva.Experiments.RunKoszul.ChargedSchedules.checkMarkerClosure_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.ChargedSchedules.checkMarkerClosure_sound

/--
info: 'Minerva.Experiments.RunKoszul.ChargedSchedules.checkMarker_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.ChargedSchedules.checkMarker_sound
