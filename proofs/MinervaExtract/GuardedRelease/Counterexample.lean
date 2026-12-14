/- Complete baseline-law counterexample to snapshot-positive admission. -/
import GuardedRelease.Semantics

namespace GuardedRelease.Counterexample

open GuardedRelease

/-- The two exact occurrence identities in the countermodel. -/
inductive Key where
  | first
  | second
  deriving DecidableEq, Repr

/-- Occurrence data is irrelevant; the proof keys keep the copies distinct. -/
inductive Event where
  | first
  | second
  deriving DecidableEq, Repr

abbrev Progress := Fin 2

def disposition : Progress → Event → Disposition
  | _, .first => .deliverable
  | ⟨0, _⟩, .second => .deliverable
  | ⟨1, _⟩, .second => .stale

def advance : Progress → Event → Progress
  | _, .first => 1
  | progress, .second => progress

def initialBuffer : Buffer Key Event where
  lookup
    | .first => some .first
    | .second => some .second
  support := [.first, .second]
  supported := by
    intro key present
    cases key <;> simp

def choose (machine : Machine Progress Key Event) : Option Key :=
  match machine.pending .first with
  | some event =>
      if disposition machine.progress event = .deliverable then some .first
      else
        match machine.pending .second with
        | some candidate =>
            if disposition machine.progress candidate = .deliverable then some .second else none
        | none => none
  | none =>
      match machine.pending .second with
      | some candidate =>
          if disposition machine.progress candidate = .deliverable then some .second else none
      | none => none

def semantics : Semantics Progress Key Event where
  choose := choose
  disposition := disposition
  advance := advance

def deliverable (progress : Progress) (event : Event) : Prop :=
  disposition progress event = .deliverable

def stale (progress : Progress) (event : Event) : Prop :=
  disposition progress event = .stale

def stable (progress : Progress) (event : Event) : Prop :=
  deliverable progress event ∨ stale progress event

/-- Every countermodel transition is extensive. -/
theorem advance_extensive (progress : Progress) (event : Event) :
    progress ≤ advance progress event := by
  fin_cases progress <;> cases event <;> decide

/-- Stale is terminal along the complete finite progress order. -/
theorem stale_terminal (lower upper : Progress) (event : Event)
    (rises : lower ≤ upper) (dead : stale lower event) :
    stale upper event := by
  fin_cases lower <;> fin_cases upper <;> cases event <;>
    simp_all [stale, disposition]

/-- Deliverable and stale never overlap. -/
theorem regions_disjoint (progress : Progress) (event : Event) :
    ¬(deliverable progress event ∧ stale progress event) := by
  fin_cases progress <;> cases event <;>
    simp [deliverable, stale, disposition]

/-- The union of the two stable regions is upward closed. -/
theorem stable_upward (lower upper : Progress) (event : Event)
    (rises : lower ≤ upper) (settled : stable lower event) :
    stable upper event := by
  fin_cases lower <;> fin_cases upper <;> cases event <;>
    simp_all [stable, deliverable, stale, disposition]

def initial : Machine Progress Key Event where
  progress := 0
  pending := initialBuffer

/-- Entry-time positive classification disagrees with the exact second prefix. -/
theorem snapshot_positive_invalid :
    deliverable initial.progress Event.second ∧
    match transformOne semantics Key.first (.live initial []) with
    | .live next _ => stale next.progress Event.second
    | .halt _ _ _ _ => False := by
  simp [deliverable, stale, initial, initialBuffer, transformOne, semantics,
    choose, disposition, advance]

/-- info: 'GuardedRelease.Counterexample.advance_extensive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms GuardedRelease.Counterexample.advance_extensive

/-- info: 'GuardedRelease.Counterexample.stale_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms GuardedRelease.Counterexample.stale_terminal

/-- info: 'GuardedRelease.Counterexample.regions_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms GuardedRelease.Counterexample.regions_disjoint

/-- info: 'GuardedRelease.Counterexample.stable_upward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms GuardedRelease.Counterexample.stable_upward

/-- info: 'GuardedRelease.Counterexample.snapshot_positive_invalid' depends on axioms: [propext] -/
#guard_msgs in #print axioms GuardedRelease.Counterexample.snapshot_positive_invalid

end GuardedRelease.Counterexample
