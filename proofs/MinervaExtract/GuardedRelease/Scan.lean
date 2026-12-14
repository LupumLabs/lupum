/- Compact exact prefix algebra over an infinite progress domain. -/
import GuardedRelease.Semantics

namespace GuardedRelease.Scan

open GuardedRelease

universe u

variable {Key : Type u}

/-- One ordered occurrence with a nonnegative progress contribution. -/
structure WeightedOccurrence (Key : Type u) where
  key : Key
  weight : Nat

/-- Constant-dimensional effect summary. Both coordinates may be unbounded. -/
structure Summary where
  count : Nat
  weight : Nat
  deriving DecidableEq, Repr

def Summary.identity : Summary := ⟨0, 0⟩

def Summary.combine (left right : Summary) : Summary :=
  ⟨left.count + right.count, left.weight + right.weight⟩

def singleton (occurrence : WeightedOccurrence Key) : Summary :=
  ⟨1, occurrence.weight⟩

/-- Every occurrence is deliverable at every progress point. -/
def disposition (_ : Nat) (_ : WeightedOccurrence Key) : Disposition :=
  .deliverable

def deliverable (progress : Nat) (occurrence : WeightedOccurrence Key) : Prop :=
  disposition progress occurrence = .deliverable

def stale (progress : Nat) (occurrence : WeightedOccurrence Key) : Prop :=
  disposition progress occurrence = .stale

def stable (progress : Nat) (occurrence : WeightedOccurrence Key) : Prop :=
  deliverable progress occurrence ∨ stale progress occurrence

/-- The lawful scalar transition adds a nonnegative weight. -/
def advance (progress : Nat) (occurrence : WeightedOccurrence Key) : Nat :=
  progress + occurrence.weight

def summarize (occurrences : List (WeightedOccurrence Key)) : Summary :=
  match occurrences with
  | [] => Summary.identity
  | occurrence :: rest => (singleton occurrence).combine (summarize rest)

/-- Scalar progress after the exact ordered prefix. -/
def scalarProgress : Nat → List (WeightedOccurrence Key) → Nat
  | progress, [] => progress
  | progress, occurrence :: rest =>
      scalarProgress (advance progress occurrence) rest

/-- The summary action on initial progress. -/
def act (progress : Nat) (summary : Summary) : Nat :=
  progress + summary.weight

/-- Exact scalar label for the compact example. -/
structure Label (Key : Type u) where
  key : Key
  before : Nat
  after : Nat

def scalarLabels : Nat → List (WeightedOccurrence Key) → List (Label Key)
  | _, [] => []
  | progress, occurrence :: rest =>
      { key := occurrence.key
        before := progress
        after := advance progress occurrence } ::
      scalarLabels (advance progress occurrence) rest

/-- Dynamic head selection for the stable-order domain. -/
def chooserTrace : List (WeightedOccurrence Key) → List Key
  | [] => []
  | occurrence :: rest => occurrence.key :: chooserTrace rest

/-- The infinite-progress transition is extensive. -/
theorem advance_extensive (progress : Nat) (occurrence : WeightedOccurrence Key) :
    progress ≤ advance progress occurrence := by
  simp [advance]

/-- Positive admission is stable because it is universal in this rule. -/
theorem deliverable_everywhere (progress : Nat) (occurrence : WeightedOccurrence Key) :
    disposition progress occurrence = .deliverable := rfl

/-- The stale region is empty. -/
theorem stale_nowhere (progress : Nat) (occurrence : WeightedOccurrence Key) :
    disposition progress occurrence ≠ .stale := by
  simp [disposition]

/-- Terminal stale holds vacuously for the empty stale region. -/
theorem stale_terminal (lower upper : Nat) (occurrence : WeightedOccurrence Key)
    (_ : lower ≤ upper) (dead : stale lower occurrence) :
    stale upper occurrence := by
  simp [stale, disposition] at dead

/-- Universal deliverability is disjoint from the empty stale region. -/
theorem regions_disjoint (progress : Nat) (occurrence : WeightedOccurrence Key) :
    ¬(deliverable progress occurrence ∧ stale progress occurrence) := by
  simp [deliverable, stale, disposition]

/-- The stable region is the entire progress carrier. -/
theorem stable_upward (lower upper : Nat) (occurrence : WeightedOccurrence Key)
    (_ : lower ≤ upper) (_ : stable lower occurrence) :
    stable upper occurrence := by
  simp [stable, deliverable, disposition]

theorem Summary.combine_assoc (first second third : Summary) :
    (first.combine second).combine third = first.combine (second.combine third) := by
  cases first
  cases second
  cases third
  simp [Summary.combine, Nat.add_assoc]

@[simp]
theorem Summary.identity_combine (summary : Summary) :
    Summary.identity.combine summary = summary := by
  cases summary
  simp [Summary.identity, Summary.combine]

@[simp]
theorem Summary.combine_identity (summary : Summary) :
    summary.combine Summary.identity = summary := by
  cases summary
  simp [Summary.identity, Summary.combine]

/-- Singleton summaries form a homomorphism from ordered concatenation. -/
theorem summarize_append (left right : List (WeightedOccurrence Key)) :
    summarize (left ++ right) = (summarize left).combine (summarize right) := by
  induction left with
  | nil => simp [summarize]
  | cons occurrence rest ih =>
      simp [summarize, ih, Summary.combine_assoc]

theorem summarize_weight (occurrences : List (WeightedOccurrence Key)) :
    (summarize occurrences).weight = (occurrences.map WeightedOccurrence.weight).sum := by
  induction occurrences with
  | nil => rfl
  | cons occurrence rest ih =>
      simp [summarize, singleton, Summary.combine, ih]

theorem summarize_count (occurrences : List (WeightedOccurrence Key)) :
    (summarize occurrences).count = occurrences.length := by
  induction occurrences with
  | nil => rfl
  | cons occurrence rest ih =>
      simp [summarize, singleton, Summary.combine, ih, Nat.add_comm]

theorem scalarProgress_exact (progress : Nat)
    (occurrences : List (WeightedOccurrence Key)) :
    scalarProgress progress occurrences = act progress (summarize occurrences) := by
  induction occurrences generalizing progress with
  | nil => rfl
  | cons occurrence rest ih =>
      simp [scalarProgress, advance, summarize, act, singleton, Summary.combine, ih,
        summarize_weight, Nat.add_assoc]

/-- Every decoded prefix summary yields the exact scalar prefix progress. -/
theorem prefix_exact (progress : Nat) (occurrences : List (WeightedOccurrence Key))
    (prefixLength : Nat) :
    act progress (summarize (occurrences.take prefixLength)) =
      scalarProgress progress (occurrences.take prefixLength) := by
  symm
  exact scalarProgress_exact progress (occurrences.take prefixLength)

/-- Extending a retained prefix by one occurrence decodes its exact next progress. -/
theorem act_append_singleton (progress : Nat)
    (processed : List (WeightedOccurrence Key)) (occurrence : WeightedOccurrence Key) :
    act progress (summarize (processed ++ [occurrence])) =
      advance (act progress (summarize processed)) occurrence := by
  rw [summarize_append]
  have single : (summarize [occurrence]).weight = occurrence.weight := by
    simp [summarize, singleton, Summary.identity, Summary.combine]
  simp [act, Summary.combine, single, advance, Nat.add_assoc]

/-- Decodes labels from retained occurrences and their exact prefix summaries. -/
def decodeLabelsFrom (initial : Nat) (processed : List (WeightedOccurrence Key)) :
    List (WeightedOccurrence Key) → List (Label Key)
  | [] => []
  | occurrence :: rest =>
      { key := occurrence.key
        before := act initial (summarize processed)
        after := act initial (summarize (processed ++ [occurrence])) } ::
      decodeLabelsFrom initial (processed ++ [occurrence]) rest

def decodeLabels (initial : Nat) (occurrences : List (WeightedOccurrence Key)) :
    List (Label Key) :=
  decodeLabelsFrom initial [] occurrences

theorem decodeLabelsFrom_exact (initial : Nat)
    (processed remaining : List (WeightedOccurrence Key)) :
    decodeLabelsFrom initial processed remaining =
      scalarLabels (act initial (summarize processed)) remaining := by
  induction remaining generalizing processed with
  | nil => rfl
  | cons occurrence rest ih =>
      simp only [decodeLabelsFrom, scalarLabels]
      have tail := ih (processed ++ [occurrence])
      rw [act_append_singleton] at tail
      rw [act_append_singleton]
      exact congrArg
        (fun tail =>
          { key := occurrence.key
            before := act initial (summarize processed)
            after := advance (act initial (summarize processed)) occurrence } :: tail)
        tail

/-- Prefix-summary decoding reconstructs complete scalar labels, not only keys. -/
theorem decoded_labels_exact (initial : Nat)
    (occurrences : List (WeightedOccurrence Key)) :
    decodeLabels initial occurrences = scalarLabels initial occurrences := by
  unfold decodeLabels
  simpa [summarize, Summary.identity, act] using
    decodeLabelsFrom_exact initial [] occurrences

/-- Dynamic selection reconstructs the retained occurrence order exactly. -/
theorem chooserTrace_exact (occurrences : List (WeightedOccurrence Key)) :
    chooserTrace occurrences = occurrences.map WeightedOccurrence.key := by
  induction occurrences with
  | nil => rfl
  | cons occurrence rest ih => simp [chooserTrace, ih]

/-- Release labels retain every exact occurrence key in order. -/
theorem label_keys_exact (progress : Nat)
    (occurrences : List (WeightedOccurrence Key)) :
    (scalarLabels progress occurrences).map Label.key =
      occurrences.map WeightedOccurrence.key := by
  induction occurrences generalizing progress with
  | nil => rfl
  | cons occurrence rest ih => simp [scalarLabels, ih]

/-- The infinite carrier is not bounded by the constant summary dimension. -/
theorem singleton_weight_unbounded (key : Key) (weight : Nat) :
    (summarize [{ key, weight }]).weight = weight := by
  simp [summarize, singleton, Summary.identity, Summary.combine]

/-- info: 'GuardedRelease.Scan.Summary.combine_assoc' depends on axioms: [propext] -/
#guard_msgs in #print axioms GuardedRelease.Scan.Summary.combine_assoc

/-- info: 'GuardedRelease.Scan.Summary.identity_combine' depends on axioms: [propext] -/
#guard_msgs in #print axioms GuardedRelease.Scan.Summary.identity_combine

/-- info: 'GuardedRelease.Scan.Summary.combine_identity' depends on axioms: [propext] -/
#guard_msgs in #print axioms GuardedRelease.Scan.Summary.combine_identity

/-- info: 'GuardedRelease.Scan.advance_extensive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms GuardedRelease.Scan.advance_extensive

/-- info: 'GuardedRelease.Scan.deliverable_everywhere' does not depend on any axioms -/
#guard_msgs in #print axioms GuardedRelease.Scan.deliverable_everywhere

/-- info: 'GuardedRelease.Scan.stale_nowhere' depends on axioms: [propext] -/
#guard_msgs in #print axioms GuardedRelease.Scan.stale_nowhere

/-- info: 'GuardedRelease.Scan.stale_terminal' depends on axioms: [propext] -/
#guard_msgs in #print axioms GuardedRelease.Scan.stale_terminal

/-- info: 'GuardedRelease.Scan.regions_disjoint' depends on axioms: [propext] -/
#guard_msgs in #print axioms GuardedRelease.Scan.regions_disjoint

/-- info: 'GuardedRelease.Scan.stable_upward' depends on axioms: [propext] -/
#guard_msgs in #print axioms GuardedRelease.Scan.stable_upward

/-- info: 'GuardedRelease.Scan.summarize_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms GuardedRelease.Scan.summarize_append

/-- info: 'GuardedRelease.Scan.summarize_weight' depends on axioms: [propext] -/
#guard_msgs in #print axioms GuardedRelease.Scan.summarize_weight

/-- info: 'GuardedRelease.Scan.summarize_count' depends on axioms: [propext] -/
#guard_msgs in #print axioms GuardedRelease.Scan.summarize_count

/-- info: 'GuardedRelease.Scan.scalarProgress_exact' depends on axioms: [propext] -/
#guard_msgs in #print axioms GuardedRelease.Scan.scalarProgress_exact

/-- info: 'GuardedRelease.Scan.prefix_exact' depends on axioms: [propext] -/
#guard_msgs in #print axioms GuardedRelease.Scan.prefix_exact

/-- info: 'GuardedRelease.Scan.act_append_singleton' depends on axioms: [propext] -/
#guard_msgs in #print axioms GuardedRelease.Scan.act_append_singleton

/-- info: 'GuardedRelease.Scan.decodeLabelsFrom_exact' depends on axioms: [propext] -/
#guard_msgs in #print axioms GuardedRelease.Scan.decodeLabelsFrom_exact

/-- info: 'GuardedRelease.Scan.decoded_labels_exact' depends on axioms: [propext] -/
#guard_msgs in #print axioms GuardedRelease.Scan.decoded_labels_exact

/-- info: 'GuardedRelease.Scan.chooserTrace_exact' depends on axioms: [propext] -/
#guard_msgs in #print axioms GuardedRelease.Scan.chooserTrace_exact

/-- info: 'GuardedRelease.Scan.label_keys_exact' depends on axioms: [propext] -/
#guard_msgs in #print axioms GuardedRelease.Scan.label_keys_exact

/-- info: 'GuardedRelease.Scan.singleton_weight_unbounded' depends on axioms: [propext] -/
#guard_msgs in #print axioms GuardedRelease.Scan.singleton_weight_unbounded

end GuardedRelease.Scan
