/- Closed batch summaries over the semantic guarded-release machine, and
   the collapse necessary condition every compactness claim must pass.
   This layer carries no Rust source claim and mints no batch mechanism:
   it prices candidate summaries, in the sense that a summary which
   identifies two batches with any distinguishing context cannot be
   exact, and a pairwise-distinguishable batch family embeds into the
   summary carrier. -/
import GuardedRelease.Semantics

namespace GuardedRelease

universe u v w x

variable {Progress : Type u} {Key : Type v} {O : Type w}

/-- A closed batch summary: one carrier value per ordered batch, from
    which a decoder reconstructs the exact transformer action on every
    start outcome. Closedness is the load-bearing clause: the decoder
    sees the summary and the start outcome, never the raw batch. No
    combine operation is assumed, so every theorem below also binds
    mergeable summaries. -/
structure ClosedSummary [DecidableEq Key]
    (semantics : Semantics Progress Key O) (Carrier : Type x) where
  summarize : List Key → Carrier
  decode : Carrier → Outcome Progress Key O → Outcome Progress Key O
  exact : ∀ keys outcome,
    decode (summarize keys) outcome = transform semantics keys outcome

/-- The collapse condition: batches with one summary are interchangeable
    inside every prefix, suffix, and start outcome. Exactness leaves a
    closed summary no room to distinguish what its carrier identified. -/
theorem summary_collapse [DecidableEq Key]
    {semantics : Semantics Progress Key O} {Carrier : Type x}
    (summary : ClosedSummary semantics Carrier)
    {left right : List Key}
    (identified : summary.summarize left = summary.summarize right)
    (before after : List Key) (outcome : Outcome Progress Key O) :
    transform semantics (before ++ left ++ after) outcome =
      transform semantics (before ++ right ++ after) outcome := by
  have expand : ∀ middle : List Key,
      transform semantics (before ++ middle ++ after) outcome =
        transform semantics after
          (transform semantics middle (transform semantics before outcome)) := by
    intro middle
    rw [transform_append, transform_append]
  rw [expand left, expand right,
    show transform semantics left (transform semantics before outcome) =
        summary.decode (summary.summarize left)
          (transform semantics before outcome) from
      (summary.exact _ _).symm,
    show transform semantics right (transform semantics before outcome) =
        summary.decode (summary.summarize right)
          (transform semantics before outcome) from
      (summary.exact _ _).symm,
    identified]

/-- Contrapositive currency: one distinguishing context refutes every
    closed summary that identifies the two batches. -/
theorem distinguishing_context_separates [DecidableEq Key]
    {semantics : Semantics Progress Key O} {Carrier : Type x}
    (summary : ClosedSummary semantics Carrier)
    {left right : List Key}
    (before after : List Key) (outcome : Outcome Progress Key O)
    (different :
      transform semantics (before ++ left ++ after) outcome ≠
        transform semantics (before ++ right ++ after) outcome) :
    summary.summarize left ≠ summary.summarize right := by
  intro identified
  exact different (summary_collapse summary identified before after outcome)

/-- A pairwise-distinguishable batch family embeds into the carrier, so
    the family's size lower-bounds every exact closed summary. -/
theorem summarize_injective_on_distinguishable [DecidableEq Key]
    {semantics : Semantics Progress Key O} {Carrier : Type x}
    (summary : ClosedSummary semantics Carrier)
    {Index : Type y} (family : Index → List Key)
    (distinguishable : ∀ i j, i ≠ j →
      ∃ before after outcome,
        transform semantics (before ++ family i ++ after) outcome ≠
          transform semantics (before ++ family j ++ after) outcome) :
    Function.Injective (fun index => summary.summarize (family index)) := by
  intro i j identified
  by_contra different
  obtain ⟨before, after, outcome, separates⟩ := distinguishable i j different
  exact distinguishing_context_separates summary before after outcome
    separates identified

/-- info: 'GuardedRelease.summary_collapse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms GuardedRelease.summary_collapse

/-- info: 'GuardedRelease.distinguishing_context_separates' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms GuardedRelease.distinguishing_context_separates

/-- info: 'GuardedRelease.summarize_injective_on_distinguishable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms GuardedRelease.summarize_injective_on_distinguishable

end GuardedRelease
