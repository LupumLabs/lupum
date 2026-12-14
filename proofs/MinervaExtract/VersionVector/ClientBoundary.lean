/- Client-boundary closure for `VersionVector`.

   `SessionReachable` is a mechanized client model: it quantifies over every
   finite interaction sequence with the exported producer surface. A session
   ledger lists the vectors a client holds; each constructor is one exported
   call, and decode steps admit arbitrary caller bytes. The generic reads
   enter through their schedule models at an arbitrary yield sequence, so
   the model covers every finite iterator trace.

   The kernel checks everything from the model inward. The correspondence
   between safe Rust clients and this model is the named encapsulation
   premise of the governed claim; the marcellus gate guards its syntactic
   preconditions. No theorem here quantifies over Rust source. -/
import VersionVector.Reachability

open Aeneas Aeneas.Std Result ControlFlow Error WP
open minerva

namespace VersionVector.Wire

/-- Session ledgers a model client can reach: every finite interaction with
    the exported surface, starting from nothing. A ledger lists held
    vectors; `select` re-lists any of them, so dropping, duplication (shared
    references), and reordering are all client moves. Producer steps keep
    the operand ledger whole, which over-approximates `&mut self` receivers:
    a Rust client retains a consumed receiver only through `clone`, and a
    larger ledger only widens the claim. Decode steps take arbitrary bytes;
    schedule steps take arbitrary yield sequences. -/
inductive SessionReachable : List Vector → Prop where
  | empty : SessionReachable []
  | select {held sub : List Vector} (session : SessionReachable held)
      (selects : sub ⊆ held) : SessionReachable sub
  | new {held : List Vector} {vector : Vector}
      (session : SessionReachable held) (step :
      minerva.metis.version_vector.version_vector_new_extraction_root =
        ok vector) :
      SessionReachable (vector :: held)
  | default {held : List Vector} {vector : Vector}
      (session : SessionReachable held) (step :
      minerva.metis.version_vector.version_vector_default_extraction_root =
        ok vector) :
      SessionReachable (vector :: held)
  | decodePrefix {held : List Vector} {bytes tail : Slice Std.U8}
      {vector : Vector} (session : SessionReachable held) (step :
      minerva.metis.version_vector.wire.VersionVector.from_prefix bytes =
        ok (core.result.Result.Ok (vector, tail))) :
      SessionReachable (vector :: held)
  | decodeBytes {held : List Vector} {bytes : Slice Std.U8} {vector : Vector}
      (session : SessionReachable held) (step :
      minerva.metis.version_vector.wire.version_vector_decoder_extraction_root
          bytes = ok (core.result.Result.Ok vector)) :
      SessionReachable (vector :: held)
  | clone {held : List Vector} {before after : Vector}
      (session : SessionReachable held) (holds : before ∈ held) (step :
      minerva.metis.version_vector.version_vector_clone_extraction_root
          before = ok after) :
      SessionReachable (after :: held)
  | increment {held : List Vector} {before after : Vector} {station : Key}
      {counter : Value}
      (session : SessionReachable held) (holds : before ∈ held) (step :
      minerva.metis.version_vector.version_vector_increment_extraction_root
          before station = ok (after, counter)) :
      SessionReachable (after :: held)
  | observe {held : List Vector} {before after : Vector} {station : Key}
      {counter : Value}
      (session : SessionReachable held) (holds : before ∈ held) (step :
      minerva.metis.version_vector.version_vector_observe_extraction_root
          before station counter = ok after) :
      SessionReachable (after :: held)
  | merge {held : List Vector} {left right merged : Vector}
      (session : SessionReachable held)
      (holdsLeft : left ∈ held) (holdsRight : right ∈ held) (step :
      minerva.metis.version_vector.lattice.version_vector_merge_extraction_root
          left right = ok merged) :
      SessionReachable (merged :: held)
  | meet {held : List Vector} {left right met : Vector}
      (session : SessionReachable held)
      (holdsLeft : left ∈ held) (holdsRight : right ∈ held) (step :
      minerva.metis.version_vector.lattice.version_vector_meet_extraction_root
          left right = ok met) :
      SessionReachable (met :: held)
  | difference {held : List Vector} {left right owed : Vector}
      (session : SessionReachable held)
      (holdsLeft : left ∈ held) (holdsRight : right ∈ held) (step :
      minerva.metis.version_vector.lattice.version_vector_difference_extraction_root
          left right = ok owed) :
      SessionReachable (owed :: held)
  | restrict {held : List Vector} {vector result : Vector}
      {schedule : List Key}
      (session : SessionReachable held) (holds : vector ∈ held) (run :
      restrictSchedule vector schedule = ok result) :
      SessionReachable (result :: held)
  | glue {held : List Vector} {left right merged : Vector}
      {overlap : List Key}
      (session : SessionReachable held)
      (holdsLeft : left ∈ held) (holdsRight : right ∈ held) (run :
      glueSchedule left right overlap = ok (.glued merged)) :
      SessionReachable (merged :: held)

/-- Every vector a model client holds carries production provenance. The
    `restrict` case never consumes its receiver's membership: restriction
    results are reachable for arbitrary receivers, because the schedule
    model rebuilds through the constructor kernel alone. -/
theorem sessionReachable_held {held : List Vector}
    (session : SessionReachable held) :
    ∀ vector ∈ held, ProductionReachable vector := by
  induction session with
  | empty =>
      intro vector membership
      simp at membership
  | select _ selects ih =>
      intro vector membership
      exact ih vector (selects membership)
  | @new held vector _ step ih =>
      intro queried membership
      rcases List.mem_cons.mp membership with head | inHeld
      · exact head ▸ .new step
      · exact ih queried inHeld
  | @default held vector _ step ih =>
      intro queried membership
      rcases List.mem_cons.mp membership with head | inHeld
      · exact head ▸ .default step
      · exact ih queried inHeld
  | @decodePrefix held bytes tail vector _ step ih =>
      intro queried membership
      rcases List.mem_cons.mp membership with head | inHeld
      · exact head ▸ .decodePrefix step
      · exact ih queried inHeld
  | @decodeBytes held bytes vector _ step ih =>
      intro queried membership
      rcases List.mem_cons.mp membership with head | inHeld
      · exact head ▸ .decodeBytes step
      · exact ih queried inHeld
  | @clone held before after _ holds step ih =>
      intro queried membership
      rcases List.mem_cons.mp membership with head | inHeld
      · exact head ▸ .cloned (ih before holds) step
      · exact ih queried inHeld
  | @increment held before after station counter _ holds step ih =>
      intro queried membership
      rcases List.mem_cons.mp membership with head | inHeld
      · exact head ▸ .increment (ih before holds) step
      · exact ih queried inHeld
  | @observe held before after station counter _ holds step ih =>
      intro queried membership
      rcases List.mem_cons.mp membership with head | inHeld
      · exact head ▸ .observe (ih before holds) step
      · exact ih queried inHeld
  | @merge held left right merged _ holdsLeft holdsRight step ih =>
      intro queried membership
      rcases List.mem_cons.mp membership with head | inHeld
      · exact head ▸ .merge (ih left holdsLeft) (ih right holdsRight) step
      · exact ih queried inHeld
  | @meet held left right met _ holdsLeft holdsRight step ih =>
      intro queried membership
      rcases List.mem_cons.mp membership with head | inHeld
      · exact head ▸ .meet (ih left holdsLeft) (ih right holdsRight) step
      · exact ih queried inHeld
  | @difference held left right owed _ holdsLeft holdsRight step ih =>
      intro queried membership
      rcases List.mem_cons.mp membership with head | inHeld
      · exact head ▸ .difference (ih left holdsLeft) (ih right holdsRight) step
      · exact ih queried inHeld
  | @restrict held vector result schedule _ holds run ih =>
      intro queried membership
      rcases List.mem_cons.mp membership with head | inHeld
      · exact head ▸ restrictSchedule_production vector schedule run
      · exact ih queried inHeld
  | @glue held left right merged overlap _ holdsLeft holdsRight run ih =>
      intro queried membership
      rcases List.mem_cons.mp membership with head | inHeld
      · exact head ▸ glueSchedule_success_production left right overlap
          (ih left holdsLeft) (ih right holdsRight) run
      · exact ih queried inHeld

/-- The client-boundary invariant theorem: every vector any model client can
    ever hold satisfies the semantic encoder invariant. -/
theorem sessionReachable_wellFormed {held : List Vector}
    (session : SessionReachable held) :
    ∀ vector ∈ held, EncoderWellFormed vector :=
  fun vector membership =>
    productionReachable_wellFormed vector
      (sessionReachable_held session vector membership)

/-- A held vector with the independent wire bound is accepted in full by the
    generated prefix parser after a successful production encode. -/
theorem sessionReachable_prefix_round_trip {held : List Vector}
    (session : SessionReachable held) {vector : Vector} (holds : vector ∈ held)
    (representable : EncoderRepresentable vector) :
    minerva.metis.version_vector.wire.version_vector_encoder_extraction_root
        vector
      ⦃ encoded =>
        match encoded with
        | core.result.Result.Ok bytes =>
            minerva.metis.version_vector.wire.VersionVector.from_prefix
                (vecSlice bytes)
              ⦃ decoded => decoded =
                core.result.Result.Ok (vector, emptySlice) ⦄
        | core.result.Result.Err _ => False ⦄ :=
  productionReachable_prefix_round_trip vector
    (sessionReachable_held session vector holds) representable

/-- A held vector with the independent wire bound round-trips through the
    whole-frame production codec. -/
theorem sessionReachable_round_trip {held : List Vector}
    (session : SessionReachable held) {vector : Vector} (holds : vector ∈ held)
    (representable : EncoderRepresentable vector) :
    minerva.metis.version_vector.wire.version_vector_encoder_extraction_root
        vector
      ⦃ encoded =>
        match encoded with
        | core.result.Result.Ok bytes =>
            minerva.metis.version_vector.wire.version_vector_decoder_extraction_root
                (vecSlice bytes)
              ⦃ decoded => decoded = core.result.Result.Ok vector ⦄
        | core.result.Result.Err _ => False ⦄ :=
  productionReachable_round_trip vector
    (sessionReachable_held session vector holds) representable

/-- info: 'VersionVector.Wire.sessionReachable_held' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.sessionReachable_held

/-- info: 'VersionVector.Wire.sessionReachable_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.sessionReachable_wellFormed

/-- info: 'VersionVector.Wire.sessionReachable_prefix_round_trip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.sessionReachable_prefix_round_trip

/-- info: 'VersionVector.Wire.sessionReachable_round_trip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms VersionVector.Wire.sessionReachable_round_trip

end VersionVector.Wire
