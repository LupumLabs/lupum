/- Conversation conservation for the generated bounded have-set codec. -/
import Pure.Prefix.Laws

open Aeneas Aeneas.Std

namespace pure.HaveSetCodec.Bounded

/-- Successful generated decodes threaded through one input and allowance.
    Each step consumes the exact tail and residual allowance returned by the
    previous step. -/
inductive Run : Std.U64 → Slice Std.U8 → List Value →
    Std.U64 → Slice Std.U8 → Prop where
  | nil (budget : Std.U64) (input : Slice Std.U8) :
      Run budget input [] budget input
  | cons {budget input value rest carried values remainder tail} :
      codec.decode budget input = some (value, rest, carried) →
      Run carried rest values remainder tail →
      Run budget input (value :: values) remainder tail

/-- Frame costs and the final residual allowance rebuild the initial
    allowance exactly. -/
theorem Run.traceExact {budget : Std.U64} {input : Slice Std.U8}
    {values : List Value} {remainder : Std.U64} {tail : Slice Std.U8}
    (run : Run budget input values remainder tail) :
    (values.map codec.cost).sum + remainder.val = budget.val := by
  induction run with
  | nil => simp
  | cons decoded _ ih =>
      have step := laws.conserve decoded
      simp only [List.map_cons, List.sum_cons]
      omega

/-- The shipped-codec conversation ledger. Session charges equal the semantic
    frame-cost total; the initial allowance funds the conversation with no
    external charge term. -/
theorem conversation {budget : Std.U64} {input : Slice Std.U8}
    {values : List Value} {remainder : Std.U64} {tail : Slice Std.U8}
    (run : Run budget input values remainder tail)
    (work finalPotential release initialPotential : Nat)
    (session : work + finalPotential + release =
      initialPotential + (values.map codec.cost).sum) :
    work + finalPotential + release + remainder.val =
      initialPotential + budget.val := by
  have frames := run.traceExact
  omega

/-- Semantic work is bounded by initial session potential plus allowance. -/
theorem conversation_work_le {budget : Std.U64} {input : Slice Std.U8}
    {values : List Value} {remainder : Std.U64} {tail : Slice Std.U8}
    (run : Run budget input values remainder tail)
    (work finalPotential release initialPotential : Nat)
    (session : work + finalPotential + release =
      initialPotential + (values.map codec.cost).sum) :
    work ≤ initialPotential + budget.val := by
  have ledger := conversation run work finalPotential release initialPotential
    session
  omega

/-- Released redundancy is bounded by initial session potential plus
    allowance. -/
theorem conversation_release_le {budget : Std.U64} {input : Slice Std.U8}
    {values : List Value} {remainder : Std.U64} {tail : Slice Std.U8}
    (run : Run budget input values remainder tail)
    (work finalPotential release initialPotential : Nat)
    (session : work + finalPotential + release =
      initialPotential + (values.map codec.cost).sum) :
    release ≤ initialPotential + budget.val := by
  have ledger := conversation run work finalPotential release initialPotential
    session
  omega

end pure.HaveSetCodec.Bounded

/-! The shipped conversation reaches only the bounded codec's existing axioms. -/

/-- info: 'pure.HaveSetCodec.Bounded.Run.traceExact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pure.HaveSetCodec.Bounded.Run.traceExact

/-- info: 'pure.HaveSetCodec.Bounded.conversation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pure.HaveSetCodec.Bounded.conversation

/-- info: 'pure.HaveSetCodec.Bounded.conversation_work_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pure.HaveSetCodec.Bounded.conversation_work_le

/-- info: 'pure.HaveSetCodec.Bounded.conversation_release_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pure.HaveSetCodec.Bounded.conversation_release_le
