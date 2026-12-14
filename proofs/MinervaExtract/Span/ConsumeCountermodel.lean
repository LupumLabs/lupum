import Span.Consume

/-!
The existential round-trip law does not select a particular remainder.
This finite model prevents later API work from silently strengthening it.
-/

namespace MinervaExtract.ConsumingPrefixCodec.ExistentialBoundary

universe u v

variable {Symbol : Type u} {Value : Type v}

/-- Boolean disjunction written as an additive budget. -/
inductive Budget where
  | empty
  | full
  deriving DecidableEq

instance : Add Budget where
  add left right :=
    match left with
    | .empty => right
    | .full => .full

/-- Exact selection asks for the caller's fit witness, not merely some witness. -/
def ChosenRemainderComplete [Add Budget]
    (codec : Codec Symbol Value Budget) : Prop :=
  ∀ {value tail remainder}, codec.static value →
    codec.decode (codec.cost value + remainder)
        (codec.encode value ++ tail) = some (value, tail, remainder)

/-- A lawful codec may choose one of two indistinguishable fit witnesses. -/
def codec : Codec Unit Unit Budget where
  encode _ := [()]
  decode budget input :=
    match budget, input with
    | .full, _ :: tail => some ((), tail, .empty)
    | _, _ => none
  static _ := True
  cost _ := .full

theorem codec_laws : Laws codec := by
  constructor
  · rintro q value tail ⟨_, remainder, hfit⟩
    cases q <;> simp [codec] at hfit ⊢
  · rintro q input value tail remainder h
    cases q <;> cases input <;> simp [codec] at h ⊢
    exact h.1
  · rintro q input value tail remainder h
    trivial
  · rintro q input value tail remainder h
    cases q <;> cases input <;> simp [codec] at h ⊢
    rw [← h.2]
    rfl

/-- The four laws do not imply exact selection of the fit witness. -/
theorem laws_without_chosen_remainder :
    Laws codec ∧ ¬ ChosenRemainderComplete codec := by
  refine ⟨codec_laws, ?_⟩
  intro complete
  have selected := complete (value := ()) (tail := [])
    (remainder := .full) trivial
  simp [codec] at selected

end MinervaExtract.ConsumingPrefixCodec.ExistentialBoundary

/-! The countermodel introduces no choice or admitted theorem. -/

/-- info: 'MinervaExtract.ConsumingPrefixCodec.ExistentialBoundary.codec_laws' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ConsumingPrefixCodec.ExistentialBoundary.codec_laws

/-- info: 'MinervaExtract.ConsumingPrefixCodec.ExistentialBoundary.laws_without_chosen_remainder' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ConsumingPrefixCodec.ExistentialBoundary.laws_without_chosen_remainder
