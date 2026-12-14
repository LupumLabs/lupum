import Vav.Contract

namespace Vav.ContractExamples

open Aeneas Aeneas.Std Result vav_core

private def source : core.Expression := .Not (.Parameter 0#usize)

private def target : core.Term :=
  .Choose (.Parameter 0#usize) (.Literal false) (.Literal true)

private def indexed : Indexed.Term 1 :=
  .branch (.param ⟨0, by decide⟩) (.lit false) (.lit true)

/-- Arbitrary bytes remain indexed by the actual checker success, including whitespace. -/
private def checked (bytes : Slice U8)
    (accepted : check.validate target 1#usize 1#usize bytes = ok (.Ok ())) :
    CheckedLowering source ⟨1, by decide⟩ target 1#usize bytes :=
  CheckedLowering.ofResults source ⟨1, by decide⟩ target 1#usize bytes
    (by simp [source, sourceScoped])
    (by simp [source, target, core.lower]) accepted

example (bytes : Slice U8)
    (accepted : check.validate target 1#usize 1#usize bytes = ok (.Ok ())) :
    (checked bytes accepted).indexed = indexed := rfl

private def Tagged (term : Indexed.Term 1) : Type := { _tag : Nat // term = indexed }

private def tagged (bytes : Slice U8)
    (accepted : check.validate target 1#usize 1#usize bytes = ok (.Ok ()))
    (tag : Nat) : Tagged (checked bytes accepted).indexed := ⟨tag, rfl⟩

example (bytes : Slice U8)
    (accepted : check.validate target 1#usize 1#usize bytes = ok (.Ok ())) (tag : Nat) :
    (tagged bytes accepted tag).val = tag := rfl

example (bytes : Slice U8)
    (first second : CheckedLowering source ⟨1, by decide⟩ target 1#usize bytes)
    (witness : Tagged first.indexed) :
    (second.transport first Tagged (first.transport second Tagged witness)).val = witness.val := by
  rw [CheckedLowering.transport_roundtrip]

example (bytes : Slice U8) :
    ¬ Nonempty (CheckedLowering (.Literal true) ⟨0, by decide⟩ (.Literal false) 0#usize bytes) := by
  rintro ⟨checked⟩
  have returned := checked.lowered
  simp [core.lower] at returned

example (bytes : Slice U8) :
    ¬ Nonempty (CheckedLowering source ⟨1, by decide⟩ target 2#usize bytes) := by
  rintro ⟨checked⟩
  have arity := checked.arity_eq
  scalar_tac

example (bytes : Slice U8) :
    ¬ Nonempty (CheckedLowering (.Parameter 1#usize) ⟨1, by decide⟩
      (.Parameter 1#usize) 1#usize bytes) := by
  rintro ⟨checked⟩
  have inScope := checked.source_scoped
  simp only [sourceScoped] at inScope
  scalar_tac

example (bytes : Slice U8) (error : check.EncodingError)
    (refused : check.validate target 1#usize 1#usize bytes = ok (.Err error)) :
    ¬ Nonempty (CheckedLowering source ⟨1, by decide⟩ target 1#usize bytes) := by
  rintro ⟨checked⟩
  have accepted := checked.accepted
  change check.validate target 1#usize 1#usize bytes = ok (.Ok ()) at accepted
  rw [refused] at accepted
  cases accepted

end Vav.ContractExamples
