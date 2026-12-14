import Vav.Indexed
import Vav.Checker.Term

namespace Vav.Checker

open Aeneas.Std vav_core

variable {arity : Nat} {term : core.Term}

def IndexedSpells (bytes : List U8) (start : Nat) : Indexed.Term arity → Nat → Prop
  | .lit value, finish => LiteralSpells bytes start value finish
  | .param slot, finish => ParameterSpells bytes start slot.val finish
  | .branch condition yes no, finish =>
      ∃ afterOpen afterName afterCondition afterYes afterNo,
        Lexes bytes start [40#u8] afterOpen ∧
        Lexes bytes afterOpen [98#u8, 114#u8, 97#u8, 110#u8, 99#u8, 104#u8] afterName ∧
        IndexedSpells bytes afterName condition afterCondition ∧
        IndexedSpells bytes afterCondition yes afterYes ∧
        IndexedSpells bytes afterYes no afterNo ∧
        Lexes bytes afterNo [41#u8] finish

theorem encoded_spelling {indexed : Indexed.Term arity} (encoding : Indexed.Encodes term indexed)
    (bytes : List U8) (start finish : Nat) :
    TermSpells bytes start term finish ↔ IndexedSpells bytes start indexed finish := by
  induction encoding generalizing start finish with
  | literal => rfl
  | parameter => rfl
  | conditional _ _ _ ihc ihy ihn =>
      simp only [TermSpells, IndexedSpells, ihc, ihy, ihn]

theorem validate_indexed_iff (scope arity : Usize) {indexed : Indexed.Term scope.val}
    (encoding : Indexed.Encodes term indexed) (bytes : Slice U8) :
    check.validate term scope arity bytes = .ok (.Ok ()) ↔
      Slice.len bytes ≤ 262144#usize ∧ arity = scope ∧
      ∃ parsed, IndexedSpells bytes.val 0 indexed parsed ∧
        MaximalRun IsWhitespace bytes.val parsed bytes.length := by
  simp only [validate_term_iff, encoded_spelling encoding]

end Vav.Checker

/-- info: 'Vav.Checker.encoded_spelling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Checker.encoded_spelling

/-- info: 'Vav.Checker.validate_indexed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Checker.validate_indexed_iff
