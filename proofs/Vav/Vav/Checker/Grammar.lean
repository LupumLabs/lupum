import Vav.Types

namespace Vav.Checker

open Aeneas.Std

def IsWhitespace (byte : U8) : Prop :=
  byte = 32#u8 ∨ byte = 10#u8 ∨ byte = 13#u8 ∨ byte = 9#u8

def IsLowercase (byte : U8) : Prop :=
  97#u8 ≤ byte ∧ byte ≤ 122#u8

/-- A half-open interval in the original bytes, independent of scanner execution. -/
structure ByteSpan (accept : U8 → Prop) (bytes : List U8) (start finish : Nat) : Prop where
  lower : start ≤ finish
  upper : finish ≤ bytes.length
  inside : ∀ index, start ≤ index → (bound : index < finish) →
    accept (bytes[index]'(bound.trans_le upper))

/-- The interval ends at the first rejected byte or at end of input. -/
structure MaximalRun (accept : U8 → Prop) (bytes : List U8) (start finish : Nat) : Prop
    extends ByteSpan accept bytes start finish where
  stopped : ∀ bound : finish < bytes.length, ¬accept (bytes[finish]'bound)

theorem MaximalRun.unique {accept : U8 → Prop} {bytes : List U8} {start left right : Nat}
    (first : MaximalRun accept bytes start left)
    (second : MaximalRun accept bytes start right) : left = right := by
  by_contra different
  rcases lt_or_gt_of_ne different with earlier | later
  · exact first.stopped (earlier.trans_le second.upper)
      (second.inside left first.lower earlier)
  · exact second.stopped (later.trans_le first.upper)
      (first.inside right second.lower later)

def Separated (bytes : List U8) (previous start : Nat) (expected : List U8) : Prop :=
  previous < start ∨ start = 0 ∨ bytes[start - 1]? = some 40#u8 ∨ expected = [41#u8]

structure AtomSpan (bytes : List U8) (start finish : Nat) (expected : List U8) : Prop where
  positive : start < finish
  bounded : finish ≤ bytes.length
  text : bytes.slice start finish = expected
  shape : (finish = start + 1 ∧
      (bytes[start]? = some 40#u8 ∨ bytes[start]? = some 41#u8)) ∨
    MaximalRun IsLowercase bytes start finish

def Lexes (bytes : List U8) (previous : Nat) (expected : List U8) (finish : Nat) : Prop :=
  ∃ start, MaximalRun IsWhitespace bytes previous start ∧
    Separated bytes previous start expected ∧ AtomSpan bytes start finish expected

theorem Lexes.bounds {bytes expected : List U8} {previous finish : Nat}
    (spelling : Lexes bytes previous expected finish) :
    previous < finish ∧ finish ≤ bytes.length := by
  obtain ⟨_, whitespace, _, atom⟩ := spelling
  exact ⟨whitespace.lower.trans_lt atom.positive, atom.bounded⟩

def LiteralSpells (bytes : List U8) (start : Nat) (value : Bool) (finish : Nat) : Prop :=
  ∃ afterOpen afterName afterValue,
    Lexes bytes start [40#u8] afterOpen ∧
    Lexes bytes afterOpen [108#u8, 105#u8, 116#u8] afterName ∧
    Lexes bytes afterName
      (if value then [116#u8, 114#u8, 117#u8, 101#u8]
       else [102#u8, 97#u8, 108#u8, 115#u8, 101#u8]) afterValue ∧
    Lexes bytes afterValue [41#u8] finish

def IndexPrefix (bytes : List U8) (start : Nat) : Nat → Nat → Prop
  | 0, finish => finish = start
  | count + 1, finish => ∃ afterOpen afterSucc,
      Lexes bytes start [40#u8] afterOpen ∧
      Lexes bytes afterOpen [102#u8, 115#u8, 117#u8, 99#u8] afterSucc ∧
      IndexPrefix bytes afterSucc count finish

def IndexSuffix (bytes : List U8) (start : Nat) : Nat → Nat → Prop
  | 0, finish => finish = start
  | count + 1, finish => ∃ afterClose,
      Lexes bytes start [41#u8] afterClose ∧ IndexSuffix bytes afterClose count finish

theorem IndexSuffix.snoc {bytes : List U8} {start count middle finish : Nat}
    (suffix : IndexSuffix bytes start count middle)
    (closed : Lexes bytes middle [41#u8] finish) : IndexSuffix bytes start (count + 1) finish := by
  induction count generalizing start with
  | zero =>
      simp only [IndexSuffix] at suffix
      subst middle
      exact ⟨finish, closed, rfl⟩
  | succ count ih =>
      obtain ⟨first, closing, rest⟩ := suffix
      exact ⟨first, closing, ih rest⟩

def IndexSpells (bytes : List U8) (start index finish : Nat) : Prop :=
  ∃ afterPrefix afterZero,
    IndexPrefix bytes start index afterPrefix ∧
    Lexes bytes afterPrefix [102#u8, 122#u8, 101#u8, 114#u8, 111#u8] afterZero ∧
    IndexSuffix bytes afterZero index finish

def ParameterSpells (bytes : List U8) (start index finish : Nat) : Prop :=
  ∃ afterOpen afterName afterIndex,
    Lexes bytes start [40#u8] afterOpen ∧
    Lexes bytes afterOpen [112#u8, 97#u8, 114#u8, 97#u8, 109#u8] afterName ∧
    IndexSpells bytes afterName index afterIndex ∧
    Lexes bytes afterIndex [41#u8] finish

def TermSpells (bytes : List U8) (start : Nat) : vav_core.core.Term → Nat → Prop
  | .Literal value, finish => LiteralSpells bytes start value finish
  | .Parameter index, finish => ParameterSpells bytes start index.val finish
  | .Choose condition yes no, finish =>
      ∃ afterOpen afterName afterCondition afterYes afterNo,
        Lexes bytes start [40#u8] afterOpen ∧
        Lexes bytes afterOpen [98#u8, 114#u8, 97#u8, 110#u8, 99#u8, 104#u8] afterName ∧
        TermSpells bytes afterName condition afterCondition ∧
        TermSpells bytes afterCondition yes afterYes ∧
        TermSpells bytes afterYes no afterNo ∧
        Lexes bytes afterNo [41#u8] finish

end Vav.Checker

/-- info: 'Vav.Checker.MaximalRun.unique' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.Checker.MaximalRun.unique

/-- info: 'Vav.Checker.Lexes.bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Checker.Lexes.bounds

/-- info: 'Vav.Checker.IndexSuffix.snoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Checker.IndexSuffix.snoc
