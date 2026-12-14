import Vav.IndexedGrowth

/-! Canonical byte costs, including the index growth caused by witness lifting. -/

namespace Vav.Indexed

open Aeneas.Std

def literalBytes (value : Bool) : List U8 :=
  [40#u8, 108#u8, 105#u8, 116#u8, 32#u8] ++
    (if value then [116#u8, 114#u8, 117#u8, 101#u8]
     else [102#u8, 97#u8, 108#u8, 115#u8, 101#u8]) ++ [41#u8]

def indexBytes : Nat → List U8
  | 0 => [102#u8, 122#u8, 101#u8, 114#u8, 111#u8]
  | slot + 1 => [40#u8, 102#u8, 115#u8, 117#u8, 99#u8, 32#u8] ++
      indexBytes slot ++ [41#u8]

def Term.canonicalBytes {arity : Nat} : Term arity → List U8
  | .lit value => literalBytes value
  | .param slot => [40#u8, 112#u8, 97#u8, 114#u8, 97#u8, 109#u8, 32#u8] ++
      indexBytes slot.val ++ [41#u8]
  | .branch condition yes no =>
      [40#u8, 98#u8, 114#u8, 97#u8, 110#u8, 99#u8, 104#u8, 32#u8] ++
      condition.canonicalBytes ++ [32#u8] ++ yes.canonicalBytes ++ [32#u8] ++
      no.canonicalBytes ++ [41#u8]

/-- Each occurrence contributes the complete replacement encoding. -/
def Term.encodingBytesWith {arity : Nat} (weights : Fin arity → Nat) : Term arity → Nat
  | .lit value => if value then 10 else 11
  | .param slot => weights slot
  | .branch condition yes no =>
      11 + condition.encodingBytesWith weights + yes.encodingBytesWith weights +
        no.encodingBytesWith weights

def Term.encodingBytes {arity : Nat} (term : Term arity) : Nat :=
  term.encodingBytesWith (fun slot => 13 + 7 * slot.val)

def Term.parameterOccurrences {arity : Nat} : Term arity → Nat
  | .lit _ => 0
  | .param _ => 1
  | .branch condition yes no =>
      condition.parameterOccurrences + yes.parameterOccurrences + no.parameterOccurrences

theorem indexBytes_length (slot : Nat) : (indexBytes slot).length = 5 + 7 * slot := by
  induction slot with
  | zero => rfl
  | succ slot ih => simp [indexBytes, ih, Nat.mul_add]; omega

theorem canonicalBytes_length {arity : Nat} (term : Term arity) :
    term.canonicalBytes.length = term.encodingBytes := by
  induction term with
  | lit value => cases value <;> rfl
  | param slot => simp [Term.canonicalBytes, indexBytes_length, Term.encodingBytes,
      Term.encodingBytesWith]; omega
  | branch condition yes no ihc ihy ihn =>
      simp only [Term.canonicalBytes, List.length_append, List.length_cons,
        List.length_nil, ihc, ihy, ihn, Term.encodingBytes, Term.encodingBytesWith]
      omega

theorem encodingBytesWith_substitute {source target : Nat} (σ : Substitution source target)
    (weights : Fin target → Nat) (term : Term source) :
    (term.substitute σ).encodingBytesWith weights =
      term.encodingBytesWith (fun slot => (σ slot).encodingBytesWith weights) := by
  induction term with
  | lit | param => rfl
  | branch condition yes no ihc ihy ihn =>
      simp only [Term.substitute, Term.encodingBytesWith, ihc, ihy, ihn]

theorem encodingBytes_substitute {source target : Nat} (σ : Substitution source target)
    (term : Term source) :
    (term.substitute σ).encodingBytes =
      term.encodingBytesWith (fun slot => (σ slot).encodingBytes) :=
  encodingBytesWith_substitute σ _ term

theorem encodingBytesWith_add {arity : Nat} (weights : Fin arity → Nat)
    (extra : Nat) (term : Term arity) :
    term.encodingBytesWith (fun slot => weights slot + extra) =
      term.encodingBytesWith weights + extra * term.parameterOccurrences := by
  induction term with
  | lit value => cases value <;> rfl
  | param slot => simp [Term.encodingBytesWith, Term.parameterOccurrences]
  | branch condition yes no ihc ihy ihn =>
      simp only [Term.encodingBytesWith, Term.parameterOccurrences, ihc, ihy, ihn,
        Nat.mul_add]
      omega

/-- Reserving slot zero adds one `fsuc` wrapper per parameter occurrence. -/
theorem encodingBytes_shift {arity : Nat} (term : Term arity) :
    (term.substitute (fun slot => .param slot.succ)).encodingBytes =
      term.encodingBytes + 7 * term.parameterOccurrences := by
  rw [encodingBytes_substitute]
  change term.encodingBytesWith (fun slot => 13 + 7 * (slot.val + 1)) = _
  simp only [Nat.mul_add, Nat.mul_one]
  exact encodingBytesWith_add _ 7 term

theorem encodingBytes_lift {source target : Nat} (σ : Substitution source target) :
    (fun slot => (σ.lift slot).encodingBytes) =
      Fin.cases 13 (fun slot => (σ slot).encodingBytes + 7 * (σ slot).parameterOccurrences) := by
  funext slot
  refine Fin.cases rfl (fun tail => ?_) slot
  exact encodingBytes_shift (σ tail)

theorem encodingBytes_lifted_substitute {source target : Nat} (σ : Substitution source target)
    (condition : Term (source + 1)) :
    (condition.substitute σ.lift).encodingBytes =
      condition.encodingBytesWith
        (Fin.cases 13 (fun slot => (σ slot).encodingBytes + 7 * (σ slot).parameterOccurrences)) := by
  rw [encodingBytes_substitute, encodingBytes_lift]

theorem canonicalBytes_lifted_length {source target : Nat} (σ : Substitution source target)
    (condition : Term (source + 1)) :
    (condition.substitute σ.lift).canonicalBytes.length =
      condition.encodingBytesWith
        (Fin.cases 13 (fun slot => (σ slot).encodingBytes + 7 * (σ slot).parameterOccurrences)) := by
  rw [canonicalBytes_length, encodingBytes_lifted_substitute]

end Vav.Indexed

/-- info: 'Vav.Indexed.literalBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Indexed.literalBytes

/-- info: 'Vav.Indexed.indexBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Indexed.indexBytes

/-- info: 'Vav.Indexed.Term.canonicalBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Indexed.Term.canonicalBytes

/-- info: 'Vav.Indexed.Term.encodingBytesWith' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.Indexed.Term.encodingBytesWith

/-- info: 'Vav.Indexed.Term.encodingBytes' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.Indexed.Term.encodingBytes

/-- info: 'Vav.Indexed.Term.parameterOccurrences' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.Indexed.Term.parameterOccurrences

/-- info: 'Vav.Indexed.indexBytes_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Indexed.indexBytes_length

/-- info: 'Vav.Indexed.canonicalBytes_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Indexed.canonicalBytes_length

/-- info: 'Vav.Indexed.encodingBytesWith_substitute' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Indexed.encodingBytesWith_substitute

/-- info: 'Vav.Indexed.encodingBytes_substitute' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Indexed.encodingBytes_substitute

/-- info: 'Vav.Indexed.encodingBytesWith_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Indexed.encodingBytesWith_add

/-- info: 'Vav.Indexed.encodingBytes_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Indexed.encodingBytes_shift

/-- info: 'Vav.Indexed.encodingBytes_lift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Indexed.encodingBytes_lift

/-- info: 'Vav.Indexed.encodingBytes_lifted_substitute' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Indexed.encodingBytes_lifted_substitute

/-- info: 'Vav.Indexed.canonicalBytes_lifted_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Indexed.canonicalBytes_lifted_length
