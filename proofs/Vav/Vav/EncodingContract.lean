import Vav.IndexedEncoding
import Vav.SubstitutionContract

/-! Canonical byte budgets at the extracted target representation. -/

namespace Vav

open Aeneas Aeneas.Std Result vav_core

/-- A byte-list specification; the Rust `String` printer remains outside extraction. -/
def targetCanonicalBytes : core.Term → List U8
  | .Literal value => Indexed.literalBytes value
  | .Parameter slot => [40#u8, 112#u8, 97#u8, 114#u8, 97#u8, 109#u8, 32#u8] ++
      Indexed.indexBytes slot.val ++ [41#u8]
  | .Choose condition yes no =>
      [40#u8, 98#u8, 114#u8, 97#u8, 110#u8, 99#u8, 104#u8, 32#u8] ++
      targetCanonicalBytes condition ++ [32#u8] ++ targetCanonicalBytes yes ++ [32#u8] ++
      targetCanonicalBytes no ++ [41#u8]

namespace Indexed

theorem Encodes.canonicalBytes_eq {arity : Nat} {lowered : core.Term}
    {indexed : Term arity} (encoding : Encodes lowered indexed) :
    targetCanonicalBytes lowered = indexed.canonicalBytes := by
  induction encoding with
  | literal | parameter => rfl
  | conditional _ _ _ ihc ihy ihn =>
      simp only [targetCanonicalBytes, Term.canonicalBytes, ihc, ihy, ihn]

theorem Encodes.encodingBytes_eq {arity : Nat} {lowered : core.Term}
    {indexed : Term arity} (encoding : Encodes lowered indexed) :
    (targetCanonicalBytes lowered).length = indexed.encodingBytes := by
  rw [encoding.canonicalBytes_eq, canonicalBytes_length]

/-- The premise binds the candidate to the canonical bytes of this particular output. -/
theorem lifted_output_bytes_iff {source target : Nat} (σ : Substitution source target)
    (condition : Term (source + 1)) (output : core.Term)
    (encoding : Encodes output (condition.substitute σ.lift))
    (bytes : Slice U8) (canonical : bytes.val = targetCanonicalBytes output) (bound : Nat) :
    bytes.length ≤ bound ↔
      condition.encodingBytesWith
        (Fin.cases 13 (fun slot => (σ slot).encodingBytes + 7 * (σ slot).parameterOccurrences)) ≤
        bound := by
  change bytes.val.length ≤ bound ↔ _
  rw [canonical, encoding.encodingBytes_eq, encodingBytes_lifted_substitute]

/-- Node, depth, and actual candidate-byte budgets remain independent. -/
theorem lifted_output_budgets_iff {source target : Nat} (σ : Substitution source target)
    (condition : Term (source + 1)) (output : core.Term)
    (encoding : Encodes output (condition.substitute σ.lift))
    (bytes : Slice U8) (canonical : bytes.val = targetCanonicalBytes output)
    (nodesBound depthBound bytesBound : Nat) :
    (targetNodes output ≤ nodesBound ∧ targetDepth output ≤ depthBound ∧
      bytes.length ≤ bytesBound) ↔
      ((condition.measureWith (Fin.cases Size.leaf (fun slot => (σ slot).measure))).nodes ≤
        nodesBound ∧
       (condition.measureWith (Fin.cases Size.leaf (fun slot => (σ slot).measure))).depth ≤
        depthBound ∧
       condition.encodingBytesWith
        (Fin.cases 13 (fun slot => (σ slot).encodingBytes + 7 * (σ slot).parameterOccurrences)) ≤
        bytesBound) := by
  rw [← and_assoc, lifted_output_bounds_iff σ condition output encoding,
    lifted_output_bytes_iff σ condition output encoding bytes canonical, and_assoc]

/-- A failed canonical preflight predicts the actual checker's size refusal before arity. -/
theorem lifted_canonical_oversized_refused {source target : Nat} (σ : Substitution source target)
    (condition : Term (source + 1)) (output : core.Term)
    (encoding : Encodes output (condition.substitute σ.lift))
    (bytes : Slice U8) (canonical : bytes.val = targetCanonicalBytes output)
    (oversized : 262144 < condition.encodingBytesWith
      (Fin.cases 13 (fun slot => (σ slot).encodingBytes + 7 * (σ slot).parameterOccurrences)))
    (scope arity : Usize) :
    check.validate output scope arity bytes =
      ok (.Err { kind := .ByteLimit, offset := 0#usize }) := by
  have bound : 262144 < bytes.length := by
    have := lifted_output_bytes_iff σ condition output encoding bytes canonical 262144
    omega
  exact Checker.oversized_refused output scope arity bytes (by scalar_tac)

end Indexed
end Vav

/-- info: 'Vav.targetCanonicalBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.targetCanonicalBytes

/-- info: 'Vav.Indexed.Encodes.canonicalBytes_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Indexed.Encodes.canonicalBytes_eq

/-- info: 'Vav.Indexed.Encodes.encodingBytes_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Indexed.Encodes.encodingBytes_eq

/-- info: 'Vav.Indexed.lifted_output_bytes_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Indexed.lifted_output_bytes_iff

/-- info: 'Vav.Indexed.lifted_output_budgets_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Indexed.lifted_output_budgets_iff

/-- info: 'Vav.Indexed.lifted_canonical_oversized_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Indexed.lifted_canonical_oversized_refused
