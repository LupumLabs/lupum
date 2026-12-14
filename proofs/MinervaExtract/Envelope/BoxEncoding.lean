/- A full finite box represented by generated constructor histories. The key
injection and machine bounds are explicit; zero coordinates remain sparse. -/
import Envelope.Certified
import VersionVector.Preservation
import VersionVector.Denotation

open Aeneas Aeneas.Std Result
open MinervaOrder.SignedEnvelope

namespace Envelope.BoxEncoding
open VersionVector
abbrev Vector := minerva.metis.version_vector.VersionVector

variable {n : ℕ} {h : Fin n → ℕ}

def value (bound : ∀ i, h i < 2 ^ 64) (x : Box h) (i : Fin n) : Std.U64 :=
  UScalar.ofNatCore (x.1 i) (lt_of_le_of_lt (x.2 i) (bound i))

/-- A finite generated-observe construction, written by its proved pure result. -/
def build (keys : Fin n → Key) (bound : ∀ i, h i < 2 ^ 64) (x : Box h) :
    List (Fin n) → Vector
  | [] => ⟨⟨[]⟩⟩
  | i :: w => ⟨⟨observePure (keys i) (value bound x i) (build keys bound x w).counters.entries⟩⟩

/-- Every encoding is obtained through the actual generated constructor/observe roots. -/
theorem build_reachable (keys : Fin n → Key) (bound : ∀ i, h i < 2 ^ 64)
    (x : Box h) (w : List (Fin n)) : Wire.ConstructorReachable (build keys bound x w) := by
  induction w with
  | nil => exact .new rfl
  | cons i w ih =>
    apply Wire.ConstructorReachable.observe ih
    exact observe_eq_pure _ _ _

/-- Each coordinate is present exactly when selected, and retains its specified value. -/
theorem build_denotes (keys : Fin n → Key) (injective : Function.Injective keys)
    (bound : ∀ i, h i < 2 ^ 64) (x : Box h) (w : List (Fin n)) (i : Fin n) :
    denoteNat (build keys bound x w).counters.entries (keys i) =
      if i ∈ w then x.1 i else 0 := by
  induction w with
  | nil => simp [build, denoteNat]
  | cons j w ih =>
    change denoteNat (observePure (keys j) (value bound x j)
      (build keys bound x w).counters.entries) (keys i) = _
    rw [denote_observePure _ _ _ (Wire.constructorReachable_wellFormed _
      (build_reachable keys bound x w)).2, ih]
    have hk : (keys j).val = (keys i).val ↔ j = i := by
      constructor
      · intro hv
        apply injective
        exact UScalar.eq_of_val_eq hv
      · rintro rfl; rfl
    by_cases he : j = i
    · subst j
      simp [value, UScalar.ofNatCore_val_eq]
      split_ifs <;> omega
    · have hn := mt hk.mp he
      simp [hn, Ne.symm he]

/-- The entire box is encoded, independently of the caller's reachable states. -/
def encode (keys : Fin n → Key) (bound : ∀ i, h i < 2 ^ 64) (x : Box h) : Vector :=
  build keys bound x (List.finRange n)

/-- All initial representation premises are discharged by explicit key and width bounds. -/
theorem encode_represents (keys : Fin n → Key) (injective : Function.Injective keys)
    (bound : ∀ i, h i < 2 ^ 64) (x : Box h) :
    Certified.RepresentsBox keys (encode keys bound x) x := by
  intro i
  simpa [encode] using build_denotes keys injective bound x (List.finRange n) i

/-- The full-box encoding also satisfies the actual canonical collection invariant. -/
theorem encode_wellFormed (keys : Fin n → Key) (bound : ∀ i, h i < 2 ^ 64) (x : Box h) :
    Wire.EncoderWellFormed (encode keys bound x) :=
  Wire.constructorReachable_wellFormed _ (build_reachable keys bound x _)

/-- info: 'Envelope.BoxEncoding.build_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.BoxEncoding.build_reachable

/-- info: 'Envelope.BoxEncoding.build_denotes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.BoxEncoding.build_denotes

/-- info: 'Envelope.BoxEncoding.encode_represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.BoxEncoding.encode_represents

/-- info: 'Envelope.BoxEncoding.encode_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Envelope.BoxEncoding.encode_wellFormed

end Envelope.BoxEncoding
