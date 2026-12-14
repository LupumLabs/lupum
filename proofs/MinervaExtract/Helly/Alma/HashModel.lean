import Aeneas

/-! Input transcripts for the extracted BLAKE3 calls. Native cryptographic adequacy
is separate; every digest interpretation is an explicit parameter. -/

open Aeneas Aeneas.Std Result

namespace Helly.Alma

abbrev Digest := List Std.U8 → Array Std.U8 32#usize

end Helly.Alma

@[rust_type "blake3::Hasher"]
structure blake3.Hasher where
  input : List Std.U8

@[rust_type "blake3::Hash"]
structure blake3.Hash where
  input : List Std.U8

@[rust_fun "blake3::{blake3::Hasher}::new"]
def blake3.Hasher.new : Result blake3.Hasher := ok ⟨[]⟩

@[rust_fun "blake3::{blake3::Hasher}::update"]
def blake3.Hasher.update (state : blake3.Hasher) (bytes : Slice Std.U8) :
    Result (blake3.Hasher × (blake3.Hasher → blake3.Hasher)) :=
  ok (⟨state.input ++ bytes.val⟩, id)

@[rust_fun "blake3::{blake3::Hasher}::finalize"]
def blake3.Hasher.finalize (state : blake3.Hasher) : Result blake3.Hash :=
  ok ⟨state.input⟩

def blake3.Hash.as_bytes (digest : Helly.Alma.Digest) (hash : blake3.Hash) :
    Result (Array Std.U8 32#usize) := ok (digest hash.input)
