-- Generated from the actual Isabelle certificate export.
import Aeneas

namespace Issy.Isabelle.Artifact

open Aeneas Aeneas.Std

def packet : Slice U8 :=
  ⟨[73#u8, 83#u8, 83#u8, 89#u8, 1#u8, 2#u8, 20#u8, 40#u8, 112#u8, 97#u8, 114#u8, 97#u8, 109#u8, 32#u8, 40#u8, 102#u8, 115#u8, 117#u8, 99#u8, 32#u8, 102#u8, 122#u8, 101#u8, 114#u8, 111#u8, 41#u8, 41#u8, 0#u8, 1#u8, 0#u8, 1#u8],
    by change 31 ≤ Usize.max; scalar_tac⟩

end Issy.Isabelle.Artifact
