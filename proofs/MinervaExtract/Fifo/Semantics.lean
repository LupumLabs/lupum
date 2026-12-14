/- Concrete FIFO names for the shared ordered-entry transition. -/
import OrderedEntries

open Aeneas Aeneas.Std

namespace Fifo

abbrev Key := MinervaExtract.OrderedEntries.Key
abbrev Value := MinervaExtract.OrderedEntries.Value

/-- The ordered finite-map observation used by FIFO. -/
abbrev held : List (Key × Value) → Key → Option Value :=
  MinervaExtract.OrderedEntries.lookup

/-- The FIFO counter observation, with absence denoting zero. -/
abbrev counter : List (Key × Value) → Key → Value :=
  MinervaExtract.OrderedEntries.get

/-- Pure ordered-map split at `key`. -/
abbrev seekPure := MinervaExtract.OrderedEntries.seek

/-- Pure replacement semantics of one ordered-map insertion. -/
abbrev insertValue := MinervaExtract.OrderedEntries.insert

/-- Replacing the optional split entry reconstructs pure insertion. -/
theorem seekPure_insertValue (key : Key) (value : Value)
    (entries : List (Key × Value)) :
    let (before, _, after) := seekPure key entries
    before ++ (key, value) :: after = insertValue key value entries :=
  MinervaExtract.OrderedEntries.seek_insert key value entries

/-- Pure spelling of the FIFO progress transition. -/
abbrev advancePure := MinervaExtract.OrderedEntries.observe

/-- FIFO advance is the pointwise maximum at `sender` and preserves every
    other station. -/
theorem advance_counter (sender : Key) (seq : Value)
    (entries : List (Key × Value)) (query : Key) :
    (counter (advancePure sender seq entries) query).val =
      if sender.val = query.val then
        Nat.max (counter entries query).val seq.val
      else (counter entries query).val :=
  MinervaExtract.OrderedEntries.observe_get_max sender seq entries query

end Fifo

/-! The FIFO API remains a domain name over representation-independent
ordered-entry semantics. -/

/-- info: 'Fifo.seekPure_insertValue' depends on axioms: [propext] -/
#guard_msgs in #print axioms Fifo.seekPure_insertValue

/-- info: 'Fifo.advance_counter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Fifo.advance_counter
