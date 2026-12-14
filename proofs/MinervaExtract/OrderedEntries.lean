/- Ordered sparse `u32` to `u64` entry semantics. -/
import Aeneas
import ListChain

open Aeneas Aeneas.Std

namespace MinervaExtract.OrderedEntries

abbrev Key := Std.U32
abbrev Value := Std.U64
abbrev Entries := List (Key × Value)

/-- Strict key separation for canonical sparse entries. -/
def Separated (left right : Key × Value) : Prop :=
  left.1.val < right.1.val

instance : Trans Separated Separated Separated where
  trans leftBefore middleBefore := by
    unfold Separated at *
    omega

/-- Canonical sparse entries are strictly key-ordered. -/
def Ordered (entries : Entries) : Prop :=
  entries.IsChain Separated

/-- Canonical sparse entries store no zero values. -/
def Positive : Entries → Prop
  | [] => True
  | (_, value) :: rest => 0 < value.val ∧ Positive rest

/-- Canonical sparse storage is positive and strictly key-ordered. -/
def Canonical (entries : Entries) : Prop :=
  Positive entries ∧ Ordered entries

/-- The empty entry list is canonical. -/
@[simp]
theorem ordered_nil : Ordered [] := by
  simp [Ordered]

/-- The empty entry list contains no stored zero. -/
@[simp]
theorem positive_nil : Positive [] := by
  simp [Positive]

/-- The empty entry list is canonical. -/
@[simp]
theorem canonical_nil : Canonical [] := by
  exact ⟨positive_nil, ordered_nil⟩

/-- Lookup in a strictly key-ordered entry list. -/
@[simp]
def lookup : Entries → Key → Option Value
  | [], _ => none
  | (heldKey, heldValue) :: rest, query =>
      if query.val < heldKey.val then none
      else if query.val = heldKey.val then some heldValue
      else lookup rest query

/-- Lookup with absence represented by zero. -/
def get (entries : Entries) (query : Key) : Value :=
  (lookup entries query).getD 0#u64

/-- Split an ordered entry list at `key`. -/
@[simp]
def seek (key : Key) : Entries → Entries × Option Value × Entries
  | [] => ([], none, [])
  | pair@(heldKey, heldValue) :: rest =>
      if key.val < heldKey.val then ([], none, pair :: rest)
      else if key.val = heldKey.val then ([], some heldValue, rest)
      else
        let (before, found, after) := seek key rest
        (pair :: before, found, after)

/-- Insert or replace one entry while retaining key order. -/
@[simp]
def insert (key : Key) (value : Value) : Entries → Entries
  | [] => [(key, value)]
  | pair@(heldKey, _) :: rest =>
      if key.val < heldKey.val then (key, value) :: pair :: rest
      else if key.val = heldKey.val then (key, value) :: rest
      else pair :: insert key value rest

/-- Replace a counter only when its value increases. -/
def observe (key : Key) (value : Value) (entries : Entries) : Entries :=
  if (get entries key).val < value.val then insert key value entries else entries

/-- Positive replacement preserves the zero-elision invariant. -/
theorem positive_insert (key : Key) (value : Value) (entries : Entries)
    (positive : Positive entries) (valuePositive : 0 < value.val) :
    Positive (insert key value entries) := by
  induction entries with
  | nil => simpa [insert, Positive] using valuePositive
  | cons pair rest ih =>
      rcases pair with ⟨heldKey, heldValue⟩
      rcases positive with ⟨heldPositive, restPositive⟩
      by_cases before : key.val < heldKey.val
      · simp [insert, Positive, before, valuePositive, heldPositive, restPositive]
      · by_cases equal : key.val = heldKey.val
        · simp [insert, Positive, equal, valuePositive, restPositive]
        · simp [insert, Positive, before, equal, heldPositive,
            ih restPositive]

/-- Observation preserves zero elision. -/
theorem positive_observe (key : Key) (value : Value) (entries : Entries)
    (positive : Positive entries) : Positive (observe key value entries) := by
  unfold observe
  split
  · rename_i advances
    exact positive_insert key value entries positive (by omega)
  · exact positive

/-- The head key of a canonical list precedes every tail key. -/
theorem ordered_head_lt {headKey : Key} {headValue : Value} {rest : Entries}
    (ordered : Ordered ((headKey, headValue) :: rest)) :
    ∀ pair ∈ rest, headKey.val < pair.1.val := by
  induction rest generalizing headKey headValue with
  | nil => simp
  | cons next tail ih =>
      rcases next with ⟨nextKey, nextValue⟩
      rcases List.isChain_cons_cons.mp ordered with ⟨separated, restOrdered⟩
      intro pair membership
      rcases List.mem_cons.mp membership with rfl | inTail
      · exact separated
      · exact Nat.lt_trans separated (ih restOrdered pair inTail)

/-- Strictly ordered entries carry no duplicate keys. -/
theorem ordered_keys_nodup (entries : Entries) (ordered : Ordered entries) :
    (entries.map Prod.fst).Nodup := by
  induction entries with
  | nil => simp
  | cons pair rest ih =>
      rcases pair with ⟨headKey, headValue⟩
      cases rest with
      | nil => simp
      | cons next tail =>
          rcases List.isChain_cons_cons.mp ordered with
            ⟨_, restOrdered⟩
          change (headKey :: (next :: tail).map Prod.fst).Nodup
          rw [List.nodup_cons]
          constructor
          · intro headInRest
            rcases List.mem_map.mp headInRest with
              ⟨⟨key, value⟩, membership, keyEqual⟩
            have separated := ordered_head_lt ordered
              (key, value) membership
            change headKey.val < key.val at separated
            change key = headKey at keyEqual
            subst key
            omega
          · exact ih restOrdered

/-- Replacement insertion preserves strict key order. -/
theorem ordered_insert (key : Key) (value : Value) (entries : Entries)
    (ordered : Ordered entries) : Ordered (insert key value entries) := by
  unfold Ordered at ordered ⊢
  induction entries generalizing key value with
  | nil => simp [insert]
  | cons pair rest ih =>
      rcases pair with ⟨heldKey, heldValue⟩
      cases rest with
      | nil =>
          by_cases before : key.val < heldKey.val
          · simp [insert, before, Separated]
          · by_cases equal : key.val = heldKey.val
            · simp [insert, equal]
            · have after : heldKey.val < key.val := by omega
              simpa [insert, before, equal, Separated] using after
      | cons next tail =>
          rcases next with ⟨nextKey, nextValue⟩
          rcases List.isChain_cons_cons.mp ordered with
            ⟨heldBeforeNext, restOrdered⟩
          by_cases before : key.val < heldKey.val
          · have keyBeforeHeld :
                Separated (key, value) (heldKey, heldValue) := before
            simpa [insert, before] using
              List.IsChain.cons_cons keyBeforeHeld ordered
          · by_cases equal : key.val = heldKey.val
            · have keyExact : key = heldKey := UScalar.eq_of_val_eq equal
              subst key
              have replacementBeforeNext :
                  Separated (heldKey, value) (nextKey, nextValue) :=
                heldBeforeNext
              simpa [insert] using
                List.IsChain.cons_cons replacementBeforeNext restOrdered
            · have heldBeforeKey : heldKey.val < key.val := by omega
              have insertedOrdered := ih key value restOrdered
              by_cases beforeNext : key.val < nextKey.val
              · have heldSeparated :
                    Separated (heldKey, heldValue) (key, value) := heldBeforeKey
                simp [insert, beforeNext] at insertedOrdered
                have insertedChain := List.isChain_cons_cons.mpr insertedOrdered
                simpa [insert, before, equal, beforeNext] using
                  List.IsChain.cons_cons heldSeparated insertedChain
              · by_cases equalNext : key.val = nextKey.val
                · have heldBeforeReplacement :
                      Separated (heldKey, heldValue) (key, value) := by
                    unfold Separated at heldBeforeNext ⊢
                    omega
                  have nextNotBeforeHeld : ¬nextKey.val < heldKey.val := by
                    unfold Separated at heldBeforeNext
                    omega
                  have nextNotHeld : nextKey.val ≠ heldKey.val := by
                    unfold Separated at heldBeforeNext
                    omega
                  simp [insert, equalNext] at insertedOrdered
                  simpa [insert, nextNotBeforeHeld, nextNotHeld, beforeNext,
                    equalNext] using
                    List.IsChain.cons_cons heldBeforeReplacement insertedOrdered
                · simp [insert, beforeNext, equalNext] at insertedOrdered
                  simpa [insert, before, equal, beforeNext, equalNext] using
                    List.IsChain.cons_cons heldBeforeNext insertedOrdered

/-- Observation preserves strict key order. -/
theorem ordered_observe (key : Key) (value : Value) (entries : Entries)
    (ordered : Ordered entries) : Ordered (observe key value entries) := by
  unfold observe
  split
  · exact ordered_insert key value entries ordered
  · exact ordered

/-- A successful lookup names a key present in the entry list. -/
theorem key_mem_of_lookup_eq_some {query : Key} {value : Value}
    {entries : Entries} (found : lookup entries query = some value) :
    query ∈ entries.map Prod.fst := by
  induction entries with
  | nil => simp [lookup] at found
  | cons pair rest ih =>
      rcases pair with ⟨heldKey, heldValue⟩
      by_cases before : query.val < heldKey.val
      · simp [lookup, before] at found
      · by_cases same : query.val = heldKey.val
        · have exact : query = heldKey := UScalar.eq_of_val_eq same
          simp [exact]
        · simp only [lookup, before, same, if_false] at found
          exact List.mem_cons_of_mem heldKey (ih found)

/-- A positive zero-defaulting read witnesses membership of its key. -/
theorem key_mem_of_get_positive (query : Key) (entries : Entries)
    (positive : 0 < (get entries query).val) :
    query ∈ entries.map Prod.fst := by
  unfold get at positive
  cases found : lookup entries query with
  | none => simp [found] at positive
  | some value => exact key_mem_of_lookup_eq_some found

private theorem value_positive_of_lookup {query : Key} {value : Value}
    {entries : Entries} (positive : Positive entries)
    (found : lookup entries query = some value) : 0 < value.val := by
  induction entries with
  | nil => simp [lookup] at found
  | cons pair rest ih =>
      rcases pair with ⟨heldKey, heldValue⟩
      rcases positive with ⟨heldPositive, restPositive⟩
      by_cases before : query.val < heldKey.val
      · simp [lookup, before] at found
      · by_cases equal : query.val = heldKey.val
        · simp [lookup, equal] at found
          subst value
          exact heldPositive
        · simp only [lookup, before, equal, if_false] at found
          exact ih restPositive found

private theorem lookup_eq_of_get_eq (left right : Entries)
    (leftPositive : Positive left) (rightPositive : Positive right)
    (same : ∀ query, get left query = get right query) :
    ∀ query, lookup left query = lookup right query := by
  intro query
  cases leftFound : lookup left query with
  | none =>
      cases rightFound : lookup right query with
      | none => rfl
      | some rightValue =>
          have rightValuePositive :=
            value_positive_of_lookup rightPositive rightFound
          have valueEquality := congrArg UScalar.val (same query)
          simp [get, leftFound, rightFound] at valueEquality
          omega
  | some leftValue =>
      cases rightFound : lookup right query with
      | none =>
          have leftValuePositive :=
            value_positive_of_lookup leftPositive leftFound
          have valueEquality := congrArg UScalar.val (same query)
          simp [get, leftFound, rightFound] at valueEquality
          omega
      | some rightValue =>
          have valueEquality := same query
          simpa [get, leftFound, rightFound] using congrArg some valueEquality

private theorem lookup_none_before_entries (query : Key) (entries : Entries)
    (after : ∀ pair ∈ entries, query.val < pair.1.val) :
    lookup entries query = none := by
  cases entries with
  | nil => rfl
  | cons pair rest =>
      rcases pair with ⟨heldKey, heldValue⟩
      have before := after (heldKey, heldValue) (List.mem_cons_self ..)
      simp [lookup, before]

/-- Strictly ordered entries are determined by partial lookup. -/
theorem ordered_eq_of_lookup_eq (left right : Entries)
    (leftOrdered : Ordered left) (rightOrdered : Ordered right)
    (same : ∀ query, lookup left query = lookup right query) :
    left = right := by
  induction left generalizing right with
  | nil =>
      cases right with
      | nil => rfl
      | cons pair rest =>
          rcases pair with ⟨rightKey, rightValue⟩
          have := same rightKey
          simp [lookup] at this
  | cons pair rest ih =>
      rcases pair with ⟨leftKey, leftValue⟩
      cases right with
      | nil =>
          have := same leftKey
          simp [lookup] at this
      | cons rightPair rightRest =>
          rcases rightPair with ⟨rightKey, rightValue⟩
          by_cases leftBefore : leftKey.val < rightKey.val
          · have := same leftKey
            simp [lookup, leftBefore] at this
          · by_cases rightBefore : rightKey.val < leftKey.val
            · have := same rightKey
              simp [lookup, rightBefore] at this
            · have keyValues : leftKey.val = rightKey.val := by omega
              have keyEqual : leftKey = rightKey := UScalar.eq_of_val_eq keyValues
              subst rightKey
              have valueEqual : leftValue = rightValue := by
                have := same leftKey
                simpa [lookup] using this
              subst rightValue
              congr 1
              apply ih rightRest
                (MinervaExtract.ListChain.tail leftOrdered)
                (MinervaExtract.ListChain.tail rightOrdered)
              intro query
              have fullEquality := same query
              have leftTailAfter := ordered_head_lt leftOrdered
              have rightTailAfter := ordered_head_lt rightOrdered
              by_cases beforeHead : query.val < leftKey.val
              · have leftNone := lookup_none_before_entries query rest
                    (fun pair membership =>
                      Nat.lt_trans beforeHead (leftTailAfter pair membership))
                have rightNone := lookup_none_before_entries query rightRest
                    (fun pair membership =>
                      Nat.lt_trans beforeHead (rightTailAfter pair membership))
                exact leftNone.trans rightNone.symm
              · by_cases atHead : query.val = leftKey.val
                · have leftNone := lookup_none_before_entries query rest
                      (fun pair membership => by
                        rw [atHead]
                        exact leftTailAfter pair membership)
                  have rightNone := lookup_none_before_entries query rightRest
                      (fun pair membership => by
                        rw [atHead]
                        exact rightTailAfter pair membership)
                  exact leftNone.trans rightNone.symm
                · simpa [lookup, beforeHead, atHead] using fullEquality

/-- Positive ordered entries are determined by zero-defaulting reads. -/
theorem canonical_eq_of_get_eq (left right : Entries)
    (leftCanonical : Canonical left) (rightCanonical : Canonical right)
    (same : ∀ query, get left query = get right query) : left = right :=
  ordered_eq_of_lookup_eq left right leftCanonical.2 rightCanonical.2
    (lookup_eq_of_get_eq left right leftCanonical.1 rightCanonical.1 same)

/-- Insertion adds at most its named key to the key support. -/
theorem mem_keys_insert_iff (key query : Key) (value : Value)
    (entries : Entries) :
    query ∈ (insert key value entries).map Prod.fst ↔
      query = key ∨ query ∈ entries.map Prod.fst := by
  induction entries with
  | nil => simp [insert]
  | cons pair rest ih =>
      rcases pair with ⟨heldKey, heldValue⟩
      by_cases before : key.val < heldKey.val
      · simp [insert, before]
      · by_cases same : key.val = heldKey.val
        · have exact : key = heldKey := UScalar.eq_of_val_eq same
          simp [insert, exact]
        · simp [insert, before, same, ih, or_left_comm]

/-- Replacing the optional split entry reconstructs insertion. -/
theorem seek_insert (key : Key) (value : Value) (entries : Entries) :
    let (before, _, after) := seek key entries
    before ++ (key, value) :: after = insert key value entries := by
  induction entries with
  | nil => rfl
  | cons pair rest ih =>
      rcases pair with ⟨heldKey, heldValue⟩
      by_cases before : key.val < heldKey.val
      · simp [seek, insert, before]
      · by_cases equal : key.val = heldKey.val
        · have keyExact : key = heldKey := UScalar.eq_of_val_eq equal
          simp [seek, insert, keyExact]
        · rcases split : seek key rest with ⟨prior, found, after⟩
          simpa [seek, insert, before, equal, split] using ih

/-- Insertion changes only the selected lookup. -/
theorem get_insert (key query : Key) (value : Value) (entries : Entries) :
    get (insert key value entries) query =
      if query.val = key.val then value else get entries query := by
  induction entries with
  | nil =>
      by_cases queryKey : query.val = key.val
      · have exact : query = key := UScalar.eq_of_val_eq queryKey
        subst query
        simp [insert, get, lookup]
      · by_cases queryBefore : query.val < key.val
        · simp [insert, get, lookup, queryKey, queryBefore]
        · simp [insert, get, lookup, queryKey, queryBefore]
  | cons pair rest ih =>
      rcases pair with ⟨heldKey, heldValue⟩
      by_cases keyBefore : key.val < heldKey.val
      · by_cases queryKey : query.val = key.val
        · simp [insert, get, lookup, keyBefore, queryKey]
        · by_cases queryBefore : query.val < key.val
          · have queryBeforeHeld : query.val < heldKey.val := by omega
            simp [insert, get, lookup, keyBefore, queryKey, queryBefore,
              queryBeforeHeld]
          · simp [insert, get, lookup, keyBefore, queryKey, queryBefore]
      · by_cases keyHeld : key.val = heldKey.val
        · by_cases queryKey : query.val = key.val
          · simp [insert, get, lookup, keyHeld, queryKey]
          · by_cases queryBefore : query.val < key.val
            · have queryHeld : query.val ≠ heldKey.val := by omega
              simp [insert, get, lookup, keyHeld, queryHeld]
            · have queryHeld : query.val ≠ heldKey.val := by omega
              simp [insert, get, lookup, keyHeld, queryHeld]
        · have heldBefore : heldKey.val < key.val := by omega
          by_cases queryBefore : query.val < heldKey.val
          · have queryKey : query.val ≠ key.val := by omega
            simp [insert, get, lookup, keyBefore, keyHeld, queryBefore,
              queryKey]
          · by_cases queryHeld : query.val = heldKey.val
            · simp [insert, get, lookup, keyBefore, keyHeld, queryHeld]
              omega
            · simp only [insert, if_neg keyBefore, if_neg keyHeld, get,
                lookup, if_neg queryBefore, if_neg queryHeld]
              exact ih

/-- Observation has a complete pointwise readback law. -/
theorem get_observe (key query : Key) (value : Value) (entries : Entries) :
    get (observe key value entries) query =
      if query.val = key.val then
        if (get entries key).val < value.val then value else get entries query
      else get entries query := by
  by_cases advances : (get entries key).val < value.val
  · simp [observe, advances, get_insert]
  · by_cases sameKey : query.val = key.val
    · have exact : query = key := UScalar.eq_of_val_eq sameKey
      subst query
      simp [observe, advances]
    · simp [observe, advances, sameKey]

/-- Observation is pointwise maximum at the selected key. -/
theorem observe_get_max (key : Key) (value : Value) (entries : Entries)
    (query : Key) :
    (get (observe key value entries) query).val =
      if key.val = query.val then Nat.max (get entries query).val value.val
      else (get entries query).val := by
  rw [get_observe]
  by_cases sameKey : key.val = query.val
  · have exact : key = query := UScalar.eq_of_val_eq sameKey
    subst query
    by_cases advances : (get entries key).val < value.val
    · simp [advances, Nat.max_eq_right (Nat.le_of_lt advances)]
    · simp [advances, Nat.max_eq_left (Nat.le_of_not_gt advances)]
  · have reverse : query.val ≠ key.val := fun equal => sameKey equal.symm
    simp [sameKey, reverse]

/-! ## Axiom footprint -/

/-- info: 'MinervaExtract.OrderedEntries.ordered_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms ordered_nil

/-- info: 'MinervaExtract.OrderedEntries.positive_nil' does not depend on any axioms -/
#guard_msgs in #print axioms positive_nil

/-- info: 'MinervaExtract.OrderedEntries.canonical_nil' depends on axioms: [propext] -/
#guard_msgs in #print axioms canonical_nil

/-- info: 'MinervaExtract.OrderedEntries.positive_insert' depends on axioms: [propext] -/
#guard_msgs in #print axioms positive_insert

/-- info: 'MinervaExtract.OrderedEntries.positive_observe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms positive_observe

/-- info: 'MinervaExtract.OrderedEntries.ordered_head_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ordered_head_lt

/-- info: 'MinervaExtract.OrderedEntries.ordered_keys_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ordered_keys_nodup

/-- info: 'MinervaExtract.OrderedEntries.ordered_insert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ordered_insert

/-- info: 'MinervaExtract.OrderedEntries.ordered_observe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ordered_observe

/-- info: 'MinervaExtract.OrderedEntries.key_mem_of_lookup_eq_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms key_mem_of_lookup_eq_some

/-- info: 'MinervaExtract.OrderedEntries.key_mem_of_get_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms key_mem_of_get_positive

/-- info: 'MinervaExtract.OrderedEntries.ordered_eq_of_lookup_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ordered_eq_of_lookup_eq

/-- info: 'MinervaExtract.OrderedEntries.canonical_eq_of_get_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms canonical_eq_of_get_eq

/-- info: 'MinervaExtract.OrderedEntries.mem_keys_insert_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mem_keys_insert_iff

/-- info: 'MinervaExtract.OrderedEntries.seek_insert' depends on axioms: [propext] -/
#guard_msgs in #print axioms seek_insert

/-- info: 'MinervaExtract.OrderedEntries.get_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms get_insert

/-- info: 'MinervaExtract.OrderedEntries.get_observe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms get_observe

/-- info: 'MinervaExtract.OrderedEntries.observe_get_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms observe_get_max

end MinervaExtract.OrderedEntries
