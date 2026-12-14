/- Zero-defaulting list semantics shared across VersionVector extraction contacts. -/
import OrderedEntries

open Aeneas Aeneas.Std

namespace VersionVector

abbrev Key := MinervaExtract.OrderedEntries.Key
abbrev Value := MinervaExtract.OrderedEntries.Value

/-- Strict station order for canonical sparse entries. -/
abbrev EntrySeparated := MinervaExtract.OrderedEntries.Separated

/-- Canonical sparse entries are strictly station-ordered. -/
abbrev Ordered := MinervaExtract.OrderedEntries.Ordered

/-- Canonical sparse entries store no zero counters. -/
abbrev Positive := MinervaExtract.OrderedEntries.Positive

/-- Ordered-map lookup with zero-defaulting supplied separately by `getValue`. -/
abbrev lookupPure (key : Key) (entries : List (Key × Value)) : Option Value :=
  MinervaExtract.OrderedEntries.lookup entries key

/-- Total zero-defaulting lookup over canonical sparse entries. -/
abbrev getValue (key : Key) (entries : List (Key × Value)) : Value :=
  MinervaExtract.OrderedEntries.get entries key

/-- Ordered insertion with maximum at an existing key. -/
def insertMax (key : Key) (value : Value) :
    List (Key × Value) → List (Key × Value)
  | [] => [(key, value)]
  | pair@(heldKey, heldValue) :: rest =>
      if key.val < heldKey.val then (key, value) :: pair :: rest
      else if key.val = heldKey.val then
        (heldKey, if heldValue.val < value.val then value else heldValue) :: rest
      else pair :: insertMax key value rest

/-- Ordered insertion with replacement at an existing key. -/
abbrev insertValue := MinervaExtract.OrderedEntries.insert

/-- Sparse pointwise maximum over an explicit update schedule. -/
def foldMax (entries schedule : List (Key × Value)) :
    List (Key × Value) :=
  schedule.foldl (fun held pair => insertMax pair.1 pair.2 held) entries

/-- Ordered split used by the executable map models. -/
abbrev seekPure := MinervaExtract.OrderedEntries.seek

/-- Pure observation: strict advances replace or insert; other reads are stable. -/
abbrev observePure := MinervaExtract.OrderedEntries.observe

/-- One pointwise-minimum step over a sparse schedule. -/
def meetStep (otherEntries : List (Key × Value))
    (held : List (Key × Value)) (pair : Key × Value) :
    List (Key × Value) :=
  observePure pair.1
    (core.cmp.impls.OrdU64.min pair.2 (getValue pair.1 otherEntries)) held

/-- Sparse pointwise minimum rebuilt from an explicit schedule. -/
def meetFold (otherEntries schedule acc : List (Key × Value)) :
    List (Key × Value) :=
  schedule.foldl (meetStep otherEntries) acc

/-- Order-insensitive counter observation. Duplicate keys denote their maximum;
    absence denotes zero. -/
def denoteNat : List (Key × Value) → Key → Nat
  | [], _ => 0
  | (heldKey, heldValue) :: rest, key =>
      if heldKey.val = key.val then
        Nat.max heldValue.val (denoteNat rest key)
      else denoteNat rest key

/-- Pointwise order over representation-independent entry denotations. -/
def EntriesLE (left right : List (Key × Value)) : Prop :=
  ∀ query, denoteNat left query ≤ denoteNat right query

/-- Entries with no matching key denote zero at that key. -/
theorem denote_absent (entries : List (Key × Value)) (query : Key)
    (absent : ∀ pair ∈ entries, pair.1.val ≠ query.val) :
    denoteNat entries query = 0 := by
  induction entries with
  | nil => rfl
  | cons pair rest ih =>
      rcases pair with ⟨heldKey, heldValue⟩
      have headAbsent : heldKey.val ≠ query.val :=
        absent (heldKey, heldValue) (List.mem_cons_self ..)
      simp [denoteNat, headAbsent,
        ih fun pair membership => absent pair (List.mem_cons_of_mem _ membership)]

/-- The head key of a canonical list precedes every tail key. -/
theorem ordered_head_lt {headKey : Key} {headValue : Value}
    {rest : List (Key × Value)}
    (ordered : Ordered ((headKey, headValue) :: rest)) :
    ∀ pair ∈ rest, headKey.val < pair.1.val :=
  MinervaExtract.OrderedEntries.ordered_head_lt ordered

private theorem insertMax_keys (key : Key) (value : Value)
    (entries : List (Key × Value)) :
    (insertMax key value entries).map Prod.fst =
      (insertValue key value entries).map Prod.fst := by
  induction entries with
  | nil => rfl
  | cons pair rest ih =>
      rcases pair with ⟨heldKey, heldValue⟩
      by_cases before : key.val < heldKey.val
      · simp [insertMax, insertValue, before]
      · by_cases equal : key.val = heldKey.val
        · have keyExact : key = heldKey := UScalar.eq_of_val_eq equal
          simp [insertMax, insertValue, keyExact]
        · simp [insertMax, insertValue, before, equal, ih]

/-- Maximum insertion preserves strict key order. -/
theorem ordered_insertMax (key : Key) (value : Value)
    (entries : List (Key × Value)) (ordered : Ordered entries) :
    Ordered (insertMax key value entries) := by
  let keySeparated := fun left right : Key => left.val < right.val
  have replacementOrdered :=
    MinervaExtract.OrderedEntries.ordered_insert key value entries ordered
  have replacementKeys :
      List.IsChain keySeparated ((insertValue key value entries).map Prod.fst) :=
    MinervaExtract.ListChain.map Prod.fst (fun _ _ separated => separated)
      replacementOrdered
  have maxKeys :
      List.IsChain keySeparated ((insertMax key value entries).map Prod.fst) := by
    rw [insertMax_keys key value entries]
    exact replacementKeys
  exact MinervaExtract.ListChain.ofMap Prod.fst maxKeys

private theorem positive_insertMax (key : Key) (value : Value)
    (entries : List (Key × Value)) (entriesPositive : Positive entries)
    (valuePositive : 0 < value.val) : Positive (insertMax key value entries) := by
  change MinervaExtract.OrderedEntries.Positive entries at entriesPositive
  change MinervaExtract.OrderedEntries.Positive (insertMax key value entries)
  induction entries with
  | nil =>
      simpa [insertMax, MinervaExtract.OrderedEntries.Positive] using
        valuePositive
  | cons pair rest ih =>
      rcases pair with ⟨heldKey, heldValue⟩
      rcases entriesPositive with ⟨heldPositive, restPositive⟩
      by_cases before : key.val < heldKey.val
      · simp [insertMax, MinervaExtract.OrderedEntries.Positive, before,
          valuePositive, heldPositive, restPositive]
      · by_cases equal : key.val = heldKey.val
        · simp [insertMax, MinervaExtract.OrderedEntries.Positive, equal,
            restPositive]
          split <;> assumption
        · simp [insertMax, MinervaExtract.OrderedEntries.Positive, before,
            equal, heldPositive, ih restPositive]

/-- A sparse maximum fold preserves an ordered accumulator. -/
theorem ordered_foldMax (entries schedule : List (Key × Value))
    (ordered : Ordered entries) : Ordered (foldMax entries schedule) := by
  induction schedule generalizing entries with
  | nil => simpa [foldMax] using ordered
  | cons pair rest ih =>
      rcases pair with ⟨key, value⟩
      change Ordered (foldMax (insertMax key value entries) rest)
      exact ih (insertMax key value entries)
        (ordered_insertMax key value entries ordered)

/-- A sparse maximum fold preserves zero elision. -/
theorem positive_foldMax (entries schedule : List (Key × Value))
    (entriesPositive : Positive entries) (schedulePositive : Positive schedule) :
    Positive (foldMax entries schedule) := by
  induction schedule generalizing entries with
  | nil => simpa [foldMax] using entriesPositive
  | cons pair rest ih =>
      rcases pair with ⟨key, value⟩
      rcases schedulePositive with ⟨valuePositive, restPositive⟩
      change Positive (foldMax (insertMax key value entries) rest)
      exact ih (insertMax key value entries)
        (positive_insertMax key value entries entriesPositive valuePositive)
        restPositive

private theorem denote_insertMax (insertKey query : Key) (value : Value)
    (entries : List (Key × Value)) :
    denoteNat (insertMax insertKey value entries) query =
      if insertKey.val = query.val then
        Nat.max (denoteNat entries query) value.val
      else denoteNat entries query := by
  induction entries with
  | nil => simp [insertMax, denoteNat]
  | cons pair rest ih =>
      rcases pair with ⟨heldKey, heldValue⟩
      by_cases before : insertKey.val < heldKey.val
      · simp [insertMax, denoteNat, before, Nat.max_comm]
      · by_cases equal : insertKey.val = heldKey.val
        · by_cases atQuery : insertKey.val = query.val
          · have heldAtQuery : heldKey.val = query.val := equal.symm.trans atQuery
            simp [insertMax, denoteNat, equal, heldAtQuery,
              Nat.max_comm, Nat.max_left_comm]
            split <;> rename_i selected
            · rw [Nat.max_eq_left (Nat.le_of_lt selected)]
            · rw [Nat.max_eq_right (Nat.le_of_not_gt selected)]
          · have heldNotQuery : heldKey.val ≠ query.val := by omega
            simp [insertMax, denoteNat, equal, heldNotQuery]
        · by_cases atQuery : insertKey.val = query.val
          · have heldNotQuery : heldKey.val ≠ query.val := by omega
            have notBefore : ¬query.val < heldKey.val := by omega
            simp [insertMax, denoteNat, atQuery, heldNotQuery,
              Ne.symm heldNotQuery, notBefore, ih]
          · by_cases heldAtQuery : heldKey.val = query.val
            · have notBefore : ¬insertKey.val < query.val := by omega
              simp [insertMax, denoteNat, atQuery, heldAtQuery, notBefore, ih]
            · simp [insertMax, denoteNat, before, equal, atQuery, heldAtQuery, ih]

/-- A sparse maximum fold denotes pointwise maximum. -/
theorem denote_foldMax (entries schedule : List (Key × Value)) (query : Key) :
    denoteNat (foldMax entries schedule) query =
      Nat.max (denoteNat entries query) (denoteNat schedule query) := by
  induction schedule generalizing entries with
  | nil => simp [foldMax, denoteNat]
  | cons pair rest ih =>
      rcases pair with ⟨key, value⟩
      change denoteNat (foldMax (insertMax key value entries) rest) query = _
      rw [ih, denote_insertMax]
      by_cases atQuery : key.val = query.val
      · simp [denoteNat, atQuery, Nat.max_comm, Nat.max_left_comm]
      · simp [denoteNat, atQuery]

/-- Replacement insertion preserves strict key order. -/
theorem ordered_insertValue (key : Key) (value : Value)
    (entries : List (Key × Value)) (ordered : Ordered entries) :
    Ordered (insertValue key value entries) :=
  MinervaExtract.OrderedEntries.ordered_insert key value entries ordered

/-- Positive replacement preserves zero elision. -/
theorem positive_insertValue (key : Key) (value : Value)
    (entries : List (Key × Value)) (positive : Positive entries)
    (valuePositive : 0 < value.val) : Positive (insertValue key value entries) :=
  MinervaExtract.OrderedEntries.positive_insert key value entries positive
    valuePositive

/-- Rebuilding an ordered split with a replacement is `insertValue`. -/
theorem seekPure_rebuild_insertValue (key : Key) (value : Value)
    (entries : List (Key × Value)) :
    let (before, _, after) := seekPure key entries
    before ++ (key, value) :: after = insertValue key value entries :=
  MinervaExtract.OrderedEntries.seek_insert key value entries

/-- Observation preserves strict key order. -/
theorem ordered_observePure (station : Key) (counter : Value)
    (entries : List (Key × Value)) (ordered : Ordered entries) :
    Ordered (observePure station counter entries) :=
  MinervaExtract.OrderedEntries.ordered_observe station counter entries ordered

/-- Observation preserves zero elision. -/
theorem positive_observePure (station : Key) (counter : Value)
    (entries : List (Key × Value)) (positive : Positive entries) :
    Positive (observePure station counter entries) :=
  MinervaExtract.OrderedEntries.positive_observe station counter entries positive

/-- A sparse minimum fold preserves an ordered accumulator. -/
theorem ordered_meetFold (otherEntries schedule acc : List (Key × Value))
    (ordered : Ordered acc) : Ordered (meetFold otherEntries schedule acc) := by
  induction schedule generalizing acc with
  | nil => simpa [meetFold] using ordered
  | cons pair rest ih =>
      change Ordered (meetFold otherEntries rest (meetStep otherEntries acc pair))
      exact ih _ (ordered_observePure _ _ _ ordered)

/-- A sparse minimum fold preserves zero elision. -/
theorem positive_meetFold (otherEntries schedule acc : List (Key × Value))
    (positive : Positive acc) : Positive (meetFold otherEntries schedule acc) := by
  induction schedule generalizing acc with
  | nil => simpa [meetFold] using positive
  | cons pair rest ih =>
      change Positive (meetFold otherEntries rest (meetStep otherEntries acc pair))
      exact ih _ (positive_observePure _ _ _ positive)

/-- Ordered lookup agrees with the order-insensitive denotation. -/
theorem denote_getValue (entries : List (Key × Value))
    (ordered : Ordered entries) (query : Key) :
    denoteNat entries query = (getValue query entries).val := by
  induction entries with
  | nil => simp [denoteNat, MinervaExtract.OrderedEntries.get,
      MinervaExtract.OrderedEntries.lookup]
  | cons pair rest ih =>
      rcases pair with ⟨heldKey, heldValue⟩
      have restOrdered : Ordered rest := MinervaExtract.ListChain.tail ordered
      have tailAfter := ordered_head_lt ordered
      by_cases before : query.val < heldKey.val
      · have headDifferent : heldKey.val ≠ query.val := by omega
        have tailAbsent : denoteNat rest query = 0 :=
          denote_absent rest query fun pair membership => by
            have later := tailAfter pair membership
            omega
        simp [denoteNat, MinervaExtract.OrderedEntries.get,
          MinervaExtract.OrderedEntries.lookup, before, headDifferent,
          tailAbsent]
      · by_cases atHead : query.val = heldKey.val
        · have keyEqual : query = heldKey := UScalar.eq_of_val_eq atHead
          subst keyEqual
          have tailAbsent : denoteNat rest query = 0 :=
            denote_absent rest query fun pair membership => by
              have later := tailAfter pair membership
              omega
          simp [denoteNat, MinervaExtract.OrderedEntries.get,
            MinervaExtract.OrderedEntries.lookup, tailAbsent]
        · have headDifferent : heldKey.val ≠ query.val :=
            fun equal => atHead equal.symm
          simp [denoteNat, MinervaExtract.OrderedEntries.get,
            MinervaExtract.OrderedEntries.lookup, before, atHead,
            headDifferent, ih restOrdered]

/-- Every stored counter is bounded by its entry-list denotation. -/
theorem value_le_denote_of_mem (entries : List (Key × Value))
    (pair : Key × Value) (membership : pair ∈ entries) :
    pair.2.val ≤ denoteNat entries pair.1 := by
  induction entries with
  | nil => simp at membership
  | cons held rest ih =>
      rcases held with ⟨heldKey, heldValue⟩
      rcases pair with ⟨key, value⟩
      rcases List.mem_cons.mp membership with head | inRest
      · simp only [Prod.mk.injEq] at head
        rcases head with ⟨rfl, rfl⟩
        simp [denoteNat]
      · by_cases sameKey : heldKey.val = key.val
        · simp only [denoteNat, if_pos sameKey]
          exact (ih inRest).trans (Nat.le_max_right _ _)
        · simpa [denoteNat, sameKey] using ih inRest

/-- Pointwise order is equivalent to checking every stored left entry. -/
theorem entriesLE_iff_forall_entry (left right : List (Key × Value))
    (rightOrdered : Ordered right) :
    EntriesLE left right ↔
      ∀ pair ∈ left, pair.2.val ≤ (getValue pair.1 right).val := by
  constructor
  · intro entriesLe pair membership
    rw [← denote_getValue right rightOrdered pair.1]
    exact (value_le_denote_of_mem left pair membership).trans
      (entriesLe pair.1)
  · intro everyEntry query
    induction left generalizing query with
    | nil => simp [denoteNat]
    | cons pair rest ih =>
        rcases pair with ⟨key, value⟩
        have headBound : value.val ≤ denoteNat right key := by
          rw [denote_getValue right rightOrdered key]
          exact everyEntry (key, value) (List.mem_cons_self ..)
        have tailBound : EntriesLE rest right := by
          intro tailQuery
          apply ih
          intro pair membership
          exact everyEntry pair (List.mem_cons_of_mem _ membership)
        by_cases atHead : key.val = query.val
        · have keyEqual : key = query := UScalar.eq_of_val_eq atHead
          simp only [denoteNat, if_pos atHead]
          exact Nat.max_le.mpr ⟨keyEqual ▸ headBound, tailBound query⟩
        · simp [denoteNat, atHead, tailBound query]

/-! ## Axiom footprint -/

/-- info: 'VersionVector.EntriesLE' does not depend on any axioms -/
#guard_msgs in #print axioms EntriesLE

/-- info: 'VersionVector.denote_absent' depends on axioms: [propext] -/
#guard_msgs in #print axioms denote_absent

/-- info: 'VersionVector.ordered_head_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ordered_head_lt

/-- info: 'VersionVector.ordered_insertMax' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ordered_insertMax

/-- info: 'VersionVector.ordered_foldMax' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ordered_foldMax

/-- info: 'VersionVector.positive_foldMax' depends on axioms: [propext] -/
#guard_msgs in #print axioms positive_foldMax

/-- info: 'VersionVector.denote_foldMax' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms denote_foldMax

/-- info: 'VersionVector.ordered_insertValue' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ordered_insertValue

/-- info: 'VersionVector.positive_insertValue' depends on axioms: [propext] -/
#guard_msgs in #print axioms positive_insertValue

/-- info: 'VersionVector.seekPure_rebuild_insertValue' depends on axioms: [propext] -/
#guard_msgs in #print axioms seekPure_rebuild_insertValue

/-- info: 'VersionVector.ordered_observePure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ordered_observePure

/-- info: 'VersionVector.positive_observePure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms positive_observePure

/-- info: 'VersionVector.ordered_meetFold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ordered_meetFold

/-- info: 'VersionVector.positive_meetFold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms positive_meetFold

/-- info: 'VersionVector.denote_getValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms denote_getValue

/-- info: 'VersionVector.value_le_denote_of_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms value_le_denote_of_mem

/-- info: 'VersionVector.entriesLE_iff_forall_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms entriesLE_iff_forall_entry

end VersionVector
