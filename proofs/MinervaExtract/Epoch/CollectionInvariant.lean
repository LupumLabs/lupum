/- Predicate preservation for the executable Epoch collection model. -/
import Epoch.Funs

open Aeneas Aeneas.Std Result ControlFlow Error
open minerva

namespace Epoch.CollectionInvariant

/-- Ordered `u32` set membership in the executable list carrier. -/
def containsU32 (query : Std.U32) : List Std.U32 → Bool
  | [] => false
  | held :: rest =>
      if query.val < held.val then false
      else if query.val = held.val then true
      else containsU32 query rest

/-- Ordered `u32` set insertion in the executable list carrier. -/
def insertU32 (entry : Std.U32) : List Std.U32 → Bool × List Std.U32
  | [] => (true, [entry])
  | held :: rest =>
      if entry.val < held.val then (true, entry :: held :: rest)
      else if entry.val = held.val then (false, held :: rest)
      else
        let (inserted, following) := insertU32 entry rest
        (inserted, held :: following)

/-- Generated set membership agrees with ordered `u32` membership. -/
theorem set_contains_u32_eq
    (set : alloc.collections.btree.set.BTreeSet Std.U32 Global)
    (query : Std.U32) :
    alloc.collections.btree.set.BTreeSet.contains
        core.core.clone.CloneGlobal
        (core.borrow.Borrow.Blanket Std.U32)
        core.cmp.OrdU32 core.cmp.OrdU32 set query =
      ok (containsU32 query set.entries) := by
  unfold alloc.collections.btree.set.BTreeSet.contains
  induction set.entries with
  | nil => rfl
  | cons held rest ih =>
      by_cases before : query.val < held.val
      · have compared : compare query.val held.val = .lt :=
          Nat.compare_eq_lt.mpr before
        simp [Epoch.CollectionModel.containsBorrowed, containsU32,
          core.borrow.Borrow.Blanket,
          core.borrow.Borrow.Blanket.borrow, core.cmp.OrdU32,
          core.cmp.impls.OrdU32.cmp, before, compared]
      · by_cases equal : query.val = held.val
        · simp [Epoch.CollectionModel.containsBorrowed, containsU32,
            core.borrow.Borrow.Blanket,
            core.borrow.Borrow.Blanket.borrow, core.cmp.OrdU32,
            core.cmp.impls.OrdU32.cmp, equal]
        · have after : held.val < query.val := by omega
          have compared : compare query.val held.val = .gt :=
            Nat.compare_eq_gt.mpr after
          simp [Epoch.CollectionModel.containsBorrowed, containsU32,
            core.borrow.Borrow.Blanket.borrow, core.cmp.OrdU32,
            core.cmp.impls.OrdU32.cmp, before, equal, compared, ih]

private theorem insert_set_u32_eq (entry : Std.U32)
    (entries : List Std.U32) :
    MinervaExtract.CollectionModel.insertSet core.cmp.OrdU32 entry entries =
      ok (insertU32 entry entries) := by
  induction entries with
  | nil => rfl
  | cons held rest ih =>
      by_cases before : entry.val < held.val
      · have compared : compare entry.val held.val = .lt :=
          Nat.compare_eq_lt.mpr before
        simp [MinervaExtract.CollectionModel.insertSet, insertU32,
          core.cmp.OrdU32, core.cmp.impls.OrdU32.cmp, before, compared]
      · by_cases equal : entry.val = held.val
        · simp [MinervaExtract.CollectionModel.insertSet, insertU32,
            core.cmp.OrdU32, core.cmp.impls.OrdU32.cmp, equal]
        · have after : held.val < entry.val := by omega
          have compared : compare entry.val held.val = .gt :=
            Nat.compare_eq_gt.mpr after
          simp only [MinervaExtract.CollectionModel.insertSet]
          rw [show liftFun2 core.cmp.impls.OrdU32.cmp entry held = ok .gt by
            simp [core.cmp.impls.OrdU32.cmp, compared]]
          simp only [bind_tc_ok]
          rw [ih]
          rcases resultEq : insertU32 entry rest with ⟨inserted, following⟩
          simp [insertU32, before, equal, resultEq]

/-- Generated set insertion agrees with ordered `u32` insertion. -/
theorem set_insert_u32_eq
    (set : alloc.collections.btree.set.BTreeSet Std.U32 Global)
    (entry : Std.U32) :
    alloc.collections.btree.set.BTreeSet.insert
        core.core.clone.CloneGlobal core.cmp.OrdU32 set entry =
      let inserted := insertU32 entry set.entries
      ok (inserted.1, ({ entries := inserted.2 } :
        alloc.collections.btree.set.BTreeSet Std.U32 Global)) := by
  unfold alloc.collections.btree.set.BTreeSet.insert
  rw [insert_set_u32_eq]
  rcases resultEq : insertU32 entry set.entries with ⟨inserted, entries⟩
  simp

/-- Inserting a `u32` retains every existing set member. -/
theorem mem_insertU32_of_mem (entry query : Std.U32)
    (entries : List Std.U32) (member : query ∈ entries) :
    query ∈ (insertU32 entry entries).2 := by
  induction entries with
  | nil => simp at member
  | cons held rest ih =>
      simp only [List.mem_cons] at member
      by_cases before : entry.val < held.val
      · simp [insertU32, before, member]
      · by_cases equal : entry.val = held.val
        · simp [insertU32, equal, member]
        · rcases insertedEq : insertU32 entry rest with
            ⟨inserted, following⟩
          simp only [insertU32, before, equal, insertedEq]
          rcases member with rfl | member
          · simp
          · exact List.mem_cons_of_mem held (by
              simpa [insertedEq] using ih member)

/-- The inserted `u32` is present in the resulting set carrier. -/
theorem mem_insertU32_self (entry : Std.U32) (entries : List Std.U32) :
    entry ∈ (insertU32 entry entries).2 := by
  induction entries with
  | nil => simp [insertU32]
  | cons held rest ih =>
      by_cases before : entry.val < held.val
      · simp [insertU32, before]
      · by_cases equal : entry.val = held.val
        · have same : entry = held := UScalar.eq_of_val_eq equal
          simp [insertU32, same]
        · rcases insertedEq : insertU32 entry rest with
            ⟨inserted, following⟩
          simp only [insertU32, before, equal, insertedEq]
          exact List.mem_cons_of_mem held (by simpa [insertedEq] using ih)

private theorem seek_preserves
    {K V : Type} (ord : core.cmp.Ord K) (key : K)
    (predicate : K × V → Prop) (entries before after : List (K × V))
    (found : Option V)
    (valid : ∀ entry ∈ entries, predicate entry)
    (seek : Epoch.CollectionModel.seek ord key entries =
      ok (before, found, after)) :
    (∀ entry ∈ before, predicate entry) ∧
    (∀ entry ∈ after, predicate entry) := by
  induction entries generalizing before found after with
  | nil =>
      simp [Epoch.CollectionModel.seek] at seek
      rcases seek with ⟨rfl, rfl, rfl⟩
      simp
  | cons head tail ih =>
      simp only [Epoch.CollectionModel.seek] at seek
      cases compare : ord.cmp key head.1 with
      | fail error => simp [compare] at seek
      | div => simp [compare] at seek
      | ok ordering =>
          cases ordering with
          | lt =>
              simp [compare] at seek
              rcases seek with ⟨rfl, rfl, rfl⟩
              exact ⟨by simp,
                fun entry member => valid entry (by simp [member])⟩
          | eq =>
              simp [compare] at seek
              rcases seek with ⟨rfl, rfl, rfl⟩
              exact ⟨by simp,
                fun entry member => valid entry (by simp [member])⟩
          | gt =>
              simp [compare] at seek
              generalize recursiveEq :
                  Epoch.CollectionModel.seek ord key tail = recursive at seek
              cases recursive with
              | fail error => simp at seek
              | div => simp at seek
              | ok result =>
                  rcases result with ⟨recursiveBefore, recursiveFound,
                    recursiveAfter⟩
                  simp at seek
                  rcases seek with ⟨rfl, rfl, rfl⟩
                  have tailValid : ∀ entry ∈ tail, predicate entry :=
                    fun entry member => valid entry (by simp [member])
                  have preserved := ih recursiveBefore recursiveAfter
                    recursiveFound tailValid recursiveEq
                  constructor
                  · intro entry member
                    simp only [List.mem_cons] at member
                    rcases member with rfl | member
                    · exact valid entry (by simp)
                    · exact preserved.1 entry member
                  · exact preserved.2

/-- Ordered borrowed lookup partitions without changing surviving values. -/
theorem seekBorrowed_preserves
    {K V Q : Type} (borrow : core.borrow.Borrow K Q)
    (ord : core.cmp.Ord Q) (query : Q)
    (predicate : K × V → Prop) (entries before after : List (K × V))
    (found : Option (K × V))
    (valid : ∀ entry ∈ entries, predicate entry)
    (seek : Epoch.CollectionModel.seekBorrowed borrow ord query entries =
      ok (before, found, after)) :
    (∀ entry ∈ before, predicate entry) ∧
    (∀ entry ∈ found.toList, predicate entry) ∧
    (∀ entry ∈ after, predicate entry) := by
  induction entries generalizing before found after with
  | nil =>
      simp [Epoch.CollectionModel.seekBorrowed] at seek
      rcases seek with ⟨rfl, rfl, rfl⟩
      simp
  | cons head tail ih =>
      simp only [Epoch.CollectionModel.seekBorrowed] at seek
      cases borrowEq : borrow.borrow head.1 with
      | fail error => simp [borrowEq] at seek
      | div => simp [borrowEq] at seek
      | ok heldQuery =>
          cases compare : ord.cmp query heldQuery with
          | fail error => simp [borrowEq, compare] at seek
          | div => simp [borrowEq, compare] at seek
          | ok ordering =>
              cases ordering with
              | lt =>
                  simp [borrowEq, compare] at seek
                  rcases seek with ⟨rfl, rfl, rfl⟩
                  exact ⟨by simp, by simp,
                    fun entry member => valid entry (by simp [member])⟩
              | eq =>
                  simp [borrowEq, compare] at seek
                  rcases seek with ⟨rfl, rfl, rfl⟩
                  exact ⟨by simp, by simpa using valid head (by simp),
                    fun entry member => valid entry (by simp [member])⟩
              | gt =>
                  simp [borrowEq, compare] at seek
                  generalize recursiveEq :
                      Epoch.CollectionModel.seekBorrowed borrow ord query tail =
                        recursive at seek
                  cases recursive with
                  | fail error => simp at seek
                  | div => simp at seek
                  | ok result =>
                      rcases result with ⟨recursiveBefore, recursiveFound,
                        recursiveAfter⟩
                      simp at seek
                      rcases seek with ⟨rfl, rfl, rfl⟩
                      have tailValid : ∀ entry ∈ tail, predicate entry :=
                        fun entry member => valid entry (by simp [member])
                      have preserved := ih recursiveBefore recursiveAfter
                        recursiveFound tailValid recursiveEq
                      constructor
                      · intro entry member
                        simp only [List.mem_cons] at member
                        rcases member with rfl | member
                        · exact valid entry (by simp)
                        · exact preserved.1 entry member
                      · exact preserved.2

/-- Successful borrowed lookup returns a value satisfying the map predicate. -/
theorem get_preserves
    {K V Q : Type} (borrow : core.borrow.Borrow K Q)
    (ordK : core.cmp.Ord K) (ordQ : core.cmp.Ord Q)
    (map : alloc.collections.btree.map.BTreeMap K V Global) (query : Q)
    (predicate : K × V → Prop)
    (valid : ∀ entry ∈ map.entries, predicate entry)
    (value : V)
    (result : alloc.collections.btree.map.BTreeMap.get
      core.core.clone.CloneGlobal borrow ordK ordQ map query =
        ok (some value)) :
    ∃ key, predicate (key, value) := by
  unfold alloc.collections.btree.map.BTreeMap.get at result
  generalize seekEq : Epoch.CollectionModel.seekBorrowed
      borrow ordQ query map.entries = sought at result
  cases sought with
  | fail error => simp at result
  | div => simp at result
  | ok parts =>
      rcases parts with ⟨before, found, after⟩
      cases found with
      | none => simp at result
      | some pair =>
          rcases pair with ⟨key, foundValue⟩
          simp at result
          subst foundValue
          have preserved := seekBorrowed_preserves
            borrow ordQ query predicate map.entries before after
            (some (key, value)) valid seekEq
          exact ⟨key, preserved.2.1 (key, value) (by simp)⟩

/-- Map insertion preserves an entry predicate when the new pair satisfies it. -/
theorem insert_preserves
    {K V : Type} (ord : core.cmp.Ord K)
    (map : alloc.collections.btree.map.BTreeMap K V Global)
    (key : K) (value : V) (predicate : K × V → Prop)
    (valid : ∀ entry ∈ map.entries, predicate entry)
    (inserted : predicate (key, value))
    (old : Option V)
    (output : alloc.collections.btree.map.BTreeMap K V Global)
    (result : alloc.collections.btree.map.BTreeMap.insert
      core.core.clone.CloneGlobal ord map key value = ok (old, output)) :
    ∀ entry ∈ output.entries, predicate entry := by
  unfold alloc.collections.btree.map.BTreeMap.insert at result
  generalize seekEq : Epoch.CollectionModel.seek ord key map.entries =
    sought at result
  cases sought with
  | fail error => simp at result
  | div => simp at result
  | ok parts =>
      rcases parts with ⟨before, found, after⟩
      simp at result
      rcases result with ⟨rfl, rfl⟩
      have preserved := seek_preserves ord key predicate map.entries
        before after found valid seekEq
      intro entry member
      simp only [List.mem_append, List.mem_cons] at member
      rcases member with member | rfl | member
      · exact preserved.1 entry member
      · exact inserted
      · exact preserved.2 entry member

/-- Map removal preserves every entry predicate. -/
theorem remove_preserves
    {K V Q : Type} (borrow : core.borrow.Borrow K Q)
    (ordK : core.cmp.Ord K) (ordQ : core.cmp.Ord Q)
    (map : alloc.collections.btree.map.BTreeMap K V Global) (query : Q)
    (predicate : K × V → Prop)
    (valid : ∀ entry ∈ map.entries, predicate entry)
    (old : Option V)
    (output : alloc.collections.btree.map.BTreeMap K V Global)
    (result : alloc.collections.btree.map.BTreeMap.remove
      core.core.clone.CloneGlobal borrow ordK ordQ map query =
        ok (old, output)) :
    ∀ entry ∈ output.entries, predicate entry := by
  unfold alloc.collections.btree.map.BTreeMap.remove at result
  generalize seekEq : Epoch.CollectionModel.seekBorrowed
      borrow ordQ query map.entries = sought at result
  cases sought with
  | fail error => simp at result
  | div => simp at result
  | ok parts =>
      rcases parts with ⟨preceding, found, following⟩
      cases found with
      | none =>
          simp at result
          rcases result with ⟨rfl, rfl⟩
          exact valid
      | some entry =>
          rcases entry with ⟨key, value⟩
          simp at result
          rcases result with ⟨rfl, rfl⟩
          have preserved := seekBorrowed_preserves
            borrow ordQ query predicate map.entries preceding following
            (some (key, value)) valid seekEq
          intro current member
          simp only [List.mem_append] at member
          rcases member with member | member
          · exact preserved.1 current member
          · exact preserved.2.2 current member

/-! ## Axiom footprint -/

/-- info: 'Epoch.CollectionInvariant.set_contains_u32_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms set_contains_u32_eq

/-- info: 'Epoch.CollectionInvariant.set_insert_u32_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms set_insert_u32_eq

/-- info: 'Epoch.CollectionInvariant.mem_insertU32_of_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms mem_insertU32_of_mem

/-- info: 'Epoch.CollectionInvariant.mem_insertU32_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mem_insertU32_self

/-- info: 'Epoch.CollectionInvariant.seekBorrowed_preserves' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms seekBorrowed_preserves

/-- info: 'Epoch.CollectionInvariant.get_preserves' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms get_preserves

/-- info: 'Epoch.CollectionInvariant.insert_preserves' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms insert_preserves

/-- info: 'Epoch.CollectionInvariant.remove_preserves' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms remove_preserves

end Epoch.CollectionInvariant
