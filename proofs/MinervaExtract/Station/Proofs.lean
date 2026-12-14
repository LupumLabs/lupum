/- Generated station absorption over the executable finite-set model. -/
import ScalarSaturation
import ScalarLiterals
import MinervaOrder.Amortization
import Pure.FrameSupport
import Station.Funs
import Span.Grades
import Minerva.Order.FiniteSupportMembership

open Aeneas Aeneas.Std Result ControlFlow Error WP
open minerva
open MinervaExtract.CanonicalRows

namespace Station

attribute [local simp] Minerva.Order.FiniteSupportConstructors.mem_ofNatList
  Minerva.Order.FiniteSupportConstructors.mem_unionNat Minerva.Order.FiniteSupportConstructors.mem_unionPair
  Minerva.Order.FiniteSupportConstructors.mem_interval Minerva.Order.FiniteSupportConstructors.mem_tag
  Minerva.Order.FiniteSupportConstructors.ofNatList_nil Minerva.Order.FiniteSupportConstructors.unionNat_empty
  Minerva.Order.FiniteSupportConstructors.unionNat_empty_left Minerva.Order.FiniteSupportConstructors.interval_one_zero
  Minerva.Order.FiniteSupportConstructors.ofNatList_singleton Minerva.Order.FiniteSupportConstructors.unionPair_empty
  Minerva.Order.FiniteSupportConstructors.unionPair_empty_left Minerva.Order.FiniteSupportConstructors.tag_empty
  Minerva.Order.FiniteSupportConstructors.tag_singleton

abbrev Counter := Std.U64
abbrev SetModel := alloc.collections.btree.set.BTreeSet Counter Global
abbrev State := minerva.metis.dot_set.station.StationDots
abbrev NonzeroCounter :=
  core.num.nonzero.NonZero Std.U64 core.num.niche_types.NonZeroU64Inner

@[simp] private theorem get_eq (counter : NonzeroCounter) :
    core.num.nonzero.NonZero.get
      U64.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroU64Inner counter =
      ok counter.val := rfl

/-! ## Finite-set removal -/

/-- Pure spelling of the set observation used by station absorption. -/
def eraseCounter (query : Counter) : List Counter → Bool × List Counter
  | [] => (false, [])
  | held :: rest =>
      if query = held then (true, rest)
      else
        let (removed, following) := eraseCounter query rest
        (removed, held :: following)

@[simp]
theorem eraseCounter_eq (query : Counter) (entries : List Counter) :
    eraseCounter query entries =
      (decide (query ∈ entries), entries.erase query) := by
  induction entries with
  | nil => simp [eraseCounter]
  | cons held rest ih =>
      by_cases same : query = held
      · subst held
        simp [eraseCounter]
      · rw [eraseCounter, if_neg same, ih]
        simp only [List.mem_cons]
        rw [List.erase_cons_tail (by simpa using Ne.symm same)]
        simp [same]

private theorem removeBorrowed_eq_eraseCounter (query : U64) (entries : List U64) :
    Station.CollectionModel.removeBorrowed
      (core.borrow.Borrow.Blanket U64) core.cmp.OrdU64 query entries =
        .ok (eraseCounter query entries) := by
  induction entries with
  | nil => rfl
  | cons held rest ih =>
      change (match compare query.val held.val with
        | .eq => Result.ok (true, rest)
        | _ => do
          let (removed, following) ← Station.CollectionModel.removeBorrowed
            (core.borrow.Borrow.Blanket U64) core.cmp.OrdU64 query rest
          Result.ok (removed, held :: following)) =
        Result.ok (if query = held then (true, rest) else
          let (removed, following) := eraseCounter query rest
          (removed, held :: following))
      cases comparison : compare query.val held.val with
      | lt =>
          have distinct : query ≠ held := by
            intro same
            subst held
            have equal := Nat.compare_eq_eq.mpr (Eq.refl query.val)
            rw [equal] at comparison
            cases comparison
          rw [if_neg distinct, ih]
          cases eraseCounter query rest
          rfl
      | eq =>
          have same := UScalar.eq_of_val_eq (Nat.compare_eq_eq.mp comparison)
          subst held
          rw [if_pos rfl]
      | gt =>
          have distinct : query ≠ held := by
            intro same
            subst held
            have equal := Nat.compare_eq_eq.mpr (Eq.refl query.val)
            rw [equal] at comparison
            cases comparison
          rw [if_neg distinct, ih]
          cases eraseCounter query rest
          rfl

theorem remove_eq_eraseCounter (query : Counter) (entries : List Counter) :
    alloc.collections.btree.set.BTreeSet.remove
      core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket Counter)
      core.cmp.OrdU64 core.cmp.OrdU64 ({ entries := entries } : SetModel) query =
        ok ((eraseCounter query entries).1,
          ({ entries := (eraseCounter query entries).2 } : SetModel)) := by
  unfold alloc.collections.btree.set.BTreeSet.remove
  rw [removeBorrowed_eq_eraseCounter]
  rcases eraseCounter query entries
  rfl

/-! ## Finite-set point observations -/

/-- Pure membership spelling for the executable set carrier. -/
theorem contains_eq_mem (query : Counter) (entries : List Counter) :
    alloc.collections.btree.set.BTreeSet.contains
      core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket Counter)
      core.cmp.OrdU64 core.cmp.OrdU64 ({ entries := entries } : SetModel) query =
        ok (decide (query ∈ entries)) := by
  unfold alloc.collections.btree.set.BTreeSet.contains
  induction entries with
  | nil => simp [Station.CollectionModel.containsBorrowed]
  | cons held rest ih =>
      rcases lt_trichotomy query.val held.val with less | equal | greater
      · have distinct : query ≠ held := by
          intro same
          subst held
          omega
        simp [Station.CollectionModel.containsBorrowed,
          core.borrow.Borrow.Blanket.borrow, core.cmp.OrdU64,
          core.cmp.impls.OrdU64.cmp, Nat.compare_eq_lt.mpr less, distinct, ih]
      · have same : query = held := UScalar.eq_of_val_eq equal
        subst held
        simp [Station.CollectionModel.containsBorrowed,
          core.borrow.Borrow.Blanket.borrow, core.cmp.OrdU64,
          core.cmp.impls.OrdU64.cmp]
      · have distinct : query ≠ held := by
          intro same
          subst held
          omega
        simp [Station.CollectionModel.containsBorrowed,
          core.borrow.Borrow.Blanket.borrow, core.cmp.OrdU64,
          core.cmp.impls.OrdU64.cmp, Nat.compare_eq_gt.mpr greater, distinct, ih]

/-- Pure spelling of ascending insertion into the set carrier. -/
def insertCounter (query : Counter) : List Counter → Bool × List Counter
  | [] => (true, [query])
  | held :: rest =>
      if query = held then (false, held :: rest)
      else if query.val < held.val then (true, query :: held :: rest)
      else
        let (inserted, following) := insertCounter query rest
        (inserted, held :: following)

private theorem insertModel_eq_insertCounter
    (query : Counter) (entries : List Counter) :
    MinervaExtract.CollectionModel.insertSet core.cmp.OrdU64 query entries =
      ok (insertCounter query entries) := by
  induction entries with
  | nil => simp [MinervaExtract.CollectionModel.insertSet, insertCounter]
  | cons held rest ih =>
      rcases lt_trichotomy query.val held.val with less | equal | greater
      · have distinct : query ≠ held := by
          intro same
          subst held
          omega
        simp [MinervaExtract.CollectionModel.insertSet, insertCounter, core.cmp.OrdU64,
          core.cmp.impls.OrdU64.cmp, Nat.compare_eq_lt.mpr less, distinct]
        exact less
      · have same : query = held := UScalar.eq_of_val_eq equal
        subst held
        simp [MinervaExtract.CollectionModel.insertSet, insertCounter,
          core.cmp.OrdU64, core.cmp.impls.OrdU64.cmp]
      · have distinct : query ≠ held := by
          intro same
          subst held
          omega
        have notLess : ¬query.val < held.val := by omega
        rcases inserted : insertCounter query rest with ⟨didInsert, following⟩
        simp [MinervaExtract.CollectionModel.insertSet, insertCounter, core.cmp.OrdU64,
          core.cmp.impls.OrdU64.cmp, Nat.compare_eq_gt.mpr greater, distinct,
          notLess, ih, inserted]

theorem insert_eq_insertCounter (query : Counter) (entries : List Counter) :
    alloc.collections.btree.set.BTreeSet.insert core.core.clone.CloneGlobal
      core.cmp.OrdU64 ({ entries := entries } : SetModel) query =
        ok ((insertCounter query entries).1,
          ({ entries := (insertCounter query entries).2 } : SetModel)) := by
  unfold alloc.collections.btree.set.BTreeSet.insert
  rw [insertModel_eq_insertCounter]
  rcases insertCounter query entries
  rfl

/-! ## Finite-set bulk observations -/

/-- Pure spelling of `BTreeSet::split_off` on the ordered carrier. -/
def splitCounter (query : Counter) : List Counter → List Counter × List Counter
  | [] => ([], [])
  | held :: rest =>
      if held.val < query.val then
        let (split, retained) := splitCounter query rest
        (split, held :: retained)
      else
        (held :: rest, [])

private theorem splitModel_eq_splitCounter
    (query : Counter) (entries : List Counter) :
    Station.CollectionModel.splitOffBorrowed
      (core.borrow.Borrow.Blanket Counter) core.cmp.OrdU64 query entries =
        ok (splitCounter query entries) := by
  induction entries with
  | nil => simp [Station.CollectionModel.splitOffBorrowed, splitCounter]
  | cons held rest ih =>
      rcases lt_trichotomy query.val held.val with less | equal | greater
      · have notBefore : ¬held.val < query.val := by omega
        simp [Station.CollectionModel.splitOffBorrowed, splitCounter,
          core.borrow.Borrow.Blanket.borrow, core.cmp.OrdU64,
          core.cmp.impls.OrdU64.cmp, Nat.compare_eq_lt.mpr less, notBefore]
      · have notBefore : ¬held.val < query.val := by omega
        simp [Station.CollectionModel.splitOffBorrowed, splitCounter,
          core.borrow.Borrow.Blanket.borrow, core.cmp.OrdU64,
          core.cmp.impls.OrdU64.cmp, Nat.compare_eq_eq.mpr equal, notBefore]
      · rcases split : splitCounter query rest with ⟨following, retained⟩
        simp [Station.CollectionModel.splitOffBorrowed, splitCounter,
          core.borrow.Borrow.Blanket.borrow, core.cmp.OrdU64,
          core.cmp.impls.OrdU64.cmp, Nat.compare_eq_gt.mpr greater, greater,
          ih, split]

theorem split_off_eq_splitCounter (query : Counter) (entries : List Counter) :
    alloc.collections.btree.set.BTreeSet.split_off
      core.core.clone.CloneGlobal core.cmp.OrdU64
      (core.borrow.Borrow.Blanket Counter) core.cmp.OrdU64
      core.core.clone.CloneGlobal ({ entries := entries } : SetModel) query =
        ok (({ entries := (splitCounter query entries).1 } : SetModel),
          ({ entries := (splitCounter query entries).2 } : SetModel)) := by
  unfold alloc.collections.btree.set.BTreeSet.split_off
  rw [splitModel_eq_splitCounter]
  rcases splitCounter query entries
  rfl

@[simp]
theorem clear_eq_empty (entries : List Counter) :
    alloc.collections.btree.set.BTreeSet.clear
      core.core.clone.CloneGlobal core.core.clone.CloneGlobal
      ({ entries := entries } : SetModel) = ok ({ entries := [] } : SetModel) :=
  rfl

/-! ## Station denotation -/

/-- Exceptional dots observed from the executable finite-set carrier. -/
def exceptionDots (entries : List Counter) : Finset Nat :=
  Minerva.Order.FiniteSupportConstructors.ofNatList (entries.map UScalar.val)

/-- The compact station's proof-only finite denotation. -/
def denote (station : State) : Finset Nat :=
  Minerva.Order.FiniteSupportConstructors.unionNat
    (Minerva.Order.FiniteSupportConstructors.interval 1 station.floor.val) (exceptionDots station.above.entries)

private theorem counter_mem_exceptionDots (query : Counter)
    (entries : List Counter) :
    query.val ∈ exceptionDots entries ↔ query ∈ entries := by
  simp only [exceptionDots, Minerva.Order.FiniteSupportConstructors.mem_ofNatList, List.mem_map]
  constructor
  · rintro ⟨counter, member, equal⟩
    exact UScalar.eq_of_val_eq equal ▸ member
  · intro member
    exact ⟨query, member, rfl⟩

theorem counter_mem_denote (query : Counter) (station : State)
    (positive : 1 ≤ query.val) :
    query.val ∈ denote station ↔
      query.val ≤ station.floor.val ∨ query ∈ station.above.entries := by
  simp [denote, counter_mem_exceptionDots, positive]

/-- The executable set carrier's ascending, duplicate-free representation. -/
def Ordered (entries : List Counter) : Prop :=
  entries.Pairwise fun left right => left.val < right.val

private theorem Ordered.nodup {entries : List Counter}
    (ordered : Ordered entries) : entries.Nodup := by
  rw [List.nodup_iff_pairwise_ne]
  exact ordered.imp (by
    intro left right less equal
    subst right
    omega)

private theorem mem_splitCounter_left (query entry : Counter)
    (entries : List Counter) (ordered : Ordered entries) :
    entry ∈ (splitCounter query entries).1 ↔
      entry ∈ entries ∧ query.val ≤ entry.val := by
  induction entries with
  | nil => simp [splitCounter]
  | cons held rest ih =>
      simp only [Ordered, List.pairwise_cons] at ordered
      rcases ordered with ⟨heldBefore, restOrdered⟩
      by_cases before : held.val < query.val
      · rcases split : splitCounter query rest with ⟨following, retained⟩
        have ih' : entry ∈ following ↔
            entry ∈ rest ∧ query.val ≤ entry.val := by
          simpa [split] using ih restOrdered
        simp only [splitCounter, before, if_true, split]
        constructor
        · intro member
          have exact := ih'.mp member
          exact ⟨List.mem_cons_of_mem held exact.1, exact.2⟩
        · intro membership
          rcases membership with ⟨inEntries, above⟩
          rw [List.mem_cons] at inEntries
          rcases inEntries with same | member
          · rw [same] at above
            omega
          · exact ih'.mpr ⟨member, above⟩
      · simp only [splitCounter, before, if_false, List.mem_cons]
        constructor
        · intro member
          refine ⟨member, ?_⟩
          rcases member with rfl | member
          · omega
          · exact (Nat.le_of_not_gt before).trans
              (Nat.le_of_lt (heldBefore entry member))
        · exact fun membership => membership.1

private theorem ordered_splitCounter_left (query : Counter)
    (entries : List Counter) (ordered : Ordered entries) :
    Ordered (splitCounter query entries).1 := by
  induction entries with
  | nil => simp [splitCounter, Ordered]
  | cons held rest ih =>
      simp only [Ordered, List.pairwise_cons] at ordered
      rcases ordered with ⟨heldBefore, restOrdered⟩
      by_cases before : held.val < query.val
      · rcases split : splitCounter query rest with ⟨following, retained⟩
        simpa [splitCounter, before, split] using ih restOrdered
      · simpa [splitCounter, before, Ordered] using And.intro heldBefore restOrdered

private theorem exceptionDots_splitCounter_left (query : Counter)
    (entries : List Counter) (ordered : Ordered entries) :
    exceptionDots (splitCounter query entries).1 =
      (exceptionDots entries).filter fun dot => query.val ≤ dot := by
  ext dot
  simp only [Finset.mem_filter]
  constructor
  · intro member
    simp only [exceptionDots, Minerva.Order.FiniteSupportConstructors.mem_ofNatList, List.mem_map] at member ⊢
    rcases member with ⟨entry, inSplit, rfl⟩
    have exact := (mem_splitCounter_left query entry entries ordered).mp inSplit
    exact ⟨⟨entry, exact.1, rfl⟩, exact.2⟩
  · rintro ⟨member, above⟩
    simp only [exceptionDots, Minerva.Order.FiniteSupportConstructors.mem_ofNatList, List.mem_map] at member ⊢
    rcases member with ⟨entry, inEntries, rfl⟩
    exact ⟨entry,
      (mem_splitCounter_left query entry entries ordered).mpr
        ⟨inEntries, above⟩,
      rfl⟩

/-- Insertion preserves every old counter and adds exactly the query. -/
theorem mem_insertCounter (query entry : Counter)
    (entries : List Counter) :
    entry ∈ (insertCounter query entries).2 ↔
      entry = query ∨ entry ∈ entries := by
  induction entries with
  | nil => simp [insertCounter]
  | cons held rest ih =>
      by_cases same : query = held
      · subst held
        simp [insertCounter]
      · by_cases before : query.val < held.val
        · simp [insertCounter, same, before]
        · rcases inserted : insertCounter query rest with ⟨didInsert, following⟩
          simp only [insertCounter, same, before, if_false, inserted,
            List.mem_cons]
          have ih' : entry ∈ following ↔ entry = query ∨ entry ∈ rest := by
            simpa [inserted] using ih
          rw [ih']
          aesop

private theorem inserted_insertCounter (query : Counter)
    (entries : List Counter) (ordered : Ordered entries) :
    (insertCounter query entries).1 = decide (query ∉ entries) := by
  induction entries with
  | nil => simp [insertCounter]
  | cons held rest ih =>
      simp only [Ordered, List.pairwise_cons] at ordered
      rcases ordered with ⟨heldBefore, restOrdered⟩
      by_cases same : query = held
      · subst held
        simp [insertCounter]
      · by_cases before : query.val < held.val
        · have missing : query ∉ rest := by
            intro member
            exact Nat.lt_asymm before (heldBefore query member)
          simp [insertCounter, same, before, missing]
        · rcases inserted : insertCounter query rest with ⟨didInsert, following⟩
          simpa [insertCounter, same, before, inserted] using ih restOrdered

/-- Insertion preserves strict counter order. -/
theorem ordered_insertCounter (query : Counter) (entries : List Counter)
    (ordered : Ordered entries) : Ordered (insertCounter query entries).2 := by
  induction entries with
  | nil => simp [insertCounter, Ordered]
  | cons held rest ih =>
      simp only [Ordered, List.pairwise_cons] at ordered ⊢
      rcases ordered with ⟨heldBefore, restOrdered⟩
      by_cases same : query = held
      · subst held
        simpa [insertCounter] using And.intro heldBefore restOrdered
      · by_cases before : query.val < held.val
        · simp only [insertCounter, same, before, if_false, if_true,
            List.pairwise_cons]
          refine ⟨?_, ⟨heldBefore, restOrdered⟩⟩
          intro entry member
          have source : entry = held ∨ entry ∈ rest := by simpa using member
          rcases source with equal | member
          · subst entry
            exact before
          · exact before.trans (heldBefore entry member)
        · rcases inserted : insertCounter query rest with ⟨didInsert, following⟩
          simp only [insertCounter, same, before, if_false, inserted,
            List.pairwise_cons]
          refine ⟨?_, ?_⟩
          · intro entry member
            have source := (mem_insertCounter query entry rest).mp (by
              simpa [inserted] using member)
            rcases source with equal | old
            · subst entry
              have valueDistinct : held.val ≠ query.val := by
                intro equal
                exact same (UScalar.eq_of_val_eq equal.symm)
              omega
            · exact heldBefore entry old
          · change Ordered following
            simpa [inserted] using ih restOrdered

/-- Insertion adds exactly the query to the denoted exception set. -/
theorem exceptionDots_insertCounter (query : Counter)
    (entries : List Counter) :
    exceptionDots (insertCounter query entries).2 =
      insert query.val (exceptionDots entries) := by
  ext dot
  simp only [exceptionDots, Minerva.Order.FiniteSupportConstructors.mem_ofNatList, List.mem_map, Finset.mem_insert]
  constructor
  · rintro ⟨entry, member, rfl⟩
    rcases (mem_insertCounter query entry entries).mp member with rfl | old
    · exact Or.inl rfl
    · exact Or.inr ⟨entry, old, rfl⟩
  · rintro (rfl | ⟨entry, member, rfl⟩)
    · exact ⟨query, (mem_insertCounter query query entries).mpr (Or.inl rfl), rfl⟩
    · exact ⟨entry, (mem_insertCounter query entry entries).mpr (Or.inr member), rfl⟩

/-- The half-open interval inserted by the external range model. -/
def rangeDots (first : Counter) (count : Nat) : Finset Nat :=
  Finset.Ico first.val (first.val + count)

private theorem insertU64Range_spec (entries : List Counter)
    (first : Counter) (count : Nat) (ordered : Ordered entries)
    (withinWord : first.val + count ≤ 2 ^ 64) :
    Station.CollectionModel.insertU64Range entries first count
      ⦃ result =>
        Ordered result ∧
          exceptionDots result = exceptionDots entries ∪ rangeDots first count ⦄ := by
  induction count generalizing entries first with
  | zero =>
      simp [Station.CollectionModel.insertU64Range, rangeDots, ordered]
  | succ count ih =>
      unfold Station.CollectionModel.insertU64Range
      rw [insertModel_eq_insertCounter]
      simp only [bind_tc_ok]
      rcases inserted : insertCounter first entries with ⟨didInsert, following⟩
      have followingOrdered : Ordered following := by
        simpa [inserted] using ordered_insertCounter first entries ordered
      have followingDots :
          exceptionDots following = insert first.val (exceptionDots entries) := by
        simpa [inserted] using exceptionDots_insertCounter first entries
      by_cases noTail : count = 0
      · subst count
        simp only [if_true]
        refine ⟨followingOrdered, ?_⟩
        rw [followingDots]
        ext dot
        simp [rangeDots]
      · simp only [if_neg noTail]
        step
        have nextValue : result.val = first.val + 1 := result_post
        have nextBound : result.val + count ≤ 2 ^ 64 := by omega
        step with (ih (entries := following) (first := result) followingOrdered
          nextBound)
        refine ⟨result_post1, ?_⟩
        rw [result_post2, followingDots]
        ext dot
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Ico,
          rangeDots]
        constructor
        · rintro ((rfl | old) | interval)
          · exact Or.inr ⟨Nat.le_refl _, by omega⟩
          · exact Or.inl old
          · exact Or.inr ⟨by omega, by omega⟩
        · rintro (old | interval)
          · exact Or.inl (Or.inr old)
          · by_cases atFirst : dot = first.val
            · exact Or.inl (Or.inl atFirst)
            · exact Or.inr ⟨by omega, by omega⟩

theorem extend_range_spec (entries : List Counter) (first last : Counter)
    (ordered : Ordered entries) (nonempty : first.val ≤ last.val) :
    alloc.collections.btree.set.BTreeSet.Insts.CoreIterTraitsCollectExtend.extend
      core.cmp.OrdU64 core.core.clone.CloneGlobal
      (core.iter.traits.collect.IntoIterator.Blanket
        (core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator
          core.iter.range.StepU64))
      ({ entries := entries } : SetModel)
      { start := first, «end» := last, exhausted := false }
      ⦃ result =>
        Ordered result.entries ∧
          exceptionDots result.entries =
            exceptionDots entries ∪ Finset.Icc first.val last.val ⦄ := by
  unfold
    alloc.collections.btree.set.BTreeSet.Insts.CoreIterTraitsCollectExtend.extend
  rw [if_neg (by simpa using nonempty)]
  have withinWord : first.val + (last.val - first.val + 1) ≤ 2 ^ 64 := by
    have lastBound := last.hBounds
    simp only [UScalarTy.numBits] at lastBound
    omega
  step with (insertU64Range_spec entries first
    (last.val - first.val + 1) ordered withinWord)
  refine ⟨result_post1, ?_⟩
  rw [result_post2]
  congr 1
  ext dot
  simp [rangeDots]
  omega

/-- A transient state accepted by absorption. `floor + 1` may be present. -/
def Absorbable (station : State) : Prop :=
  (∀ counter ∈ station.above.entries, station.floor.val < counter.val) ∧
    Ordered station.above.entries

/-- The observable station state has no exception absorbable into its floor. -/
def Canonical (station : State) : Prop :=
  (∀ counter ∈ station.above.entries, station.floor.val + 1 < counter.val) ∧
    Ordered station.above.entries

/-- Extensional relation accepted before representation normalization. -/
def RepresentsRow (station : State) (row : Row Std.U64.max) : Prop :=
  row.Canonical ∧ denote station = row.dots

/-- Canonical refinement from the generated set-backed state to a row. -/
def RefinesRow (station : State) (row : Row Std.U64.max) : Prop :=
  Canonical station ∧ RepresentsRow station row

private theorem mem_erase_strict (query value : U64) (entries : List U64)
    (unique : entries.Nodup) :
    value ∈ entries.erase query ↔ value ≠ query ∧ value ∈ entries := by
  induction entries with
  | nil => simp only [List.erase_nil, List.not_mem_nil, and_false]
  | cons held rest ih =>
      have headAbsent : held ∉ rest := (List.nodup_cons.mp unique).1
      have tailUnique := unique.of_cons
      by_cases same : query = held
      · subst held
        rw [List.erase_cons_head]
        constructor
        · intro member
          refine ⟨?_, List.mem_cons_of_mem query member⟩
          intro equal
          exact headAbsent (equal ▸ member)
        · rintro ⟨distinct, member⟩
          cases List.mem_cons.mp member with
          | inl equal => exact (distinct equal).elim
          | inr member => exact member
      · rw [List.erase_cons_tail (by simpa using Ne.symm same)]
        rw [List.mem_cons, ih tailUnique, List.mem_cons]
        constructor
        · rintro (equal | ⟨distinct, member⟩)
          · subst value
            exact ⟨Ne.symm same, Or.inl rfl⟩
          · exact ⟨distinct, Or.inr member⟩
        · rintro ⟨distinct, equal | member⟩
          · exact Or.inl equal
          · exact Or.inr ⟨distinct, member⟩

private theorem length_erase_of_mem_strict (query : U64) (entries : List U64)
    (present : query ∈ entries) :
    (entries.erase query).length + 1 = entries.length := by
  induction entries with
  | nil => cases present
  | cons held rest ih =>
      by_cases same : query = held
      · subst held
        rw [List.erase_cons_head]
        rfl
      · have tailMember : query ∈ rest := by
          cases List.mem_cons.mp present with
          | inl equal => exact (same equal).elim
          | inr member => exact member
        rw [List.erase_cons_tail (by simpa using Ne.symm same), List.length_cons, List.length_cons]
        have tailLength := ih tailMember
        omega

private theorem ordered_nodup {entries : List U64} (ordered : Ordered entries) :
    entries.Nodup := by
  rw [List.nodup_iff_pairwise_ne]
  exact ordered.imp (by
    intro left right less same
    subst right
    omega)

private theorem mem_exceptionDots_erase (query : U64) (entries : List U64)
    (unique : entries.Nodup) (dot : Nat) :
    dot ∈ exceptionDots (entries.erase query) ↔
      dot ∈ exceptionDots entries ∧ dot ≠ query.val := by
  simp only [exceptionDots, Minerva.Order.FiniteSupportConstructors.mem_ofNatList, List.mem_map]
  constructor
  · rintro ⟨counter, member, rfl⟩
    have erased := (mem_erase_strict query counter entries unique).mp member
    refine ⟨⟨counter, erased.2, rfl⟩, ?_⟩
    intro same
    exact erased.1 (UScalar.eq_of_val_eq same)
  · rintro ⟨⟨counter, member, value⟩, distinct⟩
    refine ⟨counter, (mem_erase_strict query counter entries unique).mpr ⟨?_, member⟩, value⟩
    intro same
    subst counter
    exact distinct value.symm

private theorem exceptionDots_erase (query : Counter) (entries : List Counter)
    (unique : entries.Nodup) :
    exceptionDots (entries.erase query) =
      exceptionDots entries \ {query.val} := by
  ext dot
  simp only [exceptionDots, Minerva.Order.FiniteSupportConstructors.mem_ofNatList, List.mem_map, Finset.mem_sdiff,
    Finset.mem_singleton]
  constructor
  · rintro ⟨counter, member, rfl⟩
    have erased := unique.mem_erase_iff.mp member
    refine ⟨⟨counter, erased.2, rfl⟩, ?_⟩
    intro equal
    exact erased.1 (UScalar.eq_of_val_eq equal)
  · rintro ⟨⟨counter, member, value⟩, distinct⟩
    refine ⟨counter, unique.mem_erase_iff.mpr ⟨?_, member⟩, value⟩
    intro equal
    subst counter
    exact distinct value.symm

private theorem denote_absorb_step
    (floor next : Counter) (entries : List Counter)
    (nextValue : next.val = floor.val + 1)
    (present : next ∈ entries) (unique : entries.Nodup)
    (_above : ∀ counter ∈ entries, floor.val < counter.val) :
    denote { floor := next, above := { entries := entries.erase next } } =
      denote { floor := floor, above := { entries := entries } } := by
  rw [denote, denote]
  apply Finset.ext
  intro dot
  simp only [Minerva.Order.FiniteSupportConstructors.mem_unionNat, Minerva.Order.FiniteSupportConstructors.mem_interval, mem_exceptionDots_erase next entries unique]
  constructor
  · intro membership
    rcases membership with hPrefix | ⟨exception, distinct⟩
    · by_cases oldPrefix : dot ≤ floor.val
      · exact Or.inl ⟨hPrefix.1, oldPrefix⟩
      · have atNext : dot = next.val := by omega
        have nextException : next.val ∈ exceptionDots entries := by
          simp only [exceptionDots, Minerva.Order.FiniteSupportConstructors.mem_ofNatList, List.mem_map]
          exact ⟨next, present, rfl⟩
        exact Or.inr (atNext.symm ▸ nextException)
    · exact Or.inr exception
  · intro membership
    rcases membership with hPrefix | exception
    · exact Or.inl ⟨hPrefix.1, by omega⟩
    · by_cases atNext : dot = next.val
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr ⟨exception, atNext⟩

private theorem absorbable_step
    (floor next : Counter) (entries : List Counter)
    (nextValue : next.val = floor.val + 1)
    (_present : next ∈ entries) (absorbable :
      Absorbable { floor := floor, above := { entries := entries } }) :
    Absorbable
      { floor := next, above := { entries := entries.erase next } } := by
  simp only [Absorbable] at absorbable ⊢
  rcases absorbable with ⟨above, ordered⟩
  refine ⟨?_, ?_⟩
  · intro counter member
    have oldAbove := above counter (List.mem_of_mem_erase member)
    have notNext := ((mem_erase_strict next counter entries (ordered_nodup ordered)).mp member).1
    have distinct : counter.val ≠ next.val := by
      intro same
      exact notNext (UScalar.eq_of_val_eq same)
    omega
  · exact ordered.erase next

private theorem canonical_of_missing_next
    (floor next : Counter) (entries : List Counter)
    (nextValue : next.val = floor.val + 1) (missing : next ∉ entries)
    (absorbable :
      Absorbable { floor := floor, above := { entries := entries } }) :
    Canonical { floor := floor, above := { entries := entries } } := by
  simp only [Absorbable] at absorbable
  simp only [Canonical]
  rcases absorbable with ⟨above, ordered⟩
  refine ⟨?_, ordered⟩
  intro counter member
  have oldAbove := above counter member
  have notNext : counter.val ≠ next.val := by
    intro equal
    exact missing (UScalar.eq_of_val_eq equal.symm ▸ member)
  omega

private theorem canonical_at_ceiling (floor : Counter) (entries : List Counter)
    (atCeiling : floor.val = Std.U64.max)
    (absorbable :
      Absorbable { floor := floor, above := { entries := entries } }) :
    Canonical { floor := floor, above := { entries := entries } } := by
  simp only [Absorbable] at absorbable
  simp only [Canonical]
  rcases absorbable with ⟨above, ordered⟩
  refine ⟨?_, ordered⟩
  intro counter member
  have counterBound := counter.hBounds
  have oldAbove := above counter member
  change counter.val < 2 ^ 64 at counterBound
  simp only [Std.U64.max, Std.U64.numBits, UScalarTy.numBits] at atCeiling
  omega

private theorem increment_below_maximum (floor : U64)
    (below : floor < MinervaExtract.ScalarLiterals.maxU64) :
    ∃ next, (floor + MinervaExtract.ScalarLiterals.oneU64 : Result U64) = .ok next ∧
      next.val = floor.val + 1 := by
  have bounded : floor.val + 1 < 2 ^ 64 := by
    change floor.val < 2 ^ 64 - 1 at below
    omega
  let next : U64 := U64.ofNatCore (floor.val + 1) bounded
  refine ⟨next, ?_, rfl⟩
  change UScalar.tryMk .U64 (floor.val + 1) = .ok next
  unfold UScalar.tryMk UScalar.tryMkOpt
  have check : UScalar.check_bounds .U64 (floor.val + 1) := by
    simpa only [UScalar.check_bounds, UScalarTy.numBits, decide_eq_true_eq] using bounded
  rw [dif_pos check]
  rfl

/-- Exact normal one-call classification of the actual generated absorption body. -/
theorem absorb_body_normal_cases (state : Station.State)
    (input : Absorbable state) :
    ∃ flow, minerva.metis.dot_set.station.StationDots.absorb_loop.body state = .ok flow ∧
      match flow with
      | .cont next =>
          Absorbable next ∧ denote next = denote state ∧
            state.floor.val ≤ next.floor.val ∧
            next.above.entries.length < state.above.entries.length
      | .done (floor, above) =>
          Canonical { floor, above } ∧
            denote { floor, above } = denote state ∧
            state.floor.val ≤ floor.val := by
  rcases state with ⟨floor, ⟨entries⟩⟩
  unfold minerva.metis.dot_set.station.StationDots.absorb_loop.body
  by_cases below : floor < MinervaExtract.ScalarLiterals.maxU64
  · rw [if_pos below]
    obtain ⟨next, added, nextValue⟩ := increment_below_maximum floor below
    rw [added]
    simp only [bind_tc_ok]
    rw [remove_eq_eraseCounter, eraseCounter_eq]
    simp only [bind_tc_ok]
    by_cases present : next ∈ entries
    · refine ⟨.cont { floor := next, above := { entries := entries.erase next } }, ?_, ?_⟩
      · simp only [present, decide_true]
        rfl
      · refine ⟨absorbable_step floor next entries nextValue present input,
          denote_absorb_step floor next entries nextValue present (ordered_nodup input.2) input.1,
          ?_, ?_⟩
        · change floor.val ≤ next.val
          omega
        · have length := length_erase_of_mem_strict next entries present
          change (entries.erase next).length < entries.length
          omega
    · refine ⟨.done (floor, { entries := entries }), ?_, ?_⟩
      · simp only [present, decide_false, List.erase_eq_self_iff.mpr present]
        rfl
      · exact ⟨canonical_of_missing_next floor next entries nextValue present input,
          rfl, Nat.le_refl _⟩
  · rw [if_neg below]
    refine ⟨.done (floor, { entries := entries }), rfl, ?_⟩
    refine ⟨canonical_at_ceiling floor entries ?_ input, rfl, Nat.le_refl _⟩
    have bound := floor.hBounds
    change floor.val < 2 ^ 64 at bound
    change ¬floor.val < 2 ^ 64 - 1 at below
    simp only [Std.U64.max, Std.U64.numBits, UScalarTy.numBits]
    omega

private def AbsorbBodyPost (station : State) :
    ControlFlow State (Counter × SetModel) → Prop
  | .cont next =>
      Absorbable next ∧ denote next = denote station ∧
        station.floor.val ≤ next.floor.val ∧
        next.above.entries.length < station.above.entries.length
  | .done (floor, above) =>
      let result : State := { floor := floor, above := above }
      Canonical result ∧ denote result = denote station ∧
        station.floor.val ≤ result.floor.val

@[local step]
private theorem absorb_body_spec (station : State)
    (absorbable : Absorbable station) :
    minerva.metis.dot_set.station.StationDots.absorb_loop.body station
      ⦃ result => AbsorbBodyPost station result ⦄ := by
  obtain ⟨flow, actual, post⟩ := absorb_body_normal_cases station absorbable
  rw [actual]
  cases flow <;> exact post

/-- The generated loop terminates by consuming one exceptional counter per
    continuation and returns the canonical representative of the same dots. -/
theorem absorb_loop_spec (station : State) (absorbable : Absorbable station) :
    minerva.metis.dot_set.station.StationDots.absorb_loop station
      ⦃ floor above =>
        let result : State := { floor := floor, above := above }
        Canonical result ∧ denote result = denote station ∧
          station.floor.val ≤ result.floor.val ⦄ := by
  unfold minerva.metis.dot_set.station.StationDots.absorb_loop
  let target := denote station
  apply loop.spec_decr_nat
    (measure := fun (state : State) => state.above.entries.length)
    (inv := fun state =>
      Absorbable state ∧ denote state = target ∧
        station.floor.val ≤ state.floor.val)
    (post := fun result =>
      let state : State := { floor := result.1, above := result.2 }
      Canonical state ∧ denote state = target ∧
        station.floor.val ≤ state.floor.val)
    (body := fun state =>
      minerva.metis.dot_set.station.StationDots.absorb_loop.body state)
    (x := station)
  · intro state invariant
    rcases invariant with ⟨stateAbsorbable, stateMeaning, stateFloor⟩
    step with absorb_body_spec
    cases r with
    | cont next =>
        simp only [AbsorbBodyPost] at r_post
        rcases r_post with
          ⟨nextAbsorbable, nextMeaning, floorStep, measureStep⟩
        exact ⟨nextAbsorbable, nextMeaning.trans stateMeaning,
          stateFloor.trans floorStep, measureStep⟩
    | done result =>
        rcases result with ⟨floor, above⟩
        simp only [AbsorbBodyPost] at r_post ⊢
        rcases r_post with ⟨canonical, meaning, floorStep⟩
        exact ⟨canonical, meaning.trans stateMeaning,
          stateFloor.trans floorStep⟩
  · exact ⟨absorbable, rfl, Nat.le_refl _⟩

private theorem absorb_method_spec (station : State)
    (absorbable : Absorbable station) :
    minerva.metis.dot_set.station.StationDots.absorb station
      ⦃ result =>
        Canonical result ∧ denote result = denote station ∧
          station.floor.val ≤ result.floor.val ⦄ := by
  unfold minerva.metis.dot_set.station.StationDots.absorb
  step with absorb_loop_spec
  exact ⟨i_post1, i_post2, i_post3⟩

/-- The source-linked extraction root preserves the station denotation while
    normalizing the concrete representation and monotonically raising its floor. -/
theorem absorb_spec (station : State) (absorbable : Absorbable station) :
    minerva.metis.dot_set.station.station_dots_absorb_extraction_root station
      ⦃ result =>
        Canonical result ∧ denote result = denote station ∧
          station.floor.val ≤ result.floor.val ⦄ := by
  unfold minerva.metis.dot_set.station.station_dots_absorb_extraction_root
  exact absorb_method_spec station absorbable

/-- Absorption turns an extensional row representation into a canonical
    refinement of the same certified row. -/
theorem absorb_refines_row (station : State) (row : Row Std.U64.max)
    (absorbable : Absorbable station) (represents : RepresentsRow station row) :
    minerva.metis.dot_set.station.station_dots_absorb_extraction_root station
      ⦃ result =>
        RefinesRow result row ∧ station.floor.val ≤ result.floor.val ⦄ := by
  step with absorb_spec
  rcases represents with ⟨rowCanonical, stationMeaning⟩
  refine ⟨?_, result_post3⟩
  exact ⟨result_post1, rowCanonical,
    result_post2.trans stationMeaning⟩

/-! ## Station merge -/

/-- Pure fold induced by one generated merge iterator. Only counters above the
    selected floor survive into the exceptional set. -/
def mergeEntries (floor : Counter) : List Counter → List Counter → List Counter
  | entries, [] => entries
  | entries, dot :: rest =>
      mergeEntries floor
        (if floor.val < dot.val then (insertCounter dot entries).2 else entries)
        rest

private theorem mem_mergeEntries (floor query : Counter)
    (entries schedule : List Counter) :
    query ∈ mergeEntries floor entries schedule ↔
      query ∈ entries ∨ (query ∈ schedule ∧ floor.val < query.val) := by
  induction schedule generalizing entries with
  | nil => simp [mergeEntries]
  | cons dot rest ih =>
      by_cases above : floor.val < dot.val
      · rw [mergeEntries, if_pos above, ih,
          mem_insertCounter]
        aesop
      · rw [mergeEntries, if_neg above, ih]
        simp only [List.mem_cons]
        constructor
        · rintro (old | ⟨scheduled, queryAbove⟩)
          · exact Or.inl old
          · exact Or.inr ⟨Or.inr scheduled, queryAbove⟩
        · rintro (old | ⟨rfl | scheduled, queryAbove⟩)
          · exact Or.inl old
          · exact (above queryAbove).elim
          · exact Or.inr ⟨scheduled, queryAbove⟩

private theorem ordered_mergeEntries (floor : Counter)
    (entries schedule : List Counter) (ordered : Ordered entries) :
    Ordered (mergeEntries floor entries schedule) := by
  induction schedule generalizing entries with
  | nil => simpa [mergeEntries]
  | cons dot rest ih =>
      by_cases above : floor.val < dot.val
      · rw [mergeEntries, if_pos above]
        exact ih _ (ordered_insertCounter dot entries ordered)
      · rw [mergeEntries, if_neg above]
        exact ih entries ordered

private theorem above_mergeEntries (floor : Counter)
    (entries schedule : List Counter)
    (aboveEntries : ∀ counter ∈ entries, floor.val < counter.val) :
    ∀ counter ∈ mergeEntries floor entries schedule,
      floor.val < counter.val := by
  intro counter member
  rcases (mem_mergeEntries floor counter entries schedule).mp member with
    old | inserted
  · exact aboveEntries counter old
  · exact inserted.2

private theorem exceptionDots_mergeEntries (floor : Counter)
    (entries schedule : List Counter) :
    exceptionDots (mergeEntries floor entries schedule) =
      exceptionDots entries ∪
        (exceptionDots schedule).filter fun dot => floor.val < dot := by
  ext dot
  simp only [exceptionDots, Minerva.Order.FiniteSupportConstructors.mem_ofNatList, List.mem_map,
    Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ⟨query, member, rfl⟩
    rcases (mem_mergeEntries floor query entries schedule).mp member with
      old | inserted
    · exact Or.inl ⟨query, old, rfl⟩
    · exact Or.inr ⟨⟨query, inserted.1, rfl⟩, inserted.2⟩
  · rintro (⟨query, member, rfl⟩ | ⟨⟨query, member, rfl⟩, above⟩)
    · exact ⟨query,
        (mem_mergeEntries floor query entries schedule).mpr (Or.inl member),
        rfl⟩
    · exact ⟨query,
        (mem_mergeEntries floor query entries schedule).mpr
          (Or.inr ⟨member, above⟩),
        rfl⟩

private theorem exception_above_floor (station : State)
    (canonical : Canonical station) {dot : Nat}
    (exceptional : dot ∈ exceptionDots station.above.entries) :
    station.floor.val + 1 < dot := by
  simp only [exceptionDots, Minerva.Order.FiniteSupportConstructors.mem_ofNatList, List.mem_map] at exceptional
  rcases exceptional with ⟨counter, member, rfl⟩
  exact canonical.1 counter member

private theorem merge_body_nil (floor : Counter) (entries : List Counter) :
    minerva.metis.dot_set.station.StationDots.merge_loop0.body floor
        { remaining := [] } ({ entries := entries } : SetModel) =
      ok (.done ({ entries := entries } : SetModel)) := by
  simp [minerva.metis.dot_set.station.StationDots.merge_loop0.body,
    alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next]

private theorem merge_body_cons (floor dot : Counter)
    (rest entries : List Counter) :
    minerva.metis.dot_set.station.StationDots.merge_loop0.body floor
        { remaining := dot :: rest } ({ entries := entries } : SetModel) =
      ok (.cont ({ remaining := rest },
        ({ entries :=
            if floor.val < dot.val then (insertCounter dot entries).2
            else entries } : SetModel))) := by
  unfold minerva.metis.dot_set.station.StationDots.merge_loop0.body
  simp only [
    alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next,
    bind_tc_ok]
  by_cases above : floor.val < dot.val
  · simp [insert_eq_insertCounter, above]
  · simp [above]

private theorem merge_loop_fold
    (run : alloc.collections.btree.set.Iter Counter → Counter → SetModel →
      Result SetModel)
    (body : Counter → alloc.collections.btree.set.Iter Counter → SetModel →
      Result (ControlFlow
        (alloc.collections.btree.set.Iter Counter × SetModel) SetModel))
    (loop_eq : ∀ iter floor above,
      run iter floor above =
        loop (fun state => body floor state.1 state.2) (iter, above))
    (body_nil : ∀ floor entries,
      body floor { remaining := [] } { entries := entries } =
        ok (.done ({ entries := entries } : SetModel)))
    (body_cons : ∀ floor dot rest entries,
      body floor { remaining := dot :: rest } { entries := entries } =
        ok (.cont ({ remaining := rest },
          ({ entries :=
              if floor.val < dot.val then (insertCounter dot entries).2
              else entries } : SetModel))))
    (iter : alloc.collections.btree.set.Iter Counter) (floor : Counter)
    (above : SetModel) :
    run iter floor above
      ⦃ result => result =
        { entries := mergeEntries floor above.entries iter.remaining } ⦄ := by
  rw [loop_eq]
  let target := mergeEntries floor above.entries iter.remaining
  apply loop.spec_decr_nat
    (measure := fun (state : alloc.collections.btree.set.Iter Counter × SetModel) =>
      state.1.remaining.length)
    (inv := fun state =>
      mergeEntries floor state.2.entries state.1.remaining = target)
    (post := fun result => result = ({ entries := target } : SetModel))
    (body := fun state => body floor state.1 state.2)
    (x := (iter, above))
  · intro state invariant
    rcases state with ⟨⟨schedule⟩, ⟨entries⟩⟩
    cases schedule with
    | nil =>
        rw [body_nil]
        congr
    | cons dot rest =>
        rw [body_cons]
        simpa [mergeEntries] using invariant
  · rfl

private theorem merge_loop0_fold
    (iter : alloc.collections.btree.set.Iter Counter) (floor : Counter)
    (above : SetModel) :
    minerva.metis.dot_set.station.StationDots.merge_loop0 iter floor above
      ⦃ result => result =
        { entries := mergeEntries floor above.entries iter.remaining } ⦄ := by
  apply merge_loop_fold
    minerva.metis.dot_set.station.StationDots.merge_loop0
    minerva.metis.dot_set.station.StationDots.merge_loop0.body
  · intro iter floor above
    rfl
  · exact merge_body_nil
  · exact merge_body_cons

private theorem merge_loop1_fold
    (iter : alloc.collections.btree.set.Iter Counter) (floor : Counter)
    (above : SetModel) :
    minerva.metis.dot_set.station.StationDots.merge_loop1 iter floor above
      ⦃ result => result =
        { entries := mergeEntries floor above.entries iter.remaining } ⦄ := by
  apply merge_loop_fold
    minerva.metis.dot_set.station.StationDots.merge_loop1
    minerva.metis.dot_set.station.StationDots.merge_loop1.body
  · intro iter floor above
    rfl
  · intro floor entries
    simp [minerva.metis.dot_set.station.StationDots.merge_loop1.body,
      alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next]
  · intro floor dot rest entries
    unfold minerva.metis.dot_set.station.StationDots.merge_loop1.body
    simp only [
      alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next,
      bind_tc_ok]
    by_cases above : floor.val < dot.val
    · simp [insert_eq_insertCounter, above]
    · simp [above]

private theorem max_trait_eq (left right : Counter) :
    core.cmp.Ord.max.default core.cmp.OrdU64.partialOrdInst.lt left right =
      ok (if left.val < right.val then right else left) := by
  unfold core.cmp.Ord.max.default core.cmp.Ord.max_body
  simp [core.cmp.impls.PartialOrdU64.lt]
  split <;> rfl

private theorem merge_pre_absorb (left right : State)
    (leftCanonical : Canonical left) (rightCanonical : Canonical right) :
    let floor := if left.floor.val < right.floor.val then right.floor else left.floor
    let entries := mergeEntries floor
      (mergeEntries floor [] left.above.entries) right.above.entries
    Absorbable { floor, above := { entries := entries } } ∧
      denote { floor, above := { entries := entries } } =
        denote left ∪ denote right := by
  simp only
  have leftExceptional : ∀ {dot},
      dot ∈ exceptionDots left.above.entries → left.floor.val + 1 < dot :=
    fun exceptional => exception_above_floor left leftCanonical exceptional
  have rightExceptional : ∀ {dot},
      dot ∈ exceptionDots right.above.entries → right.floor.val + 1 < dot :=
    fun exceptional => exception_above_floor right rightCanonical exceptional
  rcases leftCanonical with ⟨leftAbove, leftOrdered⟩
  rcases rightCanonical with ⟨rightAbove, rightOrdered⟩
  let floor := if left.floor.val < right.floor.val then right.floor else left.floor
  let entries := mergeEntries floor
    (mergeEntries floor [] left.above.entries) right.above.entries
  have emptyOrdered : Ordered ([] : List Counter) := by simp [Ordered]
  have firstOrdered := ordered_mergeEntries floor [] left.above.entries emptyOrdered
  have entriesOrdered :=
    ordered_mergeEntries floor _ right.above.entries firstOrdered
  have entriesAbove : ∀ counter ∈ entries, floor.val < counter.val :=
    above_mergeEntries floor _ right.above.entries
      (above_mergeEntries floor [] left.above.entries (by simp))
  refine ⟨⟨entriesAbove, entriesOrdered⟩, ?_⟩
  change denote ({ floor := floor, above := { entries := entries } } : State) =
    denote left ∪ denote right
  rw [denote, exceptionDots_mergeEntries, exceptionDots_mergeEntries]
  rw [show exceptionDots [] = ∅ by rfl, Finset.empty_union]
  ext dot
  simp only [denote, Minerva.Order.FiniteSupportConstructors.mem_unionNat, Finset.mem_union, Minerva.Order.FiniteSupportConstructors.mem_interval, Finset.mem_filter]
  have leftFloorLe : left.floor.val ≤ floor.val := by
    dsimp [floor]
    split <;> omega
  have rightFloorLe : right.floor.val ≤ floor.val := by
    dsimp [floor]
    split <;> omega
  have floorChoice : floor = left.floor ∨ floor = right.floor := by
    dsimp [floor]
    split <;> simp_all
  constructor
  · rintro (inPrefix | leftException | rightException)
    · rcases floorChoice with floorLeft | floorRight
      · exact Or.inl (Or.inl ⟨inPrefix.1, by simpa [floorLeft] using inPrefix.2⟩)
      · exact Or.inr (Or.inl ⟨inPrefix.1, by simpa [floorRight] using inPrefix.2⟩)
    · exact Or.inl (Or.inr leftException.1)
    · exact Or.inr (Or.inr rightException.1)
  · rintro ((leftPrefix | leftException) | rightPrefix | rightException)
    · exact Or.inl ⟨leftPrefix.1, leftPrefix.2.trans leftFloorLe⟩
    · by_cases withinFloor : dot ≤ floor.val
      · exact Or.inl ⟨by
          have := leftExceptional leftException
          omega, withinFloor⟩
      · exact Or.inr (Or.inl ⟨leftException, by omega⟩)
    · exact Or.inl ⟨rightPrefix.1, rightPrefix.2.trans rightFloorLe⟩
    · by_cases withinFloor : dot ≤ floor.val
      · exact Or.inl ⟨by
          have := rightExceptional rightException
          omega, withinFloor⟩
      · exact Or.inr (Or.inr ⟨rightException, by omega⟩)

/-- The generated source implementation of `StationDots::merge` is the
    canonical representative of finite-support union. -/
theorem merge_spec (left right : State)
    (leftCanonical : Canonical left) (rightCanonical : Canonical right) :
    minerva.metis.dot_set.station.station_dots_merge_extraction_root left right
      ⦃ result =>
        Canonical result ∧ denote result = denote left ∪ denote right ⦄ := by
  unfold minerva.metis.dot_set.station.station_dots_merge_extraction_root
    minerva.metis.dot_set.station.StationDots.merge
  rw [max_trait_eq]
  simp only [bind_tc_ok,
    alloc.collections.btree.set.BTreeSetTGlobal.new,
    SharedABTreeSet.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter]
  step with merge_loop0_fold
  step with merge_loop1_fold
  have pre : Absorbable
        { floor := if left.floor.val < right.floor.val then right.floor else left.floor,
          above := above2 } ∧
      denote
          { floor := if left.floor.val < right.floor.val then right.floor else left.floor,
            above := above2 } =
        denote left ∪ denote right := by
    rw [above2_post, above1_post]
    exact merge_pre_absorb left right leftCanonical rightCanonical
  step with (absorb_method_spec _ pre.1)
  exact ⟨result_post1, result_post2.trans pre.2⟩

/-! ## Station intersection -/

/-- Pure spelling of ordered-set intersection. -/
private def commonEntries (left right : List Counter) : List Counter :=
  left.filter fun entry => entry ∈ right

private theorem containsModel_eq_mem (query : Counter)
    (entries : List Counter) (ordered : Ordered entries) :
    Station.CollectionModel.contains core.cmp.OrdU64 query entries =
      ok (decide (query ∈ entries)) := by
  induction entries with
  | nil => rfl
  | cons held rest ih =>
      simp only [Ordered, List.pairwise_cons] at ordered
      rcases ordered with ⟨heldBefore, restOrdered⟩
      rcases lt_trichotomy query.val held.val with less | equal | greater
      · have distinct : query ≠ held := by
          intro same
          subst held
          omega
        have missing : query ∉ rest := by
          intro member
          exact Nat.lt_asymm less (heldBefore query member)
        simp [Station.CollectionModel.contains, core.cmp.OrdU64,
          core.cmp.impls.OrdU64.cmp, Nat.compare_eq_lt.mpr less, distinct,
          missing]
      · have same : query = held := UScalar.eq_of_val_eq equal
        subst held
        simp [Station.CollectionModel.contains, core.cmp.OrdU64,
          core.cmp.impls.OrdU64.cmp]
      · have distinct : query ≠ held := by
          intro same
          subst held
          omega
        simp [Station.CollectionModel.contains, core.cmp.OrdU64,
          core.cmp.impls.OrdU64.cmp, Nat.compare_eq_gt.mpr greater,
          distinct, ih restOrdered]

private theorem intersectionModel_eq_commonEntries
    (left right : List Counter) (rightOrdered : Ordered right) :
    Station.CollectionModel.intersection core.cmp.OrdU64 right left =
      ok (commonEntries left right) := by
  induction left with
  | nil => rfl
  | cons entry rest ih =>
      rw [Station.CollectionModel.intersection,
        containsModel_eq_mem entry right rightOrdered, ih]
      by_cases present : entry ∈ right <;> simp [commonEntries, present]

/-- Entries selected by one inclusive ordered range. -/
private def rangeEntries (lower upper : Counter)
    (entries : List Counter) : List Counter :=
  entries.filter fun entry => lower.val ≤ entry.val ∧ entry.val ≤ upper.val

private theorem aboveLowerIncluded_eq (lower entry : Counter) :
    Station.CollectionModel.aboveLowerBound core.cmp.OrdU64
      (core.borrow.Borrow.Blanket Counter) (.Included lower) entry =
        ok (decide (lower.val ≤ entry.val)) := by
  rcases lt_trichotomy entry.val lower.val with below | equal | above
  · simp [Station.CollectionModel.aboveLowerBound,
      core.borrow.Borrow.Blanket.borrow, core.cmp.impls.OrdU64.cmp,
      Nat.compare_eq_lt.mpr below]
    all_goals omega
  · have same : entry = lower := UScalar.eq_of_val_eq equal
    subst entry
    simp [Station.CollectionModel.aboveLowerBound,
      core.borrow.Borrow.Blanket.borrow,
      core.cmp.impls.OrdU64.cmp]
  · simp [Station.CollectionModel.aboveLowerBound,
      core.borrow.Borrow.Blanket.borrow, core.cmp.impls.OrdU64.cmp,
      Nat.compare_eq_gt.mpr above]
    all_goals omega

private theorem belowUpperIncluded_eq (upper entry : Counter) :
    Station.CollectionModel.belowUpperBound core.cmp.OrdU64
      (core.borrow.Borrow.Blanket Counter) (.Included upper) entry =
        ok (decide (entry.val ≤ upper.val)) := by
  rcases lt_trichotomy entry.val upper.val with below | equal | above
  · simp [Station.CollectionModel.belowUpperBound,
      core.borrow.Borrow.Blanket.borrow, core.cmp.impls.OrdU64.cmp,
      Nat.compare_eq_lt.mpr below]
    all_goals omega
  · have same : entry = upper := UScalar.eq_of_val_eq equal
    subst entry
    simp [Station.CollectionModel.belowUpperBound,
      core.borrow.Borrow.Blanket.borrow,
      core.cmp.impls.OrdU64.cmp]
  · simp [Station.CollectionModel.belowUpperBound,
      core.borrow.Borrow.Blanket.borrow, core.cmp.impls.OrdU64.cmp,
      Nat.compare_eq_gt.mpr above]
    all_goals omega

private theorem selectRange_eq_rangeEntries (lower upper : Counter)
    (entries : List Counter) :
    Station.CollectionModel.selectRange core.cmp.OrdU64
      (core.borrow.Borrow.Blanket Counter)
      (.Included lower) (.Included upper) entries =
        ok (rangeEntries lower upper entries) := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
      rw [Station.CollectionModel.selectRange,
        aboveLowerIncluded_eq, belowUpperIncluded_eq, ih]
      by_cases aboveLower : lower.val ≤ entry.val <;>
        by_cases belowUpper : entry.val ≤ upper.val <;>
          simp [rangeEntries, aboveLower, belowUpper]

/-- Ordered insertion fold used by every generated intersection iterator. -/
private def collectEntries : List Counter → List Counter → List Counter
  | entries, [] => entries
  | entries, dot :: rest =>
      collectEntries (insertCounter dot entries).2 rest

private theorem mem_collectEntries (query : Counter)
    (entries schedule : List Counter) :
    query ∈ collectEntries entries schedule ↔
      query ∈ entries ∨ query ∈ schedule := by
  induction schedule generalizing entries with
  | nil => simp [collectEntries]
  | cons dot rest ih =>
      rw [collectEntries, ih, mem_insertCounter]
      aesop

private theorem ordered_collectEntries (entries schedule : List Counter)
    (ordered : Ordered entries) : Ordered (collectEntries entries schedule) := by
  induction schedule generalizing entries with
  | nil => simpa [collectEntries]
  | cons dot rest ih =>
      rw [collectEntries]
      exact ih _ (ordered_insertCounter dot entries ordered)

private theorem exceptionDots_collectEntries (entries schedule : List Counter) :
    exceptionDots (collectEntries entries schedule) =
      exceptionDots entries ∪ exceptionDots schedule := by
  ext dot
  simp only [exceptionDots, Minerva.Order.FiniteSupportConstructors.mem_ofNatList, List.mem_map,
    Finset.mem_union]
  constructor
  · rintro ⟨query, member, rfl⟩
    rcases (mem_collectEntries query entries schedule).mp member with old | added
    · exact Or.inl ⟨query, old, rfl⟩
    · exact Or.inr ⟨query, added, rfl⟩
  · rintro (⟨query, member, rfl⟩ | ⟨query, member, rfl⟩)
    · exact ⟨query, (mem_collectEntries query entries schedule).mpr
        (Or.inl member), rfl⟩
    · exact ⟨query, (mem_collectEntries query entries schedule).mpr
        (Or.inr member), rfl⟩

private theorem exceptionDots_commonEntries (left right : List Counter) :
    exceptionDots (commonEntries left right) =
      exceptionDots left ∩ exceptionDots right := by
  ext dot
  simp only [exceptionDots, commonEntries, Minerva.Order.FiniteSupportConstructors.mem_ofNatList, List.mem_map,
    List.mem_filter, Finset.mem_inter]
  constructor
  · rintro ⟨counter, ⟨inLeft, inRight⟩, rfl⟩
    exact ⟨⟨counter, inLeft, rfl⟩,
      ⟨counter, of_decide_eq_true inRight, rfl⟩⟩
  · rintro ⟨⟨leftCounter, inLeft, value⟩,
      ⟨rightCounter, inRight, rightValue⟩⟩
    have same : leftCounter = rightCounter :=
      UScalar.eq_of_val_eq (value.trans rightValue.symm)
    subst rightCounter
    exact ⟨leftCounter, ⟨inLeft, decide_eq_true inRight⟩, value⟩

private theorem exceptionDots_rangeEntries (lower upper : Counter)
    (entries : List Counter) :
    exceptionDots (rangeEntries lower upper entries) =
      exceptionDots entries ∩ Finset.Icc lower.val upper.val := by
  ext dot
  simp only [exceptionDots, rangeEntries, Minerva.Order.FiniteSupportConstructors.mem_ofNatList, List.mem_map,
    List.mem_filter, Finset.mem_inter, Finset.mem_Icc]
  constructor
  · rintro ⟨counter, ⟨member, bounds⟩, rfl⟩
    exact ⟨⟨counter, member, rfl⟩, of_decide_eq_true bounds⟩
  · rintro ⟨⟨counter, member, rfl⟩, bounds⟩
    exact ⟨counter, ⟨member, decide_eq_true bounds⟩, rfl⟩

private theorem collect_common_comm (left right : List Counter) :
    collectEntries [] (commonEntries left right) =
      collectEntries [] (commonEntries right left) := by
  apply List.Pairwise.eq_of_mem_iff
    (ordered_collectEntries [] _ (by simp [Ordered]))
    (ordered_collectEntries [] _ (by simp [Ordered]))
  intro counter
  simp only [mem_collectEntries, List.not_mem_nil, false_or,
    commonEntries, List.mem_filter]
  constructor
  · rintro ⟨inLeft, inRight⟩
    exact ⟨of_decide_eq_true inRight, decide_eq_true inLeft⟩
  · rintro ⟨inRight, inLeft⟩
    exact ⟨of_decide_eq_true inLeft, decide_eq_true inRight⟩

private theorem collect_intersection_loop_fold
    (run : alloc.collections.btree.set.Intersection Counter Global → SetModel →
      Result SetModel)
    (body : alloc.collections.btree.set.Intersection Counter Global → SetModel →
      Result (ControlFlow
        (alloc.collections.btree.set.Intersection Counter Global × SetModel)
        SetModel))
    (loopEq : ∀ iter above,
      run iter above = loop (fun state => body state.1 state.2) (iter, above))
    (bodyNil : ∀ entries,
      body { remaining := [] } { entries := entries } =
        ok (.done ({ entries := entries } : SetModel)))
    (bodyCons : ∀ dot rest entries,
      body { remaining := dot :: rest } { entries := entries } =
        ok (.cont ({ remaining := rest },
          ({ entries := (insertCounter dot entries).2 } : SetModel))))
    (iter : alloc.collections.btree.set.Intersection Counter Global)
    (above : SetModel) :
    run iter above
      ⦃ result => result =
        { entries := collectEntries above.entries iter.remaining } ⦄ := by
  rw [loopEq]
  let target := collectEntries above.entries iter.remaining
  apply loop.spec_decr_nat
    (measure := fun (state :
      alloc.collections.btree.set.Intersection Counter Global × SetModel) =>
      state.1.remaining.length)
    (inv := fun state =>
      collectEntries state.2.entries state.1.remaining = target)
    (post := fun result => result = ({ entries := target } : SetModel))
    (body := fun state => body state.1 state.2)
    (x := (iter, above))
  · intro state invariant
    rcases state with ⟨⟨schedule⟩, ⟨entries⟩⟩
    cases schedule with
    | nil =>
        rw [bodyNil]
        congr
    | cons dot rest =>
        rw [bodyCons]
        simpa [collectEntries] using invariant
  · rfl

private theorem collect_range_loop_fold
    (run : alloc.collections.btree.set.Range Counter → SetModel → Result SetModel)
    (body : alloc.collections.btree.set.Range Counter → SetModel →
      Result (ControlFlow
        (alloc.collections.btree.set.Range Counter × SetModel) SetModel))
    (loopEq : ∀ iter above,
      run iter above = loop (fun state => body state.1 state.2) (iter, above))
    (bodyNil : ∀ entries,
      body { remaining := [] } { entries := entries } =
        ok (.done ({ entries := entries } : SetModel)))
    (bodyCons : ∀ dot rest entries,
      body { remaining := dot :: rest } { entries := entries } =
        ok (.cont ({ remaining := rest },
          ({ entries := (insertCounter dot entries).2 } : SetModel))))
    (iter : alloc.collections.btree.set.Range Counter) (above : SetModel) :
    run iter above
      ⦃ result => result =
        { entries := collectEntries above.entries iter.remaining } ⦄ := by
  rw [loopEq]
  let target := collectEntries above.entries iter.remaining
  apply loop.spec_decr_nat
    (measure := fun (state :
      alloc.collections.btree.set.Range Counter × SetModel) =>
      state.1.remaining.length)
    (inv := fun state =>
      collectEntries state.2.entries state.1.remaining = target)
    (post := fun result => result = ({ entries := target } : SetModel))
    (body := fun state => body state.1 state.2)
    (x := (iter, above))
  · intro state invariant
    rcases state with ⟨⟨schedule⟩, ⟨entries⟩⟩
    cases schedule with
    | nil =>
        rw [bodyNil]
        congr
    | cons dot rest =>
        rw [bodyCons]
        simpa [collectEntries] using invariant
  · rfl

private theorem intersect_loop0_fold
    (iter : alloc.collections.btree.set.Intersection Counter Global)
    (above : SetModel) :
    minerva.metis.dot_set.station.StationDots.intersect_loop0 iter above
      ⦃ result => result =
        { entries := collectEntries above.entries iter.remaining } ⦄ := by
  apply collect_intersection_loop_fold
    minerva.metis.dot_set.station.StationDots.intersect_loop0
    minerva.metis.dot_set.station.StationDots.intersect_loop0.body
  · intros
    rfl
  · intro entries
    simp [minerva.metis.dot_set.station.StationDots.intersect_loop0.body,
      alloc.collections.btree.set.Intersection.Insts.CoreIterTraitsIteratorIteratorSharedAT.next]
  · intro dot rest entries
    unfold minerva.metis.dot_set.station.StationDots.intersect_loop0.body
    simp [
      alloc.collections.btree.set.Intersection.Insts.CoreIterTraitsIteratorIteratorSharedAT.next,
      insert_eq_insertCounter]

private theorem intersect_loop3_fold
    (iter : alloc.collections.btree.set.Intersection Counter Global)
    (above : SetModel) :
    minerva.metis.dot_set.station.StationDots.intersect_loop3 iter above
      ⦃ result => result =
        { entries := collectEntries above.entries iter.remaining } ⦄ := by
  apply collect_intersection_loop_fold
    minerva.metis.dot_set.station.StationDots.intersect_loop3
    minerva.metis.dot_set.station.StationDots.intersect_loop3.body
  · intros
    rfl
  · intro entries
    simp [minerva.metis.dot_set.station.StationDots.intersect_loop3.body,
      alloc.collections.btree.set.Intersection.Insts.CoreIterTraitsIteratorIteratorSharedAT.next]
  · intro dot rest entries
    unfold minerva.metis.dot_set.station.StationDots.intersect_loop3.body
    simp [
      alloc.collections.btree.set.Intersection.Insts.CoreIterTraitsIteratorIteratorSharedAT.next,
      insert_eq_insertCounter]

private theorem intersect_loop1_fold
    (iter : alloc.collections.btree.set.Range Counter) (above : SetModel) :
    minerva.metis.dot_set.station.StationDots.intersect_loop1 iter above
      ⦃ result => result =
        { entries := collectEntries above.entries iter.remaining } ⦄ := by
  apply collect_range_loop_fold
    minerva.metis.dot_set.station.StationDots.intersect_loop1
    minerva.metis.dot_set.station.StationDots.intersect_loop1.body
  · intros
    rfl
  · intro entries
    simp [minerva.metis.dot_set.station.StationDots.intersect_loop1.body,
      alloc.collections.btree.set.Range.Insts.CoreIterTraitsIteratorIteratorSharedAT.next]
  · intro dot rest entries
    unfold minerva.metis.dot_set.station.StationDots.intersect_loop1.body
    simp [alloc.collections.btree.set.Range.Insts.CoreIterTraitsIteratorIteratorSharedAT.next,
      insert_eq_insertCounter]

private theorem intersect_loop2_fold
    (iter : alloc.collections.btree.set.Range Counter) (above : SetModel) :
    minerva.metis.dot_set.station.StationDots.intersect_loop2 iter above
      ⦃ result => result =
        { entries := collectEntries above.entries iter.remaining } ⦄ := by
  apply collect_range_loop_fold
    minerva.metis.dot_set.station.StationDots.intersect_loop2
    minerva.metis.dot_set.station.StationDots.intersect_loop2.body
  · intros
    rfl
  · intro entries
    simp [minerva.metis.dot_set.station.StationDots.intersect_loop2.body,
      alloc.collections.btree.set.Range.Insts.CoreIterTraitsIteratorIteratorSharedAT.next]
  · intro dot rest entries
    unfold minerva.metis.dot_set.station.StationDots.intersect_loop2.body
    simp [alloc.collections.btree.set.Range.Insts.CoreIterTraitsIteratorIteratorSharedAT.next,
      insert_eq_insertCounter]

private theorem intersect_loop4_fold
    (iter : alloc.collections.btree.set.Range Counter) (above : SetModel) :
    minerva.metis.dot_set.station.StationDots.intersect_loop4 iter above
      ⦃ result => result =
        { entries := collectEntries above.entries iter.remaining } ⦄ := by
  apply collect_range_loop_fold
    minerva.metis.dot_set.station.StationDots.intersect_loop4
    minerva.metis.dot_set.station.StationDots.intersect_loop4.body
  · intros
    rfl
  · intro entries
    simp [minerva.metis.dot_set.station.StationDots.intersect_loop4.body,
      alloc.collections.btree.set.Range.Insts.CoreIterTraitsIteratorIteratorSharedAT.next]
  · intro dot rest entries
    unfold minerva.metis.dot_set.station.StationDots.intersect_loop4.body
    simp [alloc.collections.btree.set.Range.Insts.CoreIterTraitsIteratorIteratorSharedAT.next,
      insert_eq_insertCounter]

private theorem intersect_loop5_fold
    (iter : alloc.collections.btree.set.Range Counter) (above : SetModel) :
    minerva.metis.dot_set.station.StationDots.intersect_loop5 iter above
      ⦃ result => result =
        { entries := collectEntries above.entries iter.remaining } ⦄ := by
  apply collect_range_loop_fold
    minerva.metis.dot_set.station.StationDots.intersect_loop5
    minerva.metis.dot_set.station.StationDots.intersect_loop5.body
  · intros
    rfl
  · intro entries
    simp [minerva.metis.dot_set.station.StationDots.intersect_loop5.body,
      alloc.collections.btree.set.Range.Insts.CoreIterTraitsIteratorIteratorSharedAT.next]
  · intro dot rest entries
    unfold minerva.metis.dot_set.station.StationDots.intersect_loop5.body
    simp [alloc.collections.btree.set.Range.Insts.CoreIterTraitsIteratorIteratorSharedAT.next,
      insert_eq_insertCounter]

private theorem intersection_eq_commonEntries (left right : SetModel)
    (rightOrdered : Ordered right.entries) :
    alloc.collections.btree.set.BTreeSet.intersection
      core.core.clone.CloneGlobal core.cmp.OrdU64 left right =
        ok { remaining := commonEntries left.entries right.entries } := by
  unfold alloc.collections.btree.set.BTreeSet.intersection
  rw [intersectionModel_eq_commonEntries _ _ rightOrdered]
  rfl

private theorem range_eq_rangeEntries (lower upper : Counter)
    (set : SetModel) :
    alloc.collections.btree.set.BTreeSet.range
      core.core.clone.CloneGlobal core.cmp.OrdU64
      (core.borrow.Borrow.Blanket Counter) core.cmp.OrdU64
      (core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds Counter)
      set ⟨lower, upper, false⟩ =
        ok { remaining := rangeEntries lower upper set.entries } := by
  unfold alloc.collections.btree.set.BTreeSet.range
    core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds
    core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds.start_bound
    core.ops.range.RangeInclusive.Insts.CoreOpsRangeRangeBounds.end_bound
  simp only [bind_tc_ok]
  rw [selectRange_eq_rangeEntries]
  rfl

private theorem min_trait_eq (left right : Counter) :
    core.cmp.Ord.min.trait_default core.cmp.OrdU64 left right =
      ok (if left.val < right.val then left else right) := by
  unfold core.cmp.Ord.min.trait_default core.cmp.Ord.min.default
    core.cmp.Ord.min_body
  simp [core.cmp.impls.PartialOrdU64.lt]
  split <;> rfl

private theorem common_pre_absorb (left right : State)
    (leftCanonical : Canonical left) (rightCanonical : Canonical right)
    (floorsEqual : left.floor.val = right.floor.val) :
    let entries := collectEntries []
      (commonEntries left.above.entries right.above.entries)
    Absorbable { floor := left.floor, above := { entries := entries } } ∧
      denote { floor := left.floor, above := { entries := entries } } =
        denote left ∩ denote right := by
  simp only
  let schedule := commonEntries left.above.entries right.above.entries
  let entries := collectEntries [] schedule
  rcases leftCanonical with ⟨leftAbove, leftOrdered⟩
  rcases rightCanonical with ⟨rightAbove, rightOrdered⟩
  have entriesAbove : ∀ counter ∈ entries,
      left.floor.val < counter.val := by
    intro counter member
    rcases (mem_collectEntries counter [] schedule).mp member with old | common
    · simp at old
    · have inLeft : counter ∈ left.above.entries :=
        (List.mem_filter.mp common).1
      have := leftAbove counter inLeft
      omega
  have entriesOrdered : Ordered entries :=
    ordered_collectEntries [] schedule (by simp [Ordered])
  refine ⟨⟨entriesAbove, entriesOrdered⟩, ?_⟩
  change denote
      ({ floor := left.floor, above := { entries := entries } } : State) =
    denote left ∩ denote right
  rw [denote, exceptionDots_collectEntries,
    show exceptionDots [] = ∅ by rfl, Finset.empty_union,
    exceptionDots_commonEntries]
  ext dot
  simp only [denote, Minerva.Order.FiniteSupportConstructors.mem_unionNat, Finset.mem_inter, Minerva.Order.FiniteSupportConstructors.mem_interval]
  have leftExceptional : dot ∈ exceptionDots left.above.entries →
      left.floor.val + 1 < dot := fun exceptional =>
    exception_above_floor left ⟨leftAbove, leftOrdered⟩ exceptional
  have rightExceptional : dot ∈ exceptionDots right.above.entries →
      right.floor.val + 1 < dot := fun exceptional =>
    exception_above_floor right ⟨rightAbove, rightOrdered⟩ exceptional
  aesop

private theorem left_cross_pre_absorb (left right : State) (lower : Counter)
    (leftCanonical : Canonical left) (rightCanonical : Canonical right)
    (floorLess : left.floor.val < right.floor.val)
    (lowerValue : lower.val = left.floor.val + 1) :
    let common := collectEntries []
      (commonEntries left.above.entries right.above.entries)
    let entries := collectEntries common
      (rangeEntries lower right.floor left.above.entries)
    Absorbable { floor := left.floor, above := { entries := entries } } ∧
      denote { floor := left.floor, above := { entries := entries } } =
        denote left ∩ denote right := by
  simp only
  let commonSchedule := commonEntries left.above.entries right.above.entries
  let common := collectEntries [] commonSchedule
  let crossSchedule := rangeEntries lower right.floor left.above.entries
  let entries := collectEntries common crossSchedule
  rcases leftCanonical with ⟨leftAbove, leftOrdered⟩
  rcases rightCanonical with ⟨rightAbove, rightOrdered⟩
  have entriesAbove : ∀ counter ∈ entries,
      left.floor.val < counter.val := by
    intro counter member
    rcases (mem_collectEntries counter common crossSchedule).mp member with
      inCommon | inCross
    · rcases (mem_collectEntries counter [] commonSchedule).mp inCommon with
        old | commonEntry
      · simp at old
      · have inLeft : counter ∈ left.above.entries :=
          (List.mem_filter.mp commonEntry).1
        have := leftAbove counter inLeft
        omega
    · have inLeft : counter ∈ left.above.entries :=
        (List.mem_filter.mp inCross).1
      have := leftAbove counter inLeft
      omega
  have commonOrdered : Ordered common :=
    ordered_collectEntries [] commonSchedule (by simp [Ordered])
  have entriesOrdered : Ordered entries :=
    ordered_collectEntries common crossSchedule commonOrdered
  refine ⟨⟨entriesAbove, entriesOrdered⟩, ?_⟩
  change denote
      ({ floor := left.floor, above := { entries := entries } } : State) =
    denote left ∩ denote right
  rw [denote, exceptionDots_collectEntries,
    exceptionDots_collectEntries, show exceptionDots [] = ∅ by rfl,
    Finset.empty_union, exceptionDots_commonEntries,
    exceptionDots_rangeEntries]
  ext dot
  simp only [denote, Minerva.Order.FiniteSupportConstructors.mem_unionNat, Finset.mem_union, Finset.mem_inter, Minerva.Order.FiniteSupportConstructors.mem_interval, Finset.mem_Icc]
  have leftExceptional : dot ∈ exceptionDots left.above.entries →
      left.floor.val + 1 < dot := fun exceptional =>
    exception_above_floor left ⟨leftAbove, leftOrdered⟩ exceptional
  have rightExceptional : dot ∈ exceptionDots right.above.entries →
      right.floor.val + 1 < dot := fun exceptional =>
    exception_above_floor right ⟨rightAbove, rightOrdered⟩ exceptional
  rw [lowerValue]
  constructor
  · rintro (inPrefix | commonDots | crossDots)
    · exact ⟨Or.inl inPrefix,
        Or.inl ⟨inPrefix.1, inPrefix.2.trans floorLess.le⟩⟩
    · exact ⟨Or.inr commonDots.1, Or.inr commonDots.2⟩
    · exact ⟨Or.inr crossDots.1,
        Or.inl ⟨by omega, crossDots.2.2⟩⟩
  · rintro ⟨leftDot, rightDot⟩
    rcases leftDot with leftPrefix | leftException
    · rcases rightDot with rightPrefix | rightException
      · exact Or.inl leftPrefix
      · have := rightExceptional rightException
        omega
    · rcases rightDot with rightPrefix | rightException
      · exact Or.inr (Or.inr ⟨leftException, by
          have := leftExceptional leftException
          omega⟩)
      · exact Or.inr (Or.inl ⟨leftException, rightException⟩)

private theorem right_cross_pre_absorb (left right : State) (lower : Counter)
    (leftCanonical : Canonical left) (rightCanonical : Canonical right)
    (floorGreater : right.floor.val < left.floor.val)
    (lowerValue : lower.val = right.floor.val + 1) :
    let common := collectEntries []
      (commonEntries left.above.entries right.above.entries)
    let entries := collectEntries common
      (rangeEntries lower left.floor right.above.entries)
    Absorbable { floor := right.floor, above := { entries := entries } } ∧
      denote { floor := right.floor, above := { entries := entries } } =
        denote left ∩ denote right := by
  simp only
  rw [collect_common_comm left.above.entries right.above.entries]
  simpa [Finset.inter_comm] using
    left_cross_pre_absorb right left lower rightCanonical leftCanonical
      floorGreater lowerValue

private theorem absorb_intersection_spec (station left right : State)
    (pre : Absorbable station ∧ denote station = denote left ∩ denote right) :
    minerva.metis.dot_set.station.StationDots.absorb station
      ⦃ result => Canonical result ∧
        denote result = denote left ∩ denote right ⦄ := by
  step with (absorb_method_spec station pre.1)
  exact ⟨result_post1, result_post2.trans pre.2⟩

/-- The generated station meet realizes exact finite-set intersection. -/
theorem intersect_spec (left right : State)
    (leftCanonical : Canonical left) (rightCanonical : Canonical right) :
    minerva.metis.dot_set.station.station_dots_intersect_extraction_root left right
      ⦃ result => Canonical result ∧
        denote result = denote left ∩ denote right ⦄ := by
  rcases left with ⟨leftFloor, ⟨leftEntries⟩⟩
  rcases right with ⟨rightFloor, ⟨rightEntries⟩⟩
  unfold minerva.metis.dot_set.station.station_dots_intersect_extraction_root
    minerva.metis.dot_set.station.StationDots.intersect
  rw [min_trait_eq]
  simp only [bind_tc_ok,
    alloc.collections.btree.set.BTreeSet.is_empty]
  cases leftEntries with
  | nil =>
      simp only [List.isEmpty_nil, if_true]
      cases rightEntries with
      | nil =>
          simp only [List.isEmpty_nil, if_true,
            alloc.collections.btree.set.BTreeSetTGlobal.new, bind_tc_ok]
          constructor
          · simp [Canonical, Ordered]
          · ext dot
            simp only [denote, exceptionDots, List.map_nil, Minerva.Order.FiniteSupportConstructors.ofNatList_nil,
              Minerva.Order.FiniteSupportConstructors.unionNat_empty, Finset.mem_inter, Minerva.Order.FiniteSupportConstructors.mem_interval]
            split <;> omega
      | cons rightHead rightTail =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, if_false,
            alloc.collections.btree.set.BTreeSetTGlobal.new, bind_tc_ok]
          rw [intersection_eq_commonEntries _ _ rightCanonical.2]
          simp only [bind_tc_ok]
          step with intersect_loop0_fold
          rcases lt_trichotomy leftFloor.val rightFloor.val with
            floorLess | floorsEqual | floorGreater
          · simp [lift, core.cmp.impls.OrdU64.cmp,
              Nat.compare_eq_lt.mpr floorLess, floorLess]
            simp only [core.ops.range.RangeInclusive.new, bind_tc_ok]
            rw [range_eq_rangeEntries]
            simp only [bind_tc_ok]
            step with intersect_loop1_fold
            rw [above2_post, above1_post]
            apply absorb_intersection_spec
            have lowerValue :
                (core.num.U64.saturating_add leftFloor 1#u64).val =
                  leftFloor.val + 1 := by
              rw [MinervaExtract.ScalarSaturation.u64_saturating_add_one_val]
              have rightBound := rightFloor.hBounds
              simp only [UScalarTy.numBits] at rightBound
              omega
            exact left_cross_pre_absorb _ _ _ leftCanonical rightCanonical
              floorLess lowerValue
          · simp [lift, core.cmp.impls.OrdU64.cmp, floorsEqual]
            have sameFloor : leftFloor = rightFloor :=
              UScalar.eq_of_val_eq floorsEqual
            subst rightFloor
            rw [above1_post]
            apply absorb_intersection_spec
            exact common_pre_absorb _ _ leftCanonical rightCanonical rfl
          · simp [lift, core.cmp.impls.OrdU64.cmp,
              Nat.compare_eq_gt.mpr floorGreater]
            rw [if_neg (not_lt_of_ge floorGreater.le)]
            simp only [core.ops.range.RangeInclusive.new, bind_tc_ok]
            rw [range_eq_rangeEntries]
            simp only [bind_tc_ok]
            step with intersect_loop2_fold
            rw [above2_post, above1_post]
            apply absorb_intersection_spec
            have lowerValue :
                (core.num.U64.saturating_add rightFloor 1#u64).val =
                  rightFloor.val + 1 := by
              rw [MinervaExtract.ScalarSaturation.u64_saturating_add_one_val]
              have leftBound := leftFloor.hBounds
              simp only [UScalarTy.numBits] at leftBound
              omega
            exact right_cross_pre_absorb _ _ _ leftCanonical rightCanonical
              floorGreater lowerValue
  | cons leftHead leftTail =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, if_false,
        alloc.collections.btree.set.BTreeSetTGlobal.new, bind_tc_ok]
      rw [intersection_eq_commonEntries _ _ rightCanonical.2]
      simp only [bind_tc_ok]
      step with intersect_loop3_fold
      rcases lt_trichotomy leftFloor.val rightFloor.val with
        floorLess | floorsEqual | floorGreater
      · simp [lift, core.cmp.impls.OrdU64.cmp,
          Nat.compare_eq_lt.mpr floorLess, floorLess]
        simp only [core.ops.range.RangeInclusive.new, bind_tc_ok]
        rw [range_eq_rangeEntries]
        simp only [bind_tc_ok]
        step with intersect_loop4_fold
        rw [above2_post, above1_post]
        apply absorb_intersection_spec
        have lowerValue :
            (core.num.U64.saturating_add leftFloor 1#u64).val =
              leftFloor.val + 1 := by
          rw [MinervaExtract.ScalarSaturation.u64_saturating_add_one_val]
          have rightBound := rightFloor.hBounds
          simp only [UScalarTy.numBits] at rightBound
          omega
        exact left_cross_pre_absorb _ _ _ leftCanonical rightCanonical
          floorLess lowerValue
      · simp [lift, core.cmp.impls.OrdU64.cmp, floorsEqual]
        have sameFloor : leftFloor = rightFloor :=
          UScalar.eq_of_val_eq floorsEqual
        subst rightFloor
        rw [above1_post]
        apply absorb_intersection_spec
        exact common_pre_absorb _ _ leftCanonical rightCanonical rfl
      · simp [lift, core.cmp.impls.OrdU64.cmp,
          Nat.compare_eq_gt.mpr floorGreater]
        rw [if_neg (not_lt_of_ge floorGreater.le)]
        simp only [core.ops.range.RangeInclusive.new, bind_tc_ok]
        rw [range_eq_rangeEntries]
        simp only [bind_tc_ok]
        step with intersect_loop5_fold
        rw [above2_post, above1_post]
        apply absorb_intersection_spec
        have lowerValue :
            (core.num.U64.saturating_add rightFloor 1#u64).val =
              rightFloor.val + 1 := by
          rw [MinervaExtract.ScalarSaturation.u64_saturating_add_one_val]
          have leftBound := leftFloor.hBounds
          simp only [UScalarTy.numBits] at leftBound
          omega
        exact right_cross_pre_absorb _ _ _ leftCanonical rightCanonical
          floorGreater lowerValue

/-! ## Station point insertion -/

private def InsertPost (station : State) (dot : NonzeroCounter) :
    State × Bool → Prop
  | (result, inserted) =>
      Canonical result ∧
        denote result = insert dot.val.val (denote station) ∧
        inserted = decide (dot.val.val ∉ denote station) ∧
        station.floor.val ≤ result.floor.val

private theorem denote_raised_floor (floor next : Counter)
    (entries : List Counter) (nextValue : next.val = floor.val + 1) :
    denote { floor := next, above := { entries := entries } } =
      insert next.val
        (denote { floor := floor, above := { entries := entries } }) := by
  ext counter
  by_cases exceptional : counter ∈ exceptionDots entries
  · simp [denote, nextValue, exceptional]
  · simp [denote, nextValue, exceptional]
    omega

private theorem denote_inserted_exception (floor query : Counter)
    (entries : List Counter) :
    denote
        { floor := floor,
          above := { entries := (insertCounter query entries).2 } } =
      insert query.val
        (denote { floor := floor, above := { entries := entries } }) := by
  rw [denote, denote, exceptionDots_insertCounter]
  ext counter
  simp only [Minerva.Order.FiniteSupportConstructors.mem_unionNat, Finset.mem_insert]
  aesop

/-- One generated point insertion is exact and idempotent: its novelty bit is
    set membership negation, its denotation adds exactly the supplied dot, and
    canonical input yields canonical output without lowering the floor. -/
theorem insert_spec (station : State) (dot : NonzeroCounter)
    (canonical : Canonical station) :
    minerva.metis.dot_set.station.station_dots_insert_extraction_root station dot
      ⦃ result => InsertPost station dot result ⦄ := by
  rcases station with ⟨floor, ⟨entries⟩⟩
  unfold minerva.metis.dot_set.station.station_dots_insert_extraction_root
    minerva.metis.dot_set.station.StationDots.insert
    minerva.metis.dot_set.station.StationDots.contains
  simp only [get_eq, bind_tc_ok]
  by_cases inPrefix : dot.val ≤ floor
  · simp only [inPrefix, if_true, InsertPost]
    have positive : 1 ≤ dot.val.val :=
      Nat.one_le_iff_ne_zero.mpr dot.property
    have inPrefixValue : dot.val.val ≤ floor.val := by scalar_tac
    have held : dot.val.val ∈ denote { floor := floor, above := { entries := entries } } :=
      (counter_mem_denote dot.val _ positive).mpr (Or.inl inPrefixValue)
    exact ⟨canonical, by simp [held], by simp [held], Nat.le_refl _⟩
  · simp only [inPrefix, if_false]
    rw [contains_eq_mem]
    simp only [bind_tc_ok]
    by_cases exceptional : dot.val ∈ entries
    · simp only [exceptional, decide_true, if_true, InsertPost]
      have positive : 1 ≤ dot.val.val :=
        Nat.one_le_iff_ne_zero.mpr dot.property
      have held : dot.val.val ∈ denote { floor := floor, above := { entries := entries } } :=
        (counter_mem_denote dot.val _ positive).mpr (Or.inr exceptional)
      exact ⟨canonical, by simp [held], by simp [held], Nat.le_refl _⟩
    · simp [exceptional]
      unfold core.num.U64.saturating_add lift
      simp only [bind_tc_ok]
      by_cases adjacent : dot.val = UScalar.saturating_add floor 1#u64
      · rw [if_pos adjacent]
        have aboveFloor : floor.val < dot.val.val := by scalar_tac
        have floorBound := floor.hBounds
        have dotBound := dot.val.hBounds
        simp only [UScalarTy.numBits] at floorBound dotBound
        have successorValueRaw :=
          MinervaExtract.ScalarSaturation.u64_saturating_add_one_val floor
        change (UScalar.saturating_add floor 1#u64).val = _ at successorValueRaw
        have successorValue : dot.val.val = floor.val + 1 := by
          rw [adjacent, successorValueRaw]
          omega
        have absorbable : Absorbable
            { floor := dot.val, above := { entries := entries } } := by
          rcases canonical with ⟨above, ordered⟩
          refine ⟨?_, ordered⟩
          intro counter member
          have := above counter member
          rw [successorValue]
          omega
        unfold minerva.metis.dot_set.station.StationDots.absorb
        step with (absorb_loop_spec _ absorbable)
        rcases inserted with ⟨resultFloor, resultAbove⟩
        simp only [InsertPost]
        have positive : 1 ≤ dot.val.val :=
          Nat.one_le_iff_ne_zero.mpr dot.property
        have missing : dot.val.val ∉
            denote { floor := floor, above := { entries := entries } } := by
          rw [counter_mem_denote dot.val _ positive]
          have aboveFloor : ¬dot.val.val ≤ floor.val := by scalar_tac
          simp [aboveFloor, exceptional]
        refine ⟨station1, ?_, by simp [missing], ?_⟩
        · rw [inserted_post2]
          exact denote_raised_floor floor dot.val entries successorValue
        · exact (Nat.le_of_lt aboveFloor).trans inserted_post3
      · rw [if_neg adjacent]
        rw [insert_eq_insertCounter]
        simp only [bind_tc_ok, InsertPost]
        have positive : 1 ≤ dot.val.val :=
          Nat.one_le_iff_ne_zero.mpr dot.property
        have missing : dot.val.val ∉
            denote { floor := floor, above := { entries := entries } } := by
          rw [counter_mem_denote dot.val _ positive]
          have aboveFloor : ¬dot.val.val ≤ floor.val := by scalar_tac
          simp [aboveFloor, exceptional]
        have beyondGap : floor.val + 1 < dot.val.val := by
          have floorBound := floor.hBounds
          have dotBound := dot.val.hBounds
          simp only [UScalarTy.numBits] at floorBound dotBound
          have successorValue :=
            MinervaExtract.ScalarSaturation.u64_saturating_add_one_val floor
          change (UScalar.saturating_add floor 1#u64).val = _ at successorValue
          have notAdjacentValue :
              dot.val.val ≠ (UScalar.saturating_add floor 1#u64).val := by
            intro equal
            exact adjacent (UScalar.eq_of_val_eq equal)
          rw [successorValue] at notAdjacentValue
          have aboveFloor : floor.val < dot.val.val := by scalar_tac
          omega
        have resultCanonical : Canonical
            { floor := floor,
              above := { entries := (insertCounter dot.val entries).2 } } := by
          rcases canonical with ⟨above, ordered⟩
          refine ⟨?_, ordered_insertCounter dot.val entries ordered⟩
          intro counter member
          rcases (mem_insertCounter dot.val counter entries).mp member with
            equal | old
          · subst counter
            exact beyondGap
          · exact above counter old
        refine ⟨resultCanonical, denote_inserted_exception floor dot.val entries,
          ?_, Nat.le_refl _⟩
        simp [missing]

/-- Point insertion composes with an existing canonical-row refinement: the
    concrete result is canonical and denotes that row with exactly one dot
    adjoined. -/
theorem insert_refines_row (station : State) (row : Row Std.U64.max)
    (dot : NonzeroCounter) (refines : RefinesRow station row) :
    minerva.metis.dot_set.station.station_dots_insert_extraction_root station dot
      ⦃ result =>
        Canonical result.1 ∧
          denote result.1 = insert dot.val.val row.dots ∧
          result.2 = decide (dot.val.val ∉ row.dots) ∧
          station.floor.val ≤ result.1.floor.val ⦄ := by
  rcases refines with ⟨canonical, rowCanonical, meaning⟩
  step with (insert_spec station dot canonical)
  simp only [InsertPost] at result_post
  rcases result_post with
    ⟨resultCanonical, resultMeaning, resultNovelty, resultFloor⟩
  exact ⟨resultCanonical, resultMeaning.trans (by rw [meaning]),
    by rw [resultNovelty, meaning], resultFloor⟩

/-! ## Station run insertion -/

/-- The inclusive last counter after truncation at the machine-word ceiling. -/
def runLast (first : NonzeroCounter) (len : Std.U32) : Nat :=
  min Std.U64.max (first.val.val + len.val - 1)

/-- The finite interval denoted by a run; zero length denotes no dots. -/
def runDots (first : NonzeroCounter) (len : Std.U32) : Finset Nat :=
  if len.val = 0 then ∅ else Finset.Icc first.val.val (runLast first len)

private theorem split_state_absorbable (station : State) (last next : Counter)
    (canonical : Canonical station) (nextValue : next.val = last.val + 1) :
    Absorbable
      { floor := last,
        above := { entries := (splitCounter next station.above.entries).1 } } := by
  refine ⟨?_, ordered_splitCounter_left next station.above.entries canonical.2⟩
  intro counter member
  have exact := (mem_splitCounter_left next counter station.above.entries
    canonical.2).mp member
  change last.val < counter.val
  omega

private theorem denote_raised_split (station : State) (start last next : Counter)
    (canonical : Canonical station) (startPositive : 1 ≤ start.val)
    (touches : start.val ≤ station.floor.val + 1)
    (raises : station.floor.val < last.val)
    (nextValue : next.val = last.val + 1) :
    denote
        { floor := last,
          above := { entries := (splitCounter next station.above.entries).1 } } =
      denote station ∪ Finset.Icc start.val last.val := by
  rw [denote, exceptionDots_splitCounter_left next station.above.entries
    canonical.2, denote]
  ext dot
  simp only [Minerva.Order.FiniteSupportConstructors.mem_unionNat, Finset.mem_union, Minerva.Order.FiniteSupportConstructors.mem_interval, Finset.mem_Icc, Finset.mem_filter]
  constructor
  · rintro (newPrefix | retained)
    · by_cases oldPrefix : dot ≤ station.floor.val
      · exact Or.inl (Or.inl ⟨newPrefix.1, oldPrefix⟩)
      · exact Or.inr ⟨by omega, newPrefix.2⟩
    · exact Or.inl (Or.inr retained.1)
  · intro membership
    rcases membership with old | interval
    · rcases old with oldPrefix | exception
      · exact Or.inl ⟨oldPrefix.1,
          oldPrefix.2.trans (Nat.le_of_lt raises)⟩
      · by_cases swallowed : dot ≤ last.val
        · simp only [exceptionDots, Minerva.Order.FiniteSupportConstructors.mem_ofNatList, List.mem_map] at exception
          rcases exception with ⟨counter, member, value⟩
          have above := canonical.1 counter member
          exact Or.inl ⟨by omega, swallowed⟩
        · exact Or.inr ⟨exception, by omega⟩
    · exact Or.inl ⟨startPositive.trans interval.1, interval.2⟩

private theorem denote_raised_clear (station : State) (start last : Counter)
    (canonical : Canonical station) (startPositive : 1 ≤ start.val)
    (touches : start.val ≤ station.floor.val + 1)
    (raises : station.floor.val < last.val)
    (atCeiling : last.val = Std.U64.max) :
    denote { floor := last, above := { entries := [] } } =
      denote station ∪ Finset.Icc start.val last.val := by
  rw [denote, denote]
  ext dot
  simp only [exceptionDots, List.map_nil, Minerva.Order.FiniteSupportConstructors.ofNatList_nil, Minerva.Order.FiniteSupportConstructors.mem_unionNat, Finset.mem_union,
    Finset.notMem_empty, or_false, Minerva.Order.FiniteSupportConstructors.mem_interval, Finset.mem_Icc]
  constructor
  · intro newPrefix
    by_cases oldPrefix : dot ≤ station.floor.val
    · exact Or.inl (Or.inl ⟨newPrefix.1, oldPrefix⟩)
    · exact Or.inr ⟨by omega, newPrefix.2⟩
  · intro membership
    rcases membership with old | interval
    · rcases old with oldPrefix | exception
      · exact ⟨oldPrefix.1, oldPrefix.2.trans (Nat.le_of_lt raises)⟩
      · simp only [Minerva.Order.FiniteSupportConstructors.mem_ofNatList, List.mem_map] at exception
        rcases exception with ⟨counter, member, value⟩
        have above := canonical.1 counter member
        have counterBound := counter.hBounds
        simp only [UScalarTy.numBits, Std.U64.numBits, Std.U64.max] at counterBound atCeiling
        omega
    · exact ⟨by omega, interval.2⟩

private theorem parked_state_exact (station : State) (start last : Counter)
    (canonical : Canonical station)
    (beyondGap : station.floor.val + 1 < start.val)
    (nonempty : start.val ≤ last.val) :
    alloc.collections.btree.set.BTreeSet.Insts.CoreIterTraitsCollectExtend.extend
      core.cmp.OrdU64 core.core.clone.CloneGlobal
      (core.iter.traits.collect.IntoIterator.Blanket
        (core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator
          core.iter.range.StepU64))
      station.above { start := start, «end» := last, exhausted := false }
      ⦃ above =>
        Canonical { station with above := above } ∧
          denote { station with above := above } =
            denote station ∪ Finset.Icc start.val last.val ⦄ := by
  step with (extend_range_spec station.above.entries start last canonical.2 nonempty)
  refine ⟨?_, ?_⟩
  · refine ⟨?_, above_post1⟩
    intro counter member
    have valueMember : counter.val ∈ exceptionDots above.entries :=
      (counter_mem_exceptionDots counter above.entries).mpr member
    rw [above_post2] at valueMember
    simp only [Finset.mem_union, Finset.mem_Icc] at valueMember
    rcases valueMember with old | interval
    · have oldMember :=
        (counter_mem_exceptionDots counter station.above.entries).mp old
      exact canonical.1 counter oldMember
    · change station.floor.val + 1 < counter.val
      omega
  · rw [denote, denote, above_post2]
    ext dot
    simp only [Minerva.Order.FiniteSupportConstructors.mem_unionNat, Finset.mem_union]
    aesop

private def RunPost (station : State) (first : NonzeroCounter) (len : Std.U32)
    (result : State) : Prop :=
  Canonical result ∧
    denote result = denote station ∪ runDots first len ∧
    station.floor.val ≤ result.floor.val

/-- Generated run insertion preserves canonical form and adds exactly the
    truncated inclusive counter interval without lowering the floor. -/
theorem insert_run_spec (station : State) (first : NonzeroCounter)
    (len : Std.U32) (canonical : Canonical station) :
    minerva.metis.dot_set.station.station_dots_insert_run_extraction_root
      station first len ⦃ result => RunPost station first len result ⦄ := by
  unfold
    minerva.metis.dot_set.station.station_dots_insert_run_extraction_root
    minerva.metis.dot_set.station.StationDots.insert_run
  by_cases empty : len = 0#u32
  · have lenZero : len.val = 0 := by
      rw [empty]
      simp
    simp [empty, RunPost, runDots, canonical]
  · rw [if_neg empty]
    simp only [get_eq, bind_tc_ok]
    simp only [lift, bind_tc_ok]
    step
    have castValue := core.convert.num.FromU64U32.from_val_eq len
    have lenPositive : 1 ≤ len.val := by
      have lenNonzero : len.val ≠ 0 := by
        intro zero
        exact empty (UScalar.eq_of_val_eq (by simpa using zero))
      omega
    have offsetValue : i1.val = len.val - 1 := by omega
    set last : Counter := core.num.U64.saturating_add first.val i1 with lastDef
    set gap : Counter := core.num.U64.saturating_add station.floor 1#u64 with gapDef
    have lastValue : last.val = runLast first len := by
      rw [lastDef, MinervaExtract.ScalarSaturation.u64_saturating_add_val]
      simp only [runLast, Std.U64.max, Std.U64.numBits, offsetValue]
      congr 2
      omega
    have firstPositive : 1 ≤ first.val.val :=
      Nat.one_le_iff_ne_zero.mpr first.property
    have firstAtMostLast : first.val.val ≤ last.val := by
      have firstBound := first.val.hBounds
      simp only [UScalarTy.numBits] at firstBound
      rw [lastValue]
      simp only [runLast, Std.U64.max, Std.U64.numBits, UScalarTy.numBits]
      omega
    have runMeaning : runDots first len =
        Finset.Icc first.val.val last.val := by
      rw [runDots, if_neg (by omega), lastValue]
    by_cases touchesWord : first.val ≤ gap
    · rw [if_pos touchesWord]
      by_cases raisesWord : last > station.floor
      · rw [if_pos raisesWord]
        have gapValue :=
          MinervaExtract.ScalarSaturation.u64_saturating_add_one_val station.floor
        have touches : first.val.val ≤ station.floor.val + 1 := by
          have floorBound := station.floor.hBounds
          have firstBound := first.val.hBounds
          simp only [UScalarTy.numBits] at floorBound firstBound
          scalar_tac
        have raises : station.floor.val < last.val := by scalar_tac
        generalize checkedEq : U64.checked_add last 1#u64 = checked
        have checkedSpec := U64.checked_add_bv_spec last 1#u64
        rw [checkedEq] at checkedSpec
        cases checked with
        | none =>
            simp only at checkedSpec
            simp only
            rw [clear_eq_empty]
            simp only [bind_tc_ok]
            have atCeiling : last.val = Std.U64.max := by
              have checkedOverflow : Std.U64.max < last.val + 1 := by
                simpa using checkedSpec
              have lastBound := last.hBounds
              simp only [Std.U64.max, Std.U64.numBits, UScalarTy.numBits] at checkedOverflow lastBound ⊢
              omega
            have preAbsorbable : Absorbable
                { floor := last, above := { entries := [] } } := by
              simp [Absorbable, Ordered]
            have preMeaning := denote_raised_clear station first.val last
              canonical firstPositive touches raises atCeiling
            step with (absorb_method_spec _ preAbsorbable)
            simp only [RunPost]
            refine ⟨result_post1, ?_, ?_⟩
            · rw [result_post2, preMeaning, runMeaning]
            · exact (Nat.le_of_lt raises).trans result_post3
        | some next =>
            simp only at checkedSpec
            simp only
            rw [split_off_eq_splitCounter]
            simp only [bind_tc_ok]
            have nextValue : next.val = last.val + 1 := checkedSpec.2.1
            have preAbsorbable := split_state_absorbable station last next
              canonical nextValue
            have preMeaning := denote_raised_split station first.val last next
              canonical firstPositive touches raises nextValue
            step with (absorb_method_spec _ preAbsorbable)
            simp only [RunPost]
            refine ⟨bs_post1, ?_, ?_⟩
            · rw [bs_post2]
              simpa [lastDef, runMeaning] using preMeaning
            · exact (Nat.le_of_lt raises).trans (by
                simpa [lastDef] using bs_post3)
      · rw [if_neg raisesWord]
        simp only [RunPost, WP.spec_ok]
        refine ⟨canonical, ?_, Nat.le_refl _⟩
        rw [runMeaning]
        ext dot
        simp only [Finset.mem_union, Finset.mem_Icc]
        constructor
        · exact Or.inl
        · rintro (held | interval)
          · exact held
          · have lastBelow : last.val ≤ station.floor.val := by scalar_tac
            simp only [denote, Minerva.Order.FiniteSupportConstructors.mem_unionNat, Minerva.Order.FiniteSupportConstructors.mem_interval]
            exact Or.inl ⟨firstPositive.trans interval.1,
              interval.2.trans lastBelow⟩
    · rw [if_neg touchesWord]
      simp only [core.ops.range.RangeInclusive.new, bind_tc_ok]
      step with (parked_state_exact station first.val last canonical (by
        have gapValue :=
          MinervaExtract.ScalarSaturation.u64_saturating_add_one_val station.floor
        have floorBound := station.floor.hBounds
        have firstBound := first.val.hBounds
        simp only [UScalarTy.numBits] at floorBound firstBound
        scalar_tac) firstAtMostLast)
      simp only [RunPost]
      exact ⟨bs_post1, by simpa [runMeaning] using bs_post2, Nat.le_refl _⟩

/-- Run insertion composes with an existing canonical-row refinement and
    adjoins exactly the truncated run denotation. -/
theorem insert_run_refines_row (station : State) (row : Row Std.U64.max)
    (first : NonzeroCounter) (len : Std.U32)
    (refines : RefinesRow station row) :
    minerva.metis.dot_set.station.station_dots_insert_run_extraction_root
      station first len
      ⦃ result =>
        Canonical result ∧
          denote result = row.dots ∪ runDots first len ∧
          station.floor.val ≤ result.floor.val ⦄ := by
  rcases refines with ⟨canonical, _rowCanonical, meaning⟩
  step with (insert_run_spec station first len canonical)
  simp only [RunPost] at result_post
  rcases result_post with ⟨resultCanonical, resultMeaning, resultFloor⟩
  exact ⟨resultCanonical, resultMeaning.trans (by rw [meaning]), resultFloor⟩

/-! ## Station removal -/

private theorem ordered_erase (query : Counter) {entries : List Counter}
    (ordered : Ordered entries) : Ordered (entries.erase query) := by
  exact ordered.erase query

private theorem denote_erased_exception (station : State) (query : Counter)
    (canonical : Canonical station) (aboveFloor : station.floor.val < query.val) :
    denote { station with above :=
        { entries := station.above.entries.erase query } } =
      (denote station).erase query.val := by
  rw [denote, denote,
    exceptionDots_erase query station.above.entries canonical.2.nodup]
  ext dot
  simp only [Minerva.Order.FiniteSupportConstructors.mem_unionNat, Minerva.Order.FiniteSupportConstructors.mem_interval, Finset.mem_sdiff,
    Finset.mem_singleton, Finset.mem_erase]
  constructor
  · rintro (inPrefix | ⟨exception, distinct⟩)
    · exact ⟨by omega, Or.inl inPrefix⟩
    · exact ⟨distinct, Or.inr exception⟩
  · rintro ⟨distinct, (inPrefix | exception)⟩
    · exact Or.inl inPrefix
    · exact Or.inr ⟨exception, distinct⟩

private theorem canonical_retracted (query newFloor : Counter)
    (queryPositive : 1 ≤ query.val)
    (newFloorValue : newFloor.val = query.val - 1)
    {entries : List Counter} (ordered : Ordered entries)
    (aboveQuery : ∀ counter ∈ entries, query.val < counter.val) :
    Canonical { floor := newFloor, above := { entries := entries } } := by
  refine ⟨?_, ordered⟩
  intro counter member
  change newFloor.val + 1 < counter.val
  have := aboveQuery counter member
  omega

private theorem denote_retracted (station : State) (query newFloor : Counter)
    (canonical : Canonical station)
    (queryPositive : 1 ≤ query.val) (withinFloor : query.val ≤ station.floor.val)
    (newFloorValue : newFloor.val = query.val - 1)
    {entries : List Counter}
    (aboveMeaning : exceptionDots entries =
      exceptionDots station.above.entries ∪
        Finset.Icc (query.val + 1) station.floor.val) :
    denote { floor := newFloor, above := { entries := entries } } =
      (denote station).erase query.val := by
  rw [denote, denote, aboveMeaning]
  ext dot
  simp only [Minerva.Order.FiniteSupportConstructors.mem_unionNat, Finset.mem_union, Minerva.Order.FiniteSupportConstructors.mem_interval, Finset.mem_Icc, Finset.mem_erase]
  constructor
  · rintro (inPrefix | (exception | parked))
    · exact ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩
    · refine ⟨?_, Or.inr exception⟩
      intro equal
      subst dot
      have queryCounter : query ∈ station.above.entries :=
        (counter_mem_exceptionDots query station.above.entries).mp exception
      have := canonical.1 query queryCounter
      omega
    · exact ⟨by omega, Or.inl ⟨queryPositive.trans (by omega), parked.2⟩⟩
  · rintro ⟨distinct, (inPrefix | exception)⟩
    · by_cases below : dot < query.val
      · exact Or.inl ⟨inPrefix.1, by omega⟩
      · exact Or.inr (Or.inr ⟨by omega, inPrefix.2⟩)
    · exact Or.inr (Or.inl exception)

private def RemovePost (station : State) (dot : Counter) :
    State × Bool → Prop
  | (result, removed) =>
      Canonical result ∧
        denote result = (denote station).erase dot.val ∧
        removed = decide (dot.val ∈ denote station) ∧
        result.floor.val ≤ station.floor.val ∧
        (1 ≤ dot.val → dot.val ≤ station.floor.val →
          result.floor.val = dot.val - 1)

/-- Generated removal preserves canonical form, erases exactly the requested
    counter, reports membership exactly, and never raises the floor. -/
theorem remove_spec (station : State) (dot : Counter)
    (canonical : Canonical station) :
    minerva.metis.dot_set.station.station_dots_remove_extraction_root station dot
      ⦃ result => RemovePost station dot result ⦄ := by
  rcases station with ⟨floor, ⟨entries⟩⟩
  unfold minerva.metis.dot_set.station.station_dots_remove_extraction_root
    minerva.metis.dot_set.station.StationDots.remove
  by_cases aboveFloorWord : dot > floor
  · rw [if_pos aboveFloorWord, remove_eq_eraseCounter]
    simp only [bind_tc_ok]
    rw [eraseCounter_eq]
    simp only [RemovePost]
    have aboveFloor : floor.val < dot.val := by scalar_tac
    have dotPositive : 1 ≤ dot.val := by omega
    have meaning := denote_erased_exception
      ({ floor := floor, above := { entries := entries } } : State)
      dot canonical aboveFloor
    have resultCanonical : Canonical
        { floor := floor, above := { entries := entries.erase dot } } := by
      refine ⟨?_, ordered_erase dot canonical.2⟩
      intro counter member
      exact canonical.1 counter (List.mem_of_mem_erase member)
    have membership : dot.val ∈
          denote ({ floor := floor, above := { entries := entries } } : State) ↔
        dot ∈ entries := by
      rw [counter_mem_denote dot _ dotPositive]
      simp [Nat.not_le.mpr aboveFloor]
    refine ⟨resultCanonical, meaning, ?_, Nat.le_refl _, ?_⟩
    · simp [membership]
    · intro _ within
      omega
  · rw [if_neg aboveFloorWord]
    by_cases zeroWord : dot = 0#u64
    · rw [if_pos zeroWord]
      simp only [RemovePost]
      subst dot
      have zeroMissing : 0 ∉
          denote ({ floor := floor, above := { entries := entries } } : State) := by
        intro member
        simp only [denote, Minerva.Order.FiniteSupportConstructors.mem_unionNat, Minerva.Order.FiniteSupportConstructors.mem_interval] at member
        rcases member with inPrefix | exception
        · omega
        · simp only [exceptionDots, Minerva.Order.FiniteSupportConstructors.mem_ofNatList, List.mem_map] at exception
          rcases exception with ⟨counter, counterMember, counterZero⟩
          have above := canonical.1 counter counterMember
          omega
      refine ⟨canonical, ?_, ?_, Nat.le_refl _, ?_⟩
      · exact (Finset.erase_eq_of_notMem zeroMissing).symm
      · simp [zeroMissing]
      · simp
    · rw [if_neg zeroWord]
      by_cases floorZeroWord : floor = 0#u64
      · rw [if_pos floorZeroWord]
        have floorZero : floor.val = 0 := by simp [floorZeroWord]
        have dotPositive : 1 ≤ dot.val := by
          exact Nat.one_le_iff_ne_zero.mpr fun zero =>
            zeroWord (UScalar.eq_of_val_eq (by simpa using zero))
        have aboveFloor : dot > floor := by scalar_tac
        exact (aboveFloorWord aboveFloor).elim
      · rw [if_neg floorZeroWord]
        have dotPositive : 1 ≤ dot.val :=
          Nat.one_le_iff_ne_zero.mpr fun zero =>
            zeroWord (UScalar.eq_of_val_eq (by simpa using zero))
        have withinFloor : dot.val ≤ floor.val := by scalar_tac
        by_cases belowFloorWord : dot < floor
        · rw [if_pos belowFloorWord]
          have belowFloor : dot.val < floor.val := by scalar_tac
          simp only [core.ops.range.RangeInclusive.new, bind_tc_ok]
          step as ⟨next, next_post⟩
          have nextValue : next.val = dot.val + 1 := next_post
          step with (extend_range_spec entries next floor canonical.2 (by
            omega)) as ⟨bs, bsOrdered, bsMeaning⟩
          step as ⟨newFloor, newFloor_post⟩
          simp only [RemovePost]
          have newFloorValue : newFloor.val = dot.val - 1 := newFloor_post
          have aboveMeaning : exceptionDots bs.entries =
              exceptionDots entries ∪ Finset.Icc (dot.val + 1) floor.val := by
            simpa [nextValue] using bsMeaning
          have aboveQuery : ∀ counter ∈ bs.entries, dot.val < counter.val := by
            intro counter member
            have valueMember :=
              (counter_mem_exceptionDots counter bs.entries).mpr member
            rw [aboveMeaning] at valueMember
            simp only [Finset.mem_union, Finset.mem_Icc] at valueMember
            rcases valueMember with old | parked
            · have oldMember :=
                (counter_mem_exceptionDots counter entries).mp old
              have aboveFloor := canonical.1 counter oldMember
              change floor.val + 1 < counter.val at aboveFloor
              omega
            · omega
          refine ⟨canonical_retracted dot newFloor dotPositive newFloorValue
              bsOrdered aboveQuery,
            denote_retracted _ dot newFloor canonical dotPositive withinFloor
              newFloorValue aboveMeaning,
            ?_, by omega, fun _ _ => newFloorValue⟩
          have held : dot.val ∈
              denote
                ({ floor := floor, above := { entries := entries } } : State) :=
            (counter_mem_denote dot _ dotPositive).mpr (Or.inl withinFloor)
          simp [held]
        · rw [if_neg belowFloorWord]
          step as ⟨newFloor, newFloor_post⟩
          simp only [RemovePost]
          have atFloor : dot.val = floor.val := by scalar_tac
          have newFloorValue : newFloor.val = dot.val - 1 := newFloor_post
          have aboveMeaning : exceptionDots entries =
              exceptionDots entries ∪ Finset.Icc (dot.val + 1) floor.val := by
            ext counter
            simp [atFloor]
          have aboveQuery : ∀ counter ∈ entries, dot.val < counter.val := by
            intro counter member
            have aboveFloor := canonical.1 counter member
            change floor.val + 1 < counter.val at aboveFloor
            omega
          refine ⟨canonical_retracted dot newFloor dotPositive newFloorValue
              canonical.2 aboveQuery,
            denote_retracted _ dot newFloor canonical dotPositive withinFloor
              newFloorValue aboveMeaning,
            ?_, by omega, fun _ _ => newFloorValue⟩
          have held : dot.val ∈
              denote
                ({ floor := floor, above := { entries := entries } } : State) :=
            (counter_mem_denote dot _ dotPositive).mpr (Or.inl withinFloor)
          simp [held]

/-- Removal composes with a canonical-row refinement and subtracts exactly one
    counter from that row's denotation. -/
theorem remove_refines_row (station : State) (row : Row Std.U64.max)
    (dot : Counter) (refines : RefinesRow station row) :
    minerva.metis.dot_set.station.station_dots_remove_extraction_root station dot
      ⦃ result =>
        Canonical result.1 ∧
          denote result.1 = row.dots.erase dot.val ∧
          result.2 = decide (dot.val ∈ row.dots) ∧
          result.1.floor.val ≤ station.floor.val ∧
          (1 ≤ dot.val → dot.val ≤ station.floor.val →
            result.1.floor.val = dot.val - 1) ⦄ := by
  rcases refines with ⟨canonical, _rowCanonical, meaning⟩
  step with (remove_spec station dot canonical)
  simp only [RemovePost] at result_post
  rcases result_post with
    ⟨resultCanonical, resultMeaning, resultRemoved, resultFloor,
      resultRetraction⟩
  exact ⟨resultCanonical, resultMeaning.trans (by rw [meaning]),
    by rw [resultRemoved, meaning], resultFloor, resultRetraction⟩

/-- The generated removal realizes the semantic funding certificate exactly. -/
theorem remove_accounting (station : State) (dot : Counter)
    (canonical : Canonical station) :
    minerva.metis.dot_set.station.station_dots_remove_extraction_root station dot
      ⦃ result =>
        MinervaOrder.FiniteSupport.excess (denote result.1) +
            (if dot.val ∈ denote station ∧
                dot.val ∉ Finset.Icc 1
                  (MinervaOrder.FiniteSupport.floor (denote station))
              then 1 else 0) =
          MinervaOrder.FiniteSupport.excess (denote station) +
            (if dot.val ∈ Finset.Icc 1
                (MinervaOrder.FiniteSupport.floor (denote station))
              then MinervaOrder.FiniteSupport.floor (denote station) - dot.val
              else 0) ⦄ := by
  step with (remove_spec station dot canonical)
  simp only [RemovePost] at result_post
  rw [result_post.2.1]
  exact MinervaOrder.Amortization.remove_cert (denote station) dot.val

/-! ## Whole-set removal -/

abbrev WholeState := minerva.metis.dot_set.DotSet
abbrev WholeSupport := pure.FrameSupport

/-- One station row embedded in the whole-set support. -/
def taggedRow (station : Std.U32) (row : State) : WholeSupport :=
  ⟨Minerva.Order.FiniteSupportConstructors.tag station.val (denote row)⟩

/-- The station-tagged identity carried by the extracted `Dot`. -/
def taggedDot (dot : minerva.metis.dot.Dot) : Nat × Nat :=
  (dot.station.val, dot.counter.val.val)

/-- Station-tagged denotation of the executable finite-map carrier. -/
def denoteRows : List (Std.U32 × State) → WholeSupport
  | [] => pure.FrameSupport.empty
  | (station, row) :: rest =>
      ⟨Minerva.Order.FiniteSupportConstructors.unionPair (taggedRow station row).dots (denoteRows rest).dots⟩

/-- Whole-set denotation, preserving station identity. -/
def denoteWhole (dots : WholeState) : WholeSupport :=
  denoteRows dots.stations.entries

/-- Strict station order of the executable finite-map carrier. -/
def RowsOrdered (entries : List (Std.U32 × State)) : Prop :=
  (entries.map fun entry => entry.1.val).Pairwise (fun left right => left < right)

/-- Canonical whole sets have ordered, canonical, nonempty station rows. -/
def WholeCanonical (dots : WholeState) : Prop :=
  RowsOrdered dots.stations.entries ∧
    ∀ entry ∈ dots.stations.entries,
      Canonical entry.2 ∧ (denote entry.2).Nonempty

/-- The generated public constructor returns the canonical empty set. -/
theorem dot_set_new_spec :
    minerva.metis.dot_set.dot_set_new_extraction_root
      ⦃ dots => WholeCanonical dots ∧
        denoteWhole dots = pure.FrameSupport.empty ⦄ := by
  unfold minerva.metis.dot_set.dot_set_new_extraction_root
    minerva.metis.dot_set.DotSet.new
    alloc.collections.btree.map.BTreeMapKVGlobal.new
  simp [WholeCanonical, RowsOrdered, denoteWhole, denoteRows]

/-- The generated derived default returns the canonical empty set. -/
theorem dot_set_default_spec :
    minerva.metis.dot_set.dot_set_default_extraction_root
      ⦃ dots => WholeCanonical dots ∧
        denoteWhole dots = pure.FrameSupport.empty ⦄ := by
  unfold minerva.metis.dot_set.dot_set_default_extraction_root
    minerva.metis.dot_set.DotSet.Insts.CoreDefaultDefault.default
    alloc.collections.btree.map.BTreeMapKVGlobal.Insts.CoreDefaultDefault.default
  simp [WholeCanonical, RowsOrdered, denoteWhole, denoteRows]

/-- The generated derived clone is exact under the executable map model. -/
theorem dot_set_clone_exact (dots : WholeState) :
    minerva.metis.dot_set.dot_set_clone_extraction_root dots = ok dots := by
  obtain ⟨⟨entries⟩⟩ := dots
  unfold minerva.metis.dot_set.dot_set_clone_extraction_root
    minerva.metis.dot_set.DotSet.Insts.CoreCloneClone.clone
  simp [alloc.collections.btree.map.BTreeMap.Insts.CoreCloneClone.clone]

/-! ## Ordered whole-set updates -/

/-- Lookup in the ordered finite-map carrier. -/
def lookupRow (query : Std.U32) :
    List (Std.U32 × State) → Option State
  | [] => none
  | (key, row) :: rest =>
      if query.val < key.val then none
      else if query.val = key.val then some row
      else lookupRow query rest

/-- Ordered replacement, inserting the key when absent. -/
def insertRow (query : Std.U32) (row : State) :
    List (Std.U32 × State) → List (Std.U32 × State)
  | [] => [(query, row)]
  | entry@(key, _) :: rest =>
      if query.val < key.val then (query, row) :: entry :: rest
      else if query.val = key.val then (query, row) :: rest
      else entry :: insertRow query row rest

theorem lookupRow_eq_some_mem (query : Std.U32) (row : State) :
    ∀ entries, lookupRow query entries = some row → (query, row) ∈ entries
  | [], found => by simp [lookupRow] at found
  | (key, held) :: rest, found => by
      by_cases less : query.val < key.val
      · rw [lookupRow, if_pos less] at found
        contradiction
      · rw [lookupRow, if_neg less] at found
        by_cases equal : query.val = key.val
        · rw [if_pos equal] at found
          have sameKey : query = key := UScalar.eq_of_val_eq equal
          have sameRow : held = row := Option.some.inj found
          subst key
          subst held
          simp
        · rw [if_neg equal] at found
          exact List.mem_cons_of_mem _
            (lookupRow_eq_some_mem query row rest found)

theorem lookupRow_eq_some_of_mem (query : Std.U32) (row : State) :
    ∀ entries, RowsOrdered entries → (query, row) ∈ entries →
      lookupRow query entries = some row
  | [], _, member => by simp at member
  | (key, held) :: rest, ordered, member => by
      change (key.val :: rest.map fun entry => entry.1.val).Pairwise
        (fun left right => left < right) at ordered
      rw [List.pairwise_cons] at ordered
      rcases List.mem_cons.mp member with same | inRest
      · cases same
        simp [lookupRow]
      · have queryAbove : key.val < query.val :=
          ordered.1 query.val (List.mem_map.mpr ⟨(query, row), inRest, rfl⟩)
        have notLess : ¬query.val < key.val := by omega
        have notEqual : query.val ≠ key.val := by omega
        simp [lookupRow, notLess, notEqual,
          lookupRow_eq_some_of_mem query row rest ordered.2 inRest]

theorem get_u32_eq_lookupRow (query : Std.U32)
    (entries : List (Std.U32 × State)) :
    alloc.collections.btree.map.BTreeMap.get core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket Std.U32) core.cmp.OrdU32 core.cmp.OrdU32
      ({ entries := entries } :
        alloc.collections.btree.map.BTreeMap Std.U32 State Global) query =
      ok (lookupRow query entries) := by
  unfold alloc.collections.btree.map.BTreeMap.get
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
      rcases entry with ⟨key, row⟩
      rcases Nat.lt_trichotomy query.val key.val with less | equal | greater
      · have comparison : compare query.val key.val = .lt := Nat.compare_eq_lt.mpr less
        simp only [VersionVector.CollectionModel.lookup, Station.lookupRow,
          core.borrow.Borrow.Blanket.borrow, core.cmp.OrdU32,
          core.cmp.impls.OrdU32.cmp, comparison, if_pos less, bind_tc_ok]
      · have comparison : compare query.val key.val = .eq := Nat.compare_eq_eq.mpr equal
        have notLess : ¬ query.val < key.val := by
          rw [equal]
          exact Nat.lt_irrefl _
        simp only [VersionVector.CollectionModel.lookup, Station.lookupRow,
          core.borrow.Borrow.Blanket.borrow, core.cmp.OrdU32,
          core.cmp.impls.OrdU32.cmp, comparison, if_neg notLess, if_pos equal, bind_tc_ok]
      · have comparison : compare query.val key.val = .gt := Nat.compare_eq_gt.mpr greater
        have notLess : ¬ query.val < key.val := Nat.not_lt.mpr (Nat.le_of_lt greater)
        have notEqual : query.val ≠ key.val := Nat.ne_of_gt greater
        simp only [VersionVector.CollectionModel.lookup, Station.lookupRow,
          core.borrow.Borrow.Blanket.borrow, core.cmp.OrdU32,
          core.cmp.impls.OrdU32.cmp, comparison, if_neg notLess, if_neg notEqual, bind_tc_ok, ih]

theorem insert_u32_eq_insertRow (query : Std.U32) (row : State)
    (entries : List (Std.U32 × State)) :
    alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
      core.cmp.OrdU32
      ({ entries := entries } :
        alloc.collections.btree.map.BTreeMap Std.U32 State Global)
      query row =
      ok (lookupRow query entries,
        ({ entries := insertRow query row entries } :
          alloc.collections.btree.map.BTreeMap Std.U32 State Global)) := by
  unfold alloc.collections.btree.map.BTreeMap.insert
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
      rcases entry with ⟨key, held⟩
      rcases lt_trichotomy query.val key.val with less | equal | greater
      · simp [VersionVector.CollectionModel.seek, lookupRow, insertRow,
          core.cmp.OrdU32, core.cmp.impls.OrdU32.cmp,
          Nat.compare_eq_lt.mpr less, less]
      · have same : query = key := UScalar.eq_of_val_eq equal
        subst key
        simp [VersionVector.CollectionModel.seek, lookupRow, insertRow,
          core.cmp.OrdU32, core.cmp.impls.OrdU32.cmp]
      · have notLess : ¬query.val < key.val := by omega
        have notEqual : query.val ≠ key.val := by omega
        simp only [VersionVector.CollectionModel.seek, core.cmp.OrdU32,
          core.cmp.impls.OrdU32.cmp, Nat.compare_eq_gt.mpr greater,
          bind_tc_ok]
        generalize seekEq : VersionVector.CollectionModel.seek
          core.cmp.OrdU32 query rest = seek at ih ⊢
        cases seek with
        | fail error => simp at ih
        | div => simp at ih
        | ok parts =>
            rcases parts with ⟨before, found, after⟩
            simp at ih
            simpa [lookupRow, insertRow, notLess, notEqual] using
              And.intro ih.1 (congrArg (List.cons (key, held)) ih.2)

private def emptyRow : State :=
  { floor := 0#u64, above := { entries := [] } }

@[simp] private theorem denote_emptyRow : denote emptyRow = ∅ := by
  simp [emptyRow, denote, exceptionDots]

private theorem emptyRow_canonical : Canonical emptyRow := by
  simp [emptyRow, Canonical, Ordered]

private def pointRow (counter : NonzeroCounter) : State :=
  { floor := 0#u64, above := { entries := [counter.val] } }

@[simp] private theorem denote_pointRow (counter : NonzeroCounter) :
    denote (pointRow counter) = {counter.val.val} := by
  simp [pointRow, denote, exceptionDots]

private theorem station_default_eq :
    minerva.metis.dot_set.station.StationDots.Insts.CoreDefaultDefault.default =
      ok emptyRow := rfl

private def entryDefault (query : Std.U32)
    (entries : List (Std.U32 × State)) :
    Result (State ×
      (State → alloc.collections.btree.map.BTreeMap Std.U32 State Global)) := do
  let (cursor, entryBack) ←
    alloc.collections.btree.map.BTreeMap.entry
      core.core.clone.CloneGlobal core.cmp.OrdU32
      ({ entries := entries } :
        alloc.collections.btree.map.BTreeMap Std.U32 State Global)
      query
  let (row, rowBack) ←
    alloc.collections.btree.map.entry.Entry.or_default core.cmp.OrdU32
      minerva.metis.dot_set.station.StationDots.Insts.CoreDefaultDefault
      core.core.clone.CloneGlobal cursor
  ok (row, fun result => entryBack (rowBack result))

private theorem entry_or_default_u32_eq (query : Std.U32)
    (entries : List (Std.U32 × State)) :
    entryDefault query entries =
      ok (match lookupRow query entries with
          | none => emptyRow
          | some held => held,
        fun result =>
          ({ entries := insertRow query result entries } :
            alloc.collections.btree.map.BTreeMap Std.U32 State Global)) := by
  unfold entryDefault alloc.collections.btree.map.BTreeMap.entry
    alloc.collections.btree.map.entry.Entry.or_default
  simp only [station_default_eq, bind_tc_ok]
  induction entries with
  | nil =>
      simp [VersionVector.CollectionModel.seek, lookupRow, insertRow, emptyRow,
        alloc.collections.btree.map.entry.Entry.or_insert,
        VersionVector.CollectionModel.rebuild]
  | cons entry rest ih =>
      rcases entry with ⟨key, held⟩
      rcases lt_trichotomy query.val key.val with less | equal | greater
      · simp [VersionVector.CollectionModel.seek, lookupRow, insertRow,
          emptyRow, alloc.collections.btree.map.entry.Entry.or_insert,
          VersionVector.CollectionModel.rebuild, core.cmp.OrdU32,
          core.cmp.impls.OrdU32.cmp, Nat.compare_eq_lt.mpr less, less]
      · have same : query = key := UScalar.eq_of_val_eq equal
        subst key
        simp [VersionVector.CollectionModel.seek, lookupRow, insertRow,
          alloc.collections.btree.map.entry.Entry.or_insert,
          VersionVector.CollectionModel.rebuild, core.cmp.OrdU32,
          core.cmp.impls.OrdU32.cmp]
      · have notLess : ¬query.val < key.val := by omega
        have notEqual : query.val ≠ key.val := by omega
        simp only [VersionVector.CollectionModel.seek, core.cmp.OrdU32,
          core.cmp.impls.OrdU32.cmp, Nat.compare_eq_gt.mpr greater,
          bind_tc_ok]
        generalize seekEq : VersionVector.CollectionModel.seek
          core.cmp.OrdU32 query rest = seek at ih ⊢
        cases seek with
        | fail error => simp at ih
        | div => simp at ih
        | ok parts =>
            rcases parts with ⟨before, found, after⟩
            cases found with
            | none =>
                simp [alloc.collections.btree.map.entry.Entry.or_insert,
                  VersionVector.CollectionModel.rebuild, lookupRow, insertRow,
                  emptyRow, notLess, notEqual] at ih ⊢
                refine ⟨ih.1, ?_⟩
                funext result
                have rebuilt := congrArg
                  (fun (map : alloc.collections.btree.map.BTreeMap
                      Std.U32 State Global) =>
                    ({ entries := (key, held) :: map.entries } :
                      alloc.collections.btree.map.BTreeMap Std.U32 State Global))
                  (congrFun ih.2 result)
                simpa using rebuilt
            | some source =>
                simp [alloc.collections.btree.map.entry.Entry.or_insert,
                  VersionVector.CollectionModel.rebuild, lookupRow, insertRow,
                  notLess, notEqual] at ih ⊢
                refine ⟨ih.1, ?_⟩
                funext result
                have rebuilt := congrArg
                  (fun (map : alloc.collections.btree.map.BTreeMap
                      Std.U32 State Global) =>
                    ({ entries := (key, held) :: map.entries } :
                      alloc.collections.btree.map.BTreeMap Std.U32 State Global))
                  (congrFun ih.2 result)
                simpa using rebuilt

private theorem dot_set_insert_eq_entryDefault (entries : List (Std.U32 × State))
    (dot : minerva.metis.dot.Dot) :
    minerva.metis.dot_set.DotSet.insert
        ({ stations := { entries := entries } } : WholeState) dot =
      (do
        let (slot, slotBack) ← entryDefault dot.station entries
        let (inserted, result) ←
          minerva.metis.dot_set.station.StationDots.insert slot dot.counter
        ok (inserted, ({ stations := slotBack result } : WholeState))) := by
  unfold minerva.metis.dot_set.DotSet.insert
    minerva.metis.dot.Dot.impl.station
    minerva.metis.dot.Dot.counter_nonzero
    entryDefault
  simp only [bind_tc_ok]
  generalize entryEq :
    alloc.collections.btree.map.BTreeMap.entry core.core.clone.CloneGlobal
      core.cmp.OrdU32 ({ entries := entries } :
        alloc.collections.btree.map.BTreeMap Std.U32 State Global)
      dot.station = entryResult
  cases entryResult with
  | fail error => simp
  | div => simp
  | ok cursorResult =>
      rcases cursorResult with ⟨cursor, entryBack⟩
      simp only [bind_tc_ok]
      generalize defaultEq :
        alloc.collections.btree.map.entry.Entry.or_default core.cmp.OrdU32
          minerva.metis.dot_set.station.StationDots.Insts.CoreDefaultDefault
          core.core.clone.CloneGlobal cursor = defaultResult
      cases defaultResult with
      | fail error => simp [defaultEq]
      | div => simp [defaultEq]
      | ok pair =>
          rcases pair with ⟨slot, rowBack⟩
          simp [defaultEq]

/-- The actual point insertion updates the looked-up row (or the real default)
and reconstructs the ordered map. This exposes the existing consumed-Entry
normalization without adding canonicality or native length assumptions. -/
theorem dot_set_insert_decompose (dots : WholeState) (dot : minerva.metis.dot.Dot) :
    minerva.metis.dot_set.DotSet.insert dots dot =
      (do
        let (novel, row) ← minerva.metis.dot_set.station.StationDots.insert
          ((lookupRow dot.station dots.stations.entries).getD
            { floor := 0#u64, above := { entries := [] } }) dot.counter
        ok (novel, ({ stations :=
          { entries := insertRow dot.station row dots.stations.entries } } : WholeState))) := by
  rcases dots with ⟨⟨entries⟩⟩
  rw [dot_set_insert_eq_entryDefault, entry_or_default_u32_eq]
  cases found : lookupRow dot.station entries <;>
    simp [emptyRow]

/-- info: 'Station.dot_set_insert_decompose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Station.dot_set_insert_decompose

@[simp]
theorem mem_taggedRow_iff {station : Std.U32} {row : State}
    {tagged : Nat × Nat} :
    tagged ∈ (taggedRow station row).dots ↔
      tagged.1 = station.val ∧ tagged.2 ∈ denote row := by
  rcases tagged with ⟨taggedStation, counter⟩
  simp [taggedRow, and_comm, eq_comm]

@[simp]
theorem denoteRows_append (left right : List (Std.U32 × State)) :
    denoteRows (left ++ right) =
      pure.FrameSupport.merge (denoteRows left) (denoteRows right) := by
  induction left with
  | nil => apply pure.FrameSupport.ext; simp [denoteRows]
  | cons entry rest ih =>
      rcases entry with ⟨station, row⟩
      simp only [List.cons_append, denoteRows, ih]
      apply pure.FrameSupport.ext
      simp [(show Minerva.Order.FiniteSupportConstructors.unionPair = (fun (left right : Finset (Nat × Nat)) => left ∪ right) from rfl), Finset.union_assoc]

@[simp]
theorem denoteWhole_rows (entries : List (Std.U32 × State)) :
    denoteWhole ({ stations := { entries := entries } } : WholeState) =
      denoteRows entries := rfl

@[simp]
theorem mem_denoteRows_iff {entries : List (Std.U32 × State)}
    {tagged : Nat × Nat} :
    tagged ∈ (denoteRows entries).dots ↔
      ∃ station row, (station, row) ∈ entries ∧
        tagged.1 = station.val ∧ tagged.2 ∈ denote row := by
  induction entries with
  | nil =>
      constructor
      · intro member
        exact False.elim (Finset.notMem_empty tagged member)
      · intro witness
        obtain ⟨station,row,member,_⟩ := witness
        exact False.elim (List.not_mem_nil member)
  | cons entry rest ih =>
      rcases entry with ⟨station,row⟩
      change tagged ∈ Minerva.Order.FiniteSupportConstructors.unionPair
        (taggedRow station row).dots (denoteRows rest).dots ↔ _
      rw [Minerva.Order.FiniteSupportConstructors.mem_unionPair,mem_taggedRow_iff,ih]
      constructor
      · intro member
        cases member with
        | inl inFirst => exact ⟨station,row,List.mem_cons_self,inFirst.1,inFirst.2⟩
        | inr inRest =>
            obtain ⟨source,sourceRow,member,sameStation,inRow⟩ := inRest
            exact ⟨source,sourceRow,List.mem_cons_of_mem _ member,sameStation,inRow⟩
      · intro witness
        obtain ⟨source,sourceRow,member,sameStation,inRow⟩ := witness
        cases List.mem_cons.mp member with
        | inl same =>
            have stationEq := congrArg Prod.fst same
            have rowEq := congrArg Prod.snd same
            cases stationEq
            cases rowEq
            exact Or.inl ⟨sameStation,inRow⟩
        | inr inRest => exact Or.inr ⟨source,sourceRow,inRest,sameStation,inRow⟩

private theorem rows_above_insertRow (lower query : Std.U32)
    (row : State) (entries : List (Std.U32 × State))
    (queryAbove : lower.val < query.val)
    (entriesAbove : ∀ entry ∈ entries, lower.val < entry.1.val) :
    ∀ entry ∈ insertRow query row entries, lower.val < entry.1.val := by
  induction entries with
  | nil => simpa [insertRow] using queryAbove
  | cons entry rest ih =>
      rcases entry with ⟨key, held⟩
      have keyAbove := entriesAbove (key, held) (by simp)
      have restAbove : ∀ entry ∈ rest, lower.val < entry.1.val := by
        intro following member
        exact entriesAbove following (by simp [member])
      rcases lt_trichotomy query.val key.val with less | equal | greater
      · simpa [insertRow, less] using And.intro queryAbove
          (And.intro keyAbove restAbove)
      · simpa [insertRow, equal] using And.intro queryAbove restAbove
      · have notLess : ¬query.val < key.val := by omega
        have notEqual : query.val ≠ key.val := by omega
        simpa [insertRow, notLess, notEqual] using
          And.intro keyAbove (ih restAbove)

private theorem insertRow_merge_spec
    (entries : List (Std.U32 × State)) (query : Std.U32)
    (incoming result : State)
    (canonical : WholeCanonical
      ({ stations := { entries := entries } } : WholeState))
    (incomingNonempty : (denote incoming).Nonempty)
    (resultCanonical : Canonical result)
    (resultMeaning : denote result =
      match lookupRow query entries with
      | none => denote incoming
      | some held => denote held ∪ denote incoming) :
    WholeCanonical
        ({ stations := { entries := insertRow query result entries } } :
          WholeState) ∧
      denoteRows (insertRow query result entries) =
        pure.FrameSupport.merge (denoteRows entries)
          (taggedRow query incoming) := by
  have resultNonempty : (denote result).Nonempty := by
    rw [resultMeaning]
    cases lookupRow query entries with
    | none => exact incomingNonempty
    | some held => exact incomingNonempty.mono Finset.subset_union_right
  induction entries generalizing result with
  | nil =>
      constructor
      · refine ⟨by simp [RowsOrdered, insertRow], ?_⟩
        intro entry member
        simp only [insertRow, List.mem_cons, List.not_mem_nil] at member
        rcases member with rfl | contradiction
        · exact ⟨resultCanonical, resultNonempty⟩
        · contradiction
      · apply pure.FrameSupport.ext
        simp [(show Minerva.Order.FiniteSupportConstructors.unionPair = (fun (left right : Finset (Nat × Nat)) => left ∪ right) from rfl), Minerva.Order.FiniteSupportConstructors.tag, Finset.map_eq_image, denoteRows, insertRow, lookupRow, taggedRow, resultMeaning]
  | cons entry rest ih =>
      rcases entry with ⟨key, held⟩
      have ordered :
          (key.val :: (rest.map fun following => following.1.val)).Pairwise
            (fun left right => left < right) := canonical.1
      rw [List.pairwise_cons] at ordered
      have heldValid := canonical.2 (key, held) (by simp)
      have restValid : ∀ following ∈ rest,
          Canonical following.2 ∧ (denote following.2).Nonempty := by
        intro following member
        exact canonical.2 following (by simp [member])
      have restCanonical : WholeCanonical
          ({ stations := { entries := rest } } : WholeState) :=
        ⟨ordered.2, restValid⟩
      rcases lt_trichotomy query.val key.val with less | equal | greater
      · have queryBeforeRest : ∀ following ∈ rest,
            query.val < following.1.val := by
          intro following member
          exact less.trans (ordered.1 following.1.val
            (List.mem_map.mpr ⟨following, member, rfl⟩))
        constructor
        · refine ⟨?_, ?_⟩
          · simp only [insertRow, less, if_true, RowsOrdered, List.map_cons,
              List.pairwise_cons]
            refine ⟨?_, ordered⟩
            intro value member
            simp only [List.mem_cons, List.mem_map] at member
            rcases member with rfl | ⟨following, inRest, rfl⟩
            · exact less
            · exact queryBeforeRest following inRest
          · intro following member
            simp only [insertRow, less, if_true, List.mem_cons] at member
            rcases member with rfl | member
            · exact ⟨resultCanonical, resultNonempty⟩
            · exact canonical.2 following (by simpa using member)
        · apply pure.FrameSupport.ext
          simp [(show Minerva.Order.FiniteSupportConstructors.unionPair = (fun (left right : Finset (Nat × Nat)) => left ∪ right) from rfl), Minerva.Order.FiniteSupportConstructors.tag, Finset.map_eq_image, insertRow, less, lookupRow, denoteRows, taggedRow,
            resultMeaning, Finset.union_comm,
            Finset.union_left_comm]
      · have same : query = key := UScalar.eq_of_val_eq equal
        subst key
        constructor
        · refine ⟨?_, ?_⟩
          · simpa [insertRow, RowsOrdered] using ordered
          · intro following member
            have insertedEq :
                insertRow query result ((query, held) :: rest) =
                  (query, result) :: rest := by simp [insertRow]
            rw [insertedEq] at member
            rcases List.mem_cons.mp member with same | inRest
            · cases same
              exact ⟨resultCanonical, resultNonempty⟩
            · exact restValid following inRest
        · apply pure.FrameSupport.ext
          simp [(show Minerva.Order.FiniteSupportConstructors.unionPair = (fun (left right : Finset (Nat × Nat)) => left ∪ right) from rfl), Minerva.Order.FiniteSupportConstructors.tag, Finset.map_eq_image, insertRow, lookupRow, denoteRows, taggedRow, resultMeaning,
            Finset.image_union, Finset.union_comm,
            Finset.union_left_comm]
      · have notLess : ¬query.val < key.val := by omega
        have notEqual : query.val ≠ key.val := by omega
        have recursiveMeaning : denote result =
            match lookupRow query rest with
            | none => denote incoming
            | some source => denote source ∪ denote incoming := by
          simpa [lookupRow, notLess, notEqual] using resultMeaning
        have recursive := ih result restCanonical resultCanonical recursiveMeaning
          resultNonempty
        constructor
        · refine ⟨?_, ?_⟩
          · simp only [insertRow, notLess, notEqual, if_false, RowsOrdered,
              List.map_cons, List.pairwise_cons]
            refine ⟨?_, recursive.1.1⟩
            intro value member
            rcases List.mem_map.mp member with ⟨following, inInserted, rfl⟩
            exact rows_above_insertRow key query result rest greater
              (fun source sourceMember => ordered.1 source.1.val
                (List.mem_map.mpr ⟨source, sourceMember, rfl⟩))
              following inInserted
          · intro following member
            simp only [insertRow, notLess, notEqual, if_false,
              List.mem_cons] at member
            rcases member with rfl | member
            · exact heldValid
            · exact recursive.1.2 following member
        · rw [insertRow, if_neg notLess, if_neg notEqual, denoteRows,
            recursive.2, denoteRows]
          apply pure.FrameSupport.ext
          simp [(show Minerva.Order.FiniteSupportConstructors.unionPair = (fun (left right : Finset (Nat × Nat)) => left ∪ right) from rfl), Finset.union_assoc]

private def InsertMethodPost (row : State) (counter : NonzeroCounter) :
    Bool × State → Prop
  | (inserted, result) => InsertPost row counter (result, inserted)

private theorem insert_method_spec (row : State) (counter : NonzeroCounter)
    (canonical : Canonical row) :
    minerva.metis.dot_set.station.StationDots.insert row counter
      ⦃ result => InsertMethodPost row counter result ⦄ := by
  have wrapped := insert_spec row counter canonical
  unfold minerva.metis.dot_set.station.station_dots_insert_extraction_root at wrapped
  cases equation : minerva.metis.dot_set.station.StationDots.insert row counter with
  | ok result =>
      rcases result with ⟨inserted, result⟩
      simpa [equation, InsertMethodPost] using wrapped
  | fail error => simp [equation] at wrapped
  | div => simp [equation] at wrapped

/-- The generated public point insertion preserves the canonical whole-set
    carrier and adds exactly the station-tagged source dot. -/
theorem dot_set_insert_spec (dots : WholeState) (dot : minerva.metis.dot.Dot)
    (canonical : WholeCanonical dots) :
    minerva.metis.dot_set.dot_set_insert_extraction_root dots dot
      ⦃ result =>
        WholeCanonical result.1 ∧
          denoteWhole result.1 = pure.FrameSupport.merge
            (denoteWhole dots) (taggedRow dot.station (pointRow dot.counter)) ∧
          result.2 = decide (taggedDot dot ∉ (denoteWhole dots).dots) ⦄ := by
  rcases dots with ⟨⟨entries⟩⟩
  unfold minerva.metis.dot_set.dot_set_insert_extraction_root
  rw [dot_set_insert_eq_entryDefault]
  rw [entry_or_default_u32_eq]
  simp only [bind_tc_ok]
  cases lookup : lookupRow dot.station entries with
  | none =>
      change Aeneas.Std.WP.spec (do
        let (inserted, dots) ← do
          let (inserted, result) ←
            minerva.metis.dot_set.station.StationDots.insert emptyRow dot.counter
          ok (inserted, ({ stations :=
            ({ entries := insertRow dot.station result entries } :
              alloc.collections.btree.map.BTreeMap Std.U32 State Global) } :
            WholeState))
        ok (dots, inserted)) _
      have method := insert_method_spec emptyRow dot.counter emptyRow_canonical
      cases equation : minerva.metis.dot_set.station.StationDots.insert
          emptyRow dot.counter with
      | fail error => simp [equation] at method
      | div => simp [equation] at method
      | ok pair =>
          rcases pair with ⟨inserted, result⟩
          have resultPost : InsertMethodPost emptyRow dot.counter
              (inserted, result) := by simpa [equation] using method
          simp only [InsertMethodPost, InsertPost] at resultPost
          rcases resultPost with
            ⟨resultCanonical, resultMeaning, resultNovelty, _⟩
          simp only [bind_tc_ok]
          have whole := insertRow_merge_spec entries dot.station
            (pointRow dot.counter) result canonical (by simp) resultCanonical
            (by simpa [lookup] using resultMeaning)
          refine ⟨whole.1, whole.2, ?_⟩
          rw [resultNovelty]
          change decide (dot.counter.val.val ∉ denote emptyRow) =
            decide (taggedDot dot ∉ (denoteRows entries).dots)
          rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
          constructor
          · intro missing taggedMember
            rw [mem_denoteRows_iff] at taggedMember
            rcases taggedMember with
              ⟨station, row, member, sameStation, counterMember⟩
            have same : dot.station = station := UScalar.eq_of_val_eq sameStation
            subst station
            have found := lookupRow_eq_some_of_mem dot.station row entries
              canonical.1 member
            rw [lookup] at found
            contradiction
          · intro missing
            simp
  | some held =>
      change Aeneas.Std.WP.spec (do
        let (inserted, dots) ← do
          let (inserted, result) ←
            minerva.metis.dot_set.station.StationDots.insert held dot.counter
          ok (inserted, ({ stations :=
            ({ entries := insertRow dot.station result entries } :
              alloc.collections.btree.map.BTreeMap Std.U32 State Global) } :
            WholeState))
        ok (dots, inserted)) _
      have heldMember := lookupRow_eq_some_mem dot.station held entries lookup
      have heldCanonical := (canonical.2 (dot.station, held) heldMember).1
      have method := insert_method_spec held dot.counter heldCanonical
      cases equation : minerva.metis.dot_set.station.StationDots.insert
          held dot.counter with
      | fail error => simp [equation] at method
      | div => simp [equation] at method
      | ok pair =>
          rcases pair with ⟨inserted, result⟩
          have resultPost : InsertMethodPost held dot.counter
              (inserted, result) := by simpa [equation] using method
          simp only [InsertMethodPost, InsertPost] at resultPost
          rcases resultPost with
            ⟨resultCanonical, resultMeaning, resultNovelty, _⟩
          simp only [bind_tc_ok]
          have whole := insertRow_merge_spec entries dot.station
            (pointRow dot.counter) result canonical (by simp) resultCanonical
            (by
              rw [lookup, denote_pointRow, resultMeaning]
              ext counter
              simp [or_comm])
          refine ⟨whole.1, whole.2, ?_⟩
          rw [resultNovelty]
          change decide (dot.counter.val.val ∉ denote held) =
            decide (taggedDot dot ∉ (denoteRows entries).dots)
          rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
          constructor
          · intro missing taggedMember
            rw [mem_denoteRows_iff] at taggedMember
            rcases taggedMember with
              ⟨station, row, member, sameStation, counterMember⟩
            have same : dot.station = station := UScalar.eq_of_val_eq sameStation
            subst station
            have found := lookupRow_eq_some_of_mem dot.station row entries
              canonical.1 member
            rw [lookup] at found
            have rowEq : row = held := (Option.some.inj found).symm
            exact missing (rowEq ▸ counterMember)
          · intro missing counterMember
            apply missing
            rw [mem_denoteRows_iff]
            exact ⟨dot.station, held, heldMember, rfl, counterMember⟩

/-- The generated insertion method adds exactly one tagged identity. -/
theorem dot_set_insert_method_spec
    (dots : WholeState) (dot : minerva.metis.dot.Dot)
    (canonical : WholeCanonical dots) :
    minerva.metis.dot_set.DotSet.insert dots dot
      ⦃ result =>
        WholeCanonical result.2 ∧
          (denoteWhole result.2).dots =
            insert (taggedDot dot) (denoteWhole dots).dots ⦄ := by
  have wrapped := dot_set_insert_spec dots dot canonical
  unfold minerva.metis.dot_set.dot_set_insert_extraction_root at wrapped
  cases equation : minerva.metis.dot_set.DotSet.insert dots dot with
  | fail error => simp [equation] at wrapped
  | div => simp [equation] at wrapped
  | ok result =>
      rcases result with ⟨inserted, output⟩
      simp only [equation, bind_tc_ok, WP.spec_ok] at wrapped ⊢
      refine ⟨wrapped.1, ?_⟩
      rw [wrapped.2.1, pure.FrameSupport.merge_dots]
      simp [taggedDot, taggedRow, pointRow, denote, exceptionDots]

/-- info: 'Station.dot_set_insert_method_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.dot_set_insert_method_spec

private def WholeMergeBodyPost
    (rest : List (Std.U32 × State))
    (stations : alloc.collections.btree.map.BTreeMap Std.U32 State Global)
    (station : Std.U32) (incoming : State) :
    Aeneas.Std.WP.Post (ControlFlow
      (alloc.collections.btree.map.Iter Std.U32 State ×
        alloc.collections.btree.map.BTreeMap Std.U32 State Global)
      (alloc.collections.btree.map.BTreeMap Std.U32 State Global))
  | .cont (iter, output) =>
      iter.remaining = rest ∧
        WholeCanonical ({ stations := output } : WholeState) ∧
        denoteWhole ({ stations := output } : WholeState) =
          pure.FrameSupport.merge
            (denoteWhole ({ stations := stations } : WholeState))
            (taggedRow station incoming)
  | .done _ => False

private theorem merge_method_spec (left right : State)
    (leftCanonical : Canonical left) (rightCanonical : Canonical right) :
    minerva.metis.dot_set.station.StationDots.merge left right
      ⦃ result =>
        Canonical result ∧ denote result = denote left ∪ denote right ⦄ := by
  have wrapped := merge_spec left right leftCanonical rightCanonical
  unfold minerva.metis.dot_set.station.station_dots_merge_extraction_root at wrapped
  exact wrapped

private theorem dot_set_merge_body_cons
    (station : Std.U32) (incoming : State)
    (rest : List (Std.U32 × State))
    (stations : alloc.collections.btree.map.BTreeMap Std.U32 State Global)
    (canonical : WholeCanonical ({ stations := stations } : WholeState))
    (incomingCanonical : Canonical incoming)
    (incomingNonempty : (denote incoming).Nonempty) :
    minerva.metis.dot_set.algebra.DotSet.merge_loop.body
        { remaining := (station, incoming) :: rest } stations
      ⦃ WholeMergeBodyPost rest stations station incoming ⦄ := by
  unfold minerva.metis.dot_set.algebra.DotSet.merge_loop.body
  change Aeneas.Std.WP.spec (do
    let found ← alloc.collections.btree.map.BTreeMap.get
      core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket Std.U32)
      core.cmp.OrdU32 core.cmp.OrdU32 stations station
    let merged ← core.option.Option.map_or_else
      minerva.metis.dot_set.algebra.DotSet.merge.closure.Insts.CoreOpsFunctionFnOnceTupleStationDots
      minerva.metis.dot_set.algebra.DotSet.merge.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedStationDotsStationDots
      found incoming incoming
    let (_, output) ← alloc.collections.btree.map.BTreeMap.insert
      core.core.clone.CloneGlobal core.cmp.OrdU32 stations station merged
    ok (ControlFlow.cont
      (({ remaining := rest } :
        alloc.collections.btree.map.Iter Std.U32 State), output)))
    (WholeMergeBodyPost rest stations station incoming)
  rw [get_u32_eq_lookupRow]
  simp only [bind_tc_ok]
  cases lookup : lookupRow station stations.entries with
  | none =>
      simp [core.option.Option.map_or_else,
        minerva.metis.dot_set.algebra.DotSet.merge.closure.Insts.CoreOpsFunctionFnOnceTupleStationDots.call_once,
        minerva.metis.dot_set.station.StationDots.Insts.CoreCloneClone.clone,
        alloc.collections.btree.set.BTreeSet.Insts.CoreCloneClone.clone, lift]
      rw [insert_u32_eq_insertRow]
      simp only [bind_tc_ok]
      have vacantMeaning : denote incoming =
          match lookupRow station stations.entries with
          | none => denote incoming
          | some held => denote held ∪ denote incoming := by
        simp [lookup]
      have inserted := insertRow_merge_spec stations.entries station incoming
        incoming canonical incomingNonempty incomingCanonical vacantMeaning
      exact ⟨rfl, inserted⟩
  | some held =>
      simp only [core.option.Option.map_or_else,
        minerva.metis.dot_set.algebra.DotSet.merge.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedStationDotsStationDots.call_once]
      step with (merge_method_spec held incoming
        (canonical.2 (station, held)
          (lookupRow_eq_some_mem station held stations.entries lookup)).1
        incomingCanonical)
      rw [insert_u32_eq_insertRow]
      simp only [bind_tc_ok]
      have inserted := insertRow_merge_spec stations.entries station incoming
        merged canonical incomingNonempty merged_post1 (by simpa [lookup])
      exact ⟨rfl, inserted⟩

private def RowsValid (entries : List (Std.U32 × State)) : Prop :=
  ∀ entry ∈ entries, Canonical entry.2 ∧ (denote entry.2).Nonempty

private theorem dot_set_merge_loop_spec
    (iter : alloc.collections.btree.map.Iter Std.U32 State)
    (stations : alloc.collections.btree.map.BTreeMap Std.U32 State Global)
    (canonical : WholeCanonical ({ stations := stations } : WholeState))
    (scheduleValid : RowsValid iter.remaining) :
    minerva.metis.dot_set.algebra.DotSet.merge_loop iter stations
      ⦃ output =>
        WholeCanonical ({ stations := output } : WholeState) ∧
          denoteWhole ({ stations := output } : WholeState) =
            pure.FrameSupport.merge
              (denoteWhole ({ stations := stations } : WholeState))
              (denoteRows iter.remaining) ⦄ := by
  unfold minerva.metis.dot_set.algebra.DotSet.merge_loop
  let target := pure.FrameSupport.merge
    (denoteWhole ({ stations := stations } : WholeState))
    (denoteRows iter.remaining)
  apply loop.spec_decr_nat
    (measure := fun (state :
      alloc.collections.btree.map.Iter Std.U32 State ×
        alloc.collections.btree.map.BTreeMap Std.U32 State Global) =>
      state.1.remaining.length)
    (inv := fun state =>
      WholeCanonical ({ stations := state.2 } : WholeState) ∧
        RowsValid state.1.remaining ∧
        pure.FrameSupport.merge
            (denoteWhole ({ stations := state.2 } : WholeState))
            (denoteRows state.1.remaining) = target)
    (post := fun output =>
      WholeCanonical ({ stations := output } : WholeState) ∧
        denoteWhole ({ stations := output } : WholeState) = target)
    (body := fun state =>
      minerva.metis.dot_set.algebra.DotSet.merge_loop.body state.1 state.2)
    (x := (iter, stations))
  · rintro ⟨⟨remaining⟩, current⟩
      ⟨currentCanonical, remainingValid, currentMeaning⟩
    cases remaining with
    | nil =>
        simp [minerva.metis.dot_set.algebra.DotSet.merge_loop.body,
          alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next,
          WP.spec_ok]
        refine ⟨currentCanonical, ?_⟩
        have targetEq :
            denoteWhole ({ stations := current } : WholeState) = target := by
          rw [← currentMeaning]
          apply pure.FrameSupport.ext
          simp [denoteRows]
        exact targetEq
    | cons entry rest =>
        rcases entry with ⟨station, incoming⟩
        have incomingValid := remainingValid (station, incoming) (by simp)
        apply WP.spec_mono
          (dot_set_merge_body_cons station incoming rest current
            currentCanonical incomingValid.1 incomingValid.2)
        rintro (⟨nextIter, output⟩ | output) bodyPost
        · simp only [WholeMergeBodyPost] at bodyPost
          rcases bodyPost with
            ⟨remainingEq, outputCanonical, outputMeaning⟩
          simp only
          rw [remainingEq]
          refine ⟨⟨outputCanonical, ?_, ?_⟩, by simp⟩
          · intro following member
            exact remainingValid following (by simp [member])
          · rw [outputMeaning]
            apply pure.FrameSupport.ext
            have meaning := currentMeaning
            simp only [denoteRows] at meaning
            have meaningDots := congrArg pure.FrameSupport.dots meaning
            simpa [(show Minerva.Order.FiniteSupportConstructors.unionPair = (fun (left right : Finset (Nat × Nat)) => left ∪ right) from rfl), target, Finset.union_assoc] using meaningDots
        · simp [WholeMergeBodyPost] at bodyPost
  · exact ⟨canonical, scheduleValid, rfl⟩

/-- Generated whole-set merge preserves the canonical finite-map carrier and
    realizes station-tagged support union exactly. -/
theorem dot_set_merge_spec (left right : WholeState)
    (leftCanonical : WholeCanonical left)
    (rightCanonical : WholeCanonical right) :
    minerva.metis.dot_set.algebra.dot_set_merge_extraction_root left right
      ⦃ result =>
        WholeCanonical result ∧
          denoteWhole result = pure.FrameSupport.merge
            (denoteWhole left) (denoteWhole right) ⦄ := by
  unfold minerva.metis.dot_set.algebra.dot_set_merge_extraction_root
    minerva.metis.dot_set.algebra.DotSet.merge
  simp only [
    alloc.collections.btree.map.BTreeMap.Insts.CoreCloneClone.clone,
    bind_tc_ok,
    SharedABTreeMap.Insts.CoreIterTraitsCollectIntoIteratorPairSharedAKSharedAVIter.into_iter]
  step with (dot_set_merge_loop_spec
    ({ remaining := right.stations.entries } :
      alloc.collections.btree.map.Iter Std.U32 State)
    left.stations leftCanonical rightCanonical.2) as
      ⟨output, outputCanonical, outputMeaning⟩
  exact ⟨outputCanonical, outputMeaning⟩

/-! ## Whole-set intersection -/

private theorem lookupRow_eq_some_iff_mem (query : Std.U32) (row : State)
    (entries : List (Std.U32 × State)) (ordered : RowsOrdered entries) :
    lookupRow query entries = some row ↔ (query, row) ∈ entries := by
  constructor
  · exact lookupRow_eq_some_mem query row entries
  · induction entries with
    | nil => simp
    | cons entry rest ih =>
        rcases entry with ⟨key, held⟩
        simp only [RowsOrdered, List.map_cons, List.pairwise_cons] at ordered
        rcases ordered with ⟨keyBefore, restOrdered⟩
        intro member
        simp only [List.mem_cons, Prod.mk.injEq] at member
        rcases member with ⟨keyEq, rowEq⟩ | inRest
        · subst key
          subst held
          simp [lookupRow]
        · have queryAfter : key.val < query.val :=
            keyBefore query.val
              (List.mem_map.mpr ⟨(query, row), inRest, rfl⟩)
          have notLess : ¬query.val < key.val := by omega
          have notEqual : query.val ≠ key.val := by omega
          simp [lookupRow, notLess, notEqual, ih restOrdered inRest]

private theorem mem_denoteRows_at_lookup (station : Std.U32) (counter : Nat)
    (entries : List (Std.U32 × State)) (ordered : RowsOrdered entries) :
    (station.val, counter) ∈ (denoteRows entries).dots ↔
      ∃ row, lookupRow station entries = some row ∧ counter ∈ denote row := by
  rw [mem_denoteRows_iff]
  constructor
  · rintro ⟨source, row, member, stationEq, counterMember⟩
    have same : source = station := UScalar.eq_of_val_eq stationEq.symm
    subst source
    exact ⟨row, (lookupRow_eq_some_iff_mem station row entries ordered).mpr
      member, counterMember⟩
  · rintro ⟨row, found, counterMember⟩
    exact ⟨station, row,
      (lookupRow_eq_some_iff_mem station row entries ordered).mp found,
      rfl, counterMember⟩

private theorem taggedRow_intersection_rows (station : Std.U32) (row : State)
    (entries : List (Std.U32 × State)) (ordered : RowsOrdered entries) :
    pure.FrameSupport.intersection (taggedRow station row) (denoteRows entries) =
      match lookupRow station entries with
      | none => pure.FrameSupport.empty
      | some peer =>
          ⟨(denote row ∩ denote peer).image fun counter =>
            (station.val, counter)⟩ := by
  apply pure.FrameSupport.ext
  ext tagged
  rcases tagged with ⟨taggedStation, counter⟩
  by_cases sameStation : taggedStation = station.val
  · subst taggedStation
    simp only [pure.FrameSupport.intersection_dots, Finset.mem_inter,
      mem_taggedRow_iff, true_and]
    rw [mem_denoteRows_at_lookup station counter entries ordered]
    cases found : lookupRow station entries with
    | none => simp
    | some peer =>
        simp
  · simp only [pure.FrameSupport.intersection_dots, Finset.mem_inter,
      mem_taggedRow_iff, sameStation, false_and]
    cases lookupRow station entries with
    | none => simp
    | some peer =>
        simp only [Finset.mem_image, Finset.mem_inter]
        constructor
        · intro impossible
          contradiction
        · rintro ⟨source, _, taggedEq⟩
          exact sameStation (congrArg Prod.fst taggedEq).symm

/-- Processed output stations precede every unvisited source station. -/
private def RowsBefore (output remaining : List (Std.U32 × State)) : Prop :=
  ∀ held ∈ output, ∀ pending ∈ remaining, held.1.val < pending.1.val

private theorem insertRow_after (query : Std.U32) (row : State)
    (entries : List (Std.U32 × State))
    (before : ∀ entry ∈ entries, entry.1.val < query.val) :
    insertRow query row entries = entries ++ [(query, row)] := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
      rcases entry with ⟨key, held⟩
      have keyBefore : key.val < query.val := by
        simpa using before (key, held) (by simp)
      have restBefore : ∀ entry ∈ rest, entry.1.val < query.val := by
        intro following member
        simpa using before following (by simp [member])
      have notLess : ¬query.val < key.val := by omega
      have notEqual : query.val ≠ key.val := by omega
      simp [insertRow, notLess, notEqual, ih restBefore]

private theorem append_row_spec (entries : List (Std.U32 × State))
    (station : Std.U32) (row : State)
    (canonical : WholeCanonical
      ({ stations := { entries := entries } } : WholeState))
    (before : ∀ entry ∈ entries, entry.1.val < station.val)
    (rowCanonical : Canonical row) (rowNonempty : (denote row).Nonempty) :
    WholeCanonical
        ({ stations := { entries := entries ++ [(station, row)] } } :
          WholeState) ∧
      denoteRows (entries ++ [(station, row)]) =
        pure.FrameSupport.merge (denoteRows entries) (taggedRow station row) := by
  constructor
  · constructor
    · have oldOrdered : RowsOrdered entries := canonical.1
      unfold RowsOrdered at oldOrdered ⊢
      rw [List.map_append]
      simp only [List.map_cons, List.map_nil]
      rw [List.pairwise_append]
      exact ⟨oldOrdered, by simp, by
        intro left leftMember right rightMember
        simp only [List.mem_singleton] at rightMember
        subst right
        rcases List.mem_map.mp leftMember with ⟨entry, member, rfl⟩
        exact before entry member⟩
    · intro entry member
      rw [List.mem_append] at member
      rcases member with old | added
      · exact canonical.2 entry old
      · simp only [List.mem_singleton] at added
        subst entry
        exact ⟨rowCanonical, rowNonempty⟩
  · rw [denoteRows_append]
    apply pure.FrameSupport.ext
    simp [denoteRows]

private theorem intersect_method_spec (left right : State)
    (leftCanonical : Canonical left) (rightCanonical : Canonical right) :
    minerva.metis.dot_set.station.StationDots.intersect left right
      ⦃ result => Canonical result ∧
        denote result = denote left ∩ denote right ⦄ := by
  have wrapped := intersect_spec left right leftCanonical rightCanonical
  unfold minerva.metis.dot_set.station.station_dots_intersect_extraction_root at wrapped
  exact wrapped

private def WholeIntersectBodyPost
    (rest : List (Std.U32 × State))
    (stations : alloc.collections.btree.map.BTreeMap Std.U32 State Global)
    (other : WholeState) (station : Std.U32) (slot : State) :
    Aeneas.Std.WP.Post (ControlFlow
      (alloc.collections.btree.map.Iter Std.U32 State ×
        alloc.collections.btree.map.BTreeMap Std.U32 State Global)
      (alloc.collections.btree.map.BTreeMap Std.U32 State Global))
  | .cont (iter, output) =>
      iter.remaining = rest ∧
        WholeCanonical ({ stations := output } : WholeState) ∧
        RowsBefore output.entries rest ∧
        denoteWhole ({ stations := output } : WholeState) =
          pure.FrameSupport.merge
            (denoteWhole ({ stations := stations } : WholeState))
            (pure.FrameSupport.intersection
              (taggedRow station slot) (denoteWhole other))
  | .done _ => False

private theorem dot_set_intersect_body_cons
    (station : Std.U32) (slot : State)
    (rest : List (Std.U32 × State))
    (stations : alloc.collections.btree.map.BTreeMap Std.U32 State Global)
    (other : WholeState)
    (currentCanonical : WholeCanonical
      ({ stations := stations } : WholeState))
    (otherCanonical : WholeCanonical other)
    (sourceOrdered : RowsOrdered ((station, slot) :: rest))
    (slotCanonical : Canonical slot)
    (before : RowsBefore stations.entries ((station, slot) :: rest)) :
    minerva.metis.dot_set.algebra.DotSet.intersect_loop.body other
        { remaining := (station, slot) :: rest } stations
      ⦃ WholeIntersectBodyPost rest stations other station slot ⦄ := by
  unfold minerva.metis.dot_set.algebra.DotSet.intersect_loop.body
  change Aeneas.Std.WP.spec (do
    let found ← alloc.collections.btree.map.BTreeMap.get
      core.core.clone.CloneGlobal (core.borrow.Borrow.Blanket Std.U32)
      core.cmp.OrdU32 core.cmp.OrdU32 other.stations station
    match found with
    | none => ok (ControlFlow.cont
        (({ remaining := rest } :
          alloc.collections.btree.map.Iter Std.U32 State), stations))
    | some peer => do
        let common ←
          minerva.metis.dot_set.station.StationDots.intersect slot peer
        if common.floor > 0#u64 then
          let (_, output) ← alloc.collections.btree.map.BTreeMap.insert
            core.core.clone.CloneGlobal core.cmp.OrdU32 stations station common
          ok (ControlFlow.cont
            (({ remaining := rest } :
              alloc.collections.btree.map.Iter Std.U32 State), output))
        else do
          let empty ← alloc.collections.btree.set.BTreeSet.is_empty
            core.core.clone.CloneGlobal common.above
          if empty then
            ok (ControlFlow.cont
              (({ remaining := rest } :
                alloc.collections.btree.map.Iter Std.U32 State), stations))
          else
            let (_, output) ← alloc.collections.btree.map.BTreeMap.insert
              core.core.clone.CloneGlobal core.cmp.OrdU32 stations station common
            ok (ControlFlow.cont
              (({ remaining := rest } :
                alloc.collections.btree.map.Iter Std.U32 State), output)))
    (WholeIntersectBodyPost rest stations other station slot)
  rw [get_u32_eq_lookupRow]
  simp only [bind_tc_ok]
  cases lookup : lookupRow station other.stations.entries with
  | none =>
      simp only
      refine ⟨rfl, currentCanonical, ?_, ?_⟩
      · intro held heldMember pending pendingMember
        exact before held heldMember pending (by simp [pendingMember])
      · change denoteRows stations.entries =
          pure.FrameSupport.merge (denoteRows stations.entries)
            (pure.FrameSupport.intersection (taggedRow station slot)
              (denoteRows other.stations.entries))
        rw [taggedRow_intersection_rows station slot
          other.stations.entries otherCanonical.1, lookup]
        apply pure.FrameSupport.ext
        simp
  | some peer =>
      simp only
      have peerCanonical :=
        (otherCanonical.2 (station, peer)
          ((lookupRow_eq_some_iff_mem station peer other.stations.entries
            otherCanonical.1).mp lookup)).1
      step with (intersect_method_spec slot peer slotCanonical peerCanonical) as
        ⟨common, commonCanonical, commonMeaning⟩
      have commonTagged :
          pure.FrameSupport.intersection (taggedRow station slot)
              (denoteWhole other) = taggedRow station common := by
        change pure.FrameSupport.intersection (taggedRow station slot)
            (denoteRows other.stations.entries) = taggedRow station common
        rw [taggedRow_intersection_rows station slot
          other.stations.entries otherCanonical.1, lookup]
        apply pure.FrameSupport.ext
        simp [Minerva.Order.FiniteSupportConstructors.tag, Finset.map_eq_image, taggedRow, commonMeaning]
      have currentBefore : ∀ entry ∈ stations.entries,
          entry.1.val < station.val := by
        intro entry member
        exact before entry member (station, slot) (by simp)
      have sourceParts :
          (∀ pending ∈ rest, station.val < pending.1.val) ∧
            RowsOrdered rest := by
        unfold RowsOrdered at sourceOrdered
        simp only [List.map_cons, List.pairwise_cons] at sourceOrdered
        refine ⟨?_, sourceOrdered.2⟩
        intro pending member
        exact sourceOrdered.1 pending.1.val
          (List.mem_map.mpr ⟨pending, member, rfl⟩)
      have nextBefore : RowsBefore
          (stations.entries ++ [(station, common)]) rest := by
        intro held heldMember pending pendingMember
        rw [List.mem_append] at heldMember
        rcases heldMember with old | added
        · exact before held old pending (by simp [pendingMember])
        · simp only [List.mem_singleton] at added
          subst held
          exact sourceParts.1 pending pendingMember
      by_cases floorPositive : common.floor > 0#u64
      · rw [if_pos floorPositive]
        rw [insert_u32_eq_insertRow]
        simp only [bind_tc_ok]
        rw [insertRow_after station common stations.entries currentBefore]
        have resultNonempty : (denote common).Nonempty := by
          have positive : 1 ≤ common.floor.val := by scalar_tac
          exact ⟨1, by simp [denote, positive]⟩
        have appended := append_row_spec stations.entries station common
          currentCanonical currentBefore commonCanonical resultNonempty
        exact ⟨rfl, appended.1, nextBefore, by
          change denoteRows (stations.entries ++ [(station, common)]) =
            pure.FrameSupport.merge (denoteRows stations.entries)
              (pure.FrameSupport.intersection (taggedRow station slot)
                (denoteWhole other))
          rw [appended.2, commonTagged]⟩
      · rw [if_neg floorPositive]
        unfold alloc.collections.btree.set.BTreeSet.is_empty
        simp only [bind_tc_ok]
        by_cases aboveEmpty : common.above.entries.isEmpty = true
        · rw [if_pos aboveEmpty]
          refine ⟨rfl, currentCanonical, ?_, ?_⟩
          · intro held heldMember pending pendingMember
            exact before held heldMember pending (by simp [pendingMember])
          · have floorZero : common.floor = 0#u64 := by scalar_tac
            have entriesEmpty : common.above.entries = [] := by
              simpa [List.isEmpty_iff] using aboveEmpty
            rw [commonTagged]
            apply pure.FrameSupport.ext
            simp [taggedRow, denote, floorZero, entriesEmpty, exceptionDots]
        · rw [if_neg aboveEmpty]
          rw [insert_u32_eq_insertRow]
          simp only [bind_tc_ok]
          rw [insertRow_after station common stations.entries currentBefore]
          have resultNonempty : (denote common).Nonempty := by
            have entriesNonempty : common.above.entries ≠ [] := by
              intro empty
              apply aboveEmpty
              simp [empty]
            rcases List.exists_mem_of_ne_nil _ entriesNonempty with
              ⟨counter, member⟩
            refine ⟨counter.val, ?_⟩
            simp only [denote, Minerva.Order.FiniteSupportConstructors.mem_unionNat]
            exact Or.inr
              ((counter_mem_exceptionDots counter common.above.entries).mpr
                member)
          have appended := append_row_spec stations.entries station common
            currentCanonical currentBefore commonCanonical resultNonempty
          exact ⟨rfl, appended.1, nextBefore, by
            change denoteRows (stations.entries ++ [(station, common)]) =
              pure.FrameSupport.merge (denoteRows stations.entries)
                (pure.FrameSupport.intersection (taggedRow station slot)
                  (denoteWhole other))
            rw [appended.2, commonTagged]⟩

private theorem dot_set_intersect_loop_spec
    (iter : alloc.collections.btree.map.Iter Std.U32 State)
    (other : WholeState)
    (stations : alloc.collections.btree.map.BTreeMap Std.U32 State Global)
    (currentCanonical : WholeCanonical
      ({ stations := stations } : WholeState))
    (otherCanonical : WholeCanonical other)
    (scheduleOrdered : RowsOrdered iter.remaining)
    (scheduleValid : RowsValid iter.remaining)
    (before : RowsBefore stations.entries iter.remaining) :
    minerva.metis.dot_set.algebra.DotSet.intersect_loop iter other stations
      ⦃ output =>
        WholeCanonical ({ stations := output } : WholeState) ∧
          denoteWhole ({ stations := output } : WholeState) =
            pure.FrameSupport.merge
              (denoteWhole ({ stations := stations } : WholeState))
              (pure.FrameSupport.intersection
                (denoteRows iter.remaining) (denoteWhole other)) ⦄ := by
  unfold minerva.metis.dot_set.algebra.DotSet.intersect_loop
  let target := pure.FrameSupport.merge
    (denoteWhole ({ stations := stations } : WholeState))
    (pure.FrameSupport.intersection
      (denoteRows iter.remaining) (denoteWhole other))
  apply loop.spec_decr_nat
    (measure := fun (state :
      alloc.collections.btree.map.Iter Std.U32 State ×
        alloc.collections.btree.map.BTreeMap Std.U32 State Global) =>
      state.1.remaining.length)
    (inv := fun state =>
      WholeCanonical ({ stations := state.2 } : WholeState) ∧
        RowsOrdered state.1.remaining ∧
        RowsValid state.1.remaining ∧
        RowsBefore state.2.entries state.1.remaining ∧
        pure.FrameSupport.merge
            (denoteWhole ({ stations := state.2 } : WholeState))
            (pure.FrameSupport.intersection
              (denoteRows state.1.remaining) (denoteWhole other)) = target)
    (post := fun output =>
      WholeCanonical ({ stations := output } : WholeState) ∧
        denoteWhole ({ stations := output } : WholeState) = target)
    (body := fun state =>
      minerva.metis.dot_set.algebra.DotSet.intersect_loop.body
        other state.1 state.2)
    (x := (iter, stations))
  · rintro ⟨⟨remaining⟩, current⟩
      ⟨canonical, remainingOrdered, remainingValid, rowsBefore, meaning⟩
    cases remaining with
    | nil =>
        simp [minerva.metis.dot_set.algebra.DotSet.intersect_loop.body,
          alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next,
          WP.spec_ok]
        refine ⟨canonical, ?_⟩
        rw [← meaning]
        apply pure.FrameSupport.ext
        simp [denoteRows]
    | cons entry rest =>
        rcases entry with ⟨station, slot⟩
        have slotValid := remainingValid (station, slot) (by simp)
        apply WP.spec_mono
          (dot_set_intersect_body_cons station slot rest current other
            canonical otherCanonical remainingOrdered slotValid.1 rowsBefore)
        rintro (⟨nextIter, output⟩ | output) bodyPost
        · simp only [WholeIntersectBodyPost] at bodyPost
          rcases bodyPost with
            ⟨remainingEq, outputCanonical, outputBefore, outputMeaning⟩
          simp only
          rw [remainingEq]
          refine ⟨⟨outputCanonical, ?_, ?_, outputBefore, ?_⟩, by simp⟩
          · change RowsOrdered ((station, slot) :: rest) at remainingOrdered
            unfold RowsOrdered at remainingOrdered ⊢
            simp only [List.map_cons, List.pairwise_cons] at remainingOrdered
            exact remainingOrdered.2
          · intro following member
            exact remainingValid following (by simp [member])
          · rw [outputMeaning]
            apply pure.FrameSupport.ext
            have meaningDots := congrArg pure.FrameSupport.dots meaning
            simpa [(show Minerva.Order.FiniteSupportConstructors.unionPair = (fun (left right : Finset (Nat × Nat)) => left ∪ right) from rfl), target, denoteRows, Finset.union_assoc,
              Finset.union_inter_distrib_right] using meaningDots
        · simp [WholeIntersectBodyPost] at bodyPost
  · exact ⟨currentCanonical, scheduleOrdered, scheduleValid, before, rfl⟩

/-- Generated whole-set intersection preserves canonical nonempty rows and
    realizes station-tagged support intersection exactly. -/
theorem dot_set_intersect_spec (left right : WholeState)
    (leftCanonical : WholeCanonical left)
    (rightCanonical : WholeCanonical right) :
    minerva.metis.dot_set.algebra.dot_set_intersect_extraction_root left right
      ⦃ result =>
        WholeCanonical result ∧
          denoteWhole result = pure.FrameSupport.intersection
            (denoteWhole left) (denoteWhole right) ⦄ := by
  unfold minerva.metis.dot_set.algebra.dot_set_intersect_extraction_root
    minerva.metis.dot_set.algebra.DotSet.intersect
  simp only [alloc.collections.btree.map.BTreeMapKVGlobal.new,
    bind_tc_ok,
    SharedABTreeMap.Insts.CoreIterTraitsCollectIntoIteratorPairSharedAKSharedAVIter.into_iter]
  have emptyCanonical : WholeCanonical
      ({ stations := { entries := [] } } : WholeState) := by
    simp [WholeCanonical, RowsOrdered]
  have emptyBefore : RowsBefore [] left.stations.entries := by simp [RowsBefore]
  step with (dot_set_intersect_loop_spec
    ({ remaining := left.stations.entries } :
      alloc.collections.btree.map.Iter Std.U32 State)
    right ({ entries := [] } :
      alloc.collections.btree.map.BTreeMap Std.U32 State Global)
    emptyCanonical rightCanonical leftCanonical.1 leftCanonical.2 emptyBefore) as
      ⟨output, outputCanonical, outputMeaning⟩
  refine ⟨outputCanonical, ?_⟩
  rw [outputMeaning]
  apply pure.FrameSupport.ext
  simp [denoteWhole, denoteRows]

private def SeekPost (entries : List (Std.U32 × State))
    (query : Std.U32) :
    List (Std.U32 × State) × Option (Std.U32 × State) ×
      List (Std.U32 × State) → Prop
  | (before, found, after) =>
      entries = before ++ found.toList ++ after ∧
        (∀ entry ∈ before, entry.1.val < query.val) ∧
        match found with
        | none => ∀ entry ∈ after, query.val < entry.1.val
        | some entry =>
            entry.1.val = query.val ∧
              ∀ following ∈ after, query.val < following.1.val

private theorem seek_u32_spec (query : Std.U32)
    (entries : List (Std.U32 × State)) (ordered : RowsOrdered entries) :
    Station.MapModel.seekBorrowed
      (core.borrow.Borrow.Blanket Std.U32) core.cmp.OrdU32 query entries
      ⦃ result => SeekPost entries query result ⦄ := by
  induction entries with
  | nil => simp [Station.MapModel.seekBorrowed, SeekPost]
  | cons entry rest ih =>
      rcases entry with ⟨key, row⟩
      have orderedParts :
          (∀ following ∈ rest, key.val < following.1.val) ∧
            RowsOrdered rest := by
        change (key.val :: rest.map fun following => following.1.val).Pairwise
          (fun left right => left < right) at ordered
        rw [List.pairwise_cons] at ordered
        refine ⟨?_, ordered.2⟩
        intro following member
        exact ordered.1 following.1.val
          (List.mem_map.mpr ⟨following, member, rfl⟩)
      rcases lt_trichotomy query.val key.val with less | equal | greater
      · simp [Station.MapModel.seekBorrowed,
          core.borrow.Borrow.Blanket.borrow, core.cmp.OrdU32,
          core.cmp.impls.OrdU32.cmp, Nat.compare_eq_lt.mpr less, SeekPost]
        intro following followingRow member
        rcases member with ⟨rfl, rfl⟩ | member
        ·
          exact less
        · exact less.trans
            (orderedParts.1 (following, followingRow) member)
      · have same : query = key := UScalar.eq_of_val_eq equal
        subst key
        simp [Station.MapModel.seekBorrowed,
          core.borrow.Borrow.Blanket.borrow, core.cmp.OrdU32,
          core.cmp.impls.OrdU32.cmp, SeekPost]
        exact fun following followingRow member =>
          orderedParts.1 (following, followingRow) member
      · simp only [Station.MapModel.seekBorrowed]
        simp [core.borrow.Borrow.Blanket.borrow, core.cmp.OrdU32,
          core.cmp.impls.OrdU32.cmp, Nat.compare_eq_gt.mpr greater]
        step with (ih orderedParts.2) as
          ⟨before, found, after, recursivePost⟩
        simp only [SeekPost] at recursivePost ⊢
        rcases recursivePost with
          ⟨decomposition, beforeBounds, foundBounds⟩
        refine ⟨by simp [decomposition], ?_, foundBounds⟩
        intro current member
        simp only [List.mem_cons] at member
        rcases member with rfl | member
        · exact greater
        · exact beforeBounds current member

private def GetMutPost
    (map : alloc.collections.btree.map.BTreeMap Std.U32 State Global)
    (query : Std.U32) :
    Option State ×
      (Option State → alloc.collections.btree.map.BTreeMap Std.U32 State Global) → Prop
  | (value, writeback) =>
      ∃ before found after,
        SeekPost map.entries query (before, found, after) ∧
          match found with
          | none => value = none ∧ ∀ updated, writeback updated = map
          | some (key, row) =>
              value = some row ∧
                ∀ updated, writeback updated =
                  { entries := before ++
                      (key, updated.getD row) :: after }

private theorem get_mut_u32_spec
    (map : alloc.collections.btree.map.BTreeMap Std.U32 State Global)
    (query : Std.U32) (ordered : RowsOrdered map.entries) :
    alloc.collections.btree.map.BTreeMap.get_mut core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket Std.U32) core.cmp.OrdU32 core.cmp.OrdU32
      map query ⦃ result => GetMutPost map query result ⦄ := by
  unfold alloc.collections.btree.map.BTreeMap.get_mut
  step with (seek_u32_spec query map.entries ordered) as
    ⟨before, found, after, seekPost⟩
  cases found with
  | none => exact ⟨before, none, after, seekPost, rfl, fun _ => rfl⟩
  | some entry =>
      rcases entry with ⟨key, row⟩
      refine ⟨before, some (key, row), after, seekPost, rfl, ?_⟩
      intro updated
      cases updated <;> rfl

private theorem seek_u32_found_eq (query key : Std.U32) (row : State)
    (before after : List (Std.U32 × State))
    (beforeBounds : ∀ entry ∈ before, entry.1.val < query.val)
    (keyEq : key.val = query.val) :
    Station.MapModel.seekBorrowed
      (core.borrow.Borrow.Blanket Std.U32) core.cmp.OrdU32 query
      (before ++ (key, row) :: after) =
        ok (before, some (key, row), after) := by
  induction before with
  | nil =>
      have same : query = key := UScalar.eq_of_val_eq keyEq.symm
      subst key
      simp [Station.MapModel.seekBorrowed,
        core.borrow.Borrow.Blanket.borrow, core.cmp.OrdU32,
        core.cmp.impls.OrdU32.cmp]
  | cons entry rest ih =>
      rcases entry with ⟨held, heldRow⟩
      have heldBefore : held.val < query.val :=
        beforeBounds (held, heldRow) (by simp)
      have restBefore : ∀ entry ∈ rest, entry.1.val < query.val := by
        intro entry member
        exact beforeBounds entry (by simp [member])
      simp [Station.MapModel.seekBorrowed,
        core.borrow.Borrow.Blanket.borrow, core.cmp.OrdU32,
        core.cmp.impls.OrdU32.cmp, Nat.compare_eq_gt.mpr heldBefore,
        ih restBefore]

private theorem remove_u32_found_spec (query key : Std.U32) (row : State)
    (before after : List (Std.U32 × State))
    (beforeBounds : ∀ entry ∈ before, entry.1.val < query.val)
    (keyEq : key.val = query.val) :
    alloc.collections.btree.map.BTreeMap.remove core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket Std.U32) core.cmp.OrdU32 core.cmp.OrdU32
      ({ entries := before ++ (key, row) :: after } :
        alloc.collections.btree.map.BTreeMap Std.U32 State Global) query
      ⦃ result => result.1 = some row ∧ result.2.entries = before ++ after ⦄ := by
  unfold alloc.collections.btree.map.BTreeMap.remove
  rw [seek_u32_found_eq query key row before after beforeBounds keyEq]
  simp

private theorem selected_mem_denoteRows_iff (station key : Std.U32)
    (counter : Nat) (row : State)
    (before after : List (Std.U32 × State))
    (beforeBounds : ∀ entry ∈ before, entry.1.val < station.val)
    (keyEq : key.val = station.val)
    (afterBounds : ∀ entry ∈ after, station.val < entry.1.val) :
    (station.val, counter) ∈
        (denoteRows (before ++ (key, row) :: after)).dots ↔
      counter ∈ denote row := by
  rw [mem_denoteRows_iff]
  constructor
  · rintro ⟨source, sourceRow, inEntries, sameStation, member⟩
    simp only at sameStation
    rw [List.mem_append] at inEntries
    rcases inEntries with inBefore | inFollowing
    · have before : source.val < station.val :=
        beforeBounds (source, sourceRow) inBefore
      omega
    · simp only [List.mem_cons] at inFollowing
      rcases inFollowing with same | inAfter
      · cases same
        exact member
      · have after : station.val < source.val :=
          afterBounds (source, sourceRow) inAfter
        omega
  · intro member
    exact ⟨key, row, by simp, keyEq.symm, member⟩

private theorem denoteRows_replace_eq_erase (station key : Std.U32)
    (counter : Nat) (row resultRow : State)
    (before after : List (Std.U32 × State))
    (beforeBounds : ∀ entry ∈ before, entry.1.val < station.val)
    (keyEq : key.val = station.val)
    (afterBounds : ∀ entry ∈ after, station.val < entry.1.val)
    (meaning : denote resultRow = (denote row).erase counter) :
    denoteRows (before ++ (key, resultRow) :: after) =
      pure.FrameSupport.erase
        (denoteRows (before ++ (key, row) :: after))
        (station.val, counter) := by
  apply pure.FrameSupport.ext
  ext tagged
  rcases tagged with ⟨taggedStation, taggedCounter⟩
  by_cases selected : (taggedStation, taggedCounter) = (station.val, counter)
  · cases selected
    rw [selected_mem_denoteRows_iff station key counter resultRow before after
      beforeBounds keyEq afterBounds]
    simp [meaning]
  · simp only [pure.FrameSupport.erase_dots, Finset.mem_erase]
    constructor
    · intro resultMember
      refine ⟨selected, ?_⟩
      rw [mem_denoteRows_iff] at resultMember ⊢
      rcases resultMember with
        ⟨source, sourceRow, inEntries, sameStation, member⟩
      rw [List.mem_append] at inEntries
      rcases inEntries with inBefore | inFollowing
      · exact ⟨source, sourceRow,
          List.mem_append.mpr (Or.inl inBefore), sameStation, member⟩
      · simp only [List.mem_cons] at inFollowing
        rcases inFollowing with same | inAfter
        · cases same
          rw [meaning] at member
          have counterDistinct : taggedCounter ≠ counter := by
            intro sameCounter
            apply selected
            simp only [Prod.mk.injEq, sameCounter, and_true]
            exact sameStation.trans keyEq
          exact ⟨key, row, by simp, sameStation,
            (Finset.mem_erase.mp member).2⟩
        · exact ⟨source, sourceRow, List.mem_append.mpr
              (Or.inr (List.mem_cons.mpr (Or.inr inAfter))),
              sameStation, member⟩
    · rintro ⟨_, originalMember⟩
      rw [mem_denoteRows_iff] at originalMember ⊢
      rcases originalMember with
        ⟨source, sourceRow, inEntries, sameStation, member⟩
      rw [List.mem_append] at inEntries
      rcases inEntries with inBefore | inFollowing
      · exact ⟨source, sourceRow,
          List.mem_append.mpr (Or.inl inBefore), sameStation, member⟩
      · simp only [List.mem_cons] at inFollowing
        rcases inFollowing with same | inAfter
        · cases same
          have counterDistinct : taggedCounter ≠ counter := by
            intro sameCounter
            apply selected
            simp only [Prod.mk.injEq, sameCounter, and_true]
            exact sameStation.trans keyEq
          exact ⟨key, resultRow, by simp, sameStation, by
            rw [meaning]
            exact Finset.mem_erase.mpr ⟨counterDistinct, member⟩⟩
        · exact ⟨source, sourceRow, List.mem_append.mpr
              (Or.inr (List.mem_cons.mpr (Or.inr inAfter))),
              sameStation, member⟩

/-- Whole-set removal does not rewrite rows at other stations. -/
def RowsUnchangedAway (before after : List (Std.U32 × State))
    (station : Std.U32) : Prop :=
  ∀ key row, key.val ≠ station.val →
    ((key, row) ∈ after ↔ (key, row) ∈ before)

private def WholeRemovePost (dots : WholeState)
    (dot : minerva.metis.dot.Dot) : WholeState × Bool → Prop
  | (result, removed) =>
      WholeCanonical result ∧
        denoteWhole result = pure.FrameSupport.erase (denoteWhole dots) (taggedDot dot) ∧
        removed = decide (taggedDot dot ∈ (denoteWhole dots).dots) ∧
        RowsUnchangedAway dots.stations.entries result.stations.entries dot.station

private def RemoveMethodPost (row : State) (counter : Counter) :
    Bool × State → Prop
  | (removed, result) => RemovePost row counter (result, removed)

private theorem remove_method_spec (row : State) (counter : Counter)
    (canonical : Canonical row) :
    minerva.metis.dot_set.station.StationDots.remove row counter
      ⦃ result => RemoveMethodPost row counter result ⦄ := by
  have wrapped := remove_spec row counter canonical
  unfold minerva.metis.dot_set.station.station_dots_remove_extraction_root at wrapped
  cases equation : minerva.metis.dot_set.station.StationDots.remove row counter with
  | ok result =>
      rcases result with ⟨removed, result⟩
      simpa [equation, RemoveMethodPost] using wrapped
  | fail error => simp [equation] at wrapped
  | div => simp [equation] at wrapped

/-- The generated store-role removal erases exactly one tagged identity,
    preserves the canonical map carrier, and leaves other stations unchanged. -/
theorem dot_set_remove_spec (dots : WholeState) (dot : minerva.metis.dot.Dot)
    (canonical : WholeCanonical dots) :
    minerva.metis.dot_set.dot_set_remove_extraction_root dots dot
      ⦃ result => WholeRemovePost dots dot result ⦄ := by
  unfold minerva.metis.dot_set.dot_set_remove_extraction_root
    minerva.metis.dot_set.DotSet.remove
    minerva.metis.dot.Dot.impl.station
    minerva.metis.dot.Dot.counter_nonzero
  simp only [bind_tc_ok]
  unfold minerva.metis.dot_set.DotSet.remove_at
  step with (get_mut_u32_spec dots.stations dot.station canonical.1)
  rcases removed with ⟨value, writeback⟩
  simp only [GetMutPost] at dots1
  rcases dots1 with ⟨before, found, after, seekPost, mapPost⟩
  cases found with
  | none =>
      rw [mapPost.1]
      have writebackEq := mapPost.2
      unfold WholeRemovePost
      step*
      rw [writebackEq none]
      simp [SeekPost] at seekPost
      have missing : taggedDot dot ∉ (denoteWhole dots).dots := by
        intro member
        change taggedDot dot ∈ (denoteRows dots.stations.entries).dots at member
        rcases mem_denoteRows_iff.mp member with
          ⟨source, sourceRow, inEntries, sameStation, _⟩
        rw [seekPost.1] at inEntries
        simp only [List.mem_append] at inEntries
        rcases inEntries with inBefore | inAfter
        · have before : source.val < dot.station.val := by
            exact seekPost.2.1 source sourceRow inBefore
          simp only [taggedDot] at sameStation
          omega
        · have after : dot.station.val < source.val := by
            exact seekPost.2.2 source sourceRow inAfter
          simp only [taggedDot] at sameStation
          omega
      refine ⟨canonical, ?_, by simp [missing], ?_⟩
      · apply pure.FrameSupport.ext
        simp [missing]
      · intro key row distinct
        rfl
  | some entry =>
      rcases entry with ⟨key, row⟩
      rw [mapPost.1]
      have writebackEq := mapPost.2
      simp only [SeekPost] at seekPost
      have rowCanonical := (canonical.2 (key, row) (by
        rw [seekPost.1]
        simp)).1
      unfold WholeRemovePost
      simp only [get_eq, bind_tc_ok]
      step with (remove_method_spec row dot.counter.val rowCanonical)
      rcases removed with ⟨wasRemoved, resultRow⟩
      simp only [RemoveMethodPost, RemovePost] at dots1
      rcases dots1 with
        ⟨resultCanonical, resultMeaning, resultRemoved, resultFloor,
          resultRetraction⟩
      have decomposition :
          dots.stations.entries = before ++ (key, row) :: after := by
        simpa using seekPost.1
      have oldOrdered : RowsOrdered (before ++ (key, row) :: after) := by
        rw [← decomposition]
        exact canonical.1
      have otherKeyUnchanged (resultEntries : List (Std.U32 × State))
          (shape : resultEntries = before ++ after ∨
            resultEntries = before ++ (key, resultRow) :: after) :
          RowsUnchangedAway dots.stations.entries resultEntries dot.station := by
        intro other otherRow distinct
        have otherNeKey : other ≠ key := by
          intro same
          subst other
          exact distinct seekPost.2.2.1
        rw [decomposition]
        rcases shape with rfl | rfl <;> simp [otherNeKey]
      have updatedPost (resultNonempty : (denote resultRow).Nonempty) :
          WholeCanonical
              ({ stations := { entries :=
                before ++ (key, resultRow) :: after } } : WholeState) ∧
            denoteWhole
                ({ stations := { entries :=
                  before ++ (key, resultRow) :: after } } : WholeState) =
              pure.FrameSupport.erase (denoteWhole dots) (taggedDot dot) ∧
            wasRemoved =
              decide (taggedDot dot ∈ (denoteWhole dots).dots) ∧
            RowsUnchangedAway dots.stations.entries
              (before ++ (key, resultRow) :: after) dot.station := by
        have resultOrdered :
            RowsOrdered (before ++ (key, resultRow) :: after) := by
          unfold RowsOrdered at oldOrdered ⊢
          simpa using oldOrdered
        refine ⟨⟨resultOrdered, ?_⟩, ?_, ?_,
          otherKeyUnchanged _ (Or.inr rfl)⟩
        · intro entry member
          rw [List.mem_append] at member
          rcases member with inBefore | inFollowing
          · exact canonical.2 entry (by
              rw [decomposition]
              exact List.mem_append.mpr (Or.inl inBefore))
          · simp only [List.mem_cons] at inFollowing
            rcases inFollowing with same | inAfter
            · cases same
              exact ⟨resultCanonical, resultNonempty⟩
            · exact canonical.2 entry (by
                rw [decomposition]
                exact List.mem_append.mpr
                  (Or.inr (List.mem_cons.mpr (Or.inr inAfter))))
        · change denoteRows (before ++ (key, resultRow) :: after) =
            pure.FrameSupport.erase
              (denoteRows dots.stations.entries) (taggedDot dot)
          rw [decomposition]
          exact denoteRows_replace_eq_erase dot.station key
            dot.counter.val.val row resultRow before after seekPost.2.1
            seekPost.2.2.1 seekPost.2.2.2 resultMeaning
        · rw [resultRemoved]
          rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
          change dot.counter.val.val ∈ denote row ↔
            taggedDot dot ∈ (denoteRows dots.stations.entries).dots
          rw [decomposition]
          exact (selected_mem_denoteRows_iff dot.station key
            dot.counter.val.val row before after seekPost.2.1
            seekPost.2.2.1 seekPost.2.2.2).symm
      have deletedPost (resultEmpty : denote resultRow = ∅) :
          WholeCanonical
              ({ stations := { entries := before ++ after } } : WholeState) ∧
            denoteWhole
                ({ stations := { entries := before ++ after } } : WholeState) =
              pure.FrameSupport.erase (denoteWhole dots) (taggedDot dot) ∧
            wasRemoved =
              decide (taggedDot dot ∈ (denoteWhole dots).dots) ∧
            RowsUnchangedAway dots.stations.entries
              (before ++ after) dot.station := by
        have deletedSublist :
            List.Sublist (before ++ after)
              (before ++ (key, row) :: after) :=
          (List.Sublist.refl before).append
            (List.sublist_cons_self (key, row) after)
        have resultOrdered : RowsOrdered (before ++ after) := by
          unfold RowsOrdered at oldOrdered ⊢
          exact List.Pairwise.sublist (deletedSublist.map _) oldOrdered
        refine ⟨⟨resultOrdered, ?_⟩, ?_, ?_,
          otherKeyUnchanged _ (Or.inl rfl)⟩
        · intro entry member
          exact canonical.2 entry (by
            rw [decomposition]
            exact deletedSublist.subset member)
        · calc
            denoteWhole
                ({ stations := { entries := before ++ after } } : WholeState) =
                denoteRows (before ++ (key, resultRow) :: after) := by
              apply pure.FrameSupport.ext
              simp [denoteRows_append, denoteRows, taggedRow, resultEmpty]
            _ = pure.FrameSupport.erase
                (denoteRows (before ++ (key, row) :: after))
                (dot.station.val, dot.counter.val.val) :=
              denoteRows_replace_eq_erase dot.station key
                dot.counter.val.val row resultRow before after seekPost.2.1
                seekPost.2.2.1 seekPost.2.2.2 resultMeaning
            _ = pure.FrameSupport.erase (denoteWhole dots) (taggedDot dot) := by
              change pure.FrameSupport.erase
                (denoteRows (before ++ (key, row) :: after))
                  (dot.station.val, dot.counter.val.val) =
                pure.FrameSupport.erase
                  (denoteRows dots.stations.entries) (taggedDot dot)
              rw [decomposition]
              rfl
        · rw [resultRemoved]
          rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
          change dot.counter.val.val ∈ denote row ↔
            taggedDot dot ∈ (denoteRows dots.stations.entries).dots
          rw [decomposition]
          exact (selected_mem_denoteRows_iff dot.station key
            dot.counter.val.val row before after seekPost.2.1
            seekPost.2.2.1 seekPost.2.2.2).symm
      step* +splitIte
      by_cases floorZero : resultRow.floor = 0#u64
      · rw [if_pos floorZero]
        unfold alloc.collections.btree.set.BTreeSet.is_empty
        simp only [bind_tc_ok]
        by_cases aboveEmpty : resultRow.above.entries.isEmpty = true
        · rw [if_pos aboveEmpty]
          rw [writebackEq (some resultRow)]
          simp only [Option.getD_some]
          step with (remove_u32_found_spec dot.station key resultRow
            before after seekPost.2.1 seekPost.2.2.1)
          rcases removed with ⟨removedValue, mapResult⟩
          step*
          rcases mapResult with ⟨entries⟩
          simp only at removed_post2
          subst entries
          apply deletedPost
          have entriesEmpty : resultRow.above.entries = [] := by
            simpa [List.isEmpty_iff] using aboveEmpty
          unfold denote
          rw [floorZero, entriesEmpty]
          simp [exceptionDots]
        · rw [if_neg aboveEmpty]
          rw [writebackEq (some resultRow)]
          simp only [Option.getD_some]
          step*
          apply updatedPost
          have entriesNonempty : resultRow.above.entries ≠ [] := by
            intro empty
            apply aboveEmpty
            simp [empty]
          rcases List.exists_mem_of_ne_nil _ entriesNonempty with
            ⟨counter, member⟩
          refine ⟨counter.val, ?_⟩
          simp only [denote, Minerva.Order.FiniteSupportConstructors.mem_unionNat]
          exact Or.inr
            ((counter_mem_exceptionDots counter resultRow.above.entries).mpr
              member)
      · rw [if_neg floorZero]
        rw [writebackEq (some resultRow)]
        simp only [Option.getD_some]
        step*
        apply updatedPost
        have floorPositive : 1 ≤ resultRow.floor.val := by
          apply Nat.one_le_iff_ne_zero.mpr
          intro zero
          apply floorZero
          exact UScalar.eq_of_val_eq (by simpa using zero)
        refine ⟨1, ?_⟩
        simp [denote, floorPositive]

/-! ## Witnessed cut embedding -/

private def cutRow (count : Std.U64) : State :=
  { floor := count, above := { entries := [] } }

private def embedCutFold (entries : List (Std.U32 × State)) :
    List (Std.U32 × Std.U64) → List (Std.U32 × State) := fun schedule =>
  List.foldl
    (fun held (entry : Std.U32 × Std.U64) =>
      insertRow entry.1 (cutRow entry.2) held)
    entries schedule

def CutEntriesOrdered (entries : List (Std.U32 × Std.U64)) : Prop :=
  (entries.map fun entry => entry.1.val).Pairwise (fun left right => left < right)

def CutEntriesPositive (entries : List (Std.U32 × Std.U64)) : Prop :=
  ∀ entry ∈ entries, 0 < entry.2.val

def CutWellFormed (cut : minerva.metis.attest.Cut) : Prop :=
  CutEntriesPositive cut.counters.entries ∧
    CutEntriesOrdered cut.counters.entries

def EmbedsCut (cut : minerva.metis.attest.Cut) (dots : WholeState) : Prop :=
  dots.stations.entries = cut.counters.entries.map fun entry =>
    (entry.1, ({ floor := entry.2, above := { entries := [] } } : State))

def CutSupport (cut : minerva.metis.attest.Cut) : WholeSupport :=
  denoteRows (cut.counters.entries.map fun entry =>
    (entry.1, ({ floor := entry.2, above := { entries := [] } } : State)))

private theorem insertRow_eq_append (query : Std.U32) (row : State) :
    ∀ entries : List (Std.U32 × State),
      (∀ entry ∈ entries, entry.1.val < query.val) →
      insertRow query row entries = entries ++ [(query, row)]
  | [], _ => rfl
  | entry :: rest, before => by
      rcases entry with ⟨key, held⟩
      have keyBefore : key.val < query.val := by
        simpa using before (key, held) (by simp)
      have notLess : ¬query.val < key.val := by omega
      have notEqual : query.val ≠ key.val := by omega
      rw [insertRow, if_neg notLess, if_neg notEqual,
        insertRow_eq_append query row rest]
      · rfl
      · intro following member
        exact before following (List.mem_cons_of_mem _ member)

private theorem embedCutFold_eq_append
    (schedule : List (Std.U32 × Std.U64)) :
    ∀ held : List (Std.U32 × State),
      (∀ heldEntry ∈ held, ∀ scheduledEntry ∈ schedule,
        heldEntry.1.val < scheduledEntry.1.val) →
      CutEntriesOrdered schedule →
      embedCutFold held schedule =
        held ++ schedule.map fun entry => (entry.1, cutRow entry.2) := by
  induction schedule with
  | nil =>
      intro held _ _
      simp [embedCutFold]
  | cons entry rest ih =>
      intro held before ordered
      rcases entry with ⟨station, count⟩
      change (station.val :: rest.map fun following => following.1.val).Pairwise
        (fun left right => left < right) at ordered
      rw [List.pairwise_cons] at ordered
      have heldBefore : ∀ heldEntry ∈ held,
          heldEntry.1.val < station.val := by
        intro heldEntry member
        exact before heldEntry member (station, count) (by simp)
      rw [embedCutFold, List.foldl_cons,
        insertRow_eq_append station (cutRow count) held heldBefore]
      change embedCutFold (held ++ [(station, cutRow count)]) rest =
        held ++ ((station, cutRow count) ::
          rest.map fun following => (following.1, cutRow following.2))
      rw [ih (held ++ [(station, cutRow count)])]
      · simp
      · intro heldEntry heldMember scheduledEntry scheduledMember
        rcases List.mem_append.mp heldMember with inHeld | last
        · exact before heldEntry inHeld scheduledEntry
            (List.mem_cons_of_mem _ scheduledMember)
        · have same : heldEntry = (station, cutRow count) := by simpa using last
          subst heldEntry
          exact ordered.1 scheduledEntry.1.val
            (List.mem_map.mpr ⟨scheduledEntry, scheduledMember, rfl⟩)
      · exact ordered.2

private theorem embedCutFold_eq_map (entries : List (Std.U32 × Std.U64))
    (ordered : CutEntriesOrdered entries) :
    embedCutFold [] entries =
      entries.map fun entry => (entry.1, cutRow entry.2) := by
  simpa using embedCutFold_eq_append entries [] (by simp) ordered

private theorem cutRow_canonical (count : Std.U64) :
    Canonical (cutRow count) := by
  simp [cutRow, Canonical, Ordered]

private theorem cutRow_nonempty (count : Std.U64) (positive : 0 < count.val) :
    (denote (cutRow count)).Nonempty := by
  refine ⟨1, ?_⟩
  simp [cutRow, denote, exceptionDots]
  omega

private theorem mappedCut_canonical (cut : minerva.metis.attest.Cut)
    (wellFormed : CutWellFormed cut) :
    WholeCanonical
      ({ stations := { entries := cut.counters.entries.map fun entry =>
        (entry.1, cutRow entry.2) } } : WholeState) := by
  constructor
  · unfold RowsOrdered
    rw [List.map_map]
    change (cut.counters.entries.map fun entry => entry.1.val).Pairwise
      (fun left right => left < right)
    exact wellFormed.2
  · intro entry member
    rcases List.mem_map.mp member with ⟨source, sourceMember, rfl⟩
    exact ⟨cutRow_canonical source.2,
      cutRow_nonempty source.2 (wellFormed.1 source sourceMember)⟩

private theorem cut_fold_step (entries : List (Std.U32 × State))
    (station : Std.U32) (count : Std.U64) :
    minerva.metis.dot_set.DotSet.from_cut.closure.Insts.CoreOpsFunctionFnMutTupleBTreeMapU32StationDotsGlobalU32U64BTreeMapU32StationDotsGlobal.call_mut
        () (({ entries := entries } :
          alloc.collections.btree.map.BTreeMap Std.U32 State Global),
          station, count) =
      ok (({ entries := insertRow station (cutRow count) entries } :
        alloc.collections.btree.map.BTreeMap Std.U32 State Global), ()) := by
  unfold minerva.metis.dot_set.DotSet.from_cut.closure.Insts.CoreOpsFunctionFnMutTupleBTreeMapU32StationDotsGlobalU32U64BTreeMapU32StationDotsGlobal.call_mut
    alloc.collections.btree.set.BTreeSetTGlobal.new
  change (do
      let (_, result) ←
        alloc.collections.btree.map.BTreeMap.insert
          core.core.clone.CloneGlobal core.cmp.OrdU32
          ({ entries := entries } :
            alloc.collections.btree.map.BTreeMap Std.U32 State Global)
          station (cutRow count)
      ok (result, ())) =
    ok (({ entries := insertRow station (cutRow count) entries } :
      alloc.collections.btree.map.BTreeMap Std.U32 State Global), ())
  rw [insert_u32_eq_insertRow]
  rfl

private theorem fold_observed_body_nil (entries : List (Std.U32 × State)) :
    minerva.metis.version_vector.VersionVector.fold_observed_loop.body
        minerva.metis.dot_set.DotSet.from_cut.closure.Insts.CoreOpsFunctionFnMutTupleBTreeMapU32StationDotsGlobalU32U64BTreeMapU32StationDotsGlobal
        ({ remaining := [] } :
          alloc.collections.btree.map.Iter Std.U32 Std.U64)
        ({ entries := entries } :
          alloc.collections.btree.map.BTreeMap Std.U32 State Global) () =
      ok (done ({ entries := entries } :
        alloc.collections.btree.map.BTreeMap Std.U32 State Global)) := by
  rfl

private theorem fold_observed_body_cons (entries : List (Std.U32 × State))
    (station : Std.U32) (count : Std.U64)
    (rest : List (Std.U32 × Std.U64)) :
    minerva.metis.version_vector.VersionVector.fold_observed_loop.body
        minerva.metis.dot_set.DotSet.from_cut.closure.Insts.CoreOpsFunctionFnMutTupleBTreeMapU32StationDotsGlobalU32U64BTreeMapU32StationDotsGlobal
        ({ remaining := (station, count) :: rest } :
          alloc.collections.btree.map.Iter Std.U32 Std.U64)
        ({ entries := entries } :
          alloc.collections.btree.map.BTreeMap Std.U32 State Global) () =
      ok (cont
        (({ remaining := rest } :
            alloc.collections.btree.map.Iter Std.U32 Std.U64),
          ({ entries := insertRow station (cutRow count) entries } :
            alloc.collections.btree.map.BTreeMap Std.U32 State Global),
          ())) := by
  unfold minerva.metis.version_vector.VersionVector.fold_observed_loop.body
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next
  change (do
      let (next, closure) ←
        minerva.metis.dot_set.DotSet.from_cut.closure.Insts.CoreOpsFunctionFnMutTupleBTreeMapU32StationDotsGlobalU32U64BTreeMapU32StationDotsGlobal.call_mut
          () (({ entries := entries } :
            alloc.collections.btree.map.BTreeMap Std.U32 State Global),
            station, count)
      ok (cont
        (({ remaining := rest } :
            alloc.collections.btree.map.Iter Std.U32 Std.U64),
          next, closure))) =
    ok (cont
      (({ remaining := rest } :
          alloc.collections.btree.map.Iter Std.U32 Std.U64),
        ({ entries := insertRow station (cutRow count) entries } :
          alloc.collections.btree.map.BTreeMap Std.U32 State Global),
        ()))
  rw [cut_fold_step]
  rfl

private theorem fold_observed_embed
    (iter : alloc.collections.btree.map.Iter Std.U32 Std.U64)
    (map : alloc.collections.btree.map.BTreeMap Std.U32 State Global) :
    minerva.metis.version_vector.VersionVector.fold_observed_loop
        minerva.metis.dot_set.DotSet.from_cut.closure.Insts.CoreOpsFunctionFnMutTupleBTreeMapU32StationDotsGlobalU32U64BTreeMapU32StationDotsGlobal
        iter map ()
      ⦃ result => result.entries = embedCutFold map.entries iter.remaining ⦄ := by
  unfold minerva.metis.version_vector.VersionVector.fold_observed_loop
  let target := embedCutFold map.entries iter.remaining
  apply loop.spec_decr_nat
    (measure := fun state => state.1.remaining.length)
    (inv := fun state =>
      embedCutFold state.2.1.entries state.1.remaining = target)
    (post := fun result => result.entries = target)
    (body := fun state =>
      minerva.metis.version_vector.VersionVector.fold_observed_loop.body
        minerva.metis.dot_set.DotSet.from_cut.closure.Insts.CoreOpsFunctionFnMutTupleBTreeMapU32StationDotsGlobalU32U64BTreeMapU32StationDotsGlobal
        state.1 state.2.1 state.2.2)
    (x := (iter, map, ()))
  · intro state invariant
    rcases state with ⟨nextIter, nextMap, closureState⟩
    cases closureState
    rcases nextIter with ⟨schedule⟩
    rcases nextMap with ⟨entries⟩
    cases schedule with
    | nil =>
        rw [fold_observed_body_nil]
        simpa [embedCutFold] using invariant
    | cons entry rest =>
        rcases entry with ⟨station, count⟩
        rw [fold_observed_body_cons]
        simpa [embedCutFold, cutRow] using invariant
  · rfl

private theorem dot_set_from_witnessed_fold
    (cut : minerva.metis.attest.Cut) :
    minerva.metis.dot_set.dot_set_from_witnessed_extraction_root cut
      ⦃ result => result.1 = cut ∧
        result.2.stations.entries =
          embedCutFold [] cut.counters.entries ⦄ := by
  unfold minerva.metis.dot_set.dot_set_from_witnessed_extraction_root
    minerva.metis.dot_set.DotSet.from_witnessed
    minerva.metis.attest.views.Cut.as_vector
    minerva.metis.dot_set.DotSet.from_cut
    alloc.collections.btree.map.BTreeMapKVGlobal.new
    minerva.metis.version_vector.VersionVector.fold_observed
    SharedABTreeMap.Insts.CoreIterTraitsCollectIntoIteratorPairSharedAKSharedAVIter.into_iter
  step with fold_observed_embed
  assumption

/-- `from_witnessed` retains its `Cut` capability and constructs exactly the
    canonical, gap-free station prefixes denoted by that cut. -/
theorem dot_set_from_witnessed_spec
    (cut : minerva.metis.attest.Cut) (wellFormed : CutWellFormed cut) :
    minerva.metis.dot_set.dot_set_from_witnessed_extraction_root cut
      ⦃ result => result.1 = cut ∧
        WholeCanonical result.2 ∧
        EmbedsCut cut result.2 ∧
        denoteWhole result.2 = CutSupport cut ⦄ := by
  step with dot_set_from_witnessed_fold
  have entriesEq := result_post2.trans
    (embedCutFold_eq_map cut.counters.entries wellFormed.2)
  refine ⟨result_post1, ?_, ?_, ?_⟩
  · unfold WholeCanonical
    rw [entriesEq]
    simpa [WholeCanonical] using mappedCut_canonical cut wellFormed
  · simpa [EmbedsCut, cutRow] using entriesEq
  · simpa [denoteWhole, CutSupport, cutRow] using congrArg denoteRows entriesEq

/-! The generated contact and its refinement theorem have explicit footprints. -/

/-- info: 'Station.clear_eq_empty' does not depend on any axioms -/
#guard_msgs in #print axioms Station.clear_eq_empty

/-- info: 'Station.counter_mem_denote' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Station.counter_mem_denote

/-- info: 'Station.dot_set_new_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Station.dot_set_new_spec

/-- info: 'Station.dot_set_default_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Station.dot_set_default_spec

/-- info: 'Station.dot_set_clone_exact' depends on axioms: [propext] -/
#guard_msgs in #print axioms Station.dot_set_clone_exact

/-- info: 'Station.lookupRow_eq_some_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms Station.lookupRow_eq_some_mem

/-- info: 'Station.lookupRow_eq_some_of_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Station.lookupRow_eq_some_of_mem

/-- info: 'Station.get_u32_eq_lookupRow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Station.get_u32_eq_lookupRow

/-- info: 'Station.insert_u32_eq_insertRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.insert_u32_eq_insertRow

/-- info: 'Station.mem_taggedRow_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Station.mem_taggedRow_iff

/-- info: 'Station.denoteRows_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.denoteRows_append

/-- info: 'Station.denoteWhole_rows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Station.denoteWhole_rows

/-- info: 'Station.mem_denoteRows_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Station.mem_denoteRows_iff

/-- info: 'Station.dot_set_insert_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.dot_set_insert_spec

/-- info: 'Station.dot_set_merge_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.dot_set_merge_spec

/-- info: 'Station.dot_set_from_witnessed_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.dot_set_from_witnessed_spec

/-- info: 'Station.dot_set_intersect_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.dot_set_intersect_spec

/-- info: 'Station.dot_set_remove_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.dot_set_remove_spec

/-- info: 'Station.eraseCounter_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Station.eraseCounter_eq

/-- info: 'Station.remove_eq_eraseCounter' depends on axioms: [propext] -/
#guard_msgs in #print axioms Station.remove_eq_eraseCounter

/-- info: 'Station.contains_eq_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.contains_eq_mem

/-- info: 'Station.insert_eq_insertCounter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.insert_eq_insertCounter

/-- info: 'Station.mem_insertCounter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Station.mem_insertCounter

/-- info: 'Station.ordered_insertCounter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Station.ordered_insertCounter

/-- info: 'Station.exceptionDots_insertCounter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Station.exceptionDots_insertCounter

/-- info: 'Station.split_off_eq_splitCounter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Station.split_off_eq_splitCounter

/-- info: 'Station.extend_range_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.extend_range_spec

/-- info: 'Station.absorb_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.absorb_loop_spec

/-- info: 'Station.absorb_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.absorb_spec

/-- info: 'Station.absorb_refines_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.absorb_refines_row

/-- info: 'Station.merge_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.merge_spec

/-- info: 'Station.intersect_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.intersect_spec

/-- info: 'Station.insert_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.insert_spec

/-- info: 'Station.insert_refines_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.insert_refines_row

/-- info: 'Station.insert_run_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.insert_run_spec

/-- info: 'Station.insert_run_refines_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.insert_run_refines_row

/-- info: 'Station.remove_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.remove_spec

/-- info: 'Station.remove_refines_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.remove_refines_row

/-- info: 'Station.remove_accounting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.remove_accounting

end Station

/-- info: 'Station.absorb_body_normal_cases' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Station.absorb_body_normal_cases
