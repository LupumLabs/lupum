import DotFun.CausalMerge.Funs
import Minerva.Verification.DotFunCausalMergeEntries
import Minerva.Verification.DotFunCausalMergePrimitives
import Mathlib.Data.Prod.Lex

/- Exact correspondence for the captured production methods. Native collection,
loan/drop/allocation effects, the admitted trait-linkage repair, translation and
source-to-binary preservation remain independent boundaries. -/

open Aeneas Aeneas.Std Result ControlFlow
open minerva
open Minerva.Verification.DotFunCausalMergeEntries
open metis.dot_fun.store.ExcludedTraitImpl_0

set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

noncomputable section

namespace Minerva.Verification.DotFunCausalMerge

local notation "readEntry" => Minerva.Verification.DotFunCausalMergeEntries.read

abbrev Dot := metis.dot.Dot
abbrev Store (V : Type) := metis.dot_fun.DotFun V
abbrev Map (V : Type) := alloc.collections.btree.map.BTreeMap Dot V Global
abbrev Iter (V : Type) := alloc.collections.btree.map.Iter Dot V

/-- The actual native BTreeMap key order: station, then nonzero counter. -/
def key (dot : Dot) : Nat ×ₗ Nat := toLex (dot.station.val, dot.counter.val.val)

theorem key_injective : Function.Injective key := by
  intro left right same
  rcases left with ⟨ls, lc⟩
  rcases right with ⟨rs, rc⟩
  have pairs : (ls.val, lc.val.val) = (rs.val, rc.val.val) := toLex.injective same
  have stations : ls = rs := UScalar.eq_of_val_eq (congrArg Prod.fst pairs)
  have counters : lc = rc := by
    apply Subtype.ext
    exact UScalar.eq_of_val_eq (congrArg Prod.snd pairs)
  cases stations
  cases counters
  rfl

abbrev dotOrder : LinearOrder Dot := LinearOrder.lift' key key_injective
local instance : LinearOrder Dot := dotOrder

/-- Strict native key order rules out duplicate keys, independently of payloads.
No same-dot payload-agreement/honest-basis premise is imposed. -/
def Canonical {V : Type} (store : Store V) : Prop := Ordered store.entries.entries

theorem source_cmp (left right : Dot) :
    metis.dot.Dot.Insts.CoreCmpOrd.cmp left right = ok (compare left right) := by
  unfold metis.dot.Dot.Insts.CoreCmpOrd.cmp
  simp only [core.cmp.impls.OrdU32.cmp, lift]
  change (do
    let ordering ← ok (compare left.station.val right.station.val)
    match ordering with
    | Ordering.lt => ok Ordering.lt
    | Ordering.eq => ok (if left.counter.val.val < right.counter.val.val then Ordering.lt
        else if left.counter.val.val = right.counter.val.val then Ordering.eq else Ordering.gt)
    | Ordering.gt => ok Ordering.gt) = ok (compare (key left) (key right))
  rcases lt_trichotomy left.station.val right.station.val with before | same | after
  · simp [Nat.compare_eq_lt.mpr before, dotOrder, key, Prod.Lex.compare_def,
      compareLex, compareOn, Nat.compare_eq_lt.mpr before]
  · rcases lt_trichotomy left.counter.val.val right.counter.val.val with less | equal | greater
    · simp [Nat.compare_eq_eq.mpr same, less, dotOrder, key, Prod.Lex.compare_def,
        compareLex, compareOn, Nat.compare_eq_eq.mpr same, Nat.compare_eq_lt.mpr less]
    · simp [Nat.compare_eq_eq.mpr same, equal, dotOrder, key, Prod.Lex.compare_def,
        compareLex, compareOn, Nat.compare_eq_eq.mpr same, Nat.compare_eq_eq.mpr equal]
    · simp [Nat.compare_eq_eq.mpr same, not_lt_of_gt greater, ne_of_gt greater,
        dotOrder, key, Prod.Lex.compare_def, compareLex, compareOn,
        Nat.compare_eq_eq.mpr same, Nat.compare_eq_gt.mpr greater]
  · simp [Nat.compare_eq_gt.mpr after, dotOrder, key, Prod.Lex.compare_def,
      compareLex, compareOn, Nat.compare_eq_gt.mpr after]

theorem lookup_u32_normal {V : Type} (query : Std.U32) (entries : List (Std.U32 × V)) :
    ∃ found, VersionVector.CollectionModel.lookup (core.borrow.Borrow.Blanket Std.U32)
      core.cmp.OrdU32 query entries = ok found := by
  induction entries with
  | nil => exact ⟨none, rfl⟩
  | cons entry rest ih =>
      rcases entry with ⟨held, value⟩
      obtain ⟨found, returned⟩ := ih
      cases comparison : compare query.val held.val <;>
        simp [VersionVector.CollectionModel.lookup, core.borrow.Borrow.Blanket,
          core.borrow.Borrow.Blanket.borrow, core.cmp.OrdU32,
          core.cmp.impls.OrdU32.cmp, comparison, returned]

theorem contains_u64_normal (query : Std.U64) (entries : List Std.U64) :
    ∃ found, Station.CollectionModel.containsBorrowed (core.borrow.Borrow.Blanket Std.U64)
      core.cmp.OrdU64 query entries = ok found := by
  induction entries with
  | nil => exact ⟨false, rfl⟩
  | cons held rest ih =>
      obtain ⟨found, returned⟩ := ih
      cases comparison : compare query.val held.val <;>
        simp [Station.CollectionModel.containsBorrowed, core.borrow.Borrow.Blanket,
          core.borrow.Borrow.Blanket.borrow, core.cmp.OrdU64,
          core.cmp.impls.OrdU64.cmp, comparison, returned]

/-- Totality of the actual generated context readEntry, proved through its concrete
map lookup, scalar comparisons and station membership code; no execution oracle. -/
theorem context_normal (context : metis.dot_set.DotSet) (dot : Dot) :
    ∃ found, metis.dot_set.DotSet.contains context dot = ok found := by
  obtain ⟨found, returned⟩ := lookup_u32_normal dot.station context.stations.entries
  unfold metis.dot_set.DotSet.contains metis.dot.Dot.impl.station
    alloc.collections.btree.map.BTreeMap.get
  simp only [bind_tc_ok, returned]
  cases found with
  | none => exact ⟨false, rfl⟩
  | some row =>
      change ∃ found, metis.dot_set.station.StationDots.contains row dot.counter.val = ok found
      obtain ⟨found, member⟩ := contains_u64_normal dot.counter.val row.above.entries
      by_cases inPrefix : dot.counter.val ≤ row.floor
      · exact ⟨true, by simp only [metis.dot_set.station.StationDots.contains, if_pos inPrefix]⟩
      · refine ⟨found, ?_⟩
        simp only [metis.dot_set.station.StationDots.contains, if_neg inPrefix,
          alloc.collections.btree.set.BTreeSet.contains]
        exact member

def contextRead (context : metis.dot_set.DotSet) (dot : Dot) : Bool :=
  match metis.dot_set.DotSet.contains context dot with
  | ok found => found
  | _ => false

theorem context_read_exact (context : metis.dot_set.DotSet) (dot : Dot) :
    metis.dot_set.DotSet.contains context dot = ok (contextRead context dot) := by
  obtain ⟨found, returned⟩ := context_normal context dot
  simp [contextRead, returned]

theorem contains_dot_exact {V : Type} (query : Dot) (entries : List (Dot × V)) :
    alloc.collections.btree.map.BTreeMap.contains_key core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket Dot) metis.dot.Dot.Insts.CoreCmpOrd
      metis.dot.Dot.Insts.CoreCmpOrd ({ entries } : Map V) query =
      ok (readEntry query entries).isSome := by
  unfold alloc.collections.btree.map.BTreeMap.contains_key
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
      rcases entry with ⟨held, value⟩
      simp only [DotFun.CollectionModel.containsBorrowed,
        core.borrow.Borrow.Blanket, core.borrow.Borrow.Blanket.borrow, bind_tc_ok,
        metis.dot.Dot.Insts.CoreCmpOrd, source_cmp]
      rcases lt_trichotomy query held with before | same | after
      · simp [compare_lt_iff_lt.mpr before, DotFunCausalMergeEntries.read, before]
      · subst held; simp [DotFunCausalMergeEntries.read]
      · simp [compare_gt_iff_gt.mpr after, DotFunCausalMergeEntries.read, not_lt_of_gt after, ne_of_gt after, ih]



theorem contains_map_exact {V : Type} (query : Dot) (map : Map V) :
    alloc.collections.btree.map.BTreeMap.contains_key core.core.clone.CloneGlobal
      (core.borrow.Borrow.Blanket Dot) metis.dot.Dot.Insts.CoreCmpOrd
      metis.dot.Dot.Insts.CoreCmpOrd map query = ok (readEntry query map.entries).isSome := by
  rcases map with ⟨entries⟩
  exact contains_dot_exact query entries

theorem seek_normal {V : Type} (query : Dot) (entries : List (Dot × V)) :
    ∃ before found after,
      VersionVector.CollectionModel.seek metis.dot.Dot.Insts.CoreCmpOrd query entries =
        ok (before, found, after) ∧
      found = readEntry query entries ∧
      ∀ value, before ++ (query, value) :: after = write query value entries := by
  induction entries with
  | nil => exact ⟨[], none, [], rfl, rfl, fun _ => rfl⟩
  | cons entry rest ih =>
      rcases entry with ⟨held, value⟩
      obtain ⟨before, found, after, returned, observed, rebuild⟩ := ih
      rcases lt_trichotomy query held with less | same | greater
      · refine ⟨[], none, (held, value) :: rest, ?_, ?_, ?_⟩
        · simp [VersionVector.CollectionModel.seek, metis.dot.Dot.Insts.CoreCmpOrd,
            source_cmp, compare_lt_iff_lt.mpr less]
        · simp [DotFunCausalMergeEntries.read, less]
        · intro value; simp [write, less]
      · subst held
        refine ⟨[], some value, rest, ?_, ?_, ?_⟩
        · simp [VersionVector.CollectionModel.seek, metis.dot.Dot.Insts.CoreCmpOrd, source_cmp]
        · simp [DotFunCausalMergeEntries.read]
        · intro value; simp [write]
      · refine ⟨(held, value) :: before, found, after, ?_, ?_, ?_⟩
        · simp [VersionVector.CollectionModel.seek, metis.dot.Dot.Insts.CoreCmpOrd,
            source_cmp, compare_gt_iff_gt.mpr greater, returned]
        · simp [DotFunCausalMergeEntries.read, not_lt_of_gt greater, ne_of_gt greater, observed]
        · intro value
          simp [write, not_lt_of_gt greater, ne_of_gt greater, rebuild]

theorem insert_exact {V : Type} (query : Dot) (value : V) (entries : List (Dot × V)) :
    alloc.collections.btree.map.BTreeMap.insert core.core.clone.CloneGlobal
      metis.dot.Dot.Insts.CoreCmpOrd ({ entries } : Map V) query value =
      ok (readEntry query entries, ({ entries := write query value entries } : Map V)) := by
  obtain ⟨before, found, after, returned, observed, rebuild⟩ := seek_normal query entries
  simp [alloc.collections.btree.map.BTreeMap.insert, returned, observed, rebuild]

theorem lazy_entry_exact {V : Type} (clone : core.clone.Clone V)
    (normal : ∀ value, clone.clone value = ok value)
    (query : Dot) (value : V) (entries : List (Dot × V)) :
    (do
      let (cursor, back) ← alloc.collections.btree.map.BTreeMap.entry
        core.core.clone.CloneGlobal metis.dot.Dot.Insts.CoreCmpOrd
        ({ entries } : Map V) query
      let (returned, writeback) ← alloc.collections.btree.map.entry.Entry.or_insert_with
        metis.dot.Dot.Insts.CoreCmpOrd core.core.clone.CloneGlobal
        (causal_merge_from.closure_1.Insts.CoreOpsFunctionFnOnceTupleV clone) cursor value
      ok (back (writeback returned))) =
    ok (if (readEntry query entries).isSome then ({ entries } : Map V)
        else { entries := write query value entries }) := by
  obtain ⟨before, found, after, returned, observed, rebuild⟩ := seek_normal query entries
  cases found with
  | none =>
      simp [alloc.collections.btree.map.BTreeMap.entry, returned,
        alloc.collections.btree.map.entry.Entry.or_insert_with,
        alloc.collections.btree.map.entry.Entry.or_insert,
        causal_merge_from.closure_1.Insts.CoreOpsFunctionFnOnceTupleV,
        causal_merge_from.closure_1.Insts.CoreOpsFunctionFnOnceTupleV.call_once,
        normal, VersionVector.CollectionModel.rebuild, ← observed, rebuild]
  | some held =>
      have same := write_read query held entries observed.symm
      simp [alloc.collections.btree.map.BTreeMap.entry, returned,
        alloc.collections.btree.map.entry.Entry.or_insert_with,
        alloc.collections.btree.map.entry.Entry.or_insert,
        VersionVector.CollectionModel.rebuild, ← observed, rebuild, same]


def keep {V : Type} (other : Store V) (context : metis.dot_set.DotSet) (dot : Dot) : Bool :=
  (readEntry dot other.entries.entries).isSome || !contextRead context dot

theorem survives_exact (T : Type) (both covered : Bool) :
    metis.causal_store.store.DotStore.survives.default T both covered = ok (both || !covered) := by
  cases both <;> cases covered <;> rfl

theorem callback_exact {V : Type} (clone : core.clone.Clone V) (other : Store V)
    (context : metis.dot_set.DotSet) (dot : Dot) (value : V) :
    causal_merge_from.closure.Insts.CoreOpsFunctionFnMut_MutArgs_21.call_mut clone
      (other, context) (dot, value) = ok (keep other context dot, (other, context), value) := by
  simp [causal_merge_from.closure.Insts.CoreOpsFunctionFnMut_MutArgs_21.call_mut,
    contains_map_exact, context_read_exact, survives_exact, keep]
  rfl

theorem retain_entries_exact {V : Type} (clone : core.clone.Clone V) (other : Store V)
    (context : metis.dot_set.DotSet) (entries : List (Dot × V)) :
    DotFun.CausalMerge.CollectionModel.retainEntries
      (causal_merge_from.closure.Insts.CoreOpsFunctionFnMut_MutArgs_21 clone)
      (other, context) entries = ok (entries.filter fun entry => keep other context entry.1) := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
      rcases entry with ⟨dot, value⟩
      change (do
        let (selected, next, updated) ←
          causal_merge_from.closure.Insts.CoreOpsFunctionFnMut_MutArgs_21.call_mut clone
            (other, context) (dot, value)
        let following ← DotFun.CausalMerge.CollectionModel.retainEntries
          (causal_merge_from.closure.Insts.CoreOpsFunctionFnMut_MutArgs_21 clone) next rest
        if selected then ok ((dot, updated) :: following) else ok following) = _
      rw [callback_exact]
      change (do
        let following ← DotFun.CausalMerge.CollectionModel.retainEntries
          (causal_merge_from.closure.Insts.CoreOpsFunctionFnMut_MutArgs_21 clone)
          (other, context) rest
        if keep other context dot then ok ((dot, value) :: following) else ok following) = _
      rw [ih]
      simp only [bind_tc_ok]
      cases selected : keep other context dot <;> simp [selected]

theorem retain_exact {V : Type} (clone : core.clone.Clone V) (store other : Store V)
    (context : metis.dot_set.DotSet) :
    alloc.collections.btree.map.BTreeMap.retain core.core.clone.CloneGlobal
      metis.dot.Dot.Insts.CoreCmpOrd
      (causal_merge_from.closure.Insts.CoreOpsFunctionFnMut_MutArgs_21 clone)
      store.entries (other, context) =
      ok ({ entries := store.entries.entries.filter fun entry => keep other context entry.1 } : Map V) := by
  simp [alloc.collections.btree.map.BTreeMap.retain, retain_entries_exact]

theorem pure_body0_exact {V : Type} (clone : core.clone.Clone V)
    (normal : ∀ value, clone.clone value = ok value)
    (other : Store V) (context : metis.dot_set.DotSet)
    (dot : Dot) (value : V) (rest entries : List (Dot × V)) :
    causal_merge_loop0.body clone other context ({ remaining := (dot, value) :: rest } : Iter V)
      ({ entries } : Map V) =
      ok (cont (({ remaining := rest } : Iter V),
        (if keep other context dot then ({ entries := write dot value entries } : Map V)
          else { entries }))) := by
  cases held : (readEntry dot other.entries.entries).isSome <;>
    cases seen : contextRead context dot <;>
    simp [causal_merge_loop0.body,
      alloc.collections.btree.map.ExcludedTraitImpl_11.next,
      alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next,
      contains_map_exact, context_read_exact, survives_exact, normal,
      insert_exact, keep, held, seen]

theorem pure_body1_exact {V : Type} (clone : core.clone.Clone V)
    (normal : ∀ value, clone.clone value = ok value)
    (original : Map V) (context : metis.dot_set.DotSet)
    (dot : Dot) (value : V) (rest entries : List (Dot × V)) :
    causal_merge_loop1.body clone original context ({ remaining := (dot, value) :: rest } : Iter V)
      ({ entries } : Map V) =
      ok (cont (({ remaining := rest } : Iter V),
        (if (readEntry dot original.entries).isSome || contextRead context dot
          then ({ entries } : Map V) else { entries := write dot value entries }))) := by
  cases held : (readEntry dot original.entries).isSome <;>
    cases seen : contextRead context dot <;>
    simp [causal_merge_loop1.body,
      alloc.collections.btree.map.ExcludedTraitImpl_11.next,
      alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next,
      contains_map_exact, context_read_exact, survives_exact, normal,
      insert_exact, held, seen]

theorem inplace_body_exact {V : Type} (clone : core.clone.Clone V)
    (normal : ∀ value, clone.clone value = ok value)
    (context : metis.dot_set.DotSet)
    (dot : Dot) (value : V) (rest entries : List (Dot × V)) :
    causal_merge_from_loop.body clone context ({ remaining := (dot, value) :: rest } : Iter V)
      ({ entries } : Map V) =
      ok (cont (({ remaining := rest } : Iter V),
        (if (readEntry dot entries).isSome || contextRead context dot
          then ({ entries } : Map V) else { entries := write dot value entries }))) := by
  unfold causal_merge_from_loop.body
  simp only [alloc.collections.btree.map.ExcludedTraitImpl_11.next,
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next,
    bind_tc_ok, context_read_exact, survives_exact]
  simp only [bind_tc_ok, Bool.false_or]
  cases seen : contextRead context dot with
  | true => simp [seen]
  | false =>
      obtain ⟨before, found, after, returned, observed, rebuild⟩ := seek_normal dot entries
      cases found with
      | none =>
          simp [seen, alloc.collections.btree.map.BTreeMap.entry, returned,
            alloc.collections.btree.map.entry.Entry.or_insert_with,
            alloc.collections.btree.map.entry.Entry.or_insert,
            causal_merge_from.closure_1.Insts.CoreOpsFunctionFnOnceTupleV,
            causal_merge_from.closure_1.Insts.CoreOpsFunctionFnOnceTupleV.call_once,
            normal, VersionVector.CollectionModel.rebuild, ← observed, rebuild]
      | some held =>
          have same := write_read dot held entries observed.symm
          simp [seen, alloc.collections.btree.map.BTreeMap.entry, returned,
            alloc.collections.btree.map.entry.Entry.or_insert_with,
            alloc.collections.btree.map.entry.Entry.or_insert,
            VersionVector.CollectionModel.rebuild, ← observed, rebuild, same]

/-- The first captured pure loop visits the original ordered left map and
reconstructs exactly the retained ordered rows. -/
theorem pure_loop0_exact {V : Type} (clone : core.clone.Clone V)
    (normal : ∀ value, clone.clone value = ok value)
    (other : Store V) (context : metis.dot_set.DotSet)
    (remaining entries : List (Dot × V)) (ordered : Ordered remaining)
    (before : ∀ old ∈ entries, ∀ pending ∈ remaining, old.1 < pending.1) :
    causal_merge_loop0 clone ({ remaining } : Iter V) other context ({ entries } : Map V) =
      ok (other, ({ entries := entries ++ remaining.filter fun row => keep other context row.1 } : Map V)) := by
  induction remaining generalizing entries with
  | nil =>
      unfold causal_merge_loop0
      rw [loop]
      simp [causal_merge_loop0.body, alloc.collections.btree.map.ExcludedTraitImpl_11.next,
        alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next]
  | cons row rest ih =>
      rcases row with ⟨dot, value⟩
      rcases List.pairwise_cons.mp ordered with ⟨headBefore, tailOrdered⟩
      have tailBefore : ∀ old ∈ entries, ∀ pending ∈ rest, old.1 < pending.1 :=
        fun old held pending member => before old held pending (List.mem_cons_of_mem _ member)
      have appendedBefore : ∀ old ∈ entries ++ [(dot, value)], ∀ pending ∈ rest,
          old.1 < pending.1 := by
        intro old held pending member
        rcases List.mem_append.mp held with original | added
        · exact tailBefore old original pending member
        · have same : old = (dot, value) := by simpa using added
          subst old
          exact headBefore pending member
      have inserted := write_above dot value entries
        (fun old held => before old held (dot, value) List.mem_cons_self)
      unfold causal_merge_loop0
      rw [loop]
      dsimp only
      rw [pure_body0_exact clone normal]
      simp only [bind_tc_ok]
      cases selected : keep other context dot with
      | false =>
          simp only [selected, Bool.false_eq_true, ite_false]
          simpa [selected, causal_merge_loop0] using ih entries tailOrdered tailBefore
      | true =>
          simp only [selected, ite_true, inserted]
          simpa [selected, List.append_assoc, causal_merge_loop0] using
            ih (entries ++ [(dot, value)]) tailOrdered appendedBefore

/-- During the incoming loop, every unvisited key has its original lookup
unless the original receiver context already suppresses that key. -/
def Frontier {V : Type} (original entries : List (Dot × V))
    (context : metis.dot_set.DotSet) (remaining : List (Dot × V)) : Prop :=
  ∀ row ∈ remaining, contextRead context row.1 = false →
    readEntry row.1 entries = readEntry row.1 original

theorem frontier_tail {V : Type} {original entries rest : List (Dot × V)}
    {context : metis.dot_set.DotSet} {row : Dot × V}
    (frontier : Frontier original entries context (row :: rest)) :
    Frontier original entries context rest :=
  fun pending member seen => frontier pending (List.mem_cons_of_mem _ member) seen

theorem frontier_write {V : Type} {original entries rest : List (Dot × V)}
    {context : metis.dot_set.DotSet} {dot : Dot} {value : V}
    (ordered : Ordered ((dot, value) :: rest))
    (frontier : Frontier original entries context ((dot, value) :: rest)) :
    Frontier original (write dot value entries) context rest := by
  intro pending member seen
  have above := (List.pairwise_cons.mp ordered).1 pending member
  rw [read_write, if_neg (ne_of_gt above)]
  exact frontier pending (List.mem_cons_of_mem _ member) seen

/-- Both actual incoming loops have identical Results on the remaining
ordered schedule, including exact payloads and the original left bias. -/
theorem incoming_loops_eq {V : Type} (clone : core.clone.Clone V)
    (normal : ∀ value, clone.clone value = ok value)
    (original entries remaining : List (Dot × V)) (context : metis.dot_set.DotSet)
    (ordered : Ordered remaining) (frontier : Frontier original entries context remaining) :
    causal_merge_from_loop clone ({ remaining } : Iter V) ({ entries } : Map V) context =
      causal_merge_loop1 clone ({ remaining } : Iter V) ({ entries := original } : Map V)
        context ({ entries } : Map V) := by
  induction remaining generalizing entries with
  | nil =>
      unfold causal_merge_from_loop causal_merge_loop1
      rw [loop, loop]
      simp [causal_merge_from_loop.body, causal_merge_loop1.body,
        alloc.collections.btree.map.ExcludedTraitImpl_11.next,
        alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next]
  | cons row rest ih =>
      rcases row with ⟨dot, value⟩
      have tailOrdered := (List.pairwise_cons.mp ordered).2
      have tailFrontier := frontier_tail frontier
      have writtenFrontier := frontier_write ordered frontier
      unfold causal_merge_from_loop causal_merge_loop1
      rw [loop, loop]
      dsimp only
      rw [inplace_body_exact clone normal, pure_body1_exact clone normal]
      simp only [bind_tc_ok]
      cases seen : contextRead context dot with
      | true =>
          simp only [seen, Bool.or_true, ite_true]
          exact ih entries tailOrdered tailFrontier
      | false =>
          have observed := frontier (dot, value) List.mem_cons_self seen
          simp only [seen, observed, Bool.or_false]
          cases held : (readEntry dot original).isSome with
          | true =>
              simp only [held, ite_true]
              exact ih entries tailOrdered tailFrontier
          | false =>
              simp only [held, Bool.false_eq_true, ite_false]
              exact ih (write dot value entries) tailOrdered writtenFrontier

/-- The actual pure incoming loop returns normally and preserves the native
strict-key invariant for any canonical accumulator. -/
theorem pure_loop1_normal {V : Type} (clone : core.clone.Clone V)
    (normal : ∀ value, clone.clone value = ok value)
    (original : Map V) (context : metis.dot_set.DotSet)
    (remaining entries : List (Dot × V)) (ordered : Ordered entries) :
    ∃ output : Map V,
      causal_merge_loop1 clone ({ remaining } : Iter V) original context ({ entries } : Map V) = ok output ∧
      Ordered output.entries := by
  induction remaining generalizing entries with
  | nil =>
      refine ⟨{ entries }, ?_, ordered⟩
      unfold causal_merge_loop1
      rw [loop]
      simp [causal_merge_loop1.body, alloc.collections.btree.map.ExcludedTraitImpl_11.next,
        alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next]
  | cons row rest ih =>
      rcases row with ⟨dot, value⟩
      unfold causal_merge_loop1
      rw [loop]
      dsimp only
      rw [pure_body1_exact clone normal]
      simp only [bind_tc_ok]
      cases selected : (readEntry dot original.entries).isSome || contextRead context dot with
      | true =>
          simp only [selected, ite_true]
          exact ih entries ordered
      | false =>
          simp only [selected, Bool.false_eq_true, ite_false]
          exact ih (write dot value entries) (ordered_write dot value ordered)

/-- Shared incoming dots survived retention because the original other map
contains them; this establishes the incoming loop invariant from representation. -/
theorem retained_frontier {V : Type} (left right : Store V)
    (left_context right_context : metis.dot_set.DotSet)
    (leftCanonical : Canonical left) (rightCanonical : Canonical right) :
    Frontier left.entries.entries
      (left.entries.entries.filter fun row => keep right right_context row.1)
      left_context right.entries.entries := by
  intro row member _
  have present := mem_read rightCanonical member
  have selected : keep right right_context row.1 = true := by
    simp [keep, present]
  rw [read_filter (keep right right_context) leftCanonical, if_pos selected]

/-- Literal equality of the two captured generic production-method Results.
The Clone premise is essential: the pure method clones retained values while
in-place retention deliberately avoids those caller-defined effects. -/
theorem merge_from_eq_pure {V : Type} (clone : core.clone.Clone V)
    (normal : ∀ value, clone.clone value = ok value)
    (left right : Store V) (left_context right_context : metis.dot_set.DotSet)
    (leftCanonical : Canonical left) (rightCanonical : Canonical right) :
    causal_merge_from clone left left_context right right_context =
      causal_merge clone left left_context right right_context := by
  have first := pure_loop0_exact clone normal right right_context left.entries.entries []
    leftCanonical (by simp)
  simp only [List.nil_append] at first
  unfold causal_merge_from causal_merge
  rw [retain_exact]
  simp only [alloc.collections.btree.map.BTreeMapKVGlobal.new,
    alloc.collections.btree.map.ExcludedTraitImpl_9.into_iter,
    SharedABTreeMap.Insts.CoreIterTraitsCollectIntoIteratorPairSharedAKSharedAVIter.into_iter,
    bind_tc_ok]
  rw [first]
  simp only [bind_tc_ok]
  rw [incoming_loops_eq clone normal left.entries.entries
    (left.entries.entries.filter fun row => keep right right_context row.1)
    right.entries.entries left_context rightCanonical
    (retained_frontier left right left_context right_context leftCanonical rightCanonical)]
  rfl

/-- The captured pure method returns a canonical payload map normally. -/
theorem pure_normal {V : Type} (clone : core.clone.Clone V)
    (normal : ∀ value, clone.clone value = ok value)
    (left right : Store V) (left_context right_context : metis.dot_set.DotSet)
    (leftCanonical : Canonical left) :
    ∃ output : Store V,
      causal_merge clone left left_context right right_context = ok output ∧ Canonical output := by
  have first := pure_loop0_exact clone normal right right_context left.entries.entries []
    leftCanonical (by simp)
  simp only [List.nil_append] at first
  obtain ⟨output, returned, ordered⟩ := pure_loop1_normal clone normal left.entries left_context
    right.entries.entries (left.entries.entries.filter fun row => keep right right_context row.1)
    (ordered_filter (keep right right_context) leftCanonical)
  refine ⟨{ entries := output }, ?_, ordered⟩
  unfold causal_merge
  simp only [alloc.collections.btree.map.BTreeMapKVGlobal.new,
    alloc.collections.btree.map.ExcludedTraitImpl_9.into_iter,
    SharedABTreeMap.Insts.CoreIterTraitsCollectIntoIteratorPairSharedAKSharedAVIter.into_iter,
    bind_tc_ok]
  rw [first]
  simp only [bind_tc_ok]
  change (do
    let final ← causal_merge_loop1 clone ({ remaining := right.entries.entries } : Iter V)
      left.entries left_context
      ({ entries := left.entries.entries.filter fun row => keep right right_context row.1 } : Map V)
    ok ({ entries := final } : Store V)) = _
  rw [returned]
  rfl

/-- Equal normal Results and the same complete canonical ordered payload map.
No covered-support or equal-payload premise is required. -/
theorem merge_from_spec {V : Type} (clone : core.clone.Clone V)
    (normal : ∀ value, clone.clone value = ok value)
    (left right : Store V) (left_context right_context : metis.dot_set.DotSet)
    (leftCanonical : Canonical left) (rightCanonical : Canonical right) :
    ∃ output : Store V,
      causal_merge_from clone left left_context right right_context = ok output ∧
      causal_merge clone left left_context right right_context = ok output ∧ Canonical output := by
  obtain ⟨output, returned, ordered⟩ :=
    pure_normal clone normal left right left_context right_context leftCanonical
  exact ⟨output,
    (merge_from_eq_pure clone normal left right left_context right_context leftCanonical rightCanonical).trans returned,
    returned, ordered⟩

theorem clone_u8_normal (value : Std.U8) : core.clone.CloneU8.clone value = ok value := rfl

/-- The proof-local consuming u8 roots call the captured production methods;
u8 discharges the only caller Clone premise. -/
theorem u8_roots_eq (left right : Store Std.U8)
    (left_context right_context : metis.dot_set.DotSet)
    (leftCanonical : Canonical left) (rightCanonical : Canonical right) :
    merge_contact.dot_fun_inplace left left_context right right_context =
      merge_contact.dot_fun_pure left left_context right right_context :=
  merge_from_eq_pure core.clone.CloneU8 clone_u8_normal left right left_context right_context
    leftCanonical rightCanonical

theorem u8_roots_spec (left right : Store Std.U8)
    (left_context right_context : metis.dot_set.DotSet)
    (leftCanonical : Canonical left) (rightCanonical : Canonical right) :
    ∃ output : Store Std.U8,
      merge_contact.dot_fun_inplace left left_context right right_context = ok output ∧
      merge_contact.dot_fun_pure left left_context right right_context = ok output ∧ Canonical output :=
  merge_from_spec core.clone.CloneU8 clone_u8_normal left right left_context right_context
    leftCanonical rightCanonical

private theorem read_below {V : Type} (query : Dot) (entries : List (Dot × V))
    (below : ∀ row ∈ entries, query < row.1) : readEntry query entries = none := by
  cases entries with
  | nil => rfl
  | cons row rest => simp [DotFunCausalMergeEntries.read, below row List.mem_cons_self]

private theorem read_cons_ne {V : Type} (query : Dot) (dot : Dot) (value : V)
    (rest : List (Dot × V)) (ordered : Ordered ((dot, value) :: rest)) (different : query ≠ dot) :
    readEntry query ((dot, value) :: rest) = readEntry query rest := by
  by_cases below : query < dot
  · have restBelow : ∀ row ∈ rest, query < row.1 :=
      fun row member => lt_trans below ((List.pairwise_cons.mp ordered).1 row member)
    simp [DotFunCausalMergeEntries.read, below, read_below query rest restBelow]
  · simp [DotFunCausalMergeEntries.read, below, different]

/-- Complete lookup equation for the actual incoming pure loop. Original left
bindings and context suppression block writes; all other incoming payloads win
over the accumulator. The schedule's strict key order rules out overwrites. -/
theorem pure_loop1_observations {V : Type} (clone : core.clone.Clone V)
    (normal : ∀ value, clone.clone value = ok value)
    (original : Map V) (context : metis.dot_set.DotSet)
    (remaining entries : List (Dot × V)) (schedule : Ordered remaining) (ordered : Ordered entries) :
    ∃ output : Map V,
      causal_merge_loop1 clone ({ remaining } : Iter V) original context ({ entries } : Map V) = ok output ∧
      Ordered output.entries ∧
      ∀ query, readEntry query output.entries =
        if (readEntry query original.entries).isSome || contextRead context query
        then readEntry query entries
        else (readEntry query remaining).or (readEntry query entries) := by
  induction remaining generalizing entries with
  | nil =>
      refine ⟨{ entries }, ?_, ordered, ?_⟩
      · unfold causal_merge_loop1
        rw [loop]
        simp [causal_merge_loop1.body, alloc.collections.btree.map.ExcludedTraitImpl_11.next,
          alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next]
      · intro query
        cases blocked : (readEntry query original.entries).isSome || contextRead context query <;>
          simp [DotFunCausalMergeEntries.read, blocked]
  | cons row rest ih =>
      rcases row with ⟨dot, value⟩
      have tailOrdered := (List.pairwise_cons.mp schedule).2
      have tailMissing : readEntry dot rest = none :=
        read_below dot rest (List.pairwise_cons.mp schedule).1
      cases selected : (readEntry dot original.entries).isSome || contextRead context dot with
      | true =>
          obtain ⟨output, returned, outputOrdered, observed⟩ := ih entries tailOrdered ordered
          refine ⟨output, ?_, outputOrdered, ?_⟩
          · unfold causal_merge_loop1
            rw [loop]
            dsimp only
            rw [pure_body1_exact clone normal]
            simp only [bind_tc_ok, selected, ite_true]
            exact returned
          · intro query
            by_cases same : query = dot
            · subst query
              simpa [selected] using observed dot
            · simpa only [read_cons_ne query dot value rest schedule same] using observed query
      | false =>
          obtain ⟨output, returned, outputOrdered, observed⟩ :=
            ih (write dot value entries) tailOrdered (ordered_write dot value ordered)
          refine ⟨output, ?_, outputOrdered, ?_⟩
          · unfold causal_merge_loop1
            rw [loop]
            dsimp only
            rw [pure_body1_exact clone normal]
            simp only [bind_tc_ok, selected, Bool.false_eq_true, ite_false]
            exact returned
          · intro query
            by_cases same : query = dot
            · subst query
              simpa [selected, tailMissing, read_write, DotFunCausalMergeEntries.read] using observed dot
            · simpa only [read_write, if_neg same, read_cons_ne query dot value rest schedule same] using observed query

/-- Pointwise payload semantics of the captured method. Common dots keep the
left payload even when the two inputs disagree; contexts remove absent dots
and suppress replay. -/
theorem pure_payload_spec {V : Type} (clone : core.clone.Clone V)
    (normal : ∀ value, clone.clone value = ok value)
    (left right : Store V) (left_context right_context : metis.dot_set.DotSet)
    (leftCanonical : Canonical left) (rightCanonical : Canonical right) :
    ∃ output : Store V,
      causal_merge clone left left_context right right_context = ok output ∧ Canonical output ∧
      ∀ query, readEntry query output.entries.entries =
        match readEntry query left.entries.entries with
        | some value => if keep right right_context query then some value else none
        | none => if contextRead left_context query then none else readEntry query right.entries.entries := by
  have first := pure_loop0_exact clone normal right right_context left.entries.entries []
    leftCanonical (by simp)
  simp only [List.nil_append] at first
  obtain ⟨output, returned, outputOrdered, observed⟩ := pure_loop1_observations clone normal
    left.entries left_context right.entries.entries
    (left.entries.entries.filter fun row => keep right right_context row.1)
    rightCanonical (ordered_filter (keep right right_context) leftCanonical)
  refine ⟨{ entries := output }, ?_, outputOrdered, ?_⟩
  · unfold causal_merge
    simp only [alloc.collections.btree.map.BTreeMapKVGlobal.new,
      alloc.collections.btree.map.ExcludedTraitImpl_9.into_iter,
      SharedABTreeMap.Insts.CoreIterTraitsCollectIntoIteratorPairSharedAKSharedAVIter.into_iter,
      bind_tc_ok]
    rw [first]
    simp only [bind_tc_ok]
    change (do
      let final ← causal_merge_loop1 clone ({ remaining := right.entries.entries } : Iter V)
        left.entries left_context
        ({ entries := left.entries.entries.filter fun row => keep right right_context row.1 } : Map V)
      ok ({ entries := final } : Store V)) = _
    rw [returned]
    rfl
  · intro query
    have rowObservation := observed query
    rw [read_filter (keep right right_context) leftCanonical] at rowObservation
    cases held : readEntry query left.entries.entries with
    | none =>
        cases seen : contextRead left_context query <;>
          simpa [held, seen] using rowObservation
    | some value => simpa [held] using rowObservation

theorem merge_payload_spec {V : Type} (clone : core.clone.Clone V)
    (normal : ∀ value, clone.clone value = ok value)
    (left right : Store V) (left_context right_context : metis.dot_set.DotSet)
    (leftCanonical : Canonical left) (rightCanonical : Canonical right) :
    ∃ output : Store V,
      causal_merge_from clone left left_context right right_context = ok output ∧
      causal_merge clone left left_context right right_context = ok output ∧ Canonical output ∧
      ∀ query, readEntry query output.entries.entries =
        match readEntry query left.entries.entries with
        | some value => if keep right right_context query then some value else none
        | none => if contextRead left_context query then none else readEntry query right.entries.entries := by
  obtain ⟨output, returned, ordered, observed⟩ :=
    pure_payload_spec clone normal left right left_context right_context leftCanonical rightCanonical
  exact ⟨output,
    (merge_from_eq_pure clone normal left right left_context right_context leftCanonical rightCanonical).trans returned,
    returned, ordered, observed⟩

/-- Source-derived one-iteration equation used by the closed examples. -/
theorem pure_loop1_step {V : Type} (clone : core.clone.Clone V)
    (normal : ∀ value, clone.clone value = ok value)
    (original : Map V) (context : metis.dot_set.DotSet)
    (dot : Dot) (value : V) (rest entries : List (Dot × V)) :
    causal_merge_loop1 clone ({ remaining := (dot, value) :: rest } : Iter V)
      original context ({ entries } : Map V) =
    causal_merge_loop1 clone ({ remaining := rest } : Iter V) original context
      (if (readEntry dot original.entries).isSome || contextRead context dot
        then ({ entries } : Map V) else { entries := write dot value entries }) := by
  unfold causal_merge_loop1
  rw [loop]
  dsimp only
  rw [pure_body1_exact clone normal]

theorem pure_loop1_done {V : Type} (clone : core.clone.Clone V)
    (original : Map V) (context : metis.dot_set.DotSet) (entries : Map V) :
    causal_merge_loop1 clone ({ remaining := [] } : Iter V) original context entries = ok entries := by
  unfold causal_merge_loop1
  rw [loop]
  simp [causal_merge_loop1.body, alloc.collections.btree.map.ExcludedTraitImpl_11.next,
    alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next]

/-- A compact executable equation for the captured pure root, obtained from
its first loop rather than a handwritten merge function. -/
theorem pure_retain_then_incoming {V : Type} (clone : core.clone.Clone V)
    (normal : ∀ value, clone.clone value = ok value)
    (left right : Store V) (left_context right_context : metis.dot_set.DotSet)
    (leftCanonical : Canonical left) :
    causal_merge clone left left_context right right_context =
      (do
        let output ← causal_merge_loop1 clone ({ remaining := right.entries.entries } : Iter V)
          left.entries left_context
          ({ entries := left.entries.entries.filter fun row => keep right right_context row.1 } : Map V)
        ok ({ entries := output } : Store V)) := by
  have first := pure_loop0_exact clone normal right right_context left.entries.entries []
    leftCanonical (by simp)
  simp only [List.nil_append] at first
  unfold causal_merge
  simp only [alloc.collections.btree.map.BTreeMapKVGlobal.new,
    alloc.collections.btree.map.ExcludedTraitImpl_9.into_iter,
    SharedABTreeMap.Insts.CoreIterTraitsCollectIntoIteratorPairSharedAKSharedAVIter.into_iter,
    bind_tc_ok]
  rw [first]
  rfl

theorem dot_lt_iff (left right : Dot) : left < right ↔
    left.station.val < right.station.val ∨
      left.station.val = right.station.val ∧ left.counter.val.val < right.counter.val.val := by
  change key left < key right ↔ _
  exact Prod.Lex.toLex_lt_toLex

end Minerva.Verification.DotFunCausalMerge

/-- info: 'Minerva.Verification.DotFunCausalMerge.key_injective' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMerge.key_injective
/-- info: 'Minerva.Verification.DotFunCausalMerge.source_cmp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMerge.source_cmp
/-- info: 'Minerva.Verification.DotFunCausalMerge.lookup_u32_normal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMerge.lookup_u32_normal
/-- info: 'Minerva.Verification.DotFunCausalMerge.contains_u64_normal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMerge.contains_u64_normal
/-- info: 'Minerva.Verification.DotFunCausalMerge.context_normal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMerge.context_normal
/-- info: 'Minerva.Verification.DotFunCausalMerge.context_read_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMerge.context_read_exact
/-- info: 'Minerva.Verification.DotFunCausalMerge.contains_dot_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMerge.contains_dot_exact
/-- info: 'Minerva.Verification.DotFunCausalMerge.contains_map_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMerge.contains_map_exact
/-- info: 'Minerva.Verification.DotFunCausalMerge.seek_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMerge.seek_normal
/-- info: 'Minerva.Verification.DotFunCausalMerge.insert_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMerge.insert_exact
/-- info: 'Minerva.Verification.DotFunCausalMerge.lazy_entry_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMerge.lazy_entry_exact
/-- info: 'Minerva.Verification.DotFunCausalMerge.survives_exact' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMerge.survives_exact
/-- info: 'Minerva.Verification.DotFunCausalMerge.callback_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMerge.callback_exact
/-- info: 'Minerva.Verification.DotFunCausalMerge.retain_entries_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMerge.retain_entries_exact
/-- info: 'Minerva.Verification.DotFunCausalMerge.retain_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMerge.retain_exact
/-- info: 'Minerva.Verification.DotFunCausalMerge.pure_body0_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMerge.pure_body0_exact
/-- info: 'Minerva.Verification.DotFunCausalMerge.pure_body1_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMerge.pure_body1_exact
/-- info: 'Minerva.Verification.DotFunCausalMerge.inplace_body_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMerge.inplace_body_exact
/-- info: 'Minerva.Verification.DotFunCausalMerge.pure_loop0_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMerge.pure_loop0_exact
/-- info: 'Minerva.Verification.DotFunCausalMerge.frontier_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMerge.frontier_tail
/-- info: 'Minerva.Verification.DotFunCausalMerge.frontier_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMerge.frontier_write
/-- info: 'Minerva.Verification.DotFunCausalMerge.incoming_loops_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMerge.incoming_loops_eq
/-- info: 'Minerva.Verification.DotFunCausalMerge.pure_loop1_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMerge.pure_loop1_normal
/-- info: 'Minerva.Verification.DotFunCausalMerge.retained_frontier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMerge.retained_frontier
/-- info: 'Minerva.Verification.DotFunCausalMerge.merge_from_eq_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMerge.merge_from_eq_pure
/-- info: 'Minerva.Verification.DotFunCausalMerge.pure_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMerge.pure_normal
/-- info: 'Minerva.Verification.DotFunCausalMerge.merge_from_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMerge.merge_from_spec
/-- info: 'Minerva.Verification.DotFunCausalMerge.clone_u8_normal' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMerge.clone_u8_normal
/-- info: 'Minerva.Verification.DotFunCausalMerge.u8_roots_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMerge.u8_roots_eq
/-- info: 'Minerva.Verification.DotFunCausalMerge.u8_roots_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMerge.u8_roots_spec
/-- info: 'Minerva.Verification.DotFunCausalMerge.pure_loop1_observations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMerge.pure_loop1_observations
/-- info: 'Minerva.Verification.DotFunCausalMerge.pure_payload_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMerge.pure_payload_spec
/-- info: 'Minerva.Verification.DotFunCausalMerge.merge_payload_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMerge.merge_payload_spec
/-- info: 'Minerva.Verification.DotFunCausalMerge.pure_loop1_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMerge.pure_loop1_step
/-- info: 'Minerva.Verification.DotFunCausalMerge.pure_loop1_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMerge.pure_loop1_done
/-- info: 'Minerva.Verification.DotFunCausalMerge.pure_retain_then_incoming' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMerge.pure_retain_then_incoming
/-- info: 'Minerva.Verification.DotFunCausalMerge.dot_lt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotFunCausalMerge.dot_lt_iff
