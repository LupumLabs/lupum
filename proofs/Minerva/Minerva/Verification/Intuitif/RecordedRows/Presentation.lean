import Minerva.Verification.Intuitif.RecordedRows.Runtime
import Intuit.Frontier.Query
import Intuit.Completion

/-!
The actual snapshot retains source prefixes, disabled slots and duplicate targets.
Structural projection is separate from the checked canonical reachability binding.
-/

namespace Minerva.Verification.Intuitif.RecordedRows.Presentation

open Aeneas Aeneas.Std Result ControlFlow WP intuitif_capture recorded_rows recorded_rows_runtime
open Runtime

private theorem array_index {α : Type} {n : Std.Usize} (array : Array α n)
    (index : Std.Usize) (fallback : α) (inside : index.val < n.val) :
    Array.index_usize array index = ok (array.val.getD index.val fallback) := by
  obtain ⟨entry, run, content⟩ := spec_imp_exists
    (Array.index_usize_spec array index (by simpa using inside))
  rw [run, content]
  rw [List.getD, List.getElem?_eq_getElem (by simpa using inside)]
  rfl

private theorem array_update {α : Type} {n : Std.Usize} (array : Array α n)
    (index : Std.Usize) (entry : α) (inside : index.val < n.val) :
    Array.update array index entry = ok (array.set index entry) := by
  obtain ⟨updated, run, content⟩ := spec_imp_exists
    (Array.update_spec array index entry (by simpa using inside))
  simpa only [content] using run

private theorem array_set_value {α : Type} {n : Std.Usize} (array : Array α n)
    (index : Std.Usize) (entry fallback : α) (inside : index.val < n.val) (queried : Nat) :
    (array.set index entry).val.getD queried fallback =
      if index.val = queried then entry else array.val.getD queried fallback := by
  have bound : index.val < array.val.length := by simpa using inside
  simp only [Array.set_val_eq, List.getD, List.getElem?_set, bound, ite_true]
  split <;> simp_all

private theorem repeat_value {α : Type} (size : Std.Usize) (entry : α) (index : Nat) :
    (Array.repeat size entry).val.getD index entry = entry := by
  simp only [Array.repeat, List.getD]
  exact List.getElem?_getD_replicate_default_eq _ _ _

private theorem relax_row_total (owner : Owner) (valid : OwnerValid owner)
    (reachable : Array Bool 3#usize) (world : Std.Usize) (inside : world.val < 3) :
    ∃ result, recorded_rows.relax_row owner reachable world = ok result := by
  simp only [recorded_rows.relax_row, Owner.impl.source, Source.impl.slots, Owner.impl.record,
    Record.impl.cursors, bind_tc_ok, array_index reachable world false inside]
  cases entry : reachable.val.getD world.val false
  · exact ⟨reachable, rfl⟩
  · have bounded := valid.2 world.val inside
    have row := valid.1 world.val inside
    have cursorBound : cursor owner.«record» world.val ≤ 2 := bounded.1.trans row.1
    have total : ∃ result, recorded_rows.relax_row_loop reachable world owner.source.slots
        owner.«record».cursors 0#usize = ok result ∧ True := by
      unfold recorded_rows.relax_row_loop
      apply spec_imp_exists
      apply loop.spec_decr_nat
        (inv := fun state : Array Bool 3#usize × Std.Usize => state.2.val ≤ cursor owner.«record» world.val)
        (measure := fun state => cursor owner.«record» world.val - state.2.val)
      · intro ⟨reached, index⟩ upper
        simp only [recorded_rows.relax_row_loop.body,
          array_index owner.«record».cursors world 0#usize inside, bind_tc_ok]
        by_cases active : index.val < cursor owner.«record» world.val
        · have test : index < owner.«record».cursors.val.getD world.val 0#usize := active
          simp only [test, ite_true, SLOTS_PER_ROW]
          obtain ⟨base, multiply, baseValue⟩ := spec_imp_exists
            (Usize.mul_spec (x := world) (y := 2#usize) (by scalar_tac))
          have baseEq : base.val = 2 * world.val := by simpa [Nat.mul_comm] using baseValue
          rw [multiply]
          simp only [bind_tc_ok]
          obtain ⟨position, add, positionValue⟩ := spec_imp_exists
            (Usize.add_spec (x := base) (y := index) (by scalar_tac))
          have positionEq : position.val = 2 * world.val + index.val := by simpa [baseEq] using positionValue
          rw [add]
          simp only [bind_tc_ok, array_index owner.source.slots position none (by scalar_tac), positionEq]
          have validSlot := row.2 index.val (by omega)
          have advance : ∃ next, index + 1#usize = ok next ∧ next.val = index.val + 1 := by
            obtain ⟨next, run, value⟩ := spec_imp_exists
              (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
            exact ⟨next, run, by simpa using value⟩
          cases found : owner.source.slots.val.getD (2 * world.val + index.val) none with
          | none =>
            obtain ⟨next, run, value⟩ := advance
            simp only [recorded_rows.relax_entry, bind_tc_ok, run, spec_ok]
            exact ⟨by omega, by omega⟩
          | some target =>
            have targetInside := (validSlot target found).1
            rw [recorded_rows.relax_entry, array_update reached target true targetInside]
            obtain ⟨next, run, value⟩ := advance
            simp only [bind_tc_ok, run, spec_ok]
            exact ⟨by omega, by omega⟩
        · have test : ¬index < owner.«record».cursors.val.getD world.val 0#usize := active
          simp only [test, ite_false, spec_ok]
      · simp [cursor]
    exact ⟨total.choose, total.choose_spec.1⟩

private theorem relax_total (owner : Owner) (valid : OwnerValid owner)
    (reachable : Array Bool 3#usize) : ∃ result, recorded_rows.relax owner reachable = ok result := by
  have total : ∃ result, recorded_rows.relax owner reachable = ok result ∧ True := by
    unfold recorded_rows.relax recorded_rows.relax_loop
    apply spec_imp_exists
    apply loop.spec_decr_nat
      (inv := fun state : Array Bool 3#usize × Std.Usize => state.2.val ≤ 3)
      (measure := fun state => 3 - state.2.val)
    · intro ⟨reached, world⟩ upper
      simp only [recorded_rows.relax_loop.body, WORLDS]
      by_cases inside : world.val < 3
      · have test : world < 3#usize := inside
        obtain ⟨nextReach, run⟩ := relax_row_total owner valid reached world inside
        obtain ⟨next, advance, value⟩ := spec_imp_exists
          (Usize.add_spec (x := world) (y := 1#usize) (by scalar_tac))
        simp only [test, ite_true, run, bind_tc_ok, advance, spec_ok]
        constructor <;> scalar_tac
      · have test : ¬world < 3#usize := inside
        simp only [test, ite_false, spec_ok]
    · simp
  exact ⟨total.choose, total.choose_spec.1⟩

theorem recorded_reachable_total (owner : Owner) (valid : OwnerValid owner) :
    ∃ reachable, recorded_rows.recorded_reachable owner = ok reachable := by
  rw [recorded_rows.recorded_reachable,
    array_update (Array.repeat 3#usize false) 0#usize true (by decide)]
  simp only [bind_tc_ok]
  have total : ∃ result, recorded_rows.recorded_reachable_loop owner
      ((Array.repeat 3#usize false).set 0#usize true) 0#usize = ok result ∧ True := by
    unfold recorded_rows.recorded_reachable_loop
    apply spec_imp_exists
    apply loop.spec_decr_nat
      (inv := fun state : Array Bool 3#usize × Std.Usize => state.2.val ≤ 3)
      (measure := fun state => 3 - state.2.val)
    · intro ⟨reached, pass⟩ upper
      simp only [recorded_rows.recorded_reachable_loop.body, WORLDS]
      by_cases inside : pass.val < 3
      · have test : pass < 3#usize := inside
        obtain ⟨nextReach, run⟩ := relax_total owner valid reached
        obtain ⟨next, advance, value⟩ := spec_imp_exists
          (Usize.add_spec (x := pass) (y := 1#usize) (by scalar_tac))
        simp only [test, ite_true, run, bind_tc_ok, advance, spec_ok]
        constructor <;> scalar_tac
      · have test : ¬pass < 3#usize := inside
        simp only [test, ite_false, spec_ok]
    · simp
  exact ⟨total.choose, total.choose_spec.1⟩

def prefixSum (record : Record) : Nat → Nat
  | 0 => 0
  | world + 1 => prefixSum record world + cursor record world

theorem prefixSum_bound (owner : Owner) (valid : OwnerValid owner) (world : Nat) (inside : world ≤ 3) :
    prefixSum owner.«record» world ≤ 2 * world := by
  induction world with
  | zero => simp [prefixSum]
  | succ world ih =>
    have bound := (valid.2 world (by omega)).1.trans (valid.1 world (by omega)).1
    have prior := ih (by omega)
    simp only [prefixSum]
    omega

def offer (snapshot : Snapshot) (world : Nat) : Bool :=
  snapshot.plan.enabled.val.getD world false && snapshot.reachable.val.getD world false &&
    !exhausted snapshot.«record» world

def offerRows (snapshot : Snapshot) (worlds : Nat) : List Nat :=
  (List.range worlds).filter (offer snapshot)

def RowsProjected (snapshot : Snapshot) (worlds : Nat) : Prop :=
  snapshot.entry_count.val = prefixSum snapshot.«record» worlds ∧
    (∀ world, world < worlds →
      (snapshot.prefixes.val.getD world ⟨0#usize, false⟩).«end».val = prefixSum snapshot.«record» (world + 1) ∧
      (snapshot.prefixes.val.getD world ⟨0#usize, false⟩).exhausted = exhausted snapshot.«record» world) ∧
    (∀ world, worlds ≤ world → world < 3 → snapshot.prefixes.val.getD world ⟨0#usize, false⟩ = ⟨0#usize, false⟩) ∧
    (∀ world, world < worlds → ∀ index, index < cursor snapshot.«record» world →
      snapshot.entries.val.getD (prefixSum snapshot.«record» world + index) none = slot snapshot.source world index) ∧
    (∀ index, prefixSum snapshot.«record» worlds ≤ index → index < 6 →
      snapshot.entries.val.getD index none = none)

def OffersProjected (snapshot : Snapshot) (worlds : Nat) : Prop :=
  snapshot.offer_count.val = (offerRows snapshot worlds).length ∧
    (∀ index, index < snapshot.offer_count.val →
      let world := (offerRows snapshot worlds).getD index 0
      (snapshot.probes.val.getD index ⟨0#usize, 0#usize⟩).source.val = world ∧
      (snapshot.probes.val.getD index ⟨0#usize, 0#usize⟩).offset.val = index ∧
      (snapshot.actions.val.getD index ⟨0#usize, 0#usize⟩).source.val = world ∧
      (snapshot.actions.val.getD index ⟨0#usize, 0#usize⟩).next_slot =
        snapshot.«record».cursors.val.getD world 0#usize ∧
      snapshot.profiles.val.getD index false = snapshot.plan.proposed.val.getD world false) ∧
    (∀ index, snapshot.offer_count.val ≤ index → index < 3 →
      snapshot.probes.val.getD index ⟨0#usize, 0#usize⟩ = ⟨0#usize, 0#usize⟩ ∧
      snapshot.actions.val.getD index ⟨0#usize, 0#usize⟩ = ⟨0#usize, 0#usize⟩ ∧
      snapshot.profiles.val.getD index false = false)

structure SnapshotValid (owner : Owner) (snapshot : Snapshot) : Prop where
  valid : OwnerValid owner
  source : snapshot.source = owner.source
  record : snapshot.«record» = owner.«record»
  values : snapshot.values = owner.source.values
  nodes : snapshot.nodes = Array.make 1#usize [intuit.formula.Node.Atom 0#usize]
  rows : RowsProjected snapshot 3
  offers : OffersProjected snapshot 3

private theorem append_slots (source : Source) (record : Record) (valid : OwnerValid ⟨source, record⟩)
    (entries : Array (Option Std.Usize) 6#usize) (start world : Std.Usize)
    (inside : world.val < 3) (capacity : start.val + cursor record world.val ≤ 6) :
    ∃ pair, Snapshot.append_row_loop entries start world record.cursors source.slots 0#usize = ok pair ∧
      pair.2.val = start.val + cursor record world.val ∧
      ∀ position, position < 6 → pair.1.val.getD position none =
        if start.val ≤ position ∧ position < start.val + cursor record world.val then
          slot source world.val (position - start.val)
        else entries.val.getD position none := by
  have row := valid.1 world.val inside
  have recorded := valid.2 world.val inside
  have cursorBound : cursor record world.val ≤ 2 := recorded.1.trans row.1
  let inv := fun state : Array (Option Std.Usize) 6#usize × Std.Usize × Std.Usize =>
    state.2.2.val ≤ cursor record world.val ∧ state.2.1.val = start.val + state.2.2.val ∧
      ∀ position, position < 6 → state.1.val.getD position none =
        if start.val ≤ position ∧ position < start.val + state.2.2.val then
          slot source world.val (position - start.val)
        else entries.val.getD position none
  unfold Snapshot.append_row_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => cursor record world.val - state.2.2.val)
  · intro ⟨current, count, index⟩ state
    dsimp only [inv] at state
    obtain ⟨upper, countValue, content⟩ := state
    simp only [Snapshot.append_row_loop.body, array_index record.cursors world 0#usize inside, bind_tc_ok]
    by_cases active : index.val < cursor record world.val
    · have test : index < record.cursors.val.getD world.val 0#usize := active
      simp only [test, ite_true, SLOTS_PER_ROW]
      obtain ⟨base, multiply, baseValue⟩ := spec_imp_exists
        (Usize.mul_spec (x := world) (y := 2#usize) (by scalar_tac))
      have baseEq : base.val = 2 * world.val := by simpa [Nat.mul_comm] using baseValue
      rw [multiply]
      simp only [bind_tc_ok]
      obtain ⟨position, add, positionValue⟩ := spec_imp_exists
        (Usize.add_spec (x := base) (y := index) (by scalar_tac))
      have positionEq : position.val = 2 * world.val + index.val := by simpa [baseEq] using positionValue
      rw [add]
      simp only [bind_tc_ok, array_index source.slots position none (by scalar_tac), positionEq]
      have countInside : count.val < 6 := by omega
      rw [array_update current count (source.slots.val.getD (2 * world.val + index.val) none) countInside]
      simp only [bind_tc_ok]
      obtain ⟨nextCount, incrementCount, nextCountValue⟩ := spec_imp_exists
        (Usize.add_spec (x := count) (y := 1#usize) (by scalar_tac))
      obtain ⟨nextIndex, incrementIndex, nextIndexValue⟩ := spec_imp_exists
        (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
      have nextCountEq : nextCount.val = count.val + 1 := by simpa using nextCountValue
      have nextIndexEq : nextIndex.val = index.val + 1 := by simpa using nextIndexValue
      simp only [incrementCount, incrementIndex, bind_tc_ok, spec_ok]
      dsimp only [inv]
      refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
      intro queried queriedInside
      rw [array_set_value current count (source.slots.val.getD (2 * world.val + index.val) none) none countInside]
      by_cases selected : count.val = queried
      · rw [if_pos selected]
        have newRange : start.val ≤ queried ∧ queried < start.val + nextIndex.val := by omega
        have offset : queried - start.val = index.val := by omega
        simp only [if_pos newRange, offset, slot]
      · rw [if_neg selected, content queried queriedInside]
        have sameRange : (start.val ≤ queried ∧ queried < start.val + nextIndex.val) ↔
            (start.val ≤ queried ∧ queried < start.val + index.val) := by omega
        simp only [sameRange]
    · have test : ¬index < record.cursors.val.getD world.val 0#usize := active
      have same : index.val = cursor record world.val := by omega
      simp only [test, ite_false, spec_ok]
      exact ⟨by simpa only [same] using countValue, by simpa only [same] using content⟩
  · exact ⟨by simp, by simp, by simp⟩

private def rowUpdate (snapshot : Snapshot) (world : Std.Usize)
    (entries : Array (Option Std.Usize) 6#usize) (count : Std.Usize) : Snapshot :=
  { snapshot with
    prefixes := snapshot.prefixes.set world ⟨count, exhausted snapshot.«record» world.val⟩
    entries := entries
    entry_count := count }

private def offerUpdate (snapshot : Snapshot) (world next : Std.Usize) : Snapshot :=
  { snapshot with
    probes := snapshot.probes.set snapshot.offer_count ⟨world, snapshot.offer_count⟩
    actions := snapshot.actions.set snapshot.offer_count
      ⟨world, snapshot.«record».cursors.val.getD world.val 0#usize⟩
    profiles := snapshot.profiles.set snapshot.offer_count (snapshot.plan.proposed.val.getD world.val false)
    offer_count := next }

private theorem append_row_run (snapshot : Snapshot) (valid : OwnerValid ⟨snapshot.source, snapshot.«record»⟩)
    (world : Std.Usize) (inside : world.val < 3)
    (capacity : snapshot.entry_count.val + cursor snapshot.«record» world.val ≤ 6)
    (offerCapacity : snapshot.offer_count.val < 3) :
    ∃ entries count next,
      count.val = snapshot.entry_count.val + cursor snapshot.«record» world.val ∧
      next.val = snapshot.offer_count.val + 1 ∧
      (∀ position, position < 6 → entries.val.getD position none =
        if snapshot.entry_count.val ≤ position ∧ position < count.val then
          slot snapshot.source world.val (position - snapshot.entry_count.val)
        else snapshot.entries.val.getD position none) ∧
      Snapshot.append_row snapshot world = ok
        (if offer snapshot world.val then offerUpdate (rowUpdate snapshot world entries count) world next
        else rowUpdate snapshot world entries count) := by
  obtain ⟨⟨entries, count⟩, copied, countValue, content⟩ :=
    append_slots snapshot.source snapshot.«record» valid snapshot.entries snapshot.entry_count world inside capacity
  obtain ⟨next, increment, nextValue⟩ := spec_imp_exists
    (Usize.add_spec (x := snapshot.offer_count) (y := 1#usize) (by scalar_tac))
  have nextEq : next.val = snapshot.offer_count.val + 1 := by simpa using nextValue
  refine ⟨entries, count, next, countValue, nextEq, ?_, ?_⟩
  · simpa only [countValue] using content
  · simp only [Snapshot.append_row, Record.impl.cursors, Record.impl.exhausted, Source.impl.slots,
      bind_tc_ok, copied,
      array_index snapshot.«record».exhausted world false inside,
      Array.index_mut_usize, array_index snapshot.prefixes world ⟨0#usize, false⟩ inside,
      array_index snapshot.plan.enabled world false inside]
    cases enabled : snapshot.plan.enabled.val.getD world.val false
    · simp_all [offer, rowUpdate, exhausted]
    · simp only [ite_true, array_index snapshot.reachable world false inside, bind_tc_ok]
      cases reachable : snapshot.reachable.val.getD world.val false
      · simp_all [offer, rowUpdate, exhausted]
      · simp only [ite_true]
        cases ended : snapshot.«record».exhausted.val.getD world.val false
        · simp only [Bool.false_eq_true, ite_false,
            array_update snapshot.probes snapshot.offer_count ⟨world, snapshot.offer_count⟩ offerCapacity,
            bind_tc_ok, array_index snapshot.«record».cursors world 0#usize inside,
            array_update snapshot.actions snapshot.offer_count
              ⟨world, snapshot.«record».cursors.val.getD world.val 0#usize⟩ offerCapacity,
            array_index snapshot.plan.proposed world false inside,
            array_update snapshot.profiles snapshot.offer_count
              (snapshot.plan.proposed.val.getD world.val false) offerCapacity,
            increment]
          simp_all [offer, exhausted, rowUpdate, offerUpdate]
        · simp_all [offer, exhausted, rowUpdate]

private theorem prefixSum_mono (record : Record) {earlier later : Nat} (ordered : earlier ≤ later) :
    prefixSum record earlier ≤ prefixSum record later := by
  induction later with
  | zero =>
    have same : earlier = 0 := by omega
    simp [same]
  | succ later ih =>
    by_cases same : earlier = later + 1
    · simp [same]
    · have prior := ih (by omega)
      simp only [prefixSum]
      omega

private theorem rows_advance (snapshot : Snapshot) (world : Std.Usize)
    (entries : Array (Option Std.Usize) 6#usize) (count : Std.Usize)
    (rows : RowsProjected snapshot world.val)
    (countValue : count.val = snapshot.entry_count.val + cursor snapshot.«record» world.val)
    (content : ∀ position, position < 6 → entries.val.getD position none =
      if snapshot.entry_count.val ≤ position ∧ position < count.val then
        slot snapshot.source world.val (position - snapshot.entry_count.val)
      else snapshot.entries.val.getD position none)
    (inside : world.val < 3) (bounded : count.val ≤ 6) :
    RowsProjected (rowUpdate snapshot world entries count) (world.val + 1) := by
  have total : count.val = prefixSum snapshot.«record» (world.val + 1) := by
    simp only [prefixSum, ← rows.1]
    exact countValue
  have startValue := rows.1
  dsimp only [RowsProjected, rowUpdate]
  refine ⟨total, ?_, ?_, ?_, ?_⟩
  · intro queried active
    change ((snapshot.prefixes.set world ⟨count, exhausted snapshot.«record» world.val⟩).val.getD
      queried ⟨0#usize, false⟩).«end».val = _ ∧ _
    rw [array_set_value snapshot.prefixes world ⟨count, exhausted snapshot.«record» world.val⟩
      ⟨0#usize, false⟩ inside]
    by_cases earlier : queried < world.val
    · rw [if_neg (by omega)]
      exact rows.2.1 queried earlier
    · have same : queried = world.val := by omega
      subst queried
      simp only [ite_true]
      exact ⟨total, trivial⟩
  · intro queried later bound
    change (snapshot.prefixes.set world ⟨count, exhausted snapshot.«record» world.val⟩).val.getD
      queried ⟨0#usize, false⟩ = _
    rw [array_set_value snapshot.prefixes world ⟨count, exhausted snapshot.«record» world.val⟩
      ⟨0#usize, false⟩ inside, if_neg (by omega)]
    exact rows.2.2.1 queried (by omega) bound
  · intro queried active index indexInside
    change entries.val.getD (prefixSum snapshot.«record» queried + index) none = slot snapshot.source queried index
    have atMost := prefixSum_mono snapshot.«record» (by omega : queried + 1 ≤ world.val + 1)
    have positionBound : prefixSum snapshot.«record» queried + index < 6 := by
      have endLe : prefixSum snapshot.«record» (queried + 1) ≤ count.val := by omega
      simp only [prefixSum] at endLe
      omega
    rw [content _ positionBound]
    by_cases earlier : queried < world.val
    · have endsBefore := prefixSum_mono snapshot.«record» (by omega : queried + 1 ≤ world.val)
      simp only [prefixSum] at endsBefore
      rw [if_neg (by omega)]
      exact rows.2.2.2.1 queried earlier index indexInside
    · have same : queried = world.val := by omega
      subst queried
      rw [if_pos (by rw [rows.1]; simp only [prefixSum] at total; omega)]
      have offset : prefixSum snapshot.«record» world.val + index - snapshot.entry_count.val = index := by
        rw [rows.1]; omega
      rw [offset]
  · intro position lower bound
    change entries.val.getD position none = none
    rw [content position bound, if_neg (by omega)]
    exact rows.2.2.2.2 position (by simp only [prefixSum] at lower; omega) bound

private theorem offerRows_succ (snapshot : Snapshot) (world : Nat) :
    offerRows snapshot (world + 1) = offerRows snapshot world ++
      if offer snapshot world then [world] else [] := by
  cases enabled : offer snapshot world <;>
    simp [offerRows, List.range_succ, List.filter_append, enabled]

private theorem offers_advance (snapshot : Snapshot) (world next : Std.Usize)
    (entries : Array (Option Std.Usize) 6#usize) (count : Std.Usize)
    (offers : OffersProjected snapshot world.val) (nextValue : next.val = snapshot.offer_count.val + 1)
    (inside : snapshot.offer_count.val < 3) :
    OffersProjected
      (if offer snapshot world.val then offerUpdate (rowUpdate snapshot world entries count) world next
      else rowUpdate snapshot world entries count) (world.val + 1) := by
  cases enabled : offer snapshot world.val
  · simp only [Bool.false_eq_true, ite_false]
    have rowsSame : offerRows (rowUpdate snapshot world entries count) (world.val + 1) =
        offerRows snapshot world.val := by
      change offerRows snapshot (world.val + 1) = offerRows snapshot world.val
      simpa only [enabled, Bool.false_eq_true, ite_false, List.append_nil]
        using offerRows_succ snapshot world.val
    unfold OffersProjected
    rw [rowsSame]
    exact offers
  · simp only [ite_true]
    have rowsSame : offerRows (offerUpdate (rowUpdate snapshot world entries count) world next) (world.val + 1) =
        offerRows snapshot world.val ++ [world.val] := by
      change offerRows snapshot (world.val + 1) = offerRows snapshot world.val ++ [world.val]
      simpa only [enabled, ite_true] using offerRows_succ snapshot world.val
    unfold OffersProjected
    rw [rowsSame]
    refine ⟨by simpa only [offerUpdate, List.length_append, List.length_singleton, ← offers.1] using nextValue, ?_, ?_⟩
    · intro index active
      dsimp only [offerUpdate, rowUpdate] at active
      dsimp only [offerUpdate, rowUpdate]
      simp only [array_set_value snapshot.probes snapshot.offer_count ⟨world, snapshot.offer_count⟩
          ⟨0#usize, 0#usize⟩ inside,
        array_set_value snapshot.actions snapshot.offer_count
          ⟨world, snapshot.«record».cursors.val.getD world.val 0#usize⟩ ⟨0#usize, 0#usize⟩ inside,
        array_set_value snapshot.profiles snapshot.offer_count (snapshot.plan.proposed.val.getD world.val false)
          false inside]
      by_cases earlier : index < snapshot.offer_count.val
      · have different : snapshot.offer_count.val ≠ index := by omega
        simp only [if_neg different, List.getD_append _ _ _ _ (by rw [← offers.1]; exact earlier)]
        exact offers.2.1 index earlier
      · have same : index = snapshot.offer_count.val := by omega
        subst index
        have newWorld : (offerRows snapshot world.val ++ [world.val]).getD snapshot.offer_count.val 0 = world.val := by
          rw [offers.1, List.getD_append_right _ _ _ _ (by omega)]
          simp
        simp only [ite_true, newWorld]
        simp
    · intro index later bound
      dsimp only [offerUpdate, rowUpdate] at later ⊢
      have different : snapshot.offer_count.val ≠ index := by omega
      simp only [array_set_value snapshot.probes snapshot.offer_count ⟨world, snapshot.offer_count⟩
          ⟨0#usize, 0#usize⟩ inside,
        array_set_value snapshot.actions snapshot.offer_count
          ⟨world, snapshot.«record».cursors.val.getD world.val 0#usize⟩ ⟨0#usize, 0#usize⟩ inside,
        array_set_value snapshot.profiles snapshot.offer_count (snapshot.plan.proposed.val.getD world.val false)
          false inside, if_neg different]
      exact offers.2.2 index (by omega) bound

private structure ProjectionFrame (owner : Owner) (policy : Plan) (reach : Array Bool 3#usize)
    (snapshot : Snapshot) : Prop where
  source : snapshot.source = owner.source
  record : snapshot.«record» = owner.«record»
  values : snapshot.values = owner.source.values
  nodes : snapshot.nodes = Array.make 1#usize [intuit.formula.Node.Atom 0#usize]
  plan : snapshot.plan = policy
  reachable : snapshot.reachable = reach

private def Partial (owner : Owner) (policy : Plan) (reach : Array Bool 3#usize)
    (worlds : Nat) (snapshot : Snapshot) : Prop :=
  ProjectionFrame owner policy reach snapshot ∧ RowsProjected snapshot worlds ∧ OffersProjected snapshot worlds

private theorem append_row_preserves (owner : Owner) (valid : OwnerValid owner)
    (policy : Plan) (reach : Array Bool 3#usize) (snapshot : Snapshot) (world : Std.Usize)
    (inside : world.val < 3) (projected : Partial owner policy reach world.val snapshot) :
    ∃ result, Snapshot.append_row snapshot world = ok result ∧ Partial owner policy reach (world.val + 1) result := by
  obtain ⟨frame, rows, offers⟩ := projected
  have currentValid : OwnerValid ⟨snapshot.source, snapshot.«record»⟩ := by
    simpa only [frame.source, frame.record] using valid
  have endBound := prefixSum_bound ⟨snapshot.source, snapshot.«record»⟩ currentValid (world.val + 1) (by omega)
  have capacity : snapshot.entry_count.val + cursor snapshot.«record» world.val ≤ 6 := by
    dsimp only at endBound
    simp only [prefixSum, ← rows.1] at endBound
    omega
  have offerBound : snapshot.offer_count.val ≤ world.val := by
    rw [offers.1]
    exact (List.length_filter_le _ _).trans (by simp)
  obtain ⟨entries, count, next, countValue, nextValue, content, run⟩ :=
    append_row_run snapshot currentValid world inside capacity (by omega)
  have nextRows := rows_advance snapshot world entries count rows countValue content inside (by omega)
  refine ⟨_, run, ?_, ?_, offers_advance snapshot world next entries count offers nextValue (by omega)⟩
  · cases offered : offer snapshot world.val <;>
      exact ⟨frame.source, frame.record, frame.values, frame.nodes, frame.plan, frame.reachable⟩
  · cases offered : offer snapshot world.val <;>
      exact nextRows

private def seed (owner : Owner) (policy : Plan) (reach : Array Bool 3#usize) : Snapshot :=
  { source := owner.source
    «record» := owner.«record»
    plan := policy
    prefixes := Array.repeat 3#usize ⟨0#usize, false⟩
    entries := Array.repeat 6#usize none
    entry_count := 0#usize
    values := owner.source.values
    nodes := Array.make 1#usize [intuit.formula.Node.Atom 0#usize]
    reachable := reach
    probes := Array.repeat 3#usize ⟨0#usize, 0#usize⟩
    actions := Array.repeat 3#usize ⟨0#usize, 0#usize⟩
    profiles := Array.repeat 3#usize false
    offer_count := 0#usize }

private theorem seed_partial (owner : Owner) (policy : Plan) (reach : Array Bool 3#usize) :
    Partial owner policy reach 0 (seed owner policy reach) := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
  · simp only [RowsProjected, seed, prefixSum, repeat_value]
    simp
  · simp only [OffersProjected, seed, offerRows, repeat_value]
    simp

theorem snapshot_new (owner : Owner) (valid : OwnerValid owner) (policy : Plan) :
    ∃ snapshot, rows_snapshot ⟨owner⟩ policy = ok snapshot ∧ SnapshotValid owner snapshot ∧ snapshot.plan = policy := by
  obtain ⟨reach, reached⟩ := recorded_reachable_total owner valid
  simp only [rows_snapshot, recorded_rows.Continuation.snapshot, Snapshot.new, Owner.impl.source, Owner.impl.record,
    Source.impl.values, bind_tc_ok, reached]
  have total : ∃ snapshot, Snapshot.new_loop (seed owner policy reach) 0#usize = ok snapshot ∧
      Partial owner policy reach 3 snapshot := by
    unfold Snapshot.new_loop
    let inv := fun state : Snapshot × Std.Usize => state.2.val ≤ 3 ∧
      Partial owner policy reach state.2.val state.1
    apply spec_imp_exists
    apply loop.spec_decr_nat (inv := inv) (measure := fun state => 3 - state.2.val)
    · intro ⟨snapshot, world⟩ state
      dsimp only [inv] at state
      obtain ⟨upper, projected⟩ := state
      simp only [Snapshot.new_loop.body, WORLDS]
      by_cases inside : world.val < 3
      · have test : world < 3#usize := inside
        obtain ⟨nextSnapshot, run, nextProjected⟩ := append_row_preserves owner valid policy reach snapshot world inside projected
        obtain ⟨next, increment, nextValue⟩ := spec_imp_exists
          (Usize.add_spec (x := world) (y := 1#usize) (by scalar_tac))
        have nextEq : next.val = world.val + 1 := by simpa using nextValue
        simp only [test, ite_true, run, bind_tc_ok, increment, spec_ok]
        dsimp only [inv]
        exact ⟨⟨by omega, by simpa only [nextEq] using nextProjected⟩, by omega⟩
      · have test : ¬world < 3#usize := inside
        have last : world.val = 3 := by omega
        simp only [test, ite_false, spec_ok]
        simpa only [last] using projected
    · dsimp only [inv]
      exact ⟨by simp, seed_partial owner policy reach⟩
  obtain ⟨snapshot, run, frame, rows, offers⟩ := total
  exact ⟨snapshot, run, ⟨valid, frame.source, frame.record, frame.values, frame.nodes, rows, offers⟩, frame.plan⟩

theorem snapshot_valid_of_new (owner : Owner) (valid : OwnerValid owner) (policy : Plan) (snapshot : Snapshot)
    (constructed : rows_snapshot ⟨owner⟩ policy = ok snapshot) : SnapshotValid owner snapshot ∧ snapshot.plan = policy := by
  obtain ⟨result, run, checked⟩ := snapshot_new owner valid policy
  cases Result.ok.inj (run.symm.trans constructed)
  exact checked

theorem snapshot_history (owner : Owner) (count : Nat) (receipts : List Receipt)
    (history : History owner count receipts) (policy : Plan) (snapshot : Snapshot)
    (constructed : rows_snapshot ⟨owner⟩ policy = ok snapshot) : SnapshotValid owner snapshot ∧ snapshot.plan = policy :=
  snapshot_valid_of_new owner (history_valid owner count receipts history) policy snapshot constructed

theorem snapshot_counts (owner : Owner) (snapshot : Snapshot) (valid : SnapshotValid owner snapshot) :
    snapshot.entry_count.val ≤ 6 ∧ snapshot.offer_count.val ≤ 3 := by
  constructor
  · rw [valid.rows.1, valid.record]
    exact prefixSum_bound owner valid.valid 3 (by decide)
  · rw [valid.offers.1]
    exact (List.length_filter_le _ _).trans (by simp)

def prefixSlice {α : Type} {size : Std.Usize} (array : Array α size) (count : Std.Usize) : Slice α :=
  ⟨array.val.take count.val, by have := array.property; scalar_tac⟩

private theorem array_prefix {α : Type} {size : Std.Usize} (array : Array α size) (count : Std.Usize)
    (capacity : count.val ≤ size.val) :
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice α))
      array { «end» := count } = ok (prefixSlice array count) := by
  rw [Array.index_SliceIndexRangeToUsizeSlice]
  obtain ⟨result, run, contents, _⟩ := spec_imp_exists
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := count } array.to_slice
      (by simpa using capacity))
  have same : result = prefixSlice array count := by
    apply Subtype.ext
    simpa only [Array.to_slice, List.slice_zero_j, prefixSlice] using contents
  exact run.trans (congrArg ok same)

def rowsData (snapshot : Snapshot) : intuit.rows.Rows :=
  ⟨Array.to_slice snapshot.prefixes, prefixSlice snapshot.entries snapshot.entry_count⟩

theorem snapshot_entries (owner : Owner) (snapshot : Snapshot) (valid : SnapshotValid owner snapshot) :
    rows_snapshot_entries snapshot = ok (rowsData snapshot).entries :=
  array_prefix snapshot.entries snapshot.entry_count (snapshot_counts owner snapshot valid).1

theorem snapshot_probes (owner : Owner) (snapshot : Snapshot) (valid : SnapshotValid owner snapshot) :
    rows_snapshot_probes snapshot = ok (prefixSlice snapshot.probes snapshot.offer_count) :=
  array_prefix snapshot.probes snapshot.offer_count (snapshot_counts owner snapshot valid).2

theorem snapshot_actions (owner : Owner) (snapshot : Snapshot) (valid : SnapshotValid owner snapshot) :
    rows_snapshot_actions snapshot = ok (prefixSlice snapshot.actions snapshot.offer_count) :=
  array_prefix snapshot.actions snapshot.offer_count (snapshot_counts owner snapshot valid).2

theorem snapshot_profiles (owner : Owner) (snapshot : Snapshot) (valid : SnapshotValid owner snapshot) :
    rows_snapshot_profiles snapshot = ok (prefixSlice snapshot.profiles snapshot.offer_count) :=
  array_prefix snapshot.profiles snapshot.offer_count (snapshot_counts owner snapshot valid).2

theorem offer_eligible (owner : Owner) (snapshot : Snapshot) (valid : SnapshotValid owner snapshot)
    (index : Nat) (active : index < snapshot.offer_count.val) :
    Eligible owner (snapshot.actions.val.getD index ⟨0#usize, 0#usize⟩) ∧
      (snapshot.probes.val.getD index ⟨0#usize, 0#usize⟩).source =
        (snapshot.actions.val.getD index ⟨0#usize, 0#usize⟩).source ∧
      (snapshot.probes.val.getD index ⟨0#usize, 0#usize⟩).offset.val = index ∧
      snapshot.plan.enabled.val.getD (snapshot.actions.val.getD index ⟨0#usize, 0#usize⟩).source.val false = true ∧
      snapshot.reachable.val.getD (snapshot.actions.val.getD index ⟨0#usize, 0#usize⟩).source.val false = true ∧
      snapshot.profiles.val.getD index false =
        snapshot.plan.proposed.val.getD (snapshot.actions.val.getD index ⟨0#usize, 0#usize⟩).source.val false := by
  let world := (offerRows snapshot 3).getD index 0
  have bound : index < (offerRows snapshot 3).length := by rwa [← valid.offers.1]
  have member : world ∈ offerRows snapshot 3 := by
    dsimp only [world]
    rw [List.getD_eq_getElem _ _ bound]
    exact List.getElem_mem bound
  obtain ⟨range, offered⟩ := List.mem_filter.mp member
  have inside : world < 3 := List.mem_range.mp range
  have flags : snapshot.plan.enabled.val.getD world false = true ∧
      snapshot.reachable.val.getD world false = true ∧ exhausted snapshot.«record» world = false := by
    simpa only [offer, Bool.and_eq_true, Bool.not_eq_true', and_assoc] using offered
  obtain ⟨probe, offset, action, next, profile⟩ := valid.offers.2.1 index active
  refine ⟨⟨by simpa only [action] using inside, ?_, ?_⟩, ?_, offset, ?_, ?_, ?_⟩
  · simpa only [← valid.record, action] using flags.2.2
  · simpa only [← valid.record, action] using next
  · exact UScalar.eq_of_val_eq (probe.trans action.symm)
  · simpa only [action] using flags.1
  · simpa only [action] using flags.2.1
  · simpa only [action] using profile

private theorem array_ext {α : Type} {size : Std.Usize} (left right : Array α size) (fallback : α)
    (same : ∀ index, index < size.val → left.val.getD index fallback = right.val.getD index fallback) :
    left = right := by
  apply Subtype.ext
  apply List.ext_getElem (left.property.trans right.property.symm)
  intro index leftInside rightInside
  have equality := same index (by simpa using leftInside)
  simpa only [List.getD, List.getElem?_eq_getElem leftInside,
    List.getElem?_eq_getElem rightInside, Option.getD_some] using equality

private theorem compare_scan (bound : Std.Usize) (predicate : Nat → Prop) [DecidablePred predicate]
    (body : Std.Usize → Result (ControlFlow Std.Usize Bool))
    (equation : ∀ index, index.val ≤ bound.val → body index =
      if index < bound then
        if predicate index.val then do
          let next ← index + 1#usize
          ok (cont next)
        else ok (done false)
      else ok (done true)) :
    ∃ result, loop body 0#usize = ok result ∧
      (result = true ↔ ∀ index, index < bound.val → predicate index) := by
  let inv := fun index : Std.Usize => index.val ≤ bound.val ∧
    ∀ before, before < index.val → predicate before
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun index => bound.val - index.val)
  · intro index state
    obtain ⟨upper, prior⟩ := state
    rw [equation index upper]
    by_cases inside : index.val < bound.val
    · have test : index < bound := inside
      simp only [test, ite_true]
      by_cases equal : predicate index.val
      · obtain ⟨next, advance, nextValue⟩ := spec_imp_exists
          (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
        have nextEq : next.val = index.val + 1 := by simpa using nextValue
        simp only [equal, ite_true, advance, bind_tc_ok, spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro before earlier
        by_cases old : before < index.val
        · exact prior before old
        · have same : before = index.val := by omega
          exact same ▸ equal
      · simp only [equal, ite_false, spec_ok, Bool.false_eq_true, false_iff]
        intro all
        exact equal (all index.val inside)
    · have test : ¬index < bound := inside
      simp only [test, ite_false, spec_ok, true_iff]
      intro before earlier
      exact prior before (by omega)
  · exact ⟨by simp, by simp⟩

private theorem record_agrees (left right : Record) :
    ∃ result, Record.agrees left right = ok result ∧ (result = true ↔ left = right) := by
  let predicate := fun world => left.cursors.val.getD world 0#usize = right.cursors.val.getD world 0#usize ∧
    left.exhausted.val.getD world false = right.exhausted.val.getD world false
  obtain ⟨result, run, checked⟩ := compare_scan 3#usize predicate (Record.agrees_loop.body left right)
    (by
      intro world upper
      simp only [Record.agrees_loop.body, WORLDS]
      by_cases inside : world.val < 3
      · have test : world < 3#usize := inside
        simp only [test, ite_true,
          array_index left.cursors world 0#usize inside, array_index right.cursors world 0#usize inside,
          array_index left.exhausted world false inside, array_index right.exhausted world false inside, bind_tc_ok]
        dsimp only [predicate]
        by_cases cursors : left.cursors.val.getD world.val 0#usize = right.cursors.val.getD world.val 0#usize <;>
          by_cases ended : left.exhausted.val.getD world.val false = right.exhausted.val.getD world.val false <;>
          simp_all
      · have test : ¬world < 3#usize := inside
        simp only [test, ite_false])
  refine ⟨result, run, checked.trans ?_⟩
  constructor
  · intro all
    have cursors := array_ext left.cursors right.cursors 0#usize (fun index bound => (all index bound).1)
    have ended := array_ext left.exhausted right.exhausted false (fun index bound => (all index bound).2)
    cases left
    cases right
    simp_all
  · intro same
    subst right
    simp [predicate]

private theorem source_headers (left right : Source) :
    ∃ result, Source.headers_agree left right = ok result ∧ (result = true ↔ left.lengths = right.lengths ∧ left.values = right.values) := by
  let predicate := fun world => left.lengths.val.getD world 0#usize = right.lengths.val.getD world 0#usize ∧
    left.values.val.getD world false = right.values.val.getD world false
  obtain ⟨result, run, checked⟩ := compare_scan 3#usize predicate (Source.headers_agree_loop.body left right)
    (by
      intro world upper
      simp only [Source.headers_agree_loop.body, WORLDS]
      by_cases inside : world.val < 3
      · have test : world < 3#usize := inside
        simp only [test, ite_true,
          array_index left.lengths world 0#usize inside, array_index right.lengths world 0#usize inside,
          array_index left.values world false inside, array_index right.values world false inside, bind_tc_ok]
        dsimp only [predicate]
        by_cases lengths : left.lengths.val.getD world.val 0#usize = right.lengths.val.getD world.val 0#usize <;>
          by_cases values : left.values.val.getD world.val false = right.values.val.getD world.val false <;>
          simp_all
      · have test : ¬world < 3#usize := inside
        simp only [test, ite_false])
  refine ⟨result, run, checked.trans ?_⟩
  constructor
  · intro all
    exact ⟨array_ext left.lengths right.lengths 0#usize (fun index bound => (all index bound).1),
      array_ext left.values right.values false (fun index bound => (all index bound).2)⟩
  · rintro ⟨lengths, values⟩
    simp [predicate, lengths, values]

private theorem same_target_exact (left right : Option Std.Usize) :
    same_target left right = ok (decide (left = right)) := by
  cases left <;> cases right <;> simp [same_target]

private theorem source_slots (left right : Source) :
    ∃ result, Source.slots_agree left right = ok result ∧ (result = true ↔ left.slots = right.slots) := by
  let predicate := fun index => left.slots.val.getD index none = right.slots.val.getD index none
  obtain ⟨result, run, checked⟩ := compare_scan 6#usize predicate (Source.slots_agree_loop.body left right)
    (by
      intro index upper
      have slotsConstant : SLOTS = ok 6#usize := by
        simp only [SLOTS, WORLDS, SLOTS_PER_ROW]
        obtain ⟨product, multiply, value⟩ := spec_imp_exists
          (Usize.mul_spec (x := 3#usize) (y := 2#usize) (by scalar_tac))
        have same : product = 6#usize := UScalar.eq_of_val_eq (by simpa using value)
        simpa only [same] using multiply
      simp only [Source.slots_agree_loop.body, slotsConstant, bind_tc_ok]
      by_cases inside : index.val < 6
      · have test : index < 6#usize := inside
        simp only [test, ite_true, array_index left.slots index none inside,
          array_index right.slots index none inside, same_target_exact, bind_tc_ok]
        by_cases equal : predicate index.val <;> simp_all [predicate]
      · have test : ¬index < 6#usize := inside
        simp only [test, ite_false])
  refine ⟨result, run, checked.trans ?_⟩
  constructor
  · exact array_ext left.slots right.slots none
  · intro same
    simp [predicate, same]

theorem source_agrees (left right : Source) :
    ∃ result, Source.agrees left right = ok result ∧ (result = true ↔ left = right) := by
  obtain ⟨headers, runHeaders, checkedHeaders⟩ := source_headers left right
  obtain ⟨slots, runSlots, checkedSlots⟩ := source_slots left right
  rw [Source.agrees, runHeaders]
  simp only [bind_tc_ok]
  cases headers
  · refine ⟨false, rfl, ?_⟩
    constructor
    · intro impossible; cases impossible
    · intro same
      subst right
      have impossible := checkedHeaders.mpr ⟨rfl, rfl⟩
      cases impossible
  · simp only [ite_true, runSlots]
    refine ⟨slots, rfl, checkedSlots.trans ?_⟩
    obtain ⟨lengths, values⟩ := checkedHeaders.mp rfl
    constructor
    · intro slots
      cases left
      cases right
      simp_all
    · intro same
      exact congrArg Source.slots same

theorem matches_owner (owner : Owner) (valid : OwnerValid owner) (snapshot : Snapshot)
    (matching : Snapshot.matches snapshot owner = ok true) :
    snapshot.source = owner.source ∧ snapshot.«record» = owner.«record» := by
  obtain ⟨expected, constructed, expectedValid, _⟩ := snapshot_new owner valid snapshot.plan
  have expectedRun : Snapshot.new owner snapshot.plan = ok expected := constructed
  obtain ⟨sourceResult, runSource, checkedSource⟩ := source_agrees snapshot.source expected.source
  obtain ⟨recordResult, runRecord, checkedRecord⟩ := record_agrees snapshot.«record» expected.«record»
  simp only [Snapshot.matches, expectedRun, bind_tc_ok, runSource] at matching
  cases sourceResult
  · cases matching
  · simp only [ite_true, runRecord, bind_tc_ok] at matching
    cases recordResult
    · cases matching
    · exact ⟨(checkedSource.mp rfl).trans expectedValid.source, (checkedRecord.mp rfl).trans expectedValid.record⟩

theorem snapshot_valid_transport (previous current : Owner) (snapshot : Snapshot)
    (valid : SnapshotValid previous snapshot) (currentValid : OwnerValid current)
    (matching : Snapshot.matches snapshot current = ok true) : SnapshotValid current snapshot := by
  obtain ⟨source, record⟩ := matches_owner current currentValid snapshot matching
  exact ⟨currentValid, source, record, valid.values.trans (congrArg Source.values (valid.source.symm.trans source)),
    valid.nodes, valid.rows, valid.offers⟩

private def HeaderAt (left right : Snapshot) (world : Nat) : Prop :=
  (left.prefixes.val.getD world ⟨0#usize, false⟩).«end».val =
      (right.prefixes.val.getD world ⟨0#usize, false⟩).«end».val ∧
    (left.prefixes.val.getD world ⟨0#usize, false⟩).exhausted =
      (right.prefixes.val.getD world ⟨0#usize, false⟩).exhausted ∧
    left.values.val.getD world false = right.values.val.getD world false ∧
    left.reachable.val.getD world false = right.reachable.val.getD world false ∧
    (left.probes.val.getD world ⟨0#usize, 0#usize⟩).source.val =
      (right.probes.val.getD world ⟨0#usize, 0#usize⟩).source.val ∧
    (left.probes.val.getD world ⟨0#usize, 0#usize⟩).offset.val =
      (right.probes.val.getD world ⟨0#usize, 0#usize⟩).offset.val ∧
    (left.actions.val.getD world ⟨0#usize, 0#usize⟩).source.val =
      (right.actions.val.getD world ⟨0#usize, 0#usize⟩).source.val ∧
    (left.actions.val.getD world ⟨0#usize, 0#usize⟩).next_slot.val =
      (right.actions.val.getD world ⟨0#usize, 0#usize⟩).next_slot.val ∧
    left.profiles.val.getD world false = right.profiles.val.getD world false

private theorem headers_compare (left right : Snapshot) :
    ∃ result, Snapshot.headers_match left right = ok result ∧
      (result = true ↔ ∀ world, world < 3 → HeaderAt left right world) := by
  classical
  apply compare_scan 3#usize (HeaderAt left right) (Snapshot.headers_match_loop.body left right)
  intro world upper
  simp only [Snapshot.headers_match_loop.body, WORLDS]
  by_cases inside : world.val < 3
  · have test : world < 3#usize := inside
    simp only [test, ite_true,
      array_index left.prefixes world ⟨0#usize, false⟩ inside,
      array_index right.prefixes world ⟨0#usize, false⟩ inside,
      array_index left.values world false inside, array_index right.values world false inside,
      array_index left.reachable world false inside, array_index right.reachable world false inside,
      array_index left.probes world ⟨0#usize, 0#usize⟩ inside,
      array_index right.probes world ⟨0#usize, 0#usize⟩ inside,
      array_index left.actions world ⟨0#usize, 0#usize⟩ inside,
      array_index right.actions world ⟨0#usize, 0#usize⟩ inside,
      array_index left.profiles world false inside, array_index right.profiles world false inside, bind_tc_ok]
    dsimp only [HeaderAt]
    repeat' (split <;> simp_all)
  · have test : ¬world < 3#usize := inside
    simp only [test, ite_false]

private theorem entries_compare (left right : Snapshot) :
    ∃ result, Snapshot.entries_match left right = ok result ∧ (result = true ↔ left.entries = right.entries) := by
  let predicate := fun index => left.entries.val.getD index none = right.entries.val.getD index none
  obtain ⟨result, run, checked⟩ := compare_scan 6#usize predicate (Snapshot.entries_match_loop.body left right)
    (by
      intro index upper
      have slotsConstant : SLOTS = ok 6#usize := by
        simp only [SLOTS, WORLDS, SLOTS_PER_ROW]
        obtain ⟨product, multiply, value⟩ := spec_imp_exists
          (Usize.mul_spec (x := 3#usize) (y := 2#usize) (by scalar_tac))
        have same : product = 6#usize := UScalar.eq_of_val_eq (by simpa using value)
        simpa only [same] using multiply
      simp only [Snapshot.entries_match_loop.body, slotsConstant, bind_tc_ok]
      by_cases inside : index.val < 6
      · have test : index < 6#usize := inside
        simp only [test, ite_true, array_index left.entries index none inside,
          array_index right.entries index none inside, same_target_exact, bind_tc_ok]
        by_cases equal : predicate index.val <;> simp_all [predicate]
      · have test : ¬index < 6#usize := inside
        simp only [test, ite_false])
  refine ⟨result, run, checked.trans ?_⟩
  constructor
  · exact array_ext left.entries right.entries none
  · intro same
    simp [predicate, same]

theorem matches_total (previous current : Owner) (snapshot : Snapshot) (valid : SnapshotValid previous snapshot)
    (currentValid : OwnerValid current) :
    ∃ result, Snapshot.matches snapshot current = ok result ∧ (result = true → SnapshotValid current snapshot) := by
  have total : ∃ result, Snapshot.matches snapshot current = ok result := by
    obtain ⟨expected, constructed, _, _⟩ := snapshot_new current currentValid snapshot.plan
    have expectedRun : Snapshot.new current snapshot.plan = ok expected := constructed
    obtain ⟨sourceResult, runSource, _⟩ := source_agrees snapshot.source expected.source
    obtain ⟨recordResult, runRecord, _⟩ := record_agrees snapshot.«record» expected.«record»
    obtain ⟨headers, runHeaders, _⟩ := headers_compare snapshot expected
    obtain ⟨entries, runEntries, _⟩ := entries_compare snapshot expected
    simp only [Snapshot.matches, expectedRun, bind_tc_ok, runSource]
    cases sourceResult
    · exact ⟨false, rfl⟩
    · simp only [ite_true, runRecord, bind_tc_ok]
      cases recordResult
      · exact ⟨false, rfl⟩
      · simp only [ite_true]
        by_cases counts : snapshot.entry_count = expected.entry_count
        · simp only [counts, bne_self_eq_false, Bool.false_eq_true, ite_false]
          by_cases offers : snapshot.offer_count = expected.offer_count
          · simp only [offers, bne_self_eq_false, Bool.false_eq_true, ite_false,
              valid.nodes]
            simp only [Array.make, runHeaders, bind_tc_ok]
            cases headers
            · exact ⟨false, rfl⟩
            · exact ⟨entries, runEntries⟩
          · have different : (snapshot.offer_count != expected.offer_count) = true := bne_iff_ne.mpr offers
            simp only [different, ite_true]
            exact ⟨false, rfl⟩
        · have different : (snapshot.entry_count != expected.entry_count) = true := bne_iff_ne.mpr counts
          simp only [different, ite_true]
          exact ⟨false, rfl⟩
  obtain ⟨result, run⟩ := total
  exact ⟨result, run, fun accepted => snapshot_valid_transport previous current snapshot valid currentValid
    (by simpa only [accepted] using run)⟩

theorem rows_shape (owner : Owner) (snapshot : Snapshot) (valid : SnapshotValid owner snapshot) :
    (rowsData snapshot).prefixes.val.length = 3 ∧
      (rowsData snapshot).entries.val.length = snapshot.entry_count.val := by
  refine ⟨by simp [rowsData], ?_⟩
  simp only [rowsData, prefixSlice, List.length_take]
  exact Nat.min_eq_left (by simpa using (snapshot_counts owner snapshot valid).1)

theorem rows_header (owner : Owner) (snapshot : Snapshot) (valid : SnapshotValid owner snapshot)
    (world : Nat) (inside : world < 3) :
    (Intuit.Rows.header (rowsData snapshot) world).«end».val = prefixSum snapshot.«record» (world + 1) ∧
      (Intuit.Rows.header (rowsData snapshot) world).exhausted = exhausted snapshot.«record» world :=
  valid.rows.2.1 world inside

theorem rows_boundary (owner : Owner) (snapshot : Snapshot) (valid : SnapshotValid owner snapshot)
    (world : Nat) (inside : world ≤ 3) :
    (Intuit.Rows.boundary (rowsData snapshot) world).val = prefixSum snapshot.«record» world := by
  unfold Intuit.Rows.boundary
  by_cases zero : world = 0
  · simp [zero, prefixSum]
  · rw [if_neg zero]
    have header := (rows_header owner snapshot valid (world - 1) (by omega)).1
    have same : world - 1 + 1 = world := by omega
    simpa only [same] using header

theorem rows_entry (owner : Owner) (snapshot : Snapshot) (valid : SnapshotValid owner snapshot)
    (world index : Nat) (inside : world < 3) (active : index < cursor snapshot.«record» world) :
    (rowsData snapshot).entries.val.getD (prefixSum snapshot.«record» world + index) none =
      slot snapshot.source world index := by
  have endBound := prefixSum_mono snapshot.«record» (by omega : world + 1 ≤ 3)
  have positionBound : prefixSum snapshot.«record» world + index < snapshot.entry_count.val := by
    have cutoff : prefixSum snapshot.«record» (world + 1) ≤ snapshot.entry_count.val := by
      rw [valid.rows.1]
      exact endBound
    simp only [prefixSum] at cutoff
    omega
  have content := valid.rows.2.2.2.1 world inside index active
  simpa only [rowsData, prefixSlice, List.getD, List.getElem?_take, if_pos positionBound] using content

private theorem prefix_coordinate (record : Record) (worlds position : Nat)
    (inside : position < prefixSum record worlds) :
    ∃ world, world < worlds ∧ ∃ index, index < cursor record world ∧ position = prefixSum record world + index := by
  induction worlds with
  | zero => simp [prefixSum] at inside
  | succ worlds ih =>
    by_cases earlier : position < prefixSum record worlds
    · obtain ⟨world, bound, index, active, coordinate⟩ := ih earlier
      exact ⟨world, by omega, index, active, coordinate⟩
    · exact ⟨worlds, by omega, position - prefixSum record worlds,
        by simp only [prefixSum] at inside; omega, by omega⟩

theorem rows_valid (owner : Owner) (snapshot : Snapshot) (valid : SnapshotValid owner snapshot) :
    Intuit.Rows.Valid (rowsData snapshot) := by
  have shape := rows_shape owner snapshot valid
  refine ⟨?_, ?_, ?_⟩
  · intro world inside
    have worldInside : world < 3 := by simpa only [shape.1] using inside
    dsimp only [Intuit.Rows.PrefixAt]
    rw [rows_boundary owner snapshot valid world (by omega),
      (rows_header owner snapshot valid world worldInside).1, shape.2, valid.rows.1]
    exact ⟨prefixSum_mono snapshot.«record» (by omega), prefixSum_mono snapshot.«record» (by omega)⟩
  · rw [shape.1, rows_boundary owner snapshot valid 3 (by decide), shape.2, valid.rows.1]
  · intro position inside raw entry
    have positionBound : position < prefixSum snapshot.«record» 3 := by
      rw [shape.2, valid.rows.1] at inside
      exact inside
    obtain ⟨world, worldInside, index, active, coordinate⟩ := prefix_coordinate snapshot.«record» 3 position positionBound
    have sourceValid : SourceValid snapshot.source := by rw [valid.source]; exact valid.valid.1
    have recorded : RecordValid snapshot.source snapshot.«record» := by rw [valid.source, valid.record]; exact valid.valid.2
    have row := sourceValid world worldInside
    rw [coordinate, rows_entry owner snapshot valid world index worldInside active] at entry
    rw [shape.1]
    exact (row.2 index (by have := (recorded world worldInside).1; omega) raw entry).1

theorem rows_length (owner : Owner) (snapshot : Snapshot) (valid : SnapshotValid owner snapshot)
    (world : Nat) (inside : world < 3) :
    Intuit.Rows.length (rowsData snapshot) world = cursor snapshot.«record» world := by
  rw [Intuit.Rows.length, (rows_header owner snapshot valid world inside).1,
    rows_boundary owner snapshot valid world (by omega), prefixSum]
  omega

theorem rows_slot (owner : Owner) (snapshot : Snapshot) (valid : SnapshotValid owner snapshot)
    (world : Fin (rowsData snapshot).prefixes.val.length)
    (index : Fin (Intuit.Rows.length (rowsData snapshot) world.val)) :
    ((Intuit.Rows.semantic (rowsData snapshot) (rows_valid owner snapshot valid) world).slots[index.val]'
      (by rw [Intuit.Rows.semantic_length]; exact index.isLt)).map Fin.val =
      (slot snapshot.source world.val index.val).map UScalar.val := by
  have inside : world.val < 3 := by simpa only [(rows_shape owner snapshot valid).1] using world.isLt
  have active : index.val < cursor snapshot.«record» world.val := by
    simpa only [rows_length owner snapshot valid world.val inside] using index.isLt
  rw [Intuit.Rows.semantic_slot, rows_boundary owner snapshot valid world.val (by omega),
    rows_entry owner snapshot valid world.val index.val inside active]

structure QueryBinding (owner : Owner) (captured : Snapshot) (subject : intuit.frontier.FrontierQuery) : Prop where
  snapshot : SnapshotValid owner captured
  checked : Intuit.Frontier.Query.Valid subject
  rows : subject.observation.reachability.rows = rowsData captured
  atoms : subject.observation.atoms = 1#usize
  values : subject.observation.values = Array.to_slice captured.values
  formula_atoms : subject.query.formula.atoms = 1#usize
  nodes : subject.query.formula.nodes = Array.to_slice captured.nodes
  root : subject.query.world = 0#usize
  cells : subject.query.cells = 3#usize
  worlds : subject.query.model.frame.worlds = 3#usize
  model_atoms : subject.query.model.atoms = 1#usize
  model_values : subject.query.model.values = Array.to_slice captured.values

theorem query_binding_of_calls (owner : Owner) (snapshot : Snapshot) (valid : SnapshotValid owner snapshot)
    (limits : intuit.error.Limits) (storage updated : Slice Bool) (rows : intuit.rows.Rows)
    (closure : intuit.reachability.Reachability) (observation : intuit.presentation.Presentation)
    (formula : intuit.formula.Formula) (subject : intuit.frontier.FrontierQuery)
    (rowsCall : intuit.rows.Rows.new (Array.to_slice snapshot.prefixes)
      (prefixSlice snapshot.entries snapshot.entry_count) limits = ok (.Ok rows))
    (reachCall : intuit.reachability.Rows.reachability rows storage limits = ok (.Ok closure, updated))
    (valuationCall : intuit.presentation.Reachability.with_valuation closure 1#usize
      (Array.to_slice snapshot.values) limits = ok (.Ok observation))
    (formulaCall : intuit.formula.Formula.new 1#usize (Array.to_slice snapshot.nodes) limits = ok (.Ok formula))
    (queryCall : intuit.frontier.Presentation.frontier_query observation formula 0#usize = ok (.Ok subject)) :
    QueryBinding owner snapshot subject ∧ subject.query.model.frame.access.val = updated.val.take 9 := by
  have rowsSame : rows = rowsData snapshot :=
    (Intuit.Rows.new_eq_ok_iff _ _ limits rows).mp rowsCall |>.1
  subst rows
  have built := Intuit.Reachability.Construction.built_of_success (rowsData snapshot)
    (rows_valid owner snapshot valid) storage limits closure updated reachCall
  obtain ⟨closureRows, selfBuilt⟩ := Intuit.Presentation.built_self built
  obtain ⟨valuationResult, valuationRun, valuationChecked⟩ :=
    Intuit.Presentation.construct closure closureRows selfBuilt 1#usize (Array.to_slice snapshot.values) limits
  have valuationSame : valuationResult = .Ok observation := Result.ok.inj (valuationRun.symm.trans valuationCall)
  subst valuationResult
  obtain ⟨observationSame, observationValid, _⟩ := valuationChecked
  obtain ⟨formulaSame, formulaReady⟩ := (Intuit.Formula.new_eq_ok_iff _ _ limits formula).mp formulaCall
  have formulaValid : Intuit.Formula.Valid formula.atoms.val formula.nodes := by
    simpa only [formulaSame] using formulaReady.2.2.2.1
  have nonempty : formula.nodes.val.length ≠ 0 := by
    simpa only [formulaSame] using formulaReady.2.2.1
  obtain ⟨subjectObservation, queryMatches, subjectValid⟩ :=
    Intuit.Frontier.Query.valid_of_construction observation observationValid formula formulaValid nonempty
      0#usize subject queryCall
  have worlds : closure.frame.worlds = 3#usize := by
    apply UScalar.eq_of_val_eq
    simpa [Slice.len, (rows_shape owner snapshot valid).1] using
      congrArg UScalar.val built.worlds
  have nodesShape : formula.nodes.val.length = 1 := by
    simp [formulaSame, valid.nodes, Array.to_slice]
  have cells : subject.query.cells = 3#usize := by
    apply UScalar.eq_of_val_eq
    simpa only [observationSame, Intuit.Presentation.rawModel, worlds, nodesShape,
      UScalar.ofNatCore_val_eq, Nat.one_mul] using queryMatches.2.2.2
  refine ⟨⟨valid, subjectValid, ?_, ?_, ?_, ?_, ?_, queryMatches.2.2.1, cells, ?_, ?_, ?_⟩, ?_⟩
  · simpa only [subjectObservation, observationSame] using built.rows
  · simp only [subjectObservation, observationSame]
  · simp only [subjectObservation, observationSame]
  · simp only [queryMatches.2.1, formulaSame]
  · simp only [queryMatches.2.1, formulaSame]
  · simp only [queryMatches.1, observationSame, Intuit.Presentation.rawModel, worlds]
  · simp only [queryMatches.1, observationSame, Intuit.Presentation.rawModel]
  · simp only [queryMatches.1, observationSame, Intuit.Presentation.rawModel]
  · simpa only [queryMatches.1, observationSame, Intuit.Presentation.rawModel,
      (rows_shape owner snapshot valid).1, Nat.reduceMul] using built.storage

theorem query_access_shape (owner : Owner) (snapshot : Snapshot) (subject : intuit.frontier.FrontierQuery)
    (binding : QueryBinding owner snapshot subject) : subject.query.model.frame.access.val.length = 9 := by
  have shape := binding.checked.observation.model.1.1
  rw [← binding.checked.model] at shape
  simpa only [binding.worlds, UScalar.ofNatCore_val_eq, Nat.reduceMul] using shape

theorem query_binding_of_history_calls (owner : Owner) (count : Nat) (receipts : List Receipt)
    (history : History owner count receipts) (policy : Plan) (snapshot : Snapshot)
    (snapshotCall : rows_snapshot ⟨owner⟩ policy = ok snapshot)
    (limits : intuit.error.Limits) (storage updated : Slice Bool) (rows : intuit.rows.Rows)
    (closure : intuit.reachability.Reachability) (observation : intuit.presentation.Presentation)
    (formula : intuit.formula.Formula) (subject : intuit.frontier.FrontierQuery)
    (rowsCall : intuit.rows.Rows.new (Array.to_slice snapshot.prefixes)
      (prefixSlice snapshot.entries snapshot.entry_count) limits = ok (.Ok rows))
    (reachCall : intuit.reachability.Rows.reachability rows storage limits = ok (.Ok closure, updated))
    (valuationCall : intuit.presentation.Reachability.with_valuation closure 1#usize
      (Array.to_slice snapshot.values) limits = ok (.Ok observation))
    (formulaCall : intuit.formula.Formula.new 1#usize (Array.to_slice snapshot.nodes) limits = ok (.Ok formula))
    (queryCall : intuit.frontier.Presentation.frontier_query observation formula 0#usize = ok (.Ok subject)) :
    QueryBinding owner snapshot subject ∧ subject.query.model.frame.access.val = updated.val.take 9 :=
  query_binding_of_calls owner snapshot (snapshot_history owner count receipts history policy snapshot snapshotCall).1
    limits storage updated rows closure observation formula subject rowsCall reachCall valuationCall formulaCall queryCall

open MinervaOrder MinervaOrder.Intuitionistic

def queryModelValid {owner : Owner} {snapshot : Snapshot} {subject : intuit.frontier.FrontierQuery}
    (binding : QueryBinding owner snapshot subject) : Intuit.Model.Valid subject.query.model := by
  rw [binding.checked.model]
  exact binding.checked.observation.model

def canonicalPresentation {owner : Owner} {snapshot : Snapshot} {subject : intuit.frontier.FrontierQuery}
    (binding : QueryBinding owner snapshot subject) : Intuit.Completion.Presentation subject.query.model
      (queryModelValid binding) := by
  rcases subject with ⟨observation, ⟨model, formula, root, cells⟩⟩
  have same := binding.checked.model
  change model = Intuit.Presentation.rawModel observation at same
  subst model
  exact Intuit.Presentation.semantic binding.checked.observation

private theorem canonical_mem {owner : Owner} {snapshot : Snapshot} {subject : intuit.frontier.FrontierQuery}
    (binding : QueryBinding owner snapshot subject) (world target : Fin subject.query.model.frame.worlds.val) :
    some target ∈ ((canonicalPresentation binding).rows world).slots ↔
      ∃ (position : Nat) (raw : Std.Usize),
        (Intuit.Rows.boundary subject.observation.reachability.rows world.val).val ≤ position ∧
        position < (Intuit.Rows.header subject.observation.reachability.rows world.val).«end».val ∧
        subject.observation.reachability.rows.entries.val.getD position none = some raw ∧ raw.val = target.val := by
  rcases subject with ⟨observation, ⟨model, formula, root, cells⟩⟩
  have same := binding.checked.model
  change model = Intuit.Presentation.rawModel observation at same
  subst model
  exact Intuit.Presentation.semantic_mem_iff binding.checked.observation world target

private theorem canonical_closed {owner : Owner} {snapshot : Snapshot} {subject : intuit.frontier.FrontierQuery}
    (binding : QueryBinding owner snapshot subject) (world : Fin subject.query.model.frame.worlds.val) :
    ((canonicalPresentation binding).rows world).closed =
      (Intuit.Rows.header subject.observation.reachability.rows world.val).exhausted := by
  rcases subject with ⟨observation, ⟨model, formula, root, cells⟩⟩
  have same := binding.checked.model
  change model = Intuit.Presentation.rawModel observation at same
  subst model
  exact Intuit.Presentation.semantic_closed binding.checked.observation world

theorem recorded_step_iff {owner : Owner} {snapshot : Snapshot} {subject : intuit.frontier.FrontierQuery}
    (binding : QueryBinding owner snapshot subject) (world target : Fin subject.query.model.frame.worlds.val) :
    (canonicalPresentation binding).system.step world () target ↔
      ∃ index, index < cursor snapshot.«record» world.val ∧ ∃ raw,
        slot snapshot.source world.val index = some raw ∧ raw.val = target.val := by
  have inside : world.val < 3 := by simpa only [binding.worlds, UScalar.ofNatCore_val_eq] using world.isLt
  change some target ∈ ((canonicalPresentation binding).rows world).slots ↔ _
  rw [canonical_mem binding world target, binding.rows,
    rows_boundary owner snapshot binding.snapshot world.val (by omega),
    (rows_header owner snapshot binding.snapshot world.val inside).1]
  constructor
  · rintro ⟨position, raw, lower, upper, entry, same⟩
    have active : position - prefixSum snapshot.«record» world.val < cursor snapshot.«record» world.val := by
      simp only [prefixSum] at upper
      omega
    have coordinate : prefixSum snapshot.«record» world.val +
        (position - prefixSum snapshot.«record» world.val) = position := by omega
    refine ⟨_, active, raw, ?_, same⟩
    rw [← coordinate, rows_entry owner snapshot binding.snapshot world.val _ inside active] at entry
    exact entry
  · rintro ⟨index, active, raw, entry, same⟩
    refine ⟨prefixSum snapshot.«record» world.val + index, raw, by omega, ?_, ?_, same⟩
    · simp only [prefixSum]
      omega
    · rw [rows_entry owner snapshot binding.snapshot world.val index inside active]
      exact entry

def sourceSystem (source : Source) (worlds : Nat) : Spine.LTS (Fin worlds) Unit where
  step world _ target := ∃ index, index < length source world.val ∧ ∃ raw,
    slot source world.val index = some raw ∧ raw.val = target.val

theorem source_persistent (source : Source) (valid : SourceValid source) (worlds : Nat) (shape : worlds = 3) :
    (sourceSystem source worlds).Persistent (fun world => value source world.val = true) := by
  intro start target reachable forced
  induction reachable with
  | refl => exact forced
  | @tail world target before move ih =>
    obtain ⟨label, index, active, raw, entry, same⟩ := move
    have inside : world.val < 3 := by simpa only [shape] using world.isLt
    have persistent := ((valid world.val inside).2 index active raw entry).2 ih
    simpa only [same] using persistent

def sourceModel (source : Source) (valid : SourceValid source) (worlds atoms : Nat) (shape : worlds = 3) :
    Model (SpineFrame.World (sourceSystem source worlds)) (Fin atoms) :=
  SpineFrame.model (sourceSystem source worlds) (fun _ world => value source world.val = true)
    (fun _ => source_persistent source valid worlds shape)

theorem source_closed_cover {owner : Owner} {snapshot : Snapshot} {subject : intuit.frontier.FrontierQuery}
    (count : Nat) (receipts : List Receipt) (history : History owner count receipts)
    (binding : QueryBinding owner snapshot subject) (world target : Fin subject.query.model.frame.worlds.val)
    (closed : ((canonicalPresentation binding).rows world).closed = true)
    (step : (sourceSystem owner.source subject.query.model.frame.worlds.val).step world () target) :
    (canonicalPresentation binding).system.step world () target ∧
      ∃ receipt ∈ receipts, receipt.source = owner.source ∧ receipt.action.source.val = world.val ∧
        receipt.action.next_slot.val = length owner.source world.val ∧ receipt.observation = .End := by
  have inside : world.val < 3 := by simpa only [binding.worlds, UScalar.ofNatCore_val_eq] using world.isLt
  have ended : exhausted owner.«record» world.val = true := by
    rw [canonical_closed binding world, binding.rows,
      (rows_header owner snapshot binding.snapshot world.val inside).2, binding.snapshot.record] at closed
    exact closed
  have complete := ((history_valid owner count receipts history).2 world.val inside).2 ended
  obtain ⟨index, active, raw, entry, same⟩ := step
  refine ⟨(recorded_step_iff binding world target).mpr ⟨index, ?_, raw, ?_, same⟩,
    history_end_coordinate owner count receipts history world.val inside ended⟩
  · rw [binding.snapshot.record, complete]
    exact active
  · rw [binding.snapshot.source]
    exact entry

def sourceCompletion {owner : Owner} {snapshot : Snapshot} {subject : intuit.frontier.FrontierQuery}
    (count : Nat) (receipts : List Receipt) (history : History owner count receipts)
    (binding : QueryBinding owner snapshot subject) :
    Completion (Intuit.Completion.exploration (canonicalPresentation binding)) where
  World := Fin subject.query.model.frame.worlds.val
  system := sourceSystem owner.source subject.query.model.frame.worlds.val
  model := sourceModel owner.source (history_valid owner count receipts history).1
    subject.query.model.frame.worlds.val subject.query.model.atoms.val
    (by simp only [binding.worlds, UScalar.ofNatCore_val_eq])
  embed := Function.Embedding.refl _
  steps := by
    intro world target step
    change (sourceSystem owner.source subject.query.model.frame.worlds.val).step world () target
    obtain ⟨index, active, raw, entry, same⟩ := (recorded_step_iff binding world target).mp step
    have inside : world.val < 3 := by simpa only [binding.worlds, UScalar.ofNatCore_val_eq] using world.isLt
    refine ⟨index, ?_, raw, ?_, same⟩
    · have upper := ((history_valid owner count receipts history).2 world.val inside).1
      rw [binding.snapshot.record] at active
      omega
    · rw [binding.snapshot.source] at entry
      exact entry
  atoms := by
    intro world atom
    change value owner.source world.val = true ↔ Intuit.Model.value subject.query.model world.val atom.val = true
    have atomBound : atom.val < 1 := by simpa only [binding.model_atoms, UScalar.ofNatCore_val_eq] using atom.isLt
    have zero : atom.val = 0 := by omega
    simp only [Intuit.Model.value, binding.model_values, Array.to_slice, binding.snapshot.values,
      binding.model_atoms, UScalar.ofNatCore_val_eq, zero, Nat.mul_one, Nat.add_zero, value]
  closed := by
    intro world closed target step
    exact ⟨target, (source_closed_cover count receipts history binding world target closed step).1, rfl⟩

def atomZero {owner : Owner} {snapshot : Snapshot} {subject : intuit.frontier.FrontierQuery}
    (binding : QueryBinding owner snapshot subject) : Fin subject.query.model.atoms.val :=
  ⟨0, by simp only [binding.model_atoms, UScalar.ofNatCore_val_eq]; omega⟩

theorem root_formula {owner : Owner} {snapshot : Snapshot} {subject : intuit.frontier.FrontierQuery}
    (binding : QueryBinding owner snapshot subject) :
    Intuit.Evaluation.rootFormula binding.checked.query.subject = .atom (atomZero binding) := by
  have contents : subject.query.formula.nodes.val = [intuit.formula.Node.Atom 0#usize] := by
    simp [binding.nodes, binding.snapshot.nodes, Array.to_slice, Array.make]
  rcases subject with ⟨observation, ⟨model, ⟨atoms, ⟨nodes, bound⟩⟩, world, cells⟩⟩
  dsimp only at contents
  subst nodes
  simp [Intuit.Evaluation.rootFormula, Intuit.Evaluation.root, Intuit.Formula.program,
    Intuit.Formula.instruction, Finite.Program.formulas, Finite.Instruction.formula, atomZero]
  have lastZero : (0 : Fin 1) = Fin.last 0 := rfl
  rw [lastZero, Fin.lastCases_last]

theorem recorded_reach_source {owner : Owner} {snapshot : Snapshot} {subject : intuit.frontier.FrontierQuery}
    (count : Nat) (receipts : List Receipt) (history : History owner count receipts)
    (binding : QueryBinding owner snapshot subject) (world target : Fin subject.query.model.frame.worlds.val)
    (reachable : (canonicalPresentation binding).system.Reach world target) :
    (sourceSystem owner.source subject.query.model.frame.worlds.val).Reach world target :=
  (sourceCompletion count receipts history binding).reach reachable

theorem root_reach_source {owner : Owner} {snapshot : Snapshot} {subject : intuit.frontier.FrontierQuery}
    (count : Nat) (receipts : List Receipt) (history : History owner count receipts)
    (binding : QueryBinding owner snapshot subject) (target : Fin subject.query.model.frame.worlds.val)
    (accessible : subject.query.model.frame.access.val.getD target.val false = true) :
    (sourceSystem owner.source subject.query.model.frame.worlds.val).Reach
      ⟨0, by simp only [binding.worlds, UScalar.ofNatCore_val_eq]; omega⟩ target := by
  apply recorded_reach_source count receipts history binding
  apply ((canonicalPresentation binding).access_iff_reach _ _).mp
  change Intuit.Frame.access subject.query.model.frame 0 target.val = true
  simpa only [Intuit.Frame.access, Nat.zero_mul, Nat.zero_add] using accessible

theorem reached_source {owner : Owner} {snapshot : Snapshot} {subject : intuit.frontier.FrontierQuery}
    (count : Nat) (receipts : List Receipt) (history : History owner count receipts)
    (binding : QueryBinding owner snapshot subject) (target : Fin subject.query.model.frame.worlds.val)
    (accessible : subject.query.model.frame.access.val.getD target.val false = true)
    (forced : snapshot.values.val.getD target.val false = true) :
    (sourceSystem owner.source subject.query.model.frame.worlds.val).Reach
      ⟨0, by simp only [binding.worlds, UScalar.ofNatCore_val_eq]; omega⟩ target ∧
      (sourceCompletion count receipts history binding).model.Forces ⟨target⟩ (.atom (atomZero binding)) := by
  refine ⟨root_reach_source count receipts history binding target accessible, ?_⟩
  change value owner.source target.val = true
  simpa only [binding.snapshot.values, value] using forced

theorem closed_cone_of_call {owner : Owner} {snapshot : Snapshot} {subject : intuit.frontier.FrontierQuery}
    (binding : QueryBinding owner snapshot subject) (limits : intuit.error.Limits) (cone : intuit.reachability.ClosedCone)
    (checked : intuit.reachability.Reachability.closed_cone subject.observation.reachability 0#usize limits =
      ok (.Ok (some cone))) :
    (canonicalPresentation binding).closedCone
      ⟨subject.query.world.val, binding.checked.query.subject.world⟩ = true := by
  rcases subject with ⟨observation, ⟨model, formula, world, cells⟩⟩
  have same := binding.checked.model
  change model = Intuit.Presentation.rawModel observation at same
  subst model
  obtain ⟨_, _, _, inside, closed⟩ :=
    (binding.checked.observation.built.closed_cone_some_iff 0#usize limits cone).mp checked
  have rootSame : (⟨world.val, binding.checked.query.subject.world⟩ : Fin observation.reachability.frame.worlds.val) =
      ⟨0#usize.val, inside⟩ := Fin.ext (congrArg UScalar.val binding.root)
  change (binding.checked.observation.built.presentation).closedCone
    ⟨world.val, binding.checked.query.subject.world⟩ = true
  simpa only [rootSame] using closed

theorem closed_cone_transfer {owner : Owner} {snapshot : Snapshot} {subject : intuit.frontier.FrontierQuery}
    (count : Nat) (receipts : List Receipt) (history : History owner count receipts)
    (binding : QueryBinding owner snapshot subject)
    (closed : (canonicalPresentation binding).closedCone
      ⟨subject.query.world.val, binding.checked.query.subject.world⟩ = true)
    (target : Fin subject.query.model.frame.worlds.val)
    (reachable : (sourceSystem owner.source subject.query.model.frame.worlds.val).Reach
      ⟨subject.query.world.val, binding.checked.query.subject.world⟩ target) :
    (canonicalPresentation binding).system.Reach
      ⟨subject.query.world.val, binding.checked.query.subject.world⟩ target ∧
      ∃ receipt ∈ receipts, receipt.source = owner.source ∧ receipt.action.source.val = target.val ∧
        receipt.action.next_slot.val = length owner.source target.val ∧ receipt.observation = .End := by
  let completion := sourceCompletion count receipts history binding
  have closedCone := ((canonicalPresentation binding).closedCone_iff
    (Intuit.Model.semantic subject.query.model (queryModelValid binding)) _).mp closed
  obtain ⟨known, recorded, same⟩ := completion.lift_future closedCone reachable
  have identical : known = target := same
  subst known
  have ended := closedCone target recorded
  have inside : target.val < 3 := by simpa only [binding.worlds, UScalar.ofNatCore_val_eq] using target.isLt
  change ((canonicalPresentation binding).rows target).closed = true at ended
  rw [canonical_closed binding target, binding.rows,
    (rows_header owner snapshot binding.snapshot target.val inside).2, binding.snapshot.record] at ended
  exact ⟨recorded, history_end_coordinate owner count receipts history target.val inside ended⟩

theorem complete_absent_source {owner : Owner} {snapshot : Snapshot} {subject : intuit.frontier.FrontierQuery}
    (count : Nat) (receipts : List Receipt) (history : History owner count receipts)
    (binding : QueryBinding owner snapshot subject) (closureLimits evaluationLimits : intuit.error.Limits)
    (cone : intuit.reachability.ClosedCone) (scratch updated : Slice Bool) (judgement : intuit.evaluate.Judgement)
    (coneCall : intuit.reachability.Reachability.closed_cone subject.observation.reachability 0#usize closureLimits =
      ok (.Ok (some cone)))
    (evaluationCall : intuit.evaluate.Query.evaluate subject.query scratch evaluationLimits = ok (.Ok judgement, updated))
    (negative : judgement.truth = .NegationForced) :
    (sourceCompletion count receipts history binding).model.Forces
      ⟨⟨subject.query.world.val, binding.checked.query.subject.world⟩⟩ (Formula.atom (atomZero binding)).neg ∧
      ∀ target : Fin subject.query.model.frame.worlds.val,
        (sourceSystem owner.source subject.query.model.frame.worlds.val).Reach
          ⟨subject.query.world.val, binding.checked.query.subject.world⟩ target → value owner.source target.val = false := by
  have closed := closed_cone_of_call binding closureLimits cone coneCall
  have truth := (Intuit.Completion.evaluate_closed subject.query (queryModelValid binding) binding.checked.query
    (canonicalPresentation binding) closed scratch evaluationLimits judgement updated evaluationCall).2.2.2
      (sourceCompletion count receipts history binding)
  rw [negative, root_formula binding] at truth
  refine ⟨truth, ?_⟩
  intro target reachable
  apply Bool.eq_false_iff.mpr
  intro positive
  exact truth ⟨target⟩ reachable positive

theorem complete_absent_of_history_calls (owner : Owner) (count : Nat) (receipts : List Receipt)
    (history : History owner count receipts) (policy : Plan) (snapshot : Snapshot)
    (snapshotCall : rows_snapshot ⟨owner⟩ policy = ok snapshot)
    (limits closureLimits evaluationLimits : intuit.error.Limits) (storage closureUpdated scratch evaluationUpdated : Slice Bool)
    (rows : intuit.rows.Rows) (closure : intuit.reachability.Reachability) (observation : intuit.presentation.Presentation)
    (formula : intuit.formula.Formula) (subject : intuit.frontier.FrontierQuery)
    (cone : intuit.reachability.ClosedCone) (judgement : intuit.evaluate.Judgement)
    (rowsCall : intuit.rows.Rows.new (Array.to_slice snapshot.prefixes)
      (prefixSlice snapshot.entries snapshot.entry_count) limits = ok (.Ok rows))
    (reachCall : intuit.reachability.Rows.reachability rows storage limits = ok (.Ok closure, closureUpdated))
    (valuationCall : intuit.presentation.Reachability.with_valuation closure 1#usize
      (Array.to_slice snapshot.values) limits = ok (.Ok observation))
    (formulaCall : intuit.formula.Formula.new 1#usize (Array.to_slice snapshot.nodes) limits = ok (.Ok formula))
    (queryCall : intuit.frontier.Presentation.frontier_query observation formula 0#usize = ok (.Ok subject))
    (coneCall : intuit.reachability.Reachability.closed_cone subject.observation.reachability 0#usize closureLimits =
      ok (.Ok (some cone)))
    (evaluationCall : intuit.evaluate.Query.evaluate subject.query scratch evaluationLimits = ok (.Ok judgement, evaluationUpdated))
    (negative : judgement.truth = .NegationForced) :
    ∃ binding : QueryBinding owner snapshot subject,
      (sourceCompletion count receipts history binding).model.Forces
        ⟨⟨subject.query.world.val, binding.checked.query.subject.world⟩⟩ (Formula.atom (atomZero binding)).neg ∧
      ∀ target : Fin subject.query.model.frame.worlds.val,
        (sourceSystem owner.source subject.query.model.frame.worlds.val).Reach
          ⟨subject.query.world.val, binding.checked.query.subject.world⟩ target → value owner.source target.val = false := by
  have binding := (query_binding_of_history_calls owner count receipts history policy snapshot snapshotCall
    limits storage closureUpdated rows closure observation formula subject rowsCall reachCall valuationCall formulaCall queryCall).1
  exact ⟨binding, complete_absent_source count receipts history binding closureLimits evaluationLimits cone scratch
    evaluationUpdated judgement coneCall evaluationCall negative⟩

end Minerva.Verification.Intuitif.RecordedRows.Presentation

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Presentation.recorded_reachable_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Presentation.recorded_reachable_total

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Presentation.prefixSum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Presentation.prefixSum

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Presentation.prefixSum_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Presentation.prefixSum_bound

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Presentation.offer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Presentation.offer

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Presentation.offerRows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Presentation.offerRows

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Presentation.RowsProjected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Presentation.RowsProjected

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Presentation.OffersProjected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Presentation.OffersProjected

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Presentation.SnapshotValid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Presentation.SnapshotValid

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Presentation.snapshot_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Presentation.snapshot_new

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Presentation.snapshot_valid_of_new' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Presentation.snapshot_valid_of_new

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Presentation.snapshot_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Presentation.snapshot_history

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Presentation.snapshot_counts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Presentation.snapshot_counts

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Presentation.prefixSlice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Presentation.prefixSlice

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Presentation.rowsData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Presentation.rowsData

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Presentation.snapshot_entries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Presentation.snapshot_entries

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Presentation.snapshot_probes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Presentation.snapshot_probes

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Presentation.snapshot_actions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Presentation.snapshot_actions

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Presentation.snapshot_profiles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Presentation.snapshot_profiles

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Presentation.offer_eligible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Presentation.offer_eligible

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Presentation.source_agrees' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Presentation.source_agrees

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Presentation.matches_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Presentation.matches_owner

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Presentation.snapshot_valid_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Presentation.snapshot_valid_transport

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Presentation.matches_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Presentation.matches_total

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Presentation.rows_shape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Presentation.rows_shape

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Presentation.rows_header' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Presentation.rows_header

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Presentation.rows_boundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Presentation.rows_boundary

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Presentation.rows_entry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Presentation.rows_entry

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Presentation.rows_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Presentation.rows_valid

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Presentation.rows_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Presentation.rows_length

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Presentation.rows_slot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Presentation.rows_slot

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Presentation.QueryBinding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Presentation.QueryBinding

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Presentation.query_binding_of_calls' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Presentation.query_binding_of_calls

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Presentation.query_access_shape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Presentation.query_access_shape

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Presentation.query_binding_of_history_calls' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Presentation.query_binding_of_history_calls

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Presentation.queryModelValid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Presentation.queryModelValid

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Presentation.canonicalPresentation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Presentation.canonicalPresentation

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Presentation.recorded_step_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Presentation.recorded_step_iff

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Presentation.sourceSystem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Presentation.sourceSystem

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Presentation.source_persistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Presentation.source_persistent

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Presentation.sourceModel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Presentation.sourceModel

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Presentation.source_closed_cover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Presentation.source_closed_cover

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Presentation.sourceCompletion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Presentation.sourceCompletion

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Presentation.atomZero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Presentation.atomZero

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Presentation.root_formula' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Presentation.root_formula

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Presentation.recorded_reach_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Presentation.recorded_reach_source

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Presentation.root_reach_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Presentation.root_reach_source

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Presentation.reached_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Presentation.reached_source

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Presentation.closed_cone_of_call' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Presentation.closed_cone_of_call

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Presentation.closed_cone_transfer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Presentation.closed_cone_transfer

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Presentation.complete_absent_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Presentation.complete_absent_source

/-- info: 'Minerva.Verification.Intuitif.RecordedRows.Presentation.complete_absent_of_history_calls' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.RecordedRows.Presentation.complete_absent_of_history_calls
