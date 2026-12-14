/- The source coalescer produces bounded fragments from an owned slot sequence. -/
import EpochBasis.FragmentSequence
import EpochBasis.ArenaBuilder

open Aeneas Aeneas.Std Result ControlFlow Error WP
open minerva

namespace EpochBasis.FragmentConstruction

abbrev Fragment := SlotBuffers.Fragment
abbrev Slot := SlotBuffers.Slot
abbrev Fragments := alloc.vec.Vec Fragment
abbrev Slots := alloc.vec.Vec Slot
abbrev Iterator := alloc.vec.into_iter.IntoIter Slot

def Valid (frags : List Fragment) : Prop := ∀ fragment ∈ frags, FragmentMasks.Valid fragment

/-- Mutable last-element access retains the prefix and writes back only its borrowed slot. -/
theorem last_mut_snoc {T : Type} (before : List T) (last : T)
    (bound : (before ++ [last]).length ≤ Std.Usize.max) :
    core.slice.Slice.last_mut (⟨before ++ [last], bound⟩ : Slice T) =
      ok (some last, fun replacement =>
        (⟨before ++ [replacement.getD last], by simpa using bound⟩ : Slice T)) := by
  simp only [core.slice.Slice.last_mut, List.getLast?_append, List.getLast?_singleton]
  apply congrArg Result.ok
  apply congrArg (fun back => (some last, back))
  funext replacement
  cases replacement <;> apply Subtype.ext <;>
    simp [Slice.setAtNat, List.set_append_right]

/-- Empty access cannot create a slot through its writeback continuation. -/
theorem last_mut_empty {T : Type} :
    core.slice.Slice.last_mut (⟨[], by simp⟩ : Slice T) =
      ok (none, fun _ => (⟨[], by simp⟩ : Slice T)) := by
  simp only [core.slice.Slice.last_mut, List.getLast?_nil]
  apply congrArg Result.ok
  apply congrArg (fun back => (none, back))
  funext replacement
  cases replacement <;> rfl

theorem Valid.length_le_slots {frags : List Fragment} (valid : Valid frags) :
    frags.length ≤ ArenaRefresh.leafSlots frags := by
  induction frags with
  | nil => simp [ArenaRefresh.leafSlots]
  | cons first rest ih =>
      have positive := (valid first (by simp)).nonempty
      have tail := ih (fun fragment member => valid fragment (by simp [member]))
      simp only [List.length_cons, ArenaRefresh.leafSlots, List.map_cons, List.sum_cons] at *
      omega

private theorem append_valid {before : List Fragment} {last : Fragment}
    (valid : Valid before) (lastValid : FragmentMasks.Valid last) : Valid (before ++ [last]) := by
  intro fragment member
  rcases List.mem_append.mp member with before | final
  · exact valid fragment before
  · simpa using (List.mem_singleton.mp final) ▸ lastValid

private theorem push_spec (frags : Fragments) (slot : Slot) (valid : Valid frags.val)
    (fits : ArenaRefresh.leafSlots frags.val + 1 ≤ Std.Usize.max) :
    (do
      let fragment ← metis.rhapsody.thread.arena.model.Fragment.single slot.1 slot.2
      alloc.vec.Vec.push frags fragment)
      ⦃ after => Valid after.val ∧
        ArenaRefresh.leafSlots after.val = ArenaRefresh.leafSlots frags.val + 1 ∧
        after.val.flatMap SlotBuffers.fragmentSlots =
          frags.val.flatMap SlotBuffers.fragmentSlots ++ [slot] ⦄ := by
  obtain ⟨fragment, created, fragmentValid, width⟩ := WP.spec_imp_exists
    (FragmentMasks.single_spec slot.1 slot.2)
  have length := valid.length_le_slots
  obtain ⟨after, pushed, appended⟩ := WP.spec_imp_exists
    (alloc.vec.Vec.push_spec frags fragment (by omega))
  have singleton := FragmentSequence.single_slots slot.1 slot.2
  rw [created, WP.spec_ok] at singleton
  rw [created, bind_tc_ok, pushed]
  refine ⟨?_, ?_, ?_⟩
  · rw [appended]; exact append_valid valid fragmentValid
  · simp [appended, ArenaRefresh.leafSlots, width]
  · simp [appended, singleton]

private theorem grow_spec (fragment : Fragment) (slot : Slot)
    (valid : FragmentMasks.Valid fragment) (room : fragment.len.val < 64)
    (station : fragment.station = slot.1.station)
    (counter : fragment.base.val.val + fragment.len.val = slot.1.counter.val.val) :
    (do
      let mask ← if slot.2 then do
        let bit ← 1#u64 <<< fragment.len
        ok (fragment.visible ||| bit)
        else ok fragment.visible
      let length ← fragment.len + 1#u8
      ok { fragment with len := length, visible := mask })
      ⦃ after => FragmentMasks.Valid after ∧ after.len.val = fragment.len.val + 1 ∧
        SlotBuffers.fragmentSlots after = SlotBuffers.fragmentSlots fragment ++ [slot] ⦄ := by
  rcases slot with ⟨dot, visible⟩
  obtain ⟨length, added, next⟩ := WP.spec_imp_exists
    (Std.U8.add_spec (x := fragment.len) (y := 1#u8) (by scalar_tac))
  simp only [show (1#u8).val = 1 from rfl] at next
  have shiftWidth : fragment.len.val < UScalarTy.U64.numBits := by
    simpa [UScalarTy.numBits] using room
  simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft,
    shiftWidth]
  split <;> simp only [bind_tc_ok, added, WP.spec_ok]
  · rename_i shown
    subst visible
    exact ⟨valid.extend room length next true, next,
      FragmentSequence.extend_slots fragment valid room length next dot station counter true⟩
  · rename_i hidden
    have invisible : visible = false := by simpa using hidden
    subst visible
    exact ⟨valid.extend room length next false, next,
      FragmentSequence.extend_slots fragment valid room length next dot station counter false⟩

private def StepResult (remaining : List Slot) (slots : Nat) (sequence : List Slot)
    (result : ControlFlow (Iterator × Fragments) Fragments) : Prop :=
  match result with
  | .cont (iter, frags) => iter.val = remaining ∧ Valid frags.val ∧
      ArenaRefresh.leafSlots frags.val = slots + 1 ∧
      frags.val.flatMap SlotBuffers.fragmentSlots = sequence
  | .done _ => False

private theorem push_step (frags : Fragments) (slot : Slot) (iter : Iterator)
    (valid : Valid frags.val) (fits : ArenaRefresh.leafSlots frags.val + 1 ≤ Std.Usize.max) :
    (do
      let fragment ← metis.rhapsody.thread.arena.model.Fragment.single slot.1 slot.2
      let after ← alloc.vec.Vec.push frags fragment
      ok (cont (iter, after))) ⦃ StepResult iter.val (ArenaRefresh.leafSlots frags.val)
        (frags.val.flatMap SlotBuffers.fragmentSlots ++ [slot]) ⦄ := by
  obtain ⟨after, pushed, validAfter, count, sequence⟩ := WP.spec_imp_exists
    (push_spec frags slot valid fits)
  rw [← bind_assoc_eq, pushed]
  exact ⟨rfl, validAfter, count, sequence⟩

private theorem grow_step (before : List Fragment) (last : Fragment) (slot : Slot)
    (iter : Iterator) (capacity : (before ++ [last]).length ≤ Std.Usize.max)
    (valid : Valid (before ++ [last])) (room : last.len.val < 64)
    (station : last.station = slot.1.station)
    (counter : last.base.val.val + last.len.val = slot.1.counter.val.val) :
    (do
      let mask ← if slot.2 then do
        let bit ← 1#u64 <<< last.len
        ok (last.visible ||| bit)
        else ok last.visible
      let length ← last.len + 1#u8
      ok (cont (iter, (⟨before ++ [{ last with len := length, visible := mask }],
        by simpa using capacity⟩ : Fragments))))
      ⦃ StepResult iter.val (ArenaRefresh.leafSlots (before ++ [last]))
        ((before ++ [last]).flatMap SlotBuffers.fragmentSlots ++ [slot]) ⦄ := by
  obtain ⟨grown, built, grownValid, width, sequence⟩ := WP.spec_imp_exists
    (grow_spec last slot (valid last (by simp)) room station counter)
  have updated := congrArg (fun result : Result Fragment => do
    let fragment ← result
    ok (cont (iter, (⟨before ++ [fragment], by simpa using capacity⟩ : Fragments)) :
      ControlFlow (Iterator × Fragments) Fragments)) built
  simp only [bind_assoc_eq, bind_tc_ok] at updated
  erw [updated]
  refine ⟨rfl, append_valid (fun fragment member => valid fragment (by simp [member])) grownValid,
    ?_, ?_⟩
  · simp [ArenaRefresh.leafSlots, width, Nat.add_assoc]
  · simp [sequence, List.append_assoc]

private theorem body_cons_spec (slot : Slot) (remaining : List Slot)
    (iterBound : (slot :: remaining).length ≤ Std.Usize.max) (frags : Fragments)
    (valid : Valid frags.val) (fits : ArenaRefresh.leafSlots frags.val + 1 ≤ Std.Usize.max) :
    metis.rhapsody.thread.arena.fragments_from_slots_loop.body
      (core.iter.traits.iterator.IteratorVecIntoIter Slot) ⟨slot :: remaining, iterBound⟩ frags
      ⦃ StepResult remaining (ArenaRefresh.leafSlots frags.val)
        (frags.val.flatMap SlotBuffers.fragmentSlots ++ [slot]) ⦄ := by
  rcases frags with ⟨fragments, capacity⟩
  simp only at valid fits
  cases lastRead : fragments.getLast? with
  | none =>
      have empty := List.getLast?_eq_none_iff.mp lastRead
      subst fragments
      simp only [metis.rhapsody.thread.arena.fragments_from_slots_loop.body,
        alloc.vec.into_iter.IteratorIntoIter.next,
        alloc.vec.Vec.deref_mut, bind_tc_ok]
      exact push_step ⟨[], capacity⟩ slot ⟨remaining, by simp at iterBound; omega⟩ valid fits
  | some last =>
      obtain ⟨before, parts⟩ := List.getLast?_eq_some_iff.mp lastRead
      subst fragments
      simp only [metis.rhapsody.thread.arena.fragments_from_slots_loop.body,
        alloc.vec.into_iter.IteratorIntoIter.next,
        alloc.vec.Vec.deref_mut, bind_tc_ok]
      dsimp! only
      simp only [lift, bind_tc_ok]
      dsimp! only
      simp only [metis.dot.Dot.impl.station, bind_tc_ok]
      rw [last_mut_snoc]
      erw [bind_tc_ok]
      dsimp! only
      have lastValid := valid last (by simp)
      split
      · rename_i station
        simp only [core.num.nonzero.NonZeroU64NonZeroU64Inner.checked_add,
          metis.dot.Dot.counter_nonzero, bind_tc_ok]
        split
        · rename_i fitsCounter
          simp only [core.option.Option.Insts.CoreCmpPartialEqOption.eq,
            core.num.nonzero.NonZero.Insts.CoreCmpPartialEqNonZero.eq, bind_tc_ok]
          split
          · rename_i sameCounter
            change decide ((_ : Nat) = _) = true at sameCounter
            have counterEq := of_decide_eq_true sameCounter
            simp only [Std.U64.ofNatCore_val_eq, core.convert.num.FromU64U8.from_val_eq]
              at counterEq
            simp only [metis.rhapsody.thread.arena.model.Fragment.slots, bind_tc_ok]
            split
            · rename_i room
              have bounded : last.len.val < 64 := by
                simpa [metis.rhapsody.thread.arena.model.FRAG_CAP, UScalar.lt_equiv] using room
              exact grow_step before last slot ⟨remaining, by simp at iterBound; omega⟩
                capacity valid bounded station counterEq
            · exact push_step ⟨before ++ [last], capacity⟩ slot
                ⟨remaining, by simp at iterBound; omega⟩ valid fits
          · exact push_step ⟨before ++ [last], capacity⟩ slot
              ⟨remaining, by simp at iterBound; omega⟩ valid fits
        · simp only [core.option.Option.Insts.CoreCmpPartialEqOption.eq, bind_tc_ok, Bool.false_eq_true, ↓reduceIte]
          exact push_step ⟨before ++ [last], capacity⟩ slot
            ⟨remaining, by simp at iterBound; omega⟩ valid fits
      · exact push_step ⟨before ++ [last], capacity⟩ slot
          ⟨remaining, by simp at iterBound; omega⟩ valid fits

/-- The remaining input follows the exact expansion of the consumed prefix. -/
theorem loop_spec (iter : Iterator) (frags : Fragments) (valid : Valid frags.val)
    (fits : ArenaRefresh.leafSlots frags.val + iter.val.length ≤ Std.Usize.max) :
    metis.rhapsody.thread.arena.fragments_from_slots_loop
      (core.iter.traits.iterator.IteratorVecIntoIter Slot) iter frags
      ⦃ after => Valid after.val ∧
        ArenaRefresh.leafSlots after.val = ArenaRefresh.leafSlots frags.val + iter.val.length ∧
        after.val.flatMap SlotBuffers.fragmentSlots =
          frags.val.flatMap SlotBuffers.fragmentSlots ++ iter.val ⦄ := by
  unfold metis.rhapsody.thread.arena.fragments_from_slots_loop
  let total := ArenaRefresh.leafSlots frags.val + iter.val.length
  let sequence := frags.val.flatMap SlotBuffers.fragmentSlots ++ iter.val
  apply loop.spec_decr_nat
    (measure := fun state : Iterator × Fragments => state.1.val.length)
    (inv := fun state => Valid state.2.val ∧
      ArenaRefresh.leafSlots state.2.val + state.1.val.length = total ∧
      state.2.val.flatMap SlotBuffers.fragmentSlots ++ state.1.val = sequence)
    (post := fun after : Fragments => Valid after.val ∧ ArenaRefresh.leafSlots after.val = total ∧
      after.val.flatMap SlotBuffers.fragmentSlots = sequence)
  · rintro ⟨⟨remaining, bound⟩, current⟩ ⟨currentValid, count, exact⟩
    dsimp! only
    dsimp only at currentValid count exact
    cases remaining with
    | nil =>
        simpa [metis.rhapsody.thread.arena.fragments_from_slots_loop.body,
          alloc.vec.into_iter.IteratorIntoIter.next, WP.spec_ok] using
          And.intro currentValid (And.intro count exact)
    | cons slot rest =>
        obtain ⟨flow, stepped, state⟩ := WP.spec_imp_exists
          (body_cons_spec slot rest bound current currentValid (by dsimp [total] at count; omega))
        erw [stepped]
        cases flow with
        | done after => exact False.elim state
        | cont next =>
            rcases next with ⟨nextIter, nextFrags⟩
            rcases state with ⟨remainingExact, nextValid, nextCount, nextSequence⟩
            refine ⟨⟨nextValid, ?_, ?_⟩, ?_⟩
            · change ArenaRefresh.leafSlots nextFrags.val + nextIter.val.length = total
              rw [remainingExact, nextCount]
              simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using count
            · change nextFrags.val.flatMap SlotBuffers.fragmentSlots ++ nextIter.val = sequence
              rw [remainingExact, nextSequence]
              simpa only [List.append_assoc, List.singleton_append] using exact
            · change nextIter.val.length < (slot :: rest).length
              simp [remainingExact]
  · exact ⟨valid, rfl, rfl⟩

/-- The owned-vector selector preserves every input slot and establishes mask hygiene. -/
theorem root_spec (slots : Slots) :
    metis.rhapsody.thread.arena.fragment_construction_extraction_root slots
      ⦃ frags => Valid frags.val ∧ ArenaRefresh.leafSlots frags.val = slots.val.length ∧
        frags.val.flatMap SlotBuffers.fragmentSlots = slots.val ⦄ := by
  simpa [metis.rhapsody.thread.arena.fragment_construction_extraction_root,
    alloc.vec.IntoIteratorVec.into_iter, metis.rhapsody.thread.arena.fragments_from_slots,
    alloc.vec.Vec.new, ArenaRefresh.leafSlots] using
    loop_spec slots (alloc.vec.Vec.new Fragment) (by simp [Valid])
      (by simpa [alloc.vec.Vec.new, ArenaRefresh.leafSlots] using slots.property)

/-- The source index binds every identity and visibility bit to its original position. -/
abbrev Certified (slots : Slots) := { frags : Fragments // Valid frags.val ∧
  frags.val.flatMap SlotBuffers.fragmentSlots = slots.val }

theorem Certified.sequence {slots : Slots} (frags : Certified slots) :
    frags.val.val.flatMap SlotBuffers.fragmentSlots = slots.val := frags.property.2

theorem Certified.count {slots : Slots} (frags : Certified slots) :
    ArenaRefresh.leafSlots frags.val.val = slots.val.length := by
  rw [← FragmentSequence.slots_length, frags.sequence]

theorem Certified.visible_count {slots : Slots} (frags : Certified slots) :
    ArenaRefresh.leafVisible frags.val.val = slots.val.countP Prod.snd := by
  rw [FragmentSequence.slots_visible frags.val.val frags.property.1, frags.sequence]

theorem Certified.widths {slots : Slots} (frags : Certified slots) :
    ∀ fragment ∈ frags.val.val, fragment.len.val ≤ 64 :=
  fun fragment member => (frags.property.1 fragment member).width

/-- Certification retains the source index without changing the returned fragments. -/
noncomputable def certify (slots : Slots) : Result (Certified slots) :=
  match returned : metis.rhapsody.thread.arena.fragment_construction_extraction_root slots with
  | ok frags => ok ⟨frags, by
      have valid := root_spec slots
      rw [returned] at valid
      exact ⟨valid.1, valid.2.2⟩⟩
  | fail error => fail error
  | div => div

/-- Erasure preserves the exact generated computation, including all effect constructors. -/
theorem certify_erases (slots : Slots) :
    (do let frags ← certify slots; ok frags.val) =
      metis.rhapsody.thread.arena.fragment_construction_extraction_root slots := by
  unfold certify
  split <;> simp_all

theorem certify_success (slots : Slots) (frags : Certified slots) :
    certify slots = ok frags ↔
      metis.rhapsody.thread.arena.fragment_construction_extraction_root slots = ok frags.val := by
  unfold certify
  split <;> simp_all [Subtype.ext_iff]

/-- The producer's slot count supplies every certified mask's aggregate resource bound. -/
theorem certify_spec (slots : Slots) :
    certify slots ⦃ frags => ArenaRefresh.leafSlots frags.val.val = slots.val.length ⦄ := by
  obtain ⟨frags, generated, valid, count, sequence⟩ := WP.spec_imp_exists (root_spec slots)
  have certified := (certify_success slots ⟨frags, valid, sequence⟩).mpr generated
  rw [certified]
  exact count

/-- Both selectors share the actual production coalescer and arena builder. -/
theorem thread_source_eq (slots : Slots) :
    metis.rhapsody.thread.arena.thread_from_slots_extraction_root slots =
      (do
        let frags ← metis.rhapsody.thread.arena.fragment_construction_extraction_root slots
        metis.rhapsody.thread.arena.thread_construction_extraction_root frags) := by
  simp only [metis.rhapsody.thread.arena.thread_from_slots_extraction_root,
    metis.rhapsody.thread.arena.OrderThread.from_slots,
    metis.rhapsody.thread.arena.fragment_construction_extraction_root,
    alloc.vec.IntoIteratorVec.into_iter,
    metis.rhapsody.thread.arena.thread_construction_extraction_root, bind_tc_ok]

/-- Source length bounds both fragment allocation and cached visibility. -/
theorem builder_bounds (slots : Slots) (frags : Certified slots)
    (capacity : ArenaBuilder.nodeBudget slots.val.length ≤ Std.U32.max) :
    ArenaBuilder.nodeBudget frags.val.val.length ≤ Std.U32.max ∧
      ArenaRefresh.leafSlots frags.val.val ≤ Std.Usize.max ∧
      ArenaRefresh.leafVisible frags.val.val ≤ Std.Usize.max := by
  have count := frags.count
  have length : frags.val.val.length ≤ slots.val.length :=
    count ▸ Valid.length_le_slots frags.property.1
  have slotsFit : ArenaRefresh.leafSlots frags.val.val ≤ Std.Usize.max :=
    count ▸ slots.property
  exact ⟨(ArenaBuilder.nodeBudget_mono length).trans capacity, slotsFit,
    frags.visible_count ▸ (List.countP_le_length).trans slots.property⟩

/-- The full source selector constructs a measured root from its own certified fragments. -/
theorem thread_spec (slots : Slots)
    (capacity : ArenaBuilder.nodeBudget slots.val.length ≤ Std.U32.max) :
    metis.rhapsody.thread.arena.thread_from_slots_extraction_root slots
      ⦃ thread => ∃ frags : Certified slots,
        metis.rhapsody.thread.arena.fragment_construction_extraction_root slots = ok frags.val ∧
        ArenaRefresh.leafSlots frags.val.val = slots.val.length ∧
        ∃ forest, SlotTraversal.RepresentsRoot thread forest ∧
          (∀ tree ∈ forest, ArenaMeasures.Measured thread tree) ∧
          SlotTraversal.entries forest = slots.val ∧
          (forest.map ArenaMeasures.slots).sum = slots.val.length ∧
          (forest.map ArenaMeasures.visible).sum = slots.val.countP Prod.snd ∧
          slots.val.countP Prod.snd ≤ slots.val.length ∧
          thread.nodes.val.length ≤ ArenaBuilder.nodeBudget slots.val.length ∧
          thread.free.val = [] ⦄ := by
  obtain ⟨frags, certified, count⟩ := WP.spec_imp_exists (certify_spec slots)
  have generated := (certify_success slots frags).mp certified
  obtain ⟨nodeFit, slotsFit, visibleFit⟩ := builder_bounds slots frags capacity
  obtain ⟨thread, built, forest, root, measured, entries, slotsCount, visibleCount, nodes, free⟩ :=
    WP.spec_imp_exists (ArenaBuilder.construct_spec frags.val nodeFit frags.widths slotsFit visibleFit)
  rw [thread_source_eq, generated, bind_tc_ok, built]
  refine ⟨frags, rfl, count, forest, root, measured, entries.trans frags.sequence,
    slotsCount.trans count, visibleCount.trans frags.visible_count,
    List.countP_le_length, ?_, free⟩
  exact nodes.trans (ArenaBuilder.nodeBudget_mono (count ▸ Valid.length_le_slots frags.property.1))

/-- The sentinel and live-root cases expose disjoint observations of actual cached fields. -/
theorem root_cached_counts (slots : Slots)
    (capacity : ArenaBuilder.nodeBudget slots.val.length ≤ Std.U32.max) :
    metis.rhapsody.thread.arena.thread_from_slots_extraction_root slots
      ⦃ thread => (thread.root = metis.rhapsody.thread.NIL ∧ slots.val = []) ∨
        (thread.root ≠ metis.rhapsody.thread.NIL ∧ ∃ node,
          thread.nodes.val[thread.root.val]? = some node ∧
          node.slots.val = slots.val.length ∧
          node.visible.val = slots.val.countP Prod.snd) ⦄ := by
  obtain ⟨thread, built, _, _, _, forest, root, measured, entries,
    slotsCount, visibleCount, _⟩ := WP.spec_imp_exists (thread_spec slots capacity)
  rw [built]
  cases root with
  | empty root => exact Or.inl ⟨root, entries.symm⟩
  | tree tree live root represented capacity =>
      obtain ⟨node, read, cachedSlots, cachedVisible⟩ := (measured tree (by simp)).counts
      refine Or.inr ⟨live, node, ?_, ?_, ?_⟩
      · simpa only [root] using read
      · exact cachedSlots.trans (by simpa using slotsCount)
      · exact cachedVisible.trans (by simpa using visibleCount)

/-- The producer and builder jointly discharge the finite traversal witness. -/
theorem thread_trace (slots : Slots)
    (capacity : ArenaBuilder.nodeBudget slots.val.length ≤ Std.U32.max) :
    metis.rhapsody.thread.arena.thread_from_slots_extraction_root slots
      ⦃ thread => ∃ frags : Certified slots,
        metis.rhapsody.thread.arena.fragment_construction_extraction_root slots = ok frags.val ∧
        ArenaRefresh.leafSlots frags.val.val = slots.val.length ∧
        SlotFold.Trace (SlotFold.initialSlots thread) slots.val ⦄ := by
  obtain ⟨thread, built, frags, generated, count, forest, root, _, entries, _⟩ :=
    WP.spec_imp_exists (thread_spec slots capacity)
  rw [built]
  refine ⟨frags, generated, count, ?_⟩
  rw [← entries]
  exact SlotTraversal.root_trace thread forest root

end EpochBasis.FragmentConstruction

/-- info: 'EpochBasis.FragmentConstruction.last_mut_snoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.FragmentConstruction.last_mut_snoc

/-- info: 'EpochBasis.FragmentConstruction.last_mut_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.FragmentConstruction.last_mut_empty

/-- info: 'EpochBasis.FragmentConstruction.Valid.length_le_slots' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.FragmentConstruction.Valid.length_le_slots

/-- info: 'EpochBasis.FragmentConstruction.loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.FragmentConstruction.loop_spec

/-- info: 'EpochBasis.FragmentConstruction.root_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.FragmentConstruction.root_spec

/-- info: 'EpochBasis.FragmentConstruction.certify_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.FragmentConstruction.certify_erases

/-- info: 'EpochBasis.FragmentConstruction.certify_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.FragmentConstruction.certify_success

/-- info: 'EpochBasis.FragmentConstruction.certify_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.FragmentConstruction.certify_spec

/-- info: 'EpochBasis.FragmentConstruction.thread_source_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.FragmentConstruction.thread_source_eq

/-- info: 'EpochBasis.FragmentConstruction.builder_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.FragmentConstruction.builder_bounds

/-- info: 'EpochBasis.FragmentConstruction.thread_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.FragmentConstruction.thread_spec

/-- info: 'EpochBasis.FragmentConstruction.root_cached_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.FragmentConstruction.root_cached_counts

/-- info: 'EpochBasis.FragmentConstruction.thread_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.FragmentConstruction.thread_trace

/-- info: 'EpochBasis.FragmentConstruction.Certified.sequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.FragmentConstruction.Certified.sequence

/-- info: 'EpochBasis.FragmentConstruction.Certified.count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.FragmentConstruction.Certified.count

/-- info: 'EpochBasis.FragmentConstruction.Certified.visible_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.FragmentConstruction.Certified.visible_count

/-- info: 'EpochBasis.FragmentConstruction.Certified.widths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.FragmentConstruction.Certified.widths
