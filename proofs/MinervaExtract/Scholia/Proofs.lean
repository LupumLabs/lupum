/- Exact finite-image semantics for the extracted Scholia anchor read. -/
import ArrayIntoIterModel
import Scholia.Funs
import Station.Proofs

open Aeneas Aeneas.Std Result ControlFlow Error WP
open minerva

namespace Scholia

abbrev Store (T : Type) := minerva.metis.scholia.Scholia T
abbrev Mark (T : Type) := minerva.metis.scholia.Scholion T
abbrev Verge := minerva.metis.rhapsody.extent.Verge
abbrev Dot := minerva.metis.dot.Dot
abbrev AnchorSet := minerva.metis.dot_set.DotSet
abbrev TaggedDot := Nat × Nat

/-- The valid dot, if any, named by one source verge. -/
def vergeAnchor : Verge → Option Dot
  | .Origin | .Terminus => none
  | .Before raw | .After raw =>
      if nonzero : raw.counter.val = 0 then none
      else some { station := raw.station, counter := ⟨raw.counter, nonzero⟩ }

/-- Finite-image contribution of one verge. -/
def vergeDots (verge : Verge) : Finset TaggedDot :=
  match vergeAnchor verge with
  | none => ∅
  | some dot => {Station.taggedDot dot}

/-- Finite-image contribution of an iterator suffix. -/
def vergeListDots : List Verge → Finset TaggedDot
  | [] => ∅
  | verge :: rest => vergeDots verge ∪ vergeListDots rest

/-- Finite-image contribution of one surviving mark. -/
def markDots (mark : Mark T) : Finset TaggedDot :=
  vergeDots mark.start ∪ vergeDots mark.«end»

/-- Finite-image contribution of the surviving mark values. -/
def marksDots : List (Mark T) → Finset TaggedDot
  | [] => ∅
  | mark :: rest => markDots mark ∪ marksDots rest

@[simp]
theorem mem_marksDots_iff {marks : List (Mark T)} {tagged : TaggedDot} :
    tagged ∈ marksDots marks ↔
      ∃ mark ∈ marks,
        tagged ∈ vergeDots mark.start ∨ tagged ∈ vergeDots mark.«end» := by
  induction marks with
  | nil => simp [marksDots]
  | cons mark rest induction =>
      simp only [marksDots, markDots, Finset.mem_union, induction,
        List.mem_cons]
      aesop

/-- Two verges per mark bound the finite image before duplicate collapse. -/
theorem marksDots_card_le (marks : List (Mark T)) :
    (marksDots marks).card ≤ 2 * marks.length := by
  have vergeCard : ∀ verge : Verge, (vergeDots verge).card ≤ 1 := by
    intro verge
    cases verge with
    | Origin | Terminus => simp [vergeDots, vergeAnchor]
    | Before raw | After raw =>
        by_cases zero : raw.counter.val = 0 <;>
          simp [vergeDots, vergeAnchor, zero]
  induction marks with
  | nil => simp [marksDots]
  | cons mark rest induction =>
      have markCard : (markDots mark).card ≤ 2 := by
        calc
          (markDots mark).card ≤
              (vergeDots mark.start).card + (vergeDots mark.«end»).card :=
            Finset.card_union_le _ _
          _ ≤ 1 + 1 := Nat.add_le_add (vergeCard mark.start)
            (vergeCard mark.«end»)
          _ = 2 := rfl
      calc
        (marksDots (mark :: rest)).card ≤
            (markDots mark).card + (marksDots rest).card :=
          Finset.card_union_le _ _
        _ ≤ 2 + 2 * rest.length := Nat.add_le_add markCard induction
        _ = 2 * (mark :: rest).length := by
          simp [Nat.mul_add, Nat.add_comm]

private theorem generated_vergeAnchor
    (cloneT : core.clone.Clone T) (verge : Verge) :
    (do
      let raw ← minerva.metis.rhapsody.extent.Verge.dot verge
      core.option.Option.and_then
        (minerva.metis.scholia.Scholia.anchor_dots.closure.Insts.CoreOpsFunctionFnOnceTupleRawDotOptionDot
          cloneT) raw ()) = ok (vergeAnchor verge) := by
  cases selected : verge with
  | Origin | Terminus =>
      simp [minerva.metis.rhapsody.extent.Verge.dot,
        core.option.Option.and_then, vergeAnchor]
  | Before raw | After raw =>
      by_cases nonzero : raw.counter.val = 0
      · have refused : (nonZeroModelU64.mk? raw.counter :
            Option core.num.niche_types.NonZeroU64Inner) = none := by
          show (if zero : raw.counter.val = 0 then none
            else some (⟨raw.counter, zero⟩ :
              core.num.niche_types.NonZeroU64Inner)) = none
          simp [nonzero]
        simp [minerva.metis.rhapsody.extent.Verge.dot,
          core.option.Option.and_then,
          minerva.metis.scholia.Scholia.anchor_dots.closure.Insts.CoreOpsFunctionFnOnceTupleRawDotOptionDot.call_once,
          minerva.metis.dot.Dot.Insts.CoreConvertTryFromRawDotInvalidDot.try_from,
          minerva.metis.dot.Dot.from_parts, core.num.nonzero.NonZero.new,
          core.result.Result.ok, vergeAnchor, nonzero, refused]
      · have accepted : (nonZeroModelU64.mk? raw.counter :
            Option core.num.niche_types.NonZeroU64Inner) =
              some (⟨raw.counter, nonzero⟩ :
                core.num.niche_types.NonZeroU64Inner) := by
          show (if zero : raw.counter.val = 0 then
              (none : Option core.num.niche_types.NonZeroU64Inner)
            else some (⟨raw.counter, zero⟩ :
              core.num.niche_types.NonZeroU64Inner)) =
                some (⟨raw.counter, nonzero⟩ :
                  core.num.niche_types.NonZeroU64Inner)
          split
          · contradiction
          · congr
        simp [minerva.metis.rhapsody.extent.Verge.dot,
          core.option.Option.and_then,
          minerva.metis.scholia.Scholia.anchor_dots.closure.Insts.CoreOpsFunctionFnOnceTupleRawDotOptionDot.call_once,
          minerva.metis.dot.Dot.Insts.CoreConvertTryFromRawDotInvalidDot.try_from,
          minerva.metis.dot.Dot.from_parts, core.num.nonzero.NonZero.new,
          core.result.Result.ok, vergeAnchor, nonzero, accepted]

private theorem generated_vergeAnchor_spec
    (cloneT : core.clone.Clone T) (verge : Verge) :
    Aeneas.Std.WP.spec (do
      let raw ← minerva.metis.rhapsody.extent.Verge.dot verge
      core.option.Option.and_then
        (minerva.metis.scholia.Scholia.anchor_dots.closure.Insts.CoreOpsFunctionFnOnceTupleRawDotOptionDot
          cloneT) raw ())
      (fun result => result = vergeAnchor verge) := by
  rw [generated_vergeAnchor cloneT verge]
  simp

private theorem generated_rawAnchor_spec
    (cloneT : core.clone.Clone T) (raw : minerva.metis.dot.RawDot) :
    Aeneas.Std.WP.spec (core.option.Option.and_then
        (minerva.metis.scholia.Scholia.anchor_dots.closure.Insts.CoreOpsFunctionFnOnceTupleRawDotOptionDot
          cloneT) (some raw) ())
      (fun result => result = vergeAnchor (.Before raw)) := by
  simpa [minerva.metis.rhapsody.extent.Verge.dot, bind_tc_ok] using
    generated_vergeAnchor_spec cloneT (.Before raw)

private theorem insert_method_spec
    (anchors : AnchorSet) (dot : Dot)
    (canonical : Station.WholeCanonical anchors) :
    minerva.metis.dot_set.DotSet.insert anchors dot
      ⦃ result =>
        Station.WholeCanonical result.2 ∧
          (Station.denoteWhole result.2).dots =
            insert (Station.taggedDot dot) (Station.denoteWhole anchors).dots ⦄ :=
  Station.dot_set_insert_method_spec anchors dot canonical

private def VergeBodyPost
    (rest : List Verge) (anchors : AnchorSet) (verge : Verge) :
    WP.Post (ControlFlow
      (MinervaExtract.ArrayIntoIterModel.Iterator Verge × AnchorSet) AnchorSet)
  | .cont (iter, output) =>
      iter.remaining = rest ∧
        Station.WholeCanonical output ∧
        (Station.denoteWhole output).dots =
          (Station.denoteWhole anchors).dots ∪ vergeDots verge
  | .done _ => False

private theorem verge_body_nil
    (cloneT : core.clone.Clone T) (anchors : AnchorSet) :
    minerva.metis.scholia.Scholia.anchor_dots_loop0_loop0.body cloneT
        ({ remaining := [] } : MinervaExtract.ArrayIntoIterModel.Iterator Verge) anchors =
      ok (.done anchors) := by
  simp [minerva.metis.scholia.Scholia.anchor_dots_loop0_loop0.body,
    core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next]

private theorem verge_body_cons
    (cloneT : core.clone.Clone T) (verge : Verge) (rest : List Verge)
    (anchors : AnchorSet) (canonical : Station.WholeCanonical anchors) :
    minerva.metis.scholia.Scholia.anchor_dots_loop0_loop0.body cloneT
        ({ remaining := verge :: rest } :
          MinervaExtract.ArrayIntoIterModel.Iterator Verge) anchors
      ⦃ VergeBodyPost rest anchors verge ⦄ := by
  unfold minerva.metis.scholia.Scholia.anchor_dots_loop0_loop0.body
  simp only [
    core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next,
    bind_tc_ok]
  cases selected : verge with
  | Origin | Terminus =>
      simp [minerva.metis.rhapsody.extent.Verge.dot,
        core.option.Option.and_then, VergeBodyPost, vergeDots, vergeAnchor,
        canonical]
  | Before raw | After raw =>
      simp only [minerva.metis.rhapsody.extent.Verge.dot]
      step with (generated_rawAnchor_spec cloneT raw) as
        ⟨anchor, anchor_eq⟩
      rw [anchor_eq]
      by_cases nonzero : raw.counter.val = 0
      · simp [vergeAnchor, nonzero, VergeBodyPost, vergeDots, canonical]
      · simp only [vergeAnchor, nonzero, ↓reduceDIte]
        step with (insert_method_spec anchors
          { station := raw.station, counter := ⟨raw.counter, nonzero⟩ }
          canonical)
        refine ⟨rfl, __post1, ?_⟩
        simpa [vergeDots, vergeAnchor, nonzero, Station.taggedDot,
          Finset.union_comm] using __post2

private theorem verge_loop_spec
    (cloneT : core.clone.Clone T)
    (iter : MinervaExtract.ArrayIntoIterModel.Iterator Verge)
    (anchors : AnchorSet) (canonical : Station.WholeCanonical anchors) :
    minerva.metis.scholia.Scholia.anchor_dots_loop0_loop0 cloneT iter anchors
      ⦃ output =>
        Station.WholeCanonical output ∧
          (Station.denoteWhole output).dots =
            (Station.denoteWhole anchors).dots ∪
              vergeListDots iter.remaining ⦄ := by
  unfold minerva.metis.scholia.Scholia.anchor_dots_loop0_loop0
  let target := (Station.denoteWhole anchors).dots ∪
    vergeListDots iter.remaining
  apply loop.spec_decr_nat
    (measure := fun state => state.1.remaining.length)
    (inv := fun state =>
      Station.WholeCanonical state.2 ∧
        (Station.denoteWhole state.2).dots ∪
          vergeListDots state.1.remaining = target)
    (post := fun output =>
      Station.WholeCanonical output ∧
        (Station.denoteWhole output).dots = target)
    (body := fun state =>
      minerva.metis.scholia.Scholia.anchor_dots_loop0_loop0.body
        cloneT state.1 state.2)
    (x := (iter, anchors))
  · intro state invariant
    rcases state with ⟨⟨remaining⟩, current⟩
    simp only at invariant ⊢
    cases remaining with
    | nil =>
        rw [verge_body_nil]
        simpa [vergeListDots] using invariant
    | cons verge rest =>
        step with (verge_body_cons cloneT verge rest current invariant.1) as
          ⟨flow, flowPost⟩
        cases flow with
        | done output => contradiction
        | cont next =>
            rcases next with ⟨nextIter, output⟩
            simp only [VergeBodyPost] at flowPost
            simp only at ⊢
            refine ⟨flowPost.2.1, ?_, ?_⟩
            · rw [flowPost.2.2, flowPost.1]
              simp only [vergeListDots] at invariant ⊢
              simpa [Finset.union_assoc, Finset.union_left_comm,
                Finset.union_comm] using invariant.2
            · simp [flowPost.1]
  · exact ⟨canonical, rfl⟩

private def MarkBodyPost
    (rest : List (Mark T)) (anchors : AnchorSet) (mark : Mark T) :
    WP.Post (ControlFlow
      (alloc.collections.btree.map.Values Dot (Mark T) × AnchorSet) AnchorSet)
  | .cont (iter, output) =>
      iter.remaining = rest ∧
        Station.WholeCanonical output ∧
        (Station.denoteWhole output).dots =
          (Station.denoteWhole anchors).dots ∪ markDots mark
  | .done _ => False

private theorem mark_body_nil
    (cloneT : core.clone.Clone T) (anchors : AnchorSet) :
    minerva.metis.scholia.Scholia.anchor_dots_loop0.body cloneT
        ({ remaining := [] } :
          alloc.collections.btree.map.Values Dot (Mark T)) anchors =
      ok (.done anchors) := by
  simp [minerva.metis.scholia.Scholia.anchor_dots_loop0.body,
    alloc.collections.btree.map.Values.Insts.CoreIterTraitsIteratorIteratorSharedAV.next]

private theorem mark_body_cons
    (cloneT : core.clone.Clone T) (mark : Mark T) (rest : List (Mark T))
    (anchors : AnchorSet) (canonical : Station.WholeCanonical anchors) :
    minerva.metis.scholia.Scholia.anchor_dots_loop0.body cloneT
        ({ remaining := mark :: rest } :
          alloc.collections.btree.map.Values Dot (Mark T)) anchors
      ⦃ MarkBodyPost rest anchors mark ⦄ := by
  unfold minerva.metis.scholia.Scholia.anchor_dots_loop0.body
  simp only [
    alloc.collections.btree.map.Values.Insts.CoreIterTraitsIteratorIteratorSharedAV.next,
    bind_tc_ok, Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter,
    Array.make]
  step with (verge_loop_spec cloneT
    ({ remaining := [mark.start, mark.«end»] } :
      MinervaExtract.ArrayIntoIterModel.Iterator Verge) anchors canonical) as
    ⟨output, outputCanonical, outputMeaning⟩
  exact ⟨rfl, outputCanonical, by
    simpa [markDots, vergeListDots, Finset.union_assoc] using outputMeaning⟩

private theorem mark_loop_spec
    (cloneT : core.clone.Clone T)
    (iter : alloc.collections.btree.map.Values Dot (Mark T))
    (anchors : AnchorSet) (canonical : Station.WholeCanonical anchors) :
    minerva.metis.scholia.Scholia.anchor_dots_loop0 cloneT iter anchors
      ⦃ output =>
        Station.WholeCanonical output ∧
          (Station.denoteWhole output).dots =
            (Station.denoteWhole anchors).dots ∪ marksDots iter.remaining ⦄ := by
  unfold minerva.metis.scholia.Scholia.anchor_dots_loop0
  let target := (Station.denoteWhole anchors).dots ∪ marksDots iter.remaining
  apply loop.spec_decr_nat
    (measure := fun state => state.1.remaining.length)
    (inv := fun state =>
      Station.WholeCanonical state.2 ∧
        (Station.denoteWhole state.2).dots ∪ marksDots state.1.remaining =
          target)
    (post := fun output =>
      Station.WholeCanonical output ∧
        (Station.denoteWhole output).dots = target)
    (body := fun state =>
      minerva.metis.scholia.Scholia.anchor_dots_loop0.body
        cloneT state.1 state.2)
    (x := (iter, anchors))
  · intro state invariant
    rcases state with ⟨⟨remaining⟩, current⟩
    simp only at invariant ⊢
    cases remaining with
    | nil =>
        rw [mark_body_nil]
        simpa [marksDots] using invariant
    | cons mark rest =>
        step with (mark_body_cons cloneT mark rest current invariant.1) as
          ⟨flow, flowPost⟩
        cases flow with
        | done output => contradiction
        | cont next =>
            rcases next with ⟨nextIter, output⟩
            simp only [MarkBodyPost] at flowPost
            simp only at ⊢
            refine ⟨flowPost.2.1, ?_, ?_⟩
            · rw [flowPost.2.2, flowPost.1]
              simp only [marksDots] at invariant ⊢
              simpa [Finset.union_assoc, Finset.union_left_comm,
                Finset.union_comm] using invariant.2
            · simp [flowPost.1]
  · exact ⟨canonical, rfl⟩

/-- The source anchor read is the finite image of both verges of every mark. -/
theorem anchor_dots_exact
    (cloneT : core.clone.Clone T) (store : Store T) :
    minerva.metis.scholia.scholia_anchor_dots_extraction_root cloneT store
      ⦃ result =>
        result.1 = store ∧
          Station.WholeCanonical result.2 ∧
          (Station.denoteWhole result.2).dots =
            marksDots (store.marks.entries.entries.map Prod.snd) ⦄ := by
  unfold minerva.metis.scholia.scholia_anchor_dots_extraction_root
    minerva.metis.scholia.Scholia.anchor_dots
    minerva.metis.dot_set.DotSet.new
    alloc.collections.btree.map.BTreeMapKVGlobal.new
    minerva.metis.dot_fun.DotFun.values
    alloc.collections.btree.map.BTreeMap.values
  simp only [bind_tc_ok]
  step with (mark_loop_spec cloneT
    ({ remaining := store.marks.entries.entries.map Prod.snd } :
      alloc.collections.btree.map.Values Dot (Mark T))
    ({ stations := { entries := [] } } : AnchorSet)
    (by simp [Station.WholeCanonical, Station.RowsOrdered])) as
      ⟨anchors, anchorsCanonical, anchorsMeaning⟩
  refine ⟨anchorsCanonical, ?_⟩
  simpa [Station.denoteWhole, Station.denoteRows] using anchorsMeaning

/-- The result contains exactly the valid anchors named by surviving marks. -/
theorem anchor_dots_membership
    (cloneT : core.clone.Clone T) (store : Store T) :
    minerva.metis.scholia.scholia_anchor_dots_extraction_root cloneT store
      ⦃ result =>
        result.1 = store ∧
          Station.WholeCanonical result.2 ∧
          ∀ tagged,
            tagged ∈ (Station.denoteWhole result.2).dots ↔
              ∃ mark ∈ store.marks.entries.entries.map Prod.snd,
                tagged ∈ vergeDots mark.start ∨
                  tagged ∈ vergeDots mark.«end» ⦄ := by
  step with (anchor_dots_exact cloneT store) as
    ⟨result, receiver, canonical, exactDots⟩
  refine ⟨receiver, canonical, ?_⟩
  intro tagged
  rw [exactDots, mem_marksDots_iff]

/-- The anchor set contains at most two dots per surviving mark. -/
theorem anchor_dots_card_le
    (cloneT : core.clone.Clone T) (store : Store T) :
    minerva.metis.scholia.scholia_anchor_dots_extraction_root cloneT store
      ⦃ result =>
        result.1 = store ∧
          Station.WholeCanonical result.2 ∧
          (Station.denoteWhole result.2).dots.card ≤
            2 * store.marks.entries.entries.length ⦄ := by
  step with (anchor_dots_exact cloneT store) as
    ⟨result, receiver, canonical, exactDots⟩
  refine ⟨receiver, canonical, ?_⟩
  rw [exactDots]
  simpa using
    (marksDots_card_le (store.marks.entries.entries.map Prod.snd))

/-- info: 'Scholia.mem_marksDots_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Scholia.mem_marksDots_iff

/-- info: 'Scholia.marksDots_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Scholia.marksDots_card_le

/-- info: 'Scholia.anchor_dots_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Scholia.anchor_dots_exact

/-- info: 'Scholia.anchor_dots_membership' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Scholia.anchor_dots_membership

/-- info: 'Scholia.anchor_dots_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Scholia.anchor_dots_card_le
