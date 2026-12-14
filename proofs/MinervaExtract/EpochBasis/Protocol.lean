/- The actual coverage loop collects exactly the seal's protocol dots. -/
import EpochBasis.Funs
import Station.Observations

open Aeneas Aeneas.Std Result ControlFlow Error WP
open minerva

namespace EpochBasis.Protocol

/-- Protocol support is independent of iteration order and repeated dots. -/
def support : List metis.dot.Dot → pure.FrameSupport
  | [] => pure.FrameSupport.empty
  | dot :: rest => pure.FrameSupport.merge
      ⟨{Station.taggedDot dot}⟩ (support rest)

/-- Every successful insertion retains the canonical set and adds its exact dot. -/
private theorem insert_spec (dots : Station.WholeState) (dot : metis.dot.Dot)
    (canonical : Station.WholeCanonical dots) :
    metis.dot_set.DotSet.insert dots dot
      ⦃ result => Station.WholeCanonical result.2 ∧
        Station.denoteWhole result.2 = pure.FrameSupport.merge (Station.denoteWhole dots)
          ⟨{Station.taggedDot dot}⟩ ⦄ := by
  obtain ⟨result, returned, preserved, meaning, _⟩ := WP.spec_imp_exists
    (Station.dot_set_insert_spec dots dot canonical)
  unfold metis.dot_set.dot_set_insert_extraction_root at returned
  cases actual : metis.dot_set.DotSet.insert dots dot <;> simp_all
  cases returned
  exact ⟨preserved, by simpa [Station.taggedRow, Station.taggedDot,
    pure.FrameSupport.merge, Minerva.Order.FiniteSupportConstructors.tag_singleton] using meaning⟩

/-- The generated loop is total on canonical accumulators, for any finite schedule. -/
theorem loop_spec (iter : alloc.collections.btree.set.Iter metis.dot.Dot)
    (dots : Station.WholeState) (canonical : Station.WholeCanonical dots) :
    metis.epoch.shadow.consignment.EpochShadow.cover_loop iter dots
      ⦃ result => Station.WholeCanonical result ∧
        Station.denoteWhole result = pure.FrameSupport.merge
          (Station.denoteWhole dots) (support iter.remaining) ⦄ := by
  unfold metis.epoch.shadow.consignment.EpochShadow.cover_loop
  let target := pure.FrameSupport.merge (Station.denoteWhole dots) (support iter.remaining)
  apply loop.spec_decr_nat
    (measure := fun state : alloc.collections.btree.set.Iter metis.dot.Dot ×
      Station.WholeState => state.1.remaining.length)
    (inv := fun state => Station.WholeCanonical state.2 ∧
      pure.FrameSupport.merge (Station.denoteWhole state.2)
        (support state.1.remaining) = target)
    (post := fun result => Station.WholeCanonical result ∧ Station.denoteWhole result = target)
  · rintro ⟨⟨remaining⟩, current⟩ ⟨valid, meaning⟩
    cases remaining with
    | nil =>
        simp only [metis.epoch.shadow.consignment.EpochShadow.cover_loop.body,
          alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next,
          bind_tc_ok]
        exact ⟨valid, by simpa [support, pure.FrameSupport.merge, pure.FrameSupport.empty]
          using meaning⟩
    | cons dot rest =>
        obtain ⟨result, inserted, preserved, added⟩ := WP.spec_imp_exists
          (insert_spec current dot valid)
        simp only [metis.epoch.shadow.consignment.EpochShadow.cover_loop.body,
          alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next,
          bind_tc_ok]
        change (do
          let (_, next) ← metis.dot_set.DotSet.insert current dot
          ok (cont ((⟨rest⟩ : alloc.collections.btree.set.Iter metis.dot.Dot), next))) ⦃ _ ⦄
        rw [inserted]
        refine ⟨⟨preserved, ?_⟩, by simp⟩
        rw [added]
        simpa [support, pure.FrameSupport.merge, Finset.union_assoc] using meaning
  · exact ⟨canonical, rfl⟩

/-- The actual empty-start fold produces exactly the protocol support. -/
theorem empty_start_spec (entries : List metis.dot.Dot) :
    metis.epoch.shadow.consignment.EpochShadow.cover_loop { remaining := entries }
        { stations := { entries := [] } }
      ⦃ result => Station.WholeCanonical result ∧
        Station.denoteWhole result = support entries ⦄ := by
  apply WP.spec_mono (loop_spec _ _ (by simp [Station.WholeCanonical, Station.RowsOrdered]))
  intro result post
  simpa [Station.denoteWhole, Station.denoteRows, pure.FrameSupport.merge,
    pure.FrameSupport.empty] using post

end EpochBasis.Protocol

/-- info: 'EpochBasis.Protocol.loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.Protocol.loop_spec

/-- info: 'EpochBasis.Protocol.empty_start_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.Protocol.empty_start_spec
