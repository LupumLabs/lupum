/- Generated whole-set refinement into canonical frame grades. -/
import Pure.Grades
import Station.Proofs

open Aeneas Aeneas.Std Result ControlFlow Error WP
open minerva

namespace Station

/-- A canonical frame denotes the generated whole state exactly. -/
def RepresentsFrame (dots : WholeState) (frame : pure.CanonicalFrame) : Prop :=
  denoteWhole dots = pure.FrameSupport.ofFrame frame

/-- Generated canonicality paired with an exact canonical-frame view. -/
def RefinesFrame (dots : WholeState) (frame : pure.CanonicalFrame) : Prop :=
  WholeCanonical dots ∧ RepresentsFrame dots frame

/-- The empty generated state refines the empty canonical frame. -/
theorem empty_refines_frame :
    RefinesFrame
      ({ stations := { entries := [] } } : WholeState)
      pure.CanonicalFrame.empty := by
  constructor
  · simp [WholeCanonical, RowsOrdered]
  · apply pure.FrameSupport.ext
    simp [denoteWhole, denoteRows]

/-- A generated state has one codec grade across all canonical representatives. -/
theorem codec_eq_of_represents {dots : WholeState}
    {left right : pure.CanonicalFrame}
    (leftRepresents : RepresentsFrame dots left)
    (rightRepresents : RepresentsFrame dots right) :
    (pure.FrameGrade.ofFrame left).codec =
      (pure.FrameGrade.ofFrame right).codec := by
  apply pure.FrameGrade.codec_congr_support
  exact leftRepresents.symm.trans rightRepresents

/-- Exact generated support union transports the semantic codec bound. -/
theorem codec_le_add_of_denote_merge
    {output left right : WholeState}
    {outputFrame leftFrame rightFrame : pure.CanonicalFrame}
    (outputRepresents : RepresentsFrame output outputFrame)
    (leftRepresents : RepresentsFrame left leftFrame)
    (rightRepresents : RepresentsFrame right rightFrame)
    (mergeMeaning : denoteWhole output =
      pure.FrameSupport.merge (denoteWhole left) (denoteWhole right)) :
    (pure.FrameGrade.ofFrame outputFrame).codec ≤
      (pure.FrameGrade.ofFrame leftFrame).codec +
        (pure.FrameGrade.ofFrame rightFrame).codec := by
  apply pure.FrameGrade.codec_le_add_of_support_merge
  calc
    pure.FrameSupport.ofFrame outputFrame = denoteWhole output :=
      outputRepresents.symm
    _ = pure.FrameSupport.merge (denoteWhole left) (denoteWhole right) :=
      mergeMeaning
    _ = pure.FrameSupport.merge
          (pure.FrameSupport.ofFrame leftFrame)
          (pure.FrameSupport.ofFrame rightFrame) := by
      rw [leftRepresents, rightRepresents]

/-- Generated merge preserves canonicality and bounds every represented output. -/
theorem dot_set_merge_codec_transport
    (left right : WholeState)
    (leftFrame rightFrame : pure.CanonicalFrame)
    (leftRefines : RefinesFrame left leftFrame)
    (rightRefines : RefinesFrame right rightFrame) :
    minerva.metis.dot_set.algebra.dot_set_merge_extraction_root left right
      ⦃ output =>
        WholeCanonical output ∧
          ∀ outputFrame : pure.CanonicalFrame,
            RepresentsFrame output outputFrame →
              (pure.FrameGrade.ofFrame outputFrame).codec ≤
                (pure.FrameGrade.ofFrame leftFrame).codec +
                  (pure.FrameGrade.ofFrame rightFrame).codec ⦄ := by
  step with (dot_set_merge_spec left right leftRefines.1 rightRefines.1) as
    ⟨output, outputCanonical, outputMeaning⟩
  refine ⟨outputCanonical, ?_⟩
  intro outputFrame outputRepresents
  exact codec_le_add_of_denote_merge outputRepresents leftRefines.2
    rightRefines.2 outputMeaning

end Station

/-! Frame-grade transport adds no axioms beyond its semantic dependencies. -/

/-- info: 'Station.empty_refines_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.empty_refines_frame

/-- info: 'Station.codec_eq_of_represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.codec_eq_of_represents

/-- info: 'Station.codec_le_add_of_denote_merge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.codec_le_add_of_denote_merge

/-- info: 'Station.dot_set_merge_codec_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Station.dot_set_merge_codec_transport
