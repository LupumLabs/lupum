import Minerva.Transition.SeparatorBelief

/-! Two dormant Boolean registers distinguish lossless local updates
from dormant guards, hidden routing and a many-to-one separator rewrite. -/

namespace Minerva.Transition.SeparatorBelief.Examples

open MinervaOrder.Spine (LTS)

private abbrev Registers := fun _ : Bool => Bool
private abbrev Bits := World Bool Registers

private def diagonal : Factors Bool Registers := fun _ mode bit => bit = mode

private def collapsed (target : Bits) : Prop :=
  ∃ mode, false = target.1 ∧ join diagonal (mode, target.2)

/-- Both old modes are possible. After collapsing the separator to zero, the
two retained registers still agree. Their projections permit disagreement. -/
theorem separator_merge_not_factorable :
    ¬ ∃ factors : Factors Bool Registers, ∀ target, join factors target ↔ collapsed target := by
  intro representable
  have exactProjection := (lossless_projection_iff collapsed).mpr representable
  let mixed : Bits := (false, id)
  have phantom : join (project collapsed) mixed := by
    intro i
    exact ⟨fun _ => i, ⟨i, rfl, fun _ => rfl⟩, rfl⟩
  obtain ⟨mode, _, equal⟩ := (exactProjection mixed).mp phantom
  have left : false = mode := equal false
  have right : true = mode := equal true
  exact Bool.noConfusion (left.trans right.symm)

private def allZero : Bits := (false, fun _ => false)

private def writeOne (active : Bool) : Segment Bool Registers :=
  ⟨active, fun _ _ after => after = true⟩

private def hiddenDestination (target : Bits) : Prop :=
  ∃ active, (writeOne active).Step allZero target

/-- A common delivery can hide which factor changed. Every row is local for
its destination, while their union has no exact join on this schema. -/
theorem hidden_destination_not_factorable :
    ¬ ∃ factors : Factors Bool Registers, ∀ target,
      join factors target ↔ hiddenDestination target := by
  intro representable
  have exactProjection := (lossless_projection_iff hiddenDestination).mpr representable
  have phantom : join (project hiddenDestination) allZero := by
    intro i
    let other := !i
    let values := Function.update allZero.2 other true
    refine ⟨values, ⟨other, rfl, ?_, ?_⟩, ?_⟩
    · exact Function.update_self other true allZero.2
    · intro j dormant
      exact Function.update_of_ne dormant _ _
    · have distinct : i ≠ other := by cases i <;> decide
      exact Function.update_of_ne distinct _ _
  obtain ⟨_, _, written, _⟩ := (exactProjection allZero).mp phantom
  exact Bool.noConfusion (show false = true from written)

private def guardedRoots : Factors Bool Registers :=
  fun i mode bit => mode = false ∧ (i = false → bit = false)

private def guardedLeft (source target : Bits) : Prop :=
  (writeOne false).Step source target ∧ source.2 true = true

/-- Both roots have left zero. The real left write preserves the right value
and requires it to be one. A left-only row enabled at one root is enabled at both. -/
theorem dormant_guard_prevents_local_step :
    ¬ ∃ segment : Segment Bool Registers, segment.active = false ∧
      ∀ source target, join guardedRoots source →
        (segment.Step source target ↔ guardedLeft source target) := by
  rintro ⟨⟨active, row⟩, rfl, agrees⟩
  let rightOnly : Bits := (false, id)
  let written (source : Bits) : Bits := (source.1, Function.update source.2 false true)
  have wrote (source : Bits) : (written source).2 false = true :=
    Function.update_self false true source.2
  have unchanged (source : Bits) (i : Bool) (dormant : i ≠ false) :
      (written source).2 i = source.2 i :=
    Function.update_of_ne dormant _ _
  have rightAllowed : join guardedRoots rightOnly := fun _ => ⟨rfl, fun isLeft => isLeft⟩
  have enabled := (agrees rightOnly (written rightOnly) rightAllowed).mpr
    ⟨⟨rfl, wrote rightOnly, unchanged rightOnly⟩, rfl⟩
  have rowAvailable : row false false true := by
    have localRow := enabled.2.1
    change row false false ((written rightOnly).2 false) at localRow
    rwa [wrote rightOnly] at localRow
  have zeroAllowed : join guardedRoots allZero := fun _ => ⟨rfl, fun _ => rfl⟩
  have invented : (⟨false, row⟩ : Segment Bool Registers).Step allZero (written allZero) :=
    ⟨rfl, (wrote allZero).symm ▸ rowAvailable, unchanged allZero⟩
  exact Bool.noConfusion ((agrees allZero (written allZero) zeroAllowed).mp invented).2

private def staleMode : Factors Bool Registers :=
  fun i mode _ => i = false ∨ mode = false

private def waitLeft : Segment Bool Registers :=
  ⟨false, fun _ before after => after = before⟩

/-- The stale left fiber permits mode one, but the right factor excludes it.
Testing it as a reachable left row would reject the globally enabled action. -/
theorem stale_mode_falsely_rejects :
    (∀ source : Bits, join staleMode source →
      source.1 = false ∧ ∃ target, waitLeft.Step source target) ∧
    ¬ (∀ mode x, staleMode false mode x → mode = false) := by
  constructor
  · intro source member
    exact ⟨(member true).resolve_left (by decide), ⟨source, rfl, rfl, fun _ _ => rfl⟩⟩
  · intro raw
    exact Bool.noConfusion (raw true false (Or.inl rfl))

private def rootFactors : Factors Bool Registers := fun _ mode bit => mode = false ∧ bit = false

private def enter (active : Bool) : Segment Bool Registers :=
  ⟨active, fun _ before after => before = false ∧ after = true⟩

private def visit : LTS Bits Bool := ⟨fun source active target => (enter active).Step source target⟩

/-- A left visit writes its register, and the right visit leaves it alone.
A second left entry with its original prerequisite is then impossible. -/
theorem reentry_retains_dormant_value :
    (∃ target : Bits, join (follow enter rootFactors
      [false, true]) target) ∧
    (∀ target : Bits, ¬ join (follow enter rootFactors
      [false, true, false]) target) := by
  have exactPath := join_follow_iff_rooted enter visit (fun _ _ _ => Iff.rfl)
    (join rootFactors) rootFactors (fun _ => Iff.rfl)
  constructor
  · let leftOnly : Bits := (false, fun i => !i)
    let both : Bits := (false, fun _ => true)
    have first : visit.step allZero false leftOnly := by
      refine ⟨rfl, ⟨rfl, rfl⟩, ?_⟩
      intro i dormant
      cases i
      · exact (dormant rfl).elim
      · rfl
    have second : visit.step leftOnly true both := by
      refine ⟨rfl, ⟨rfl, rfl⟩, ?_⟩
      intro i dormant
      cases i
      · rfl
      · exact (dormant rfl).elim
    exact ⟨both, (exactPath [false, true] both).mpr
      ⟨allZero, fun _ => ⟨rfl, rfl⟩, .cons first (.cons second (.nil _))⟩⟩
  · intro target impossible
    obtain ⟨_, _, path⟩ := (exactPath [false, true, false] target).mp impossible
    cases path with
    | cons first rest =>
      cases rest with
      | cons second rest =>
        cases rest with
        | cons last _ =>
          have afterLeft := first.2.1.2
          have duringRight := second.2.2 false (by decide)
          have beforeReturn := last.2.1.1
          exact Bool.noConfusion (beforeReturn.symm.trans (duringRight.trans afterLeft))

end Minerva.Transition.SeparatorBelief.Examples

/-- info: 'Minerva.Transition.SeparatorBelief.Examples.separator_merge_not_factorable' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.SeparatorBelief.Examples.separator_merge_not_factorable

/-- info: 'Minerva.Transition.SeparatorBelief.Examples.hidden_destination_not_factorable' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.SeparatorBelief.Examples.hidden_destination_not_factorable

/-- info: 'Minerva.Transition.SeparatorBelief.Examples.dormant_guard_prevents_local_step' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.SeparatorBelief.Examples.dormant_guard_prevents_local_step

/-- info: 'Minerva.Transition.SeparatorBelief.Examples.stale_mode_falsely_rejects' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.SeparatorBelief.Examples.stale_mode_falsely_rejects

/-- info: 'Minerva.Transition.SeparatorBelief.Examples.reentry_retains_dormant_value' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.SeparatorBelief.Examples.reentry_retains_dormant_value
