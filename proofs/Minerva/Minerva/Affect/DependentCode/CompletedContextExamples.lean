import Minerva.Affect.DependentCode.CompletedContext

/-! Pure snapshot controls. These packets do not certify native producer execution. -/

namespace Minerva.Affect.DependentCode.CompletedContextExamples

private abbrev firstContext : Context := [⟨.ordinal, .root⟩]
private abbrev dependentOrigin : Expr := .pack .ordinal .root (.field 0)
private abbrev secondContext : Context := firstContext ++ [⟨.bits, dependentOrigin⟩]
private abbrev thirdContext : Context := secondContext ++ [⟨.bits, dependentOrigin⟩]

private def ordinalPacket : Packet .ordinal := ⟨(1 : Fin 3), ⟨2, by decide⟩⟩
private def first : LawfulPackets firstContext :=
  (LawfulPackets.nil (1 : Fin 3)).snoc .root ordinalPacket rfl
private def firstRead : Has firstContext (.field 0) (.value .ordinal .root) :=
  .field rfl .root
private def secondOrigin : Has firstContext dependentOrigin (.read (.packet .ordinal)) :=
  .pack .root firstRead
private def firstBits : Packet .bits :=
  ⟨ordinalPacket, fun coordinate => coordinate.val % 2 == 0⟩
private def second : LawfulPackets secondContext := first.snoc secondOrigin firstBits rfl
private def thirdOrigin : Has secondContext dependentOrigin (.read (.packet .ordinal)) :=
  secondOrigin.weaken_append [⟨.bits, dependentOrigin⟩]
private def secondBits : Packet .bits := ⟨ordinalPacket, fun _ => false⟩
private def third : LawfulPackets thirdContext := second.snoc thirdOrigin secondBits rfl

/-- The empty snapshot fixes its root without installing a field. -/
theorem empty_snapshot :
    (LawfulPackets.nil (1 : Fin 3)).eval (.root : Has [] .root (.read .tri)) = (1 : Fin 3) ∧
      ¬ Nonempty (Has [] (.field 0) (.value .ordinal .root)) := by
  refine ⟨rfl, ?_⟩
  intro ⟨has⟩
  cases has with
  | field lookup _ => simp at lookup

/-- A third declaration may still depend on the complete packet at absolute level zero. -/
theorem third_reads_first_packet :
    thirdOrigin.toScoped.raw = dependentOrigin ∧
      second.eval thirdOrigin = ordinalPacket ∧
      third.root = (1 : Fin 3) ∧
      third.lookup .ordinal 0 .root rfl = ordinalPacket ∧
      third.lookup .bits 1 dependentOrigin rfl = firstBits ∧
      third.lookup .bits 2 dependentOrigin rfl = secondBits := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Equal parents allow distinct retained bit vectors; append does not replace the old child. -/
theorem distinct_children_remain_ordered :
    (third.lookup .bits 1 dependentOrigin rfl).2 (0 : Fin 3) = true ∧
      (third.lookup .bits 1 dependentOrigin rfl).2 (1 : Fin 3) = false ∧
      (third.lookup .bits 1 dependentOrigin rfl).2 (2 : Fin 3) = true ∧
      (third.lookup .bits 2 dependentOrigin rfl).2 (0 : Fin 3) = false ∧
      firstBits ≠ secondBits := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro same
  have coordinate := congrArg (fun packet : Packet .bits => packet.2 (0 : Fin (packet.1.2.val + 1))) same
  change true = false at coordinate
  cases coordinate

/-- A planned second field cannot be read through the one-field snapshot. -/
theorem unproduced_field_unavailable :
    ¬ Nonempty (Has firstContext (.field 1) (.value .bits dependentOrigin)) := by
  intro ⟨has⟩
  cases has with
  | field lookup _ => simp [firstContext] at lookup

private def wrongRootPacket : Packet .ordinal := ⟨(0 : Fin 3), ⟨0, by decide⟩⟩

/-- Pure origin agreement rejects a packet indexed by another logical root. -/
theorem wrong_root_rejected :
    wrongRootPacket.1 ≠
      cast (domain_interpret .ordinal)
        ((LawfulPackets.nil (1 : Fin 3)).eval (.root : Has [] .root (.read .tri))) := by
  change (0 : Fin 3) ≠ (1 : Fin 3)
  decide

private def otherParent : Packet .ordinal := ⟨(2 : Fin 3), ⟨2, by decide⟩⟩
private def otherParentBits : Packet .bits := ⟨otherParent, fun _ => true⟩

/-- Equal vector widths do not supply the whole-parent equality required by append. -/
theorem equal_width_wrong_parent_rejected :
    otherParent.2.val + 1 = ordinalPacket.2.val + 1 ∧
      otherParentBits.1 ≠ cast (domain_interpret .bits) (first.eval secondOrigin) := by
  refine ⟨rfl, ?_⟩
  intro same
  have root := congrArg Sigma.fst same
  change (2 : Fin 3) = (1 : Fin 3) at root
  exact (by decide : (2 : Fin 3) ≠ (1 : Fin 3)) root

/-- Restriction recovers exact retained data and composes independently of certificates. -/
theorem restriction_recovers_prefix :
    HEq (third.take secondContext.length).packets second.packets ∧
      HEq ((third.take 2).take 1).packets (third.take 1).packets ∧
      (third.take 1).lookup .ordinal 0 .root rfl = ordinalPacket := by
  exact ⟨second.packets_take_snoc thirdOrigin secondBits rfl,
    third.packets_take_take 2 1, rfl⟩

/-- Zero and oversized views follow list-prefix semantics and preserve the logical root. -/
theorem zero_and_oversized_restriction :
    (third.take 0).packets = () ∧
      (third.take 0).root = third.root ∧
      HEq (third.take 9).packets third.packets ∧
      (third.take 9).root = third.root := by
  exact ⟨rfl, rfl, HEq.rfl, rfl⟩

/-- Earlier whole-packet evaluation is stable through both appends. -/
theorem earlier_evaluation_stable :
    third.eval ((firstRead.weaken_append [⟨.bits, dependentOrigin⟩]).weaken_append
      [⟨.bits, dependentOrigin⟩]) = first.eval firstRead := by
  exact (second.eval_snoc thirdOrigin secondBits rfl
    (firstRead.weaken_append [⟨.bits, dependentOrigin⟩])).trans
      (first.eval_snoc secondOrigin firstBits rfl firstRead)

private def secondField : Has secondContext (.field 1) (.value .bits dependentOrigin) :=
  .field rfl thirdOrigin

/-- Evaluating a restricted view preserves the same whole child as weakening into the full snapshot. -/
theorem restriction_evaluation_stable :
    third.eval (secondField.weaken (Context.inclusion_take thirdContext 2)) =
      (third.take 2).eval secondField ∧
      (third.take 2).eval secondField = firstBits ∧
      (third.take 2).root = third.root := by
  exact ⟨third.eval_take 2 secondField, rfl, rfl⟩

/-- Fibre reconstruction returns the same whole packet from the canonical environment. -/
theorem reconstruction_retains_packet :
    (⟨cast (domain_interpret .ordinal) (first.eval firstRead.originRead),
      valueInFibre firstRead first.env first.env_laws ()⟩ : Packet .ordinal) = ordinalPacket :=
  first.packet_reconstruct firstRead

end Minerva.Affect.DependentCode.CompletedContextExamples

/-- info: 'Minerva.Affect.DependentCode.CompletedContextExamples.empty_snapshot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.CompletedContextExamples.empty_snapshot

/-- info: 'Minerva.Affect.DependentCode.CompletedContextExamples.third_reads_first_packet' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.CompletedContextExamples.third_reads_first_packet

/-- info: 'Minerva.Affect.DependentCode.CompletedContextExamples.distinct_children_remain_ordered' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.CompletedContextExamples.distinct_children_remain_ordered

/-- info: 'Minerva.Affect.DependentCode.CompletedContextExamples.unproduced_field_unavailable' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.CompletedContextExamples.unproduced_field_unavailable

/-- info: 'Minerva.Affect.DependentCode.CompletedContextExamples.wrong_root_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.CompletedContextExamples.wrong_root_rejected

/-- info: 'Minerva.Affect.DependentCode.CompletedContextExamples.equal_width_wrong_parent_rejected' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.CompletedContextExamples.equal_width_wrong_parent_rejected

/-- info: 'Minerva.Affect.DependentCode.CompletedContextExamples.restriction_recovers_prefix' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.CompletedContextExamples.restriction_recovers_prefix

/-- info: 'Minerva.Affect.DependentCode.CompletedContextExamples.zero_and_oversized_restriction' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.CompletedContextExamples.zero_and_oversized_restriction

/-- info: 'Minerva.Affect.DependentCode.CompletedContextExamples.earlier_evaluation_stable' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.CompletedContextExamples.earlier_evaluation_stable

/-- info: 'Minerva.Affect.DependentCode.CompletedContextExamples.restriction_evaluation_stable' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.CompletedContextExamples.restriction_evaluation_stable

/-- info: 'Minerva.Affect.DependentCode.CompletedContextExamples.reconstruction_retains_packet' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.CompletedContextExamples.reconstruction_retains_packet
