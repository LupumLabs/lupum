import Minerva.Affect.DependentCode.CompletedContext
import Minerva.Verification.DependentPayload.Sequential.PacketContinuation

/-! Canonical forgetful snapshots of an existing generated-return packet.
Certified bits answers are pure interpretation/replay results, not additional
native producer returns. Snapshots retain values and coherence, not authority;
the existing Packet and Answer carriers remain the evidence-bearing inputs. -/

namespace Minerva.Verification.DependentPayload.Sequential.CompletedPacketContext

open Minerva.Affect.DependentCode

/-- The selected descriptor and whole actual advancement determine all snapshot data. -/
def snapshot (packet : ClosedContinuation.Packet) : LawfulPackets PacketContinuation.context :=
  (LawfulPackets.nil (PacketContinuation.descriptor packet)).snoc
    (f := .ordinal) (r := .root) .root (PacketContinuation.actualOrdinal packet)
    (PacketContinuation.actualOrdinal_origin packet)

@[simp] theorem snapshot_root (packet : ClosedContinuation.Packet) :
    (snapshot packet).root = PacketContinuation.descriptor packet := rfl

@[simp] theorem snapshot_ordinal (packet : ClosedContinuation.Packet) :
    (snapshot packet).lookup .ordinal 0 .root rfl = PacketContinuation.actualOrdinal packet := rfl

private theorem lookup_fields {family : Family} {level : Nat} {origin : Expr}
    (lookup : PacketContinuation.context[level]? = some ⟨family, origin⟩) :
    family = .ordinal ∧ level = 0 ∧ origin = .root := by
  cases level with
  | zero =>
    change some (⟨.ordinal, .root⟩ : FieldDecl) = some ⟨family, origin⟩ at lookup
    have same := Option.some.inj lookup
    exact ⟨(congrArg FieldDecl.family same).symm, rfl,
      (congrArg FieldDecl.origin same).symm⟩
  | succ level => simp [PacketContinuation.context] at lookup

/-- Canonical finite lookup agrees with the existing actual-return environment. -/
theorem snapshot_lookup_returned (packet : ClosedContinuation.Packet)
    (family : Family) (level : Nat) (origin : Expr)
    (lookup : PacketContinuation.context[level]? = some ⟨family, origin⟩) :
    (snapshot packet).lookup family level origin lookup =
      PacketContinuation.returnedEnv.packet family level origin lookup packet := by
  obtain ⟨rfl, rfl, rfl⟩ := lookup_fields lookup
  rfl

/-- Every admitted pure expression has the same complete value in either presentation. -/
theorem snapshot_eval (packet : ClosedContinuation.Packet) {e : Expr} {sort : JSort}
    (h : Has PacketContinuation.context e sort) :
    (snapshot packet).eval h = evalOperation h PacketContinuation.returnedEnv packet := by
  have inclusion := Context.Inclusion.refl PacketContinuation.context
  exact (eval_coherent h (h.weaken inclusion) (snapshot packet).env ()).trans
    (eval_weaken_of_agreement inclusion h PacketContinuation.returnedEnv (snapshot packet).env
      packet () rfl (snapshot_lookup_returned packet))

theorem snapshot_origin (packet : ClosedContinuation.Packet) :
    (snapshot packet).eval PacketContinuation.originTyping = PacketContinuation.actualOrdinal packet :=
  (snapshot_eval packet PacketContinuation.originTyping).trans (PacketContinuation.origin_actual packet)

/-- The new raw declaration describes bits over the exact stored ordinal packet. -/
def bitsContext : Context :=
  PacketContinuation.context ++ [⟨.bits, PacketContinuation.originExpr⟩]

private theorem answer_agreement {packet : ClosedContinuation.Packet}
    {program : PacketContinuation.Program} (summary : PacketContinuation.Summary packet program)
    (endpoint : Nat) (answer : PacketContinuation.Answer)
    (member : answer ∈ (PacketContinuation.answerBank summary).query endpoint) :
    answer.value.1 = cast (domain_interpret .bits)
      ((snapshot answer.packet).eval PacketContinuation.originTyping) :=
  (PacketContinuation.answer_origin summary member).trans
    ((congrArg PacketContinuation.actualOrdinal (PacketContinuation.answer_packet summary member)).symm.trans
      (snapshot_origin answer.packet).symm)

/-- Extend with the supplied entire certified pure answer. No answer or return is selected. -/
def extendAnswer {packet : ClosedContinuation.Packet} {program : PacketContinuation.Program}
    (summary : PacketContinuation.Summary packet program) (endpoint : Nat)
    (answer : PacketContinuation.Answer)
    (member : answer ∈ (PacketContinuation.answerBank summary).query endpoint) :
    LawfulPackets bitsContext :=
  (snapshot answer.packet).snoc PacketContinuation.originTyping answer.value
    (answer_agreement summary endpoint answer member)

/-- The root is still the selected descriptor of the original captured producer. -/
theorem extendAnswer_root {packet : ClosedContinuation.Packet} {program : PacketContinuation.Program}
    (summary : PacketContinuation.Summary packet program) (endpoint : Nat)
    (answer : PacketContinuation.Answer)
    (member : answer ∈ (PacketContinuation.answerBank summary).query endpoint) :
    (extendAnswer summary endpoint answer member).root = (snapshot packet).root :=
  congrArg PacketContinuation.descriptor (PacketContinuation.answer_packet summary member)

/-- Every original field keeps its entire packet, independently of the child answer. -/
theorem extendAnswer_lookup_old {packet : ClosedContinuation.Packet}
    {program : PacketContinuation.Program} (summary : PacketContinuation.Summary packet program)
    (endpoint : Nat) (answer : PacketContinuation.Answer)
    (member : answer ∈ (PacketContinuation.answerBank summary).query endpoint)
    {family : Family} {level : Nat} {origin : Expr}
    (lookup : PacketContinuation.context[level]? = some ⟨family, origin⟩) :
    (extendAnswer summary endpoint answer member).lookup family level origin
      (Context.inclusion_append PacketContinuation.context [⟨.bits, PacketContinuation.originExpr⟩]
        level ⟨family, origin⟩ lookup) = (snapshot packet).lookup family level origin lookup :=
  ((snapshot answer.packet).lookup_snoc_old PacketContinuation.originTyping answer.value
    (answer_agreement summary endpoint answer member) lookup).trans
      (congrArg (fun original => (snapshot original).lookup family level origin lookup)
        (PacketContinuation.answer_packet summary member))

theorem extendAnswer_ordinal {packet : ClosedContinuation.Packet} {program : PacketContinuation.Program}
    (summary : PacketContinuation.Summary packet program) (endpoint : Nat)
    (answer : PacketContinuation.Answer)
    (member : answer ∈ (PacketContinuation.answerBank summary).query endpoint) :
    (extendAnswer summary endpoint answer member).lookup .ordinal 0 .root rfl =
      PacketContinuation.actualOrdinal packet :=
  (extendAnswer_lookup_old summary endpoint answer member rfl).trans (snapshot_ordinal packet)

/-- The fresh field is the supplied packet, including its parent and every bit. -/
theorem extendAnswer_bits {packet : ClosedContinuation.Packet} {program : PacketContinuation.Program}
    (summary : PacketContinuation.Summary packet program) (endpoint : Nat)
    (answer : PacketContinuation.Answer)
    (member : answer ∈ (PacketContinuation.answerBank summary).query endpoint) :
    (extendAnswer summary endpoint answer member).lookup .bits 1 PacketContinuation.originExpr rfl =
      answer.value :=
  (snapshot answer.packet).lookup_snoc_fresh PacketContinuation.originTyping answer.value
    (answer_agreement summary endpoint answer member) rfl

/-- Earlier expressions still evaluate at the same actual captured return. -/
theorem extendAnswer_eval_old {packet : ClosedContinuation.Packet}
    {program : PacketContinuation.Program} (summary : PacketContinuation.Summary packet program)
    (endpoint : Nat) (answer : PacketContinuation.Answer)
    (member : answer ∈ (PacketContinuation.answerBank summary).query endpoint)
    {e : Expr} {sort : JSort} (h : Has PacketContinuation.context e sort) :
    (extendAnswer summary endpoint answer member).eval
      (h.weaken_append [⟨.bits, PacketContinuation.originExpr⟩]) =
      evalOperation h PacketContinuation.returnedEnv packet :=
  ((snapshot answer.packet).eval_snoc PacketContinuation.originTyping answer.value
    (answer_agreement summary endpoint answer member) h).trans
      ((snapshot_eval answer.packet h).trans
        (congrArg (fun original => evalOperation h PacketContinuation.returnedEnv original)
          (PacketContinuation.answer_packet summary member)))

/-- Restricting the extension recovers the canonical original packet data. -/
theorem extendAnswer_prefix_data {packet : ClosedContinuation.Packet}
    {program : PacketContinuation.Program} (summary : PacketContinuation.Summary packet program)
    (endpoint : Nat) (answer : PacketContinuation.Answer)
    (member : answer ∈ (PacketContinuation.answerBank summary).query endpoint) :
    HEq ((extendAnswer summary endpoint answer member).take PacketContinuation.context.length).packets
      (snapshot packet).packets :=
  ((snapshot answer.packet).packets_take_snoc PacketContinuation.originTyping answer.value
    (answer_agreement summary endpoint answer member)).trans
      (heq_of_eq (congrArg (fun original => (snapshot original).packets)
        (PacketContinuation.answer_packet summary member)))

/-- Supplying the original producer with the looked-up bits recovers that exact existing Answer. -/
theorem extendAnswer_answer {packet : ClosedContinuation.Packet} {program : PacketContinuation.Program}
    (summary : PacketContinuation.Summary packet program) (endpoint : Nat)
    (answer : PacketContinuation.Answer)
    (member : answer ∈ (PacketContinuation.answerBank summary).query endpoint) :
    (⟨packet, (extendAnswer summary endpoint answer member).lookup .bits 1
      PacketContinuation.originExpr rfl⟩ : PacketContinuation.Answer) = answer := by
  rw [extendAnswer_bits]
  exact congrArg (fun original => (⟨original, answer.value⟩ : PacketContinuation.Answer))
    (PacketContinuation.answer_packet summary member).symm

/-- The retained bits width is tied to the actual advanced child, not a projected replacement. -/
theorem extendAnswer_width {packet : ClosedContinuation.Packet} {program : PacketContinuation.Program}
    (summary : PacketContinuation.Summary packet program) (endpoint : Nat)
    (answer : PacketContinuation.Answer)
    (member : answer ∈ (PacketContinuation.answerBank summary).query endpoint) :
    ((extendAnswer summary endpoint answer member).lookup .bits 1
      PacketContinuation.originExpr rfl).1.2.val + 1 = packet.child.val + 1 := by
  rw [extendAnswer_bits]
  exact PacketContinuation.answer_width summary member

end Minerva.Verification.DependentPayload.Sequential.CompletedPacketContext

/-- info: 'Minerva.Verification.DependentPayload.Sequential.CompletedPacketContext.snapshot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.CompletedPacketContext.snapshot

/-- info: 'Minerva.Verification.DependentPayload.Sequential.CompletedPacketContext.snapshot_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.CompletedPacketContext.snapshot_root

/-- info: 'Minerva.Verification.DependentPayload.Sequential.CompletedPacketContext.snapshot_ordinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.CompletedPacketContext.snapshot_ordinal

/-- info: 'Minerva.Verification.DependentPayload.Sequential.CompletedPacketContext.snapshot_lookup_returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.CompletedPacketContext.snapshot_lookup_returned

/-- info: 'Minerva.Verification.DependentPayload.Sequential.CompletedPacketContext.snapshot_eval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.CompletedPacketContext.snapshot_eval

/-- info: 'Minerva.Verification.DependentPayload.Sequential.CompletedPacketContext.snapshot_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.CompletedPacketContext.snapshot_origin

/-- info: 'Minerva.Verification.DependentPayload.Sequential.CompletedPacketContext.bitsContext' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.CompletedPacketContext.bitsContext

/-- info: 'Minerva.Verification.DependentPayload.Sequential.CompletedPacketContext.extendAnswer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.CompletedPacketContext.extendAnswer

/-- info: 'Minerva.Verification.DependentPayload.Sequential.CompletedPacketContext.extendAnswer_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.CompletedPacketContext.extendAnswer_root

/-- info: 'Minerva.Verification.DependentPayload.Sequential.CompletedPacketContext.extendAnswer_lookup_old' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.CompletedPacketContext.extendAnswer_lookup_old

/-- info: 'Minerva.Verification.DependentPayload.Sequential.CompletedPacketContext.extendAnswer_ordinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.CompletedPacketContext.extendAnswer_ordinal

/-- info: 'Minerva.Verification.DependentPayload.Sequential.CompletedPacketContext.extendAnswer_bits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.CompletedPacketContext.extendAnswer_bits

/-- info: 'Minerva.Verification.DependentPayload.Sequential.CompletedPacketContext.extendAnswer_eval_old' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.CompletedPacketContext.extendAnswer_eval_old

/-- info: 'Minerva.Verification.DependentPayload.Sequential.CompletedPacketContext.extendAnswer_prefix_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.CompletedPacketContext.extendAnswer_prefix_data

/-- info: 'Minerva.Verification.DependentPayload.Sequential.CompletedPacketContext.extendAnswer_answer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.CompletedPacketContext.extendAnswer_answer

/-- info: 'Minerva.Verification.DependentPayload.Sequential.CompletedPacketContext.extendAnswer_width' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.CompletedPacketContext.extendAnswer_width
