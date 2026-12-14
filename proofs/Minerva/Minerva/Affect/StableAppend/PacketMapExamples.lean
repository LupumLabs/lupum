import Minerva.Affect.StableAppend.PacketMap
import MinervaOrder.FutureEvidenceAssignment

/-!
Two semantic appends retain the supplied whole packets through admitted maps.
The finite ordinals below are logical inhabitants, not native producer outcomes.
-/

namespace Minerva.Affect.StableAppend.PacketMapExamples

open CategoryTheory MinervaOrder FunctorToTypesSlice RestrictedEvidence
open FutureEvidence Refinement Assignment.TwoWorlds

private abbrev history : Fin 2 ⥤ Type := (Functor.const (Fin 2)).obj (Fin 3)
private abbrev historicalContext := CategoryOfElements.π (FutureEvidence.diagram entries) ⋙ history
private abbrev liveContext := reindex (totalProjection historicalContext) (Assignment.assign entries)
private abbrev parentContext := negativeComprehension liveContext
private abbrev parentFamily :=
  NegativeFamily.ofTail (NegativeTail.constant history) (Assignment.assignTail entries)
private abbrev parent := parentFamily.tail
private abbrev descriptor : Descriptor parent (Fin 3) := parentFamily.projection

private abbrev ordinal (d : Fin 3) : Type := Fin (d.val + 2)
private abbrev firstFamily := negativeFamily descriptor ordinal
private abbrev firstContext := negativeComprehension (family descriptor ordinal)
private abbrev firstPacket := jointPacketDescriptor descriptor ordinal
private abbrev bits (p : Sigma ordinal) : Type := Fin (p.2.val + 1) → Bool
private abbrev secondFamily := negativeFamily firstPacket bits
private abbrev secondContext := negativeComprehension (family firstPacket bits)
private abbrev flags : Fin 2 ⥤ Type := (Functor.const (Fin 2)).obj Bool
private abbrev flagFamily := NegativeFamily.constant secondFamily.tail flags
private abbrev sourceContext := negativeComprehension
  (CategoryOfElements.π (totalFunctor secondContext) ⋙ flags)
private abbrev source := flagFamily.tail
private abbrev projection := flagFamily.projection
private abbrev firstProjection := projection.comp secondFamily.projection
private abbrev rootProjection := firstProjection.comp firstFamily.projection
private abbrev suppliedFirst := firstProjection.comp firstPacket
private abbrev secondPacket := jointPacketDescriptor firstPacket bits
private abbrev suppliedSecond := projection.comp secondPacket

private def falseOnly : Behavior entries 0 where
  app _ := {false}
  transport := by
    intro d e f g a member
    exact member

private def falseIncluded : falseOnly.Included both := by
  intro d f a member
  exact mem_carrier a

private def strictProfile : Refinement entries 0 := ⟨falseOnly, both, falseIncluded⟩
private abbrev upper : (FutureEvidence.diagram entries).Elements := ⟨0, both⟩
private abbrev narrow : (FutureEvidence.diagram entries).Elements := ⟨0, falseOnly⟩

private def oneAssignment : Assignment both where
  app _ _ _ := 1
  coherent _ _ _ _ := rfl

private def original (live : Assignment both) : parentContext.obj upper := ⟨(1 : Fin 3), live⟩
private def first (live : Assignment both) (n : Fin 3) : firstContext.obj upper :=
  ⟨original live, n⟩
private def ordered (n : Fin 3) (bit : Bool) : bits ⟨(1 : Fin 3), n⟩ :=
  fun i => if i.val = 0 then bit else false
private def second (live : Assignment both) (n : Fin 3) (bit : Bool) : secondContext.obj upper :=
  ⟨first live n, ordered n bit⟩
private def input (live : Assignment both) (n : Fin 3) (bit flag : Bool) : sourceContext.obj upper :=
  ⟨second live n bit, flag⟩

private def advance : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
private abbrev futureUpper : (FutureEvidence.diagram entries).Elements :=
  ⟨1, (FutureEvidence.diagram entries).map advance both⟩
private def upperStep : upper ⟶ futureUpper := CategoryOfElements.homMk _ _ advance rfl
private def mixedSource : (Refinement.diagram entries).Elements := ⟨0, strictProfile⟩
private abbrev mixedTarget : (Refinement.diagram entries).Elements :=
  ⟨1, (Refinement.diagram entries).map advance strictProfile⟩
private def mixedStep : mixedSource ⟶ mixedTarget :=
  CategoryOfElements.homMk _ _ advance rfl

private theorem profile_strict : falseOnly ≠ both := by
  intro same
  have sets : ({false} : Finset Bool) = carrier :=
    congrArg (fun R : Behavior entries 0 => R.app (𝟙 (0 : Fin 2))) same
  have impossible : true ∈ ({false} : Finset Bool) := by
    rw [sets]
    exact mem_carrier true
  exact (by decide : true ∉ ({false} : Finset Bool)) impossible

private theorem live_different : lengths ≠ oneAssignment := by
  intro same
  have values := congrArg (fun a => Assignment.lookup a (witness true)) same
  exact (by decide : (2 : Nat) ≠ 1) values

private theorem live_merge :
    Assignment.restrict falseIncluded lengths = Assignment.restrict falseIncluded oneAssignment := by
  apply Assignment.ext
  intro d f a member
  change a ∈ ({false} : Finset Bool) at member
  have same : a = false := Finset.mem_singleton.mp member
  subst a
  rfl

private def firstOrigin : ∀ x s,
    (read suppliedFirst x s).1 = read descriptor x (rootProjection.map.app x s) :=
  fun _ _ => rfl

private abbrev firstExtension :=
  packetExtension rootProjection descriptor ordinal suppliedFirst firstOrigin

private def secondOrigin : ∀ x s,
    (read suppliedSecond x s).1 = read firstPacket x (firstExtension.map.app x s) :=
  fun _ _ => rfl

private abbrev secondExtension :=
  packetExtension firstExtension firstPacket bits suppliedSecond secondOrigin

private def flipFlag : NegativeMap source source where
  map := {
    app _ := ↾fun s => ⟨s.1, !s.2⟩
    naturality _ _ _ := rfl }
  preserves := by ext x s; rfl

private def flipPacket : NegativeMap
    (NegativeTail.constant (A := entries) ((Functor.const (Fin 2)).obj (Sigma bits)))
    (NegativeTail.constant (A := entries) ((Functor.const (Fin 2)).obj (Sigma bits))) where
  map := {
    app _ := ↾fun p => ⟨p.1, fun i => !p.2 i⟩
    naturality _ _ _ := rfl }
  preserves := by ext x p; rfl

private abbrev replacement := suppliedSecond.comp flipPacket
private def replacementOrigin : ∀ x s,
    (read replacement x s).1 = read firstPacket x (firstExtension.map.app x s) :=
  fun _ _ => rfl
private abbrev replacementExtension :=
  packetExtension firstExtension firstPacket bits replacement replacementOrigin

private abbrev packetSource :=
  NegativeTail.constant (A := entries) ((Functor.const (Fin 2)).obj (Sigma bits))
private abbrev packetRoot :=
  NegativeTail.constant (A := entries) ((Functor.const (Fin 2)).obj (Sigma ordinal))
private def packetRootMap : NegativeMap packetSource packetRoot where
  map := { app _ := ↾Sigma.fst, naturality _ _ _ := rfl }
  preserves := by ext x p; rfl
private abbrev bareDescriptor : Descriptor packetRoot (Sigma ordinal) := NegativeMap.id packetRoot
private abbrev barePacket : Descriptor packetSource (Sigma bits) := NegativeMap.id packetSource
private def bareOrigin : ∀ x s,
    (read barePacket x s).1 = read bareDescriptor x (packetRootMap.map.app x s) :=
  fun _ _ => rfl
private abbrev bareExtension := packetExtension packetRootMap bareDescriptor bits barePacket bareOrigin
private def originalPacket : Sigma bits := ⟨⟨(1 : Fin 3), (1 : Fin 3)⟩, ordered 1 true⟩

private theorem input_merge :
    source.restriction.app mixedSource (input lengths 1 true false) =
      source.restriction.app mixedSource (input oneAssignment 1 true false) := by
  change (⟨⟨⟨⟨(1 : Fin 3), Assignment.restrict falseIncluded lengths⟩,
      (1 : Fin 3)⟩, ordered 1 true⟩, false⟩ : sourceContext.obj narrow) =
    ⟨⟨⟨⟨(1 : Fin 3), Assignment.restrict falseIncluded oneAssignment⟩,
      (1 : Fin 3)⟩, ordered 1 true⟩, false⟩
  exact congrArg (fun a : Assignment falseOnly =>
    (⟨⟨⟨⟨(1 : Fin 3), a⟩, (1 : Fin 3)⟩, ordered 1 true⟩, false⟩ : sourceContext.obj narrow))
    live_merge

/-- Each append retains the actual preceding packet and the ordered child coordinates. -/
theorem two_appends_retain_actual_children :
    firstExtension.map.app upper (input lengths 1 true false) = first lengths 1 ∧
      secondExtension.map.app upper (input lengths 1 true false) = second lengths 1 true ∧
      (secondExtension.map.app upper (input lengths 1 true false)).1.1 = original lengths ∧
      read firstPacket upper
        (firstExtension.map.app upper (input lengths 1 true false)) =
          ⟨(1 : Fin 3), (1 : Fin 3)⟩ ∧
      read secondPacket upper
        (secondExtension.map.app upper (input lengths 1 true false)) =
          ⟨⟨(1 : Fin 3), (1 : Fin 3)⟩, ordered 1 true⟩ ∧
      (family firstPacket bits).obj ⟨0, ⟨both, first lengths 0⟩⟩ = (Fin 1 → Bool) ∧
      (family firstPacket bits).obj ⟨0, ⟨both, first lengths 2⟩⟩ = (Fin 3 → Bool) ∧
      secondExtension.map.app upper (input lengths 0 false true) = second lengths 0 false ∧
      secondExtension.map.app upper (input lengths 2 true false) = second lengths 2 true ∧
      (secondExtension.map.app upper (input lengths 1 true false)).2 (0 : Fin 2) = true ∧
      (secondExtension.map.app upper (input lengths 1 true false)).2 (1 : Fin 2) = false := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact packetExtension_packet rootProjection descriptor ordinal suppliedFirst firstOrigin
      upper (input lengths 1 true false)
  · exact packetExtension_packet firstExtension firstPacket bits suppliedSecond secondOrigin
      upper (input lengths 1 true false)

/-- An independent flag is forgotten while genuine world movement retains complete packets. -/
theorem projection_and_world_preserve_packets :
    input lengths 1 true false ≠ input lengths 1 true true ∧
      secondExtension.map.app upper (input lengths 1 true false) =
        secondExtension.map.app upper (input lengths 1 true true) ∧
      upper.1 ≠ futureUpper.1 ∧
      secondExtension.map.app futureUpper
          (sourceContext.map upperStep (input lengths 1 true false)) =
        secondContext.map upperStep
          (secondExtension.map.app upper (input lengths 1 true false)) ∧
      read secondPacket futureUpper
          (secondExtension.map.app futureUpper
            (sourceContext.map upperStep (input lengths 1 true false))) =
        read suppliedSecond upper (input lengths 1 true false) ∧
      (secondExtension.map.app futureUpper
          (sourceContext.map upperStep (input lengths 1 true false))).2 (0 : Fin 2) = true ∧
      (secondExtension.map.app futureUpper
          (sourceContext.map upperStep (input lengths 1 true false))).2 (1 : Fin 2) = false := by
  refine ⟨?_, rfl, by decide, ?_, ?_, rfl, rfl⟩
  · intro same
    exact Bool.false_ne_true (congrArg Sigma.snd same)
  · exact secondExtension.map.naturality_apply upperStep (input lengths 1 true false)
  · rw [packetExtension_packet]
    exact read_world suppliedSecond upperStep (input lengths 1 true false)

/-- Strict profile restriction merges live assignments without replacing either child. -/
theorem strict_restriction_and_mixed_square :
    falseOnly ≠ both ∧ lengths ≠ oneAssignment ∧
      source.restriction.app mixedSource (input lengths 1 true false) =
        source.restriction.app mixedSource (input oneAssignment 1 true false) ∧
      secondFamily.tail.restriction.app mixedSource
          (secondExtension.map.app upper (input lengths 1 true false)) =
        secondExtension.map.app narrow
          (source.restriction.app mixedSource (input lengths 1 true false)) ∧
      read secondPacket narrow
          (secondExtension.map.app narrow
            (source.restriction.app mixedSource (input lengths 1 true false))) =
        read suppliedSecond upper (input lengths 1 true false) ∧
      (secondExtension.map.app narrow
          (source.restriction.app mixedSource (input lengths 1 true false))).2
          (0 : Fin 2) = true ∧
      (secondExtension.map.app narrow
          (source.restriction.app mixedSource (input lengths 1 true false))).2
          (1 : Fin 2) = false ∧
      secondFamily.tail.restriction.app mixedTarget
          ((reindex (upperProjection entries) secondContext).map mixedStep
            (secondExtension.map.app upper (input lengths 1 true false))) =
        (reindex (lowerProjection entries) secondContext).map mixedStep
          (secondFamily.tail.restriction.app mixedSource
            (secondExtension.map.app upper (input lengths 1 true false))) := by
  refine ⟨profile_strict, live_different, input_merge, ?_, ?_, rfl, rfl, ?_⟩
  · exact congrArg (fun α => α.app mixedSource (input lengths 1 true false)) secondExtension.preserves
  · rw [packetExtension_packet]
    exact (read_restrict suppliedSecond mixedSource (input lengths 1 true false)).symm
  · exact secondFamily.tail.restriction.naturality_apply mixedStep
      (secondExtension.map.app upper (input lengths 1 true false))

/-- Nonidentity precomposition preserves complete packets; canonical reconstruction is exact. -/
theorem precomposition_reconstruction_and_uniqueness :
    flipFlag.map.app upper (input lengths 1 true false) = input lengths 1 true true ∧
      flipFlag.map.app upper (input lengths 1 true false) ≠ input lengths 1 true false ∧
      flipFlag.comp secondExtension =
        packetExtension (flipFlag.comp firstExtension) firstPacket bits
          (flipFlag.comp suppliedSecond) (fun x s => secondOrigin x (flipFlag.map.app x s)) ∧
      read secondPacket upper
          ((flipFlag.comp secondExtension).map.app upper (input lengths 1 true false)) =
        read suppliedSecond upper (input lengths 1 true false) ∧
      ((flipFlag.comp secondExtension).map.app upper (input lengths 1 true false)).1.1 =
        original lengths ∧
      ((flipFlag.comp secondExtension).map.app upper (input lengths 1 true false)).2
          (0 : Fin 2) = true ∧
      ((flipFlag.comp secondExtension).map.app upper (input lengths 1 true false)).2
          (1 : Fin 2) = false ∧
      flipPacket.comp bareExtension =
        packetExtension (flipPacket.comp packetRootMap) bareDescriptor bits
          (flipPacket.comp barePacket) (fun x p => bareOrigin x (flipPacket.map.app x p)) ∧
      read (flipPacket.comp barePacket) upper originalPacket ≠ read barePacket upper originalPacket ∧
      read (jointPacketDescriptor bareDescriptor bits) upper
          ((flipPacket.comp bareExtension).map.app upper originalPacket) =
        read (flipPacket.comp barePacket) upper originalPacket ∧
      ((flipPacket.comp bareExtension).map.app upper originalPacket).2 (0 : Fin 2) = false ∧
      ((flipPacket.comp bareExtension).map.app upper originalPacket).2 (1 : Fin 2) = true ∧
      packetExtension firstFamily.projection descriptor ordinal firstPacket (fun _ _ => rfl) =
        NegativeMap.id firstFamily.tail ∧
      packetExtension secondFamily.projection firstPacket bits secondPacket (fun _ _ => rfl) =
        NegativeMap.id secondFamily.tail ∧
      packetExtension (secondExtension.comp secondFamily.projection) firstPacket bits
          (secondExtension.comp secondPacket) (fun _ _ => rfl) = secondExtension ∧
      (∀ q : NegativeMap source secondFamily.tail,
        (∀ x s, (q.map.app x s).1 = firstExtension.map.app x s) →
        (∀ x s, read secondPacket x (q.map.app x s) = read suppliedSecond x s) →
        q = secondExtension) := by
  refine ⟨rfl, ?_, ?_, rfl, rfl, rfl, rfl, ?_, ?_, ?_, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro same
    exact Bool.false_ne_true (congrArg Sigma.snd same).symm
  · exact packetExtension_precomp flipFlag firstExtension firstPacket bits suppliedSecond secondOrigin
  · exact packetExtension_precomp flipPacket packetRootMap bareDescriptor bits barePacket bareOrigin
  · intro same
    have children := eq_of_heq (Sigma.mk.inj same).2
    have coordinate := congrArg (fun v : bits ⟨(1 : Fin 3), (1 : Fin 3)⟩ => v (0 : Fin 2))
      children
    exact Bool.false_ne_true coordinate
  · exact packetExtension_packet packetRootMap bareDescriptor bits barePacket bareOrigin
      upper (flipPacket.map.app upper originalPacket)
  · exact packetExtension_identity descriptor ordinal
  · exact packetExtension_identity firstPacket bits
  · exact packetExtension_reconstruct firstPacket bits secondExtension
  · intro q parents packets
    exact packetExtension_unique firstExtension firstPacket bits suppliedSecond secondOrigin
      q parents packets

/-- A different same-width vector fails the original association but may be supplied explicitly. -/
theorem same_width_replacement_requires_its_own_packet :
    (replacementExtension.map.app upper (input lengths 1 true false)).1 =
        (secondExtension.map.app upper (input lengths 1 true false)).1 ∧
      read secondPacket upper
          (replacementExtension.map.app upper (input lengths 1 true false)) ≠
        read suppliedSecond upper (input lengths 1 true false) ∧
      read secondPacket upper
          (replacementExtension.map.app upper (input lengths 1 true false)) =
        read replacement upper (input lengths 1 true false) ∧
      (secondExtension.map.app upper (input lengths 1 true false)).2 (0 : Fin 2) = true ∧
      (secondExtension.map.app upper (input lengths 1 true false)).2 (1 : Fin 2) = false ∧
      (replacementExtension.map.app upper (input lengths 1 true false)).2 (0 : Fin 2) = false ∧
      (replacementExtension.map.app upper (input lengths 1 true false)).2 (1 : Fin 2) = true := by
  refine ⟨rfl, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · intro same
    have children := eq_of_heq (Sigma.mk.inj same).2
    have coordinate := congrArg (fun v : bits ⟨(1 : Fin 3), (1 : Fin 3)⟩ => v (0 : Fin 2))
      children
    exact Bool.false_ne_true coordinate
  · exact packetExtension_packet firstExtension firstPacket bits replacement replacementOrigin
      upper (input lengths 1 true false)

/-- No stable packet descriptor can recover a live distinction erased by the strict restriction. -/
theorem merged_inputs_forbid_distinguishing_stable_packet :
    input lengths 1 true false ≠ input oneAssignment 1 true false ∧
      secondExtension.map.app upper (input lengths 1 true false) ≠
        secondExtension.map.app upper (input oneAssignment 1 true false) ∧
      read secondPacket upper
          (secondExtension.map.app upper (input lengths 1 true false)) =
        read secondPacket upper
          (secondExtension.map.app upper (input oneAssignment 1 true false)) ∧
      source.restriction.app mixedSource (input lengths 1 true false) =
        source.restriction.app mixedSource (input oneAssignment 1 true false) ∧
      ¬ (∃ p : Descriptor source Bool,
        read p upper (input lengths 1 true false) = false ∧
        read p upper (input oneAssignment 1 true false) = true) := by
  refine ⟨?_, ?_, rfl, input_merge, ?_⟩
  · intro same
    have lives : lengths = oneAssignment := congrArg
      (fun s : sourceContext.obj upper => (show Assignment both from s.1.1.1.2)) same
    exact live_different lives
  · intro same
    have lives : lengths = oneAssignment := congrArg
      (fun s : secondContext.obj upper => (show Assignment both from s.1.1.2)) same
    exact live_different lives
  · rintro ⟨p, firstRead, secondRead⟩
    have same := read_coalesces p mixedSource (input lengths 1 true false)
      (input oneAssignment 1 true false) input_merge
    change read p upper (input lengths 1 true false) =
      read p upper (input oneAssignment 1 true false) at same
    exact Bool.false_ne_true (firstRead.symm.trans (same.trans secondRead))

end Minerva.Affect.StableAppend.PacketMapExamples

/-- info: 'Minerva.Affect.StableAppend.PacketMapExamples.two_appends_retain_actual_children' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.PacketMapExamples.two_appends_retain_actual_children

/-- info: 'Minerva.Affect.StableAppend.PacketMapExamples.projection_and_world_preserve_packets' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.PacketMapExamples.projection_and_world_preserve_packets

/-- info: 'Minerva.Affect.StableAppend.PacketMapExamples.strict_restriction_and_mixed_square' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.PacketMapExamples.strict_restriction_and_mixed_square

/-- info: 'Minerva.Affect.StableAppend.PacketMapExamples.precomposition_reconstruction_and_uniqueness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.PacketMapExamples.precomposition_reconstruction_and_uniqueness

/-- info: 'Minerva.Affect.StableAppend.PacketMapExamples.same_width_replacement_requires_its_own_packet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.PacketMapExamples.same_width_replacement_requires_its_own_packet

/-- info: 'Minerva.Affect.StableAppend.PacketMapExamples.merged_inputs_forbid_distinguishing_stable_packet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.PacketMapExamples.merged_inputs_forbid_distinguishing_stable_packet
