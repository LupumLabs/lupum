import Minerva.Affect.StableAppend.Basic

/-! Admitted joint maps retaining an actual parent and its complete dependent packet. -/

namespace Minerva.Affect.StableAppend

open CategoryTheory MinervaOrder FunctorToTypesSlice RestrictedEvidence
open FutureEvidence Refinement

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}
  {Θ Ψ Ω : (FutureEvidence.diagram A).Elements ⥤ Type u}
  {N : NegativeTail Θ} {M : NegativeTail Ψ} {L : NegativeTail Ω} {D : Type u}

/-- The descriptor may merge parents; the actual parent is required separately. -/
theorem joint_ext (d : Descriptor N D) (V : D → Type u)
    {x : (FutureEvidence.diagram A).Elements}
    {first second : (negativeComprehension (family d V)).obj x}
    (parents : first.1 = second.1)
    (packets : read (jointPacketDescriptor d V) x first =
      read (jointPacketDescriptor d V) x second) :
    first = second := by
  rcases first with ⟨t, v⟩
  rcases second with ⟨s, w⟩
  dsimp at parents
  subst s
  exact Sigma.ext rfl (Sigma.mk.inj packets).2

private def packetValue (h : NegativeMap M N) (d : Descriptor N D) (V : D → Type u)
    (p : Descriptor M (Σ a : D, V a))
    (origin : ∀ x s, (read p x s).1 = read d x (h.map.app x s))
    (x : (FutureEvidence.diagram A).Elements) (s : Ψ.obj x) :
    (negativeComprehension (family d V)).obj x :=
  ⟨h.map.app x s, cast (congrArg V (origin x s)) (read p x s).2⟩

private theorem packetValue_packet (h : NegativeMap M N) (d : Descriptor N D)
    (V : D → Type u) (p : Descriptor M (Σ a : D, V a))
    (origin : ∀ x s, (read p x s).1 = read d x (h.map.app x s))
    (x : (FutureEvidence.diagram A).Elements) (s : Ψ.obj x) :
    read (jointPacketDescriptor d V) x (packetValue h d V p origin x s) = read p x s := by
  exact Sigma.ext (origin x s).symm (cast_heq _ _)

/-- Extend the admitted parent map by the actual child in the supplied stable packet. -/
def packetExtension (h : NegativeMap M N) (d : Descriptor N D) (V : D → Type u)
    (p : Descriptor M (Σ a : D, V a))
    (origin : ∀ x s, (read p x s).1 = read d x (h.map.app x s)) :
    NegativeMap M (negativeFamily d V).tail where
  map := {
    app x := ↾fun s => packetValue h d V p origin x s
    naturality x y f := by
      apply ConcreteCategory.hom_ext
      intro s
      apply joint_ext d V
      · exact h.map.naturality_apply f s
      · exact (packetValue_packet h d V p origin y (Ψ.map f s)).trans
          ((read_world p f s).trans
            ((packetValue_packet h d V p origin x s).symm.trans
              (read_world (jointPacketDescriptor d V) f
                (packetValue h d V p origin x s)).symm)) }
  preserves := by
    ext x s
    apply joint_ext d V
    · exact congrArg (fun α => α.app x s) h.preserves
    · exact (read_restrict (jointPacketDescriptor d V) x
          (packetValue h d V p origin ⟨x.1, x.2.upper⟩ s)).symm.trans
        ((packetValue_packet h d V p origin ⟨x.1, x.2.upper⟩ s).trans
          ((read_restrict p x s).trans
            (packetValue_packet h d V p origin ⟨x.1, x.2.lower⟩
              (M.restriction.app x s)).symm))

theorem packetExtension_parent (h : NegativeMap M N) (d : Descriptor N D)
    (V : D → Type u) (p : Descriptor M (Σ a : D, V a))
    (origin : ∀ x s, (read p x s).1 = read d x (h.map.app x s))
    (x : (FutureEvidence.diagram A).Elements) (s : Ψ.obj x) :
    ((packetExtension h d V p origin).map.app x s).1 = h.map.app x s := rfl

theorem packetExtension_packet (h : NegativeMap M N) (d : Descriptor N D)
    (V : D → Type u) (p : Descriptor M (Σ a : D, V a))
    (origin : ∀ x s, (read p x s).1 = read d x (h.map.app x s))
    (x : (FutureEvidence.diagram A).Elements) (s : Ψ.obj x) :
    read (jointPacketDescriptor d V) x ((packetExtension h d V p origin).map.app x s) =
      read p x s :=
  packetValue_packet h d V p origin x s

private theorem negativeMap_ext {Q : (FutureEvidence.diagram A).Elements ⥤ Type u}
    {K : NegativeTail Q} {first second : NegativeMap M K}
    (maps : first.map = second.map) : first = second := by
  cases first
  cases second
  cases maps
  rfl

theorem packetExtension_projection (h : NegativeMap M N) (d : Descriptor N D)
    (V : D → Type u) (p : Descriptor M (Σ a : D, V a))
    (origin : ∀ x s, (read p x s).1 = read d x (h.map.app x s)) :
    (packetExtension h d V p origin).comp (negativeFamily d V).projection = h := by
  apply negativeMap_ext
  ext x s
  rfl

theorem packetExtension_descriptor (h : NegativeMap M N) (d : Descriptor N D)
    (V : D → Type u) (p : Descriptor M (Σ a : D, V a))
    (origin : ∀ x s, (read p x s).1 = read d x (h.map.app x s)) :
    (packetExtension h d V p origin).comp (jointPacketDescriptor d V) = p := by
  apply negativeMap_ext
  ext x s
  exact packetExtension_packet h d V p origin x s

/-- Parent and complete packet observations determine the admitted joint map. -/
theorem packetExtension_unique (h : NegativeMap M N) (d : Descriptor N D)
    (V : D → Type u) (p : Descriptor M (Σ a : D, V a))
    (origin : ∀ x s, (read p x s).1 = read d x (h.map.app x s))
    (q : NegativeMap M (negativeFamily d V).tail)
    (parents : ∀ x s, (q.map.app x s).1 = h.map.app x s)
    (packets : ∀ x s, read (jointPacketDescriptor d V) x (q.map.app x s) = read p x s) :
    q = packetExtension h d V p origin := by
  apply negativeMap_ext
  ext x s
  apply joint_ext d V (parents x s)
  exact (packets x s).trans (packetExtension_packet h d V p origin x s).symm

theorem packetExtension_origin_irrel (h : NegativeMap M N) (d : Descriptor N D)
    (V : D → Type u) (p : Descriptor M (Σ a : D, V a))
    (first second : ∀ x s, (read p x s).1 = read d x (h.map.app x s)) :
    packetExtension h d V p first = packetExtension h d V p second := by
  exact packetExtension_unique h d V p second (packetExtension h d V p first)
    (packetExtension_parent h d V p first) (packetExtension_packet h d V p first)

theorem packetExtension_precomp (k : NegativeMap L M) (h : NegativeMap M N)
    (d : Descriptor N D) (V : D → Type u) (p : Descriptor M (Σ a : D, V a))
    (origin : ∀ x s, (read p x s).1 = read d x (h.map.app x s)) :
    k.comp (packetExtension h d V p origin) =
      packetExtension (k.comp h) d V (k.comp p)
        (fun x s => origin x (k.map.app x s)) := by
  apply packetExtension_unique
  · intro x s
    rfl
  · intro x s
    exact packetExtension_packet h d V p origin x (k.map.app x s)

/-- Reconstruct an existing joint map without inverting its parent projection. -/
theorem packetExtension_reconstruct (d : Descriptor N D) (V : D → Type u)
    (q : NegativeMap M (negativeFamily d V).tail) :
    packetExtension (q.comp (negativeFamily d V).projection) d V
        (q.comp (jointPacketDescriptor d V)) (fun _ _ => rfl) = q := by
  symm
  apply packetExtension_unique
  · intro x s
    rfl
  · intro x s
    rfl

theorem packetExtension_identity (d : Descriptor N D) (V : D → Type u) :
    packetExtension (negativeFamily d V).projection d V (jointPacketDescriptor d V)
        (fun _ _ => rfl) = NegativeMap.id (negativeFamily d V).tail := by
  symm
  apply packetExtension_unique
  · intro x s
    rfl
  · intro x s
    rfl

end Minerva.Affect.StableAppend

/-- info: 'Minerva.Affect.StableAppend.joint_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.joint_ext

/-- info: 'Minerva.Affect.StableAppend.packetExtension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.packetExtension

/-- info: 'Minerva.Affect.StableAppend.packetExtension_parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.packetExtension_parent

/-- info: 'Minerva.Affect.StableAppend.packetExtension_packet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.packetExtension_packet

/-- info: 'Minerva.Affect.StableAppend.packetExtension_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.packetExtension_projection

/-- info: 'Minerva.Affect.StableAppend.packetExtension_descriptor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.packetExtension_descriptor

/-- info: 'Minerva.Affect.StableAppend.packetExtension_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.packetExtension_unique

/-- info: 'Minerva.Affect.StableAppend.packetExtension_origin_irrel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.packetExtension_origin_irrel

/-- info: 'Minerva.Affect.StableAppend.packetExtension_precomp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.packetExtension_precomp

/-- info: 'Minerva.Affect.StableAppend.packetExtension_reconstruct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.packetExtension_reconstruct

/-- info: 'Minerva.Affect.StableAppend.packetExtension_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.packetExtension_identity
