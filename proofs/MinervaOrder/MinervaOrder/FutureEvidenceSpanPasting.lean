import MinervaOrder.FutureEvidenceSpanObservation

/-! Arbitrary typed pastings normalize to the same ordered chain of retained witnesses. -/

namespace MinervaOrder.FutureEvidence.EnumerableSpan

open CategoryTheory

universe u

variable {C : Type u} [Category.{u} C]

inductive Chain : (C ⥤ Type u) → (C ⥤ Type u) → Type (u + 1)
  | nil (A) : Chain A A
  | cons {A B D} (head : EnumerableSpan A B) (tail : Chain B D) : Chain A D

namespace Chain

variable {A B D : C ⥤ Type u}

def append : {A B D : C ⥤ Type u} → Chain A B → Chain B D → Chain A D
  | _, _, _, .nil _, rest => rest
  | _, _, _, .cons s tail, rest => .cons s (tail.append rest)

/-- The canonical right-associated span retains a determined final identity witness. -/
noncomputable def span : {A B : C ⥤ Type u} → Chain A B → EnumerableSpan A B
  | _, _, .nil A => id A
  | _, _, .cons s tail => s.comp tail.span

noncomputable def appendIso : {A B D : C ⥤ Type u} →
    (front : Chain A B) → (back : Chain B D) →
    front.span.comp back.span ≅ (front.append back).span
  | _, _, _, .nil _, back => leftUnitor back.span
  | _, _, _, .cons s tail, back => associator s tail.span back.span ≪≫
      isoComp (Iso.refl s) (appendIso tail back)

end Chain

/-- The chain index fixes the ordered leaves and their dependent endpoints. -/
inductive Pasting : {A B : C ⥤ Type u} → Chain A B → Type (u + 1)
  | nil (A) : Pasting (.nil A)
  | atom {A B} (s : EnumerableSpan A B) : Pasting (.cons s (.nil B))
  | comp {A B D} {front : Chain A B} {back : Chain B D}
      (first : Pasting front) (second : Pasting back) : Pasting (front.append back)

namespace Pasting

variable {A B D E : C ⥤ Type u} {chain : Chain A B}

noncomputable def span : {A B : C ⥤ Type u} → {chain : Chain A B} →
    Pasting chain → EnumerableSpan A B
  | _, _, _, .nil A => id A
  | _, _, _, .atom s => s
  | _, _, _, .comp p q => p.span.comp q.span

noncomputable def normalize : {A B : C ⥤ Type u} → {chain : Chain A B} →
    (p : Pasting chain) → p.span ≅ chain.span
  | _, _, _, .nil _ => Iso.refl _
  | _, _, _, .atom s => (rightUnitor s).symm
  | _, _, _, .comp p q => isoComp (normalize p) (normalize q) ≪≫ Chain.appendIso _ _

theorem den_normalize (p : Pasting chain) : p.span.den = chain.span.den :=
  iso_den p.normalize

/-- Both directions preserve the complete normalized witness, not just the denotation. -/
noncomputable def reassociate (p q : Pasting chain) : p.span ≅ q.span :=
  p.normalize ≪≫ q.normalize.symm

theorem reassociate_normalize (p q : Pasting chain) :
    (p.reassociate q).hom ≫ q.normalize.hom = p.normalize.hom := by
  simp [reassociate, Category.assoc]

theorem reassociate_refl (p : Pasting chain) : (p.reassociate p).hom = 𝟙 p.span := by
  simp [reassociate]

/-- This composition law quantifies over arbitrary finite pasting trees. -/
theorem reassociate_comp (p q r : Pasting chain) :
    (p.reassociate q).hom ≫ (q.reassociate r).hom = (p.reassociate r).hom := by
  simp [reassociate, Category.assoc]

theorem reassociate_unique (p q : Pasting chain) (f : p.span ⟶ q.span)
    (preserves : f ≫ q.normalize.hom = p.normalize.hom) : f = (p.reassociate q).hom := by
  apply (cancel_mono q.normalize.hom).mp
  rw [preserves, reassociate_normalize]

noncomputable def observe (p : Pasting chain) {O : C ⥤ Type u} (observation : chain.span.apex ⟶ O) :
    p.span.apex ⟶ O := p.normalize.hom.map ≫ observation

/-- Observation preservation is conditional on reading the shared normalized witness. -/
theorem reassociate_observe (p q : Pasting chain) {O : C ⥤ Type u}
    (observation : chain.span.apex ⟶ O) :
    (p.reassociate q).hom.map ≫ q.observe observation = p.observe observation := by
  have same := congrArg (fun f : p.span ⟶ chain.span => f.map ≫ observation)
    (p.reassociate_normalize q)
  simpa only [comp_map, Category.assoc, observe] using same

set_option backward.isDefEq.respectTransparency false in
/-- Reassociation of subexpressions commutes with composing them. -/
theorem reassociate_mapComp {front : Chain A B} {back : Chain B D}
    (p p' : Pasting front) (q q' : Pasting back) :
    mapComp (p.reassociate p').hom (q.reassociate q').hom =
      ((comp p q).reassociate (comp p' q')).hom := by
  apply (cancel_mono (comp p' q').normalize.hom).mp
  rw [reassociate_normalize]
  change mapComp (p.reassociate p').hom (q.reassociate q').hom ≫
    (mapComp p'.normalize.hom q'.normalize.hom ≫ (Chain.appendIso front back).hom) =
    mapComp p.normalize.hom q.normalize.hom ≫ (Chain.appendIso front back).hom
  rw [← Category.assoc, ← mapComp_comp, reassociate_normalize, reassociate_normalize]

/-- Rebracketing preserves the program that returns a shared witness observation. -/
theorem den_observe (p q : Pasting chain) {O : C ⥤ Type u}
    (observation : chain.span.apex ⟶ O) :
    (p.span.withOutput (p.observe observation)).den =
      (q.span.withOutput (q.observe observation)).den :=
  den_withOutput_iso (p.reassociate q) _ _ (p.reassociate_observe q observation)

/-- The uniform construction specializes to the concrete tuple associator. -/
theorem reassociate_three (S : EnumerableSpan A B) (T : EnumerableSpan B D)
    (U : EnumerableSpan D E) :
    ((comp (comp (atom S) (atom T)) (atom U)).reassociate
      (comp (front := .cons S (.nil B)) (back := .cons T (.cons U (.nil E)))
        (atom S) (comp (atom T) (atom U)))).hom = (associator S T U).hom := by
  apply Hom.ext
  rfl

end Pasting

end MinervaOrder.FutureEvidence.EnumerableSpan

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.Chain' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.Chain

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.Chain.append' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.Chain.append

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.Chain.span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.Chain.span

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.Chain.appendIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.Chain.appendIso

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.Pasting' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.Pasting

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.Pasting.span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.Pasting.span

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.Pasting.normalize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.Pasting.normalize

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.Pasting.den_normalize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.Pasting.den_normalize

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.Pasting.reassociate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.Pasting.reassociate

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.Pasting.reassociate_normalize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.Pasting.reassociate_normalize

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.Pasting.reassociate_refl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.Pasting.reassociate_refl

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.Pasting.reassociate_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.Pasting.reassociate_comp

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.Pasting.reassociate_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.Pasting.reassociate_unique

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.Pasting.observe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.Pasting.observe

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.Pasting.reassociate_observe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.Pasting.reassociate_observe

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.Pasting.reassociate_mapComp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.Pasting.reassociate_mapComp

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.Pasting.den_observe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.Pasting.den_observe

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.Pasting.reassociate_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.Pasting.reassociate_three
