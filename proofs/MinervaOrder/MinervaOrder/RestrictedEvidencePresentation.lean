import MinervaOrder.FinitePresentation
import MinervaOrder.RestrictedEvidenceSupport

namespace MinervaOrder.RestrictedEvidence

open CategoryTheory FunctorToTypesSlice

universe u v w x y

variable {C : Type u} [Category.{v} C] {D : C ⥤ Type w}
  {B : D.Elements ⥤ Type w} {s t : C}

/-- Each candidate retains the exact source context and its selected witness. -/
abbrev SupportCandidate (M : Computation B) (f : s ⟶ t) (target : M.supportContext.obj t) :=
  Σ predecessor : {d // D.map f d = target.1}, M.support.obj ⟨s, predecessor.1⟩

def SupportCandidate.point {M : Computation B} {f : s ⟶ t}
    {target : M.supportContext.obj t} (candidate : SupportCandidate M f target) :
    M.supportContext.obj s := ⟨candidate.1.1, candidate.2⟩

def SupportCandidate.arrow {M : Computation B} {f : s ⟶ t}
    {target : M.supportContext.obj t} (candidate : SupportCandidate M f target) :
    let source : D.Elements := ⟨s, candidate.1.1⟩
    let destination : D.Elements := ⟨t, target.1⟩
    source ⟶ destination :=
  CategoryOfElements.homMk _ _ f candidate.1.2

/-- Compare witnesses in the target fibre after retaining the candidate's context equation. -/
theorem SupportCandidate.matches_iff {M : Computation B} {f : s ⟶ t}
    {target : M.supportContext.obj t} (candidate : SupportCandidate M f target) :
    M.supportContext.map f candidate.point = target ↔
      B.map candidate.arrow candidate.2.1 = target.2.1 := by
  rcases target with ⟨d, b⟩
  rcases candidate with ⟨⟨c, h⟩, a⟩
  dsimp at h
  subst d
  constructor
  · intro same
    exact congrArg Subtype.val (eq_of_heq (Sigma.mk.inj same).2)
  · intro same
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext same))

/-- Context coverage and selected witnesses give exactly the support inverse fibre. -/
def supportPredecessorEquiv (M : Computation B) (f : s ⟶ t)
    (target : M.supportContext.obj t) :
    {candidate : SupportCandidate M f target // M.supportContext.map f candidate.point = target} ≃
      {point : M.supportContext.obj s // M.supportContext.map f point = target} where
  toFun candidate := ⟨candidate.1.point, candidate.2⟩
  invFun point := ⟨⟨⟨point.1.1, congrArg Sigma.fst point.2⟩, point.1.2⟩, point.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def Computation.presentSupportCandidates (M : Computation B) (f : s ⟶ t)
    (target : M.supportContext.obj t) {ContextCode : Type x}
    (contexts : FinitePresentation ContextCode {d // D.map f d = target.1})
    {WitnessCode : ContextCode → Type y}
    (producer : ∀ c, FinitePresentation (WitnessCode c)
      (M.support.obj ⟨s, (contexts.decode c).1⟩)) :
    FinitePresentation (Σ c, WitnessCode c) (SupportCandidate M f target) :=
  contexts.sigma (β := fun d => M.support.obj ⟨s, d.1⟩) producer

/-- D2 uses complete local producers and matching, never an inverse search in `B`. -/
def Computation.presentSupportPredecessors (M : Computation B) (f : s ⟶ t)
    (target : M.supportContext.obj t) {ContextCode : Type x}
    (contexts : FinitePresentation ContextCode {d // D.map f d = target.1})
    {WitnessCode : ContextCode → Type y}
    (producer : ∀ c, FinitePresentation (WitnessCode c)
      (M.support.obj ⟨s, (contexts.decode c).1⟩))
    (matchCode : (Σ c, WitnessCode c) → Bool)
    (correct : ∀ c, matchCode c = true ↔
      M.supportContext.map f
        ((M.presentSupportCandidates f target contexts producer).decode c).point = target) :
    FinitePresentation {c // matchCode c = true}
      {point : M.supportContext.obj s // M.supportContext.map f point = target} :=
  ((M.presentSupportCandidates f target contexts producer).filter
    (fun candidate => M.supportContext.map f candidate.point = target) matchCode correct).map
    (supportPredecessorEquiv M f target) (supportPredecessorEquiv M f target).surjective

theorem Computation.presentSupportPredecessors_occurrences (M : Computation B) (f : s ⟶ t)
    (target : M.supportContext.obj t) {ContextCode : Type x}
    (contexts : FinitePresentation ContextCode {d // D.map f d = target.1})
    {WitnessCode : ContextCode → Type y}
    (producer : ∀ c, FinitePresentation (WitnessCode c)
      (M.support.obj ⟨s, (contexts.decode c).1⟩))
    (matchCode : (Σ c, WitnessCode c) → Bool)
    (correct : ∀ c, matchCode c = true ↔
      M.supportContext.map f
        ((M.presentSupportCandidates f target contexts producer).decode c).point = target) :
    (M.presentSupportPredecessors f target contexts producer matchCode correct).occurrences =
      (contexts.occurrences.flatMap (fun c => (producer c).occurrences.map (Sigma.mk c))).filterMap
        (fun c => if h : matchCode c = true then some ⟨c, h⟩ else none) := rfl

end MinervaOrder.RestrictedEvidence

/-- info: 'MinervaOrder.RestrictedEvidence.SupportCandidate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.SupportCandidate

/-- info: 'MinervaOrder.RestrictedEvidence.SupportCandidate.point' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.SupportCandidate.point

/-- info: 'MinervaOrder.RestrictedEvidence.supportPredecessorEquiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.supportPredecessorEquiv

/-- info: 'MinervaOrder.RestrictedEvidence.Computation.presentSupportCandidates' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Computation.presentSupportCandidates

/-- info: 'MinervaOrder.RestrictedEvidence.Computation.presentSupportPredecessors' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Computation.presentSupportPredecessors

/-- info: 'MinervaOrder.RestrictedEvidence.Computation.presentSupportPredecessors_occurrences' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.Computation.presentSupportPredecessors_occurrences

/-- info: 'MinervaOrder.RestrictedEvidence.SupportCandidate.arrow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.SupportCandidate.arrow

/-- info: 'MinervaOrder.RestrictedEvidence.SupportCandidate.matches_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RestrictedEvidence.SupportCandidate.matches_iff
