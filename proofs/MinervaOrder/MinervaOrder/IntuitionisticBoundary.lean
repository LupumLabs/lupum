import MinervaOrder.IntuitionisticCompletion
import MinervaOrder.IntuitionisticPresentation
import MinervaOrder.IntuitionisticProgram

/-! Recorded paths or pending boundaries cover every completion future. -/

namespace MinervaOrder.Intuitionistic.Completion

universe u v

variable {Known : Type u} {Atom : Type v} {P : Exploration Known Atom}

theorem reach_boundary (C : Completion P) {w : Known} {v : C.World}
    (reachable : C.system.Reach (C.embed w) v) :
    (∃ k, P.system.Reach w k ∧ C.embed k = v) ∨
      ∃ p, P.system.Reach w p ∧ ¬P.closed p ∧ C.system.Reach (C.embed p) v := by
  classical
  induction reachable with
  | refl => exact Or.inl ⟨w, Relation.ReflTransGen.refl, rfl⟩
  | @tail v z _ move ih =>
    obtain ⟨label, step⟩ := move
    cases label
    rcases ih with ⟨k, recorded, rfl⟩ | ⟨p, recorded, pending, future⟩
    · by_cases closed : P.closed k
      · obtain ⟨next, edge, equal⟩ := C.closed k closed z step
        exact Or.inl ⟨next, Spine.LTS.Reach.tail recorded edge, equal⟩
      · exact Or.inr ⟨k, recorded, closed,
          Spine.LTS.Reach.tail Relation.ReflTransGen.refl step⟩
    · exact Or.inr ⟨p, recorded, pending, Spine.LTS.Reach.tail future step⟩

theorem forces_imp_boundary (C : Completion P) (w : Known) (φ ψ : Formula Atom) :
    C.Forces w (.imp φ ψ) ↔
      (∀ k, P.system.Reach w k → C.Forces k φ → C.Forces k ψ) ∧
      ∀ p, P.system.Reach w p → ¬P.closed p → C.Forces p (.imp φ ψ) := by
  constructor
  · intro truth
    constructor
    · intro k recorded antecedent
      exact truth ⟨C.embed k⟩ (C.reach recorded) antecedent
    · intro p recorded _
      exact C.model.forces_mono (.imp φ ψ) (C.reach recorded) truth
  · rintro ⟨localRules, pendingRules⟩ ⟨v⟩ reachable antecedent
    rcases C.reach_boundary reachable with ⟨k, recorded, rfl⟩ |
      ⟨p, recorded, pending, future⟩
    · exact localRules k recorded antecedent
    · exact pendingRules p recorded pending ⟨v⟩ future antecedent

end MinervaOrder.Intuitionistic.Completion

namespace MinervaOrder.Intuitionistic.Finite.Presentation

universe u

variable {n : ℕ} {F : Frame n} {Atom : Type u}

def boundaryImp (P : Presentation F) (antecedent consequent pending : Fin n → Bool)
    (w : Fin n) : Bool :=
  if (P.rows w).closed then
    futureImp F antecedent consequent w &&
      (List.finRange n).all fun p => !F.access w p || (P.rows p).closed || pending p
  else pending w

theorem boundaryImp_iff (P : Presentation F) (M : Model F Atom)
    (C : Completion (P.exploration M)) (φ ψ : Formula Atom)
    (antecedent consequent pending : Fin n → Bool)
    (left : ∀ w, antecedent w = true ↔ C.Forces w φ)
    (right : ∀ w, consequent w = true ↔ C.Forces w ψ)
    (boundary : ∀ w, (P.rows w).closed = false →
      (pending w = true ↔ C.Forces w (.imp φ ψ))) (w : Fin n) :
    P.boundaryImp antecedent consequent pending w = true ↔ C.Forces w (.imp φ ψ) := by
  cases closed : (P.rows w).closed with
  | false => simpa only [boundaryImp, closed, Bool.false_eq_true, ↓reduceIte] using boundary w closed
  | true =>
    simp only [boundaryImp, closed, ↓reduceIte, Bool.and_eq_true, futureImp_iff,
      List.all_eq_true, List.mem_finRange, forall_const]
    rw [C.forces_imp_boundary]
    constructor
    · rintro ⟨localRules, pendingRules⟩
      constructor
      · intro k recorded truth
        exact (right k).mp (localRules k ((P.access_iff_reach w k).mpr recorded) ((left k).mpr truth))
      · intro p recorded notClosed
        have accessible := (P.access_iff_reach w p).mpr recorded
        have isPending : (P.rows p).closed = false := Bool.eq_false_iff.mpr notClosed
        apply (boundary p isPending).mp
        simpa only [accessible, isPending, Bool.not_true, Bool.false_or] using pendingRules p
    · rintro ⟨localRules, pendingRules⟩
      constructor
      · intro k accessible truth
        exact (right k).mpr (localRules k ((P.access_iff_reach w k).mp accessible) ((left k).mp truth))
      · intro p
        cases accessible : F.access w p with
        | false => simp
        | true =>
          cases isClosed : (P.rows p).closed with
          | true => simp
          | false =>
            have truth := (boundary p isClosed).mpr
              (pendingRules p ((P.access_iff_reach w p).mp accessible)
                (by change (P.rows p).closed ≠ true; simp [isClosed]))
            simp [truth]

end MinervaOrder.Intuitionistic.Finite.Presentation

namespace MinervaOrder.Intuitionistic.Finite

universe u

variable {n k : ℕ} {F : Frame n} {Atom : Type u}

namespace Instruction

def Pending (P : Presentation F) (M : Model F Atom) (C : Completion (P.exploration M))
    (formulas : Fin k → Formula Atom) (pending : Fin n → Bool) : Instruction Atom k → Prop
  | .imp a b => ∀ w, (P.rows w).closed = false →
      (pending w = true ↔ C.Forces w (.imp (formulas a) (formulas b)))
  | _ => True

def reconstruct (P : Presentation F) (M : Model F Atom) (prior : Fin k → Fin n → Bool)
    (pending : Fin n → Bool) : Instruction Atom k → Fin n → Bool
  | .atom a, w => M.value a w
  | .bot, _ => false
  | .top, _ => true
  | .and a b, w => prior a w && prior b w
  | .or a b, w => prior a w || prior b w
  | .imp a b, w => P.boundaryImp (prior a) (prior b) pending w

theorem reconstruct_iff (P : Presentation F) (M : Model F Atom)
    (C : Completion (P.exploration M)) (formulas : Fin k → Formula Atom)
    (prior : Fin k → Fin n → Bool) (pending : Fin n → Bool) (node : Instruction Atom k)
    (earlier : ∀ i w, prior i w = true ↔ C.Forces w (formulas i))
    (boundary : node.Pending P M C formulas pending) (w : Fin n) :
    node.reconstruct P M prior pending w = true ↔ C.Forces w (node.formula formulas) := by
  cases node with
  | atom a => exact (C.atoms w a).symm
  | bot => simp [reconstruct, formula, Completion.Forces, Intuitionistic.Model.Forces]
  | top => simp [reconstruct, formula, Formula.top, Completion.Forces, Intuitionistic.Model.Forces]
  | and a b =>
    simp only [reconstruct, formula, Bool.and_eq_true, Completion.Forces, Intuitionistic.Model.Forces]
    exact and_congr (earlier a w) (earlier b w)
  | or a b =>
    simp only [reconstruct, formula, Bool.or_eq_true, Completion.Forces, Intuitionistic.Model.Forces]
    exact or_congr (earlier a w) (earlier b w)
  | imp a b =>
    exact P.boundaryImp_iff M C (formulas a) (formulas b)
      (prior a) (prior b) pending (earlier a) (earlier b) boundary w

end Instruction

namespace Program

def Pending (P : Presentation F) (M : Model F Atom) (C : Completion (P.exploration M)) :
    {k : ℕ} → Program Atom k → (Fin k → Fin n → Bool) → Prop
  | _, .nil, _ => True
  | _, .snoc prior node, pending =>
      prior.Pending P M C (fun i => pending i.castSucc) ∧
        node.Pending P M C prior.formulas (pending (Fin.last _))

def reconstruct (P : Presentation F) (M : Model F Atom) :
    {k : ℕ} → Program Atom k → (Fin k → Fin n → Bool) → Fin k → Fin n → Bool
  | _, .nil, _ => Fin.elim0
  | _, .snoc prior node, pending =>
      let earlier := prior.reconstruct P M (fun i => pending i.castSucc)
      Fin.lastCases (node.reconstruct P M earlier (pending (Fin.last _))) earlier

theorem reconstruct_iff (P : Presentation F) (M : Model F Atom)
    (C : Completion (P.exploration M)) (code : Program Atom k)
    (pending : Fin k → Fin n → Bool) (boundary : code.Pending P M C pending) :
    ∀ i w, code.reconstruct P M pending i w = true ↔ C.Forces w (code.formulas i) := by
  induction code with
  | nil => exact fun i => Fin.elim0 i
  | snoc prior node ih =>
    have earlier := ih (fun i => pending i.castSucc) boundary.1
    intro i w
    induction i using Fin.lastCases with
    | cast i => simpa only [reconstruct, formulas, Fin.lastCases_castSucc] using earlier i w
    | last =>
      simpa only [reconstruct, formulas, Fin.lastCases_last] using
        node.reconstruct_iff P M C prior.formulas
          (prior.reconstruct P M (fun i => pending i.castSucc))
          (pending (Fin.last _)) earlier boundary.2 w

end Program

end MinervaOrder.Intuitionistic.Finite

/-- info: 'MinervaOrder.Intuitionistic.Completion.reach_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Completion.reach_boundary

/-- info: 'MinervaOrder.Intuitionistic.Completion.forces_imp_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Completion.forces_imp_boundary

/-- info: 'MinervaOrder.Intuitionistic.Finite.Presentation.boundaryImp_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Presentation.boundaryImp_iff

/-- info: 'MinervaOrder.Intuitionistic.Finite.Instruction.reconstruct_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Instruction.reconstruct_iff

/-- info: 'MinervaOrder.Intuitionistic.Finite.Program.reconstruct_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Program.reconstruct_iff
