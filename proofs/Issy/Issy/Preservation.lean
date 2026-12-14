import Issy.Assumption
import Issy.Inference

namespace Issy

open Aeneas Aeneas.Std Result issy_core Minerva.Issy

structure ContextValid (context : List formula.Formula) : Prop where
  formulas : ∀ proposition ∈ context, ResourceValid proposition
  unique : context.Nodup
  bounded : context.length ≤ 32

/-- Logical validity does not recover a data-bearing derivation from a Rust sequent. -/
structure SequentValid (sequent : kernel.Theorem) : Prop where
  context : ContextValid sequent.hypotheses.val
  conclusion : ResourceValid sequent.conclusion
  derivable : Nonempty (Derivation (sequent.hypotheses.val.map decode) (decode sequent.conclusion))

namespace ContextValid

theorem filter {context : List formula.Formula} (valid : ContextValid context)
    (premise : formula.Formula) : ContextValid (context.filter (· != premise)) where
  formulas proposition member := valid.formulas proposition (List.mem_filter.mp member).1
  unique := valid.unique.filter _
  bounded := Nat.le_trans (List.length_filter_le _ _) valid.bounded

theorem union {left right : List formula.Formula} (hl : ContextValid left) (hr : ContextValid right)
    (bounded : (stableUnion left right).length ≤ 32) : ContextValid (stableUnion left right) where
  formulas proposition member := by
    rcases (stableUnion.member left right proposition).mp member with member | member
    · exact hl.formulas proposition member
    · exact hr.formulas proposition member
  unique := stableUnion.nodup hl.unique
  bounded := bounded

end ContextValid

private theorem decode_filter (context : List formula.Formula) (premise : formula.Formula)
    (valid : ∀ proposition ∈ context, ResourceValid proposition) (hp : ResourceValid premise) :
    (context.filter (· != premise)).map decode = (context.map decode).filter (· != decode premise) := by
  induction context with
  | nil => rfl
  | cons head rest ih =>
    have hh := valid head List.mem_cons_self
    have ht : ∀ proposition ∈ rest, ResourceValid proposition :=
      fun proposition member => valid proposition (List.mem_cons_of_mem _ member)
    by_cases same : head = premise
    · simp [same, ih ht]
    · have different : decode head ≠ decode premise := fun equal => same (hh.decode_injective hp equal)
      simp [same, different, ih ht]

/-- Sequent contraction selects the first matching slot; no environment agreement is inferred. -/
private def firstPosition (context : List (Minerva.Issy.Formula String))
    (proposition : Minerva.Issy.Formula String) (member : proposition ∈ context) :
    Variable context proposition :=
  match context with
  | [] => False.elim (List.not_mem_nil member)
  | head :: rest =>
    if same : head = proposition then same ▸ (Variable.here : Variable (head :: rest) head)
    else .there (firstPosition rest proposition ((List.mem_cons.mp member).resolve_left (Ne.symm same)))

private def retain (source target : List (Minerva.Issy.Formula String))
    (included : ∀ proposition ∈ source, proposition ∈ target) : Renaming source target :=
  fun slot => firstPosition target _ (included _ slot.member)

theorem assume_preserves (proposition : formula.Formula) (valid : ResourceValid proposition) :
    SequentValid (assumption proposition) where
  context := ⟨by simpa [assumption] using valid, by simp [assumption], by simp [assumption]⟩
  conclusion := valid
  derivable := ⟨assumptionEvidence proposition⟩

theorem introduce_preserves {self output : kernel.Theorem} {premise : formula.Formula}
    (valid : SequentValid self) (hp : ResourceValid premise)
    (accepted : issy_core.introduce self premise = ok (.Ok output)) : SequentValid output := by
  obtain ⟨outcome, returned, contract⟩ := introduce_total self premise valid.context.bounded hp valid.conclusion
  rw [accepted] at returned
  cases returned
  obtain ⟨context, conclusion, resources⟩ := contract
  refine ⟨context ▸ valid.context.filter premise, resources, ?_⟩
  obtain ⟨derivation⟩ := valid.derivable
  have proof := derivation.discharge (p := decode premise)
  rw [← decode_filter self.hypotheses.val premise valid.context.formulas hp, ← context,
    ← conclusion] at proof
  exact ⟨proof⟩

theorem eliminate_preserves {self argument output : kernel.Theorem}
    (hf : SequentValid self) (ha : SequentValid argument)
    (accepted : issy_core.eliminate self argument = ok (.Ok output)) : SequentValid output := by
  obtain ⟨outcome, returned, contract⟩ := eliminate_total self argument hf.context.bounded
  rw [accepted] at returned
  cases returned
  cases resources : self.conclusion with
  | mk node nodes depth => cases node with
    | Atom => simp [resources] at contract
    | Implication premise consequent =>
      simp only [resources] at contract
      obtain ⟨same, conclusion, context, bounded⟩ := contract
      have outputResources : ResourceValid output.conclusion := by
        have valid := hf.conclusion
        rw [resources] at valid
        cases valid with
        | implication _ hq => exact conclusion ▸ hq
      refine ⟨context ▸ hf.context.union ha.context (context ▸ bounded), outputResources, ?_⟩
      obtain ⟨function⟩ := hf.derivable
      obtain ⟨value⟩ := ha.derivable
      have left : Renaming (self.hypotheses.val.map decode) (output.hypotheses.val.map decode) :=
        retain _ _ (by
          intro proposition member
          obtain ⟨raw, rawMember, rfl⟩ := List.mem_map.mp member
          exact List.mem_map.mpr ⟨raw, context ▸ (stableUnion.member _ _ _).mpr (.inl rawMember), rfl⟩)
      have right : Renaming (argument.hypotheses.val.map decode) (output.hypotheses.val.map decode) :=
        retain _ _ (by
          intro proposition member
          obtain ⟨raw, rawMember, rfl⟩ := List.mem_map.mp member
          exact List.mem_map.mpr ⟨raw, context ▸ (stableUnion.member _ _ _).mpr (.inr rawMember), rfl⟩)
      rw [resources] at function
      change Derivation _ (.imp (decode premise) (decode consequent)) at function
      rw [same, ← conclusion] at function
      exact ⟨.applyIn left right function value⟩

/-- Reachability through successful selected kernel calls, with canonical formula inputs. -/
inductive Inferred : kernel.Theorem → Prop where
  | assume {proposition output} (valid : ResourceValid proposition)
      (returned : issy_core.assume proposition = ok output) : Inferred output
  | introduce {self premise output} (prior : Inferred self) (valid : ResourceValid premise)
      (returned : issy_core.introduce self premise = ok (.Ok output)) : Inferred output
  | eliminate {self argument output} (function : Inferred self) (value : Inferred argument)
      (returned : issy_core.eliminate self argument = ok (.Ok output)) : Inferred output

theorem Inferred.valid {output : kernel.Theorem} (inferred : Inferred output) : SequentValid output := by
  induction inferred with
  | assume valid returned =>
    rw [assume_exact] at returned
    cases returned
    exact assume_preserves _ valid
  | introduce _ valid returned ih => exact introduce_preserves ih valid returned
  | eliminate _ _ returned ihf iha => exact eliminate_preserves ihf iha returned

/-- Logical merging cannot preserve two disagreeing environments for the same hypothesis. -/
theorem contraction_requires_agreement :
    let proposition : Minerva.Issy.Formula String := .atom "P"
    let function : Derivation [proposition] (.imp proposition proposition) :=
      .introduce (.hypothesis .here)
    let argument : Derivation [proposition] proposition := .hypothesis .here
    let slots : Renaming [proposition] [proposition] :=
      retain [proposition] [proposition] (fun _ member => member)
    let atoms : String → Type := fun _ => Nat
    let left : Environment atoms [proposition] :=
      Environment.extend (p := proposition) (Environment.empty atoms) (7 : Nat)
    let right : Environment atoms [proposition] :=
      Environment.extend (p := proposition) (Environment.empty atoms) (9 : Nat)
    (Derivation.applyIn slots slots function argument).interpret atoms left ≠
      function.interpret atoms left (argument.interpret atoms right) := by
  simp [retain, firstPosition, Renaming.lift, Derivation.applyIn, Derivation.rename, Derivation.interpret,
    Environment.extend]
  change (7 : Nat) ≠ 9
  decide

end Issy

/-- info: 'Issy.ContextValid.filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.ContextValid.filter

/-- info: 'Issy.ContextValid.union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.ContextValid.union

/-- info: 'Issy.assume_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.assume_preserves

/-- info: 'Issy.introduce_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.introduce_preserves

/-- info: 'Issy.eliminate_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.eliminate_preserves

/-- info: 'Issy.Inferred.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Inferred.valid

/-- info: 'Issy.contraction_requires_agreement' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Issy.contraction_requires_agreement
