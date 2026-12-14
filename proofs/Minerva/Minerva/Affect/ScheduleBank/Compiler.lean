import Minerva.Affect.ScheduleBank.Source
import Minerva.Affect.ScheduleBank.Basic

/-! Compilation preserves every ordered source query at its absolute endpoint. -/

namespace Minerva.Affect.ScheduleBank

namespace Source

/-- Compile only the finite children actually captured in the source. -/
def compile : Source → Bank Bool
  | .empty => []
  | .emit release value => [⟨release, value⟩]
  | .choice left right => compile left ++ compile right
  | .gate release child => Bank.raiseTime release (compile child)
  | .negate child => Bank.map Bool.not (compile child)
  | .joinCaptured children => Bank.flatten (children.attach.map fun child =>
      ⟨child.val.1, compile child.val.2⟩)
termination_by source => sizeOf source
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | have childBound := List.sizeOf_lt_of_mem child.property
      have pairBound : sizeOf child.val.2 < sizeOf child.val := by
        rcases child with ⟨⟨release, source⟩, member⟩
        simp
        omega
      omega

private theorem compile_joinCaptured (children : List (Nat × Source)) :
    compile (.joinCaptured children) =
      Bank.flatten (children.map fun child => ⟨child.1, compile child.2⟩) := by
  rw [compile]
  exact congrArg Bank.flatten (List.attach_map_val (l := children)
    (f := fun child => (⟨child.1, compile child.2⟩ : Event (Bank Bool))))

private theorem query_compiled_children (children : List (Nat × Source)) (n : Nat) :
    (∀ child ∈ children, Bank.query (compile child.2) n = queryDen child.2 n) →
    (Bank.query (children.map fun child =>
      (⟨child.1, compile child.2⟩ : Event (Bank Bool))) n).flatMap
        (fun inner => Bank.query inner n) = queryCaptured children n := by
  induction children with
  | nil => intro _; rfl
  | cons entry children ih =>
    intro correct
    rcases entry with ⟨release, child⟩
    have headCorrect := correct (release, child) (List.mem_cons_self ..)
    have tailCorrect := ih (fun entry member =>
      correct entry (List.mem_cons_of_mem _ member))
    simp only [List.map_cons, Bank.query_cons, queryCaptured_cons]
    by_cases released : release ≤ n
    · simp only [if_pos released, List.flatMap_cons, headCorrect, tailCorrect]
    · simp only [if_neg released, List.nil_append, tailCorrect]

/-- Every endpoint preserves the full ordered answer, including repetitions. -/
theorem compile_correct (source : Source) (n : Nat) :
    Bank.query (compile source) n = source.queryDen n := by
  induction source using induction_all with
  | empty => rw [compile, queryDen_empty]; rfl
  | emit release value =>
    rw [compile, queryDen_emit]
    simp only [Bank.query_cons, Bank.query_nil]
  | choice left right leftIH rightIH =>
    rw [compile, queryDen_choice, Bank.query_append, leftIH, rightIH]
  | gate release child ih =>
    rw [compile, queryDen_gate]
    by_cases released : release ≤ n
    · rw [if_pos released, Bank.query_raiseTime release (compile child) n released, ih]
    · rw [if_neg released, Bank.query_raiseTime_before release (compile child) n
        (Nat.lt_of_not_ge released)]
  | negate child ih =>
    rw [compile, queryDen_negate, Bank.query_map, ih]
  | joinCaptured children ih =>
    rw [compile_joinCaptured, queryDen_joinCaptured, Bank.query_flatten]
    exact query_compiled_children children n ih

/-- Persistence is membership preservation, not an ordered-prefix claim. -/
theorem queryDen_mono (source : Source) {n m : Nat} (later : n ≤ m)
    {value : Bool} (member : value ∈ source.queryDen n) :
    value ∈ source.queryDen m := by
  rw [← compile_correct source n] at member
  rw [← compile_correct source m]
  exact Bank.query_mono (compile source) later member

/-- The finite bank observation is exact over all endpoints after any anchor. -/
theorem compile_observe_true (source : Source) (predicate : Bool → Bool) (anchor : Nat) :
    Bank.observe predicate (compile source) = true ↔
      ∃ n, anchor ≤ n ∧ ∃ value ∈ source.queryDen n, predicate value = true := by
  rw [Bank.observe_true (compile source) predicate anchor]
  simp only [compile_correct]

/-- A false observation excludes every matching answer in the complete future chain. -/
theorem compile_observe_false (source : Source) (predicate : Bool → Bool) (anchor : Nat) :
    Bank.observe predicate (compile source) = false ↔
      ¬∃ n, anchor ≤ n ∧ ∃ value ∈ source.queryDen n, predicate value = true := by
  rw [Bank.observe_false (compile source) predicate anchor]
  simp only [compile_correct]

end Source

end Minerva.Affect.ScheduleBank

/-- info: 'Minerva.Affect.ScheduleBank.Source.compile' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Source.compile

/-- info: 'Minerva.Affect.ScheduleBank.Source.compile_correct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Source.compile_correct

/-- info: 'Minerva.Affect.ScheduleBank.Source.queryDen_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Source.queryDen_mono

/-- info: 'Minerva.Affect.ScheduleBank.Source.compile_observe_true' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Source.compile_observe_true

/-- info: 'Minerva.Affect.ScheduleBank.Source.compile_observe_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Source.compile_observe_false
