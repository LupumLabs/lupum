import Minerva.Affect.DependentCode.ScheduledSource
import Minerva.Affect.ScheduleBank.Basic

/-! Whole-packet bank compilation, independent of direct endpoint denotation. -/

namespace Minerva.Affect.DependentCode.Scheduled

open Minerva.Affect.ScheduleBank

/-- Compile the stored expression at each emission under the one captured environment. -/
def compile {ctx : Context} {family : Family} {origin : Expr} {code : Code} {carrier : Type}
    (formed : Formed ctx family origin code) (env : BareEnv ctx carrier)
    (state : carrier) : Bank (Packet family) :=
  match formed with
  | .empty => []
  | .emit (release := release) value => [⟨release, evalOperation value env state⟩]
  | .choice first second => compile first env state ++ compile second env state
  | .gate (release := release) child => Bank.raiseTime release (compile child env state)
  | .joinCaptured (children := children) childFormed =>
      Bank.flatten (children.attach.map fun child =>
        ⟨child.val.1, compile (childFormed child.val child.property) env state⟩)
termination_by sizeOf code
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

/-- Every captured child retains its exact outer timestamp and independently compiled bank. -/
def compileCaptured {ctx : Context} {family : Family} {origin : Expr} {carrier : Type}
    (children : List (Nat × Code))
    (formed : ∀ child ∈ children, Formed ctx family origin child.2)
    (env : BareEnv ctx carrier) (state : carrier) : Bank (Bank (Packet family)) :=
  children.attach.map fun child => ⟨child.val.1, compile (formed child.val child.property) env state⟩

@[simp] theorem compile_empty {ctx : Context} {family : Family} {origin : Expr} {carrier : Type}
    (env : BareEnv ctx carrier) (state : carrier) :
    compile (Formed.empty (ctx := ctx) (family := family) (origin := origin)) env state = [] := by
  rw [compile]

@[simp] theorem compile_emit {ctx : Context} {family : Family} {origin expression : Expr}
    {release : Nat} {carrier : Type} (value : Has ctx expression (.value family origin))
    (env : BareEnv ctx carrier) (state : carrier) :
    compile (Formed.emit (release := release) value) env state = [⟨release, evalOperation value env state⟩] := by
  rw [compile]

@[simp] theorem compile_choice {ctx : Context} {family : Family} {origin : Expr} {left right : Code}
    {carrier : Type} (first : Formed ctx family origin left) (second : Formed ctx family origin right)
    (env : BareEnv ctx carrier) (state : carrier) :
    compile (.choice first second) env state = compile first env state ++ compile second env state := by
  rw [compile]

@[simp] theorem compile_gate {ctx : Context} {family : Family} {origin : Expr} {child : Code}
    {release : Nat} {carrier : Type} (formed : Formed ctx family origin child)
    (env : BareEnv ctx carrier) (state : carrier) :
    compile (Formed.gate (release := release) formed) env state = Bank.raiseTime release (compile formed env state) := by
  rw [compile]

@[simp] theorem compile_joinCaptured {ctx : Context} {family : Family} {origin : Expr}
    {children : List (Nat × Code)} {carrier : Type}
    (formed : ∀ child ∈ children, Formed ctx family origin child.2)
    (env : BareEnv ctx carrier) (state : carrier) :
    compile (.joinCaptured formed) env state = Bank.flatten (compileCaptured children formed env state) := by
  rw [compile]
  rfl

@[simp] theorem compileCaptured_nil {ctx : Context} {family : Family} {origin : Expr} {carrier : Type}
    (formed : ∀ (child : Nat × Code), child ∈ [] → Formed ctx family origin child.2)
    (env : BareEnv ctx carrier) (state : carrier) :
    compileCaptured [] formed env state = [] := rfl

@[simp] theorem compileCaptured_cons {ctx : Context} {family : Family} {origin : Expr} {carrier : Type}
    (release : Nat) (code : Code) (children : List (Nat × Code))
    (formed : ∀ child ∈ (release, code) :: children, Formed ctx family origin child.2)
    (env : BareEnv ctx carrier) (state : carrier) :
    compileCaptured ((release, code) :: children) formed env state =
      ⟨release, compile (formed (release, code) (List.mem_cons_self ..)) env state⟩ ::
      compileCaptured children (fun child member => formed child (List.mem_cons_of_mem _ member)) env state := by
  simp [compileCaptured, List.attach_cons, List.map_map]

private theorem query_compiled_children {ctx : Context} {family : Family} {origin : Expr} {carrier : Type}
    (children : List (Nat × Code))
    (formed : ∀ child ∈ children, Formed ctx family origin child.2)
    (env : BareEnv ctx carrier) (state : carrier) (endpoint : Nat)
    (correct : ∀ child (member : child ∈ children),
      Bank.query (compile (formed child member) env state) endpoint =
        queryDen (formed child member) env state endpoint) :
    (Bank.query (compileCaptured children formed env state) endpoint).flatMap
      (fun inner => Bank.query inner endpoint) = queryCaptured children formed env state endpoint := by
  induction children with
  | nil => rfl
  | cons entry children ih =>
      rcases entry with ⟨release, code⟩
      rw [compileCaptured_cons, Bank.query_cons, queryCaptured_cons]
      have headCorrect := correct (release, code) (List.mem_cons_self ..)
      have tailCorrect := ih
        (fun child member => formed child (List.mem_cons_of_mem _ member))
        (fun child member => correct child (List.mem_cons_of_mem _ member))
      split <;> simp only [List.flatMap_cons, List.nil_append,
        headCorrect, tailCorrect]

/-- The complete ordered answer agrees at every unbounded natural endpoint. -/
theorem compile_correct {ctx : Context} {family : Family} {origin : Expr} {code : Code} {carrier : Type}
    (formed : Formed ctx family origin code) (env : BareEnv ctx carrier)
    (state : carrier) (endpoint : Nat) :
    Bank.query (compile formed env state) endpoint = queryDen formed env state endpoint := by
  induction formed with
  | empty => rw [compile_empty, queryDen_empty]; rfl
  | emit value =>
      rw [compile_emit, queryDen_emit]
      simp only [Bank.query_cons, Bank.query_nil]
      rfl
  | choice first second ihFirst ihSecond =>
      rw [compile_choice, queryDen_choice, Bank.query_append, ihFirst, ihSecond]
  | @gate release code child ih =>
      rw [compile_gate, queryDen_gate]
      by_cases released : release ≤ endpoint
      · rw [if_pos released, Bank.query_raiseTime release (compile child env state) endpoint released, ih]
      · rw [if_neg released, Bank.query_raiseTime_before release (compile child env state) endpoint
          (Nat.lt_of_not_ge released)]
  | joinCaptured children ih =>
      rw [compile_joinCaptured, queryDen_joinCaptured, Bank.query_flatten]
      exact query_compiled_children _ children env state endpoint ih

/-- Alternative formation presentations retain the same complete occurrence bank. -/
theorem compile_coherent {ctx : Context} {family : Family} {origin : Expr} {code : Code} {carrier : Type}
    (first second : Formed ctx family origin code) (env : BareEnv ctx carrier) (state : carrier) :
    compile first env state = compile second env state := by
  induction first with
  | empty => cases second; rfl
  | emit value =>
      cases second with
      | emit other => simp only [compile_emit, eval_coherent value other env state]
  | choice left right ihLeft ihRight =>
      cases second with
      | choice otherLeft otherRight =>
          rw [compile_choice, compile_choice, ihLeft otherLeft, ihRight otherRight]
  | gate child ih =>
      cases second with
      | gate other => rw [compile_gate, compile_gate, ih other]
  | @joinCaptured children formed ih =>
      cases second with
      | joinCaptured other =>
          rw [compile_joinCaptured, compile_joinCaptured]
          unfold compileCaptured
          congr 1
          apply congrArg (fun action => children.attach.map action)
          funext child
          simp only [ih child.val child.property (other child.val child.property)]

/-- Every retained compiled occurrence has the program's declared origin. -/
theorem compile_origin {ctx : Context} {family : Family} {origin : Expr} {code : Code} {carrier : Type}
    (formed : Formed ctx family origin code) (annotation : Has ctx origin (.read family.domain))
    (env : BareEnv ctx carrier) (laws : EnvLaws env) (state : carrier)
    {event : Event (Packet family)} (member : event ∈ compile formed env state) :
    event.value.1 = cast (domain_interpret family) (evalOperation annotation env state) := by
  have queried : event.value ∈ Bank.query (compile formed env state) event.release :=
    Bank.mem_query.mpr ⟨event, member, Nat.le_refl _, rfl⟩
  rw [compile_correct] at queried
  exact queryDen_origin formed annotation env laws state event.release queried

end Minerva.Affect.DependentCode.Scheduled

/-! Exact public declaration axiom guards. -/

/-- info: 'Minerva.Affect.DependentCode.Scheduled.compile' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.compile

/-- info: 'Minerva.Affect.DependentCode.Scheduled.compileCaptured' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.compileCaptured

/-- info: 'Minerva.Affect.DependentCode.Scheduled.compile_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.compile_empty

/-- info: 'Minerva.Affect.DependentCode.Scheduled.compile_emit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.compile_emit

/-- info: 'Minerva.Affect.DependentCode.Scheduled.compile_choice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.compile_choice

/-- info: 'Minerva.Affect.DependentCode.Scheduled.compile_gate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.compile_gate

/-- info: 'Minerva.Affect.DependentCode.Scheduled.compile_joinCaptured' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.compile_joinCaptured

/-- info: 'Minerva.Affect.DependentCode.Scheduled.compileCaptured_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.compileCaptured_nil

/-- info: 'Minerva.Affect.DependentCode.Scheduled.compileCaptured_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.compileCaptured_cons

/-- info: 'Minerva.Affect.DependentCode.Scheduled.compile_correct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.compile_correct

/-- info: 'Minerva.Affect.DependentCode.Scheduled.compile_coherent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.compile_coherent

/-- info: 'Minerva.Affect.DependentCode.Scheduled.compile_origin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.compile_origin
