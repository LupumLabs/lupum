import Minerva.Affect.DependentCode.Interpretation

/-! Finite scheduled syntax producing whole dependent packets at one fixed capture. -/

namespace Minerva.Affect.DependentCode.Scheduled

/-- Emissions contain raw expressions; captured children are finite source data. -/
inductive Code where
  | empty
  | emit (release : Nat) (expression : Expr)
  | choice (left right : Code)
  | gate (release : Nat) (child : Code)
  | joinCaptured (children : List (Nat × Code))

/-- Every emission has the same declared family and dependent origin. -/
inductive Formed (ctx : Context) (family : Family) (origin : Expr) : Code → Type where
  | empty : Formed ctx family origin .empty
  | emit {release : Nat} {expression : Expr}
      (value : Has ctx expression (.value family origin)) :
      Formed ctx family origin (.emit release expression)
  | choice {left right : Code}
      (first : Formed ctx family origin left) (second : Formed ctx family origin right) :
      Formed ctx family origin (.choice left right)
  | gate {release : Nat} {child : Code} (formed : Formed ctx family origin child) :
      Formed ctx family origin (.gate release child)
  | joinCaptured {children : List (Nat × Code)}
      (formed : ∀ child ∈ children, Formed ctx family origin child.2) :
      Formed ctx family origin (.joinCaptured children)

/-- Even an empty program retains prefix formation and its declared origin read. -/
structure Program (ctx : Context) (family : Family) (origin : Expr) where
  raw : Code
  context : CtxOK ctx
  originTyping : Has ctx origin (.read family.domain)
  formed : Formed ctx family origin raw

/-- Direct endpoint denotation does not use occurrence banks or their compiler. -/
def queryDen {ctx : Context} {family : Family} {origin : Expr} {code : Code} {carrier : Type}
    (formed : Formed ctx family origin code) (env : BareEnv ctx carrier)
    (state : carrier) (endpoint : Nat) : List (Packet family) :=
  match formed with
  | .empty => []
  | .emit (release := release) value =>
      if release ≤ endpoint then [evalOperation value env state] else []
  | .choice first second => queryDen first env state endpoint ++ queryDen second env state endpoint
  | .gate (release := release) child =>
      if release ≤ endpoint then queryDen child env state endpoint else []
  | .joinCaptured (children := children) childFormed =>
      children.attach.flatMap fun child =>
        if child.val.1 ≤ endpoint then
          queryDen (childFormed child.val child.property) env state endpoint else []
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

/-- The same endpoint is used for every retained source child. -/
def queryCaptured {ctx : Context} {family : Family} {origin : Expr} {carrier : Type}
    (children : List (Nat × Code))
    (formed : ∀ child ∈ children, Formed ctx family origin child.2)
    (env : BareEnv ctx carrier) (state : carrier) (endpoint : Nat) : List (Packet family) :=
  children.attach.flatMap fun child =>
    if child.val.1 ≤ endpoint then queryDen (formed child.val child.property) env state endpoint else []

@[simp] theorem queryDen_empty {ctx : Context} {family : Family} {origin : Expr} {carrier : Type}
    (env : BareEnv ctx carrier) (state : carrier) (endpoint : Nat) :
    queryDen (Formed.empty (ctx := ctx) (family := family) (origin := origin)) env state endpoint = [] := by
  rw [queryDen]

@[simp] theorem queryDen_emit {ctx : Context} {family : Family} {origin expression : Expr}
    {release : Nat} {carrier : Type} (value : Has ctx expression (.value family origin))
    (env : BareEnv ctx carrier) (state : carrier) (endpoint : Nat) :
    queryDen (Formed.emit (release := release) value) env state endpoint =
      if release ≤ endpoint then [evalOperation value env state] else [] := by
  rw [queryDen]
  rfl

@[simp] theorem queryDen_choice {ctx : Context} {family : Family} {origin : Expr} {left right : Code}
    {carrier : Type} (first : Formed ctx family origin left) (second : Formed ctx family origin right)
    (env : BareEnv ctx carrier) (state : carrier) (endpoint : Nat) :
    queryDen (.choice first second) env state endpoint =
      queryDen first env state endpoint ++ queryDen second env state endpoint := by
  rw [queryDen]

@[simp] theorem queryDen_gate {ctx : Context} {family : Family} {origin : Expr} {child : Code}
    {release : Nat} {carrier : Type} (formed : Formed ctx family origin child)
    (env : BareEnv ctx carrier) (state : carrier) (endpoint : Nat) :
    queryDen (Formed.gate (release := release) formed) env state endpoint =
      if release ≤ endpoint then queryDen formed env state endpoint else [] := by
  rw [queryDen]

@[simp] theorem queryDen_joinCaptured {ctx : Context} {family : Family} {origin : Expr}
    {children : List (Nat × Code)} {carrier : Type}
    (formed : ∀ child ∈ children, Formed ctx family origin child.2)
    (env : BareEnv ctx carrier) (state : carrier) (endpoint : Nat) :
    queryDen (.joinCaptured formed) env state endpoint = queryCaptured children formed env state endpoint := by
  rw [queryDen]
  rfl

@[simp] theorem queryCaptured_nil {ctx : Context} {family : Family} {origin : Expr} {carrier : Type}
    (formed : ∀ (child : Nat × Code), child ∈ [] → Formed ctx family origin child.2)
    (env : BareEnv ctx carrier) (state : carrier) (endpoint : Nat) :
    queryCaptured [] formed env state endpoint = [] := rfl

@[simp] theorem queryCaptured_cons {ctx : Context} {family : Family} {origin : Expr} {carrier : Type}
    (release : Nat) (code : Code) (children : List (Nat × Code))
    (formed : ∀ child ∈ (release, code) :: children, Formed ctx family origin child.2)
    (env : BareEnv ctx carrier) (state : carrier) (endpoint : Nat) :
    queryCaptured ((release, code) :: children) formed env state endpoint =
      (if release ≤ endpoint then
        queryDen (formed (release, code) (List.mem_cons_self ..)) env state endpoint else []) ++
      queryCaptured children (fun child member => formed child (List.mem_cons_of_mem _ member))
        env state endpoint := by
  simp [queryCaptured, List.attach_cons, List.flatMap_map]

/-- Formation certificates do not select alternative packet computations. -/
theorem queryDen_coherent {ctx : Context} {family : Family} {origin : Expr} {code : Code}
    {carrier : Type} (first second : Formed ctx family origin code)
    (env : BareEnv ctx carrier) (state : carrier) (endpoint : Nat) :
    queryDen first env state endpoint = queryDen second env state endpoint := by
  induction first with
  | empty => cases second; rfl
  | emit value =>
      cases second with
      | emit other => simp only [queryDen_emit, eval_coherent value other env state]
  | choice left right ihLeft ihRight =>
      cases second with
      | choice otherLeft otherRight =>
          rw [queryDen_choice, queryDen_choice, ihLeft otherLeft, ihRight otherRight]
  | gate child ih =>
      cases second with
      | gate other => rw [queryDen_gate, queryDen_gate, ih other]
  | @joinCaptured children formed ih =>
      cases second with
      | joinCaptured other =>
          rw [queryDen_joinCaptured, queryDen_joinCaptured]
          unfold queryCaptured
          apply congrArg (fun action => children.attach.flatMap action)
          funext child
          simp only [ih child.val child.property (other child.val child.property)]

/-- Every answer has the declared origin under the separately established field laws. -/
theorem queryDen_origin {ctx : Context} {family : Family} {origin : Expr} {code : Code}
    {carrier : Type} (formed : Formed ctx family origin code)
    (annotation : Has ctx origin (.read family.domain)) (env : BareEnv ctx carrier)
    (laws : EnvLaws env) (state : carrier) (endpoint : Nat) {value : Packet family}
    (member : value ∈ queryDen formed env state endpoint) :
    value.1 = cast (domain_interpret family) (evalOperation annotation env state) := by
  induction formed with
  | empty => simp at member
  | emit operation =>
      rw [queryDen_emit] at member
      split at member
      next released =>
        have same := List.mem_singleton.mp member
        subst value
        exact (origin_sound operation env laws state).trans
          (congrArg (cast (domain_interpret family))
            (eval_coherent (Has.originRead operation) annotation env state))
      next absent => exact False.elim (List.not_mem_nil member)
  | choice first second ihFirst ihSecond =>
      rw [queryDen_choice, List.mem_append] at member
      exact member.elim ihFirst ihSecond
  | gate child ih =>
      rw [queryDen_gate] at member
      split at member
      next released => exact ih member
      next absent => simp at member
  | joinCaptured children ih =>
      rw [queryDen_joinCaptured, queryCaptured] at member
      obtain ⟨child, _, retained⟩ := List.mem_flatMap.mp member
      split at retained
      next released => exact ih child.val child.property retained
      next absent => simp at retained

end Minerva.Affect.DependentCode.Scheduled

/-! Exact public declaration axiom guards. -/

/-- info: 'Minerva.Affect.DependentCode.Scheduled.Code' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.Code

/-- info: 'Minerva.Affect.DependentCode.Scheduled.Formed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.Formed

/-- info: 'Minerva.Affect.DependentCode.Scheduled.Program' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.Program

/-- info: 'Minerva.Affect.DependentCode.Scheduled.queryDen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.queryDen

/-- info: 'Minerva.Affect.DependentCode.Scheduled.queryCaptured' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.queryCaptured

/-- info: 'Minerva.Affect.DependentCode.Scheduled.queryDen_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.queryDen_empty

/-- info: 'Minerva.Affect.DependentCode.Scheduled.queryDen_emit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.queryDen_emit

/-- info: 'Minerva.Affect.DependentCode.Scheduled.queryDen_choice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.queryDen_choice

/-- info: 'Minerva.Affect.DependentCode.Scheduled.queryDen_gate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.queryDen_gate

/-- info: 'Minerva.Affect.DependentCode.Scheduled.queryDen_joinCaptured' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.queryDen_joinCaptured

/-- info: 'Minerva.Affect.DependentCode.Scheduled.queryCaptured_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.queryCaptured_nil

/-- info: 'Minerva.Affect.DependentCode.Scheduled.queryCaptured_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.queryCaptured_cons

/-- info: 'Minerva.Affect.DependentCode.Scheduled.queryDen_coherent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.queryDen_coherent

/-- info: 'Minerva.Affect.DependentCode.Scheduled.queryDen_origin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.queryDen_origin
