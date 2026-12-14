import Minerva.Affect.DependentCode.ScheduledCompiler
import Minerva.Affect.DependentCode.InterpretationSubstitution

/-! Structural typed substitution preserves complete scheduled packet denotations and banks. -/

namespace Minerva.Affect.DependentCode.Scheduled

open Minerva.Affect.ScheduleBank

deriving instance DecidableEq for Expr, EqPlan
attribute [-instance] instDecidableEqExpr instDecidableEqEqPlan
attribute [local instance] instDecidableEqExpr instDecidableEqEqPlan

mutual
  private def sameCode (first second : Code) : Bool :=
    match first, second with
    | .empty, .empty => true
    | .emit release expression, .emit otherRelease otherExpression =>
        decide (release = otherRelease ∧ expression = otherExpression)
    | .choice left right, .choice otherLeft otherRight =>
        sameCode left otherLeft && sameCode right otherRight
    | .gate release child, .gate otherRelease otherChild =>
        decide (release = otherRelease) && sameCode child otherChild
    | .joinCaptured children, .joinCaptured otherChildren => sameChildren children otherChildren
    | _, _ => false
  termination_by sizeOf first

  private def sameChildren (first second : List (Nat × Code)) : Bool :=
    match first, second with
    | [], [] => true
    | (release, child) :: rest, (otherRelease, otherChild) :: otherRest =>
        decide (release = otherRelease) && sameCode child otherChild && sameChildren rest otherRest
    | _, _ => false
  termination_by sizeOf first
end

mutual
  private theorem sameCode_true_iff (first second : Code) : sameCode first second = true ↔ first = second := by
    cases first with
    | empty => cases second <;> simp [sameCode]
    | emit release expression => cases second <;> simp [sameCode]
    | choice left right =>
        cases second <;> simp only [sameCode, Bool.and_eq_true, reduceCtorEq, Code.choice.injEq]
        rename_i otherLeft otherRight
        exact and_congr (sameCode_true_iff left otherLeft) (sameCode_true_iff right otherRight)
    | gate release child =>
        cases second <;> simp only [sameCode, Bool.and_eq_true, decide_eq_true_eq,
          reduceCtorEq, Code.gate.injEq]
        rename_i otherRelease otherChild
        exact and_congr Iff.rfl (sameCode_true_iff child otherChild)
    | joinCaptured children =>
        cases second <;> simp only [sameCode, reduceCtorEq, Code.joinCaptured.injEq]
        rename_i otherChildren
        exact sameChildren_true_iff children otherChildren
  termination_by sizeOf first

  private theorem sameChildren_true_iff (first second : List (Nat × Code)) :
      sameChildren first second = true ↔ first = second := by
    cases first with
    | nil => cases second <;> simp [sameChildren]
    | cons head tail =>
        cases second with
        | nil => simp [sameChildren]
        | cons other rest =>
            rcases head with ⟨release, child⟩
            rcases other with ⟨otherRelease, otherChild⟩
            simp only [sameChildren, Bool.and_eq_true, decide_eq_true_eq, List.cons.injEq, Prod.mk.injEq]
            rw [sameCode_true_iff child otherChild, sameChildren_true_iff tail rest]
  termination_by sizeOf first
end

private instance codeDecidableEq : DecidableEq Code := fun first second =>
  if same : sameCode first second = true then
    isTrue ((sameCode_true_iff first second).mp same)
  else isFalse (fun equal => same ((sameCode_true_iff first second).mpr equal))

/-- Traverse every emission with the existing full raw-expression substitution. -/
def Code.subst (code : Code) (rootImage : Expr) (image : Nat → Expr) : Code :=
  match code with
  | .empty => .empty
  | .emit release expression => .emit release (expression.subst rootImage image)
  | .choice first second => .choice (first.subst rootImage image) (second.subst rootImage image)
  | .gate release child => .gate release (child.subst rootImage image)
  | .joinCaptured children =>
      .joinCaptured (children.attach.map fun child => (child.val.1, child.val.2.subst rootImage image))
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

@[simp] theorem Code.subst_joinCaptured (children : List (Nat × Code)) (rootImage : Expr)
    (image : Nat → Expr) :
    (Code.joinCaptured children).subst rootImage image =
      .joinCaptured (children.map fun child => (child.1, child.2.subst rootImage image)) := by
  rw [Code.subst]
  exact congrArg Code.joinCaptured (List.attach_map_val (l := children)
    (f := fun child => (child.1, child.2.subst rootImage image)))

@[simp] theorem Code.subst_empty (rootImage : Expr) (image : Nat → Expr) :
    Code.empty.subst rootImage image = .empty := by rw [Code.subst]

@[simp] theorem Code.subst_emit (release : Nat) (expression rootImage : Expr) (image : Nat → Expr) :
    (Code.emit release expression).subst rootImage image = .emit release (expression.subst rootImage image) := by
  rw [Code.subst]

@[simp] theorem Code.subst_choice (first second : Code) (rootImage : Expr) (image : Nat → Expr) :
    (Code.choice first second).subst rootImage image =
      .choice (first.subst rootImage image) (second.subst rootImage image) := by rw [Code.subst]

@[simp] theorem Code.subst_gate (release : Nat) (child : Code) (rootImage : Expr) (image : Nat → Expr) :
    (Code.gate release child).subst rootImage image = .gate release (child.subst rootImage image) := by rw [Code.subst]

private def applyValue {source target : Context} {family : Family} {origin expression : Expr}
    (σ : TypedSubst source target) (value : Has target expression (.value family origin)) :
    Has source (expression.subst σ.data.root.raw σ.data.image)
      (.value family (origin.subst σ.data.root.raw σ.data.image)) := σ.applyHas value

private theorem applyValue_eval {source target : Context} {family : Family} {origin expression : Expr}
    {carrier : Type} (σ : TypedSubst source target) (value : Has target expression (.value family origin))
    (env : BareEnv source carrier) (state : carrier) :
    evalOperation (applyValue σ value) env state = evalOperation value (σ.pullEnv env) state :=
  eval_packet_substitution σ value env state

mutual
  /-- Formation follows the stored typed images, including the result origin. -/
  def Formed.subst {source target : Context} {family : Family} {origin : Expr} {code : Code}
      (σ : TypedSubst source target) (formed : Formed target family origin code) :
      Formed source family (origin.subst σ.data.root.raw σ.data.image)
        (code.subst σ.data.root.raw σ.data.image) :=
    match formed with
    | .empty => by
        rw [Code.subst]
        exact .empty
    | .emit value => by
        rw [Code.subst]
        exact .emit (applyValue σ value)
    | .choice first second => by
        rw [Code.subst]
        exact .choice (Formed.subst σ first) (Formed.subst σ second)
    | .gate child => by
        rw [Code.subst]
        exact .gate (Formed.subst σ child)
    | .joinCaptured (children := children) childFormed => by
        rw [Code.subst_joinCaptured]
        exact .joinCaptured (substChildren σ children childFormed)
  termination_by sizeOf code

  /-- Recover formation from the finite list. A first match is safe even when images merge. -/
  private def substChildren {source target : Context} {family : Family} {origin : Expr}
      (σ : TypedSubst source target) (children : List (Nat × Code))
      (formed : ∀ child ∈ children, Formed target family origin child.2) :
      ∀ child ∈ children.map (fun entry => (entry.1, entry.2.subst σ.data.root.raw σ.data.image)),
        Formed source family (origin.subst σ.data.root.raw σ.data.image) child.2 :=
    match children with
    | [] => fun _ member => False.elim (List.not_mem_nil member)
    | entry :: rest => fun child member =>
        if same : child = (entry.1, entry.2.subst σ.data.root.raw σ.data.image) then by
          cases same
          exact Formed.subst σ (formed entry (List.mem_cons_self ..))
        else
          substChildren σ rest (fun entry member => formed entry (List.mem_cons_of_mem _ member))
            child (by
              rcases List.mem_cons.mp member with equal | retained
              · exact False.elim (same equal)
              · exact retained)
  termination_by sizeOf children
  decreasing_by
    all_goals simp_wf
    all_goals first
      | omega
      | have pairBound : sizeOf entry.2 < sizeOf entry := by
          cases entry
          simp
          omega
        omega
end

/-- Retain the substituted raw source and both context and origin formation. -/
def Program.subst {source target : Context} {family : Family} {origin : Expr}
    (σ : TypedSubst source target) (program : Program target family origin) :
    Program source family (origin.subst σ.data.root.raw σ.data.image) where
  raw := program.raw.subst σ.data.root.raw σ.data.image
  context := σ.sourceFormed
  originTyping := σ.applyHas program.originTyping
  formed := Formed.subst σ program.formed

/-- Scoped identity preserves every stored expression of an admitted scheduled source. -/
theorem Formed.subst_id_scoped {ctx : Context} {family : Family} {origin : Expr} {code : Code}
    (formed : Formed ctx family origin code) :
    code.subst (ScopedSubst.id ctx.length).root.raw (ScopedSubst.id ctx.length).image = code := by
  induction formed with
  | empty => rw [Code.subst_empty]
  | emit value =>
      rw [Code.subst_emit]
      exact congrArg (Code.emit _)
        (congrArg ScopedExpr.raw (ScopedSubst.applyExpr_id ⟨_, value.scoped⟩))
  | choice first second ihFirst ihSecond => rw [Code.subst_choice, ihFirst, ihSecond]
  | gate child ih => rw [Code.subst_gate, ih]
  | @joinCaptured children formed ih =>
      rw [Code.subst_joinCaptured]
      apply congrArg Code.joinCaptured
      trans children.map id
      · apply List.map_inj_left.mpr
        intro child member
        exact Prod.ext rfl (ih child member)
      · exact List.map_id children

/-- Scoped composition traverses the same complete admitted scheduled syntax. -/
theorem Formed.subst_comp_scoped {ctx : Context} {family : Family} {origin : Expr} {code : Code}
    (formed : Formed ctx family origin code) :
    ∀ {source middle : Nat} (σ : ScopedSubst source middle) (τ : ScopedSubst middle ctx.length),
      (code.subst τ.root.raw τ.image).subst σ.root.raw σ.image =
        code.subst (σ.comp τ).root.raw (σ.comp τ).image := by
  induction formed with
  | empty => intro source middle σ τ; simp only [Code.subst_empty]
  | emit value =>
      intro source middle σ τ
      simp only [Code.subst_emit]
      exact congrArg (Code.emit _)
        (congrArg ScopedExpr.raw (ScopedSubst.applyExpr_comp σ τ ⟨_, value.scoped⟩)).symm
  | choice first second ihFirst ihSecond =>
      intro source middle σ τ
      simp only [Code.subst_choice]
      rw [ihFirst σ τ, ihSecond σ τ]
  | gate child ih =>
      intro source middle σ τ
      simp only [Code.subst_gate]
      rw [ih σ τ]
  | @joinCaptured children formed ih =>
      intro source middle σ τ
      simp only [Code.subst_joinCaptured, List.map_map]
      apply congrArg Code.joinCaptured
      apply List.map_inj_left.mpr
      intro child member
      exact Prod.ext rfl (ih child member σ τ)

@[simp] private theorem queryDen_cast_code {ctx : Context} {family : Family} {origin : Expr}
    {first second : Code} {carrier : Type}
    (types : Formed ctx family origin first = Formed ctx family origin second)
    (formed : Formed ctx family origin first) (env : BareEnv ctx carrier) (state : carrier) (endpoint : Nat)
    (same : first = second) :
    queryDen (cast types formed) env state endpoint = queryDen formed env state endpoint := by
  cases same
  rfl

@[simp] private theorem queryDen_mpr_code {ctx : Context} {family : Family} {origin : Expr}
    {first second : Code} {carrier : Type}
    (types : Formed ctx family origin second = Formed ctx family origin first)
    (formed : Formed ctx family origin first) (env : BareEnv ctx carrier) (state : carrier) (endpoint : Nat)
    (same : first = second) :
    queryDen (types.mpr formed) env state endpoint = queryDen formed env state endpoint := by
  cases same
  rfl

@[simp] private theorem compile_cast_code {ctx : Context} {family : Family} {origin : Expr}
    {first second : Code} {carrier : Type}
    (types : Formed ctx family origin first = Formed ctx family origin second)
    (formed : Formed ctx family origin first) (env : BareEnv ctx carrier) (state : carrier)
    (same : first = second) :
    compile (cast types formed) env state = compile formed env state := by
  cases same
  rfl

@[simp] private theorem compile_mpr_code {ctx : Context} {family : Family} {origin : Expr}
    {first second : Code} {carrier : Type}
    (types : Formed ctx family origin second = Formed ctx family origin first)
    (formed : Formed ctx family origin first) (env : BareEnv ctx carrier) (state : carrier)
    (same : first = second) :
    compile (types.mpr formed) env state = compile formed env state := by
  cases same
  rfl

private theorem queryCaptured_substitution {source target : Context} {family : Family} {origin : Expr}
    {carrier : Type} (σ : TypedSubst source target) (children : List (Nat × Code))
    (formed : ∀ child ∈ children, Formed target family origin child.2)
    (mapped : ∀ child ∈ children.map (fun entry => (entry.1, entry.2.subst σ.data.root.raw σ.data.image)),
      Formed source family (origin.subst σ.data.root.raw σ.data.image) child.2)
    (env : BareEnv source carrier) (state : carrier) (endpoint : Nat)
    (correct : ∀ child (member : child ∈ children),
      queryDen (Formed.subst σ (formed child member)) env state endpoint =
        queryDen (formed child member) (σ.pullEnv env) state endpoint) :
    queryCaptured (children.map (fun entry => (entry.1, entry.2.subst σ.data.root.raw σ.data.image)))
      mapped env state endpoint = queryCaptured children formed (σ.pullEnv env) state endpoint := by
  induction children with
  | nil => rfl
  | cons entry rest ih =>
      rcases entry with ⟨release, code⟩
      change queryCaptured ((release, code.subst σ.data.root.raw σ.data.image) ::
        List.map (fun entry : Nat × Code => (entry.1, entry.2.subst σ.data.root.raw σ.data.image)) rest)
        mapped env state endpoint = _
      rw [queryCaptured_cons, queryCaptured_cons]
      have headCorrect :=
        (queryDen_coherent
          (mapped (release, code.subst σ.data.root.raw σ.data.image) (List.mem_cons_self ..))
          (Formed.subst σ (formed (release, code) (List.mem_cons_self ..))) env state endpoint).trans
            (correct (release, code) (List.mem_cons_self ..))
      have tailCorrect := ih
        (fun child member => formed child (List.mem_cons_of_mem _ member))
        (fun child member => mapped child (List.mem_cons_of_mem _ member))
        (fun child member => correct child (List.mem_cons_of_mem _ member))
      rw [headCorrect, tailCorrect]

/-- Direct source queries commute with typed substitution under the pulled environment. -/
theorem queryDen_substitution {source target : Context} {family : Family} {origin : Expr} {code : Code}
    {carrier : Type} (σ : TypedSubst source target) (formed : Formed target family origin code)
    (env : BareEnv source carrier) (state : carrier) (endpoint : Nat) :
    queryDen (Formed.subst σ formed) env state endpoint = queryDen formed (σ.pullEnv env) state endpoint := by
  induction formed with
  | empty => simp [Formed.subst]
  | emit value =>
      simp only [Formed.subst, queryDen_mpr_code, Code.subst_emit, queryDen_emit]
      rw [applyValue_eval σ value env state]
      rfl
  | choice first second ihFirst ihSecond =>
      simp only [Formed.subst, queryDen_mpr_code, Code.subst_choice,
        queryDen_choice, ihFirst, ihSecond]
  | gate child ih =>
      simp only [Formed.subst, queryDen_mpr_code, Code.subst_gate, queryDen_gate, ih]
  | @joinCaptured children childFormed ih =>
      simp only [Formed.subst, queryDen_mpr_code, Code.subst_joinCaptured, queryDen_joinCaptured]
      exact queryCaptured_substitution σ children childFormed _ env state endpoint ih

private theorem compileCaptured_substitution {source target : Context} {family : Family} {origin : Expr}
    {carrier : Type} (σ : TypedSubst source target) (children : List (Nat × Code))
    (formed : ∀ child ∈ children, Formed target family origin child.2)
    (mapped : ∀ child ∈ children.map (fun entry => (entry.1, entry.2.subst σ.data.root.raw σ.data.image)),
      Formed source family (origin.subst σ.data.root.raw σ.data.image) child.2)
    (env : BareEnv source carrier) (state : carrier)
    (correct : ∀ child (member : child ∈ children),
      compile (Formed.subst σ (formed child member)) env state = compile (formed child member) (σ.pullEnv env) state) :
    compileCaptured (children.map (fun entry => (entry.1, entry.2.subst σ.data.root.raw σ.data.image))) mapped env state =
      compileCaptured children formed (σ.pullEnv env) state := by
  induction children with
  | nil => rfl
  | cons entry rest ih =>
      rcases entry with ⟨release, code⟩
      change compileCaptured ((release, code.subst σ.data.root.raw σ.data.image) ::
        List.map (fun entry : Nat × Code => (entry.1, entry.2.subst σ.data.root.raw σ.data.image)) rest)
        mapped env state = _
      rw [compileCaptured_cons, compileCaptured_cons]
      have headCorrect :=
        (compile_coherent
          (mapped (release, code.subst σ.data.root.raw σ.data.image) (List.mem_cons_self ..))
          (Formed.subst σ (formed (release, code) (List.mem_cons_self ..))) env state).trans
            (correct (release, code) (List.mem_cons_self ..))
      have tailCorrect := ih
        (fun child member => formed child (List.mem_cons_of_mem _ member))
        (fun child member => mapped child (List.mem_cons_of_mem _ member))
        (fun child member => correct child (List.mem_cons_of_mem _ member))
      rw [headCorrect, tailCorrect]

/-- Compilation retains the whole ordered bank, not only its support or a typing record. -/
theorem compile_substitution {source target : Context} {family : Family} {origin : Expr} {code : Code}
    {carrier : Type} (σ : TypedSubst source target) (formed : Formed target family origin code)
    (env : BareEnv source carrier) (state : carrier) :
    compile (Formed.subst σ formed) env state = compile formed (σ.pullEnv env) state := by
  induction formed with
  | empty => simp [Formed.subst]
  | emit value =>
      simp only [Formed.subst, compile_mpr_code, Code.subst_emit, compile_emit]
      rw [applyValue_eval σ value env state]
  | choice first second ihFirst ihSecond =>
      simp only [Formed.subst, compile_mpr_code, Code.subst_choice,
        compile_choice, ihFirst, ihSecond]
  | gate child ih =>
      simp only [Formed.subst, compile_mpr_code, Code.subst_gate, compile_gate, ih]
  | @joinCaptured children childFormed ih =>
      simp only [Formed.subst, compile_mpr_code, Code.subst_joinCaptured, compile_joinCaptured]
      rw [compileCaptured_substitution σ children childFormed _ env state ih]

end Minerva.Affect.DependentCode.Scheduled

/-! Exact public declaration axiom guards. -/

/-- info: 'Minerva.Affect.DependentCode.Scheduled.instDecidableEqExpr' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.instDecidableEqExpr

/-- info: 'Minerva.Affect.DependentCode.Scheduled.instDecidableEqEqPlan' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.instDecidableEqEqPlan

/-- info: 'Minerva.Affect.DependentCode.Scheduled.Code.subst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.Code.subst

/-- info: 'Minerva.Affect.DependentCode.Scheduled.Code.subst_joinCaptured' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.Code.subst_joinCaptured

/-- info: 'Minerva.Affect.DependentCode.Scheduled.Code.subst_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.Code.subst_empty

/-- info: 'Minerva.Affect.DependentCode.Scheduled.Code.subst_emit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.Code.subst_emit

/-- info: 'Minerva.Affect.DependentCode.Scheduled.Code.subst_choice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.Code.subst_choice

/-- info: 'Minerva.Affect.DependentCode.Scheduled.Code.subst_gate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.Code.subst_gate

/-- info: 'Minerva.Affect.DependentCode.Scheduled.Formed.subst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.Formed.subst

/-- info: 'Minerva.Affect.DependentCode.Scheduled.Program.subst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.Program.subst

/-- info: 'Minerva.Affect.DependentCode.Scheduled.queryDen_substitution' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.queryDen_substitution

/-- info: 'Minerva.Affect.DependentCode.Scheduled.compile_substitution' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.compile_substitution

/-- info: 'Minerva.Affect.DependentCode.Scheduled.Formed.subst_id_scoped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.Formed.subst_id_scoped

/-- info: 'Minerva.Affect.DependentCode.Scheduled.Formed.subst_comp_scoped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.Formed.subst_comp_scoped
