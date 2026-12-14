import Minerva.Affect.DependentCode.NestedInterpretationSubstitution

/-! Final lifted tables of the lexical done/call fragment compose and have units on every
final snapshot. Q1-B (report R:206-208).

`finalTable formed σ` lifts the typed table `σ` once for each lexical call of `formed`. Its type
depends on the raw code after substitution, so composition and identity hold up to the raw-code
equalities `Formed.subst_comp_raw` and `Formed.subst_id_raw`.

The working fact is syntactic. A `TypedSubst` is determined by its `data`
(`TypedSubst.eq_of_data`): the formation records are equal by `formation_unique`, and the
typings are equal by `derivation_unique`. The data of a final table is the `depth`-fold lift of
the data (`finalTable_data`), and lifts compose on data (`ScopedSubst.lift_comp`).

Claims: `finalTable_comp` and `finalTable_id` as heterogeneous equalities of typed tables;
`finalTable_comp_all` and `finalTable_id_all` on every final snapshot, after the raw-code cast.
The landed `Trace.final_substitution_comp` states the composition law only on evaluated
snapshots.

Non-claims: no model, no comparison of algebra maps (see
`Minerva.Integration.DependentCodeDcbpvMinusCocycle`), no normalizer. -/

namespace Minerva.Affect.DependentCode

/-! ## Typed tables are determined by data -/

/-- A typed table is determined by its data. The formation records and the typings are
subsingletons (`formation_unique`, `derivation_unique`). -/
theorem TypedSubst.eq_of_data {source target : Context} (σ σ' : TypedSubst source target)
    (same : σ.data = σ'.data) : σ = σ' := by
  obtain ⟨data, sourceFormed, targetFormed, rootTyping, fieldTyping⟩ := σ
  obtain ⟨data', sourceFormed', targetFormed', rootTyping', fieldTyping'⟩ := σ'
  cases same
  have sources : sourceFormed = sourceFormed' := formation_unique _ _
  have targets : targetFormed = targetFormed' := formation_unique _ _
  have roots : rootTyping = rootTyping' := derivation_unique _ _
  have fields : fieldTyping = fieldTyping' := by
    funext j f r lookup
    exact derivation_unique _ _
  subst sources targets roots fields
  rfl

/-- The heterogeneous form of `TypedSubst.eq_of_data`, across equal contexts. -/
theorem TypedSubst.heq_of_data {source source' target target' : Context}
    (σ : TypedSubst source target) (σ' : TypedSubst source' target')
    (sources : source = source') (targets : target = target') (same : σ.data ≍ σ'.data) :
    σ ≍ σ' := by
  subst sources targets
  exact heq_of_eq (TypedSubst.eq_of_data _ _ (eq_of_heq same))

/-- Heterogeneously equal typed tables have heterogeneously equal data. -/
theorem TypedSubst.data_heq {source source' target target' : Context}
    (σ : TypedSubst source target) (σ' : TypedSubst source' target')
    (sources : source = source') (targets : target = target') (same : σ ≍ σ') :
    σ.data ≍ σ'.data := by
  subst sources targets
  cases eq_of_heq same
  rfl

/-! ## Heterogeneous bookkeeping for scoped tables -/

/-- Composition of scoped tables respects heterogeneous equality of both factors. -/
theorem ScopedSubst.comp_heq {source middle target otherSource otherMiddle otherTarget : Nat}
    (first : ScopedSubst source middle) (second : ScopedSubst middle target)
    (otherFirst : ScopedSubst otherSource otherMiddle)
    (otherSecond : ScopedSubst otherMiddle otherTarget)
    (sources : source = otherSource) (middles : middle = otherMiddle)
    (targets : target = otherTarget) (firstSame : first ≍ otherFirst)
    (secondSame : second ≍ otherSecond) :
    first.comp second ≍ otherFirst.comp otherSecond := by
  cases sources
  cases middles
  cases targets
  cases eq_of_heq firstSame
  cases eq_of_heq secondSame
  rfl

/-- The lift of a scoped table respects heterogeneous equality. -/
theorem ScopedSubst.lift_heq {source target otherSource otherTarget : Nat}
    (σ : ScopedSubst source target) (σ' : ScopedSubst otherSource otherTarget)
    (sources : source = otherSource) (targets : target = otherTarget) (same : σ ≍ σ') :
    σ.lift ≍ σ'.lift := by
  subst sources targets
  cases eq_of_heq same
  rfl

/-- The `n`-fold lift of a scoped table: the data of a final table after `n` lexical calls. -/
def ScopedSubst.liftN : (n : Nat) → {source target : Nat} → ScopedSubst source target →
    ScopedSubst (source + n) (target + n)
  | 0, _, _, σ => σ
  | n + 1, _, _, σ => (ScopedSubst.liftN n σ).lift

/-- The `n`-fold lift respects heterogeneous equality of the table. -/
theorem ScopedSubst.liftN_heq (n : Nat) {source target otherSource otherTarget : Nat}
    (σ : ScopedSubst source target) (σ' : ScopedSubst otherSource otherTarget)
    (sources : source = otherSource) (targets : target = otherTarget) (same : σ ≍ σ') :
    ScopedSubst.liftN n σ ≍ ScopedSubst.liftN n σ' := by
  subst sources targets
  cases eq_of_heq same
  rfl

/-- The `n`-fold lift respects equality of the count. -/
theorem ScopedSubst.liftN_count {n n' : Nat} {source target : Nat}
    (σ : ScopedSubst source target) (same : n = n') :
    ScopedSubst.liftN n σ ≍ ScopedSubst.liftN n' σ := by
  subst same
  rfl

/-- One lift inside, `n` lifts outside, is `n + 1` lifts. -/
theorem ScopedSubst.liftN_lift : ∀ (n : Nat) {source target : Nat} (σ : ScopedSubst source target),
    ScopedSubst.liftN n σ.lift ≍ ScopedSubst.liftN (n + 1) σ
  | 0, _, _, _ => HEq.rfl
  | n + 1, _, _, σ =>
      ScopedSubst.lift_heq _ _ (by omega) (by omega) (ScopedSubst.liftN_lift n σ)

/-- The `n`-fold lift of a composite is the composite of the `n`-fold lifts. -/
theorem ScopedSubst.liftN_comp : ∀ (n : Nat) {source middle target : Nat}
    (σ : ScopedSubst source middle) (τ : ScopedSubst middle target),
    (ScopedSubst.liftN n σ).comp (ScopedSubst.liftN n τ) = ScopedSubst.liftN n (σ.comp τ)
  | 0, _, _, _, _, _ => rfl
  | n + 1, _, _, _, σ, τ => by
      show (ScopedSubst.liftN n σ).lift.comp (ScopedSubst.liftN n τ).lift =
        (ScopedSubst.liftN n (σ.comp τ)).lift
      rw [ScopedSubst.lift_comp, ScopedSubst.liftN_comp n σ τ]

/-- The `n`-fold lift of an identity is an identity. -/
theorem ScopedSubst.liftN_id : ∀ (n width : Nat),
    ScopedSubst.liftN n (ScopedSubst.id width) = ScopedSubst.id (width + n)
  | 0, _ => rfl
  | n + 1, width => by
      show (ScopedSubst.liftN n (ScopedSubst.id width)).lift = ScopedSubst.id (width + n + 1)
      rw [ScopedSubst.liftN_id n width, ScopedSubst.lift_id]

/-! ## Lifts of typed tables compose -/

/-- The lift of a composite typed table is the composite of the lifts. The origin of the outer
lift is the origin after the inner substitution. -/
theorem TypedSubst.lift_comp {source middle target : Context} {family : Family} {origin : Expr}
    (σ : TypedSubst source middle) (τ : TypedSubst middle target)
    (annotation : Has target origin (.read family.domain)) :
    (σ.comp τ).lift family origin annotation ≍
      (σ.lift family (origin.subst τ.data.root.raw τ.data.image) (τ.applyHas annotation)).comp
        (τ.lift family origin annotation) := by
  have originEq : origin.subst (σ.data.comp τ.data).root.raw (σ.data.comp τ.data).image =
      (origin.subst τ.data.root.raw τ.data.image).subst σ.data.root.raw σ.data.image :=
    congrArg ScopedExpr.raw (ScopedSubst.applyExpr_comp σ.data τ.data ⟨origin, annotation.scoped⟩)
  apply TypedSubst.heq_of_data _ _ (by rw [← originEq]; rfl) rfl
  have sequential := ScopedSubst.comp_heq
    (σ.lift family (origin.subst τ.data.root.raw τ.data.image) (τ.applyHas annotation)).data
    (τ.lift family origin annotation).data σ.data.lift τ.data.lift
    (by simp only [List.length_append, List.length_singleton])
    (by simp only [List.length_append, List.length_singleton])
    (by simp only [List.length_append, List.length_singleton])
    (TypedSubst.lift_data σ family _ _) (TypedSubst.lift_data τ family origin annotation)
  exact (TypedSubst.lift_data (σ.comp τ) family origin annotation).trans
    ((sequential.trans (heq_of_eq (ScopedSubst.lift_comp σ.data τ.data))).symm)

end Minerva.Affect.DependentCode

namespace Minerva.Affect.DependentCode.Nested

/-! ## Raw code -/

/-- Substitution keeps the lexical depth. -/
theorem Code.depth_subst : ∀ (code : Code) {source target : Nat} (σ : ScopedSubst source target),
    (code.subst σ).depth = code.depth
  | .done, _, _, _ => rfl
  | .call _ _ _ continuation, _, _, σ => by
      show (continuation.subst σ.lift).depth + 1 = continuation.depth + 1
      rw [Code.depth_subst continuation σ.lift]

/-- The final context adds one declaration for each lexical call. -/
theorem Code.finalContext_length : ∀ (code : Code) (ctx : Context),
    (code.finalContext ctx).length = ctx.length + code.depth
  | .done, _ => rfl
  | .call family origin _ continuation, ctx => by
      show (continuation.finalContext (ctx ++ [⟨family, origin⟩])).length =
        ctx.length + (continuation.depth + 1)
      rw [Code.finalContext_length continuation]
      simp only [List.length_append, List.length_singleton]
      omega

/-- Substitution of raw code respects heterogeneous equality of the scoped table. -/
theorem Code.subst_heq {source target otherSource otherTarget : Nat}
    (σ : ScopedSubst source target) (σ' : ScopedSubst otherSource otherTarget)
    (sources : source = otherSource) (targets : target = otherTarget) (same : σ ≍ σ')
    (code : Code) : code.subst σ = code.subst σ' := by
  subst sources targets
  cases eq_of_heq same
  rfl

/-! ## Final tables -/

/-- At a call, the final table is the final table of the body under the lifted table. -/
theorem finalTable_call {source target : Context} {family : Family} {origin : Expr}
    {producer : Scheduled.Code} {continuation : Code}
    (annotation : Has target origin (.read family.domain))
    (src : Scheduled.Formed target family origin producer)
    (body : Formed (target ++ [⟨family, origin⟩]) continuation)
    (table : TypedSubst source target) :
    finalTable (.call annotation src body) table ≍
      finalTable body (table.lift family origin annotation) := by
  simp only [finalTable, id]
  exact cast_heq _ _

/-- The data of a final table is the `depth`-fold lift of the data of the table. -/
theorem finalTable_data {target : Context} {code : Code} (formed : Formed target code) :
    ∀ {source : Context} (σ : TypedSubst source target),
      (finalTable formed σ).data ≍ ScopedSubst.liftN code.depth σ.data := by
  induction formed with
  | done => intro source σ; exact HEq.rfl
  | @call ctx family origin producer continuation annotation src body ih =>
      intro source σ
      have codeEq : continuation.subst σ.data.lift =
          continuation.subst (σ.lift family origin annotation).data :=
        Code.subst_heq _ _ (by simp only [List.length_append, List.length_singleton])
          (by simp only [List.length_append, List.length_singleton])
          (TypedSubst.lift_data σ family origin annotation).symm continuation
      have step := TypedSubst.data_heq _ _ (congrArg (fun c : Code => c.finalContext
          (source ++ [⟨family, origin.subst σ.data.root.raw σ.data.image⟩])) codeEq) rfl
        (finalTable_call annotation src body σ)
      refine step.trans ((ih (σ.lift family origin annotation)).trans ?_)
      refine (ScopedSubst.liftN_heq continuation.depth _ _
        (by simp only [List.length_append, List.length_singleton])
        (by simp only [List.length_append, List.length_singleton])
        (TypedSubst.lift_data σ family origin annotation)).trans ?_
      exact ScopedSubst.liftN_lift continuation.depth σ.data

/-- The final table of a composite is the composite of the final tables. The two sides have
types that differ by the raw-code equality `Formed.subst_comp_raw`. -/
theorem finalTable_comp {target : Context} {code : Code} (formed : Formed target code)
    {source middle : Context} (σ : TypedSubst source middle) (τ : TypedSubst middle target) :
    finalTable formed (σ.comp τ) ≍ (finalTable (formed.subst τ) σ).comp (finalTable formed τ) := by
  apply TypedSubst.heq_of_data _ _ (congrArg (fun c : Code => c.finalContext source)
    (Formed.subst_comp_raw σ τ formed).symm) rfl
  refine (finalTable_data formed (σ.comp τ)).trans ?_
  show ScopedSubst.liftN code.depth (σ.data.comp τ.data) ≍
    (finalTable (formed.subst τ) σ).data.comp (finalTable formed τ).data
  rw [← ScopedSubst.liftN_comp]
  apply ScopedSubst.comp_heq
  · rw [Code.finalContext_length, Code.depth_subst, Code.depth_subst]
  · rw [Code.finalContext_length, Code.depth_subst]
  · rw [Code.finalContext_length]
  · exact ((finalTable_data (formed.subst τ) σ).trans
      (ScopedSubst.liftN_count σ.data (Code.depth_subst code τ.data))).symm
  · exact (finalTable_data formed τ).symm

/-- The final table of an identity is an identity, across `Formed.subst_id_raw`. -/
theorem finalTable_id {ctx : Context} {code : Code} (formed : Formed ctx code)
    (contextFormed : CtxOK ctx) :
    finalTable formed (TypedSubst.id contextFormed) ≍
      TypedSubst.id (formed.finalContext contextFormed) := by
  apply TypedSubst.heq_of_data _ _ (congrArg (fun c : Code => c.finalContext ctx)
    (Formed.subst_id_raw formed contextFormed)) rfl
  refine (finalTable_data formed (TypedSubst.id contextFormed)).trans ?_
  rw [TypedSubst.id_data, TypedSubst.id_data, ScopedSubst.liftN_id, Code.finalContext_length]

/-- Pulling a snapshot respects heterogeneous equality of the table, after the source cast. -/
theorem pullSnapshot_heq {source source' target : Context} (σ : TypedSubst source target)
    (σ' : TypedSubst source' target) (sources : source = source') (same : σ ≍ σ')
    (snapshot : LawfulPackets source') :
    pullSnapshot σ (cast (congrArg LawfulPackets sources.symm) snapshot) =
      pullSnapshot σ' snapshot := by
  subst sources
  cases eq_of_heq same
  rfl

/-- Q1-B, composition. On every final snapshot, the direct final table after the raw-code cast
equals the two final tables in sequence. -/
theorem finalTable_comp_all {target : Context} {code : Code} (formed : Formed target code)
    {source middle : Context} (σ : TypedSubst source middle) (τ : TypedSubst middle target)
    (snapshot : LawfulPackets (((code.subst τ.data).subst σ.data).finalContext source)) :
    pullSnapshot (finalTable formed (σ.comp τ))
        (cast (congrArg LawfulPackets (congrArg (fun c : Code => c.finalContext source)
          (Formed.subst_comp_raw σ τ formed))) snapshot) =
      pullSnapshot (finalTable formed τ) (pullSnapshot (finalTable (formed.subst τ) σ) snapshot) := by
  rw [← pullSnapshot_composition_eq]
  exact pullSnapshot_heq _ _ (congrArg (fun c : Code => c.finalContext source)
    (Formed.subst_comp_raw σ τ formed).symm) (finalTable_comp formed σ τ) snapshot

/-- Q1-B, identity. On every final snapshot, the final table of the identity after the raw-code
cast returns the snapshot. -/
theorem finalTable_id_all {ctx : Context} {code : Code} (formed : Formed ctx code)
    (contextFormed : CtxOK ctx) (snapshot : LawfulPackets (code.finalContext ctx)) :
    pullSnapshot (finalTable formed (TypedSubst.id contextFormed))
        (cast (congrArg LawfulPackets (congrArg (fun c : Code => c.finalContext ctx)
          (Formed.subst_id_raw formed contextFormed).symm)) snapshot) = snapshot := by
  rw [pullSnapshot_heq _ _ (congrArg (fun c : Code => c.finalContext ctx)
    (Formed.subst_id_raw formed contextFormed)) (finalTable_id formed contextFormed) snapshot]
  exact (pullSnapshot_identity_iff (formed.finalContext contextFormed) snapshot).mpr
    (formation_unique _ _)

end Minerva.Affect.DependentCode.Nested

/-- info: 'Minerva.Affect.DependentCode.TypedSubst.eq_of_data' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedSubst.eq_of_data

/-- info: 'Minerva.Affect.DependentCode.TypedSubst.heq_of_data' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedSubst.heq_of_data

/-- info: 'Minerva.Affect.DependentCode.TypedSubst.data_heq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedSubst.data_heq

/-- info: 'Minerva.Affect.DependentCode.ScopedSubst.comp_heq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScopedSubst.comp_heq

/-- info: 'Minerva.Affect.DependentCode.ScopedSubst.lift_heq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScopedSubst.lift_heq

/-- info: 'Minerva.Affect.DependentCode.ScopedSubst.liftN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScopedSubst.liftN

/-- info: 'Minerva.Affect.DependentCode.ScopedSubst.liftN_heq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScopedSubst.liftN_heq

/-- info: 'Minerva.Affect.DependentCode.ScopedSubst.liftN_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScopedSubst.liftN_count

/-- info: 'Minerva.Affect.DependentCode.ScopedSubst.liftN_lift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScopedSubst.liftN_lift

/-- info: 'Minerva.Affect.DependentCode.ScopedSubst.liftN_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScopedSubst.liftN_comp

/-- info: 'Minerva.Affect.DependentCode.ScopedSubst.liftN_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ScopedSubst.liftN_id

/-- info: 'Minerva.Affect.DependentCode.TypedSubst.lift_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedSubst.lift_comp

/-- info: 'Minerva.Affect.DependentCode.Nested.Code.depth_subst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Code.depth_subst

/-- info: 'Minerva.Affect.DependentCode.Nested.Code.finalContext_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Code.finalContext_length

/-- info: 'Minerva.Affect.DependentCode.Nested.Code.subst_heq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Code.subst_heq

/-- info: 'Minerva.Affect.DependentCode.Nested.finalTable_call' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.finalTable_call

/-- info: 'Minerva.Affect.DependentCode.Nested.finalTable_data' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.finalTable_data

/-- info: 'Minerva.Affect.DependentCode.Nested.finalTable_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.finalTable_comp

/-- info: 'Minerva.Affect.DependentCode.Nested.finalTable_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.finalTable_id

/-- info: 'Minerva.Affect.DependentCode.Nested.pullSnapshot_heq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.pullSnapshot_heq

/-- info: 'Minerva.Affect.DependentCode.Nested.finalTable_comp_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.finalTable_comp_all

/-- info: 'Minerva.Affect.DependentCode.Nested.finalTable_id_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.finalTable_id_all
