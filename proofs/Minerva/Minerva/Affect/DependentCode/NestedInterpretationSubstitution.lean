import Minerva.Affect.DependentCode.NestedSubstitution
import Minerva.Affect.DependentCode.NestedFormation
import Minerva.Affect.DependentCode.InterpretationSubstitution

/-! Semantic finite substitution acts on the existing complete lawful snapshots.
Reification reads every supplied environment packet. Fresh-field agreement is
derived from typed evaluation; no semantic substitution law enters admission. -/

namespace Minerva.Affect.DependentCode.Nested

private def tailEnv {head : FieldDecl} {ctx : Context} {carrier : Type}
    (env : BareEnv (head :: ctx) carrier) : BareEnv ctx carrier where
  root := env.root
  packet family level origin found := env.packet family (level + 1) origin found

private def readData {carrier : Type} : (ctx : Context) → BareEnv ctx carrier → carrier → PacketData ctx
  | [], _, _ => ()
  | head :: ctx, env, state =>
      (env.packet head.family 0 head.origin rfl state, readData ctx (tailEnv env) state)

private theorem readData_lookup {carrier : Type} :
    ∀ {ctx : Context} (env : BareEnv ctx carrier) (state : carrier)
      (family : Family) (level : Nat) (origin : Expr)
      (found : ctx[level]? = some (FieldDecl.mk family origin)),
      (readData ctx env state).lookup family level origin found = env.packet family level origin found state := by
  intro ctx
  induction ctx with
  | nil => intro env state family level origin found; simp at found
  | cons head ctx ih =>
      intro env state family level origin found
      cases level with
      | zero =>
          change some head = some (FieldDecl.mk family origin) at found
          cases Option.some.inj found
          rfl
      | succ level => exact ih (tailEnv env) state family level origin found

private theorem readData_eval {ctx : Context} {carrier : Type}
    (env : BareEnv ctx carrier) (state : carrier) {expression : Expr} {sort : JSort}
    (typing : Has ctx expression sort) :
    evalOperation typing ((readData ctx env state).env (env.root state)) () =
      evalOperation typing env state := by
  let inclusion := Context.Inclusion.refl ctx
  exact (eval_coherent typing (typing.weaken inclusion)
      ((readData ctx env state).env (env.root state)) ()).trans
    (eval_weaken_of_agreement inclusion typing env
      ((readData ctx env state).env (env.root state)) state () rfl
      (readData_lookup env state))

private theorem readData_laws {ctx : Context} {carrier : Type}
    (env : BareEnv ctx carrier) (laws : EnvLaws env) (state : carrier) :
    EnvLaws ((readData ctx env state).env (env.root state)) := by
  constructor
  intro family level origin found typing point
  cases point
  exact (congrArg Sigma.fst (readData_lookup env state family level origin found)).trans
    ((laws.field_origin family level origin found typing state).trans
      (congrArg (cast (domain_interpret family)) (readData_eval env state typing).symm))

private theorem data_ext : ∀ {ctx : Context} (first second : PacketData ctx),
    (∀ (family : Family) (level : Nat) (origin : Expr)
      (found : ctx[level]? = some (FieldDecl.mk family origin)),
      first.lookup family level origin found = second.lookup family level origin found) → first = second := by
  intro ctx
  induction ctx with
  | nil =>
      intro first second _
      cases first
      cases second
      rfl
  | cons head ctx ih =>
      intro first second same
      apply Prod.ext
      · exact same head.family 0 head.origin rfl
      · apply ih
        intro family level origin found
        exact same family (level + 1) origin found

/-- The existing typed table computes the root and every complete retained target packet. -/
def pullSnapshot {source target : Context} (table : TypedSubst source target)
    (snapshot : LawfulPackets source) : LawfulPackets target where
  root := (table.pullEnv snapshot.env).root ()
  packets := readData target (table.pullEnv snapshot.env) ()
  formed := table.targetFormed
  coherent := readData_laws (table.pullEnv snapshot.env)
    (table.pullEnv_laws snapshot.env snapshot.env_laws) ()

theorem pullSnapshot_root {source target : Context} (table : TypedSubst source target)
    (snapshot : LawfulPackets source) :
    (pullSnapshot table snapshot).root = snapshot.eval table.rootTyping := rfl

theorem pullSnapshot_lookup {source target : Context} (table : TypedSubst source target)
    (snapshot : LawfulPackets source) (family : Family) (level : Nat) (origin : Expr)
    (found : target[level]? = some (FieldDecl.mk family origin)) :
    (pullSnapshot table snapshot).lookup family level origin found =
      snapshot.eval (table.fieldTyping level family origin found) :=
  readData_lookup (table.pullEnv snapshot.env) () family level origin found

/-- Reification preserves every operation, not only displayed dimensions or chosen projections. -/
theorem pullSnapshot_eval {source target : Context} (table : TypedSubst source target)
    (snapshot : LawfulPackets source) {expression : Expr} {sort : JSort}
    (typing : Has target expression sort) :
    (pullSnapshot table snapshot).eval typing =
      evalOperation typing (table.pullEnv snapshot.env) () :=
  readData_eval (table.pullEnv snapshot.env) () typing

theorem apply_snapshot_eval {source target : Context} (table : TypedSubst source target)
    (snapshot : LawfulPackets source) {expression : Expr} {sort : JSort}
    (typing : Has target expression sort) :
    cast (Range.subst_eq sort table.data.root.raw table.data.image)
        (snapshot.eval (table.applyHas typing)) =
      (pullSnapshot table snapshot).eval typing :=
  (eval_substitution table typing snapshot.env ()).trans (pullSnapshot_eval table snapshot typing).symm

/-- Snapshot identity preserves all data without identifying arbitrary typing-certificate presentations. -/
theorem pullSnapshot_identity {ctx : Context} (contextFormed : CtxOK ctx) (snapshot : LawfulPackets ctx) :
    (pullSnapshot (TypedSubst.id contextFormed) snapshot).root = snapshot.root ∧
      (pullSnapshot (TypedSubst.id contextFormed) snapshot).packets = snapshot.packets := by
  constructor
  · exact TypedSubst.pullEnv_id_root contextFormed snapshot.env ()
  · apply data_ext
    intro family level origin found
    exact (pullSnapshot_lookup (TypedSubst.id contextFormed) snapshot family level origin found).trans
      (TypedSubst.pullEnv_id_packet contextFormed snapshot.env family level origin found ())

/-- Target-to-middle is interpreted after middle-to-source, including every dependent whole packet. -/
theorem pullSnapshot_composition {source middle target : Context}
    (first : TypedSubst source middle) (second : TypedSubst middle target)
    (snapshot : LawfulPackets source) :
    (pullSnapshot (first.comp second) snapshot).root =
        (pullSnapshot second (pullSnapshot first snapshot)).root ∧
      (pullSnapshot (first.comp second) snapshot).packets =
        (pullSnapshot second (pullSnapshot first snapshot)).packets := by
  constructor
  · exact (TypedSubst.pullEnv_comp_root first second snapshot.env ()).trans
      (pullSnapshot_eval first snapshot second.rootTyping).symm
  · apply data_ext
    intro family level origin found
    exact (pullSnapshot_lookup (first.comp second) snapshot family level origin found).trans
      ((TypedSubst.pullEnv_comp_packet first second snapshot.env family level origin found ()).trans
        ((pullSnapshot_eval first snapshot (second.fieldTyping level family origin found)).symm.trans
          (pullSnapshot_lookup second (pullSnapshot first snapshot) family level origin found).symm))

private theorem lookup_bound {ctx : Context} {level : Nat} {declaration : FieldDecl}
    (found : ctx[level]? = some declaration) : level < ctx.length := by
  induction ctx generalizing level with
  | nil => cases level <;> cases found
  | cons head tail ih =>
      cases level with
      | zero => exact Nat.zero_lt_succ _
      | succ level => exact Nat.succ_lt_succ (ih found)

private theorem lookup_append_old (ctx suffix : Context) (level : Nat) (bound : level < ctx.length) :
    (ctx ++ suffix)[level]? = ctx[level]? := by
  induction ctx generalizing level with
  | nil => simp at bound
  | cons head tail ih =>
      cases level with
      | zero => rfl
      | succ level => exact ih level (Nat.lt_of_succ_lt_succ bound)

private theorem lookup_fresh (ctx : Context) (declaration : FieldDecl) :
    (ctx ++ [declaration])[ctx.length]? = some declaration := by
  induction ctx with
  | nil => rfl
  | cons head tail ih => exact ih

private theorem eval_indices_heq {ctx : Context} {carrier : Type}
    {expression otherExpression : Expr} {sort otherSort : JSort}
    (first : Has ctx expression sort) (second : Has ctx otherExpression otherSort)
    (expressions : expression = otherExpression) (sorts : sort = otherSort)
    (env : BareEnv ctx carrier) (state : carrier) :
    HEq (evalOperation first env state) (evalOperation second env state) := by
  cases expressions
  cases sorts
  exact heq_of_eq (eval_coherent first second env state)

/-- Origin agreement after pulling a complete packet is derived from typed evaluation. -/
theorem pull_snoc_agreement {source target : Context} {family : Family} {origin : Expr}
    (table : TypedSubst source target) (annotation : Has target origin (.read family.domain))
    (snapshot : LawfulPackets source) (packet : Packet family)
    (agrees : packet.1 = cast (domain_interpret family) (snapshot.eval (table.applyHas annotation))) :
    packet.1 = cast (domain_interpret family) ((pullSnapshot table snapshot).eval annotation) :=
  agrees.trans (congrArg (cast (domain_interpret family)) (apply_snapshot_eval table snapshot annotation))

private theorem lift_root {source target : Context} {family : Family} {origin : Expr}
    (table : TypedSubst source target) (annotation : Has target origin (.read family.domain))
    (snapshot : LawfulPackets source) (packet : Packet family)
    (agrees : packet.1 = cast (domain_interpret family) (snapshot.eval (table.applyHas annotation))) :
    (pullSnapshot (table.lift family origin annotation)
      (snapshot.snoc (table.applyHas annotation) packet agrees)).root =
      (pullSnapshot table snapshot).root := by
  have indices := eval_indices_heq (table.lift family origin annotation).rootTyping
    (table.rootTyping.weaken_append [FieldDecl.mk family (origin.subst table.data.root.raw table.data.image)])
    (table.lift_root_raw family origin annotation) rfl
    (snapshot.snoc (table.applyHas annotation) packet agrees).env ()
  exact (eq_of_heq indices).trans
    (snapshot.eval_snoc (table.applyHas annotation) packet agrees table.rootTyping)

private theorem lift_old {source target : Context} {family : Family} {origin : Expr}
    (table : TypedSubst source target) (annotation : Has target origin (.read family.domain))
    (snapshot : LawfulPackets source) (packet : Packet family)
    (agrees : packet.1 = cast (domain_interpret family) (snapshot.eval (table.applyHas annotation)))
    (oldFamily : Family) (level : Nat) (oldOrigin : Expr)
    (found : target[level]? = some (FieldDecl.mk oldFamily oldOrigin)) :
    (snapshot.snoc (table.applyHas annotation) packet agrees).eval
      ((table.lift family origin annotation).fieldTyping level oldFamily oldOrigin
        (Context.inclusion_append target [FieldDecl.mk family origin] level
          (FieldDecl.mk oldFamily oldOrigin) found)) =
      snapshot.eval (table.fieldTyping level oldFamily oldOrigin found) := by
  have expressionEq := table.lift_image_old family origin annotation level (lookup_bound found)
  have originEq := Expr.subst_congr (table.lift_root_raw family origin annotation)
    (table.lift_image_old family origin annotation) oldOrigin (table.targetFormed.originRead found).scoped
  have indices := eval_indices_heq
    ((table.lift family origin annotation).fieldTyping level oldFamily oldOrigin
      (Context.inclusion_append target [FieldDecl.mk family origin] level
        (FieldDecl.mk oldFamily oldOrigin) found))
    ((table.fieldTyping level oldFamily oldOrigin found).weaken_append
      [FieldDecl.mk family (origin.subst table.data.root.raw table.data.image)])
    expressionEq (congrArg (JSort.value oldFamily) originEq)
    (snapshot.snoc (table.applyHas annotation) packet agrees).env ()
  exact (eq_of_heq indices).trans
    (snapshot.eval_snoc (table.applyHas annotation) packet agrees
      (table.fieldTyping level oldFamily oldOrigin found))

private theorem lift_fresh {source target : Context} {family : Family} {origin : Expr}
    (table : TypedSubst source target) (annotation : Has target origin (.read family.domain))
    (snapshot : LawfulPackets source) (packet : Packet family)
    (agrees : packet.1 = cast (domain_interpret family) (snapshot.eval (table.applyHas annotation))) :
    (snapshot.snoc (table.applyHas annotation) packet agrees).eval
      ((table.lift family origin annotation).fieldTyping target.length family origin
        (lookup_fresh target (FieldDecl.mk family origin))) = packet := by
  have typed : Has (source ++ [FieldDecl.mk family (origin.subst table.data.root.raw table.data.image)])
      (.field source.length) (.value family (origin.subst table.data.root.raw table.data.image)) :=
    .field (lookup_fresh source (FieldDecl.mk family (origin.subst table.data.root.raw table.data.image)))
      ((table.applyHas annotation).weaken_append
        [FieldDecl.mk family (origin.subst table.data.root.raw table.data.image)])
  have indices := eval_indices_heq
    ((table.lift family origin annotation).fieldTyping target.length family origin
      (lookup_fresh target (FieldDecl.mk family origin))) typed
    (table.lift_image_fresh family origin annotation)
    (congrArg (JSort.value family) (table.lift_origin family origin annotation))
    (snapshot.snoc (table.applyHas annotation) packet agrees).env ()
  apply (eq_of_heq indices).trans
  have fieldEval := eval_coherent typed
    (Derivation.field (lookup_fresh source (FieldDecl.mk family (origin.subst table.data.root.raw table.data.image)))
      ((table.applyHas annotation).weaken_append
        [FieldDecl.mk family (origin.subst table.data.root.raw table.data.image)]))
    (snapshot.snoc (table.applyHas annotation) packet agrees).env ()
  exact fieldEval.trans
    (snapshot.lookup_snoc_fresh (table.applyHas annotation) packet agrees
      (lookup_fresh source (FieldDecl.mk family (origin.subst table.data.root.raw table.data.image))))

private theorem snapshot_ext {ctx : Context} (first second : LawfulPackets ctx)
    (roots : first.root = second.root) (packets : first.packets = second.packets)
    (formation : first.formed = second.formed) : first = second := by
  cases first
  cases second
  cases roots
  cases packets
  cases formation
  rfl

/-- Whole-snapshot identity also retains the selected formation presentation. -/
theorem pullSnapshot_identity_iff {ctx : Context} (contextFormed : CtxOK ctx)
    (snapshot : LawfulPackets ctx) :
    pullSnapshot (TypedSubst.id contextFormed) snapshot = snapshot ↔
      snapshot.formed = contextFormed := by
  constructor
  · intro same
    exact (congrArg LawfulPackets.formed same).symm
  · intro aligned
    exact snapshot_ext _ _ (pullSnapshot_identity contextFormed snapshot).1
      (pullSnapshot_identity contextFormed snapshot).2 aligned.symm

/-- Composition retains the second table's exact target formation certificate. -/
theorem pullSnapshot_composition_eq {source middle target : Context}
    (first : TypedSubst source middle) (second : TypedSubst middle target)
    (snapshot : LawfulPackets source) :
    pullSnapshot (first.comp second) snapshot = pullSnapshot second (pullSnapshot first snapshot) :=
  snapshot_ext _ _ (pullSnapshot_composition first second snapshot).1
    (pullSnapshot_composition first second snapshot).2 rfl

/-- Lifted substitution and snoc agree on the entire snapshot, including its constructor-derived formation. -/
theorem pullSnapshot_lift_snoc {source target : Context} {family : Family} {origin : Expr}
    (table : TypedSubst source target) (annotation : Has target origin (.read family.domain))
    (snapshot : LawfulPackets source) (packet : Packet family)
    (agrees : packet.1 = cast (domain_interpret family) (snapshot.eval (table.applyHas annotation))) :
    pullSnapshot (table.lift family origin annotation)
        (snapshot.snoc (table.applyHas annotation) packet agrees) =
      (pullSnapshot table snapshot).snoc annotation packet
        (pull_snoc_agreement table annotation snapshot packet agrees) := by
  apply snapshot_ext
  · exact lift_root table annotation snapshot packet agrees
  · apply data_ext
    intro oldFamily level oldOrigin found
    rcases Nat.lt_or_ge level target.length with old | old
    · have prior : target[level]? = some (FieldDecl.mk oldFamily oldOrigin) :=
        (lookup_append_old target [FieldDecl.mk family origin] level old).symm.trans found
      exact (pullSnapshot_lookup (table.lift family origin annotation)
          (snapshot.snoc (table.applyHas annotation) packet agrees) oldFamily level oldOrigin found).trans
        ((lift_old table annotation snapshot packet agrees oldFamily level oldOrigin prior).trans
          ((pullSnapshot_lookup table snapshot oldFamily level oldOrigin prior).symm.trans
            ((pullSnapshot table snapshot).lookup_snoc_old annotation packet
              (pull_snoc_agreement table annotation snapshot packet agrees) prior).symm))
    · have fresh : level = target.length := by
        have bound := lookup_bound found
        simp only [List.length_append, List.length_singleton] at bound
        omega
      subst level
      have same := Option.some.inj ((lookup_fresh target (FieldDecl.mk family origin)).symm.trans found)
      have familyEq : oldFamily = family := (congrArg FieldDecl.family same).symm
      have originEq : oldOrigin = origin := (congrArg FieldDecl.origin same).symm
      subst oldFamily
      subst oldOrigin
      exact (pullSnapshot_lookup (table.lift family origin annotation)
          (snapshot.snoc (table.applyHas annotation) packet agrees) family target.length origin found).trans
        ((lift_fresh table annotation snapshot packet agrees).trans
          ((pullSnapshot table snapshot).lookup_snoc_fresh annotation packet
            (pull_snoc_agreement table annotation snapshot packet agrees) found).symm)
  · rfl

private theorem subst_heq {source target otherSource otherTarget : Nat}
    (first : ScopedSubst source target) (second : ScopedSubst otherSource otherTarget)
    (sources : source = otherSource) (targets : target = otherTarget)
    (same : HEq first second) (code : Code) : code.subst first = code.subst second := by
  cases sources
  cases targets
  cases eq_of_heq same
  rfl

private theorem lifted_code {source target : Context} (table : TypedSubst source target)
    (family : Family) (origin : Expr) (annotation : Has target origin (.read family.domain))
    (continuation : Code) :
    continuation.subst (table.lift family origin annotation).data = continuation.subst table.data.lift :=
  subst_heq _ _ (by simp only [List.length_append, List.length_singleton])
    (by simp only [List.length_append, List.length_singleton])
    (TypedSubst.lift_data table family origin annotation) continuation

/-- The actual typed table is lifted once for every lexical call, through the complete final context. -/
def finalTable {source target : Context} {code : Code}
    (formed : Formed target code) (table : TypedSubst source target) :
    TypedSubst ((code.subst table.data).finalContext source) (code.finalContext target) :=
  match formed with
  | .done => table
  | .call (family := family) (origin := origin) (continuation := continuation)
      annotation _ body => by
      change TypedSubst ((continuation.subst table.data.lift).finalContext
        (source ++ [FieldDecl.mk family (origin.subst table.data.root.raw table.data.image)])) _
      have next := finalTable body (table.lift family origin annotation)
      rw [lifted_code table family origin annotation continuation] at next
      exact next


private theorem query_snapshot {source target : Context} {family : Family} {origin : Expr}
    {code : Scheduled.Code} (table : TypedSubst source target)
    (producer : Scheduled.Formed target family origin code) (snapshot : LawfulPackets source)
    (endpoint : Nat) :
    Scheduled.queryDen producer (pullSnapshot table snapshot).env () endpoint =
      Scheduled.queryDen producer (table.pullEnv snapshot.env) () endpoint := by
  induction producer with
  | empty => rw [Scheduled.queryDen_empty, Scheduled.queryDen_empty]
  | @emit release expression value =>
      rw [Scheduled.queryDen_emit, Scheduled.queryDen_emit]
      exact congrArg (fun packet : Packet family => if release ≤ endpoint then [packet] else [])
        (pullSnapshot_eval table snapshot value)
  | choice first second ihFirst ihSecond =>
      rw [Scheduled.queryDen_choice, Scheduled.queryDen_choice, ihFirst, ihSecond]
  | gate child ih => rw [Scheduled.queryDen_gate, Scheduled.queryDen_gate, ih]
  | @joinCaptured children childFormed ih =>
      rw [Scheduled.queryDen_joinCaptured, Scheduled.queryDen_joinCaptured]
      unfold Scheduled.queryCaptured
      apply congrArg (fun action => children.attach.flatMap action)
      funext child
      rw [ih child.val child.property]

private theorem producer_substitution {source target : Context} {family : Family} {origin : Expr}
    {code : Scheduled.Code} (table : TypedSubst source target)
    (producer : Scheduled.Formed target family origin code) (snapshot : LawfulPackets source)
    (endpoint : Nat) :
    Scheduled.queryDen (producer.subst table) snapshot.env () endpoint =
      Scheduled.queryDen producer (pullSnapshot table snapshot).env () endpoint :=
  (Scheduled.queryDen_substitution table producer snapshot.env () endpoint).trans
    (query_snapshot table producer snapshot endpoint).symm

private theorem origin_pull {source target : Context} {family : Family} {origin : Expr}
    (table : TypedSubst source target) (annotation : Has target origin (.read family.domain))
    (snapshot : LawfulPackets source) :
    cast (domain_interpret family) (snapshot.eval (table.applyHas annotation)) =
      cast (domain_interpret family) ((pullSnapshot table snapshot).eval annotation) :=
  congrArg (cast (domain_interpret family)) (apply_snapshot_eval table snapshot annotation)

private def moveChild {source target : Context} {family : Family} {origin : Expr}
    (table : TypedSubst source target) (annotation : Has target origin (.read family.domain))
    (snapshot : LawfulPackets source) (child : Child (family := family) (table.applyHas annotation) snapshot) :
    Child (family := family) annotation (pullSnapshot table snapshot) :=
  cast (congrArg (Family.Child family) (origin_pull table annotation snapshot)) child

private theorem whole_moveChild {source target : Context} {family : Family} {origin : Expr}
    (table : TypedSubst source target) (annotation : Has target origin (.read family.domain))
    (snapshot : LawfulPackets source) (child : Child (family := family) (table.applyHas annotation) snapshot) :
    whole annotation (pullSnapshot table snapshot) (moveChild table annotation snapshot child) =
      whole (table.applyHas annotation) snapshot child :=
  Sigma.ext (origin_pull table annotation snapshot).symm (cast_heq _ _)

private theorem children_substitution {source target : Context} {family : Family} {origin : Expr}
    {code : Scheduled.Code} (table : TypedSubst source target)
    (annotation : Has target origin (.read family.domain))
    (producer : Scheduled.Formed target family origin code) (snapshot : LawfulPackets source)
    (endpoint : Nat) :
    (queryChildren (table.applyHas annotation) (producer.subst table) snapshot endpoint).map
        (moveChild table annotation snapshot) =
      queryChildren annotation producer (pullSnapshot table snapshot) endpoint := by
  have injective : Function.Injective (whole annotation (pullSnapshot table snapshot)) := by
    intro first second same
    exact eq_of_heq (Sigma.mk.inj same).2
  apply injective.list_map
  calc
    _ = (queryChildren (table.applyHas annotation) (producer.subst table) snapshot endpoint).map
        (whole (table.applyHas annotation) snapshot) := by
      rw [List.map_map]
      apply congrArg (fun action =>
        (queryChildren (table.applyHas annotation) (producer.subst table) snapshot endpoint).map action)
      funext child
      exact whole_moveChild table annotation snapshot child
    _ = Scheduled.queryDen (producer.subst table) snapshot.env () endpoint :=
      queryChildren_whole (table.applyHas annotation) (producer.subst table) snapshot endpoint
    _ = Scheduled.queryDen producer (pullSnapshot table snapshot).env () endpoint :=
      producer_substitution table producer snapshot endpoint
    _ = _ := (queryChildren_whole annotation producer (pullSnapshot table snapshot) endpoint).symm

private theorem snoc_packet_eq {ctx : Context} {family : Family} {origin : Expr}
    (snapshot : LawfulPackets ctx) (annotation : Has ctx origin (.read family.domain))
    (first second : Packet family)
    (firstAgrees : first.1 = cast (domain_interpret family) (snapshot.eval annotation))
    (secondAgrees : second.1 = cast (domain_interpret family) (snapshot.eval annotation))
    (same : first = second) :
    snapshot.snoc annotation first firstAgrees = snapshot.snoc annotation second secondAgrees := by
  cases same
  rfl

private theorem pull_extend {source target : Context} {family : Family} {origin : Expr}
    (table : TypedSubst source target) (annotation : Has target origin (.read family.domain))
    (snapshot : LawfulPackets source) (child : Child (family := family) (table.applyHas annotation) snapshot) :
    pullSnapshot (table.lift family origin annotation) (extend (table.applyHas annotation) snapshot child) =
      extend annotation (pullSnapshot table snapshot) (moveChild table annotation snapshot child) := by
  exact (pullSnapshot_lift_snoc table annotation snapshot
      (whole (table.applyHas annotation) snapshot child) rfl).trans
    (snoc_packet_eq (pullSnapshot table snapshot) annotation _ _ _ rfl
      (whole_moveChild table annotation snapshot child).symm)

private theorem call_query_cast {current result : Context} {family : Family} {origin : Expr}
    {producerCode : Scheduled.Code} (annotation : Has current origin (.read family.domain))
    (producer : Scheduled.Formed current family origin producerCode)
    {first second : Code} (same : first = second)
    (body : Formed (current ++ [FieldDecl.mk family origin]) first)
    (table : TypedSubst (first.finalContext (current ++ [FieldDecl.mk family origin])) result)
    (snapshot : LawfulPackets current) (endpoint : Nat) :
    (queryDen (.call annotation producer
        (cast (congrArg (Formed (current ++ [FieldDecl.mk family origin])) same) body))
      snapshot endpoint).map
        (pullSnapshot (cast (congrArg (fun raw =>
          TypedSubst (raw.finalContext (current ++ [FieldDecl.mk family origin])) result) same) table)) =
      (queryDen (.call annotation producer body) snapshot endpoint).map (pullSnapshot table) := by
  cases same
  rfl

private theorem substitution_call {source target : Context} {family : Family} {origin : Expr}
    {producerCode : Scheduled.Code} {continuation : Code}
    (table : TypedSubst source target) (annotation : Has target origin (.read family.domain))
    (producer : Scheduled.Formed target family origin producerCode)
    (body : Formed (target ++ [FieldDecl.mk family origin]) continuation)
    (snapshot : LawfulPackets source) (endpoint : Nat) :
    (queryDen ((Formed.call annotation producer body).subst table) snapshot endpoint).map
        (pullSnapshot (finalTable (.call annotation producer body) table)) =
      (queryDen (.call (table.applyHas annotation) (producer.subst table)
        (body.subst (table.lift family origin annotation))) snapshot endpoint).map
        (pullSnapshot (finalTable body (table.lift family origin annotation))) := by
  exact call_query_cast (table.applyHas annotation) (producer.subst table)
    (lifted_code table family origin annotation continuation)
    (body.subst (table.lift family origin annotation))
    (finalTable body (table.lift family origin annotation)) snapshot endpoint

/-- Typed substitution commutes with the complete ordered recursive answer list.
The final typed lift transports all retained packet fields back to the original final context. -/
theorem queryDen_substitution {target : Context} {code : Code} (formed : Formed target code) :
    ∀ {source : Context} (table : TypedSubst source target) (snapshot : LawfulPackets source) (endpoint : Nat),
      (queryDen (formed.subst table) snapshot endpoint).map (pullSnapshot (finalTable formed table)) =
        queryDen formed (pullSnapshot table snapshot) endpoint := by
  induction formed with
  | done => intro source table snapshot endpoint; rfl
  | @call current family origin producerCode continuation annotation producer body ih =>
      intro source table snapshot endpoint
      apply (substitution_call table annotation producer body snapshot endpoint).trans
      change ((queryChildren (table.applyHas annotation) (producer.subst table) snapshot endpoint).flatMap
        (fun child => queryDen (body.subst (table.lift family origin annotation))
          (extend (table.applyHas annotation) snapshot child) endpoint)).map
            (pullSnapshot (finalTable body (table.lift family origin annotation))) =
        (queryChildren annotation producer (pullSnapshot table snapshot) endpoint).flatMap
          (fun child => queryDen body (extend annotation (pullSnapshot table snapshot) child) endpoint)
      rw [List.map_flatMap]
      calc
        _ = (queryChildren (table.applyHas annotation) (producer.subst table) snapshot endpoint).flatMap
            (fun child => queryDen body
              (pullSnapshot (table.lift family origin annotation)
                (extend (table.applyHas annotation) snapshot child)) endpoint) := by
          apply congrArg (fun action =>
            (queryChildren (table.applyHas annotation) (producer.subst table) snapshot endpoint).flatMap action)
          funext child
          exact ih (table.lift family origin annotation)
            (extend (table.applyHas annotation) snapshot child) endpoint
        _ = (queryChildren (table.applyHas annotation) (producer.subst table) snapshot endpoint).flatMap
            (fun child => queryDen body (extend annotation (pullSnapshot table snapshot)
              (moveChild table annotation snapshot child)) endpoint) := by
          apply congrArg (fun action =>
            (queryChildren (table.applyHas annotation) (producer.subst table) snapshot endpoint).flatMap action)
          funext child
          exact congrArg (fun next => queryDen body next endpoint) (pull_extend table annotation snapshot child)
        _ = _ := by
          rw [← children_substitution table annotation producer snapshot endpoint, List.flatMap_map]

/-- Compiler endpoint queries retain the same order, duplicates, and complete snapshots. -/
theorem compile_substitution {source target : Context} {code : Code} (formed : Formed target code)
    (table : TypedSubst source target) (snapshot : LawfulPackets source) (endpoint : Nat) :
    ((compile (formed.subst table) snapshot).query endpoint).map (pullSnapshot (finalTable formed table)) =
      (compile formed (pullSnapshot table snapshot)).query endpoint := by
  rw [compile_correct, compile_correct]
  exact queryDen_substitution formed table snapshot endpoint

open CategoryTheory MinervaOrder FunctorToTypesSlice RestrictedEvidence
open FutureEvidence Refinement DependentExtension

open scoped Classical in
/-- Signed endpoint support follows from the ordered law; it does not identify arbitrary formation records. -/
theorem signed_substitution {source target : Context} {code : Code} (formed : Formed target code)
    (table : TypedSubst source target) {C : Type} [Category C] (clock : C ⥤ Nat)
    {A : C ⥤ Type} (outer : Formation.Tail A)
    {x y : (totalFunctor outer.context).Elements} (arrow : x ⟶ y) (snapshot : LawfulPackets source) :
    (((signed (formed.subst table) clock outer).map.app x snapshot).app arrow).image
        (pullSnapshot (finalTable formed table)) =
      ((signed formed clock outer).map.app x (pullSnapshot table snapshot)).app arrow := by
  rw [signed_future, signed_future]
  apply Finset.ext
  intro result
  simp only [Finset.mem_image, List.mem_toFinset]
  rw [← queryDen_substitution formed table snapshot (clock.obj y.1)]
  exact List.mem_map.symm

end Minerva.Affect.DependentCode.Nested

/-- info: 'Minerva.Affect.DependentCode.Nested.pullSnapshot_identity_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.pullSnapshot_identity_iff

/-- info: 'Minerva.Affect.DependentCode.Nested.pullSnapshot_composition_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.pullSnapshot_composition_eq

/-- info: 'Minerva.Affect.DependentCode.Nested.pullSnapshot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.pullSnapshot

/-- info: 'Minerva.Affect.DependentCode.Nested.pullSnapshot_root' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.pullSnapshot_root

/-- info: 'Minerva.Affect.DependentCode.Nested.pullSnapshot_lookup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.pullSnapshot_lookup

/-- info: 'Minerva.Affect.DependentCode.Nested.pullSnapshot_eval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.pullSnapshot_eval

/-- info: 'Minerva.Affect.DependentCode.Nested.apply_snapshot_eval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.apply_snapshot_eval

/-- info: 'Minerva.Affect.DependentCode.Nested.pullSnapshot_identity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.pullSnapshot_identity

/-- info: 'Minerva.Affect.DependentCode.Nested.pullSnapshot_composition' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.pullSnapshot_composition

/-- info: 'Minerva.Affect.DependentCode.Nested.pull_snoc_agreement' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.pull_snoc_agreement

/-- info: 'Minerva.Affect.DependentCode.Nested.pullSnapshot_lift_snoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.pullSnapshot_lift_snoc

/-- info: 'Minerva.Affect.DependentCode.Nested.finalTable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.finalTable

/-- info: 'Minerva.Affect.DependentCode.Nested.queryDen_substitution' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.queryDen_substitution

/-- info: 'Minerva.Affect.DependentCode.Nested.compile_substitution' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.compile_substitution

/-- info: 'Minerva.Affect.DependentCode.Nested.signed_substitution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.signed_substitution
