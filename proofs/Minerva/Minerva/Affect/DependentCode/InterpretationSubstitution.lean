import Minerva.Affect.DependentCode.Interpretation
import Minerva.Affect.DependentCode.TypedSubstitution

/-! Whole packets commute with the existing typed finite substitution. -/

namespace Minerva.Affect.DependentCode

theorem Range.subst_eq (sort : JSort) (rootImage : Expr) (image : Nat → Expr) :
    Range (sort.subst rootImage image) = Range sort := by
  cases sort <;> rfl

/-- Interpret the stored images before asking whether the source fields have lawful origins. -/
def TypedSubst.pullEnv {source target : Context} {carrier : Type}
    (σ : TypedSubst source target) (env : BareEnv source carrier) : BareEnv target carrier where
  root t := evalOperation σ.rootTyping env t
  packet f j r lookup t := evalOperation (σ.fieldTyping j f r lookup) env t

theorem TypedSubst.pullEnv_root {source target : Context} {carrier : Type}
    (σ : TypedSubst source target) (env : BareEnv source carrier) (t : carrier) :
    (σ.pullEnv env).root t = evalOperation σ.rootTyping env t := rfl

theorem TypedSubst.pullEnv_packet {source target : Context} {carrier : Type}
    (σ : TypedSubst source target) (env : BareEnv source carrier)
    (f : Family) (j : Nat) (r : Expr) (lookup : target[j]? = some ⟨f, r⟩) (t : carrier) :
    (σ.pullEnv env).packet f j r lookup t = evalOperation (σ.fieldTyping j f r lookup) env t := rfl

/-- Evaluation uses the same actual packet, including through conversion. -/
theorem eval_substitution {source target : Context} {carrier : Type} {e : Expr} {sort : JSort}
    (σ : TypedSubst source target) (h : Has target e sort)
    (env : BareEnv source carrier) (t : carrier) :
    cast (Range.subst_eq sort σ.data.root.raw σ.data.image)
      (evalOperation (σ.applyHas h) env t) = evalOperation h (σ.pullEnv env) t := by
  cases h with
  | root => rfl
  | tri d => rfl
  | bit b => rfl
  | ordinalConst _ _ _ => rfl
  | pair left right =>
    exact Prod.ext (eval_substitution σ left env t) (eval_substitution σ right env t)
  | fst paired => exact congrArg Prod.fst (eval_substitution σ paired env t)
  | snd paired => exact congrArg Prod.snd (eval_substitution σ paired env t)
  | field lookup origin => rfl
  | pack origin value => exact eval_substitution σ value env t
  | ordinalZero origin =>
    exact congrArg (fun d : Fin 3 => (⟨d, ⟨0, by omega⟩⟩ : Packet .ordinal))
      (eval_substitution σ origin env t)
  | ordinalLast origin =>
    exact congrArg (fun d : Fin 3 => (⟨d, Fin.last (d.val + 1)⟩ : Packet .ordinal))
      (eval_substitution σ origin env t)
  | bitsFill origin bit =>
    exact congrArg₂ (fun p : Sigma V => fun b : Bool => (⟨p, fun _ => b⟩ : Packet .bits))
      (eval_substitution σ origin env t) (eval_substitution σ bit env t)
  | bitsPattern origin head rest =>
    have bits : (evalOperation (σ.applyHas head) env t, evalOperation (σ.applyHas rest) env t) =
        (evalOperation head (σ.pullEnv env) t, evalOperation rest (σ.pullEnv env) t) :=
      Prod.ext (eval_substitution σ head env t) (eval_substitution σ rest env t)
    exact congrArg₂ (fun p : Sigma V => fun bs : Bool × Bool =>
      (⟨p, fun i => if i.val = 0 then bs.1 else bs.2⟩ : Packet .bits))
      (eval_substitution σ origin env t) bits
  | convert value plan => exact eval_substitution σ value env t
termination_by sizeOf e
decreasing_by all_goals simp_all <;> omega

theorem eval_packet_substitution {source target : Context} {carrier : Type}
    {f : Family} {r v : Expr} (σ : TypedSubst source target)
    (h : Has target v (.value f r)) (env : BareEnv source carrier) (t : carrier) :
    evalOperation (σ.applyHas h) env t = evalOperation h (σ.pullEnv env) t :=
  eval_substitution σ h env t

theorem TypedSubst.pullEnv_laws {source target : Context} {carrier : Type}
    (σ : TypedSubst source target) (env : BareEnv source carrier) (laws : EnvLaws env) :
    EnvLaws (σ.pullEnv env) where
  field_origin f j r lookup origin t := by
    exact (origin_sound (σ.fieldTyping j f r lookup) env laws t).trans
      (congrArg (cast (domain_interpret f))
        ((eval_coherent (Has.originRead (σ.fieldTyping j f r lookup))
          (σ.applyHas origin) env t).trans (eval_substitution σ origin env t)))

/-- The converted expression keeps the value operation's complete packet. -/
theorem convert_substitution {source target : Context} {carrier : Type}
    {f : Family} {r s v : Expr} {q : EqPlan} (σ : TypedSubst source target)
    (value : Has target v (.value f r)) (plan : EqDeriv target f.domain r s q)
    (env : BareEnv source carrier) (t : carrier) :
    evalOperation (σ.applyHas (.convert value plan)) env t =
      evalOperation value (σ.pullEnv env) t :=
  eval_packet_substitution σ (.convert value plan) env t

theorem pack_substitution {source target : Context} {carrier : Type}
    {f : Family} {r v : Expr} (σ : TypedSubst source target)
    (annotation : Has target r (.read f.domain)) (value : Has target v (.value f r))
    (env : BareEnv source carrier) (t : carrier) :
    evalOperation (σ.applyHas (.pack annotation value)) env t =
      evalOperation value (σ.pullEnv env) t :=
  eval_substitution σ (.pack annotation value) env t

theorem equality_substitution {source target : Context} {carrier : Type}
    {sort : ReadSort} {a b : Expr} {q : EqPlan} (σ : TypedSubst source target)
    (plan : EqDeriv target sort a b q) (env : BareEnv source carrier) (t : carrier) :
    evalOperation (EqDeriv.reads (σ.applyEq plan)).1 env t =
        evalOperation (EqDeriv.reads plan).1 (σ.pullEnv env) t ∧
      evalOperation (EqDeriv.reads (σ.applyEq plan)).2 env t =
        evalOperation (EqDeriv.reads plan).2 (σ.pullEnv env) t ∧
      evalOperation (EqDeriv.reads (σ.applyEq plan)).1 env t =
        evalOperation (EqDeriv.reads (σ.applyEq plan)).2 env t := by
  exact ⟨(eval_coherent (EqDeriv.reads (σ.applyEq plan)).1
      (σ.applyHas (EqDeriv.reads plan).1) env t).trans
        (eval_substitution σ (EqDeriv.reads plan).1 env t),
    (eval_coherent (EqDeriv.reads (σ.applyEq plan)).2
      (σ.applyHas (EqDeriv.reads plan).2) env t).trans
        (eval_substitution σ (EqDeriv.reads plan).2 env t),
    equality_sound (σ.applyEq plan) env t⟩

theorem origin_substitution {source target : Context} {carrier : Type}
    {f : Family} {r v : Expr} (σ : TypedSubst source target)
    (h : Has target v (.value f r)) (env : BareEnv source carrier) (t : carrier) :
    cast (domain_interpret f) (evalOperation (Has.originRead (σ.applyHas h)) env t) =
      cast (domain_interpret f) (evalOperation (Has.originRead h) (σ.pullEnv env) t) := by
  exact congrArg (cast (domain_interpret f))
    ((eval_coherent (Has.originRead (σ.applyHas h))
      (σ.applyHas (Has.originRead h)) env t).trans
        (eval_substitution σ (Has.originRead h) env t))

private theorem child_cast_eq {D : Type} {F : D → Type} {a b : D} {x : F a} {y : F b}
    (indices : a = b) (packets : (⟨a, x⟩ : Sigma F) = ⟨b, y⟩) :
    cast (congrArg F indices) x = y := by
  cases indices
  exact eq_of_heq (Sigma.mk.inj packets).2

/-- The index cast follows the whole-packet equality, rather than selecting a new child. -/
theorem valueInFibre_substitution {source target : Context} {carrier : Type}
    {f : Family} {r v : Expr} (σ : TypedSubst source target)
    (h : Has target v (.value f r)) (env : BareEnv source carrier) (laws : EnvLaws env)
    (t : carrier) :
    cast (congrArg f.Child (origin_substitution σ h env t))
        (valueInFibre (σ.applyHas h) env laws t) =
      valueInFibre h (σ.pullEnv env) (σ.pullEnv_laws env laws) t := by
  apply child_cast_eq (origin_substitution σ h env t)
  exact (packet_reconstruct (σ.applyHas h) env laws t).trans
    ((eval_packet_substitution σ h env t).trans
      (packet_reconstruct h (σ.pullEnv env) (σ.pullEnv_laws env laws) t).symm)

private theorem eval_indices_heq {ctx : Context} {carrier : Type}
    {e e' : Expr} {sort sort' : JSort} (h : Has ctx e sort) (k : Has ctx e' sort')
    (operations : e = e') (statements : sort = sort') (env : BareEnv ctx carrier) (t : carrier) :
    HEq (evalOperation h env t) (evalOperation k env t) := by
  cases operations
  cases statements
  exact heq_of_eq (eval_coherent h k env t)

/-- Semantic identity is pointwise; it does not identify typing certificates. -/
theorem eval_substitution_id {ctx : Context} {carrier : Type} {e : Expr} {sort : JSort}
    (formed : CtxOK ctx) (h : Has ctx e sort) (env : BareEnv ctx carrier) (t : carrier) :
    evalOperation h ((TypedSubst.id formed).pullEnv env) t = evalOperation h env t := by
  have indices := TypedSubst.id_indices formed h
  have same := eval_indices_heq ((TypedSubst.id formed).applyHas h) h
    (Node.operation.inj indices.1) (Statement.has.inj indices.2) env t
  cases sort with
  | read sort => exact (eval_substitution (TypedSubst.id formed) h env t).symm.trans (eq_of_heq same)
  | value f r => exact (eval_substitution (TypedSubst.id formed) h env t).symm.trans (eq_of_heq same)

/-- Composed interpretation agrees at each actual operation, including its result origin. -/
theorem eval_substitution_comp {source middle target : Context} {carrier : Type}
    {e : Expr} {sort : JSort} (σ : TypedSubst source middle) (τ : TypedSubst middle target)
    (h : Has target e sort) (env : BareEnv source carrier) (t : carrier) :
    evalOperation h ((σ.comp τ).pullEnv env) t =
      evalOperation h (τ.pullEnv (σ.pullEnv env)) t := by
  have indices := TypedSubst.comp_indices σ τ h
  have same := eval_indices_heq ((σ.comp τ).applyHas h) (σ.applyHas (τ.applyHas h))
    (Node.operation.inj indices.1) (Statement.has.inj indices.2) env t
  cases sort with
  | read sort =>
    exact (eval_substitution (σ.comp τ) h env t).symm.trans
      ((eq_of_heq same).trans ((eval_substitution σ (τ.applyHas h) env t).trans
        (eval_substitution τ h (σ.pullEnv env) t)))
  | value f r =>
    exact (eval_substitution (σ.comp τ) h env t).symm.trans
      ((eq_of_heq same).trans ((eval_substitution σ (τ.applyHas h) env t).trans
        (eval_substitution τ h (σ.pullEnv env) t)))

theorem TypedSubst.pullEnv_id_root {ctx : Context} {carrier : Type}
    (formed : CtxOK ctx) (env : BareEnv ctx carrier) (t : carrier) :
    ((TypedSubst.id formed).pullEnv env).root t = env.root t :=
  eval_substitution_id formed .root env t

theorem TypedSubst.pullEnv_id_packet {ctx : Context} {carrier : Type}
    (formed : CtxOK ctx) (env : BareEnv ctx carrier)
    (f : Family) (j : Nat) (r : Expr) (lookup : ctx[j]? = some ⟨f, r⟩) (t : carrier) :
    ((TypedSubst.id formed).pullEnv env).packet f j r lookup t = env.packet f j r lookup t :=
  eval_substitution_id formed (.field lookup (formed.originRead lookup)) env t

theorem TypedSubst.pullEnv_comp_root {source middle target : Context} {carrier : Type}
    (σ : TypedSubst source middle) (τ : TypedSubst middle target)
    (env : BareEnv source carrier) (t : carrier) :
    ((σ.comp τ).pullEnv env).root t = (τ.pullEnv (σ.pullEnv env)).root t :=
  eval_substitution_comp σ τ .root env t

theorem TypedSubst.pullEnv_comp_packet {source middle target : Context} {carrier : Type}
    (σ : TypedSubst source middle) (τ : TypedSubst middle target)
    (env : BareEnv source carrier) (f : Family) (j : Nat) (r : Expr)
    (lookup : target[j]? = some ⟨f, r⟩) (t : carrier) :
    ((σ.comp τ).pullEnv env).packet f j r lookup t =
      (τ.pullEnv (σ.pullEnv env)).packet f j r lookup t :=
  eval_substitution_comp σ τ (.field lookup (τ.targetFormed.originRead lookup)) env t

theorem eval_apply_id {ctx : Context} {carrier : Type} {e : Expr} {sort : JSort}
    (formed : CtxOK ctx) (h : Has ctx e sort) (env : BareEnv ctx carrier) (t : carrier) :
    cast (Range.subst_eq sort (TypedSubst.id formed).data.root.raw
      (TypedSubst.id formed).data.image)
        (evalOperation ((TypedSubst.id formed).applyHas h) env t) = evalOperation h env t :=
  (eval_substitution (TypedSubst.id formed) h env t).trans (eval_substitution_id formed h env t)

theorem eval_apply_comp {source middle target : Context} {carrier : Type}
    {e : Expr} {sort : JSort} (σ : TypedSubst source middle) (τ : TypedSubst middle target)
    (h : Has target e sort) (env : BareEnv source carrier) (t : carrier) :
    cast (Range.subst_eq sort (σ.comp τ).data.root.raw (σ.comp τ).data.image)
        (evalOperation ((σ.comp τ).applyHas h) env t) =
      cast (Range.subst_eq sort τ.data.root.raw τ.data.image)
        (cast (Range.subst_eq (sort.subst τ.data.root.raw τ.data.image)
          σ.data.root.raw σ.data.image) (evalOperation (σ.applyHas (τ.applyHas h)) env t)) := by
  exact (eval_substitution (σ.comp τ) h env t).trans
    ((eval_substitution_comp σ τ h env t).trans
      ((eval_substitution τ h (σ.pullEnv env) t).symm.trans
        (congrArg (cast (Range.subst_eq sort τ.data.root.raw τ.data.image))
          (eval_substitution σ (τ.applyHas h) env t).symm)))

end Minerva.Affect.DependentCode

/-- info: 'Minerva.Affect.DependentCode.Range.subst_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Range.subst_eq

/-- info: 'Minerva.Affect.DependentCode.TypedSubst.pullEnv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedSubst.pullEnv

/-- info: 'Minerva.Affect.DependentCode.TypedSubst.pullEnv_root' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedSubst.pullEnv_root

/-- info: 'Minerva.Affect.DependentCode.TypedSubst.pullEnv_packet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedSubst.pullEnv_packet

/-- info: 'Minerva.Affect.DependentCode.eval_substitution' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.eval_substitution

/-- info: 'Minerva.Affect.DependentCode.eval_packet_substitution' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.eval_packet_substitution

/-- info: 'Minerva.Affect.DependentCode.TypedSubst.pullEnv_laws' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedSubst.pullEnv_laws

/-- info: 'Minerva.Affect.DependentCode.convert_substitution' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.convert_substitution

/-- info: 'Minerva.Affect.DependentCode.pack_substitution' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.pack_substitution

/-- info: 'Minerva.Affect.DependentCode.equality_substitution' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.equality_substitution

/-- info: 'Minerva.Affect.DependentCode.origin_substitution' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.origin_substitution

/-- info: 'Minerva.Affect.DependentCode.valueInFibre_substitution' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.valueInFibre_substitution

/-- info: 'Minerva.Affect.DependentCode.eval_substitution_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.eval_substitution_id

/-- info: 'Minerva.Affect.DependentCode.eval_substitution_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.eval_substitution_comp

/-- info: 'Minerva.Affect.DependentCode.TypedSubst.pullEnv_id_root' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedSubst.pullEnv_id_root

/-- info: 'Minerva.Affect.DependentCode.TypedSubst.pullEnv_id_packet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedSubst.pullEnv_id_packet

/-- info: 'Minerva.Affect.DependentCode.TypedSubst.pullEnv_comp_root' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedSubst.pullEnv_comp_root

/-- info: 'Minerva.Affect.DependentCode.TypedSubst.pullEnv_comp_packet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedSubst.pullEnv_comp_packet

/-- info: 'Minerva.Affect.DependentCode.eval_apply_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.eval_apply_id

/-- info: 'Minerva.Affect.DependentCode.eval_apply_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.eval_apply_comp
