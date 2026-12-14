import Minerva.Affect.DependentCode.Formation
import Mathlib.Data.Fin.Basic

/-! Fixed-signature whole-packet evaluation under field-coherent bare environments. -/

namespace Minerva.Affect.DependentCode

/- The fixed signature is interpreted before any context environment. -/
def V (d : Fin 3) := Fin (d.val + 2)
def W (p : Sigma V) := Fin (p.2.val + 1) → Bool

def Family.Dom : Family → Type
  | .ordinal => Fin 3
  | .bits => Sigma V

def Family.Child : (f : Family) → f.Dom → Type
  | .ordinal, d => V d
  | .bits, p => W p

abbrev Packet (f : Family) := Sigma f.Child

def ReadSort.interpret : ReadSort → Type
  | .tri => Fin 3
  | .bool => Bool
  | .packet f => Packet f
  | .pair s t => s.interpret × t.interpret

def Range : JSort → Type
  | .read s => s.interpret
  | .value f _ => Packet f

theorem domain_interpret (f : Family) : Range (.read f.domain) = f.Dom := by
  cases f <;> rfl

/-- Packet access uses a raw lookup, with no equation referring to evaluation. -/
structure BareEnv (ctx : Context) (carrier : Type) where
  root : carrier → Fin 3
  packet : ∀ (f : Family) (j : Nat) (r : Expr),
    ctx[j]? = some ⟨f, r⟩ → carrier → Packet f

def Tri.interpret : Tri → Fin 3
  | .zero => 0
  | .one => 1
  | .two => 2

def evalOperation {ctx : Context} {carrier : Type} {e : Expr} {sort : JSort}
    (h : Has ctx e sort) (env : BareEnv ctx carrier) (t : carrier) : Range sort :=
  match h with
  | .root => env.root t
  | .tri d => d.interpret
  | .bit b => b
  | .ordinalConst d child bounded =>
    ⟨d.interpret, ⟨child, by cases d <;> exact bounded⟩⟩
  | .pair h k => (evalOperation h env t, evalOperation k env t)
  | .fst h => (evalOperation h env t).1
  | .snd h => (evalOperation h env t).2
  | .field (f := f) (j := j) (r := r) lookup _ => env.packet f j r lookup t
  | .pack (f := f) (r := r) _ h => evalOperation (sort := .value f r) h env t
  | .ordinalZero h =>
    let d := evalOperation h env t
    ⟨d, ⟨0, by omega⟩⟩
  | .ordinalLast h =>
    let d := evalOperation h env t
    ⟨d, Fin.last (d.val + 1)⟩
  | .bitsFill h b => ⟨evalOperation h env t, fun _ => evalOperation b env t⟩
  | .bitsPattern h a b =>
    ⟨evalOperation h env t, fun i =>
      if i.val = 0 then evalOperation a env t else evalOperation b env t⟩
  | .convert (f := f) (r := r) h _ => evalOperation (sort := .value f r) h env t

/-- Only actual field packets need an externally supplied origin equation. -/
structure EnvLaws {ctx : Context} {carrier : Type} (env : BareEnv ctx carrier) : Prop where
  field_origin : ∀ (f : Family) (j : Nat) (r : Expr)
    (lookup : ctx[j]? = some ⟨f, r⟩) (origin : Has ctx r (.read f.domain)) (t : carrier),
    (env.packet f j r lookup t).1 =
      cast (domain_interpret f) (evalOperation origin env t)

/-- Administrative typing and equality-plan presentations do not choose payload operations. -/
theorem eval_coherent {ctx : Context} {carrier : Type} {e : Expr} {sort : JSort}
    (h k : Has ctx e sort) (env : BareEnv ctx carrier) (t : carrier) :
    evalOperation h env t = evalOperation k env t := by
  cases h with
  | root => cases k; rfl
  | tri d => cases k; rfl
  | bit b => cases k; rfl
  | ordinalConst d child bounded => cases k; rfl
  | pair left right =>
    cases k with
    | pair a b =>
      exact Prod.ext (eval_coherent left a env t) (eval_coherent right b env t)
  | fst pair =>
    cases k with
    | fst other => exact congrArg Prod.fst (eval_coherent pair other env t)
  | snd pair =>
    cases k with
    | snd other => exact congrArg Prod.snd (eval_coherent pair other env t)
  | field lookup origin => cases k; rfl
  | pack origin value =>
    cases k with
    | pack _ other => exact eval_coherent value other env t
  | ordinalZero origin =>
    cases k with
    | ordinalZero other =>
      exact congrArg (fun d : Fin 3 => (⟨d, ⟨0, by omega⟩⟩ : Packet .ordinal))
        (eval_coherent origin other env t)
  | ordinalLast origin =>
    cases k with
    | ordinalLast other =>
      exact congrArg (fun d : Fin 3 => (⟨d, Fin.last (d.val + 1)⟩ : Packet .ordinal))
        (eval_coherent origin other env t)
  | bitsFill origin bit =>
    cases k with
    | bitsFill other otherBit =>
      exact congrArg₂ (fun p : Sigma V => fun b : Bool => (⟨p, fun _ => b⟩ : Packet .bits))
        (eval_coherent origin other env t) (eval_coherent bit otherBit env t)
  | bitsPattern origin head rest =>
    cases k with
    | bitsPattern other otherHead otherRest =>
      have sameBits : (evalOperation head env t, evalOperation rest env t) =
          (evalOperation otherHead env t, evalOperation otherRest env t) :=
        Prod.ext (eval_coherent head otherHead env t) (eval_coherent rest otherRest env t)
      exact congrArg₂ (fun p : Sigma V => fun bs : Bool × Bool =>
        (⟨p, fun i => if i.val = 0 then bs.1 else bs.2⟩ : Packet .bits))
        (eval_coherent origin other env t) sameBits
  | convert value plan =>
    cases k with
    | convert other _ => exact eval_coherent value other env t
termination_by sizeOf e
decreasing_by all_goals simp_all <;> omega

theorem equality_sound {ctx : Context} {carrier : Type} {s : ReadSort}
    {a b : Expr} {q : EqPlan} (h : EqDeriv ctx s a b q)
    (env : BareEnv ctx carrier) (t : carrier) :
    evalOperation (EqDeriv.reads h).1 env t = evalOperation (EqDeriv.reads h).2 env t := by
  cases h with
  | refl endpoint => rfl
  | fstPair left right => rfl
  | symm plan => exact (equality_sound plan env t).symm
  | trans first second =>
    exact (equality_sound first env t).trans
      ((eval_coherent (EqDeriv.reads first).2 (EqDeriv.reads second).1 env t).trans
        (equality_sound second env t))
termination_by sizeOf q
decreasing_by all_goals simp_all <;> omega

/-- All non-field origin clauses are proved from the represented constructors. -/
theorem origin_sound {ctx : Context} {carrier : Type} {f : Family} {r v : Expr}
    (h : Has ctx v (.value f r)) (env : BareEnv ctx carrier) (laws : EnvLaws env)
    (t : carrier) :
    (evalOperation h env t).1 =
      cast (domain_interpret f) (evalOperation (Has.originRead h) env t) := by
  cases h with
  | field lookup origin => exact laws.field_origin _ _ _ lookup origin t
  | ordinalZero origin => rfl
  | ordinalLast origin => rfl
  | ordinalConst d child bounded => rfl
  | bitsFill origin bit => rfl
  | bitsPattern origin head rest => rfl
  | convert value plan =>
    exact (origin_sound value env laws t).trans
      (congrArg (cast (domain_interpret f))
        ((eval_coherent (Has.originRead value) (EqDeriv.reads plan).1 env t).trans
          (equality_sound plan env t)))
termination_by sizeOf v
decreasing_by simp_all; omega

theorem pack_origin {ctx : Context} {carrier : Type} {f : Family} {r v : Expr}
    (annotation : Has ctx r (.read f.domain)) (value : Has ctx v (.value f r))
    (env : BareEnv ctx carrier) (laws : EnvLaws env) (t : carrier) :
    (evalOperation (.pack annotation value) env t).1 =
      cast (domain_interpret f) (evalOperation annotation env t) :=
  (origin_sound value env laws t).trans
    (congrArg (cast (domain_interpret f))
      (eval_coherent (Has.originRead value) annotation env t))

theorem convert_plan_irrel {ctx : Context} {carrier : Type} {f : Family}
    {r s v : Expr} {p q : EqPlan} (h : Has ctx v (.value f r))
    (first : EqDeriv ctx f.domain r s p) (second : EqDeriv ctx f.domain r s q)
    (env : BareEnv ctx carrier) (t : carrier) :
    evalOperation (.convert h first) env t = evalOperation (.convert h second) env t := rfl

/-- Expose the child in the required fibre only after the whole-packet origin theorem. -/
def valueInFibre {ctx : Context} {carrier : Type} {f : Family} {r v : Expr}
    (h : Has ctx v (.value f r)) (env : BareEnv ctx carrier) (laws : EnvLaws env)
    (t : carrier) :
    f.Child (cast (domain_interpret f) (evalOperation (Has.originRead h) env t)) :=
  cast (congrArg f.Child (origin_sound h env laws t)) (evalOperation h env t).2

theorem packet_reconstruct {ctx : Context} {carrier : Type} {f : Family} {r v : Expr}
    (h : Has ctx v (.value f r)) (env : BareEnv ctx carrier) (laws : EnvLaws env)
    (t : carrier) :
    (⟨cast (domain_interpret f) (evalOperation (Has.originRead h) env t),
      valueInFibre h env laws t⟩ : Packet f) = evalOperation h env t :=
  Sigma.ext (origin_sound h env laws t).symm (cast_heq _ _)

end Minerva.Affect.DependentCode

/-- info: 'Minerva.Affect.DependentCode.V' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.V

/-- info: 'Minerva.Affect.DependentCode.W' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.W

/-- info: 'Minerva.Affect.DependentCode.Family.Dom' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Family.Dom

/-- info: 'Minerva.Affect.DependentCode.Family.Child' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Family.Child

/-- info: 'Minerva.Affect.DependentCode.Packet' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Packet

/-- info: 'Minerva.Affect.DependentCode.ReadSort.interpret' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.ReadSort.interpret

/-- info: 'Minerva.Affect.DependentCode.Range' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Range

/-- info: 'Minerva.Affect.DependentCode.domain_interpret' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.domain_interpret

/-- info: 'Minerva.Affect.DependentCode.BareEnv' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.BareEnv

/-- info: 'Minerva.Affect.DependentCode.Tri.interpret' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Tri.interpret

/-- info: 'Minerva.Affect.DependentCode.evalOperation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.evalOperation

/-- info: 'Minerva.Affect.DependentCode.EnvLaws' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.EnvLaws

/-- info: 'Minerva.Affect.DependentCode.eval_coherent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.eval_coherent

/-- info: 'Minerva.Affect.DependentCode.equality_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.equality_sound

/-- info: 'Minerva.Affect.DependentCode.origin_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.origin_sound

/-- info: 'Minerva.Affect.DependentCode.pack_origin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.pack_origin

/-- info: 'Minerva.Affect.DependentCode.convert_plan_irrel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.convert_plan_irrel

/-- info: 'Minerva.Affect.DependentCode.valueInFibre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.valueInFibre

/-- info: 'Minerva.Affect.DependentCode.packet_reconstruct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.packet_reconstruct
