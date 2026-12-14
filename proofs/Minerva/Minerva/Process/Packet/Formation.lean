import Minerva.Process.Packet.Basic
import Mathlib.Data.Fintype.Basic

/-!
# Lexical packet formation

Data positions and resource positions are separate finite contexts. Resource
codes mention only stable data expressions. The source has no owner literal:
every executable owner comes from a resource variable. Formation combines an
ordinary structural typing derivation with the computed multiset of resource
uses. A suspension checks its captured construction; forcing it moves the same
owned value. This is a finite value kernel, not an effect or native evaluator.
-/

namespace Minerva.Process.Packet

abbrev DataContext (n : Nat) := Fin n → DataType
abbrev DataEnvironment (Key Name : Type) (n : Nat) := Fin n → Data Key Name

def DataContext.extend {n : Nat} (context : DataContext n) (type : DataType) :
    DataContext (n + 1) := Fin.cases type context

def DataEnvironment.extend {Key Name : Type} {n : Nat}
    (env : DataEnvironment Key Name n) (datum : Data Key Name) :
    DataEnvironment Key Name (n + 1) := Fin.cases datum env

def DataEnvironment.Realizes {Key Name : Type} {n : Nat}
    (env : DataEnvironment Key Name n) (context : DataContext n) : Prop :=
  ∀ i, (env i).type = context i

inductive DataExpr (Key Name : Type) (n : Nat) where
  | var (position : Fin n)
  | literal (datum : Data Key Name)
  | pair (left right : DataExpr Key Name n)
  | first (pair : DataExpr Key Name n)
  | second (pair : DataExpr Key Name n)
  | choose (condition yes no : DataExpr Key Name n)
  deriving DecidableEq, Repr

def DataExpr.evaluate {Key Name : Type} {n : Nat}
    (env : DataEnvironment Key Name n) : DataExpr Key Name n → Data Key Name
  | .var i => env i
  | .literal datum => datum
  | .pair left right => .pair (left.evaluate env) (right.evaluate env)
  | .first source => match source.evaluate env with
    | .pair left _ => left
    | _ => .unit
  | .second source => match source.evaluate env with
    | .pair _ right => right
    | _ => .unit
  | .choose condition yes no => match condition.evaluate env with
    | .boolean true => yes.evaluate env
    | .boolean false => no.evaluate env
    | _ => .unit

def DataExpr.infer {Key Name : Type} {n : Nat} (context : DataContext n) :
    DataExpr Key Name n → Option DataType
  | .var i => some (context i)
  | .literal datum => some datum.type
  | .pair left right => do
      let a ← left.infer context
      let b ← right.infer context
      pure (.pair a b)
  | .first source => do
      match ← source.infer context with
      | .pair left _ => pure left
      | _ => none
  | .second source => do
      match ← source.infer context with
      | .pair _ right => pure right
      | _ => none
  | .choose condition yes no => do
      let c ← condition.infer context
      let a ← yes.infer context
      let b ← no.infer context
      if c = .boolean ∧ a = b then pure a else none

def DataExpr.Formed {Key Name : Type} {n : Nat} (context : DataContext n)
    (expr : DataExpr Key Name n) (type : DataType) : Prop := expr.infer context = some type

def DataExpr.substitute {Key Name : Type} {n p : Nat}
    (substitution : Fin n → DataExpr Key Name p) :
    DataExpr Key Name n → DataExpr Key Name p
  | .var i => substitution i
  | .literal datum => .literal datum
  | .pair left right => .pair (left.substitute substitution) (right.substitute substitution)
  | .first source => .first (source.substitute substitution)
  | .second source => .second (source.substitute substitution)
  | .choose condition yes no => .choose (condition.substitute substitution)
      (yes.substitute substitution) (no.substitute substitution)

def DataExpr.weaken {Key Name : Type} {n : Nat} (expr : DataExpr Key Name n) :
    DataExpr Key Name (n + 1) := expr.substitute (fun i => .var i.succ)

def DataExpr.lift {Key Name : Type} {n p : Nat}
    (substitution : Fin n → DataExpr Key Name p) :
    Fin (n + 1) → DataExpr Key Name (p + 1) :=
  Fin.cases (.var 0) (fun i => (substitution i).weaken)

def DataExpr.bind {Key Name : Type} {n : Nat} (witness : DataExpr Key Name n) :
    Fin (n + 1) → DataExpr Key Name n := Fin.cases witness DataExpr.var

theorem DataExpr.evaluate_substitute {Key Name : Type} {n p : Nat}
    (expr : DataExpr Key Name n) (substitution : Fin n → DataExpr Key Name p)
    (env : DataEnvironment Key Name p) :
    (expr.substitute substitution).evaluate env =
      expr.evaluate (fun i => (substitution i).evaluate env) := by
  induction expr with
  | var i => rfl
  | literal datum => rfl
  | pair left right ihLeft ihRight => simp only [substitute, evaluate, ihLeft, ihRight]
  | first pair ih => simp only [substitute, evaluate, ih]
  | second pair ih => simp only [substitute, evaluate, ih]
  | choose condition yes no ihCondition ihYes ihNo =>
      simp only [substitute, evaluate, ihCondition, ihYes, ihNo]

theorem DataExpr.evaluate_weaken {Key Name : Type} {n : Nat}
    (expr : DataExpr Key Name n) (env : DataEnvironment Key Name n)
    (datum : Data Key Name) : expr.weaken.evaluate (env.extend datum) = expr.evaluate env := by
  rw [weaken, evaluate_substitute]
  rfl

theorem DataExpr.evaluate_lift {Key Name : Type} {n p : Nat}
    (substitution : Fin n → DataExpr Key Name p) (env : DataEnvironment Key Name p)
    (datum : Data Key Name) :
    (fun i => (lift substitution i).evaluate (env.extend datum)) =
      (DataEnvironment.extend (fun i => (substitution i).evaluate env) datum) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp [lift, evaluate, DataEnvironment.extend]
  · intro j
    simpa [lift, DataEnvironment.extend] using evaluate_weaken (substitution j) env datum

theorem DataExpr.evaluate_bind {Key Name : Type} {n : Nat}
    (witness : DataExpr Key Name n) (env : DataEnvironment Key Name n) :
    (fun i => (bind witness i).evaluate env) = env.extend (witness.evaluate env) := by
  funext i
  refine Fin.cases ?_ ?_ i <;> simp [bind, evaluate, DataEnvironment.extend]

theorem DataExpr.infer_substitute {Key Name : Type} {n p : Nat}
    (expr : DataExpr Key Name n) (source : DataContext n) (target : DataContext p)
    (substitution : Fin n → DataExpr Key Name p)
    (typed : ∀ i, (substitution i).Formed target (source i)) :
    (expr.substitute substitution).infer target = expr.infer source := by
  induction expr with
  | var i => exact typed i
  | literal datum => rfl
  | pair left right ihLeft ihRight => simp only [substitute, infer, ihLeft, ihRight]
  | first source ih => simp only [substitute, infer, ih]
  | second source ih => simp only [substitute, infer, ih]
  | choose condition yes no ihCondition ihYes ihNo =>
      simp only [substitute, infer, ihCondition, ihYes, ihNo]

theorem DataExpr.formed_weaken {Key Name : Type} {n : Nat}
    {expr : DataExpr Key Name n} {context : DataContext n} {type : DataType}
    (formed : expr.Formed context type) (bound : DataType) :
    expr.weaken.Formed (context.extend bound) type := by
  rw [Formed, weaken, infer_substitute expr context (context.extend bound)]
  · exact formed
  · intro i
    simp [Formed, infer, DataContext.extend]

private theorem typed_lift {Key Name : Type} {n p : Nat}
    {source : DataContext n} {target : DataContext p}
    {substitution : Fin n → DataExpr Key Name p}
    (typed : ∀ i, (substitution i).Formed target (source i)) (bound : DataType) :
    ∀ i, (DataExpr.lift substitution i).Formed (target.extend bound) (source.extend bound i) := by
  intro i
  refine Fin.cases ?_ ?_ i
  · simp [DataExpr.lift, DataExpr.Formed, DataExpr.infer, DataContext.extend]
  · intro j
    simpa [DataExpr.lift, DataContext.extend] using DataExpr.formed_weaken (typed j) bound

theorem DataExpr.evaluate_type {Key Name : Type} {n : Nat}
    {expr : DataExpr Key Name n} {context : DataContext n} {type : DataType}
    {env : DataEnvironment Key Name n} (formed : expr.Formed context type)
    (realizes : env.Realizes context) : (expr.evaluate env).type = type := by
  unfold Formed at formed
  induction expr generalizing type with
  | var i =>
      simp only [infer, Option.some.injEq] at formed
      exact (realizes i).trans formed
  | literal datum =>
      simpa only [infer, evaluate, Option.some.injEq] using formed
  | pair left right ihLeft ihRight =>
      cases leftEq : left.infer context with
      | none => simp [infer, leftEq] at formed
      | some a =>
          cases rightEq : right.infer context with
          | none => simp [infer, leftEq, rightEq] at formed
          | some b =>
              simp [infer, leftEq, rightEq] at formed
              subst type
              simp only [evaluate, Data.type, ihLeft leftEq, ihRight rightEq]
  | first source ih =>
      cases eq : source.infer context with
      | none => simp [infer, eq] at formed
      | some code =>
          cases code with
          | pair a b =>
              simp [infer, eq] at formed
              have actual := ih eq
              cases valueEq : source.evaluate env <;>
                simp [valueEq, Data.type] at actual
              simp only [evaluate, valueEq]
              exact actual.1.trans formed
          | unit => simp [infer, eq] at formed
          | boolean => simp [infer, eq] at formed
          | natural => simp [infer, eq] at formed
          | key => simp [infer, eq] at formed
          | rightName => simp [infer, eq] at formed
  | second source ih =>
      cases eq : source.infer context with
      | none => simp [infer, eq] at formed
      | some code =>
          cases code with
          | pair a b =>
              simp [infer, eq] at formed
              have actual := ih eq
              cases valueEq : source.evaluate env <;>
                simp [valueEq, Data.type] at actual
              simp only [evaluate, valueEq]
              exact actual.2.trans formed
          | unit => simp [infer, eq] at formed
          | boolean => simp [infer, eq] at formed
          | natural => simp [infer, eq] at formed
          | key => simp [infer, eq] at formed
          | rightName => simp [infer, eq] at formed
  | choose condition yes no ihCondition ihYes ihNo =>
      cases conditionEq : condition.infer context with
      | none => simp [infer, conditionEq] at formed
      | some c =>
          cases yesEq : yes.infer context with
          | none => simp [infer, conditionEq, yesEq] at formed
          | some a =>
              cases noEq : no.infer context with
              | none => simp [infer, conditionEq, yesEq, noEq] at formed
              | some b =>
                  by_cases same : c = .boolean ∧ a = b
                  · simp [infer, conditionEq, yesEq, noEq, same] at formed
                    have actual : (condition.evaluate env).type = .boolean :=
                      (ihCondition conditionEq).trans same.1
                    cases valueEq : condition.evaluate env <;>
                      simp [valueEq, Data.type] at actual
                    rename_i flag
                    cases flag with
                    | false => simpa [evaluate, valueEq] using (ihNo noEq).trans formed
                    | true => simpa [evaluate, valueEq] using (ihYes yesEq).trans (same.2.trans formed)
                  · simp [infer, conditionEq, yesEq, noEq, same] at formed

inductive ResourceCode (Key Name : Type) : Nat → Type where
  | unit {n : Nat} : ResourceCode Key Name n
  | owner {n : Nat} (key name : DataExpr Key Name n) : ResourceCode Key Name n
  | tensor {n : Nat} (left right : ResourceCode Key Name n) : ResourceCode Key Name n
  | packet {n : Nat} (type : DataType) (body : ResourceCode Key Name (n + 1)) :
      ResourceCode Key Name n
  | closure {n : Nat} (body : ResourceCode Key Name n) : ResourceCode Key Name n
  | choose {n : Nat} (condition : DataExpr Key Name n)
      (yes no : ResourceCode Key Name n) : ResourceCode Key Name n
  deriving DecidableEq, Repr

def ResourceCode.Formed {Key Name : Type} : {n : Nat} →
    ResourceCode Key Name n → DataContext n → Prop
  | _, .unit, _ => True
  | _, .owner key name, context => key.Formed context .key ∧ name.Formed context .rightName
  | _, .tensor left right, context => left.Formed context ∧ right.Formed context
  | _, .packet type body, context => body.Formed (context.extend type)
  | _, .closure body, context => body.Formed context
  | _, .choose condition yes no, context =>
      condition.Formed context .boolean ∧ yes.Formed context ∧ no.Formed context

def ResourceCode.substitute {Key Name : Type} : {n p : Nat} →
    ResourceCode Key Name n → (Fin n → DataExpr Key Name p) → ResourceCode Key Name p
  | _, _, .unit, _ => .unit
  | _, _, .owner key name, substitution =>
      .owner (key.substitute substitution) (name.substitute substitution)
  | _, _, .tensor left right, substitution =>
      .tensor (left.substitute substitution) (right.substitute substitution)
  | _, _, .packet type body, substitution => .packet type (body.substitute (DataExpr.lift substitution))
  | _, _, .closure body, substitution => .closure (body.substitute substitution)
  | _, _, .choose condition yes no, substitution => .choose (condition.substitute substitution)
      (yes.substitute substitution) (no.substitute substitution)

def ResourceCode.weaken {Key Name : Type} {n : Nat} (code : ResourceCode Key Name n) :
    ResourceCode Key Name (n + 1) := code.substitute (fun i => .var i.succ)

def ResourceCode.instantiate {Key Name : Type} {n : Nat} (code : ResourceCode Key Name (n + 1))
    (witness : DataExpr Key Name n) : ResourceCode Key Name n := code.substitute (DataExpr.bind witness)

theorem ResourceCode.formed_substitute {Key Name : Type} {n p : Nat}
    {code : ResourceCode Key Name n} {source : DataContext n} {target : DataContext p}
    {substitution : Fin n → DataExpr Key Name p}
    (formed : code.Formed source)
    (typed : ∀ i, (substitution i).Formed target (source i)) :
    (code.substitute substitution).Formed target := by
  induction code generalizing p with
  | unit => trivial
  | owner key name =>
      constructor
      · rw [DataExpr.Formed, DataExpr.infer_substitute key source target substitution typed]
        exact formed.1
      · rw [DataExpr.Formed, DataExpr.infer_substitute name source target substitution typed]
        exact formed.2
  | tensor left right ihLeft ihRight =>
      exact ⟨ihLeft formed.1 typed, ihRight formed.2 typed⟩
  | packet type body ih => exact ih formed (typed_lift typed type)
  | closure body ih => exact ih formed typed
  | choose condition yes no ihYes ihNo =>
      refine ⟨?_, ihYes formed.2.1 typed, ihNo formed.2.2 typed⟩
      rw [DataExpr.Formed, DataExpr.infer_substitute condition source target substitution typed]
      exact formed.1

theorem ResourceCode.formed_instantiate {Key Name : Type} {n : Nat}
    {code : ResourceCode Key Name (n + 1)} {context : DataContext n} {type : DataType}
    {witness : DataExpr Key Name n} (formed : code.Formed (context.extend type))
    (datum : witness.Formed context type) : (code.instantiate witness).Formed context := by
  apply formed_substitute formed
  intro i
  refine Fin.cases ?_ ?_ i
  · simpa [DataExpr.bind, DataContext.extend] using datum
  · intro j
    simp [DataExpr.bind, DataExpr.Formed, DataExpr.infer, DataContext.extend]

def ResourceCode.Matches {Key Name : Type} : {n : Nat} →
    ResourceCode Key Name n → DataEnvironment Key Name n → ResourceValue Key Name → Prop
  | _, .unit, _, value => value = .unit
  | _, .owner key name, env, .owner atom =>
      key.evaluate env = .key atom.key ∧ name.evaluate env = .rightName atom.name
  | _, .owner _ _, _, _ => False
  | _, .tensor left right, env, .tensor a b => left.Matches env a ∧ right.Matches env b
  | _, .tensor _ _, _, _ => False
  | _, .packet type body, env, .packet datum payload =>
      datum.type = type ∧ body.Matches (env.extend datum) payload
  | _, .packet _ _, _, _ => False
  | _, .closure body, env, .closure captured => body.Matches env captured
  | _, .closure _, _, _ => False
  | _, .choose condition yes no, env, value => match condition.evaluate env with
    | .boolean true => yes.Matches env value
    | .boolean false => no.Matches env value
    | _ => False

theorem ResourceCode.matches_substitute {Key Name : Type} {n p : Nat}
    (code : ResourceCode Key Name n) (substitution : Fin n → DataExpr Key Name p)
    (env : DataEnvironment Key Name p) (value : ResourceValue Key Name) :
    (code.substitute substitution).Matches env value ↔
      code.Matches (fun i => (substitution i).evaluate env) value := by
  induction code generalizing p value with
  | unit => rfl
  | owner key name => cases value <;> simp only [substitute, Matches, DataExpr.evaluate_substitute]
  | tensor left right ihLeft ihRight =>
      cases value <;> simp only [substitute, Matches, ihLeft, ihRight]
  | packet type body ih =>
      cases value with
      | packet datum payload =>
          simp only [substitute, Matches, ih, DataExpr.evaluate_lift]
      | unit => rfl
      | owner atom => rfl
      | tensor a b => rfl
      | closure body => rfl
  | closure body ih => cases value <;> simp only [substitute, Matches, ih]
  | choose condition yes no ihYes ihNo =>
      simp only [substitute, Matches, DataExpr.evaluate_substitute]
      cases condition.evaluate (fun i => (substitution i).evaluate env) with
      | boolean b => cases b <;> simp only [ihYes, ihNo]
      | unit => rfl
      | natural k => rfl
      | key k => rfl
      | rightName name => rfl
      | pair a b => rfl

theorem ResourceCode.matches_instantiate {Key Name : Type} {n : Nat}
    (code : ResourceCode Key Name (n + 1)) (witness : DataExpr Key Name n)
    (env : DataEnvironment Key Name n) (value : ResourceValue Key Name) :
    (code.instantiate witness).Matches env value ↔
      code.Matches (env.extend (witness.evaluate env)) value := by
  rw [instantiate, matches_substitute, DataExpr.evaluate_bind]

theorem ResourceCode.matches_weaken {Key Name : Type} {n : Nat}
    (code : ResourceCode Key Name n) (env : DataEnvironment Key Name n)
    (datum : Data Key Name) (value : ResourceValue Key Name) :
    code.weaken.Matches (env.extend datum) value ↔ code.Matches env value := by
  rw [weaken, matches_substitute]
  simp only [DataExpr.evaluate, DataEnvironment.extend, Fin.cases_succ]

abbrev ResourceContext (Key Name : Type) (n m : Nat) := Fin m → ResourceCode Key Name n
abbrev ResourceEnvironment (Key Name : Type) (m : Nat) := Fin m → ResourceValue Key Name

def ResourceEnvironment.Matches {Key Name : Type} {n m : Nat}
    (resources : ResourceEnvironment Key Name m) (env : DataEnvironment Key Name n)
    (context : ResourceContext Key Name n m) : Prop := ∀ i, (context i).Matches env (resources i)

def ResourceEnvironment.occurrences {Key Name : Type} {m : Nat}
    (resources : ResourceEnvironment Key Name m) : Multiset (Association Key Name) :=
  Finset.univ.val.bind (fun i => (resources i).occurrences)

def ResourceEnvironment.names {Key Name : Type} {m : Nat}
    (resources : ResourceEnvironment Key Name m) : Multiset Name :=
  resources.occurrences.map Association.name

def Context.Realizes {Key Name : Type} {n m : Nat} (context : DataContext n)
    (types : ResourceContext Key Name n m) (env : DataEnvironment Key Name n)
    (resources : ResourceEnvironment Key Name m) : Prop :=
  env.Realizes context ∧ resources.Matches env types ∧ resources.names.Nodup

inductive Value (Key Name : Type) (n m : Nat) where
  | var (position : Fin m)
  | unit
  | tensor (left right : Value Key Name n m)
  | packet (type : DataType) (body : ResourceCode Key Name (n + 1))
      (witness : DataExpr Key Name n) (payload : Value Key Name n m)
  | suspend (body : Value Key Name n m)
  | force (suspension : Value Key Name n m)
  deriving DecidableEq, Repr

def Value.uses {Key Name : Type} {n m : Nat} : Value Key Name n m → Multiset (Fin m)
  | .var i => {i}
  | .unit => 0
  | .tensor left right => left.uses + right.uses
  | .packet _ _ _ payload => payload.uses
  | .suspend body => body.uses
  | .force suspension => suspension.uses

inductive Value.HasType {Key Name : Type} {n m : Nat}
    (context : DataContext n) (types : ResourceContext Key Name n m) :
    Value Key Name n m → ResourceCode Key Name n → Prop where
  | var (i : Fin m) (formed : (types i).Formed context) :
      HasType context types (.var i) (types i)
  | unit : HasType context types .unit .unit
  | tensor {left right : Value Key Name n m} {a b : ResourceCode Key Name n}
      (leftTyped : HasType context types left a) (rightTyped : HasType context types right b) :
      HasType context types (.tensor left right) (.tensor a b)
  | packet {type : DataType} {body : ResourceCode Key Name (n + 1)}
      {witness : DataExpr Key Name n} {payload : Value Key Name n m}
      (datumTyped : witness.Formed context type) (bodyFormed : body.Formed (context.extend type))
      (payloadTyped : HasType context types payload (body.instantiate witness)) :
      HasType context types (.packet type body witness payload) (.packet type body)
  | suspend {body : Value Key Name n m} {code : ResourceCode Key Name n}
      (typed : HasType context types body code) :
      HasType context types (.suspend body) (.closure code)
  | force {suspension : Value Key Name n m} {code : ResourceCode Key Name n}
      (typed : HasType context types suspension (.closure code)) :
      HasType context types (.force suspension) code

def Value.Formed {Key Name : Type} {n m : Nat} (context : DataContext n)
    (types : ResourceContext Key Name n m) (expr : Value Key Name n m)
    (code : ResourceCode Key Name n) : Prop :=
  expr.HasType context types code ∧ expr.uses.Nodup

theorem Value.HasType.code_formed {Key Name : Type} {n m : Nat}
    {context : DataContext n} {types : ResourceContext Key Name n m}
    {expr : Value Key Name n m} {code : ResourceCode Key Name n}
    (typed : expr.HasType context types code) : code.Formed context := by
  induction typed with
  | var i formed => exact formed
  | unit => trivial
  | tensor leftTyped rightTyped ihLeft ihRight => exact ⟨ihLeft, ihRight⟩
  | packet datumTyped bodyFormed payloadTyped ih => exact bodyFormed
  | suspend typed ih => exact ih
  | force typed ih => exact ih

def Value.evaluate {Key Name : Type} {n m : Nat} (env : DataEnvironment Key Name n)
    (resources : ResourceEnvironment Key Name m) : Value Key Name n m → Option (ResourceValue Key Name)
  | .var i => some (resources i)
  | .unit => some .unit
  | .tensor left right => do
      let a ← left.evaluate env resources
      let b ← right.evaluate env resources
      pure (.tensor a b)
  | .packet _ _ witness payload => do
      let value ← payload.evaluate env resources
      pure (.packet (witness.evaluate env) value)
  | .suspend body => do
      let value ← body.evaluate env resources
      pure (.closure value)
  | .force suspension => do
      match ← suspension.evaluate env resources with
      | .closure captured => pure captured
      | _ => none

theorem Value.HasType.evaluate_matches {Key Name : Type} {n m : Nat}
    {context : DataContext n} {types : ResourceContext Key Name n m}
    {expr : Value Key Name n m} {code : ResourceCode Key Name n}
    (typed : expr.HasType context types code) (env : DataEnvironment Key Name n)
    (resources : ResourceEnvironment Key Name m) (data : env.Realizes context)
    (owners : resources.Matches env types) :
    ∃ value, expr.evaluate env resources = some value ∧ code.Matches env value := by
  induction typed with
  | var i formed => exact ⟨resources i, rfl, owners i⟩
  | unit => exact ⟨.unit, rfl, rfl⟩
  | tensor leftTyped rightTyped ihLeft ihRight =>
      obtain ⟨a, leftEq, leftMatches⟩ := ihLeft
      obtain ⟨b, rightEq, rightMatches⟩ := ihRight
      exact ⟨.tensor a b, by simp [evaluate, leftEq, rightEq], leftMatches, rightMatches⟩
  | @packet type body witness payload datumTyped bodyFormed payloadTyped ih =>
      obtain ⟨value, eq, matched⟩ := ih
      refine ⟨.packet (witness.evaluate env) value, by simp [evaluate, eq], ?_, ?_⟩
      · exact DataExpr.evaluate_type datumTyped data
      · exact (ResourceCode.matches_instantiate body witness env value).mp matched
  | suspend typed ih =>
      obtain ⟨value, eq, matched⟩ := ih
      exact ⟨.closure value, by simp [evaluate, eq], matched⟩
  | force typed ih =>
      obtain ⟨value, eq, matched⟩ := ih
      cases value with
      | closure captured => exact ⟨captured, by simp [evaluate, eq], matched⟩
      | unit => cases matched
      | owner atom => cases matched
      | tensor a b => cases matched
      | packet datum payload => cases matched

theorem Value.evaluate_occurrences {Key Name : Type} {n m : Nat}
    (expr : Value Key Name n m) (env : DataEnvironment Key Name n)
    (resources : ResourceEnvironment Key Name m) (value : ResourceValue Key Name)
    (returned : expr.evaluate env resources = some value) :
    value.occurrences = expr.uses.bind (fun i => (resources i).occurrences) := by
  induction expr generalizing value with
  | var i => cases returned; simp only [uses, Multiset.singleton_bind]
  | unit => cases returned; simp only [ResourceValue.occurrences, uses, Multiset.zero_bind]
  | tensor left right ihLeft ihRight =>
      cases leftEq : left.evaluate env resources with
      | none => simp [evaluate, leftEq] at returned
      | some a =>
          cases rightEq : right.evaluate env resources with
          | none => simp [evaluate, leftEq, rightEq] at returned
          | some b =>
              simp [evaluate, leftEq, rightEq] at returned
              subst value
              simp only [ResourceValue.occurrences, uses, Multiset.add_bind,
                ihLeft a leftEq, ihRight b rightEq]
  | packet type body witness payload ih =>
      cases eq : payload.evaluate env resources with
      | none => simp [evaluate, eq] at returned
      | some a =>
          simp [evaluate, eq] at returned
          subst value
          exact ih a eq
  | suspend body ih =>
      cases eq : body.evaluate env resources with
      | none => simp [evaluate, eq] at returned
      | some a =>
          simp [evaluate, eq] at returned
          subst value
          exact ih a eq
  | force suspension ih =>
      cases eq : suspension.evaluate env resources with
      | none => simp [evaluate, eq] at returned
      | some a =>
          cases a with
          | closure captured =>
              simp [evaluate, eq] at returned
              subst value
              exact ih (.closure captured) eq
          | unit => simp [evaluate, eq] at returned
          | owner atom => simp [evaluate, eq] at returned
          | tensor a b => simp [evaluate, eq] at returned
          | packet datum payload => simp [evaluate, eq] at returned

theorem Value.uses_le {Key Name : Type} {n m : Nat} {expr : Value Key Name n m}
    (affine : expr.uses.Nodup) : expr.uses ≤ (Finset.univ : Finset (Fin m)).val := by
  apply (Multiset.le_iff_subset affine).mpr
  intro i _
  simp

private theorem bind_le {A B : Type} {s t : Multiset A} (f : A → Multiset B) (le : s ≤ t) :
    s.bind f ≤ t.bind f := by
  obtain ⟨rest, eq⟩ := Multiset.le_iff_exists_add.mp le
  rw [eq, Multiset.add_bind]
  exact Multiset.le_add_right _ _

theorem Value.evaluate_unique {Key Name : Type} {n m : Nat}
    {expr : Value Key Name n m} {env : DataEnvironment Key Name n}
    {resources : ResourceEnvironment Key Name m} {value : ResourceValue Key Name}
    (affine : expr.uses.Nodup) (distinct : resources.names.Nodup)
    (returned : expr.evaluate env resources = some value) : value.Unique := by
  unfold ResourceValue.Unique ResourceValue.names
  rw [evaluate_occurrences expr env resources value returned]
  apply Multiset.nodup_of_le
    (Multiset.map_le_map (bind_le (fun i => (resources i).occurrences) (uses_le affine)))
  exact distinct

theorem Value.Formed.evaluate {Key Name : Type} {n m : Nat}
    {context : DataContext n} {types : ResourceContext Key Name n m}
    {expr : Value Key Name n m} {code : ResourceCode Key Name n}
    (formed : expr.Formed context types code) (env : DataEnvironment Key Name n)
    (resources : ResourceEnvironment Key Name m) (realizes : Context.Realizes context types env resources) :
    ∃ value, expr.evaluate env resources = some value ∧ code.Matches env value ∧
      value.Unique ∧ value.occurrences = expr.uses.bind (fun i => (resources i).occurrences) := by
  obtain ⟨value, returned, matched⟩ := formed.1.evaluate_matches env resources realizes.1 realizes.2.1
  exact ⟨value, returned, matched, evaluate_unique formed.2 realizes.2.2 returned,
    evaluate_occurrences expr env resources value returned⟩

theorem Value.empty_occurrences {Key Name : Type} {n : Nat}
    (expr : Value Key Name n 0) (env : DataEnvironment Key Name n)
    (value : ResourceValue Key Name) (returned : expr.evaluate env Fin.elim0 = some value) :
    value.occurrences = 0 := by
  rw [evaluate_occurrences expr env Fin.elim0 value returned]
  have empty : expr.uses = 0 := by
    apply Multiset.eq_zero_iff_forall_notMem.mpr
    intro i
    exact Fin.elim0 i
  rw [empty, Multiset.zero_bind]

end Minerva.Process.Packet

/-- info: 'Minerva.Process.Packet.DataExpr.evaluate_substitute' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.DataExpr.evaluate_substitute
/-- info: 'Minerva.Process.Packet.DataExpr.evaluate_weaken' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.DataExpr.evaluate_weaken
/-- info: 'Minerva.Process.Packet.DataExpr.evaluate_lift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.DataExpr.evaluate_lift
/-- info: 'Minerva.Process.Packet.DataExpr.evaluate_bind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.DataExpr.evaluate_bind
/-- info: 'Minerva.Process.Packet.ResourceCode.matches_substitute' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.ResourceCode.matches_substitute
/-- info: 'Minerva.Process.Packet.ResourceCode.matches_instantiate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.ResourceCode.matches_instantiate
/-- info: 'Minerva.Process.Packet.ResourceCode.matches_weaken' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.ResourceCode.matches_weaken
/-- info: 'Minerva.Process.Packet.Value.evaluate_occurrences' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.Value.evaluate_occurrences
/-- info: 'Minerva.Process.Packet.DataExpr.infer_substitute' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.DataExpr.infer_substitute
/-- info: 'Minerva.Process.Packet.DataExpr.formed_weaken' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.DataExpr.formed_weaken
/-- info: 'Minerva.Process.Packet.DataExpr.evaluate_type' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.DataExpr.evaluate_type
/-- info: 'Minerva.Process.Packet.ResourceCode.formed_substitute' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.ResourceCode.formed_substitute
/-- info: 'Minerva.Process.Packet.ResourceCode.formed_instantiate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.ResourceCode.formed_instantiate
/-- info: 'Minerva.Process.Packet.Value.HasType.code_formed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.Value.HasType.code_formed
/-- info: 'Minerva.Process.Packet.Value.HasType.evaluate_matches' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.Value.HasType.evaluate_matches
/-- info: 'Minerva.Process.Packet.Value.uses_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.Value.uses_le
/-- info: 'Minerva.Process.Packet.Value.evaluate_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.Value.evaluate_unique
/-- info: 'Minerva.Process.Packet.Value.Formed.evaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.Value.Formed.evaluate
/-- info: 'Minerva.Process.Packet.Value.empty_occurrences' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.Value.empty_occurrences
