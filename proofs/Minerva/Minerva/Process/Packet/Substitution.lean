import Minerva.Process.Packet.Formation

/-!
# Affine substitution and actual packet elimination

Resource substitution checks each replacement against its exact stable-data
code and checks the combined syntactic usage inventory. Stable substitution
transports both the key and the independent nominal name. A packet continuation
receives its actual datum and payload together, moves the payload exactly once,
and can export the local datum only inside another dependent packet. Fault
residuals are explicit values and never install a success binding. No law here
asserts native cancellation, custody, disposal, or execution of arbitrary code.
-/

namespace Minerva.Process.Packet

theorem DataExpr.substitute_comp {Key Name : Type} {n p q : Nat}
    (expr : DataExpr Key Name n) (first : Fin n → DataExpr Key Name p)
    (second : Fin p → DataExpr Key Name q) :
    (expr.substitute first).substitute second =
      expr.substitute (fun i => (first i).substitute second) := by
  induction expr with
  | var i => rfl
  | literal datum => rfl
  | pair left right ihLeft ihRight => simp only [substitute, ihLeft, ihRight]
  | first source ih => simp only [substitute, ih]
  | second source ih => simp only [substitute, ih]
  | choose condition yes no ihCondition ihYes ihNo =>
      simp only [substitute, ihCondition, ihYes, ihNo]

theorem DataExpr.substitute_identity {Key Name : Type} {n : Nat} (expr : DataExpr Key Name n) :
    expr.substitute DataExpr.var = expr := by
  induction expr with
  | var i => rfl
  | literal datum => rfl
  | pair left right ihLeft ihRight => simp only [substitute, ihLeft, ihRight]
  | first source ih => simp only [substitute, ih]
  | second source ih => simp only [substitute, ih]
  | choose condition yes no ihCondition ihYes ihNo =>
      simp only [substitute, ihCondition, ihYes, ihNo]

theorem DataExpr.weaken_substitute_lift {Key Name : Type} {n p : Nat}
    (expr : DataExpr Key Name n) (substitution : Fin n → DataExpr Key Name p) :
    expr.weaken.substitute (lift substitution) = (expr.substitute substitution).weaken := by
  rw [weaken, substitute_comp, weaken, substitute_comp]
  simp only [substitute, lift, Fin.cases_succ, weaken]

theorem DataExpr.weaken_bind {Key Name : Type} {n : Nat}
    (expr witness : DataExpr Key Name n) : expr.weaken.substitute (bind witness) = expr := by
  rw [weaken, substitute_comp]
  simp only [substitute, bind, Fin.cases_succ, substitute_identity]

private theorem lift_comp {Key Name : Type} {n p q : Nat}
    (first : Fin n → DataExpr Key Name p) (second : Fin p → DataExpr Key Name q) :
    (fun i => (DataExpr.lift first i).substitute (DataExpr.lift second)) =
      DataExpr.lift (fun i => (first i).substitute second) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp [DataExpr.lift, DataExpr.substitute]
  · intro j
    simpa [DataExpr.lift] using DataExpr.weaken_substitute_lift (first j) second

theorem ResourceCode.substitute_comp {Key Name : Type} {n p q : Nat}
    (code : ResourceCode Key Name n) (first : Fin n → DataExpr Key Name p)
    (second : Fin p → DataExpr Key Name q) :
    (code.substitute first).substitute second =
      code.substitute (fun i => (first i).substitute second) := by
  induction code generalizing p q with
  | unit => rfl
  | owner key name => simp only [substitute, DataExpr.substitute_comp]
  | tensor left right ihLeft ihRight => simp only [substitute, ihLeft, ihRight]
  | packet type body ih => simp only [substitute, ih, lift_comp]
  | closure body ih => simp only [substitute, ih]
  | choose condition yes no ihYes ihNo =>
      simp only [substitute, DataExpr.substitute_comp, ihYes, ihNo]

theorem ResourceCode.instantiate_substitute {Key Name : Type} {n p : Nat}
    (code : ResourceCode Key Name (n + 1)) (witness : DataExpr Key Name n)
    (substitution : Fin n → DataExpr Key Name p) :
    (code.instantiate witness).substitute substitution =
      (code.substitute (DataExpr.lift substitution)).instantiate (witness.substitute substitution) := by
  rw [instantiate, substitute_comp, instantiate, substitute_comp]
  congr 1
  funext i
  refine Fin.cases ?_ ?_ i
  · simp [DataExpr.bind, DataExpr.lift, DataExpr.substitute]
  · intro j
    simp only [DataExpr.bind, DataExpr.lift, Fin.cases_succ, DataExpr.substitute,
      DataExpr.weaken_bind]

def Value.substitute_resources {Key Name : Type} {n m p : Nat}
    (substitution : Fin m → Value Key Name n p) : Value Key Name n m → Value Key Name n p
  | .var i => substitution i
  | .unit => .unit
  | .tensor left right => .tensor (left.substitute_resources substitution)
      (right.substitute_resources substitution)
  | .packet type body witness payload => .packet type body witness (payload.substitute_resources substitution)
  | .suspend body => .suspend (body.substitute_resources substitution)
  | .force suspension => .force (suspension.substitute_resources substitution)

def Value.substitute_data {Key Name : Type} {n p m : Nat}
    (substitution : Fin n → DataExpr Key Name p) : Value Key Name n m → Value Key Name p m
  | .var i => .var i
  | .unit => .unit
  | .tensor left right => .tensor (left.substitute_data substitution) (right.substitute_data substitution)
  | .packet type body witness payload => .packet type (body.substitute (DataExpr.lift substitution))
      (witness.substitute substitution) (payload.substitute_data substitution)
  | .suspend body => .suspend (body.substitute_data substitution)
  | .force suspension => .force (suspension.substitute_data substitution)

def Substitution.Formed {Key Name : Type} {n m p : Nat} (context : DataContext n)
    (source : ResourceContext Key Name n m) (target : ResourceContext Key Name n p)
    (substitution : Fin m → Value Key Name n p) : Prop :=
  (∀ i, (substitution i).HasType context target (source i)) ∧
    ((Finset.univ : Finset (Fin m)).val.bind (fun i => (substitution i).uses)).Nodup

theorem Value.uses_substitute_resources {Key Name : Type} {n m p : Nat}
    (expr : Value Key Name n m) (substitution : Fin m → Value Key Name n p) :
    (expr.substitute_resources substitution).uses = expr.uses.bind (fun i => (substitution i).uses) := by
  induction expr with
  | var i => simp only [substitute_resources, uses, Multiset.singleton_bind]
  | unit => simp only [substitute_resources, uses, Multiset.zero_bind]
  | tensor left right ihLeft ihRight =>
      simp only [substitute_resources, uses, ihLeft, ihRight, Multiset.add_bind]
  | packet type body witness payload ih => exact ih
  | suspend body ih => exact ih
  | force suspension ih => exact ih

theorem Value.uses_substitute_data {Key Name : Type} {n p m : Nat}
    (expr : Value Key Name n m) (substitution : Fin n → DataExpr Key Name p) :
    (expr.substitute_data substitution).uses = expr.uses := by
  induction expr with
  | var i => rfl
  | unit => rfl
  | tensor left right ihLeft ihRight => simp only [substitute_data, uses, ihLeft, ihRight]
  | packet type body witness payload ih => exact ih
  | suspend body ih => exact ih
  | force suspension ih => exact ih

theorem Value.HasType.substitute_resources {Key Name : Type} {n m p : Nat}
    {context : DataContext n} {source : ResourceContext Key Name n m}
    {target : ResourceContext Key Name n p} {expr : Value Key Name n m}
    {code : ResourceCode Key Name n} {substitution : Fin m → Value Key Name n p}
    (typed : expr.HasType context source code)
    (entries : ∀ i, (substitution i).HasType context target (source i)) :
    (expr.substitute_resources substitution).HasType context target code := by
  induction typed with
  | var i formed => exact entries i
  | unit => exact .unit
  | tensor leftTyped rightTyped ihLeft ihRight => exact .tensor ihLeft ihRight
  | packet datumTyped bodyFormed payloadTyped ih => exact .packet datumTyped bodyFormed ih
  | suspend typed ih => exact .suspend ih
  | force typed ih => exact .force ih

theorem Value.Formed.substitute_resources {Key Name : Type} {n m p : Nat}
    {context : DataContext n} {source : ResourceContext Key Name n m}
    {target : ResourceContext Key Name n p} {expr : Value Key Name n m}
    {code : ResourceCode Key Name n} {substitution : Fin m → Value Key Name n p}
    (formed : expr.Formed context source code)
    (checked : Substitution.Formed context source target substitution) :
    (expr.substitute_resources substitution).Formed context target code := by
  refine ⟨formed.1.substitute_resources checked.1, ?_⟩
  rw [uses_substitute_resources]
  obtain ⟨rest, eq⟩ := Multiset.le_iff_exists_add.mp (uses_le formed.2)
  apply Multiset.nodup_of_le (t := (Finset.univ : Finset (Fin m)).val.bind (fun i => (substitution i).uses))
  · rw [eq, Multiset.add_bind]
    exact Multiset.le_add_right _ _
  · exact checked.2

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

theorem Value.HasType.substitute_data {Key Name : Type} {n p m : Nat}
    {source : DataContext n} {target : DataContext p} {types : ResourceContext Key Name n m}
    {expr : Value Key Name n m} {code : ResourceCode Key Name n}
    {substitution : Fin n → DataExpr Key Name p} (typed : expr.HasType source types code)
    (entries : ∀ i, (substitution i).Formed target (source i)) :
    (expr.substitute_data substitution).HasType target (fun i => (types i).substitute substitution)
      (code.substitute substitution) := by
  induction typed with
  | var i formed => exact .var i (ResourceCode.formed_substitute formed entries)
  | unit => exact .unit
  | tensor leftTyped rightTyped ihLeft ihRight => exact .tensor ihLeft ihRight
  | @packet type body witness payload datumTyped bodyFormed payloadTyped ih =>
      apply HasType.packet
      · rw [DataExpr.Formed, DataExpr.infer_substitute witness source target substitution entries]
        exact datumTyped
      · exact ResourceCode.formed_substitute bodyFormed (typed_lift entries type)
      · simpa only [ResourceCode.instantiate_substitute] using ih
  | suspend typed ih => exact .suspend ih
  | force typed ih => exact .force ih

theorem Value.Formed.substitute_data {Key Name : Type} {n p m : Nat}
    {source : DataContext n} {target : DataContext p} {types : ResourceContext Key Name n m}
    {expr : Value Key Name n m} {code : ResourceCode Key Name n}
    {substitution : Fin n → DataExpr Key Name p} (formed : expr.Formed source types code)
    (entries : ∀ i, (substitution i).Formed target (source i)) :
    (expr.substitute_data substitution).Formed target (fun i => (types i).substitute substitution)
      (code.substitute substitution) :=
  ⟨formed.1.substitute_data entries, by rw [uses_substitute_data]; exact formed.2⟩

theorem Value.evaluate_substitute_resources {Key Name : Type} {n m p : Nat}
    (expr : Value Key Name n m) (substitution : Fin m → Value Key Name n p)
    (env : DataEnvironment Key Name n) (source : ResourceEnvironment Key Name m)
    (target : ResourceEnvironment Key Name p)
    (actual : ∀ i, (substitution i).evaluate env target = some (source i)) :
    (expr.substitute_resources substitution).evaluate env target = expr.evaluate env source := by
  induction expr with
  | var i => exact actual i
  | unit => rfl
  | tensor left right ihLeft ihRight => simp only [substitute_resources, evaluate, ihLeft, ihRight]
  | packet type body witness payload ih => simp only [substitute_resources, evaluate, ih]
  | suspend body ih => simp only [substitute_resources, evaluate, ih]
  | force suspension ih => simp only [substitute_resources, evaluate, ih]

theorem Value.evaluate_substitute_data {Key Name : Type} {n p m : Nat}
    (expr : Value Key Name n m) (substitution : Fin n → DataExpr Key Name p)
    (env : DataEnvironment Key Name p) (resources : ResourceEnvironment Key Name m) :
    (expr.substitute_data substitution).evaluate env resources =
      expr.evaluate (fun i => (substitution i).evaluate env) resources := by
  induction expr with
  | var i => rfl
  | unit => rfl
  | tensor left right ihLeft ihRight => simp only [substitute_data, evaluate, ihLeft, ihRight]
  | packet type body witness payload ih =>
      simp only [substitute_data, evaluate, DataExpr.evaluate_substitute, ih]
  | suspend body ih => simp only [substitute_data, evaluate, ih]
  | force suspension ih => simp only [substitute_data, evaluate, ih]

def ResourceContext.bind {Key Name : Type} {n m : Nat}
    (types : ResourceContext Key Name n m) (body : ResourceCode Key Name (n + 1)) :
    ResourceContext Key Name (n + 1) (m + 1) := Fin.cases body (fun i => (types i).weaken)

def ResourceEnvironment.extend {Key Name : Type} {m : Nat}
    (resources : ResourceEnvironment Key Name m) (payload : ResourceValue Key Name) :
    ResourceEnvironment Key Name (m + 1) := Fin.cases payload resources

theorem ResourceEnvironment.occurrences_extend {Key Name : Type} {m : Nat}
    (resources : ResourceEnvironment Key Name m) (payload : ResourceValue Key Name) :
    (resources.extend payload).occurrences = payload.occurrences + resources.occurrences := by
  unfold occurrences
  rw [Fin.univ_succ]
  simp only [Finset.cons_val, Multiset.cons_bind, Finset.map_val, Multiset.bind_map]
  simp only [extend, Fin.cases_zero, Fin.cases_succ, Function.Embedding.coeFn_mk]

theorem ResourceEnvironment.names_extend {Key Name : Type} {m : Nat}
    (resources : ResourceEnvironment Key Name m) (payload : ResourceValue Key Name) :
    (resources.extend payload).names = payload.names + resources.names := by
  simp only [names, occurrences_extend, Multiset.map_add, ResourceValue.names]

def Continuation.Formed {Key Name : Type} {n m : Nat} (context : DataContext n)
    (types : ResourceContext Key Name n m) (type : DataType)
    (body : ResourceCode Key Name (n + 1)) (continuation : Value Key Name (n + 1) (m + 1))
    (result : ResourceCode Key Name n) : Prop :=
  body.Formed (context.extend type) ∧
    continuation.Formed (context.extend type) (types.bind body) result.weaken ∧
    continuation.uses.count 0 = 1

inductive Outcome (Key Name : Type) where
  | returned (value : ResourceValue Key Name)
  | fault (residual : ResourceValue Key Name)
  | nonreturning
  deriving DecidableEq, Repr

def Outcome.successBinding {Key Name : Type} : Outcome Key Name → Option (Data Key Name × ResourceValue Key Name)
  | .returned (.packet datum payload) => some (datum, payload)
  | .returned _ => none
  | .fault _ => none
  | .nonreturning => none

def Value.bindReturned {Key Name : Type} {n m : Nat}
    (continuation : Value Key Name (n + 1) (m + 1)) (env : DataEnvironment Key Name n)
    (resources : ResourceEnvironment Key Name m) (outcome : Outcome Key Name) :
    Option (ResourceValue Key Name) := do
  let (datum, payload) ← outcome.successBinding
  continuation.evaluate (env.extend datum) (resources.extend payload)

theorem Value.bindReturned_substitution {Key Name : Type} {n m : Nat}
    (continuation : Value Key Name (n + 1) (m + 1)) (env : DataEnvironment Key Name n)
    (resources : ResourceEnvironment Key Name m) (datum : Data Key Name) (payload : ResourceValue Key Name) :
    continuation.bindReturned env resources (.returned (.packet datum payload)) =
      (continuation.substitute_data (DataExpr.bind (.literal datum))).evaluate env (resources.extend payload) := by
  rw [evaluate_substitute_data, DataExpr.evaluate_bind]
  rfl

theorem Context.realizes_packet_binding {Key Name : Type} {n m : Nat}
    {context : DataContext n} {types : ResourceContext Key Name n m}
    {type : DataType} {body : ResourceCode Key Name (n + 1)}
    {env : DataEnvironment Key Name n} {resources : ResourceEnvironment Key Name m}
    {datum : Data Key Name} {payload : ResourceValue Key Name}
    (realizes : Context.Realizes context types env resources)
    (packet : (ResourceCode.packet type body).Matches env (.packet datum payload))
    (apart : (payload.names + resources.names).Nodup) :
    Context.Realizes (context.extend type) (types.bind body) (env.extend datum) (resources.extend payload) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ ?_ i
    · simpa [DataEnvironment.extend, DataContext.extend] using packet.1
    · intro j
      simpa [DataEnvironment.extend, DataContext.extend] using realizes.1 j
  · intro i
    refine Fin.cases ?_ ?_ i
    · simpa [ResourceContext.bind, ResourceEnvironment.extend] using packet.2
    · intro j
      simpa [ResourceContext.bind, ResourceEnvironment.extend] using
        (ResourceCode.matches_weaken (types j) env datum (resources j)).mpr (realizes.2.1 j)
  · rw [ResourceEnvironment.names_extend]
    exact apart

theorem actual_return_substitution {Key Name : Type} {n m : Nat}
    {context : DataContext n} {types : ResourceContext Key Name n m}
    {type : DataType} {body : ResourceCode Key Name (n + 1)}
    {continuation : Value Key Name (n + 1) (m + 1)} {result : ResourceCode Key Name n}
    (formed : Continuation.Formed context types type body continuation result)
    (env : DataEnvironment Key Name n) (resources : ResourceEnvironment Key Name m)
    (realizes : Context.Realizes context types env resources)
    (datum : Data Key Name) (payload : ResourceValue Key Name)
    (actual : (ResourceCode.packet type body).Matches env (.packet datum payload))
    (apart : (payload.names + resources.names).Nodup) :
    ∃ value, continuation.bindReturned env resources (.returned (.packet datum payload)) = some value ∧
      result.Matches env value ∧ value.Unique ∧
      value.occurrences = continuation.uses.bind (fun i => ((resources.extend payload) i).occurrences) := by
  obtain ⟨value, returned, matched, unique, inventory⟩ := formed.2.1.evaluate
    (env.extend datum) (resources.extend payload) (Context.realizes_packet_binding realizes actual apart)
  refine ⟨value, ?_, (ResourceCode.matches_weaken result env datum value).mp matched, unique, inventory⟩
  simpa [Value.bindReturned, Outcome.successBinding] using returned

theorem Continuation.Formed.payload_once {Key Name : Type} {n m : Nat}
    {context : DataContext n} {types : ResourceContext Key Name n m}
    {type : DataType} {body : ResourceCode Key Name (n + 1)}
    {continuation : Value Key Name (n + 1) (m + 1)} {result : ResourceCode Key Name n}
    (formed : Continuation.Formed context types type body continuation result)
    (env : DataEnvironment Key Name n) (resources : ResourceEnvironment Key Name m)
    (datum : Data Key Name) (payload value : ResourceValue Key Name)
    (returned : continuation.bindReturned env resources (.returned (.packet datum payload)) = some value) :
    value.occurrences = payload.occurrences +
      (continuation.uses.erase 0).bind (fun i => ((resources.extend payload) i).occurrences) ∧
      (0 : Fin (m + 1)) ∉ continuation.uses.erase 0 := by
  have present : (0 : Fin (m + 1)) ∈ continuation.uses := by
    apply Multiset.count_pos.mp
    rw [formed.2.2]
    decide
  have actual : continuation.evaluate (env.extend datum) (resources.extend payload) = some value := by
    simpa [Value.bindReturned, Outcome.successBinding] using returned
  constructor
  · rw [Value.evaluate_occurrences continuation (env.extend datum) (resources.extend payload) value actual,
      ← Multiset.cons_erase present, Multiset.cons_bind]
    simp only [ResourceEnvironment.extend, Fin.cases_zero, Multiset.erase_cons_head]
  · apply Multiset.count_eq_zero.mp
    rw [Multiset.count_erase_self, formed.2.2]

theorem Value.bindReturned_fault {Key Name : Type} {n m : Nat}
    (continuation : Value Key Name (n + 1) (m + 1)) (env : DataEnvironment Key Name n)
    (resources : ResourceEnvironment Key Name m) (residual : ResourceValue Key Name) :
    continuation.bindReturned env resources (.fault residual) = none := rfl

theorem Value.bindReturned_nonreturning {Key Name : Type} {n m : Nat}
    (continuation : Value Key Name (n + 1) (m + 1)) (env : DataEnvironment Key Name n)
    (resources : ResourceEnvironment Key Name m) :
    continuation.bindReturned env resources .nonreturning = none := rfl

end Minerva.Process.Packet

/-- info: 'Minerva.Process.Packet.DataExpr.substitute_comp' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.DataExpr.substitute_comp
/-- info: 'Minerva.Process.Packet.DataExpr.substitute_identity' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.DataExpr.substitute_identity
/-- info: 'Minerva.Process.Packet.DataExpr.weaken_substitute_lift' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.DataExpr.weaken_substitute_lift
/-- info: 'Minerva.Process.Packet.DataExpr.weaken_bind' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.DataExpr.weaken_bind
/-- info: 'Minerva.Process.Packet.ResourceCode.substitute_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.ResourceCode.substitute_comp
/-- info: 'Minerva.Process.Packet.ResourceCode.instantiate_substitute' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.ResourceCode.instantiate_substitute
/-- info: 'Minerva.Process.Packet.Value.uses_substitute_resources' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.Value.uses_substitute_resources
/-- info: 'Minerva.Process.Packet.Value.uses_substitute_data' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.Value.uses_substitute_data
/-- info: 'Minerva.Process.Packet.Value.HasType.substitute_resources' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.Value.HasType.substitute_resources
/-- info: 'Minerva.Process.Packet.Value.Formed.substitute_resources' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.Value.Formed.substitute_resources
/-- info: 'Minerva.Process.Packet.Value.HasType.substitute_data' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.Value.HasType.substitute_data
/-- info: 'Minerva.Process.Packet.Value.Formed.substitute_data' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.Value.Formed.substitute_data
/-- info: 'Minerva.Process.Packet.Value.evaluate_substitute_resources' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.Value.evaluate_substitute_resources
/-- info: 'Minerva.Process.Packet.Value.evaluate_substitute_data' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.Value.evaluate_substitute_data
/-- info: 'Minerva.Process.Packet.ResourceEnvironment.occurrences_extend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.ResourceEnvironment.occurrences_extend
/-- info: 'Minerva.Process.Packet.ResourceEnvironment.names_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.ResourceEnvironment.names_extend
/-- info: 'Minerva.Process.Packet.Context.realizes_packet_binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.Context.realizes_packet_binding
/-- info: 'Minerva.Process.Packet.actual_return_substitution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.actual_return_substitution
/-- info: 'Minerva.Process.Packet.Value.bindReturned_fault' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.Value.bindReturned_fault
/-- info: 'Minerva.Process.Packet.Value.bindReturned_nonreturning' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.Value.bindReturned_nonreturning
/-- info: 'Minerva.Process.Packet.Continuation.Formed.payload_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.Continuation.Formed.payload_once
/-- info: 'Minerva.Process.Packet.Value.bindReturned_substitution' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Packet.Value.bindReturned_substitution
