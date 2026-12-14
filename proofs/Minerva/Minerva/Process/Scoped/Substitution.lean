import Minerva.Process.Scoped.Basic

/-!
# Capture-avoiding index substitution

Substitution changes variable coordinates and pulls the source environment back
along the same map. The maps may identify variables; resolved names still agree.
The resulting closed reductions are strongly bisimilar, with equal allocation
histories. This does not preserve behavior under arbitrary origin identification,
prove open contextual equivalence, or establish source-to-Rust correspondence.
-/

namespace Minerva.Process.Scoped

/-- Keep the new binder distinct while substituting outer variables. -/
def liftSubstitution {n m : ℕ} (sub : Fin n → Fin m) : Fin (n + 1) → Fin (m + 1) :=
  Fin.cases 0 (fun i => (sub i).succ)

def Process.substitute {n m : ℕ} (sub : Fin n → Fin m) : Process n → Process m
  | .zero => .zero
  | .parallel p q => .parallel (p.substitute sub) (q.substitute sub)
  | .restrict origin p => .restrict origin (p.substitute (liftSubstitution sub))
  | .silent id p => .silent id (p.substitute sub)
  | .output id subject payload p => .output id (sub subject) (sub payload) (p.substitute sub)
  | .input id subject p => .input id (sub subject) (p.substitute (liftSubstitution sub))

private theorem lift_identity {n : ℕ} : liftSubstitution (id : Fin n → Fin n) = id := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

private theorem lift_composition {n m k : ℕ} (first : Fin n → Fin m) (second : Fin m → Fin k) :
    liftSubstitution (second ∘ first) = liftSubstitution second ∘ liftSubstitution first := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem Process.substitute_identity {n : ℕ} (p : Process n) : p.substitute id = p := by
  induction p <;> simp_all [substitute, lift_identity]

theorem Process.substitute_composition {n m k : ℕ} (p : Process n)
    (first : Fin n → Fin m) (second : Fin m → Fin k) :
    (p.substitute first).substitute second = p.substitute (second ∘ first) := by
  induction p generalizing m k <;> simp_all [substitute, lift_composition]

theorem Process.substitute_prefixes {n m : ℕ} (p : Process n) (sub : Fin n → Fin m) :
    (p.substitute sub).prefixes = p.prefixes := by
  induction p generalizing m <;> simp_all [substitute, prefixes]

theorem Process.substitute_origins {n m : ℕ} (p : Process n) (sub : Fin n → Fin m) :
    (p.substitute sub).origins = p.origins := by
  induction p generalizing m <;> simp_all [substitute, origins]

theorem environment_substitution_extend {n m : ℕ} (env : Environment m)
    (sub : Fin n → Fin m) (value : Origin) :
    env.extend value ∘ liftSubstitution sub = Environment.extend (env ∘ sub) value := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

/-- Resolved names agree at every prefix and after every possible input. -/
inductive Process.Corresponds : {n m : ℕ} → Process n → Environment n →
    Process m → Environment m → Prop
  | zero {n m : ℕ} (left : Environment n) (right : Environment m) : Corresponds .zero left .zero right
  | parallel {n m : ℕ} {p p' : Process n} {q q' : Process m}
      {left : Environment n} {right : Environment m}
      (first : Corresponds p left q right) (second : Corresponds p' left q' right) :
      Corresponds (.parallel p p') left (.parallel q q') right
  | restrict {n m : ℕ} {left : Environment n} {right : Environment m}
      {p : Process (n + 1)} {q : Process (m + 1)} {origin : Origin}
      (body : Corresponds p (left.extend origin) q (right.extend origin)) :
      Corresponds (.restrict origin p) left (.restrict origin q) right
  | silent {n m : ℕ} {left : Environment n} {right : Environment m}
      {p : Process n} {q : Process m} (id : SilentId) (body : Corresponds p left q right) :
      Corresponds (.silent id p) left (.silent id q) right
  | output {n m : ℕ} {left : Environment n} {right : Environment m}
      {p : Process n} {q : Process m} {a x : Fin n} {b y : Fin m}
      (id : OutputId) (subject : left a = right b) (payload : left x = right y)
      (body : Corresponds p left q right) :
      Corresponds (.output id a x p) left (.output id b y q) right
  | input {n m : ℕ} {left : Environment n} {right : Environment m}
      {p : Process (n + 1)} {q : Process (m + 1)} {a : Fin n} {b : Fin m}
      (id : InputId) (subject : left a = right b)
      (body : ∀ value, Corresponds p (left.extend value) q (right.extend value)) :
      Corresponds (.input id a p) left (.input id b q) right

theorem Process.substitute_corresponds {n m : ℕ} (p : Process n)
    (sub : Fin n → Fin m) (env : Environment m) :
    Corresponds p (env ∘ sub) (p.substitute sub) env := by
  induction p generalizing m with
  | zero => exact .zero _ _
  | parallel p q hp hq => exact .parallel (hp sub env) (hq sub env)
  | restrict origin p hp =>
    apply Corresponds.restrict
    simpa only [environment_substitution_extend] using hp (liftSubstitution sub) (env.extend origin)
  | silent id p hp => exact .silent id (hp sub env)
  | output id subject payload p hp => exact .output id rfl rfl (hp sub env)
  | input id subject p hp =>
    refine Corresponds.input id ?_ ?_
    · rfl
    · intro value
      simpa only [environment_substitution_extend] using hp (liftSubstitution sub) (env.extend value)

theorem Process.Corresponds.symm {n m : ℕ} {p : Process n} {q : Process m}
    {left : Environment n} {right : Environment m} (related : Corresponds p left q right) :
    Corresponds q right p left := by
  induction related with
  | zero => exact .zero _ _
  | parallel _ _ ih ih' => exact .parallel ih ih'
  | restrict _ ih => exact .restrict ih
  | silent id _ ih => exact .silent id ih
  | output id subject payload _ ih => exact .output id subject.symm payload.symm ih
  | input id subject _ ih => exact .input id subject.symm ih

inductive Closure.Corresponds : Closure → Closure → Prop
  | silent {n m : ℕ} {left : Environment n} {right : Environment m}
      {p : Process n} {q : Process m} (id : SilentId) (body : Process.Corresponds p left q right) :
      Corresponds (.silent id p left) (.silent id q right)
  | output {n m : ℕ} {left : Environment n} {right : Environment m}
      {p : Process n} {q : Process m} {a x : Fin n} {b y : Fin m}
      (id : OutputId) (subject : left a = right b) (payload : left x = right y)
      (body : Process.Corresponds p left q right) :
      Corresponds (.output id a x p left) (.output id b y q right)
  | input {n m : ℕ} {left : Environment n} {right : Environment m}
      {p : Process (n + 1)} {q : Process (m + 1)} {a : Fin n} {b : Fin m}
      (id : InputId) (subject : left a = right b)
      (body : ∀ value, Process.Corresponds p (left.extend value) q (right.extend value)) :
      Corresponds (.input id a p left) (.input id b q right)

def State.Corresponds (left right : State) : Prop :=
  Multiset.Rel Closure.Corresponds left.active right.active ∧ left.allocated = right.allocated

theorem Closure.Corresponds.symm {left right : Closure} (related : Corresponds left right) :
    Corresponds right left := by
  cases related with
  | silent id body => exact .silent id body.symm
  | output id subject payload body => exact .output id subject.symm payload.symm body.symm
  | input id subject body => exact .input id subject.symm (fun value => (body value).symm)

private theorem State.Corresponds.pending {left right : Closure} (related : Closure.Corresponds left right) :
    Corresponds (pending left) (pending right) := by
  exact ⟨Multiset.Rel.cons related (.zero), rfl⟩

private theorem State.Corresponds.merge {p q p' q' : State}
    (first : Corresponds p q) (second : Corresponds p' q') :
    Corresponds (p.merge p') (q.merge q') := by
  exact ⟨first.1.add second.1, congrArg₂ (· + ·) first.2 second.2⟩

theorem expose_corresponds {n m : ℕ} {p : Process n} {q : Process m}
    {left : Environment n} {right : Environment m} (related : Process.Corresponds p left q right) :
    State.Corresponds (expose p left) (expose q right) := by
  induction related with
  | zero => exact ⟨.zero, rfl⟩
  | parallel _ _ ih ih' => exact ih.merge ih'
  | restrict _ ih => exact ⟨ih.1, congrArg (Multiset.cons _) ih.2⟩
  | silent id body => exact State.Corresponds.pending (.silent id body)
  | output id subject payload body => exact State.Corresponds.pending (.output id subject payload body)
  | input id subject body => exact State.Corresponds.pending (.input id subject body)

theorem State.Corresponds.symm {left right : State} (related : Corresponds left right) :
    Corresponds right left := by
  refine ⟨?_, related.2.symm⟩
  have flipped : Multiset.Rel (flip Closure.Corresponds) right.active left.active :=
    Multiset.rel_flip.mpr related.1
  exact flipped.mono (fun _ _ _ _ h => h.symm)

private theorem State.Corresponds.take {head : Closure} {frame target : State}
    (related : Corresponds ((State.pending head).merge frame) target) :
    ∃ head' frame', Closure.Corresponds head head' ∧ Corresponds frame frame' ∧
      target = (State.pending head').merge frame' := by
  have active : Multiset.Rel Closure.Corresponds (head ::ₘ frame.active) target.active := by
    simpa [State.merge, State.pending] using related.1
  obtain ⟨head', tail, first, rest, equation⟩ := Multiset.rel_cons_left.mp active
  refine ⟨head', ⟨tail, target.allocated⟩, first, ⟨rest, ?_⟩, ?_⟩
  · simpa [State.merge, State.pending] using related.2
  · cases target
    simp_all [State.merge, State.pending]

theorem State.Corresponds.step {before target after : State} {action : Action}
    (related : Corresponds before target) (step : Step before action after) :
    ∃ after', Step target action after' ∧ Corresponds after after' := by
  cases step with
  | silent id body env frame =>
    obtain ⟨head, rest, headRelated, frameRelated, rfl⟩ := related.take
    cases headRelated with
    | silent id bodyRelated =>
      exact ⟨_, Step.silent _ _ _ rest, (expose_corresponds bodyRelated).merge frameRelated⟩
  | communicate output input subject payload receiver left right sender recipient frame compatible =>
    have regrouped : Corresponds
        ((State.pending (Closure.output output subject payload left sender)).merge
          ((State.pending (Closure.input input receiver right recipient)).merge frame)) target := by
      simpa only [State.merge_assoc] using related
    obtain ⟨out, remaining, outRelated, remainingRelated, rfl⟩ := regrouped.take
    obtain ⟨inp, rest, inRelated, frameRelated, rfl⟩ := remainingRelated.take
    cases outRelated with
    | output output subjectRelated payloadRelated leftRelated =>
      rename_i targetSize targetSender targetLeft targetSubject targetPayload
      cases inRelated with
      | input input receiverRelated rightRelated =>
        rename_i targetReceiverSize targetRecipient targetRight targetReceiver
        have matched := subjectRelated.symm.trans (compatible.trans receiverRelated)
        refine ⟨((expose targetLeft targetSender).merge
          (expose targetRight (targetRecipient.extend (targetSender targetPayload)))).merge rest, ?_, ?_⟩
        · simpa only [State.merge_assoc] using
            Step.communicate output input targetSubject targetPayload targetReceiver
              targetLeft targetRight targetSender targetRecipient rest matched
        · refine ((expose_corresponds leftRelated).merge ?_).merge frameRelated
          apply expose_corresponds
          simpa only [payloadRelated] using rightRelated (sender payload)

theorem substitution_bisimulation :
    MinervaOrder.Spine.Bisimulation system system State.Corresponds := by
  constructor
  · intro p q related action p' step
    exact related.step step
  · intro q p related action q' step
    obtain ⟨p', step', related'⟩ := related.symm.step step
    exact ⟨p', step', related'.symm⟩

theorem expose_substitution_bisimilar {n m : ℕ} (p : Process n)
    (sub : Fin n → Fin m) (env : Environment m) :
    MinervaOrder.Spine.Bisimilar system system
      (expose p (env ∘ sub)) (expose (p.substitute sub) env) :=
  ⟨State.Corresponds, substitution_bisimulation, expose_corresponds (p.substitute_corresponds sub env)⟩

/-- Discharge an input binder using a channel already represented in the target environment. -/
def Process.instantiate {n : ℕ} (body : Process (n + 1)) (payload : Fin n) : Process n :=
  body.substitute (Fin.cases payload id)

theorem instantiate_bisimilar {n : ℕ} (body : Process (n + 1)) (payload : Fin n)
    (env : Environment n) :
    MinervaOrder.Spine.Bisimilar system system
      (expose body (env.extend (env payload))) (expose (body.instantiate payload) env) := by
  have environment : env ∘ Fin.cases payload id = env.extend (env payload) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  simpa only [Process.instantiate, environment] using
    expose_substitution_bisimilar body (Fin.cases payload id) env

theorem State.Corresponds.path {before target after : State} {word : List Action}
    (related : Corresponds before target) (path : system.Path word before after) :
    ∃ after', system.Path word target after' ∧ Corresponds after after' :=
  substitution_bisimulation.1.path related path

end Minerva.Process.Scoped

/--
info: 'Minerva.Process.Scoped.Process.substitute_identity' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Process.substitute_identity
/--
info: 'Minerva.Process.Scoped.Process.substitute_composition' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Process.substitute_composition
/--
info: 'Minerva.Process.Scoped.Process.substitute_prefixes' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Process.substitute_prefixes
/--
info: 'Minerva.Process.Scoped.Process.substitute_origins' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Process.substitute_origins
/--
info: 'Minerva.Process.Scoped.environment_substitution_extend' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Process.Scoped.environment_substitution_extend
/--
info: 'Minerva.Process.Scoped.Process.substitute_corresponds' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Process.substitute_corresponds
/--
info: 'Minerva.Process.Scoped.Process.Corresponds.symm' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Process.Corresponds.symm
/--
info: 'Minerva.Process.Scoped.expose_corresponds' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Process.Scoped.expose_corresponds
/--
info: 'Minerva.Process.Scoped.State.Corresponds.step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Process.Scoped.State.Corresponds.step
/--
info: 'Minerva.Process.Scoped.substitution_bisimulation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Process.Scoped.substitution_bisimulation
/--
info: 'Minerva.Process.Scoped.expose_substitution_bisimilar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Process.Scoped.expose_substitution_bisimilar
/--
info: 'Minerva.Process.Scoped.instantiate_bisimilar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Process.Scoped.instantiate_bisimilar
/--
info: 'Minerva.Process.Scoped.State.Corresponds.path' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Process.Scoped.State.Corresponds.path

/-- info: 'Minerva.Process.Scoped.Closure.Corresponds.symm' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Closure.Corresponds.symm

/-- info: 'Minerva.Process.Scoped.State.Corresponds.symm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.State.Corresponds.symm
