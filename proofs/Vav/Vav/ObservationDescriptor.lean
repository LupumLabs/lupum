import Vav.IndexedSubstitution

/-! Finite Boolean observations bind immutable labels before a pure length body. -/

namespace Vav.Observation

open Indexed

/-- The body sees captures and bound labels, with no witness readout operation. -/
inductive Body (arity : Nat) where
  | literal : Nat → Body arity
  | branch : Indexed.Term arity → Body arity → Body arity → Body arity

def Body.eval {arity : Nat} : Body arity → Env arity → Nat
  | .literal length, _ => length
  | .branch condition yes no, values =>
      if Indexed.eval condition values then yes.eval values else no.eval values

def Body.reindex {source target : Nat} (body : Body source)
    (σ : Substitution source target) : Body target :=
  match body with
  | .literal length => .literal length
  | .branch condition yes no =>
      .branch (condition.substitute σ) (yes.reindex σ) (no.reindex σ)

theorem Body.eval_reindex {source target : Nat} (body : Body source)
    (σ : Substitution source target) (values : Env target) :
    (body.reindex σ).eval values = body.eval (σ.inputs values) := by
  induction body with
  | literal => rfl
  | branch condition yes no ihy ihn =>
      simp only [reindex, eval, eval_substitute, ihy, ihn]

theorem Body.reindex_id {arity : Nat} (body : Body arity) :
    body.reindex Indexed.Term.param = body := by
  induction body with
  | literal => rfl
  | branch condition yes no ihy ihn =>
      simp only [reindex, substitute_id, ihy, ihn]

theorem Body.reindex_comp {source middle target : Nat} (body : Body source)
    (σ : Substitution source middle) (τ : Substitution middle target) :
    (body.reindex σ).reindex τ = body.reindex (fun slot => (σ slot).substitute τ) := by
  induction body with
  | literal => rfl
  | branch condition yes no ihy ihn =>
      simp only [reindex, substitute_comp, ihy, ihn]

/-- Each observation sees the stable readout at slot zero and binds its result in the continuation. -/
inductive Descriptor : Nat → Type where
  | pure {arity : Nat} : Body arity → Descriptor arity
  | observe {arity : Nat} : Indexed.Term (arity + 1) → Descriptor (arity + 1) → Descriptor arity

def Descriptor.eval {arity : Nat} : Descriptor arity → Env arity → Bool → Nat
  | .pure body, values, _ => body.eval values
  | .observe condition rest, values, witness =>
      rest.eval (Indexed.eval condition (witness, values), values) witness

def Descriptor.Labels {arity : Nat} : Descriptor arity → Type
  | .pure _ => Unit
  | .observe _ rest => Bool × rest.Labels

instance Descriptor.labelsFintype {arity : Nat} (descriptor : Descriptor arity) :
    Fintype descriptor.Labels :=
  match descriptor with
  | .pure _ => inferInstanceAs (Fintype Unit)
  | .observe _ rest =>
      letI := rest.labelsFintype
      inferInstanceAs (Fintype (Bool × rest.Labels))

def Descriptor.capture {arity : Nat} (descriptor : Descriptor arity)
    (values : Env arity) (witness : Bool) : descriptor.Labels :=
  match descriptor with
  | .pure _ => ()
  | .observe condition rest =>
      let label := Indexed.eval condition (witness, values)
      (label, rest.capture (label, values) witness)

def Descriptor.runBody {arity : Nat} (descriptor : Descriptor arity)
    (values : Env arity) (labels : descriptor.Labels) : Nat :=
  match descriptor with
  | .pure body => body.eval values
  | .observe _ rest => rest.runBody (labels.1, values) labels.2

theorem Descriptor.factorization {arity : Nat} (descriptor : Descriptor arity)
    (values : Env arity) (witness : Bool) :
    descriptor.eval values witness = descriptor.runBody values (descriptor.capture values witness) := by
  induction descriptor with
  | pure => rfl
  | observe condition rest ih => exact ih _

def Descriptor.reindex {source target : Nat} (descriptor : Descriptor source)
    (σ : Substitution source target) : Descriptor target :=
  match descriptor with
  | .pure body => .pure (body.reindex σ)
  | .observe condition rest =>
      .observe (condition.substitute σ.lift) (rest.reindex σ.lift)

theorem Descriptor.labels_reindex {source target : Nat} (descriptor : Descriptor source)
    (σ : Substitution source target) : (descriptor.reindex σ).Labels = descriptor.Labels := by
  induction descriptor generalizing target with
  | pure => rfl
  | observe condition rest ih => exact congrArg (fun labels => Bool × labels) (ih σ.lift)

private theorem cast_labels {L R : Type} (same : L = R) (label : Bool) (labels : L) :
    cast (congrArg (fun tail => Bool × tail) same) (label, labels) = (label, cast same labels) := by
  cases same
  rfl

theorem Descriptor.capture_reindex {source target : Nat} (descriptor : Descriptor source)
    (σ : Substitution source target) (values : Env target) (witness : Bool) :
    cast (descriptor.labels_reindex σ) ((descriptor.reindex σ).capture values witness) =
      descriptor.capture (σ.inputs values) witness := by
  induction descriptor generalizing target with
  | pure => rfl
  | observe condition rest ih =>
      change cast (congrArg (fun labels => Bool × labels) (rest.labels_reindex σ.lift))
        (_, _) = (_, _)
      erw [cast_labels (rest.labels_reindex σ.lift), ih, inputs_lift, eval_substitute, inputs_lift]

theorem Descriptor.runBody_reindex {source target : Nat} (descriptor : Descriptor source)
    (σ : Substitution source target) (values : Env target) (labels : (descriptor.reindex σ).Labels) :
    (descriptor.reindex σ).runBody values labels =
      descriptor.runBody (σ.inputs values) (cast (descriptor.labels_reindex σ) labels) := by
  induction descriptor generalizing target with
  | pure body => exact body.eval_reindex σ values
  | observe condition rest ih =>
      rcases labels with ⟨label, labels⟩
      change (rest.reindex σ.lift).runBody (label, values) labels =
        (Descriptor.observe condition rest).runBody (σ.inputs values)
          (cast (congrArg (fun tail => Bool × tail) (rest.labels_reindex σ.lift)) (label, labels))
      erw [cast_labels (rest.labels_reindex σ.lift)]
      exact (ih σ.lift (label, values) labels).trans (by rw [inputs_lift]; rfl)

theorem Descriptor.eval_reindex {source target : Nat} (descriptor : Descriptor source)
    (σ : Substitution source target) (values : Env target) (witness : Bool) :
    (descriptor.reindex σ).eval values witness =
      descriptor.eval (σ.inputs values) witness := by
  induction descriptor generalizing target with
  | pure body => exact body.eval_reindex σ values
  | observe condition rest ih =>
      simp only [reindex, eval, ih, eval_substitute, inputs_lift]

theorem Descriptor.reindex_id {arity : Nat} (descriptor : Descriptor arity) :
    descriptor.reindex Indexed.Term.param = descriptor := by
  induction descriptor with
  | pure body => exact congrArg Descriptor.pure body.reindex_id
  | observe condition rest ih =>
      simp only [reindex, lift_id, substitute_id, ih]

theorem Descriptor.reindex_comp {source middle target : Nat} (descriptor : Descriptor source)
    (σ : Substitution source middle) (τ : Substitution middle target) :
    (descriptor.reindex σ).reindex τ =
      descriptor.reindex (fun slot => (σ slot).substitute τ) := by
  induction descriptor generalizing middle target with
  | pure body => exact congrArg Descriptor.pure (body.reindex_comp σ τ)
  | observe condition rest ih =>
      simp only [reindex, substitute_comp, lift_comp, ih]

end Vav.Observation

/-- info: 'Vav.Observation.Body.eval_reindex' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Observation.Body.eval_reindex

/-- info: 'Vav.Observation.Body.reindex_id' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Observation.Body.reindex_id

/-- info: 'Vav.Observation.Body.reindex_comp' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Observation.Body.reindex_comp

/-- info: 'Vav.Observation.Descriptor.labelsFintype' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.Descriptor.labelsFintype

/-- info: 'Vav.Observation.Descriptor.factorization' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Observation.Descriptor.factorization

/-- info: 'Vav.Observation.Descriptor.eval_reindex' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Observation.Descriptor.eval_reindex

/-- info: 'Vav.Observation.Descriptor.reindex_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.Descriptor.reindex_id

/-- info: 'Vav.Observation.Descriptor.reindex_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.Descriptor.reindex_comp

/-- info: 'Vav.Observation.Descriptor.labels_reindex' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Observation.Descriptor.labels_reindex

/-- info: 'Vav.Observation.Descriptor.capture_reindex' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Observation.Descriptor.capture_reindex

/-- info: 'Vav.Observation.Descriptor.runBody_reindex' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Observation.Descriptor.runBody_reindex
