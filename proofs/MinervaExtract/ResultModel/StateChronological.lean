import ResultModel.StateRetained

/-! Retained sequencing with dependent refusal histories on the pinned result carriers. -/

namespace MinervaExtract.ResultModel.State.Chronological

open Aeneas Aeneas.Std Result

/-- Relabel values and refusals without changing returned state or outer failure. -/
def map {A B E F S : Type} (value : A → B) (error : E → F) :
    Computation A E S → Computation B F S
  | .ok (.Ok a, s) => ok (.Ok (value a), s)
  | .ok (.Err e, s) => ok (.Err (error e), s)
  | .fail e => fail e
  | .div => div

theorem map_comp {A B C E F G S : Type} (f : A → B) (g : B → C) (e : E → F) (d : F → G)
    (r : Computation A E S) : map g d (map f e r) = map (fun a => g (f a)) (fun x => d (e x)) r := by
  cases r with
  | fail | div => rfl
  | ok pair => rcases pair with ⟨r, s⟩; cases r <;> rfl

/-- Move a retained tail refusal into the refusal channel, preserving its witness. -/
def classify {A E S : Type} {B F : A → Type} :
    Computation (Σ a, core.result.Result (B a) (F a)) E S →
      Computation (Sigma B) (E ⊕ Sigma F) S
  | .ok (.Ok ⟨a, .Ok b⟩, s) => ok (.Ok ⟨a, b⟩, s)
  | .ok (.Ok ⟨a, .Err e⟩, s) => ok (.Err (.inr ⟨a, e⟩), s)
  | .ok (.Err e, s) => ok (.Err (.inl e), s)
  | .fail e => fail e
  | .div => div

def unclassify {A E S : Type} {B F : A → Type} :
    Computation (Sigma B) (E ⊕ Sigma F) S →
      Computation (Σ a, core.result.Result (B a) (F a)) E S
  | .ok (.Ok ⟨a, b⟩, s) => ok (.Ok ⟨a, .Ok b⟩, s)
  | .ok (.Err (.inr ⟨a, e⟩), s) => ok (.Ok ⟨a, .Err e⟩, s)
  | .ok (.Err (.inl e), s) => ok (.Err e, s)
  | .fail e => fail e
  | .div => div

theorem unclassify_classify {A E S : Type} {B F : A → Type}
    (r : Computation (Σ a, core.result.Result (B a) (F a)) E S) :
    unclassify (classify r) = r := by
  cases r with
  | fail _ => rfl
  | div => rfl
  | ok pair =>
    rcases pair with ⟨result, s⟩
    cases result with
    | Err _ => rfl
    | Ok pair => rcases pair with ⟨a, result⟩; cases result <;> rfl

theorem classify_unclassify {A E S : Type} {B F : A → Type}
    (r : Computation (Sigma B) (E ⊕ Sigma F) S) : classify (unclassify r) = r := by
  cases r with
  | fail _ => rfl
  | div => rfl
  | ok pair =>
    rcases pair with ⟨result, s⟩
    cases result with
    | Ok pair => cases pair; rfl
    | Err error => cases error with
      | inl _ => rfl
      | inr pair => cases pair; rfl

/-- Only success invokes the tail; its refusal retains the actual successful prefix. -/
def keep {A E S : Type} {B F : A → Type} (r : Computation A E S)
    (k : ∀ a, S → Computation (B a) (F a) S) :
    Computation (Sigma B) (E ⊕ Sigma F) S :=
  match r with
  | .ok (.Ok a, s) => map (Sigma.mk a) (fun e => .inr ⟨a, e⟩) (k a s)
  | .ok (.Err e, s) => ok (.Err (.inl e), s)
  | .fail e => fail e
  | .div => div

theorem keep_eq_classify_retain {A E F S : Type} {B : A → Type}
    (r : Computation A E S) (k : ∀ a, S → Computation (B a) F S) :
    keep r k = classify (retain r k) := by
  cases r with
  | fail _ => rfl
  | div => rfl
  | ok pair =>
    rcases pair with ⟨result, s⟩
    cases result with
    | Err _ => rfl
    | Ok a =>
      rw [retain_return]
      simp only [keep]
      cases k a s with
      | fail _ => rfl
      | div => rfl
      | ok pair => rcases pair with ⟨result, after⟩; cases result <;> rfl

theorem unclassify_keep {A E F S : Type} {B : A → Type}
    (r : Computation A E S) (k : ∀ a, S → Computation (B a) F S) :
    unclassify (keep r k) = retain r k := by
  rw [keep_eq_classify_retain, unclassify_classify]

def associateValue {A : Type} {B : A → Type} {D : Sigma B → Type} :
    (Σ p, D p) → (Σ a, Σ b, D ⟨a, b⟩)
  | ⟨⟨a, b⟩, d⟩ => ⟨a, b, d⟩

/-- Refusal sites follow execution order, independent of sequence parentheses. -/
def associateError {A E : Type} {B F : A → Type} {G : Sigma B → Type} :
    ((E ⊕ Sigma F) ⊕ Sigma G) → (E ⊕ (Σ a, F a ⊕ (Σ b, G ⟨a, b⟩)))
  | .inl (.inl e) => .inl e
  | .inl (.inr ⟨a, e⟩) => .inr ⟨a, .inl e⟩
  | .inr ⟨⟨a, b⟩, e⟩ => .inr ⟨a, .inr ⟨b, e⟩⟩

theorem keep_assoc {A E S : Type} {B F : A → Type} {D G : Sigma B → Type}
    (r : Computation A E S) (k : ∀ a, S → Computation (B a) (F a) S)
    (l : ∀ p, S → Computation (D p) (G p) S) :
    map associateValue associateError (keep (keep r k) l) =
      keep r (fun a s => keep (k a s) (fun b => l ⟨a, b⟩)) := by
  cases r with
  | fail _ => rfl
  | div => rfl
  | ok pair =>
    rcases pair with ⟨result, s⟩
    cases result with
    | Err _ => rfl
    | Ok a =>
      cases call : k a s with
      | fail _ => simp [keep, call, map]
      | div => simp [keep, call, map]
      | ok pair =>
        rcases pair with ⟨result, middle⟩
        cases result with
        | Err _ => simp [keep, call, map, associateError]
        | Ok b =>
          cases last : l ⟨a, b⟩ middle with
          | fail _ => simp [keep, call, last, map]
          | div => simp [keep, call, last, map]
          | ok pair =>
            rcases pair with ⟨result, after⟩
            cases result <;> simp [keep, call, last, map, associateValue, associateError]

theorem keep_reindex {A I E S : Type} {B F : A → Type}
    (σ : I → A) (r : Computation I E S)
    (k : ∀ a, S → Computation (B a) (F a) S) :
    keep (mapValue σ r) k =
      map (fun p => ⟨σ p.1, p.2⟩)
        (Sum.map id (fun p => ⟨σ p.1, p.2⟩))
        (keep r (fun i => k (σ i))) := by
  cases r with
  | fail _ => rfl
  | div => rfl
  | ok pair =>
    rcases pair with ⟨result, s⟩
    cases result with
    | Err _ => rfl
    | Ok i =>
      change map _ _ (k (σ i) s) = map _ _ (map _ _ (k (σ i) s))
      cases k (σ i) s with
      | fail _ => rfl
      | div => rfl
      | ok pair => rcases pair with ⟨result, after⟩; cases result <;> rfl

def unassociateValue {A : Type} {B : A → Type} {D : Sigma B → Type} :
    (Σ a, Σ b, D ⟨a, b⟩) → (Σ p, D p)
  | ⟨a, b, d⟩ => ⟨⟨a, b⟩, d⟩

def unassociateError {A E : Type} {B F : A → Type} {G : Sigma B → Type} :
    (E ⊕ (Σ a, F a ⊕ (Σ b, G ⟨a, b⟩))) → ((E ⊕ Sigma F) ⊕ Sigma G)
  | .inl e => .inl (.inl e)
  | .inr ⟨a, .inl e⟩ => .inl (.inr ⟨a, e⟩)
  | .inr ⟨a, .inr ⟨b, e⟩⟩ => .inr ⟨⟨a, b⟩, e⟩

theorem unassociate_associate {A E S : Type} {B F : A → Type} {D G : Sigma B → Type}
    (r : Computation (Sigma D) ((E ⊕ Sigma F) ⊕ Sigma G) S) :
    map unassociateValue unassociateError (map associateValue associateError r) = r := by
  cases r with
  | fail _ => rfl
  | div => rfl
  | ok pair =>
    rcases pair with ⟨result, s⟩
    cases result with
    | Ok pair => rcases pair with ⟨⟨a, b⟩, d⟩; rfl
    | Err e => cases e with
      | inl e => cases e with
        | inl _ => rfl
        | inr pair => cases pair; rfl
      | inr pair => rcases pair with ⟨⟨a, b⟩, e⟩; rfl

theorem associate_unassociate {A E S : Type} {B F : A → Type} {D G : Sigma B → Type}
    (r : Computation (Σ a, Σ b, D ⟨a, b⟩)
      (E ⊕ (Σ a, F a ⊕ (Σ b, G ⟨a, b⟩))) S) :
    map associateValue associateError (map unassociateValue unassociateError r) = r := by
  cases r with
  | fail _ => rfl
  | div => rfl
  | ok pair =>
    rcases pair with ⟨result, s⟩
    cases result with
    | Ok pair => rcases pair with ⟨a, b, d⟩; rfl
    | Err e => cases e with
      | inl _ => rfl
      | inr pair =>
        rcases pair with ⟨a, e⟩
        cases e with
        | inl _ => rfl
        | inr pair => cases pair; rfl

theorem keep_success {A E S : Type} {B F : A → Type}
    (r : Computation A E S) (k : ∀ a, S → Computation (B a) (F a) S)
    (a : A) (b : B a) (after : S) :
    keep r k = ok (.Ok ⟨a, b⟩, after) ↔
      ∃ middle, r = ok (.Ok a, middle) ∧ k a middle = ok (.Ok b, after) := by
  cases r with
  | fail _ => simp [keep]
  | div => simp [keep]
  | ok pair =>
    rcases pair with ⟨result, before⟩
    cases result with
    | Err _ => simp [keep]
    | Ok value =>
      cases call : k value before with
      | fail _ =>
          simp [keep, call, map]
          intro same
          cases same
          simp [call]
      | div =>
          simp [keep, call, map]
          intro same
          cases same
          simp [call]
      | ok pair =>
        rcases pair with ⟨result, last⟩
        cases result with
        | Err _ =>
          simp [keep, call, map]
          intro same
          cases same
          simp [call]
        | Ok payload =>
          constructor
          · intro same
            simp only [keep, call, map] at same
            change (ok (.Ok ⟨value, payload⟩, last) : Computation (Sigma B) (E ⊕ Sigma F) S) =
              ok (.Ok ⟨a, b⟩, after) at same
            cases same
            exact ⟨before, rfl, call⟩
          · rintro ⟨middle, first, second⟩
            cases first
            rw [keep, second]
            rfl

theorem keep_producer_refusal {A E S : Type} {B F : A → Type}
    (r : Computation A E S) (k : ∀ a, S → Computation (B a) (F a) S)
    (e : E) (after : S) :
    keep r k = ok (.Err (.inl e), after) ↔ r = ok (.Err e, after) := by
  cases r with
  | fail _ => simp [keep]
  | div => simp [keep]
  | ok pair =>
    rcases pair with ⟨result, before⟩
    cases result with
    | Err _ => simp [keep]
    | Ok a =>
      cases call : k a before with
      | fail _ => simp [keep, call, map]
      | div => simp [keep, call, map]
      | ok pair => rcases pair with ⟨result, last⟩; cases result <;> simp [keep, call, map]

theorem keep_tail_refusal {A E S : Type} {B F : A → Type}
    {r : Computation A E S} {k : ∀ a, S → Computation (B a) (F a) S}
    {a : A} {e : F a} {middle after : S}
    (producer : r = ok (.Ok a, middle)) (tail : k a middle = ok (.Err e, after)) :
    keep r k = ok (.Err (.inr ⟨a, e⟩), after) := by
  rw [producer, keep, tail]
  rfl

theorem keep_fail {A E S : Type} {B F : A → Type}
    (e : Aeneas.Std.Error) (k : ∀ a, S → Computation (B a) (F a) S) :
    keep (E := E) (fail e) k = fail e := rfl

theorem keep_div {A E S : Type} {B F : A → Type}
    (k : ∀ a, S → Computation (B a) (F a) S) :
    keep (E := E) div k = div := rfl

end MinervaExtract.ResultModel.State.Chronological

/-- info: 'MinervaExtract.ResultModel.State.Chronological.map' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.Chronological.map

/-- info: 'MinervaExtract.ResultModel.State.Chronological.classify' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.Chronological.classify

/-- info: 'MinervaExtract.ResultModel.State.Chronological.unclassify' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.Chronological.unclassify

/-- info: 'MinervaExtract.ResultModel.State.Chronological.unclassify_classify' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.Chronological.unclassify_classify

/-- info: 'MinervaExtract.ResultModel.State.Chronological.classify_unclassify' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.Chronological.classify_unclassify

/-- info: 'MinervaExtract.ResultModel.State.Chronological.keep' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.Chronological.keep

/-- info: 'MinervaExtract.ResultModel.State.Chronological.keep_eq_classify_retain' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.Chronological.keep_eq_classify_retain

/-- info: 'MinervaExtract.ResultModel.State.Chronological.unclassify_keep' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.Chronological.unclassify_keep

/-- info: 'MinervaExtract.ResultModel.State.Chronological.associateValue' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.Chronological.associateValue

/-- info: 'MinervaExtract.ResultModel.State.Chronological.associateError' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.Chronological.associateError

/-- info: 'MinervaExtract.ResultModel.State.Chronological.keep_assoc' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.Chronological.keep_assoc

/-- info: 'MinervaExtract.ResultModel.State.Chronological.keep_reindex' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.Chronological.keep_reindex

/-- info: 'MinervaExtract.ResultModel.State.Chronological.unassociateValue' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.Chronological.unassociateValue

/-- info: 'MinervaExtract.ResultModel.State.Chronological.unassociateError' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.Chronological.unassociateError

/-- info: 'MinervaExtract.ResultModel.State.Chronological.unassociate_associate' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.Chronological.unassociate_associate

/-- info: 'MinervaExtract.ResultModel.State.Chronological.associate_unassociate' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.Chronological.associate_unassociate

/-- info: 'MinervaExtract.ResultModel.State.Chronological.keep_success' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.Chronological.keep_success

/-- info: 'MinervaExtract.ResultModel.State.Chronological.keep_producer_refusal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.Chronological.keep_producer_refusal

/-- info: 'MinervaExtract.ResultModel.State.Chronological.keep_tail_refusal' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.Chronological.keep_tail_refusal

/-- info: 'MinervaExtract.ResultModel.State.Chronological.keep_fail' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.Chronological.keep_fail

/-- info: 'MinervaExtract.ResultModel.State.Chronological.keep_div' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.Chronological.keep_div

/-- info: 'MinervaExtract.ResultModel.State.Chronological.map_comp' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.Chronological.map_comp
