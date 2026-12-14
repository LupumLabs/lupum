import Minerva.Transition.WeightedFiniteDerivation

set_option autoImplicit false

/-!
# Finite priced derivations with mandatory handoffs

An interior rule includes its own exposure, target and increment at every
position. Its choice can bind a command and the entire negative routing. A
boundary key represents the complete typed residual goal together with its
continuation memory. The binding to a suffix control fixes the future rule
family. Normalized keys apply when the suffix respects the common shift; an
absolute-goal client can instead retain the absolute peaks in its key.

The serial equivalence concerns the listed grammars and independently
admitted suffix derivations at their published entries. Applying it to raw
signed tables requires correspondence between these rules and their complete
routed row semantics. Feedback permits any placement of the boundaries and
interprets a cycle by its finite derivations. A checked full-system packet
extracts a witness at every finite boundary label.
-/

namespace Minerva.Transition.OpenWeightedDerivation

open WeightedFiniteDerivation

universe u v w

variable {P E R : Type u}

private def assemble (A : System.{u,v} (P ⊕ E)) (B : System.{u,v} R)
    (child : {p : P} → (r : A.Rule (.inl p)) → Fin (A.arity r) → P ⊕ R) :
    System.{u,v} (P ⊕ R) where
  Rule
    | .inl p => A.Rule (.inl p)
    | .inr e => B.Rule e
  choices
    | .inl p => A.choices (.inl p)
    | .inr e => B.choices e
  arity := fun {q} => match q with
    | .inl _ => fun r => A.arity r
    | .inr _ => fun r => B.arity r
  target := fun {q} => match q with
    | .inl _ => fun r i => child r i
    | .inr _ => fun r i => .inr (B.target r i)
  weight := fun {q} => match q with
    | .inl _ => fun r i => A.weight r i
    | .inr _ => fun r i => B.weight r i
  localCost := fun {q} => match q with
    | .inl _ => fun r => A.localCost r
    | .inr _ => fun r => B.localCost r

/-- Use the interior rules of the prefix and, after a handoff, only suffix
rules. The prefix's rule family at a boundary is ignored, even if it has halts. -/
def serial (A : System.{u,v} (P ⊕ E)) (B : System.{u,v} E) : System.{u,v} (P ⊕ E) :=
  assemble A B fun r i => A.target r i

/-- Bind a complete typed entry to its stationary suffix control. All future
decisions available at that entry must be represented by this binding. -/
def rebind (enter : E → R) : P ⊕ E → P ⊕ R
  | .inl p => .inl p
  | .inr e => .inr (enter e)

def wired (A : System.{u,v} (P ⊕ E)) (enter : E → R) (B : System.{u,v} R) :
    System.{u,v} (P ⊕ R) :=
  assemble A B fun r i => rebind enter (A.target r i)

variable (G : System.{u,v} (P ⊕ E))

/-- A cut remembers the actual rule, listing proof and every premise
position up to the first handoff on each branch. -/
inductive Cut (X : E → Type w) : P ⊕ E → Type (max u v w) where
  | inner {p : P} (r : G.Rule (.inl p)) (hr : r ∈ G.choices (.inl p))
      (children : (i : Fin (G.arity r)) → Cut X (G.target r i)) : Cut X (.inl p)
  | handoff (e : E) (suffix : X e) : Cut X (.inr e)

variable {X : E → Type w}

/-- Cut at the first handoff, retaining the entire finite suffix as data. -/
def cut : {q : P ⊕ E} → Tree G q → Cut G (fun e => Tree G (.inr e)) q
  | .inl _, .step r hr ts => .inner r hr fun i => cut (ts i)
  | .inr e, t => .handoff e t

/-- Executable tree substitution with typed suffixes supplied by the caller. -/
def glue (fill : (e : E) → X e → Tree G (.inr e)) :
    {q : P ⊕ E} → Cut G X q → Tree G q
  | _, .inner r hr ts => .step r hr fun i => glue fill (ts i)
  | _, .handoff e x => fill e x

theorem glue_cut {q : P ⊕ E} (t : Tree G q) :
    glue G (fun _ t => t) (cut G t) = t := by
  induction t with
  | @step q r hr ts ih =>
    cases q with
    | inl p => simp only [cut, glue]; congr; funext i; exact ih i
    | inr e => rfl

theorem cut_glue {q : P ⊕ E} (c : Cut G (fun e => Tree G (.inr e)) q) :
    cut G (glue G (fun _ t => t) c) = c := by
  induction c with
  | inner r hr ts ih => simp only [glue, cut]; congr; funext i; exact ih i
  | handoff e t => cases t; rfl

private def prices (d : Value) : List (ULift.{v} Nat) :=
  match d with
  | none => []
  | some n => [⟨n⟩]

private theorem mem_prices {d : Value} (r : ULift.{v} Nat) :
    r ∈ prices d ↔ (r.down : Value) = d := by
  change r ∈ prices d ↔ some r.down = d
  cases r with
  | up n => cases d <;> simp [prices]

/-- A finite exact demand gives one nullary rule of that price. Infinity
gives an empty rule list, so there is no finite tree at that handoff. -/
def priced (d : E → Value) : System.{u,v} (P ⊕ E) where
  Rule
    | .inl p => G.Rule (.inl p)
    | .inr _ => ULift.{v} Nat
  choices
    | .inl p => G.choices (.inl p)
    | .inr e => prices (d e)
  arity := fun {q} => match q with
    | .inl _ => fun r => G.arity r
    | .inr _ => fun _ => 0
  target := fun {q} => match q with
    | .inl _ => fun r i => G.target r i
    | .inr _ => fun _ i => i.elim0
  weight := fun {q} => match q with
    | .inl _ => fun r i => G.weight r i
    | .inr _ => fun _ i => i.elim0
  localCost := fun {q} => match q with
    | .inl _ => fun r => G.localCost r
    | .inr _ => fun r => r.down

def quote (d : E → Value) (e : E) (n : Nat) (h : (n : Value) = d e) :
    Tree (priced G d) (.inr e) :=
  Tree.step (S := priced G d) (q := .inr e) ⟨n⟩ ((mem_prices _).2 h) fun i => i.elim0

theorem quote_cost (d : E → Value) (e : E) (n : Nat) (h : (n : Value) = d e) :
    (quote G d e n h).cost (priced G d) = n := by
  simp [quote, Tree.cost, priced]

/-- Recover a priced tree's concrete derivation with caller-supplied finite
suffix witnesses. The numeric proof indexes the witness by its exact entry. -/
def expand (d : E → Value) (fill : (e : E) → (n : Nat) → (n : Value) = d e → Tree G (.inr e)) :
    {q : P ⊕ E} → Tree (priced G d) q → Tree G q
  | .inl _, .step r hr ts => .step r hr fun i => expand d fill (ts i)
  | .inr e, .step r hr _ => fill e r.down ((mem_prices _).1 hr)

theorem expand_cost (d : E → Value)
    (fill : (e : E) → (n : Nat) → (n : Value) = d e → Tree G (.inr e))
    (exactCost : ∀ e n h, (fill e n h).cost G = n) {q : P ⊕ E} (t : Tree (priced G d) q) :
    (expand G d fill t).cost G = t.cost (priced G d) := by
  induction t with
  | @step q r hr ts ih =>
    cases q with
    | inl p => simp only [expand, Tree.cost]; congr 2; funext i; exact congrArg (G.weight r i + ·) (ih i)
    | inr e => simpa [expand, Tree.cost, priced] using exactCost e r.down ((mem_prices _).1 hr)

/-- A lower bound at every full entry gives a sound finite-price cut of
every concrete tree. The bound may be strict for a nonoptimal suffix. -/
def collapse (d : E → Value)
    (lower : ∀ e (t : Tree G (.inr e)), d e ≤ (t.cost G : Value)) :
    {q : P ⊕ E} → Tree G q → Tree (priced G d) q
  | .inl _, .step r hr ts => .step r hr fun i => collapse d lower (ts i)
  | .inr e, t =>
    let finite := ne_top_of_le_ne_top WithTop.coe_ne_top (lower e t)
    quote G d e ((d e).untop finite) (WithTop.coe_untop _ _)

theorem collapse_cost_le (d : E → Value)
    (lower : ∀ e (t : Tree G (.inr e)), d e ≤ (t.cost G : Value)) {q : P ⊕ E} (t : Tree G q) :
    (collapse G d lower t).cost (priced G d) ≤ t.cost G := by
  induction t with
  | @step q r hr ts ih =>
    cases q with
    | inl p =>
      simp only [collapse]
      obtain ⟨hl, hc⟩ := (cost_le_iff G (listed := hr) (ts := ts)).1 le_rfl
      exact (cost_le_iff _).2 ⟨hl, fun i => (Nat.add_le_add_left (ih i) _).trans (hc i)⟩
    | inr e =>
      rw [collapse, quote_cost]
      apply WithTop.coe_le_coe.mp
      rw [WithTop.coe_untop]
      exact lower e _

private theorem optimum_le_of_all (S : System.{u,v} (P ⊕ E)) {q : P ⊕ E} {d : Value}
    (h : ∀ t : Tree S q, d ≤ (t.cost S : Value)) : d ≤ optimum S q := by
  by_cases ht : optimum S q = ⊤
  · simp [ht]
  obtain ⟨t, e⟩ := optimum_attained S ht
  exact (h t).trans e.le

/-- Exactness of the numerical substitution, with independent lower coverage
and finite attaining witnesses at all handoffs. No finiteness assumption on
the control type is required. -/
theorem substitution (d : E → Value)
    (lower : ∀ e (t : Tree G (.inr e)), d e ≤ (t.cost G : Value))
    (attain : ∀ e (n : Nat), (n : Value) = d e → ∃ t : Tree G (.inr e), t.cost G = n)
    (q : P ⊕ E) : optimum (priced G d) q = optimum G q := by
  apply le_antisymm
  · apply optimum_le_of_all
    intro t
    exact (optimum_le _ _ (collapse G d lower t)).trans
      (WithTop.coe_le_coe.mpr (collapse_cost_le G d lower t))
  · choose fill cost using attain
    apply optimum_le_of_all
    intro t
    exact (optimum_le G q (expand G d fill t)).trans
      (WithTop.coe_le_coe.mpr (expand_cost G d fill cost t).le)

theorem substitution_optimum (q : P ⊕ E) :
    optimum (priced G (fun e => optimum G (.inr e))) q = optimum G q := by
  apply substitution G _ (fun _ => optimum_le G _)
  intro e n hn
  obtain ⟨t, hc⟩ := optimum_attained G (hn.symm.trans_ne WithTop.coe_ne_top)
  exact ⟨t, WithTop.coe_injective (hc.trans hn.symm)⟩

variable (A : System.{u,v} (P ⊕ E)) (B : System.{u,v} E)

/-- A suffix witness embeds without an administrative rule or added cost. -/
def embedSuffix {e : E} (t : Tree B e) : Tree (serial A B) (.inr e) :=
  match t with
  | .step r hr ts => .step r hr fun i => embedSuffix (ts i)

theorem embedSuffix_cost {e : E} (t : Tree B e) :
    (embedSuffix A B t).cost (serial A B) = t.cost B := by
  induction t with
  | step r hr ts ih =>
    simp only [embedSuffix, Tree.cost]
    congr 2
    funext i
    exact congrArg (B.weight r i + ·) (ih i)

/-- All descendants of a serial boundary inhabit the suffix; extract its
original witness. -/
def extractSuffix {e : E} (t : Tree (serial A B) (.inr e)) : Tree B e :=
  match t with
  | .step r hr ts => .step r hr fun i => extractSuffix (ts i)
termination_by t.height (serial A B)
decreasing_by exact child_height_lt (serial A B) hr ts i

theorem extractSuffix_cost : {e : E} → (t : Tree (serial A B) (.inr e)) →
    (extractSuffix A B t).cost B = t.cost (serial A B)
  | _, .step r hr ts => by
    rw [extractSuffix]
    simp only [Tree.cost]
    congr 2
    funext i
    exact congrArg (B.weight r i + ·) (extractSuffix_cost (ts i))
termination_by _ t => t.height (serial A B)
decreasing_by exact child_height_lt (serial A B) hr ts i

private theorem embed_extract : {e : E} → (t : Tree (serial A B) (.inr e)) →
    embedSuffix A B (extractSuffix A B t) = t
  | _, .step r hr ts => by
    rw [extractSuffix, embedSuffix]
    congr
    funext i
    exact embed_extract (ts i)
termination_by _ t => t.height (serial A B)
decreasing_by exact child_height_lt (serial A B) hr ts i

private theorem extract_embed {e : E} (t : Tree B e) :
    extractSuffix A B (embedSuffix A B t) = t := by
  induction t with
  | step r hr ts ih =>
    rw [embedSuffix, extractSuffix]
    congr
    funext i
    exact ih i

/-- The open prefix is indexed by its own grammar, and each leaf carries
an original suffix-system derivation at the boundary chosen by its parent. -/
def serialCut : {q : P ⊕ E} → Tree (serial A B) q → Cut A (Tree B) q
  | .inl _, .step r hr ts => .inner r hr fun i => serialCut (ts i)
  | .inr e, t => .handoff e (extractSuffix A B t)

def serialGlue : {q : P ⊕ E} → Cut A (Tree B) q → Tree (serial A B) q
  | _, .inner r hr ts => .step r hr fun i => serialGlue (ts i)
  | _, .handoff _ t => embedSuffix A B t

/-- Every linked tree is recovered with the very same rules, fees and
positioned children, including its potentially nonoptimal suffixes. -/
theorem serialGlue_serialCut {q : P ⊕ E} (t : Tree (serial A B) q) :
    serialGlue A B (serialCut A B t) = t := by
  induction t with
  | @step q r hr ts ih =>
    cases q with
    | inl p => simp only [serialCut, serialGlue]; congr; funext i; exact ih i
    | inr e => exact embed_extract A B _

theorem serialCut_serialGlue {q : P ⊕ E} (c : Cut A (Tree B) q) :
    serialCut A B (serialGlue A B c) = c := by
  induction c with
  | inner r hr ts ih => simp only [serialGlue, serialCut]; congr; funext i; exact ih i
  | handoff e t =>
    cases t with
    | step r hr ts =>
      change Cut.handoff e (extractSuffix A B (embedSuffix A B _)) = _
      exact congrArg (Cut.handoff e) (extract_embed A B _)

/-- The optimum at a mandatory boundary is exactly its suffix optimum,
including infinity when there is no finite suffix. -/
theorem serial_entry (e : E) : optimum (serial A B) (.inr e) = optimum B e := by
  apply le_antisymm
  · by_cases ht : optimum B e = ⊤
    · simp [ht]
    obtain ⟨t, et⟩ := optimum_attained B ht
    simpa only [embedSuffix_cost, et] using optimum_le (serial A B) _ (embedSuffix A B t)
  · apply optimum_le_of_all
    intro t
    simpa only [extractSuffix_cost] using optimum_le B e (extractSuffix A B t)

/-- Earlier terminal exposure and a nonnegative common arrival shift are
both charged. Affordability includes an actual finite derivation. -/
theorem affordable_at {Q : Type u} (S : System.{u,v} Q) (q : Q) (prior shift cap : Nat) :
    (∃ t : Tree S q, max prior (shift + t.cost S) ≤ cap) ↔
      prior ≤ cap ∧ (shift : Value) + optimum S q ≤ (cap : Value) := by
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨hp, hb⟩ := max_le_iff.mp ht
    exact ⟨hp, (add_le_add_right (optimum_le S q t) _).trans (WithTop.coe_le_coe.mpr hb)⟩
  · rintro ⟨hp, hb⟩
    have hf : optimum S q ≠ ⊤ := by
      intro eq
      simp [eq] at hb
    obtain ⟨t, ht⟩ := optimum_attained S hf
    exact ⟨t, max_le hp (WithTop.coe_le_coe.mp ((add_le_add_right ht.le _).trans hb))⟩

/-- Serial cost equality at every control. Pricing an entrance consumes the
whole suffix query performed at that exact entry. -/
theorem serial_optimum (q : P ⊕ E) :
    optimum (priced A (optimum B)) q = optimum (serial A B) q := by
  have h : (fun e => optimum (serial A B) (.inr e)) = optimum B :=
    funext (serial_entry A B)
  have hs := substitution_optimum (serial A B) q
  rw [h] at hs
  exact hs

theorem serial_finite_iff (q : P ⊕ E) :
    Nonempty (Tree (priced A (optimum B)) q) ↔ Nonempty (Tree (serial A B) q) := by
  classical
  have ht : optimum (priced A (optimum B)) q = ⊤ ↔ optimum (serial A B) q = ⊤ := by
    rw [serial_optimum]
  simpa only [optimum_eq_top_iff, not_iff_not] using ht

theorem priced_entry (d : E → Value) (e : E) : optimum (priced G d) (.inr e) = d e := by
  apply le_antisymm
  · by_cases ht : d e = ⊤
    · simp [ht]
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp ht
    exact (optimum_le _ _ (quote G d e n hn)).trans (by rw [quote_cost]; exact hn.le)
  · apply optimum_le_of_all
    rintro ⟨r, hr, ts⟩
    have h := (mem_prices r).1 hr
    rw [← h]
    exact WithTop.coe_le_coe.mpr (((cost_le_iff (priced G d) (listed := hr) (ts := ts)).1 le_rfl).1)

/-- One feedback round executes a real enclosing rule at the entry, then
solves its entire open interior up to the next mandatory boundaries. -/
noncomputable def feedback (d : E → Value) (e : E) : Value :=
  update G (optimum (priced G d)) (.inr e)

theorem feedback_fixed :
    feedback G (fun e => optimum G (.inr e)) = fun e => optimum G (.inr e) := by
  funext e
  unfold feedback
  rw [funext (substitution_optimum G), optimum_fixed_point]

/-- In the usual numerical order every postfixed interface demand lies
below the concrete finite-tree optimum. Complete whole-rule coverage here
means precisely the listed alternatives of G, at every retained control. -/
theorem feedback_greatest (d : E → Value) (post : ∀ e, d e ≤ feedback G d e) (e : E) :
    d e ≤ optimum G (.inr e) := by
  have lower : Lower G (optimum (priced G d)) := by
    rintro (p | b) r hr
    · exact optimum_lower (priced G d) (.inl p) r hr
    · rw [priced_entry]
      exact (post b).trans (update_le_rule G hr _)
  rw [← priced_entry G d e]
  exact optimum_le_of_all G (fun t => lower_sound G lower t)

theorem feedback_isGreatest :
    IsGreatest {d : E → Value | feedback G d = d} (fun e => optimum G (.inr e)) := by
  refine ⟨feedback_fixed G, ?_⟩
  intro d hd e
  exact feedback_greatest G d (fun b => (congrFun hd b).ge) e

private theorem update_mono {Q : Type u} (S : System.{u,v} Q) {a b : Q → Value}
    (h : ∀ q, a q ≤ b q) (q : Q) : update S a q ≤ update S b q := by
  by_cases ht : update S b q = ⊤
  · simp [ht]
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp ht
  obtain ⟨r, hr, hu⟩ := (update_le_coe_iff S).1 hn.ge
  exact (update_le_rule S hr a).trans ((ruleValue_mono S r h).trans (hu.trans hn.le))

/-- Monotonicity compares complete demands even when a finite entrance
becomes unavailable at the larger demand. -/
theorem priced_mono {d f : E → Value} (h : ∀ e, d e ≤ f e) (q : P ⊕ E) :
    optimum (priced G d) q ≤ optimum (priced G f) q := by
  apply optimum_le_of_all
  apply lower_sound
  rintro (p | e) r hr
  · exact optimum_lower (priced G d) (.inl p) r hr
  · rw [priced_entry]
    have he := (mem_prices r).1 hr
    exact (h e).trans (he.ge.trans
      (((ruleValue_le_iff (priced G f) (q := .inr e) (r := r)).1 le_rfl).1))

theorem feedback_mono {d f : E → Value} (h : ∀ e, d e ≤ f e) (e : E) :
    feedback G d e ≤ feedback G f e :=
  update_mono G (priced_mono G h) _

/-- Exact open-interior evaluation can only improve on expanding every
node for h single-rule layers, provided the entry prices already meet
the depth-h upper bounds there. -/
private theorem priced_le_layer (d : E → Value) (h : Nat)
    (upper : ∀ e, d e ≤ layer G h (.inr e)) (q : P ⊕ E) :
    optimum (priced G d) q ≤ layer G h q := by
  have aux (k : Nat) (hk : k ≤ h) : ∀ a, optimum (priced G d) a ≤ layer G k a := by
    induction k with
    | zero => simp [layer]
    | succ k ih =>
      rintro (p | e)
      · calc
          optimum (priced G d) (.inl p) =
            update (priced G d) (optimum (priced G d)) (.inl p) :=
              (congrFun (optimum_fixed_point _) _).symm
          _ = update G (optimum (priced G d)) (.inl p) := rfl
          _ ≤ update G (layer G k) (.inl p) := update_mono G (ih (by omega)) _
      · rw [priced_entry]
        exact (upper e).trans (layer_antitone G hk _)
  exact aux h le_rfl q

/-- Solve the entire open interior on each round. A boundary consumes one
real rule before consulting these prices again. -/
noncomputable def feedbackLayer : Nat → E → Value
  | 0 => fun _ => ⊤
  | n + 1 => feedback G (feedbackLayer n)

theorem feedbackLayer_bounds (n : Nat) (e : E) :
    optimum G (.inr e) ≤ feedbackLayer G n e ∧ feedbackLayer G n e ≤ layer G n (.inr e) := by
  induction n generalizing e with
  | zero => exact ⟨le_top, le_rfl⟩
  | succ n ih =>
    constructor
    · exact (congrFun (feedback_fixed G) e).ge.trans
        (feedback_mono G (fun b => (ih b).1) e)
    · exact update_mono G (priced_le_layer G _ n (fun b => (ih b).2)) _

/-- A complete finite control enumeration suffices for convergence from
infinity. The cut may split a cycle anywhere, including at every control.
This is a round bound, independent of the magnitudes of the prices. -/
theorem feedbackLayer_exact [Fintype (P ⊕ E)] {n : Nat} (enough : Fintype.card (P ⊕ E) ≤ n)
    (e : E) : feedbackLayer G n e = optimum G (.inr e) := by
  obtain ⟨lo, hi⟩ := feedbackLayer_bounds G n e
  exact le_antisymm (hi.trans (layer_eq_optimum G enough _).le) lo

/-- Numerical agreement under feedback and an actual terminating extraction
for each finite label of the independently checked whole grammar. -/
theorem checked_feedback {n : Nat} {index : (P ⊕ E) ≃ Fin n} {pkt : Packet n}
    (accepted : check G index pkt = true) :
    let d := fun e => pkt.value index (.inr e)
    IsGreatest {f : E → Value | feedback G f = f} d ∧
      ∀ e (hf : d e ≠ ⊤),
        let t := (certificateOfCheck G accepted).witness G (.inr e) hf
        (t.cost G : Value) = d e ∧ t.height G ≤ pkt.rank index (.inr e) + 1 := by
  dsimp only
  constructor
  · have eq := funext (fun e => checked_value G accepted (.inr e))
    rw [eq]
    exact feedback_isGreatest G
  · intro e hf
    exact ⟨Certificate.witness_cost G _ _ hf, Certificate.witness_height G _ _ hf⟩

/-- The ranked checker supplies genuine suffix trees for every finite
pricing rule. No choice of a tree from an existential is required. -/
def expandChecked (d : E → Value) (c : Certificate B d) {q : P ⊕ E}
    (t : Tree (priced A d) q) : Tree (serial A B) q :=
  expand (serial A B) d
    (fun e _ h => embedSuffix A B (c.witness B e (h.symm.trans_ne WithTop.coe_ne_top))) t

theorem expandChecked_cost (d : E → Value) (c : Certificate B d) {q : P ⊕ E}
    (t : Tree (priced A d) q) : (expandChecked A B d c t).cost (serial A B) = t.cost (priced A d) := by
  apply expand_cost
  intro e n h
  rw [embedSuffix_cost]
  exact WithTop.coe_injective ((c.witness_cost B e _).trans h.symm)

theorem embedSuffix_height {e : E} (t : Tree B e) :
    (embedSuffix A B t).height (serial A B) = t.height B := by
  induction t with
  | step r hr ts ih =>
    simp only [embedSuffix, Tree.height]
    congr 2
    funext i
    exact ih i

/-- Replacing each nullary quote by a suffix of height at most k+1 adds at
most k to the height of the quoted tree, even for empty interior rules. -/
theorem expand_height_le (d : E → Value)
    (fill : (e : E) → (n : Nat) → (n : Value) = d e → Tree G (.inr e)) (k : Nat)
    (height : ∀ e n h, (fill e n h).height G ≤ k + 1) {q : P ⊕ E} (t : Tree (priced G d) q) :
    (expand G d fill t).height G ≤ t.height (priced G d) + k := by
  induction t with
  | @step q r hr ts ih =>
    cases q with
    | inl p =>
      simp only [expand]
      change _ ≤ (Finset.univ.sup (fun i => (ts i).height (priced G d)) + 1) + k
      rw [Nat.add_right_comm]
      apply (height_le_succ_iff G).2
      intro i
      exact (ih i).trans (Nat.add_le_add_right (Finset.le_sup (f := fun j => (ts j).height (priced G d)) (Finset.mem_univ i)) k)
    | inr e =>
      simpa [expand, Tree.height, priced, Nat.add_comm] using height e r.down ((mem_prices _).1 hr)

theorem expandChecked_height (d : E → Value) (c : Certificate B d) (k : Nat)
    (bound : ∀ e, c.rank e ≤ k) {q : P ⊕ E} (t : Tree (priced A d) q) :
    (expandChecked A B d c t).height (serial A B) ≤ t.height (priced A d) + k := by
  apply expand_height_le
  intro e n h
  rw [embedSuffix_height]
  exact (c.witness_height B e _).trans (Nat.add_le_add_right (bound e) 1)

section Wiring

variable (enter : E → R) (S : System.{u,v} R) (d : R → Value)

/-- An exact cut recovers the published entry from the actual parent rule
and child position, including when different entries bind the same suffix
control. It therefore needs no inverse for the entry binding. -/
def wiredCut : {q : P ⊕ E} → Tree (wired A enter S) (rebind enter q) →
    Cut A (fun e => Tree S (enter e)) q
  | .inl _, .step r hr ts => .inner r hr fun i => wiredCut (q := A.target r i) (ts i)
  | .inr e, t => .handoff e (extractSuffix (wired A enter S) S t)
termination_by _ t => t.height _
decreasing_by exact child_height_lt (wired A enter S) hr ts i

def wiredGlue : {q : P ⊕ E} → Cut A (fun e => Tree S (enter e)) q →
    Tree (wired A enter S) (rebind enter q)
  | _, .inner r hr ts => .step r hr fun i => wiredGlue (ts i)
  | _, .handoff _ t => embedSuffix (wired A enter S) S t

theorem wiredGlue_wiredCut : {q : P ⊕ E} → (t : Tree (wired A enter S) (rebind enter q)) →
    wiredGlue A enter S (wiredCut A enter S t) = t
  | .inl _, .step r hr ts => by
    rw [wiredCut.eq_def, wiredGlue]
    congr
    funext i
    exact wiredGlue_wiredCut (q := A.target r i) (ts i)
  | .inr _, t => by
    rw [wiredCut.eq_def, wiredGlue]
    exact embed_extract (wired A enter S) S t
termination_by _ t => t.height _
decreasing_by exact child_height_lt (wired A enter S) hr ts i

theorem wiredCut_wiredGlue {q : P ⊕ E} (c : Cut A (fun e => Tree S (enter e)) q) :
    wiredCut A enter S (wiredGlue A enter S c) = c := by
  induction c with
  | inner r hr ts ih =>
    rw [wiredGlue, wiredCut.eq_def]
    exact congrArg (Cut.inner r hr) (funext ih)
  | handoff e t =>
    rw [wiredGlue, wiredCut.eq_def]
    exact congrArg (Cut.handoff e) (extract_embed (wired A enter S) S t)

private def wireTree : {q : P ⊕ E} → Tree (priced A (d ∘ enter)) q →
    Tree (priced (wired A enter S) d) (rebind enter q)
  | .inl _, .step r hr ts => .step r hr fun i => wireTree (ts i)
  | .inr _, .step r hr _ => .step r hr fun i => i.elim0

private theorem wireTree_cost {q : P ⊕ E} (t : Tree (priced A (d ∘ enter)) q) :
    (wireTree A enter S d t).cost _ = t.cost _ := by
  induction t with
  | @step q r hr ts ih =>
    cases q with
    | inl p =>
      simp only [wireTree, Tree.cost]
      congr 2
      funext i
      exact congrArg (A.weight r i + ·) (ih i)
    | inr e => simp [wireTree, Tree.cost, rebind, priced]

private def unwireTree : {q : P ⊕ E} → Tree (priced (wired A enter S) d) (rebind enter q) →
    Tree (priced A (d ∘ enter)) q
  | .inl _, .step r hr ts => .step r hr fun i => unwireTree (q := A.target r i) (ts i)
  | .inr _, .step r hr _ => .step r hr fun i => i.elim0
termination_by _ t => t.height _
decreasing_by exact child_height_lt (priced (wired A enter S) d) hr ts i

private theorem unwireTree_cost : {q : P ⊕ E} →
    (t : Tree (priced (wired A enter S) d) (rebind enter q)) →
    (unwireTree A enter S d t).cost _ = t.cost _
  | .inl _, .step r hr ts => by
    rw [unwireTree.eq_def]
    simp only [Tree.cost]
    congr 2
    funext i
    exact congrArg (A.weight r i + ·) (unwireTree_cost (q := A.target r i) (ts i))
  | .inr _, .step r hr ts => by rw [unwireTree.eq_def]; simp [Tree.cost, rebind, priced]
termination_by _ t => t.height _
decreasing_by exact child_height_lt (priced (wired A enter S) d) hr ts i

/-- The exact-entry key and the suffix's control type can be distinct.
The binding need not be injective. A shared suffix control supplies precisely
the same future rule family and prices to every entry bound to it. -/
theorem wired_optimum (q : P ⊕ E) :
    optimum (priced A (optimum S ∘ enter)) q = optimum (wired A enter S) (rebind enter q) := by
  let W := wired A enter S
  have h : optimum (priced W (optimum S)) (rebind enter q) = optimum W (rebind enter q) :=
    serial_optimum W S _
  rw [← h]
  apply le_antisymm
  · apply optimum_le_of_all
    intro t
    exact (optimum_le _ _ (unwireTree A enter S (optimum S) t)).trans
      (WithTop.coe_le_coe.mpr (unwireTree_cost A enter S (optimum S) t).le)
  · apply optimum_le_of_all
    intro t
    exact (optimum_le _ _ (wireTree A enter S (optimum S) t)).trans
      (WithTop.coe_le_coe.mpr (wireTree_cost A enter S (optimum S) t).le)

/-- A compiled scalar test is equivalent to an affordable finite linked
derivation with the given historical exposure and arrival shift. -/
theorem wired_affordable (q : P ⊕ E) (prior shift cap : Nat) :
    (∃ t : Tree (wired A enter S) (rebind enter q), max prior (shift + t.cost _) ≤ cap) ↔
      prior ≤ cap ∧ (shift : Value) + optimum (priced A (optimum S ∘ enter)) q ≤ (cap : Value) := by
  rw [affordable_at, wired_optimum A enter S]

/-- Execute the wired substitution directly from the suffix certificate. -/
def wireChecked (c : Certificate S d) {q : P ⊕ E} (t : Tree (priced A (d ∘ enter)) q) :
    Tree (wired A enter S) (rebind enter q) :=
  expandChecked (wired A enter S) S d c (wireTree A enter S d t)

theorem wireChecked_cost (c : Certificate S d) {q : P ⊕ E} (t : Tree (priced A (d ∘ enter)) q) :
    (wireChecked A enter S d c t).cost _ = t.cost _ :=
  (expandChecked_cost (wired A enter S) S d c _).trans (wireTree_cost A enter S d t)

end Wiring

end Minerva.Transition.OpenWeightedDerivation

/-- info: 'Minerva.Transition.OpenWeightedDerivation.affordable_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenWeightedDerivation.affordable_at

/-- info: 'Minerva.Transition.OpenWeightedDerivation.checked_feedback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenWeightedDerivation.checked_feedback

/-- info: 'Minerva.Transition.OpenWeightedDerivation.collapse_cost_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenWeightedDerivation.collapse_cost_le

/-- info: 'Minerva.Transition.OpenWeightedDerivation.cut_glue' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenWeightedDerivation.cut_glue

/-- info: 'Minerva.Transition.OpenWeightedDerivation.embedSuffix_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenWeightedDerivation.embedSuffix_cost

/-- info: 'Minerva.Transition.OpenWeightedDerivation.embedSuffix_height' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenWeightedDerivation.embedSuffix_height

/-- info: 'Minerva.Transition.OpenWeightedDerivation.expandChecked_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenWeightedDerivation.expandChecked_cost

/-- info: 'Minerva.Transition.OpenWeightedDerivation.expandChecked_height' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenWeightedDerivation.expandChecked_height

/-- info: 'Minerva.Transition.OpenWeightedDerivation.expand_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenWeightedDerivation.expand_cost

/-- info: 'Minerva.Transition.OpenWeightedDerivation.expand_height_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenWeightedDerivation.expand_height_le

/-- info: 'Minerva.Transition.OpenWeightedDerivation.extractSuffix_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenWeightedDerivation.extractSuffix_cost

/-- info: 'Minerva.Transition.OpenWeightedDerivation.feedbackLayer_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenWeightedDerivation.feedbackLayer_bounds

/-- info: 'Minerva.Transition.OpenWeightedDerivation.feedbackLayer_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenWeightedDerivation.feedbackLayer_exact

/-- info: 'Minerva.Transition.OpenWeightedDerivation.feedback_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenWeightedDerivation.feedback_fixed

/-- info: 'Minerva.Transition.OpenWeightedDerivation.feedback_greatest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenWeightedDerivation.feedback_greatest

/-- info: 'Minerva.Transition.OpenWeightedDerivation.feedback_isGreatest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenWeightedDerivation.feedback_isGreatest

/-- info: 'Minerva.Transition.OpenWeightedDerivation.feedback_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenWeightedDerivation.feedback_mono

/-- info: 'Minerva.Transition.OpenWeightedDerivation.glue_cut' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenWeightedDerivation.glue_cut

/-- info: 'Minerva.Transition.OpenWeightedDerivation.priced_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenWeightedDerivation.priced_entry

/-- info: 'Minerva.Transition.OpenWeightedDerivation.priced_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenWeightedDerivation.priced_mono

/-- info: 'Minerva.Transition.OpenWeightedDerivation.quote_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenWeightedDerivation.quote_cost

/-- info: 'Minerva.Transition.OpenWeightedDerivation.serialCut_serialGlue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenWeightedDerivation.serialCut_serialGlue

/-- info: 'Minerva.Transition.OpenWeightedDerivation.serialGlue_serialCut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenWeightedDerivation.serialGlue_serialCut

/-- info: 'Minerva.Transition.OpenWeightedDerivation.serial_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenWeightedDerivation.serial_entry

/-- info: 'Minerva.Transition.OpenWeightedDerivation.serial_finite_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenWeightedDerivation.serial_finite_iff

/-- info: 'Minerva.Transition.OpenWeightedDerivation.serial_optimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenWeightedDerivation.serial_optimum

/-- info: 'Minerva.Transition.OpenWeightedDerivation.substitution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenWeightedDerivation.substitution

/-- info: 'Minerva.Transition.OpenWeightedDerivation.substitution_optimum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenWeightedDerivation.substitution_optimum

/-- info: 'Minerva.Transition.OpenWeightedDerivation.wireChecked_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenWeightedDerivation.wireChecked_cost

/-- info: 'Minerva.Transition.OpenWeightedDerivation.wiredCut_wiredGlue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenWeightedDerivation.wiredCut_wiredGlue

/-- info: 'Minerva.Transition.OpenWeightedDerivation.wiredGlue_wiredCut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenWeightedDerivation.wiredGlue_wiredCut

/-- info: 'Minerva.Transition.OpenWeightedDerivation.wired_affordable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenWeightedDerivation.wired_affordable

/-- info: 'Minerva.Transition.OpenWeightedDerivation.wired_optimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenWeightedDerivation.wired_optimum
