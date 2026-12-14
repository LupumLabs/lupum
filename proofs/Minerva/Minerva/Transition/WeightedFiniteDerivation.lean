import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.Monoid.WithTop
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.Order.Ring.Nat
import Init.Data.Nat.Fold

set_option autoImplicit false

/-!
# Weighted finite derivations

A rule is selected at each control. Every premise position carries its own
nonnegative increment and receives its own typed subtree, including when two
positions target the same control. Empty families of alternatives cost infinity.

The pointwise recurrence `layer` specifies bounded-height search. The verified
producer `produce` evaluates shared vectors, records first-final rounds, and
caches a listed rule and a rank for every finite control. The separate `check`
validates a packet against the input rules. Its `certificateOfCheck` constructs
the typed tree whose cost is used in the scalar affordability theorem.
-/

namespace Minerva.Transition.WeightedFiniteDerivation

universe u v

structure System (Q : Type u) where
  Rule : Q → Type v
  choices : (q : Q) → List (Rule q)
  arity : {q : Q} → Rule q → Nat
  target : {q : Q} → (r : Rule q) → Fin (arity r) → Q
  weight : {q : Q} → (r : Rule q) → Fin (arity r) → Nat
  localCost : {q : Q} → Rule q → Nat

variable {Q : Type u} (S : System.{u,v} Q)

inductive Tree : Q → Type (max u v) where
  | step {q : Q} (r : S.Rule q) (listed : r ∈ S.choices q)
      (children : (i : Fin (S.arity r)) → Tree (S.target r i)) : Tree q

def Tree.cost {q : Q} (t : Tree S q) : Nat :=
  match t with
  | .step r _ ts => max (S.localCost r) (Finset.univ.sup fun i => S.weight r i + (ts i).cost)

def Tree.height {q : Q} (t : Tree S q) : Nat :=
  match t with
  | .step _ _ ts => (Finset.univ.sup fun i => (ts i).height) + 1

theorem cost_le_iff {q : Q} {r : S.Rule q} {listed : r ∈ S.choices q}
    {ts : (i : Fin (S.arity r)) → Tree S (S.target r i)} {b : Nat} :
    (Tree.step r listed ts).cost S ≤ b ↔ S.localCost r ≤ b ∧
      ∀ i, S.weight r i + (ts i).cost S ≤ b := by
  change max _ (Finset.univ.sup _) ≤ _ ↔ _
  simp [Finset.sup_le_iff]

theorem child_height_lt {q : Q} {r : S.Rule q} (listed : r ∈ S.choices q)
    (ts : (i : Fin (S.arity r)) → Tree S (S.target r i)) (i : Fin (S.arity r)) :
    (ts i).height S < (Tree.step r listed ts).height S :=
  Nat.lt_succ_of_le (Finset.le_sup (f := fun j => (ts j).height S) (Finset.mem_univ i))

theorem child_cost_le {q : Q} {r : S.Rule q} (listed : r ∈ S.choices q)
    (ts : (i : Fin (S.arity r)) → Tree S (S.target r i)) (i : Fin (S.arity r)) :
    (ts i).cost S ≤ (Tree.step r listed ts).cost S :=
  (Nat.le_add_left _ _).trans (((cost_le_iff S).1 le_rfl).2 i)

/-- A strict descendant, at an actual premise position of its enclosing tree. -/
inductive Below : {p q : Q} → Tree S p → Tree S q → Prop where
  | child {q : Q} {r : S.Rule q} (listed : r ∈ S.choices q)
      (ts : (i : Fin (S.arity r)) → Tree S (S.target r i)) (i : Fin (S.arity r)) :
      Below (ts i) (.step r listed ts)
  | trans {a b c : Q} {x : Tree S a} {y : Tree S b} {z : Tree S c} :
      Below x y → Below y z → Below x z

theorem Below.bounds {p q : Q} {x : Tree S p} {y : Tree S q} (h : Below S x y) :
    x.cost S ≤ y.cost S ∧ x.height S < y.height S := by
  induction h with
  | child listed ts i => exact ⟨child_cost_le S listed ts i, child_height_lt S listed ts i⟩
  | trans _ _ ih ih' => exact ⟨ih.1.trans ih'.1, ih.2.trans ih'.2⟩

/-- A typed tree context remembers the other required premises at every step. -/
inductive Context : Q → Q → Type (max u v) where
  | hole (q : Q) : Context q q
  | step {q p : Q} (r : S.Rule q) (listed : r ∈ S.choices q) (slot : Fin (S.arity r))
      (siblings : (i : Fin (S.arity r)) → i ≠ slot → Tree S (S.target r i))
      (inside : Context (S.target r slot) p) : Context q p

def Context.fill {q p : Q} (ctx : Context S q p) (t : Tree S p) : Tree S q :=
  match ctx with
  | .hole _ => t
  | .step r listed slot siblings inside =>
    .step r listed fun i => if h : i = slot then h ▸ inside.fill t else siblings i h

theorem Context.fill_mono {q p : Q} (ctx : Context S q p) (x y : Tree S p)
    (h : x.cost S ≤ y.cost S) : (ctx.fill S x).cost S ≤ (ctx.fill S y).cost S := by
  induction ctx with
  | hole => exact h
  | step r listed slot siblings inside ih =>
    simp only [Context.fill]
    apply (cost_le_iff S).2
    obtain ⟨hl, hc⟩ := (cost_le_iff S (r := r) (listed := listed)
      (ts := fun i => if h : i = slot then h ▸ inside.fill S y else siblings i h)).1 le_rfl
    refine ⟨hl, fun i => ?_⟩
    have hi := hc i
    by_cases e : i = slot
    · subst i
      simp only [dite_true] at hi ⊢
      exact (Nat.add_le_add_left (ih _ _ h) _).trans hi
    · simpa only [dif_neg e] using hi

/-- Cutting out a repeated control is legal in every enclosing tree and cannot
increase the root requirement. The transplanted piece has strictly smaller height. -/
theorem transplant {p q : Q} (ctx : Context S p q) {desc anc : Tree S q} (h : Below S desc anc) :
    (ctx.fill S desc).cost S ≤ (ctx.fill S anc).cost S ∧ desc.height S < anc.height S :=
  ⟨ctx.fill_mono S _ _ (h.bounds S).1, (h.bounds S).2⟩

abbrev Value := WithTop Nat

def ruleValue {q : Q} (r : S.Rule q) (d : Q → Value) : Value :=
  max (S.localCost r : Value) (Finset.univ.sup fun i => (S.weight r i : Value) + d (S.target r i))

theorem ruleValue_le_iff {q : Q} {r : S.Rule q} {d : Q → Value} {b : Value} :
    ruleValue S r d ≤ b ↔ (S.localCost r : Value) ≤ b ∧
      ∀ i, (S.weight r i : Value) + d (S.target r i) ≤ b := by
  simp [ruleValue, Finset.sup_le_iff]

private def leastRule {α : Type v} (f : α → Value) (rs : List α) : Value :=
  rs.foldl (fun best r => min best (f r)) ⊤

private theorem leastRule_fold {α : Type v} (f : α → Value) (rs : List α) (best : Value) :
    rs.foldl (fun v r => min v (f r)) best =
      min best (rs.foldr (fun r v => min (f r) v) ⊤) := by
  induction rs generalizing best with
  | nil => simp
  | cons r rs ih => simp only [List.foldl_cons, List.foldr_cons, ih, min_assoc]

private theorem leastRule_cons {α : Type v} (f : α → Value) (r : α) (rs : List α) :
    leastRule f (r :: rs) = min (f r) (leastRule f rs) := by
  simp [leastRule, leastRule_fold]

private theorem leastRule_le {α : Type v} {rs : List α} {r : α} (f : α → Value)
    (hr : r ∈ rs) : leastRule f rs ≤ f r := by
  induction rs with
  | nil => contradiction
  | cons a xs ih =>
    rw [leastRule_cons]
    rcases List.mem_cons.mp hr with rfl | later
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih later)

private theorem leastRule_le_coe {α : Type v} (f : α → Value) (rs : List α) (b : Nat) :
    leastRule f rs ≤ (b : Value) ↔ ∃ r ∈ rs, f r ≤ (b : Value) := by
  induction rs with
  | nil => simp [leastRule]
  | cons a xs ih =>
    rw [leastRule_cons]
    simp [ih]

/-- One simultaneous update scans each listed rule once. -/
def update (d : Q → Value) (q : Q) : Value :=
  leastRule (fun r => ruleValue S r d) (S.choices q)

theorem update_le_rule {q : Q} {r : S.Rule q} (listed : r ∈ S.choices q) (d : Q → Value) :
    update S d q ≤ ruleValue S r d :=
  leastRule_le _ listed

theorem update_le_coe_iff {q : Q} {d : Q → Value} {b : Nat} :
    update S d q ≤ (b : Value) ↔ ∃ r ∈ S.choices q, ruleValue S r d ≤ (b : Value) :=
  leastRule_le_coe _ _ _

/-- Height-indexed reference semantics. Execution uses the shared table. -/
noncomputable def layer : Nat → Q → Value
  | 0 => fun _ => ⊤
  | h + 1 => update S (layer h)

def Lower (d : Q → Value) : Prop :=
  ∀ q (r : S.Rule q), r ∈ S.choices q → d q ≤ ruleValue S r d

theorem lower_sound {d : Q → Value} (lower : Lower S d) {q : Q} (t : Tree S q) :
    d q ≤ (t.cost S : Value) := by
  induction t with
  | step r listed ts ih =>
    apply (lower _ r listed).trans
    apply (ruleValue_le_iff S).2
    obtain ⟨hl, hc⟩ := (cost_le_iff S (ts := ts) (listed := listed)).1 le_rfl
    exact ⟨WithTop.coe_le_coe.mpr hl, fun i =>
      (add_le_add_right (ih i) _).trans (WithTop.coe_le_coe.mpr (hc i))⟩

/-- A compact selector gives one actual listed rule per finite control.
Its numeric rank strictly decreases at every required position. -/
structure Certificate (d : Q → Value) where
  lower : Lower S d
  rank : Q → Nat
  select : (q : Q) → d q ≠ ⊤ → S.Rule q
  listed : ∀ q h, select q h ∈ S.choices q
  upper : ∀ q h, ruleValue S (select q h) d ≤ d q
  decrease : ∀ q h i, rank (S.target (select q h) i) < rank q

private theorem finite_child {d : Q → Value} {q : Q} {r : S.Rule q}
    (hq : d q ≠ ⊤) (upper : ruleValue S r d ≤ d q) (i : Fin (S.arity r)) :
    d (S.target r i) ≠ ⊤ := by
  intro ht
  have hi := ((ruleValue_le_iff S).1 upper).2 i
  rw [ht, WithTop.add_top] at hi
  exact hq (top_le_iff.mp hi)

def Certificate.witness {d : Q → Value} (c : Certificate S d) (q : Q) (hq : d q ≠ ⊤) :
    Tree S q :=
  .step (c.select q hq) (c.listed q hq) fun i =>
    c.witness (S.target (c.select q hq) i) (finite_child S hq (c.upper q hq) i)
termination_by c.rank q
decreasing_by apply c.decrease

theorem Certificate.witness_cost {d : Q → Value} (c : Certificate S d) (q : Q)
    (hq : d q ≠ ⊤) : ((c.witness S q hq).cost S : Value) = d q := by
  apply le_antisymm _ (lower_sound S c.lower _)
  obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp hq
  rw [← hb]
  apply WithTop.coe_le_coe.mpr
  rw [Certificate.witness]
  apply (cost_le_iff S).2
  obtain ⟨hl, hc⟩ := (ruleValue_le_iff S).1 (c.upper q hq)
  rw [← hb] at hl hc
  refine ⟨WithTop.coe_le_coe.mp hl, fun i => ?_⟩
  have eqChild := c.witness_cost (S.target (c.select q hq) i)
    (finite_child S hq (c.upper q hq) i)
  have hi := hc i
  rw [← eqChild] at hi
  exact WithTop.coe_le_coe.mp hi
termination_by c.rank q
decreasing_by apply c.decrease

theorem height_le_succ_iff {q : Q} {r : S.Rule q} {listed : r ∈ S.choices q}
    {ts : (i : Fin (S.arity r)) → Tree S (S.target r i)} {h : Nat} :
    (Tree.step r listed ts).height S ≤ h + 1 ↔ ∀ i, (ts i).height S ≤ h := by
  change (Finset.univ.sup _) + 1 ≤ h + 1 ↔ _
  simp [Finset.sup_le_iff]

theorem layer_le_iff (h : Nat) (q : Q) (b : Nat) :
    layer S h q ≤ (b : Value) ↔ ∃ t : Tree S q, t.cost S ≤ b ∧ t.height S ≤ h := by
  classical
  induction h generalizing q b with
  | zero =>
    constructor
    · intro h
      exact ((WithTop.coe_lt_top b).not_ge h).elim
    · rintro ⟨⟨r, hr, ts⟩, _, hh⟩
      change (Finset.univ.sup _) + 1 ≤ 0 at hh
      omega
  | succ h ih =>
    rw [layer, update_le_coe_iff]
    constructor
    · rintro ⟨r, hr, hu⟩
      obtain ⟨hl, hc⟩ := (ruleValue_le_iff S).1 hu
      have children (i : Fin (S.arity r)) :
          ∃ t : Tree S (S.target r i), S.weight r i + t.cost S ≤ b ∧ t.height S ≤ h := by
        have hn : layer S h (S.target r i) ≠ ⊤ := by
          intro e
          simpa [e] using hc i
        obtain ⟨n, en⟩ := WithTop.ne_top_iff_exists.mp hn
        obtain ⟨t, ht, hh⟩ := (ih (S.target r i) n).1 en.symm.le
        have hsum := hc i
        rw [← en] at hsum
        exact ⟨t, (Nat.add_le_add_left ht _).trans (WithTop.coe_le_coe.mp hsum), hh⟩
      choose ts hc' hh' using children
      exact ⟨.step r hr ts, (cost_le_iff S).2 ⟨WithTop.coe_le_coe.mp hl, hc'⟩,
        (height_le_succ_iff S).2 hh'⟩
    · rintro ⟨⟨r, hr, ts⟩, hc, hh⟩
      obtain ⟨hl, he⟩ := (cost_le_iff S).1 hc
      refine ⟨r, hr, (ruleValue_le_iff S).2 ⟨WithTop.coe_le_coe.mpr hl, fun i => ?_⟩⟩
      have child := (ih _ _).2 ⟨ts i, le_rfl, (height_le_succ_iff S).1 hh i⟩
      exact (add_le_add_right child _).trans (WithTop.coe_le_coe.mpr (he i))

/-- Finite-tree semantics. The minimum ranges over actual trees, independently
of the algebraic recurrence. -/
noncomputable def optimum (q : Q) : Value := by
  classical
  exact if h : ∃ n : Nat, ∃ t : Tree S q, t.cost S = n then ↑(Nat.find h) else ⊤

theorem optimum_le (q : Q) (t : Tree S q) : optimum S q ≤ (t.cost S : Value) := by
  classical
  have h : ∃ n : Nat, ∃ t : Tree S q, t.cost S = n := ⟨_, t, rfl⟩
  simp only [optimum, dif_pos h]
  exact WithTop.coe_le_coe.mpr (Nat.find_min' h ⟨t, rfl⟩)

theorem optimum_attained {q : Q} (hq : optimum S q ≠ ⊤) :
    ∃ t : Tree S q, (t.cost S : Value) = optimum S q := by
  classical
  unfold optimum at *
  split at hq
  next h =>
    rw [dif_pos h]
    obtain ⟨t, ht⟩ := Nat.find_spec h
    exact ⟨t, congrArg (fun n : Nat => (n : Value)) ht⟩
  next h => exact (hq rfl).elim

theorem optimum_lower : Lower S (optimum S) := by
  intro q r hr
  by_cases ht : ruleValue S r (optimum S) = ⊤
  · simp [ht]
  obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp ht
  obtain ⟨hl, hc⟩ := (ruleValue_le_iff S).1 hb.symm.le
  have children (i : Fin (S.arity r)) :
      ∃ t : Tree S (S.target r i), (t.cost S : Value) = optimum S (S.target r i) :=
    optimum_attained S (by
      intro e
      simpa [e] using hc i)
  choose ts et using children
  rw [← hb]
  apply (optimum_le S q (.step r hr ts)).trans
  apply WithTop.coe_le_coe.mpr
  apply (cost_le_iff S).2
  refine ⟨WithTop.coe_le_coe.mp hl, fun i => ?_⟩
  have hi := hc i
  rw [← et i] at hi
  exact WithTop.coe_le_coe.mp hi

theorem layer_ge_optimum (h : Nat) (q : Q) : optimum S q ≤ layer S h q := by
  by_cases ht : layer S h q = ⊤
  · simp [ht]
  obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp ht
  obtain ⟨t, hc, _⟩ := (layer_le_iff S h q b).1 hb.symm.le
  exact (optimum_le S q t).trans ((WithTop.coe_le_coe.mpr hc).trans hb.le)

theorem exists_final_layer {q : Q} (hq : optimum S q ≠ ⊤) :
    ∃ h, layer S h q = optimum S q := by
  obtain ⟨t, ht⟩ := optimum_attained S hq
  exact ⟨t.height S, le_antisymm (((layer_le_iff S _ _ _).2 ⟨t, le_rfl, le_rfl⟩).trans ht.le)
    (layer_ge_optimum S _ _)⟩

/-- For a finite optimum, the earliest simultaneous iteration reaching it. -/
noncomputable def firstFinal (q : Q) : Nat := by
  classical
  exact if h : optimum S q ≠ ⊤ then Nat.find (exists_final_layer S h) else 0

theorem firstFinal_spec {q : Q} (hq : optimum S q ≠ ⊤) :
    layer S (firstFinal S q) q = optimum S q := by
  classical
  simpa [firstFinal, hq] using Nat.find_spec (exists_final_layer S hq)

theorem firstFinal_min {q : Q} (hq : optimum S q ≠ ⊤) {h : Nat}
    (e : layer S h q = optimum S q) : firstFinal S q ≤ h := by
  classical
  simpa [firstFinal, hq] using Nat.find_min' (exists_final_layer S hq) e

theorem ruleValue_mono {q : Q} (r : S.Rule q) {d e : Q → Value}
    (h : ∀ p, d p ≤ e p) : ruleValue S r d ≤ ruleValue S r e := by
  obtain ⟨hl, hc⟩ := (ruleValue_le_iff S (r := r) (d := e)).1 le_rfl
  exact (ruleValue_le_iff S).2 ⟨hl, fun i => (add_le_add_right (h _) _).trans (hc i)⟩

/-- The order used to extract a simultaneous positional selector. -/
def Earlier (a b : Q) : Prop :=
  optimum S a < optimum S b ∨ optimum S a = optimum S b ∧ firstFinal S a < firstFinal S b

theorem Earlier.trans {a b c : Q} (hab : Earlier S a b) (hbc : Earlier S b c) : Earlier S a c := by
  rcases hab with h | ⟨e, h⟩ <;> rcases hbc with h' | ⟨e', h'⟩
  · exact Or.inl (h.trans h')
  · exact Or.inl (h.trans_le e'.le)
  · exact Or.inl (e.le.trans_lt h')
  · exact Or.inr ⟨e.trans e', h.trans h'⟩

theorem Earlier.irrefl (q : Q) : ¬ Earlier S q q := by simp [Earlier]

/-- Select a rule from the first round reaching the true value. Equal-valued
children have strictly earlier first-final rounds. Smaller-valued children
need no comparison of rounds. -/
theorem exists_ranked_rule (q : Q) (hq : optimum S q ≠ ⊤) :
    ∃ r ∈ S.choices q, ruleValue S r (optimum S) ≤ optimum S q ∧
      ∀ i, Earlier S (S.target r i) q := by
  obtain ⟨b, eb⟩ := WithTop.ne_top_iff_exists.mp hq
  have final := firstFinal_spec S hq
  cases he : firstFinal S q with
  | zero =>
    rw [he] at final
    exact (hq final.symm).elim
  | succ h =>
    rw [he] at final
    obtain ⟨r, hr, hu⟩ := (update_le_coe_iff S).1 (final.trans eb.symm).le
    refine ⟨r, hr, (ruleValue_mono S r (layer_ge_optimum S h)).trans (hu.trans eb.le), ?_⟩
    intro i
    have hc := ((ruleValue_le_iff S).1 hu).2 i
    have hprov : layer S h (S.target r i) ≤ optimum S q :=
      (le_add_self.trans hc).trans eb.le
    have hopt := layer_ge_optimum S h (S.target r i)
    rcases (hopt.trans hprov).lt_or_eq with lt | eq
    · exact Or.inl lt
    · have hfin : optimum S (S.target r i) ≠ ⊤ := eq.trans_ne hq
      refine Or.inr ⟨eq, ?_⟩
      rw [he]
      exact Nat.lt_succ_of_le (firstFinal_min S hfin (le_antisymm (hprov.trans eq.ge) hopt))

section Finite
variable [Fintype Q]

private noncomputable def predecessors (q : Q) : Finset Q := by
  classical
  exact Finset.univ.filter fun p => Earlier S p q

private theorem mem_predecessors {p q : Q} : p ∈ predecessors S q ↔ Earlier S p q := by
  classical
  simp [predecessors]

/-- Compress the lexicographic strict order to an integer below the control count. -/
noncomputable def rank (q : Q) : Nat := (predecessors S q).card

theorem rank_lt_card (q : Q) : rank S q < Fintype.card Q := by
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset (Finset.subset_univ _)).2
  exact ⟨q, Finset.mem_univ _, fun h => Earlier.irrefl S q ((mem_predecessors S).1 h)⟩

theorem rank_strict {p q : Q} (hp : Earlier S p q) : rank S p < rank S q := by
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset (fun _ h => (mem_predecessors S).2
    (Earlier.trans S ((mem_predecessors S).1 h) hp))).2
  exact ⟨p, (mem_predecessors S).2 hp, fun h => Earlier.irrefl S p ((mem_predecessors S).1 h)⟩

noncomputable def optimalCertificate : Certificate S (optimum S) where
  lower := optimum_lower S
  rank := rank S
  select q h := (exists_ranked_rule S q h).choose
  listed q h := (exists_ranked_rule S q h).choose_spec.1
  upper q h := (exists_ranked_rule S q h).choose_spec.2.1
  decrease q h i := rank_strict S ((exists_ranked_rule S q h).choose_spec.2.2 i)

end Finite

theorem Certificate.witness_height {d : Q → Value} (c : Certificate S d) (q : Q)
    (hq : d q ≠ ⊤) : (c.witness S q hq).height S ≤ c.rank q + 1 := by
  rw [Certificate.witness]
  apply (height_le_succ_iff S).2
  intro i
  exact (c.witness_height _ (finite_child S hq (c.upper q hq) i)).trans (c.decrease q hq i)
termination_by c.rank q
decreasing_by apply c.decrease

/-- Every finite optimum has a single tree attaining the optimum and globally bounded
height. This follows from lexicographic rank compression, including on zero cycles. -/
theorem bounded_optimal_tree [Fintype Q] (q : Q) (hq : optimum S q ≠ ⊤) :
    ∃ t : Tree S q, (t.cost S : Value) = optimum S q ∧ t.height S ≤ Fintype.card Q :=
  ⟨(optimalCertificate S).witness S q hq, (optimalCertificate S).witness_cost S q hq,
    ((optimalCertificate S).witness_height S q hq).trans (rank_lt_card S q)⟩

theorem layer_eq_optimum [Fintype Q] {h : Nat} (rounds : Fintype.card Q ≤ h) (q : Q) :
    layer S h q = optimum S q := by
  apply le_antisymm _ (layer_ge_optimum S _ _)
  by_cases hq : optimum S q = ⊤
  · simp [hq]
  obtain ⟨t, ht, hh⟩ := bounded_optimal_tree S q hq
  exact ((layer_le_iff S h q _).2 ⟨t, le_rfl, hh.trans rounds⟩).trans ht.le

theorem optimum_eq_top_iff (q : Q) : optimum S q = ⊤ ↔ ¬ Nonempty (Tree S q) := by
  constructor
  · rintro h ⟨t⟩
    exact (WithTop.coe_lt_top (t.cost S)).not_ge (h ▸ optimum_le S q t)
  · intro h
    by_contra e
    obtain ⟨t, _⟩ := optimum_attained S e
    exact h ⟨t⟩

theorem ruleValue_eq_top_iff {q : Q} (r : S.Rule q) (d : Q → Value) :
    ruleValue S r d = ⊤ ↔ ∃ i, d (S.target r i) = ⊤ := by
  simp [ruleValue, max_eq_top, Finset.sup_eq_top_iff]

/-- Every affordable rule at a losing threshold has a losing required premise. -/
theorem cut_child {d : Q → Value} (lower : Lower S d) {q : Q} (r : S.Rule q)
    (hr : r ∈ S.choices q) {b : Nat} (over : ¬ d q ≤ (b : Value)) (ok : S.localCost r ≤ b) :
    ∃ i, ¬ (S.weight r i : Value) + d (S.target r i) ≤ (b : Value) := by
  by_contra! h
  exact over ((lower q r hr).trans ((ruleValue_le_iff S).2 ⟨WithTop.coe_le_coe.mpr ok, h⟩))

theorem affordable_iff {z b : Nat} (hz : z ≤ b) (v : Value) :
    (z : Value) + v ≤ (b : Value) ↔ v ≤ ((b - z : Nat) : Value) := by
  induction v using WithTop.recTopCoe with
  | top => simp
  | coe n =>
    change ((z + n : Nat) : WithTop Nat) ≤ ((b : Nat) : WithTop Nat) ↔
      (n : WithTop Nat) ≤ ((b - z : Nat) : WithTop Nat)
    constructor
    · intro h
      have hn : z + n ≤ b := WithTop.coe_le_coe.mp h
      exact WithTop.coe_le_coe.mpr (show n ≤ b - z by omega)
    · intro h
      have hn : n ≤ b - z := WithTop.coe_le_coe.mp h
      exact WithTop.coe_le_coe.mpr (show z + n ≤ b by omega)

theorem scalar_cut_child {d : Q → Value} (lower : Lower S d) {q : Q} (r : S.Rule q)
    (hr : r ∈ S.choices q) {z b : Nat} (over : ¬ (z : Value) + d q ≤ (b : Value))
    (ok : z + S.localCost r ≤ b) :
    ∃ i, ¬ ((z + S.weight r i : Nat) : Value) + d (S.target r i) ≤ (b : Value) := by
  have hz : z ≤ b := by omega
  obtain ⟨i, hi⟩ := cut_child S lower r hr (fun h => over ((affordable_iff hz _).2 h)) (by omega)
  refine ⟨i, fun h => hi ((affordable_iff hz _).1 ?_)⟩
  rw [← add_assoc]
  exact h

theorem layer_antitone {h k : Nat} (le : h ≤ k) (q : Q) : layer S k q ≤ layer S h q := by
  by_cases e : layer S h q = ⊤
  · simp [e]
  obtain ⟨b, eb⟩ := WithTop.ne_top_iff_exists.mp e
  obtain ⟨t, hc, hh⟩ := (layer_le_iff S h q b).1 eb.symm.le
  exact ((layer_le_iff S k q b).2 ⟨t, hc, hh.trans le⟩).trans eb.le

/-- A layer cell retains the first round at which its current value was reached. -/
structure Cell where
  value : Value
  first : Nat
  deriving DecidableEq

def Cell.advance (old : Cell) (next : Value) (round : Nat) : Cell :=
  ⟨next, if old.value = next then old.first else round⟩

private def nextLayer {n : Nat} (index : Q ≃ Fin n) (round : Nat)
    (prev : Vector Cell n) : Vector Cell n :=
  Vector.ofFn fun i =>
    let next := update S (fun p => prev[index p].value) (index.symm i)
    prev[i].advance next round

/-- Iterate forward with a shared vector per round. A changed cell records
the first round of its new value. -/
def table {n : Nat} (index : Q ≃ Fin n) (h : Nat) : Vector Cell n :=
  Nat.foldTR h (fun i _ prev => nextLayer S index (i + 1) prev) (Vector.replicate n ⟨⊤, 0⟩)

private theorem table_zero {n : Nat} (index : Q ≃ Fin n) :
    table S index 0 = Vector.replicate n ⟨⊤, 0⟩ := by
  simp [table, ← Nat.fold_eq_foldTR]

private theorem table_succ {n : Nat} (index : Q ≃ Fin n) (h : Nat) :
    table S index (h + 1) = nextLayer S index (h + 1) (table S index h) := by
  simp only [table, ← Nat.fold_eq_foldTR, Nat.fold_succ]

theorem table_value {n : Nat} (index : Q ≃ Fin n) (h : Nat) (q : Q) :
    (table S index h)[index q].value = layer S h q := by
  induction h generalizing q with
  | zero => simp [table_zero, layer]
  | succ h ih =>
    simp [table_succ, nextLayer, Cell.advance, layer]
    apply congrArg (fun f => update S f q)
    exact funext ih

private theorem table_step {n : Nat} (index : Q ≃ Fin n) (h : Nat) (q : Q) :
    (table S index (h+1))[index q] = (table S index h)[index q].advance (layer S (h+1) q) (h+1) := by
  simp [table_succ, nextLayer, layer]
  congr 1
  apply congrArg (fun f => update S f q)
  exact funext (table_value S index h)

theorem table_stamp {n : Nat} (index : Q ≃ Fin n) (h : Nat) (q : Q) :
    let first := (table S index h)[index q].first
    layer S first q = layer S h q ∧ ∀ k, layer S k q = layer S h q → first ≤ k := by
  induction h with
  | zero => simp [table_zero, layer]
  | succ h ih =>
    rw [table_step]
    simp only [Cell.advance, table_value]
    by_cases e : layer S h q = layer S (h + 1) q
    · simp only [if_pos e]
      exact ⟨ih.1.trans e, fun k eq => ih.2 k (eq.trans e.symm)⟩
    · simp only [if_neg e, true_and]
      intro k ek
      by_contra! lt
      have earlier := layer_antitone S (Nat.le_of_lt_succ lt) q
      exact e (le_antisymm (earlier.trans ek.le) (layer_antitone S (Nat.le_succ _) q))

theorem table_optimum [Fintype Q] {n : Nat} (index : Q ≃ Fin n) (q : Q) :
    (table S index n)[index q].value = optimum S q := by
  rw [table_value]
  apply layer_eq_optimum
  simpa using (Fintype.card_congr index).le

/-- Compute one indexed table and retain its completed values for lookup. -/
@[macro_inline] def computed {n : Nat} (index : Q ≃ Fin n) : Q → Value :=
  let values := table S index n
  fun q => values[index q].value

theorem computed_eq [Fintype Q] {n : Nat} (index : Q ≃ Fin n) (q : Q) :
    computed S index q = optimum S q :=
  table_optimum S index q

theorem table_firstFinal [Fintype Q] {n : Nat} (index : Q ≃ Fin n) (q : Q) :
    (table S index n)[index q].first = firstFinal S q := by
  have E := (table_value S index n q).symm.trans (table_optimum S index q)
  have H := table_stamp S index n q
  by_cases hf : optimum S q = ⊤
  · have zero := H.2 0 (E.trans hf).symm
    simpa [firstFinal, hf] using Nat.eq_zero_of_le_zero zero
  exact le_antisymm (H.2 _ ((firstFinal_spec S hf).trans E.symm)) (firstFinal_min S hf (H.1.trans E))

/-- Strict predecessor counts in a materialized final table. -/
def rankTable [Fintype Q] {n : Nat} (index : Q ≃ Fin n) (rows : Vector Cell n) : Vector Nat n :=
  Vector.ofFn fun i => (Finset.univ.filter fun p : Q =>
    rows[index p].value < rows[i].value ∨ rows[index p].value = rows[i].value ∧
      rows[index p].first < rows[i].first).card

theorem rankTable_correct [Fintype Q] {n : Nat} (index : Q ≃ Fin n) (q : Q) :
    (rankTable index (table S index n))[index q] = rank S q := by
  classical
  simp [rankTable, rank, predecessors, Earlier]
  apply congrArg Finset.card
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have vp := table_optimum S index p
  have vq := table_optimum S index q
  have fp := table_firstFinal S index p
  have fq := table_firstFinal S index q
  simp at vp vq fp fq
  rw [vp, vq, fp, fq]

/-- Compact external certificate. A rule index refers to the literal enumeration
at that control. An infinite control needs no selected rule. -/
structure Packet (n : Nat) where
  values : Vector Value n
  ranks : Vector Nat n
  choices : Vector Nat n

namespace Packet

variable {n : Nat} (index : Q ≃ Fin n) (pkt : Packet n)

def value (q : Q) : Value := pkt.values[index q]
def rank (q : Q) : Nat := pkt.ranks[index q]
def choice (q : Q) : Nat := pkt.choices[index q]

end Packet

private def suitable (d : Q → Value) (ranks : Q → Nat) (q : Q) (r : S.Rule q) : Bool :=
  decide (ruleValue S r d ≤ d q ∧ ∀ i, ranks (S.target r i) < ranks q)

/-- Check the lower bounds and the designated finite winner in one pass over
the literal rule list. The marked rule's value is shared by both comparisons. -/
private def checkSelected (d : Q → Value) (ranks : Q → Nat) (q : Q) :
    List (S.Rule q) → Nat → Bool
  | [], _ => false
  | r :: rs, 0 =>
    let value := ruleValue S r d
    decide (d q ≤ value ∧ value ≤ d q ∧ ∀ i, ranks (S.target r i) < ranks q) &&
      rs.all (fun s => decide (d q ≤ ruleValue S s d))
  | r :: rs, i + 1 => decide (d q ≤ ruleValue S r d) && checkSelected d ranks q rs i

private theorem checkSelected_spec (d : Q → Value) (ranks : Q → Nat) (q : Q)
    (rs : List (S.Rule q)) (i : Nat) :
    checkSelected S d ranks q rs i = (rs.all (fun r => decide (d q ≤ ruleValue S r d)) &&
      (rs[i]?).any (suitable S d ranks q)) := by
  induction rs generalizing i with
  | nil => simp [checkSelected]
  | cons r rs ih =>
    cases i with
    | zero => simp [checkSelected, suitable, Bool.and_assoc, Bool.and_left_comm, Bool.and_comm]
    | succ i => simp [checkSelected, ih, Bool.and_assoc]

/-- The checker reads just the packet and the input system. -/
def checkAt {n : Nat} (index : Q ≃ Fin n) (pkt : Packet n) (q : Q) : Bool :=
  let rs := S.choices q
  if pkt.value index q = ⊤ then
    rs.all (fun r => decide (pkt.value index q ≤ ruleValue S r (pkt.value index)))
  else checkSelected S (pkt.value index) (pkt.rank index) q rs (pkt.choice index q)

def check {n : Nat} (index : Q ≃ Fin n) (pkt : Packet n) : Bool :=
  decide (∀ i : Fin n, checkAt S index pkt (index.symm i) = true)

private theorem checkAt_spec {n : Nat} (index : Q ≃ Fin n) (pkt : Packet n) (q : Q) :
    checkAt S index pkt q = true ↔
      (∀ r ∈ S.choices q, pkt.value index q ≤ ruleValue S r (pkt.value index)) ∧
      (pkt.value index q = ⊤ ∨ ∃ r, (S.choices q)[pkt.choice index q]? = some r ∧
        suitable S (pkt.value index) (pkt.rank index) q r = true) := by
  by_cases h : pkt.value index q = ⊤ <;> simp [checkAt, h, checkSelected_spec, Option.any_eq_true]

private theorem all_checked {n : Nat} {index : Q ≃ Fin n} {pkt : Packet n}
    (h : check S index pkt = true) (q : Q) : checkAt S index pkt q = true := by
  simpa using (of_decide_eq_true h : ∀ i : Fin n, checkAt S index pkt (index.symm i) = true) (index q)

private theorem chosen_spec {n : Nat} {index : Q ≃ Fin n} {pkt : Packet n}
    (h : check S index pkt = true) (q : Q) (hq : pkt.value index q ≠ ⊤) :
    ∃ r, (S.choices q)[pkt.choice index q]? = some r ∧
      suitable S (pkt.value index) (pkt.rank index) q r = true :=
  ((checkAt_spec S index pkt q).1 (all_checked S h q)).2.resolve_left hq

private def chosenRule {n : Nat} {index : Q ≃ Fin n} {pkt : Packet n}
    (h : check S index pkt = true) (q : Q) (hq : pkt.value index q ≠ ⊤) :
    {r : S.Rule q // r ∈ S.choices q ∧ suitable S (pkt.value index) (pkt.rank index) q r = true} := by
  have ex := chosen_spec S h q hq
  have inBounds : pkt.choice index q < (S.choices q).length := by
    obtain ⟨r, er, _⟩ := ex
    exact List.getElem?_eq_some_iff.mp er |>.choose
  refine ⟨(S.choices q)[pkt.choice index q], List.getElem_mem _, ?_⟩
  obtain ⟨r, er, good⟩ := ex
  rw [List.getElem?_eq_getElem inBounds, Option.some.injEq] at er
  exact er ▸ good

/-- A verified packet reconstructs the selected typed rule at each finite query. -/
def certificateOfCheck {n : Nat} {index : Q ≃ Fin n} {pkt : Packet n}
    (h : check S index pkt = true) : Certificate S (pkt.value index) where
  lower q := ((checkAt_spec S index pkt q).1 (all_checked S h q)).1
  rank := pkt.rank index
  select q hq := (chosenRule S h q hq).val
  listed q hq := (chosenRule S h q hq).property.1
  upper q hq := (of_decide_eq_true (chosenRule S h q hq).property.2).1
  decrease q hq := (of_decide_eq_true (chosenRule S h q hq).property.2).2

/-- The final values, first-final stamps and compressed integer ranks are
materialized before rules are scanned. Every selected list offset is cached. -/
def produce [Fintype Q] {n : Nat} (index : Q ≃ Fin n) : Packet n :=
  let rows := table S index n
  let values := rows.map Cell.value
  let ranks := rankTable index rows
  let choices := Vector.ofFn fun i =>
    let q := index.symm i
    (S.choices q).findIdx (suitable S (fun p => values[index p]) (fun p => ranks[index p]) q)
  ⟨values, ranks, choices⟩

theorem produce_value [Fintype Q] {n : Nat} (index : Q ≃ Fin n) (q : Q) :
    (produce S index).value index q = optimum S q := by
  have h := table_optimum S index q
  simpa [produce, Packet.value] using h

theorem produce_rank [Fintype Q] {n : Nat} (index : Q ≃ Fin n) (q : Q) :
    (produce S index).rank index q = rank S q :=
  rankTable_correct S index q

private theorem produce_choice [Fintype Q] {n : Nat} (index : Q ≃ Fin n) (q : Q) :
    (produce S index).choice index q = (S.choices q).findIdx
      (suitable S ((produce S index).value index) ((produce S index).rank index) q) := by
  let f := fun p => (S.choices p).findIdx
    (suitable S ((produce S index).value index) ((produce S index).rank index) p)
  change (Vector.ofFn (fun i => f (index.symm i)))[index q] = f q
  simp

theorem produce_checked [Fintype Q] {n : Nat} (index : Q ≃ Fin n) :
    check S index (produce S index) = true := by
  apply decide_eq_true
  intro i
  let q := index.symm i
  apply (checkAt_spec S index _ q).2
  rw [funext (produce_value S index), funext (produce_rank S index)]
  refine ⟨(optimum_lower S) q, ?_⟩
  by_cases hf : optimum S q = ⊤
  · exact Or.inl hf
  apply Or.inr
  obtain ⟨r, listed, hu, hd⟩ := exists_ranked_rule S q hf
  have ex : ∃ r ∈ S.choices q, suitable S (optimum S) (rank S) q r = true :=
    ⟨r, listed, decide_eq_true ⟨hu, fun j => rank_strict S (hd j)⟩⟩
  rw [produce_choice, funext (produce_value S index), funext (produce_rank S index)]
  have inBounds := List.findIdx_lt_length_of_exists ex
  exact ⟨_, List.getElem?_eq_getElem inBounds, List.findIdx_getElem⟩

/-- Every accepting certificate exactly decides a scalar-offset cap, producing
the same typed rule tree used by the upper-bound proof. -/
theorem Certificate.scalar_iff {d : Q → Value} (c : Certificate S d) (q : Q) (z b : Nat) :
    (z : Value) + d q ≤ (b : Value) ↔ ∃ t : Tree S q, z + t.cost S ≤ b := by
  constructor
  · intro ok
    have hf : d q ≠ ⊤ := by intro e; simp [e] at ok
    refine ⟨c.witness S q hf, ?_⟩
    rw [← c.witness_cost S q hf] at ok
    exact WithTop.coe_le_coe.mp ok
  · rintro ⟨t, ht⟩
    exact (add_le_add_right (lower_sound S c.lower t) _).trans (WithTop.coe_le_coe.mpr ht)

theorem Certificate.exact {d : Q → Value} (c : Certificate S d) (q : Q) : d q = optimum S q := by
  apply le_antisymm
  · by_cases hf : optimum S q = ⊤
    · simp [hf]
    obtain ⟨t, e⟩ := optimum_attained S hf
    exact (lower_sound S c.lower t).trans e.le
  · by_cases hf : d q = ⊤
    · simp [hf]
    exact (optimum_le S q _).trans (c.witness_cost S q hf).le

theorem optimum_fixed_point : update S (optimum S) = optimum S := by
  funext q
  apply le_antisymm
  · by_cases h : optimum S q = ⊤
    · simp [h]
    obtain ⟨r, hr, hu, _⟩ := exists_ranked_rule S q h
    exact (update_le_rule S hr _).trans hu
  · by_cases h : update S (optimum S) q = ⊤
    · simp [h]
    obtain ⟨b, eb⟩ := WithTop.ne_top_iff_exists.mp h
    obtain ⟨r, hr, hu⟩ := (update_le_coe_iff S).1 eb.symm.le
    exact ((optimum_lower S q r hr).trans hu).trans eb.le

/-- Every accepted packet labels each control with its finite-tree optimum,
including controls labelled infinity. -/
theorem checked_value {n : Nat} {index : Q ≃ Fin n} {pkt : Packet n}
    (h : check S index pkt = true) (q : Q) : pkt.value index q = optimum S q :=
  (certificateOfCheck S h).exact S q

/-- The selected witness decreases its integer rank along every actual branch. -/
def Tree.Descending (rank : Q → Nat) {q : Q} (t : Tree S q) : Prop :=
  match t with
  | .step r _ ts => ∀ i, rank (S.target r i) < rank q ∧ (ts i).Descending rank

theorem Below.descending {a b : Q} {x : Tree S a} {y : Tree S b} (h : Below S x y)
    {ranks : Q → Nat} (hy : y.Descending S ranks) :
    x.Descending S ranks ∧ ranks a < ranks b := by
  induction h with
  | child listed ts i => exact ⟨(hy i).2, (hy i).1⟩
  | trans _ _ ih ih' =>
    obtain ⟨hm, lt⟩ := ih' hy
    obtain ⟨hx, lt'⟩ := ih hm
    exact ⟨hx, lt'.trans lt⟩

theorem Certificate.witness_descending {d : Q → Value} (c : Certificate S d) (q : Q)
    (hq : d q ≠ ⊤) : (c.witness S q hq).Descending S c.rank := by
  rw [Certificate.witness]
  intro i
  exact ⟨c.decrease q hq i, c.witness_descending _ (finite_child S hq (c.upper q hq) i)⟩
termination_by c.rank q
decreasing_by apply c.decrease

/-- Every finite tree admits a branch-simple replacement within its original cap. -/
theorem compress_tree [Fintype Q] {q : Q} (t : Tree S q) :
    ∃ t' : Tree S q, t'.cost S ≤ t.cost S ∧ t'.height S ≤ Fintype.card Q ∧
      t'.Descending S (rank S) := by
  let c := optimalCertificate S
  have h : optimum S q ≠ ⊤ := (optimum_eq_top_iff S q).not.mpr (by simp [Nonempty.intro t])
  refine ⟨c.witness S q h, ?_, (c.witness_height S q h).trans (rank_lt_card S q),
    c.witness_descending S q h⟩
  apply WithTop.coe_le_coe.mp
  exact (c.witness_cost S q h).le.trans (optimum_le S q t)

/-- Bounding all listed local costs and all their increments bounds the requirement
by the branch height times the per-node bound, also when the bound is zero. -/
theorem Tree.cost_le_height_mul {q : Q} (t : Tree S q) (b : Nat)
    (bounds : ∀ p (r : S.Rule p), r ∈ S.choices p →
      S.localCost r ≤ b ∧ ∀ i, S.weight r i ≤ b) : t.cost S ≤ t.height S * b := by
  induction t with
  | step r listed ts ih =>
    obtain ⟨hl, he⟩ := bounds _ r listed
    apply (cost_le_iff S).2
    change _ ≤ ((_ + 1) * b) ∧ _
    rw [Nat.add_one_mul]
    refine ⟨hl.trans (Nat.le_add_left _ _), fun i => ?_⟩
    have hle := Nat.mul_le_mul_right b (Nat.le_of_lt_succ (child_height_lt S listed ts i))
    change S.weight r i + (ts i).cost S ≤ (_ + 1) * b
    rw [Nat.add_one_mul, Nat.add_comm (S.weight r i)]
    exact Nat.add_le_add ((ih i).trans hle) (he i)

theorem optimum_le_card_mul [Fintype Q] {q : Q} (hq : optimum S q ≠ ⊤) (b : Nat)
    (bounds : ∀ p (r : S.Rule p), r ∈ S.choices p →
      S.localCost r ≤ b ∧ ∀ i, S.weight r i ≤ b) :
    optimum S q ≤ ((Fintype.card Q * b : Nat) : Value) := by
  obtain ⟨t, e, hh⟩ := bounded_optimal_tree S q hq
  exact e.ge.trans (WithTop.coe_le_coe.mpr ((t.cost_le_height_mul S b bounds).trans
    (Nat.mul_le_mul_right b hh)))

end Minerva.Transition.WeightedFiniteDerivation

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.Below.bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.Below.bounds

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.Below.descending' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.Below.descending

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.Certificate.exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.Certificate.exact

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.Certificate.scalar_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.Certificate.scalar_iff

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.Certificate.witness_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.Certificate.witness_cost

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.Certificate.witness_descending' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.Certificate.witness_descending

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.Certificate.witness_height' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.Certificate.witness_height

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.Context.fill_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.Context.fill_mono

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.Earlier.irrefl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.Earlier.irrefl

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.Earlier.trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.Earlier.trans

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.Tree.cost_le_height_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.Tree.cost_le_height_mul

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.affordable_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.affordable_iff

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.bounded_optimal_tree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.bounded_optimal_tree

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.checked_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.checked_value

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.child_cost_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.child_cost_le

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.child_height_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.child_height_lt

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.compress_tree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.compress_tree

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.computed_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.computed_eq

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.cost_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.cost_le_iff

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.cut_child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.cut_child

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.exists_final_layer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.exists_final_layer

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.exists_ranked_rule' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.exists_ranked_rule

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.firstFinal_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.firstFinal_min

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.firstFinal_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.firstFinal_spec

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.height_le_succ_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.height_le_succ_iff

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.layer_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.layer_antitone

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.layer_eq_optimum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.layer_eq_optimum

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.layer_ge_optimum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.layer_ge_optimum

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.layer_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.layer_le_iff

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.lower_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.lower_sound

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.optimum_attained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.optimum_attained

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.optimum_eq_top_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.optimum_eq_top_iff

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.optimum_fixed_point' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.optimum_fixed_point

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.optimum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.optimum_le

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.optimum_le_card_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.optimum_le_card_mul

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.optimum_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.optimum_lower

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.produce_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.produce_checked

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.produce_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.produce_rank

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.produce_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.produce_value

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.rankTable_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.rankTable_correct

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.rank_lt_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.rank_lt_card

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.rank_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.rank_strict

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.ruleValue_eq_top_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.ruleValue_eq_top_iff

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.ruleValue_le_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.ruleValue_le_iff

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.ruleValue_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.ruleValue_mono

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.scalar_cut_child' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.scalar_cut_child

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.table_firstFinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.table_firstFinal

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.table_optimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.table_optimum

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.table_stamp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.table_stamp

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.table_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.table_value

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.transplant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.transplant

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.update_le_coe_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.update_le_coe_iff

/-- info: 'Minerva.Transition.WeightedFiniteDerivation.update_le_rule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.WeightedFiniteDerivation.update_le_rule
