import Minerva.Transition.ComparisonGraph

set_option autoImplicit false

/-!
# Comparison-graph pins

Each pin names its alphabet (`Unit`), its initial pair and its step functions. A bounded
statement below is equality of outcomes on every word of length at most the stated bound,
and no more.

* `outputChain_sharp`: a three-node chain whose last node alone has unequal observations.
  The word of length 2 separates; every word of length at most 1 agrees; `N = 3`. So the
  output bound `N - 1` is attained.
* `errorChain_sharp`: a three-node chain whose last node enables the label on the candidate
  only. The word of length 3 separates; every word of length at most 2 agrees. So the bound
  `N` is attained and agreement through `N - 1` does not promote.
* `oneNode_sharp`: one node, a label enabled on the candidate only; witness length 1.
* `invariant_without_graph`: two equal countdowns. The invariant `c = r` gives agreement on
  all words from every `(n, n)`; an exact graph whose domain holds `(n, n)` has at least
  `n + 1` nodes, so no finite exact graph covers the family.
* `spurious_pin`: a merged graph that breaks R2. Its abstract run reaches a node with
  `b = true` by a word with no joint run, while a `SafeInv` gives agreement on all words.
-/

namespace Minerva.Transition.ComparisonGraph.Examples

open WordTesting

/-! ## Chains with three nodes -/

/-- The chain step `0 → 1 → 2`; node 2 refuses. -/
def chainNext (i : Fin 3) (_ : Unit) : Option (Fin 3) :=
  if i = 0 then some 1 else if i = 1 then some 2 else none

/-- Candidate of the output chain: node 2 observes 1. -/
def outC : Automaton (Fin 3) Unit Nat := ⟨chainNext, fun i => if i = 2 then 1 else 0⟩

/-- Reference of both chains: every node observes 0. -/
def chainR : Automaton (Fin 3) Unit Nat := ⟨chainNext, fun _ => 0⟩

/-- The output chain graph on the diagonal. -/
def outGraph : ExactAbs outC chainR (Fin 3) where
  dom p := p.1 = p.2
  closed := by decide
  alpha p := p.1
  b q := decide (q = 2)
  k q _ := if q = 2 then .stop else .go
  t q a := chainNext q a
  out_bad := by decide
  kind_eq := by decide
  succ_eq := by decide

/-- Every node of a three-node graph is reachable when each has a word. -/
theorem reachCard_eq_three {k : Fin 3 → Unit → Kind} {t : Fin 3 → Unit → Option (Fin 3)}
    (all : ∀ q, Reach k t 0 q) : reachCard k t 0 = 3 := by
  unfold reachCard
  rw [Fintype.card_congr (Equiv.subtypeUnivEquiv all), Fintype.card_fin]

theorem outGraph_reachCard : reachCard outGraph.k outGraph.t (outGraph.alpha (0, 0)) = 3 :=
  reachCard_eq_three fun q => by
    fin_cases q
    exacts [⟨[], by decide⟩, ⟨[()], by decide⟩, ⟨[(), ()], by decide⟩]

theorem words_le_one {P : List Unit → Prop} (nil : P []) (one : P [()]) :
    ∀ w : List Unit, w.length ≤ 1 → P w
  | [], _ => nil
  | [()], _ => one
  | _ :: _ :: _, h => absurd h (by simp)

theorem words_le_two {P : List Unit → Prop} (nil : P []) (one : P [()]) (two : P [(), ()]) :
    ∀ w : List Unit, w.length ≤ 2 → P w
  | [], _ => nil
  | [()], _ => one
  | [(), ()], _ => two
  | _ :: _ :: _ :: _, h => absurd h (by simp)

/-- Pin: the output witness has length `N - 1 = 2` and no shorter word separates. -/
theorem outputChain_sharp :
    reachCard outGraph.k outGraph.t (outGraph.alpha (0, 0)) = 3 ∧
      ¬ Agree outC chainR (0, 0) [(), ()] ∧
      ∀ w : List Unit, w.length ≤ 1 → Agree outC chainR (0, 0) w :=
  ⟨outGraph_reachCard, by decide, words_le_one (by decide) (by decide)⟩

/-- Candidate of the enabledness chain: node 2 loops. -/
def errC : Automaton (Fin 3) Unit Nat :=
  ⟨fun i a => if i = 2 then some 2 else chainNext i a, fun _ => 0⟩

/-- The enabledness chain graph on the diagonal. -/
def errGraph : ExactAbs errC chainR (Fin 3) where
  dom p := p.1 = p.2
  closed := by decide
  alpha p := p.1
  b _ := false
  k q _ := if q = 2 then .error else .go
  t q a := chainNext q a
  out_bad := by decide
  kind_eq := by decide
  succ_eq := by decide

/-- Pin: the enabledness witness has length `N = 3` and no shorter word separates. -/
theorem errorChain_sharp :
    reachCard errGraph.k errGraph.t (errGraph.alpha (0, 0)) = 3 ∧
      ¬ Agree errC chainR (0, 0) [(), (), ()] ∧
      ∀ w : List Unit, w.length ≤ 2 → Agree errC chainR (0, 0) w :=
  ⟨reachCard_eq_three fun q => by
      fin_cases q
      exacts [⟨[], by decide⟩, ⟨[()], by decide⟩, ⟨[(), ()], by decide⟩],
    by decide, words_le_two (by decide) (by decide) (by decide)⟩

/-! ## One node -/

/-- The candidate steps on `()`; the reference refuses. -/
def oneC : Automaton Unit Unit Nat := ⟨fun _ _ => some (), fun _ => 0⟩

def oneR : Automaton Unit Unit Nat := ⟨fun _ _ => none, fun _ => 0⟩

def oneGraph : ExactAbs oneC oneR Unit where
  dom _ := True
  closed := by decide
  alpha _ := ()
  b _ := false
  k _ _ := .error
  t _ _ := none
  out_bad := by decide
  kind_eq := by decide
  succ_eq := by decide

/-- Pin: one node, witness length 1. -/
theorem oneNode_sharp :
    Fintype.card Unit = 1 ∧ ¬ Agree oneC oneR ((), ()) [()] ∧ Agree oneC oneR ((), ()) [] :=
  ⟨rfl, by decide, by decide⟩

/-! ## An invariant with no finite exact graph -/

/-- A countdown: `n + 1` steps to `n`; `0` refuses. -/
def countdown : Automaton Nat Unit Nat :=
  ⟨fun n _ => match n with | 0 => none | n + 1 => some n, fun _ => 0⟩

def diagonal : SafeInv countdown countdown where
  rel c r := c = r
  out_eq _ _ _ := rfl
  enabled c r _ h := by subst h; exact Iff.rfl
  step c r _ c' r' h hc hr := by
    subst h
    exact Option.some.inj (hc.symm.trans hr)

theorem prun_countdown : ∀ m n : Nat, m ≤ n →
    prun countdown countdown (n, n) (List.replicate m ()) = some (n - m, n - m)
  | 0, n, _ => rfl
  | m + 1, n + 1, h => by
      rw [List.replicate_succ, prun_cons_go (c' := n) (r' := n) _ rfl rfl,
        prun_countdown m n (by omega)]
      simp

/-- An exact graph whose domain holds `(n, n)` has at least `n + 1` nodes. -/
theorem card_ge {Q : Type} [Fintype Q] (G : ExactAbs countdown countdown Q) (n : Nat)
    (hn : G.dom (n, n)) : n + 1 ≤ Fintype.card Q := by
  have mem : ∀ i, i ≤ n → G.dom (i, i) := fun i hi => by
    have := prun_countdown (n - i) n (by omega)
    rw [show n - (n - i) = i by omega] at this
    exact G.prun_dom _ hn this
  have img : ∀ i, i ≤ n →
      apath G.k G.t (G.alpha (i, i)) (List.replicate i ()) = some (G.alpha (0, 0)) := by
    intro i hi
    rw [← G.map_alpha_prun _ _ (mem i hi), prun_countdown i i le_rfl, Nat.sub_self]
    rfl
  let f : Fin (n + 1) → Q := fun i => G.alpha (i.val, i.val)
  have inj : Function.Injective f := by
    intro i j same
    by_contra ne
    have key : ∀ i j : Nat, i < j → j ≤ n → G.alpha (i, i) = G.alpha (j, j) → False := by
      intro i j lt hj same
      have hj' := mem j hj
      have walk := G.map_alpha_prun (List.replicate i ()) (j, j) hj'
      rw [prun_countdown i j lt.le, ← same, img i (by omega)] at walk
      have eq := Option.some.inj walk
      have stop := G.kind_eq (0, 0) (mem 0 (Nat.zero_le _)) ()
      have go := G.kind_eq (j - i, j - i) (G.prun_dom _ hj' (prun_countdown i j lt.le)) ()
      rw [eq] at go
      obtain ⟨d, hd⟩ : ∃ d, j - i = d + 1 := ⟨j - i - 1, by omega⟩
      rw [hd] at go
      rw [go] at stop
      exact absurd stop (by simp [kind, countdown])
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne ne) with lt | gt
    · exact key _ _ lt (by omega) same
    · exact key _ _ gt (by omega) same.symm
  simpa using Fintype.card_le_of_injective f inj

/-- Pin: the invariant covers every `(n, n)`; no finite exact graph does. -/
theorem invariant_without_graph :
    (∀ n w, Agree countdown countdown (n, n) w) ∧
      ∀ (Q : Type) [Fintype Q] (G : ExactAbs countdown countdown Q), ¬ ∀ n, G.dom (n, n) :=
  ⟨fun n w => diagonal.agreeAll w n n rfl, fun Q _ G all =>
    absurd (card_ge G _ (all (Fintype.card Q))) (by omega)⟩

/-! ## A spurious merged graph -/

/-- `0 → 1` and `2 → 3`; nodes 1 and 3 refuse. -/
def splitNext (i : Fin 4) (_ : Unit) : Option (Fin 4) :=
  if i = 0 then some 1 else if i = 2 then some 3 else none

/-- Candidate: node 3 observes 1. Node 3 is not reachable from 0. -/
def splitC : Automaton (Fin 4) Unit Nat := ⟨splitNext, fun i => if i = 3 then 1 else 0⟩

def splitR : Automaton (Fin 4) Unit Nat := ⟨splitNext, fun _ => 0⟩

/-- The merge: nodes 1 and 2 share abstract node 1. -/
def mergeAlpha (p : Fin 4 × Fin 4) : Fin 3 :=
  if p.1 = 0 then 0 else if p.1 = 3 then 2 else 1

def mergeB (q : Fin 3) : Bool := decide (q = 2)

def mergeK (q : Fin 3) (_ : Unit) : Kind := if q = 2 then .stop else .go

def mergeT (q : Fin 3) (_ : Unit) : Option (Fin 3) :=
  if q = 0 then some 1 else if q = 1 then some 2 else none

/-- Agreement from `(0, 0)`: the pair stays at nodes 0 and 1. -/
def splitInv : SafeInv splitC splitR where
  rel c r := c = r ∧ (c = 0 ∨ c = 1)
  out_eq := by decide
  enabled := by decide
  step := by decide

/-- Pin: the merge breaks R2 at the diagonal pair `(1, 1)`; its abstract run from `(0, 0)`
reaches a node with `b = true` by `[(), ()]`, which has no joint run; all words agree. -/
theorem spurious_pin :
    mergeK (mergeAlpha (1, 1)) () ≠ kind splitC splitR (1, 1) () ∧
      apath mergeK mergeT (mergeAlpha (0, 0)) [(), ()] = some 2 ∧ mergeB 2 = true ∧
      prun splitC splitR (0, 0) [(), ()] = none ∧
      ∀ w, Agree splitC splitR (0, 0) w :=
  ⟨by decide, by decide, rfl, by decide,
    fun w => splitInv.agreeAll w 0 0 ⟨rfl, Or.inl rfl⟩⟩

end Minerva.Transition.ComparisonGraph.Examples

/-! ## Axiom guards -/

/-- info: 'Minerva.Transition.ComparisonGraph.Examples.outputChain_sharp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ComparisonGraph.Examples.outputChain_sharp

/-- info: 'Minerva.Transition.ComparisonGraph.Examples.errorChain_sharp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ComparisonGraph.Examples.errorChain_sharp

/-- info: 'Minerva.Transition.ComparisonGraph.Examples.oneNode_sharp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ComparisonGraph.Examples.oneNode_sharp

/-- info: 'Minerva.Transition.ComparisonGraph.Examples.card_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ComparisonGraph.Examples.card_ge

/-- info: 'Minerva.Transition.ComparisonGraph.Examples.invariant_without_graph' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ComparisonGraph.Examples.invariant_without_graph

/-- info: 'Minerva.Transition.ComparisonGraph.Examples.spurious_pin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ComparisonGraph.Examples.spurious_pin

/-- info: 'Minerva.Transition.ComparisonGraph.Examples.outGraph_reachCard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ComparisonGraph.Examples.outGraph_reachCard

/-- info: 'Minerva.Transition.ComparisonGraph.Examples.prun_countdown' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ComparisonGraph.Examples.prun_countdown

/-- info: 'Minerva.Transition.ComparisonGraph.Examples.reachCard_eq_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ComparisonGraph.Examples.reachCard_eq_three

/-- info: 'Minerva.Transition.ComparisonGraph.Examples.words_le_one' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ComparisonGraph.Examples.words_le_one

/-- info: 'Minerva.Transition.ComparisonGraph.Examples.words_le_two' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ComparisonGraph.Examples.words_le_two
