import Minerva.Transition.FiniteRuleSearch
import Minerva.Transition.PairedRowBudgetRules
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma

set_option autoImplicit false

/-!
# Certifying search at a fixed priced-row budget

The search closes over the rule dependencies of the supplied goal. It builds
a finite typed client from a winning derivation or certifies that every rule
at a listed losing goal has a losing child.
-/

namespace Minerva.Transition.PairedRowBudget

open Minerva.Transition.TypedExitTesting (Interface Client Ending)
open Minerva.Transition.PairedRowSpend (Pricing Runs signed_iff_priced)

universe i u
variable {I : Interface.{i}} {v : I.View} {p : Pricing I} {b : Nat}

private def pad : {d : Nat} → {v : I.View} → Client I d v →
    (height : Nat) → d ≤ height → Client I height v
  | _, _, .halt pass, _, _ => .halt pass
  | _, _, .act _ _, 0, le => False.elim (by omega)
  | _, _, .act a branch, height + 1, le =>
    .act a fun r => pad (branch r) height (Nat.le_of_succ_le_succ le)

private theorem runs_pad_iff {d : Nat} (c : Client I d v) (height : Nat)
    (le : d ≤ height) (s : I.State v) (e : Ending I.Terminal) (k : Nat) :
    Runs p (pad c height le) s e k ↔ Runs p c s e k := by
  induction c generalizing height k with
  | halt pass => rfl
  | act a branch ih =>
    cases height with
    | zero => omega
    | succ height =>
      simp only [pad, Runs]
      constructor
      · rintro (term | ⟨r, t, inc, rest, row, tail, rfl⟩)
        · exact Or.inl term
        · exact Or.inr ⟨r, t, inc, rest, row, (ih r height _ t rest).1 tail, rfl⟩
      · rintro (term | ⟨r, t, inc, rest, row, tail, rfl⟩)
        · exact Or.inl term
        · exact Or.inr ⟨r, t, inc, rest, row, (ih r height _ t rest).2 tail, rfl⟩

private theorem fits_pad {g : Goal I b v} {conv : I.Terminal → Bool} {d : Nat}
    {c : Client I d v} {height : Nat} (le : d ≤ height)
    (fits : g.Fits p conv c) : g.Fits p conv (pad c height le) := by
  obtain ⟨passes, fails⟩ := (signed_iff_priced p conv ..).1 fits.1
  refine ⟨(signed_iff_priced p conv ..).2 ⟨?_, ?_⟩, ?_⟩
  · intro s pos e k run
    exact passes s pos e k ((runs_pad_iff ..).1 run)
  · intro s neg
    obtain ⟨e, k, run, reject⟩ := fails s neg
    exact ⟨e, k, (runs_pad_iff ..).2 run, reject⟩
  · intro s past reached e rest run
    exact fits.2 s past reached e rest ((runs_pad_iff ..).1 run)

private def widen {d : Nat} (client : Client I d v) (height : Nat) (le : d ≤ height) :
    Client I height v :=
  if equal : d = height then equal ▸ client else pad client height le

private theorem fits_widen {g : Goal I b v} {conv : I.Terminal → Bool} {d height : Nat}
    {c : Client I d v} (le : d ≤ height) (fits : g.Fits p conv c) :
    g.Fits p conv (widen c height le) := by
  unfold widen
  split
  next equal =>
    subst height
    exact fits
  next => exact fits_pad le fits

private def maxDepth {E : Type u} (entries : List E) (depth : E → Nat) : Nat :=
  entries.foldr (fun entry deepest => max (depth entry) deepest) 0

private theorem le_maxDepth {E : Type u} (entries : List E) (depth : E → Nat)
    {entry : E} (mem : entry ∈ entries) : depth entry ≤ maxDepth entries depth := by
  induction entries with
  | nil => simp at mem
  | cons first rest ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · exact le_max_left _ _
    · exact (ih mem).trans (le_max_right _ _)

private abbrev Node (I : Interface.{i}) (b : Nat) := Σ v : I.View, Goal I b v

private def goalData (g : Goal I b v) :
    Finset (I.State v) × Finset (I.State v) × Peaks I b v :=
  (g.positive, g.negative, g.peaks)

private theorem goalData_injective : Function.Injective (goalData (I := I) (b := b) (v := v)) := by
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩ eq
  cases eq
  rfl

variable [viewEq : DecidableEq I.View] [stateEq : ∀ w, DecidableEq (I.State w)]
  [stateHash : ∀ w, Hashable (I.State w)]
  [responseEq : ∀ {w} (a : I.Command w), DecidableEq (I.Response a)]

private abbrev stateFintype (T : Table p) (w : I.View) : Fintype (I.State w) :=
  ⟨(T.states w).toFinset, fun s => List.mem_toFinset.2 (T.allStates s)⟩

private def nodeEq (T : Table p) (b : Nat) : DecidableEq (Node I b) :=
  letI (w : I.View) : Fintype (I.State w) := stateFintype T w
  letI (w : I.View) : DecidableEq (Goal I b w) := goalData_injective.decidableEq
  inferInstance

-- Use the complete state enumeration so hashing agrees with extensional goal equality.
private abbrev nodeHash [Hashable I.View] (T : Table p) (b : Nat) : Hashable (Node I b) where
  hash n :=
    let states := (T.states n.1).map fun s =>
      (decide (s ∈ n.2.positive), decide (s ∈ n.2.negative), (n.2.peaks s).map Fin.val)
    hash (n.1, states)

omit viewEq stateEq stateHash responseEq in
private theorem finiteNodes (T : Table p) (b : Nat) : Finite (Node I b) := by
  classical
  letI : Fintype I.View := ⟨T.views.toFinset, fun w => List.mem_toFinset.2 (T.allViews w)⟩
  letI (w : I.View) : Fintype (I.State w) := stateFintype T w
  letI (w : I.View) : Fintype (Goal I b w) := Fintype.ofInjective _ goalData_injective
  infer_instance

section

variable [responseHash : ∀ {w} (a : I.Command w), Hashable (I.Response a)]

private def arena (T : Table p) (conv : I.Terminal → Bool) (b : Nat) :
    FiniteRuleSearch.Rules.{i,i} (Node I b) where
  Rule n := Rule T conv n.2
  choices n := rules T conv n.2
  premises rule := rule.children

private def firstHalt (g : Goal I b v) : Option {pass : Bool // haltAllowed g pass = true} :=
  if rejects : haltAllowed g false = true then some ⟨false, rejects⟩
  else if accepts : haltAllowed g true = true then some ⟨true, accepts⟩
  else none

/-- A typed client and the two obligations it discharges at the supplied goal. -/
structure Witness (p : Pricing I) (conv : I.Terminal → Bool) (g : Goal I b v) where
  depth : Nat
  client : Client I depth v
  fits : g.Fits p conv client

private def positiveReplies (T : Table p) (g : Goal I b v) (a : I.Command v) :
    Std.HashSet (I.Response a) :=
  Std.HashSet.ofList <| (T.states v).flatMap fun s =>
    if s ∈ g.positive then
      (T.rows s a).filterMap fun row =>
        match row.1 with
        | .inl delivered => some delivered.1
        | .inr _ => none
    else []

omit viewEq stateHash in
private theorem contains_positiveReplies_iff (T : Table p) (g : Goal I b v) (a : I.Command v)
    (r : I.Response a) : (positiveReplies T g a).contains r = true ↔
      ∃ s ∈ g.positive, ∃ t : I.State (I.next r), I.row s a (.inl ⟨r, t⟩) := by
  simp only [positiveReplies, Std.HashSet.contains_ofList, List.contains_iff_mem,
    List.mem_flatMap]
  constructor
  · rintro ⟨s, _, hit⟩
    split at hit
    next hs =>
      obtain ⟨⟨o, inc⟩, listed, reply⟩ := List.mem_filterMap.1 hit
      rcases o with ⟨q, t⟩ | reason
      · change some q = some r at reply
        obtain rfl := Option.some.inj reply
        exact ⟨s, hs, t, (p.project ..).2 ⟨inc, (T.exactRow ..).1 listed⟩⟩
      · contradiction
    next _ => exact (List.not_mem_nil hit).elim
  · rintro ⟨s, hs, t, row⟩
    obtain ⟨inc, priced⟩ := (p.project ..).1 row
    refine ⟨s, T.allStates s, ?_⟩
    rw [if_pos hs]
    exact List.mem_filterMap.2 ⟨(.inl ⟨r, t⟩, inc), (T.exactRow ..).2 priced, rfl⟩

private def passesOutcome (conv : I.Terminal → Bool) {a : I.Command v}
    (choose : I.Response a → Bool) : Outcome a → Bool
  | .inl delivered => choose delivered.1
  | .inr reason => conv reason

private def checkOneAction (T : Table p) (conv : I.Terminal → Bool) (g : Goal I b v)
    (a : I.Command v) (choose : I.Response a → Bool) : Bool :=
  (T.states v).all fun s =>
    (if s ∈ g.positive then
      (T.rows s a).all fun row => passesOutcome conv choose row.1
     else true) &&
    (if s ∈ g.negative then
      (T.rows s a).any fun row => !(passesOutcome conv choose row.1)
     else true)

omit viewEq stateHash in
private theorem fitsOneAction (T : Table p) (conv : I.Terminal → Bool) (g : Goal I b v)
    (a : I.Command v) (affords : affordable T g.peaks a = true)
    (checked : checkOneAction T conv g a (positiveReplies T g a).contains = true) :
    g.Fits p conv (.act a fun r => .halt (depth := 0) ((positiveReplies T g a).contains r)) := by
  let choose := (positiveReplies T g a).contains
  refine ⟨(signed_iff_priced p conv ..).2 ⟨?_, ?_⟩, ?_⟩
  · intro s hs e k run
    have signs := (Bool.and_eq_true_iff.1 ((List.all_eq_true.1 checked) s (T.allStates s))).1
    rw [if_pos hs] at signs
    rcases run with ⟨reason, row, rfl⟩ | ⟨r, t, inc, rest, row, ⟨rfl, rfl⟩, rfl⟩
    · exact (List.all_eq_true.1 signs) (.inr reason, k) ((T.exactRow ..).2 row)
    · exact (contains_positiveReplies_iff T g a r).2 ⟨s, hs, t, (p.project ..).2 ⟨_, row⟩⟩
  · intro s hs
    have signs := (Bool.and_eq_true_iff.1 ((List.all_eq_true.1 checked) s (T.allStates s))).2
    rw [if_pos hs] at signs
    obtain ⟨⟨o, inc⟩, member, failed⟩ := (List.any_eq_true.1 signs)
    have row := (T.exactRow ..).1 member
    have rejected : passesOutcome conv choose o ≠ true := by
      intro pass
      change (!(passesOutcome conv choose o)) = true at failed
      rw [pass] at failed
      cases failed
    rcases o with ⟨r, t⟩ | reason
    · exact ⟨.verdict (choose r), inc + 0, Or.inr ⟨r, t, inc, 0, row, ⟨rfl, rfl⟩, rfl⟩, rejected⟩
    · exact ⟨.source reason, inc, Or.inl ⟨reason, row, rfl⟩, rejected⟩
  · intro s past reached e k run
    have within := (affordable_iff ..).1 affords s past reached
    rcases run with ⟨reason, row, rfl⟩ | ⟨r, t, inc, rest, row, ⟨_, rfl⟩, rfl⟩
    · exact within (.inr reason) k row
    · simpa only [Nat.add_zero] using within (.inl ⟨r, t⟩) _ row

/-- Every reply reachable from a positive must pass. Rejecting on every
other reply gives each negative the largest choice of rejecting rows. -/
private def tryOneAction (T : Table p) (conv : I.Terminal → Bool) (g : Goal I b v)
    (a : I.Command v) : Option (Witness p conv g) :=
  if pays : affordable T g.peaks a = true then
    let replies := positiveReplies T g a
    let choose := replies.contains
    if checked : checkOneAction T conv g a choose = true then
      some ⟨1, .act a (fun r => .halt (choose r)), fitsOneAction T conv g a pays checked⟩
    else none
  else none

private def shallowWitness (T : Table p) (conv : I.Terminal → Bool) (g : Goal I b v) :
    Option (Witness p conv g) :=
  match firstHalt g with
  | some halt => some ⟨0, .halt halt.val, halt_sound p conv g halt.property⟩
  | none => (T.commands v).findSome? (tryOneAction T conv g)

private inductive SearchRule (T : Table p) (conv : I.Terminal → Bool) (n : Node I b) where
  | witness (value : Witness p conv n.2)
  | halt (pass : Bool) (ok : haltAllowed n.2 pass = true)
  | act (a : I.Command n.1)
      (prepared : (r : I.Response a) → Goal I b (I.next r))
      (realizes : ∃ step : Action T conv n.2 a, ∀ r, prepared r = step.child r)

-- Keep the prepared reply lookup with the rule for premise enumeration and witness building.
private def SearchRule.prepare {T : Table p} {conv : I.Terminal → Bool} {n : Node I b} :
    Rule T conv n.2 → SearchRule T conv n
  | .halt pass ok => .halt pass ok
  | .act a step => .act a step.prepare ⟨step, fun _ => rfl⟩

private def SearchRule.children {T : Table p} {conv : I.Terminal → Bool} {n : Node I b} :
    SearchRule T conv n → List (Node I b)
  | .witness _ | .halt _ _ => []
  | .act a prepared _ => (T.responses a).map fun r => ⟨I.next r, prepared r⟩

omit viewEq in
private theorem SearchRule.children_prepare {T : Table p} {conv : I.Terminal → Bool}
    {n : Node I b} (r : Rule T conv n.2) : (SearchRule.prepare (n := n) r).children = r.children := by
  cases r <;> rfl

private def searchRules (T : Table p) (conv : I.Terminal → Bool) (n : Node I b) :
    List (SearchRule T conv n) :=
  match shallowWitness T conv n.2 with
  | some witness => [.witness witness]
  | none => (rules T conv n.2).map SearchRule.prepare

/-- An already certified witness is a premise-free rule. Certificate
validation still uses the complete enumerator. -/
private def searchArena (T : Table p) (conv : I.Terminal → Bool) (b : Nat) :
    FiniteRuleSearch.Rules.{i,i} (Node I b) where
  Rule := SearchRule T conv
  choices := searchRules T conv
  premises := SearchRule.children

private def earlyRule (T : Table p) (conv : I.Terminal → Bool) (n : Node I b) :
    Option {r : (searchArena T conv b).Rule n //
      r ∈ (searchArena T conv b).choices n ∧ (searchArena T conv b).premises r = []} :=
  match found : shallowWitness T conv n.2 with
  | none => none
  | some witness => some ⟨.witness witness, by
      refine ⟨?_, rfl⟩
      change SearchRule.witness witness ∈ searchRules T conv n
      rw [searchRules, found]
      exact List.mem_cons_self⟩

private def noListedShallow (T : Table p) (conv : I.Terminal → Bool)
    (loss : List (Node I b)) : Bool :=
  loss.all fun n => (shallowWitness T conv n.2).isNone

omit viewEq in
private theorem checkLosing_of_search (T : Table p) (conv : I.Terminal → Bool)
    [DecidableEq (Node I b)] [Hashable (Node I b)] (root : Node I b) {loss : List (Node I b)}
    (closed : FiniteRuleSearch.checkLosing (searchArena T conv b) root loss = true) :
    noListedShallow T conv loss = true ∧
      FiniteRuleSearch.checkLosing (arena T conv b) root loss = true := by
  obtain ⟨includesRoot, blocked⟩ := (FiniteRuleSearch.checkLosing_iff ..).1 closed
  have noWitness (n : Node I b) (losing : n ∈ loss) : shallowWitness T conv n.2 = none := by
    cases shortcut : shallowWitness T conv n.2 with
    | none => rfl
    | some witness =>
      have member : SearchRule.witness witness ∈ searchRules T conv n := by
        rw [searchRules, shortcut]
        exact List.mem_cons_self
      obtain ⟨m, premise, _⟩ := blocked n losing (.witness witness) member
      exact (List.not_mem_nil premise).elim
  refine ⟨List.all_eq_true.2 (fun n losing => by simp [noWitness n losing]),
    (FiniteRuleSearch.checkLosing_iff ..).2 ⟨includesRoot, ?_⟩⟩
  intro n losing r listed
  have preparedListed : SearchRule.prepare r ∈ searchRules T conv n := by
    rw [searchRules, noWitness n losing]
    exact List.mem_map_of_mem listed
  obtain ⟨m, premise, blockedChild⟩ := blocked n losing (SearchRule.prepare r) preparedListed
  refine ⟨m, ?_, blockedChild⟩
  change m ∈ r.children
  change m ∈ (SearchRule.prepare r).children at premise
  rwa [SearchRule.children_prepare] at premise

private def clientOfSearchRule (T : Table p) (conv : I.Terminal → Bool)
    {node : Node I b} (rule : SearchRule T conv node) :
    ((m : Node I b) → m ∈ (searchArena T conv b).premises rule → Witness p conv m.2) →
      Witness p conv node.2 :=
  match rule with
  | .witness witness => fun _ => witness
  | .halt pass ok => fun _ => ⟨0, .halt pass, halt_sound p conv node.2 ok⟩
  | .act a prepared realizes => fun children => by
    let replies := (Std.HashSet.ofList (T.responses a)).toList
    have declared (r : I.Response a) : r ∈ replies := by
      simpa only [replies, Std.HashSet.mem_toList, Std.HashSet.mem_ofList, List.contains_iff_mem]
        using T.allResponses r
    let build (r : I.Response a) : (q : I.Response a) × Witness p conv (prepared q) :=
      ⟨r, children ⟨I.next r, prepared r⟩ (List.mem_map_of_mem (T.allResponses r))⟩
    let entries := replies.map build
    let depth := maxDepth entries (fun entry => entry.2.depth)
    -- Retain only widened clients in the reply dispatcher. Goal lookup is finished here.
    let branches := Std.DHashMap.ofList (entries.attach.map fun entry =>
      let r := entry.val.1
      let witness := entry.val.2
      let le := le_maxDepth entries (fun e => e.2.depth) entry.property
      (⟨r, ⟨widen witness.client depth le, fits_widen le witness.fits⟩⟩ :
        (q : I.Response a) × {c : Client I depth (I.next q) // (prepared q).Fits p conv c}))
    have cached (r : I.Response a) : r ∈ branches := by
      apply Std.DHashMap.mem_ofList.2
      rw [List.contains_iff_mem, List.map_map]
      have listed : build r ∈ entries := List.mem_map_of_mem (declared r)
      exact List.mem_map.2 ⟨⟨build r, listed⟩, List.mem_attach .., rfl⟩
    let branch (r : I.Response a) := branches.get r (cached r)
    refine ⟨depth + 1, .act a (fun r => (branch r).val), ?_⟩
    obtain ⟨step, agrees⟩ := realizes
    exact Action.sound step _ (fun r => agrees r ▸ (branch r).property)

omit viewEq in
private theorem existsTree_of_fits (T : Table p) (conv : I.Terminal → Bool)
    {d : Nat} (c : Client I d v) {g : Goal I b v} (fits : g.Fits p conv c) :
    Nonempty (FiniteRuleSearch.Tree (arena T conv b) ⟨v, g⟩) := by
  induction c with
  | halt pass =>
    obtain ⟨ok, listed⟩ := rules_halt_complete (T := T) fits
    exact ⟨.step (.halt pass ok) listed fun _ empty => nomatch empty⟩
  | act a branch ih =>
    obtain ⟨step, listed, sub⟩ := rules_act_complete (T := T) fits
    refine ⟨.step (.act a step) listed fun n member => Classical.choice ?_⟩
    obtain ⟨r, rfl⟩ := (Rule.mem_children_act_iff step n).1 member
    exact ih r (sub r)

end

variable [Hashable I.View] [∀ {w} (a : I.Command w), Hashable (I.Response a)]

/-- Validate a proposed losing list against the table and goal. -/
def checkLosing (T : Table p) (conv : I.Terminal → Bool) (g : Goal I b v)
    (loss : List (Σ w : I.View, Goal I b w)) : Bool :=
  letI := nodeEq T b
  letI := nodeHash T b
  if noListedShallow T conv loss then FiniteRuleSearch.checkLosing (arena T conv b) ⟨v, g⟩ loss
  else false

/-- A checked losing list excludes every finite typed client for the goal. -/
theorem checkLosing_sound (T : Table p) (conv : I.Terminal → Bool) (g : Goal I b v)
    {loss : List (Σ w : I.View, Goal I b w)} (checked : checkLosing T conv g loss = true)
    {d : Nat} (client : Client I d v) : ¬ g.Fits p conv client := by
  letI := nodeEq T b
  letI := nodeHash T b
  have closed : FiniteRuleSearch.checkLosing (arena T conv b) ⟨v, g⟩ loss = true := by
    unfold checkLosing at checked
    split at checked
    · exact checked
    · contradiction
  intro fits
  exact FiniteRuleSearch.checkLosing_sound (arena T conv b) closed
    (existsTree_of_fits T conv client fits)

/-- The solver returns its witness or a losing list accepted by the checker. -/
inductive Solution (T : Table p) (conv : I.Terminal → Bool) (g : Goal I b v) where
  | client (witness : Witness p conv g)
  | losing (loss : List (Σ w : I.View, Goal I b w)) (checked : checkLosing T conv g loss = true)

/-- Solve one goal at the given cap, without a client depth cutoff. -/
def solve (T : Table p) (conv : I.Terminal → Bool) (g : Goal I b v) : Solution T conv g :=
  match firstHalt g with
  | some halt => .client ⟨0, .halt halt.val, halt_sound p conv g halt.property⟩
  | none =>
    letI := nodeEq T b
    letI := nodeHash T b
    letI := finiteNodes T b
    match FiniteRuleSearch.solveWith (searchArena T conv b) (W := fun n => Witness p conv n.2)
        (fun rule _ => clientOfSearchRule T conv rule) ⟨v, g⟩ (early := earlyRule T conv) with
    | .inl witness => .client witness
    | .inr ⟨loss, checked⟩ =>
      have verified := checkLosing_of_search T conv ⟨v, g⟩ checked
      .losing loss (by simpa only [checkLosing, verified.1, if_true] using verified.2)

end Minerva.Transition.PairedRowBudget

/-- info: 'Minerva.Transition.PairedRowBudget.checkLosing_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowBudget.checkLosing_sound

/-- info: 'Minerva.Transition.PairedRowBudget.solve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowBudget.solve
