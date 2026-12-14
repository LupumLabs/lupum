import Minerva.Transition.PairedReplyPeaks
import Std.Data.DHashMap.Lemmas
import Std.Data.HashSet.Lemmas
import Std.Data.TreeSet.Lemmas

set_option autoImplicit false

/-!
# Finite signed rules for paired-row budgets

A goal tracks which states must pass, which must admit a rejection, and the
largest spend at each reached state. An action collects all actual positive
successors by delivered response. A rejecting terminal discharges its negative
state. Each remaining negative chooses one actual continuing target, and the
rule carries the union of the chosen targets.

The same child serves every row of its declared response. Its spend summary
uses all reached rows of that response. The budget check covers every reached
row, including terminals and the alternatives of budget-relevant negatives.
-/

namespace Minerva.Transition.PairedRowBudget

open Minerva.Transition.TypedExitTesting
open Minerva.Transition.PairedRowSpend (Pricing Safe)

universe i
variable {I : Interface.{i}} {p : Pricing I} {v : I.View} {b d : Nat}

structure Goal (I : Interface.{i}) (b : Nat) (v : I.View) where
  positive : Finset (I.State v)
  negative : Finset (I.State v)
  peaks : Peaks I b v

def Goal.Fits (p : Pricing I) (conv : I.Terminal → Bool) (g : Goal I b v)
    (c : Client I d v) : Prop :=
  AffineProbeBudget.Signed conv c (· ∈ g.positive) (· ∈ g.negative) ∧
    Safe p c g.peaks.history b

def Goal.initial (b : Nat) (P N U : Finset (I.State v)) [DecidableEq (I.State v)] :
    Goal I b v :=
  ⟨P, N, Peaks.initial b U⟩

theorem Goal.fits_initial_iff (p : Pricing I) (conv : I.Terminal → Bool) (b : Nat)
    (P N U : Finset (I.State v)) [DecidableEq (I.State v)] (c : Client I d v) :
    Goal.Fits p conv (Goal.initial b P N U) c ↔
      AffineProbeBudget.Signed conv c (· ∈ P) (· ∈ N) ∧
        ∀ s ∈ U, ∀ e k, PairedRowSpend.Runs p c s e k → k ≤ b := by
  change (AffineProbeBudget.Signed conv c (· ∈ P) (· ∈ N) ∧
    Safe p c (Peaks.initial b U).history b) ↔ _
  rw [Peaks.history_initial, PairedRowSpend.safe_initial_iff]

def haltAllowed (g : Goal I b v) (pass : Bool) : Bool :=
  if pass then decide (g.negative.card = 0) else decide (g.positive.card = 0)

private theorem haltAllowed_iff_signed (conv : I.Terminal → Bool) (g : Goal I b v)
    (pass : Bool) :
    haltAllowed g pass = true ↔
      AffineProbeBudget.Signed conv (.halt (depth := d) pass) (· ∈ g.positive) (· ∈ g.negative) := by
  cases pass <;>
    simp [haltAllowed, Finset.eq_empty_iff_forall_notMem, AffineProbeBudget.Signed,
      Client.Ends, Ending.Accepted]

theorem halt_sound (p : Pricing I) (conv : I.Terminal → Bool) (g : Goal I b v)
    {pass : Bool} (ok : haltAllowed g pass = true) :
    Goal.Fits p conv g (.halt (depth := d) pass) := by
  refine ⟨(haltAllowed_iff_signed conv g pass).1 ok, ?_⟩
  rintro s past reached e rest ⟨_, rfl⟩
  simpa only [Nat.add_zero] using g.peaks.history_le reached

abbrev Target (a : I.Command v) := Σ r : I.Response a, I.State (I.next r)

def RejectingTerminal (conv : I.Terminal → Bool) (a : I.Command v) (s : I.State v) : Prop :=
  ∃ reason, I.row s a (.inr reason) ∧ ¬ (Ending.source reason).Accepted conv

/-- Each required state chooses one actual continuation. The child targets are
exactly the union of these choices. -/
def ContinuingChoices (a : I.Command v) (required : I.State v → Prop)
    (chosen : Finset (Target a)) : Prop :=
  ∃ pick : I.State v → Option (Target a),
    (∀ s, required s → ∃ x, pick s = some x ∧ I.row s a (.inl x)) ∧
    ∀ x, x ∈ chosen ↔ ∃ s, required s ∧ pick s = some x

/-- An action rule certifies its positive terminals, actual negative witnesses,
and budget bounds for every reached row. -/
structure Action (T : Table p) (conv : I.Terminal → Bool) (g : Goal I b v) (a : I.Command v) where
  negative : Finset (Target a)
  pay : affordable T g.peaks a = true
  terminal : ∀ s ∈ g.positive, ∀ reason, I.row s a (.inr reason) → conv reason = true
  routing : ContinuingChoices a (fun s => s ∈ g.negative ∧ ¬ RejectingTerminal conv a s) negative

inductive Rule (T : Table p) (conv : I.Terminal → Bool) (g : Goal I b v) where
  | halt (pass : Bool) (ok : haltAllowed g pass = true)
  | act (a : I.Command v) (step : Action T conv g a)

variable [stateEq : ∀ v, DecidableEq (I.State v)]
  [responseEq : ∀ {v} (a : I.Command v), DecidableEq (I.Response a)]

local instance targetDecidableEq (a : I.Command v) : DecidableEq (Target a) :=
  @Sigma.instDecidableEqSigma _ _ (responseEq a) (fun r => stateEq (I.next r))

private def selectedStates (T : Table p) (S : Finset (I.State v)) : List (I.State v) :=
  (T.states v).filter (fun s => decide (s ∈ S))

omit responseEq in
private theorem mem_selectedStates (T : Table p) (S : Finset (I.State v)) (s : I.State v) :
    s ∈ selectedStates T S ↔ s ∈ S := by
  simp [selectedStates, T.allStates s]

private def continuingTargets (T : Table p) (s : I.State v) (a : I.Command v) : List (Target a) :=
  (T.rows s a).filterMap fun row =>
    match row.1 with
    | .inl x => some x
    | .inr _ => none

omit stateEq responseEq in
private theorem mem_continuingTargets (T : Table p) (s : I.State v) (a : I.Command v)
    (x : Target a) :
    x ∈ continuingTargets T s a ↔ I.row s a (.inl x) := by
  simp only [continuingTargets, List.mem_filterMap]
  constructor
  · rintro ⟨⟨o, inc⟩, listed, eq⟩
    rcases o with target | reason
    · change some target = some x at eq
      obtain rfl := Option.some.inj eq
      exact (p.project ..).2 ⟨inc, (T.exactRow ..).1 listed⟩
    · contradiction
  · intro row
    obtain ⟨inc, paid⟩ := (p.project ..).1 row
    exact ⟨(.inl x, inc), (T.exactRow ..).2 paid, rfl⟩

private def targets (T : Table p) (S : Finset (I.State v)) (a : I.Command v) : List (Target a) :=
  (selectedStates T S).flatMap fun s => continuingTargets T s a

omit responseEq in
private theorem mem_targets (T : Table p) (S : Finset (I.State v)) (a : I.Command v)
    (x : Target a) :
    x ∈ targets T S a ↔ AffineProbeBudget.Post (· ∈ S) a x.1 x.2 := by
  rcases x with ⟨r, t⟩
  simp only [targets, AffineProbeBudget.Post, List.mem_flatMap, mem_selectedStates,
    mem_continuingTargets]

variable {T : Table p} {conv : I.Terminal → Bool} {g : Goal I b v} {a : I.Command v}

section

variable [stateHash : ∀ w, Hashable (I.State w)]
  [responseHash : ∀ {w} (a : I.Command w), Hashable (I.Response a)]

private abbrev TargetSets (a : I.Command v) :=
  Std.DHashMap (I.Response a) (fun r => Std.HashSet (I.State (I.next r)))

private def insertTarget (index : TargetSets a) (x : Target a) : TargetSets a :=
  index.alter x.1 fun bucket => some ((bucket.getD ∅).insert x.2)

private theorem mem_foldTargets (xs : List (Target a)) (r : I.Response a)
    (t : I.State (I.next r)) (seed : TargetSets a) :
    t ∈ (xs.foldl insertTarget seed).getD r ∅ ↔
      t ∈ seed.getD r ∅ ∨ ⟨r, t⟩ ∈ xs := by
  induction xs generalizing seed with
  | nil => simp
  | cons x tail ih =>
    obtain ⟨q, u⟩ := x
    rw [List.foldl_cons, ih]
    by_cases same : q = r
    · subst q
      rw [insertTarget, Std.DHashMap.getD_alter_self]
      simp only [Option.getD_some, ← Std.DHashMap.getD_eq_getD_get?, Std.HashSet.mem_insert,
        beq_iff_eq, List.mem_cons, Sigma.mk.injEq, true_and, heq_eq_eq]
      rw [eq_comm (a := u) (b := t)]
      tauto
    · rw [insertTarget, Std.DHashMap.getD_alter]
      have unequal : (⟨r, t⟩ : Target a) ≠ ⟨q, u⟩ := fun equal =>
        same (congrArg Sigma.fst equal).symm
      simp [beq_eq_false_iff_ne.2 same, unequal]

-- Hash-set keys are already distinct. Reuse that proof for the Finset.
private def targetFinset {S : Type i} [DecidableEq S] [Hashable S] (set : Std.HashSet S) :
    Finset S :=
  ⟨(set.toList : Multiset S), Multiset.coe_nodup.2
    (by simpa only [List.Nodup, beq_eq_false_iff_ne] using set.distinct_toList)⟩

private theorem mem_targetFinset {S : Type i} [DecidableEq S] [Hashable S]
    (set : Std.HashSet S) (t : S) : t ∈ targetFinset set ↔ t ∈ set := by
  change t ∈ (set.toList : Multiset S) ↔ t ∈ set
  rw [Multiset.mem_coe, Std.HashSet.mem_toList]

private abbrev TargetIndex (a : I.Command v) :=
  Std.DHashMap (I.Response a) (fun r => Finset (I.State (I.next r)))

-- Keep a concrete index behind the extensional lookup so a prepared reply
-- closure captures the index itself.
private abbrev PreparedTargets (a : I.Command v) :=
  Quot (fun (left right : TargetIndex a) => ∀ r, left.getD r ∅ = right.getD r ∅)

private def PreparedTargets.lookup (index : PreparedTargets a) (r : I.Response a) :
    Finset (I.State (I.next r)) :=
  Quot.lift (fun raw => raw.getD r ∅) (fun _ _ same => same r) index

private def prepareTargets (xs : List (Target a)) : PreparedTargets a :=
  let buckets := xs.foldl insertTarget (∅ : TargetSets a)
  Quot.mk _ (buckets.map fun _ bucket => targetFinset bucket)

private theorem mem_prepareTargets (xs : List (Target a)) (r : I.Response a)
    (t : I.State (I.next r)) : t ∈ (prepareTargets xs).lookup r ↔ ⟨r, t⟩ ∈ xs := by
  have folded := mem_foldTargets xs r t (∅ : TargetSets a)
  simp only [Std.DHashMap.getD_empty, Std.HashSet.not_mem_empty, false_or] at folded
  rw [← folded]
  dsimp only [PreparedTargets.lookup, prepareTargets]
  rw [Std.DHashMap.getD_map, Std.DHashMap.getD_eq_getD_get?]
  cases (xs.foldl insertTarget (∅ : TargetSets a)).get? r <;> simp [mem_targetFinset]

-- The representative may determine bucket order, but the resulting Finsets
-- depend only on which targets occur.
private def prepareChosen (xs : Multiset (Target a)) : PreparedTargets a :=
  Quotient.lift prepareTargets (by
    intro left right perm
    apply Quot.sound
    intro r
    apply Finset.ext
    intro t
    exact (mem_prepareTargets left r t).trans
      ((show left.Perm right from perm).mem_iff.trans (mem_prepareTargets right r t).symm)) xs

private theorem mem_prepareChosen (xs : Multiset (Target a)) (r : I.Response a)
    (t : I.State (I.next r)) : t ∈ (prepareChosen xs).lookup r ↔ ⟨r, t⟩ ∈ xs :=
  Quotient.inductionOn xs fun ls => mem_prepareTargets ls r t

/-- Index a rule's actual targets and arrival peaks before selecting any reply. -/
@[macro_inline] def Action.prepare (step : Action T conv g a) :
    (r : I.Response a) → Goal I b (I.next r) :=
  let positive := prepareTargets (targets T g.positive a)
  let negative := prepareChosen step.negative.val
  let peaks := preparePeaks T g.peaks a step.pay
  fun r => ⟨positive.lookup r, negative.lookup r, peaks r⟩

/-- One well-typed goal for a declared response. -/
def Action.child (step : Action T conv g a) (r : I.Response a) : Goal I b (I.next r) :=
  step.prepare r

theorem Action.mem_child_positive (step : Action T conv g a) (r : I.Response a)
    (t : I.State (I.next r)) :
    t ∈ (step.child r).positive ↔ AffineProbeBudget.Post (· ∈ g.positive) a r t :=
  (mem_prepareTargets (targets T g.positive a) r t).trans (mem_targets T g.positive a ⟨r, t⟩)

theorem Action.mem_child_negative (step : Action T conv g a) (r : I.Response a)
    (t : I.State (I.next r)) :
    t ∈ (step.child r).negative ↔ ⟨r, t⟩ ∈ step.negative :=
  mem_prepareChosen step.negative.val r t

/-- The tagged goals allow a finite search to retain the view of each child. -/
def Rule.children : Rule T conv g → List (Σ w : I.View, Goal I b w)
  | .halt _ _ => []
  | .act a step =>
    let prepared := step.prepare
    (T.responses a).map fun r => ⟨I.next r, prepared r⟩

theorem Rule.mem_children_act_iff (step : Action T conv g a) (q : Σ w : I.View, Goal I b w) :
    q ∈ (Rule.act a step).children ↔ ∃ r, (⟨I.next r, step.child r⟩ : Σ w, Goal I b w) = q := by
  simp [Rule.children, Action.child, T.allResponses]

end

private def positiveTerminals (T : Table p) (conv : I.Terminal → Bool)
    (S : Finset (I.State v)) (a : I.Command v) : Bool :=
  (selectedStates T S).all fun s => (T.rows s a).all fun row =>
    match row.1 with
    | .inl _ => true
    | .inr reason => conv reason

omit responseEq in
private theorem positiveTerminals_iff (T : Table p) (conv : I.Terminal → Bool)
    (S : Finset (I.State v)) (a : I.Command v) :
    positiveTerminals T conv S a = true ↔
      ∀ s ∈ S, ∀ reason, I.row s a (.inr reason) → conv reason = true := by
  simp only [positiveTerminals, List.all_eq_true, mem_selectedStates]
  constructor
  · intro check s hs reason row
    obtain ⟨inc, paid⟩ := (p.project _ _ _).1 row
    exact check s hs (.inr reason, inc) ((T.exactRow _ _ _ _).2 paid)
  · rintro terminal s hs ⟨o, inc⟩ listed
    rcases o with x | reason
    · rfl
    · exact terminal s hs reason ((p.project _ _ _).2 ⟨inc, (T.exactRow _ _ _ _).1 listed⟩)

private def rejectingTerminal (T : Table p) (conv : I.Terminal → Bool)
    (s : I.State v) (a : I.Command v) : Bool :=
  (T.rows s a).any fun row =>
    match row.1 with
    | .inl _ => false
    | .inr reason => decide (conv reason ≠ true)

omit stateEq responseEq in
private theorem rejectingTerminal_iff (T : Table p) (conv : I.Terminal → Bool)
    (s : I.State v) (a : I.Command v) :
    rejectingTerminal T conv s a = true ↔ RejectingTerminal conv a s := by
  simp only [rejectingTerminal, List.any_eq_true]
  constructor
  · rintro ⟨⟨o, inc⟩, listed, rejected⟩
    rcases o with target | reason
    · contradiction
    · have bad : conv reason ≠ true := of_decide_eq_true rejected
      exact ⟨reason, (p.project ..).2 ⟨inc, (T.exactRow ..).1 listed⟩, bad⟩
  · rintro ⟨reason, row, bad⟩
    obtain ⟨inc, paid⟩ := (p.project ..).1 row
    exact ⟨(.inr reason, inc), (T.exactRow ..).2 paid,
      decide_eq_true (show conv reason ≠ true from bad)⟩

private def pendingNegatives (T : Table p) (conv : I.Terminal → Bool)
    (S : Finset (I.State v)) (a : I.Command v) : List (I.State v) :=
  ((selectedStates T S).filter fun s => !(rejectingTerminal T conv s a)).dedup

omit responseEq in
private theorem mem_pendingNegatives (T : Table p) (conv : I.Terminal → Bool)
    (S : Finset (I.State v)) (a : I.Command v) (s : I.State v) :
    s ∈ pendingNegatives T conv S a ↔ s ∈ S ∧ ¬ RejectingTerminal conv a s := by
  simp only [pendingNegatives, List.mem_dedup, List.mem_filter, mem_selectedStates,
    ← rejectingTerminal_iff T conv s a, Bool.not_eq_true', Bool.not_eq_true]

private def routeCatalog (T : Table p) (a : I.Command v) (ss : List (I.State v)) :
    List (Target a) :=
  (ss.flatMap fun s => continuingTargets T s a).dedup

private theorem mem_routeCatalog (T : Table p) (a : I.Command v) (ss : List (I.State v))
    {s : I.State v} (hs : s ∈ ss) {x : Target a} (row : I.row s a (.inl x)) :
    x ∈ routeCatalog T a ss :=
  List.mem_dedup.2 (List.mem_flatMap.2 ⟨s, hs, (mem_continuingTargets T s a x).2 row⟩)

private def targetMask (catalog : List (Target a)) (x : Target a) : Nat :=
  1 <<< catalog.idxOf x

private def combineMasks (choices tails : List Nat) : List Nat :=
  (choices.foldl (fun (seen : Std.TreeSet Nat) choice =>
    seen.insertMany (tails.map fun tail => choice ||| tail)) ∅).toList

private theorem mem_combineMasks (choices tails : List Nat) (key : Nat) :
    key ∈ combineMasks choices tails ↔
      ∃ choice ∈ choices, ∃ tail ∈ tails, choice ||| tail = key := by
  have folded (seen : Std.TreeSet Nat) :
      key ∈ choices.foldl (fun seen choice =>
        seen.insertMany (tails.map fun tail => choice ||| tail)) seen ↔
      key ∈ seen ∨ ∃ choice ∈ choices, ∃ tail ∈ tails, choice ||| tail = key := by
    induction choices generalizing seen with
    | nil => simp
    | cons first rest ih =>
      simp only [List.foldl_cons, ih, Std.TreeSet.mem_insertMany_list, List.contains_iff_mem,
        List.mem_map, List.mem_cons]
      aesop
  simpa [combineMasks] using folded ∅

private def foldMasks (seed : Nat) : List (List Nat) → List Nat
  | [] => [seed]
  | choices :: groups =>
    if choices.isEmpty then []
    else
      let tails := foldMasks seed groups
      if choices.all (fun choice => (choice ||| seed) == seed) then tails
      else combineMasks choices tails

private theorem or_swap (x y z : Nat) : x ||| (y ||| z) = y ||| (x ||| z) := by
  rw [← Nat.or_assoc, Nat.or_comm x y, Nat.or_assoc]

private theorem foldMasks_hasSeed (seed : Nat) (groups : List (List Nat)) (key : Nat)
    (listed : key ∈ foldMasks seed groups) : seed ||| key = key := by
  induction groups generalizing key with
  | nil =>
    have same := List.mem_singleton.1 listed
    subst key
    exact Nat.or_self _
  | cons choices groups ih =>
    simp only [foldMasks] at listed
    split at listed
    · exact (List.not_mem_nil listed).elim
    · split at listed
      · exact ih key listed
      · obtain ⟨choice, _, tail, inTail, rfl⟩ := (mem_combineMasks ..).1 listed
        rw [or_swap seed choice tail, ih tail inTail]

private theorem mem_foldMasks_cons (seed : Nat) (choices : List Nat)
    (groups : List (List Nat)) (key : Nat) :
    key ∈ foldMasks seed (choices :: groups) ↔
      ∃ choice ∈ choices, ∃ tail ∈ foldMasks seed groups, choice ||| tail = key := by
  simp only [foldMasks]
  split
  next empty => simp [List.isEmpty_iff.1 empty]
  next nonempty =>
    split
    next allCovered =>
      have unchanged (choice : Nat) (hc : choice ∈ choices)
          (tail : Nat) (ht : tail ∈ foldMasks seed groups) : choice ||| tail = tail := by
        have covers := beq_iff_eq.1 (List.all_eq_true.1 allCovered choice hc)
        have seeded := foldMasks_hasSeed seed groups tail ht
        calc
          choice ||| tail = choice ||| (seed ||| tail) := by rw [seeded]
          _ = (choice ||| seed) ||| tail := (Nat.or_assoc ..).symm
          _ = tail := by rw [covers, seeded]
      constructor
      · intro hit
        obtain ⟨choice, hc⟩ := List.exists_mem_of_ne_nil choices
          (List.isEmpty_iff.not.1 nonempty)
        exact ⟨choice, hc, key, hit, unchanged choice hc key hit⟩
      · rintro ⟨choice, hc, tail, ht, rfl⟩
        simpa only [unchanged choice hc tail ht] using ht
    next => exact mem_combineMasks _ _ _

private theorem mem_foldMasks_seeded (seed : Nat) (groups : List (List Nat)) (key : Nat) :
    key ∈ foldMasks seed groups ↔ ∃ raw ∈ foldMasks 0 groups, seed ||| raw = key := by
  induction groups generalizing key with
  | nil => simp [foldMasks, eq_comm]
  | cons choices groups ih =>
    simp only [mem_foldMasks_cons, ih]
    constructor
    · rintro ⟨choice, hc, _, ⟨raw, ht, rfl⟩, rfl⟩
      exact ⟨choice ||| raw, ⟨choice, hc, raw, ht, rfl⟩, or_swap seed choice raw⟩
    · rintro ⟨_, ⟨choice, hc, raw, ht, rfl⟩, rfl⟩
      exact ⟨choice, hc, seed ||| raw, ⟨raw, ht, rfl⟩, (or_swap seed choice raw).symm⟩

private def singletonMask : List Nat → Nat
  | [only] => only
  | _ => 0

private def forcedMask (groups : List (List Nat)) : Nat :=
  groups.foldr (fun choices rest => singletonMask choices ||| rest) 0

private theorem singletonMask_covered (choices : List Nat) (x : Nat) (picked : x ∈ choices) :
    singletonMask choices ||| x = x := by
  cases choices with
  | nil => exact (List.not_mem_nil picked).elim
  | cons first rest =>
    cases rest with
    | nil =>
      have same := List.mem_singleton.1 picked
      subst first
      exact Nat.or_self _
    | cons second rest => exact Nat.zero_or _

private theorem forcedMask_covered (groups : List (List Nat)) (key : Nat)
    (listed : key ∈ foldMasks 0 groups) : forcedMask groups ||| key = key := by
  induction groups generalizing key with
  | nil => exact Nat.zero_or _
  | cons choices groups ih =>
    obtain ⟨x, picked, tail, ht, rfl⟩ := (mem_foldMasks_cons ..).1 listed
    simp only [forcedMask, List.foldr_cons]
    change (singletonMask choices ||| forcedMask groups) ||| (x ||| tail) = _
    rw [Nat.or_assoc, or_swap (forcedMask groups) x tail,
      ← Nat.or_assoc (singletonMask choices) x (forcedMask groups ||| tail),
      singletonMask_covered choices x picked, ih tail ht]

private def choiceMasks (T : Table p) (a : I.Command v) (catalog : List (Target a))
    (ss : List (I.State v)) : List (List Nat) :=
  ss.map fun s => (continuingTargets T s a).dedup.map (targetMask catalog)

/-- Every route already contains the targets forced by singleton choices.
Seed those targets before forming products and reuse the tails when every
choice is already covered. -/
private def routeMasks (T : Table p) (a : I.Command v) (catalog : List (Target a))
    (ss : List (I.State v)) : List Nat :=
  let groups := choiceMasks T a catalog ss
  foldMasks (forcedMask groups) groups

private theorem mem_routeMasks (T : Table p) (a : I.Command v) (catalog : List (Target a))
    (ss : List (I.State v)) (key : Nat) :
    key ∈ routeMasks T a catalog ss ↔ key ∈ foldMasks 0 (choiceMasks T a catalog ss) := by
  rw [routeMasks, mem_foldMasks_seeded]
  constructor
  · rintro ⟨raw, listed, same⟩
    rw [forcedMask_covered _ _ listed] at same
    exact same ▸ listed
  · intro listed
    exact ⟨key, listed, forcedMask_covered _ key listed⟩

private theorem mem_routeMasks_cons (T : Table p) (a : I.Command v)
    (catalog : List (Target a)) (s : I.State v) (ss : List (I.State v)) (key : Nat) :
    key ∈ routeMasks T a catalog (s :: ss) ↔
      ∃ x, I.row s a (.inl x) ∧ ∃ tail ∈ routeMasks T a catalog ss,
        targetMask catalog x ||| tail = key := by
  simp only [mem_routeMasks, choiceMasks, List.map_cons, mem_foldMasks_cons, List.mem_map,
    List.mem_dedup, mem_continuingTargets]
  constructor
  · rintro ⟨_, ⟨x, row, rfl⟩, tail, ht, eq⟩
    exact ⟨x, row, tail, ht, eq⟩
  · rintro ⟨x, row, tail, ht, eq⟩
    exact ⟨targetMask catalog x, ⟨x, row, rfl⟩, tail, ht, eq⟩

private def decodeMask (entries : List (Target a × Nat)) (key : Nat) : Finset (Target a) :=
  (entries.filterMap fun (x, i) => if key.testBit i then some x else none).toFinset

private theorem mem_decodeMask (catalog : List (Target a)) (key : Nat) (x : Target a) :
    x ∈ decodeMask catalog.zipIdx key ↔
      ∃ i, catalog[i]? = some x ∧ key.testBit i = true := by
  simp only [decodeMask, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨⟨y, i⟩, listed, hit⟩
    split at hit
    · rename_i bit
      obtain rfl := Option.some.inj hit
      exact ⟨i, List.mk_mem_zipIdx_iff_getElem?.1 listed, bit⟩
    · cases hit
  · rintro ⟨i, listed, bit⟩
    exact ⟨(x, i), List.mk_mem_zipIdx_iff_getElem?.2 listed, if_pos bit⟩

private theorem decodeMask_zero (catalog : List (Target a)) :
    decodeMask catalog.zipIdx 0 = ∅ := by
  ext x
  simp [mem_decodeMask]

private theorem decodeMask_insert (catalog : List (Target a)) (x : Target a) (hx : x ∈ catalog)
    (key : Nat) :
    decodeMask catalog.zipIdx (targetMask catalog x ||| key) =
      insert x (decodeMask catalog.zipIdx key) := by
  ext y
  simp only [mem_decodeMask, Finset.mem_insert, targetMask, Nat.testBit_or,
    Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨i, listed, same | present⟩
    · subst i
      exact Or.inl (Option.some.inj (listed.symm.trans (List.getElem?_idxOf hx)))
    · exact Or.inr ⟨i, listed, present⟩
  · rintro (same | ⟨i, listed, present⟩)
    · subst y
      exact ⟨catalog.idxOf x, List.getElem?_idxOf hx, Or.inl rfl⟩
    · exact ⟨i, listed, Or.inr present⟩

private def routeUnions (T : Table p) (a : I.Command v) (catalog : List (Target a))
    (ss : List (I.State v)) : List (Finset (Target a)) :=
  let indexed := catalog.zipIdx
  (routeMasks T a catalog ss).map (decodeMask indexed)

private theorem mem_routeUnions_cons (T : Table p) (a : I.Command v)
    (catalog : List (Target a)) (s : I.State v) (ss : List (I.State v))
    (covered : ∀ x, I.row s a (.inl x) → x ∈ catalog) (K : Finset (Target a)) :
    K ∈ routeUnions T a catalog (s :: ss) ↔
      ∃ x, I.row s a (.inl x) ∧ ∃ tail ∈ routeUnions T a catalog ss, insert x tail = K := by
  simp only [routeUnions, List.mem_map, mem_routeMasks_cons]
  constructor
  · rintro ⟨_, ⟨x, row, mask, listed, rfl⟩, rfl⟩
    exact ⟨x, row, _, ⟨mask, listed, rfl⟩, (decodeMask_insert catalog x (covered x row) mask).symm⟩
  · rintro ⟨x, row, _, ⟨mask, listed, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, row, mask, listed, rfl⟩, decodeMask_insert catalog x (covered x row) mask⟩

private theorem continuingChoices_cons (a : I.Command v)
    (s : I.State v) (ss : List (I.State v)) (fresh : s ∉ ss) (K : Finset (Target a)) :
    ContinuingChoices a (· ∈ s :: ss) K ↔
      ∃ x, I.row s a (.inl x) ∧ ∃ tail, ContinuingChoices a (· ∈ ss) tail ∧
        insert x tail = K := by
  constructor
  · rintro ⟨pick, rows, members⟩
    obtain ⟨x, chosen, row⟩ := rows s List.mem_cons_self
    let tail := (ss.filterMap pick).toFinset
    have inTail (y : Target a) : y ∈ tail ↔ ∃ t ∈ ss, pick t = some y := by
      simp only [tail, List.mem_toFinset, List.mem_filterMap]
    refine ⟨x, row, tail, ⟨pick, fun t ht => rows t (List.mem_cons_of_mem _ ht), inTail⟩, ?_⟩
    ext y
    rw [Finset.mem_insert, inTail, members]
    constructor
    · rintro (rfl | ⟨t, ht, hit⟩)
      · exact ⟨s, List.mem_cons_self, chosen⟩
      · exact ⟨t, List.mem_cons_of_mem _ ht, hit⟩
    · rintro ⟨t, ht, hit⟩
      rcases List.mem_cons.1 ht with rfl | ht
      · exact Or.inl (Option.some.inj (hit.symm.trans chosen))
      · exact Or.inr ⟨t, ht, hit⟩
  · rintro ⟨x, row, tail, ⟨pick, rows, members⟩, rfl⟩
    let withHead (t : I.State v) := if t = s then some x else pick t
    have onHead : withHead s = some x := if_pos rfl
    have onTail (t : I.State v) (ht : t ∈ ss) : withHead t = pick t := by
      have ne : t ≠ s := fun eq => fresh (eq ▸ ht)
      exact if_neg ne
    refine ⟨withHead, ?_, ?_⟩
    · intro t ht
      rcases List.mem_cons.1 ht with rfl | ht
      · exact ⟨x, onHead, row⟩
      · obtain ⟨y, hit, edge⟩ := rows t ht
        exact ⟨y, (onTail t ht).trans hit, edge⟩
    · intro y
      rw [Finset.mem_insert, members]
      constructor
      · rintro (rfl | ⟨t, ht, hit⟩)
        · exact ⟨s, List.mem_cons_self, onHead⟩
        · exact ⟨t, List.mem_cons_of_mem _ ht, (onTail t ht).trans hit⟩
      · rintro ⟨t, ht, hit⟩
        rcases List.mem_cons.1 ht with rfl | ht
        · exact Or.inl (Option.some.inj (hit.symm.trans onHead))
        · exact Or.inr ⟨t, ht, (onTail t ht).symm.trans hit⟩

private theorem mem_routeUnions (T : Table p) (a : I.Command v)
    (catalog : List (Target a)) (ss : List (I.State v)) (distinct : ss.Nodup)
    (covered : ∀ s ∈ ss, ∀ x, I.row s a (.inl x) → x ∈ catalog) (K : Finset (Target a)) :
    K ∈ routeUnions T a catalog ss ↔ ContinuingChoices a (· ∈ ss) K := by
  induction ss generalizing K with
  | nil =>
    simp only [routeUnions, routeMasks, choiceMasks, forcedMask, foldMasks, List.foldr_nil,
      List.map_cons, List.map_nil, decodeMask_zero, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨fun _ => none, by simp, by simp⟩
    · rintro ⟨_, _, members⟩
      ext x
      simp [members]
  | cons s ss ih =>
    obtain ⟨fresh, tailDistinct⟩ := List.nodup_cons.1 distinct
    have head := covered s List.mem_cons_self
    have tail (t : I.State v) (ht : t ∈ ss) := covered t (List.mem_cons_of_mem s ht)
    simp only [mem_routeUnions_cons T a catalog s ss head, continuingChoices_cons a s ss fresh,
      ih tailDistinct tail]

private def negativeChoices (T : Table p) (conv : I.Terminal → Bool)
    (S : Finset (I.State v)) (a : I.Command v) : List (Finset (Target a)) :=
  let ss := pendingNegatives T conv S a
  routeUnions T a (routeCatalog T a ss) ss

private theorem mem_negativeChoices (T : Table p) (conv : I.Terminal → Bool)
    (S : Finset (I.State v)) (a : I.Command v) (K : Finset (Target a)) :
    K ∈ negativeChoices T conv S a ↔
      ContinuingChoices a (fun s => s ∈ S ∧ ¬ RejectingTerminal conv a s) K := by
  have distinct : (pendingNegatives T conv S a).Nodup := List.nodup_dedup _
  have covered (s : I.State v) (hs : s ∈ pendingNegatives T conv S a) :=
    fun x row => mem_routeCatalog T a _ hs (x := x) row
  rw [negativeChoices, mem_routeUnions T a _ _ distinct covered]
  simp only [ContinuingChoices, mem_pendingNegatives]

private theorem negativeChoices_complete (T : Table p) (conv : I.Terminal → Bool)
    (S : Finset (I.State v)) (a : I.Command v)
    (K : (r : I.Response a) → I.State (I.next r) → Prop)
    (witness : ∀ s ∈ pendingNegatives T conv S a,
      ∃ x : Target a, I.row s a (.inl x) ∧ K x.1 x.2) :
    ∃ picked ∈ negativeChoices T conv S a, ∀ x ∈ picked, K x.1 x.2 := by
  let ss := pendingNegatives T conv S a
  let catalog := routeCatalog T a ss
  have build (todo : List (I.State v)) (included : todo ⊆ ss) :
      ∃ picked ∈ routeUnions T a catalog todo, ∀ x ∈ picked, K x.1 x.2 := by
    induction todo with
    | nil =>
      exact ⟨∅, by simp [routeUnions, routeMasks, choiceMasks, forcedMask, foldMasks,
        decodeMask_zero], by simp⟩
    | cons s rest ih =>
      have source := included List.mem_cons_self
      obtain ⟨x, row, fails⟩ := witness s source
      obtain ⟨tail, listed, onlyK⟩ := ih (fun _ ht => included (List.mem_cons_of_mem s ht))
      have covered (y : Target a) := mem_routeCatalog T a ss source (x := y)
      refine ⟨insert x tail, (mem_routeUnions_cons T a catalog s rest covered _).2
        ⟨x, row, tail, listed, rfl⟩, ?_⟩
      intro y picked
      rcases Finset.mem_insert.1 picked with rfl | ht
      · exact fails
      · exact onlyK y ht
  exact build ss (fun _ h => h)

/-- Enumerate halts and the supported routings for each affordable command
whose positive terminal rows all pass. -/
def rules (T : Table p) (conv : I.Terminal → Bool) (g : Goal I b v) :
    List (Rule T conv g) :=
  ([false, true].filterMap fun pass =>
    if ok : haltAllowed g pass = true then some (.halt pass ok) else none) ++
  (T.commands v).flatMap fun a =>
    if pay : affordable T g.peaks a = true then
      if terminal : positiveTerminals T conv g.positive a = true then
        (negativeChoices T conv g.negative a).attach.map fun picked =>
          .act a ⟨picked.val, pay, (positiveTerminals_iff ..).1 terminal,
            (mem_negativeChoices ..).1 picked.property⟩
      else []
    else []

/-- Every supported, well-typed rule occurs in the finite enumeration. -/
theorem Rule.mem_rules (rule : Rule T conv g) : rule ∈ rules T conv g := by
  cases rule with
  | halt pass ok =>
    apply List.mem_append_left
    apply List.mem_filterMap.2
    refine ⟨pass, by cases pass <;> simp, ?_⟩
    rw [dif_pos ok]
  | act a step =>
    apply List.mem_append_right
    apply List.mem_flatMap.2
    refine ⟨a, T.allCommands a, ?_⟩
    rw [dif_pos step.pay, dif_pos ((positiveTerminals_iff ..).2 step.terminal)]
    apply List.mem_map.2
    exact ⟨⟨step.negative, (mem_negativeChoices ..).2 step.routing⟩, List.mem_attach _ _, rfl⟩

omit stateEq responseEq in
private theorem Action.route (step : Action T conv g a) (s : I.State v) (hs : s ∈ g.negative) :
    AffineProbeBudget.Route conv a s (fun r t => ⟨r, t⟩ ∈ step.negative) := by
  by_cases rejects : rejectingTerminal T conv s a = true
  · exact Or.inl ((rejectingTerminal_iff ..).1 rejects)
  · have pending : s ∈ g.negative ∧ ¬ RejectingTerminal conv a s :=
      ⟨hs, fun term => rejects ((rejectingTerminal_iff ..).2 term)⟩
    obtain ⟨pick, rows, members⟩ := step.routing
    obtain ⟨⟨r, t⟩, chosen, row⟩ := rows s pending
    exact Or.inr ⟨r, t, row, (members _).2 ⟨s, pending, chosen⟩⟩

theorem Action.sound [∀ w, Hashable (I.State w)]
    [∀ {w} (a : I.Command w), Hashable (I.Response a)] (step : Action T conv g a)
    (branch : (r : I.Response a) → Client I d (I.next r))
    (children : ∀ r, Goal.Fits p conv (step.child r) (branch r)) :
    Goal.Fits p conv g (.act a branch) := by
  apply (PairedRowSpend.signed_safe_act_iff ..).2
  refine ⟨step.terminal, terminalsWithin_of_affordable T g.peaks a step.pay,
    (fun r t => ⟨r, t⟩ ∈ step.negative), step.route, ?_⟩
  intro r
  obtain ⟨⟨positive, negative⟩, safe⟩ := children r
  refine ⟨⟨?_, ?_⟩, (PairedRowSpend.equivalent_safe_iff p _ b
    (preparePeaks_equivalent T g.peaks a step.pay r)).2 safe⟩
  · exact fun t ht => positive t ((step.mem_child_positive r t).2 ht)
  · exact fun t ht => negative t ((step.mem_child_negative r t).2 ht)

theorem rules_halt_complete {pass : Bool} (fits : Goal.Fits p conv g (.halt (depth := d) pass)) :
    ∃ ok, Rule.halt (T := T) (conv := conv) pass ok ∈ rules T conv g :=
  ⟨(haltAllowed_iff_signed conv g pass).2 fits.1, (Rule.halt ..).mem_rules⟩

/-- A fitting action has an enumerated rule whose children are fitted by the
same branches. Each pending negative supplies one real continuing witness. -/
theorem rules_act_complete [∀ w, Hashable (I.State w)]
    [∀ {w} (a : I.Command w), Hashable (I.Response a)]
    {branch : (r : I.Response a) → Client I d (I.next r)}
    (fits : Goal.Fits p conv g (.act a branch)) :
    ∃ step : Action T conv g a, Rule.act a step ∈ rules T conv g ∧
      ∀ r, Goal.Fits p conv (step.child r) (branch r) := by
  obtain ⟨terminal, _, K, route, children⟩ := (PairedRowSpend.signed_safe_act_iff ..).1 fits
  have witness (s : I.State v) (hs : s ∈ pendingNegatives T conv g.negative a) :
      ∃ x : Target a, I.row s a (.inl x) ∧ K x.1 x.2 := by
    obtain ⟨negative, noTerminal⟩ := (mem_pendingNegatives ..).1 hs
    rcases route s negative with term | ⟨r, t, row, hk⟩
    · exact (noTerminal term).elim
    · exact ⟨⟨r, t⟩, row, hk⟩
  obtain ⟨picked, listed, onlyK⟩ := negativeChoices_complete T conv g.negative a K witness
  let step : Action T conv g a := {
    negative := picked
    pay := affordable_of_safe T g.peaks a branch fits.2
    terminal := terminal
    routing := (mem_negativeChoices ..).1 listed
  }
  refine ⟨step, (Rule.act a step).mem_rules, ?_⟩
  intro r
  obtain ⟨⟨positive, negative⟩, safe⟩ := children r
  refine ⟨⟨?_, ?_⟩, (PairedRowSpend.equivalent_safe_iff p _ b
    (preparePeaks_equivalent T g.peaks a step.pay r)).1 safe⟩
  · exact fun t ht => positive t ((step.mem_child_positive r t).1 ht)
  · intro t ht
    exact negative t (onlyK ⟨r, t⟩ ((step.mem_child_negative r t).1 ht))

end Minerva.Transition.PairedRowBudget

/-- info: 'Minerva.Transition.PairedRowBudget.Goal.fits_initial_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowBudget.Goal.fits_initial_iff

/-- info: 'Minerva.Transition.PairedRowBudget.halt_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowBudget.halt_sound

/-- info: 'Minerva.Transition.PairedRowBudget.Action.prepare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowBudget.Action.prepare

/-- info: 'Minerva.Transition.PairedRowBudget.Action.child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowBudget.Action.child

/-- info: 'Minerva.Transition.PairedRowBudget.Action.mem_child_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowBudget.Action.mem_child_positive

/-- info: 'Minerva.Transition.PairedRowBudget.Action.mem_child_negative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowBudget.Action.mem_child_negative

/-- info: 'Minerva.Transition.PairedRowBudget.Rule.children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowBudget.Rule.children

/-- info: 'Minerva.Transition.PairedRowBudget.Rule.mem_children_act_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowBudget.Rule.mem_children_act_iff

/-- info: 'Minerva.Transition.PairedRowBudget.rules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowBudget.rules

/-- info: 'Minerva.Transition.PairedRowBudget.Rule.mem_rules' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowBudget.Rule.mem_rules

/-- info: 'Minerva.Transition.PairedRowBudget.Action.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowBudget.Action.sound

/-- info: 'Minerva.Transition.PairedRowBudget.rules_halt_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowBudget.rules_halt_complete

/-- info: 'Minerva.Transition.PairedRowBudget.rules_act_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowBudget.rules_act_complete
