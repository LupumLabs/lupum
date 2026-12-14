import Init

set_option warningAsError true

/-!
# Immediate fixed-alias publication

The source supplies a complete finite tree of distinguishable delivered prefixes
in one scope. A node can require a fresh publication or just reveal an event.
The observer acts before the source selects a child. Initial bindings and exact
reservations have already been checked, and their keys enter the occupied list.
Effective request lists already account for the finite key pool and applicable
exclusions. Subjects are fresh along each baseline path, so an accepted choice
extends the fixed allocation by one unused key.
-/

namespace Minerva.Experiments.FutureEvidence.FixedAliasPublication

universe u

inductive Tree (Request : Type u) where
  | node (request : Option Request) (children : List (Tree Request))

/-- Each child index denotes a newly distinguishable observed event. The empty
prefix is the current node. A source-only event needs no key. -/
abbrev Policy (Key : Type u) := List Nat → Option Key

variable {Key : Type u} [DecidableEq Key]

/-- The result records occupied keys after processing the current event. -/
def advance (request : Option (List Key)) (used : List Key)
    (choice : Option Key) : Option (List Key) :=
  match request, choice with
  | none, none => some used
  | some allowed, some key =>
    if key ∈ allowed ∧ key ∉ used then some (key :: used) else none
  | _, _ => none

theorem advance_preserves {request : Option (List Key)} {used next : List Key}
    {choice : Option Key} (step : advance request used choice = some next) :
    (∀ key ∈ used, key ∈ next) ∧ (used.Nodup → next.Nodup) := by
  cases request <;> cases choice <;> simp [advance] at step
  · subst next
    exact ⟨fun _ held => held, id⟩
  · obtain ⟨legal, rfl⟩ := step
    exact ⟨fun _ held => List.mem_cons_of_mem _ held,
      fun distinct => List.nodup_cons.mpr ⟨legal.2, distinct⟩⟩

/-- Test each item with its original ordinal, stopping at the first failure. -/
def allIndexed {α : Type u} (items : List α)
    (test : Nat → {item // item ∈ items} → Bool) : Bool :=
  go items.attach 0
where
  go : List {item // item ∈ items} → Nat → Bool
    | [], _ => true
    | item :: rest, index => test index item && go rest (index + 1)

theorem allIndexed_eq_true {α : Type u} (items : List α)
    (test : Nat → {item // item ∈ items} → Bool) :
    allIndexed items test = true ↔
      ∀ i : Fin items.length, test i.val ⟨items[i], List.getElem_mem i.isLt⟩ = true := by
  have go_spec (listed : List {item // item ∈ items}) (index : Nat) :
      allIndexed.go items test listed index = true ↔
        ∀ i : Fin listed.length, test (index + i.val) listed[i] = true := by
    induction listed generalizing index with
    | nil => simp [allIndexed.go]
    | cons item rest ih =>
      simp [allIndexed.go, ih, Fin.forall_fin_succ, Nat.add_comm, Nat.add_left_comm]
  rw [allIndexed, go_spec]
  simp only [Fin.getElem_fin, List.getElem_attach, Nat.zero_add]
  constructor
  · intro passed i
    exact passed ⟨i.val, by simp⟩
  · intro passed i
    exact passed ⟨i.val, by simpa only [List.length_attach] using i.isLt⟩

private theorem mapM_option_isSome {α : Type u} {β : Type v}
    (items : List α) (f : α → Option β) :
    (items.mapM f).isSome = true ↔ ∀ i : Fin items.length, (f items[i]).isSome = true := by
  induction items with
  | nil => simp
  | cons item rest ih =>
    rw [List.mapM_cons]
    cases head : f item with
    | none => simp [head, Fin.forall_fin_succ]
    | some value => simp [head, ih, Fin.forall_fin_succ, Option.isSome_bind]

private theorem mapM_option_getElem {α : Type u} {β : Type v} {items : List α}
    {f : α → Option β} {mapped : List β} (success : items.mapM f = some mapped)
    (i : Fin items.length) :
    ∃ result, f items[i] = some result ∧ mapped[i.val]? = some result := by
  induction items generalizing mapped with
  | nil => exact Fin.elim0 i
  | cons item rest ih =>
    rw [List.mapM_cons] at success
    cases head : f item with
    | none => simp [head] at success
    | some value =>
      cases tail : rest.mapM f with
      | none => simp [head, tail] at success
      | some values =>
        have same : value :: values = mapped := by simpa [head, tail] using success
        subst mapped
        refine Fin.cases ?_ (fun j => ?_) i
        · exact ⟨value, head, rfl⟩
        · simpa using ih tail j

private inductive Plan (Key : Type u) where
  | node (choice : Option Key) (children : Array (Plan Key))

private def Plan.choice {Key : Type u} : Plan Key → Option Key
  | .node choice _ => choice

private def Plan.policy {Key : Type u} (plan : Plan Key) : List Nat → Option Key
  | [] => plan.choice
  | index :: tail => do
    let .node _ children := plan
    let child ← children[index]?
    child.policy tail

/-- Build one plan per successful subtree, in source order. Retain the
child plans from the first successful candidate. -/
private def Tree.synthesize (tree : Tree (List Key)) (used : List Key) : Option (Plan Key) :=
  match tree with
  | .node request children =>
    let build (choice : Option Key) :=
      let next := choice.toList ++ used
      (children.mapM fun child => Tree.synthesize child next).map fun plans =>
        Plan.node choice plans.toArray
    match request with
    | none => build none
    | some allowed => allowed.findSome? fun key =>
      if key ∉ used then build (some key) else none
termination_by sizeOf tree
decreasing_by
  have smaller := List.sizeOf_lt_of_mem ‹child ∈ children›
  simp_wf
  omega

/-- The first current move whose continuations all admit a policy.
The outer option indicates successful synthesis at this node. -/
def Tree.winningMove (tree : Tree (List Key)) (used : List Key) : Option (Option Key) :=
  (tree.synthesize used).map Plan.choice

def Tree.viable (tree : Tree (List Key)) (used : List Key) : Bool :=
  (tree.synthesize used).isSome

/-- The exact local recurrence. A single legal current move must precede all
the source's successor choices. -/
theorem Tree.viable_node_iff (request : Option (List Key)) (children : List (Tree (List Key)))
    (used : List Key) :
    (Tree.node request children).viable used = true ↔
      ∃ choice next, advance request used choice = some next ∧
        ∀ i : Fin children.length, children[i].viable next = true := by
  rw [Tree.viable, Tree.synthesize.eq_def]
  cases request with
  | none =>
    simp only [Option.toList_none, List.nil_append, Option.isSome_map, mapM_option_isSome]
    constructor
    · intro continuations
      exact ⟨none, used, rfl, continuations⟩
    · rintro ⟨choice, next, step, continuations⟩
      cases choice
      · cases step
        exact continuations
      · contradiction
  | some allowed =>
    rw [List.findSome?_isSome_iff]
    constructor
    · rintro ⟨key, permitted, works⟩
      split at works
      · rename_i free
        exact ⟨some key, key :: used, by simp [advance, permitted, free],
          by simpa [Tree.viable, mapM_option_isSome] using works⟩
      · contradiction
    · rintro ⟨choice, next, step, continuations⟩
      cases choice with
      | none => contradiction
      | some key =>
        change (if _ then _ else _) = some next at step
        split at step
        · rename_i legal
          cases step
          exact ⟨key, legal.1, by
            simpa [Tree.viable, legal.2, mapM_option_isSome] using continuations⟩
        · contradiction

private theorem synthesize_node_legal {request : Option (List Key)}
    {children : List (Tree (List Key))} {used : List Key} {choice : Option Key}
    {plans : Array (Plan Key)}
    (chosen : (Tree.node request children).synthesize used = some (.node choice plans)) :
    advance request used choice = some (choice.toList ++ used) ∧
      ∀ i : Fin children.length, ∃ childPlan,
        children[i].synthesize (choice.toList ++ used) = some childPlan ∧
          plans[i.val]? = some childPlan := by
  have builtChildren {move : Option Key}
      (built : ((children.mapM fun child => Tree.synthesize child (move.toList ++ used)).map
          fun childPlans => Plan.node move childPlans.toArray) = some (.node choice plans)) :
      move = choice ∧ ∀ i : Fin children.length, ∃ childPlan,
        children[i].synthesize (choice.toList ++ used) = some childPlan ∧
          plans[i.val]? = some childPlan := by
    obtain ⟨_, success, same⟩ := Option.map_eq_some_iff.mp built
    cases same
    exact ⟨rfl, fun i => by simpa using mapM_option_getElem success i⟩
  rw [Tree.synthesize.eq_def] at chosen
  cases request with
  | none =>
    obtain ⟨rfl, continuations⟩ := builtChildren chosen
    exact ⟨rfl, continuations⟩
  | some allowed =>
    obtain ⟨key, permitted, candidate⟩ := List.exists_of_findSome?_eq_some chosen
    split at candidate
    · rename_i free
      obtain ⟨rfl, continuations⟩ := builtChildren candidate
      exact ⟨by simp [advance, permitted, free], continuations⟩
    · contradiction

/-- Synthesize once and serve policy queries from the selected plan. Child
ordinals index the retained plans in the same order as the source events.
Macro inlining lets the caller capture the plan before filling in a prefix. -/
@[macro_inline] def Tree.strategy (tree : Tree (List Key)) (used : List Key) : Policy Key :=
  match tree.synthesize used with
  | none => fun _ => none
  | some plan => plan.policy

/-- Check a supplied prefix policy by traversing every listed branch. Action
legality and child coverage are checked without running synthesis. -/
def Tree.check (tree : Tree (List Key)) (used : List Key) (policy : Policy Key) : Bool :=
  match tree with
  | .node request children =>
    match advance request used (policy []) with
    | none => false
    | some next =>
      allIndexed children fun index child =>
        child.val.check next (fun suffix => policy (index :: suffix))
termination_by sizeOf tree
decreasing_by
  have smaller := List.sizeOf_lt_of_mem child.property
  simp_wf
  omega

theorem Tree.check_node_iff (request : Option (List Key)) (children : List (Tree (List Key)))
    (used : List Key) (policy : Policy Key) :
    (Tree.node request children).check used policy = true ↔
      ∃ next, advance request used (policy []) = some next ∧
        ∀ i : Fin children.length,
          children[i].check next (fun suffix => policy (i.val :: suffix)) = true := by
  rw [Tree.check]
  cases stepped : advance request used (policy []) with
  | none => simp
  | some next => simp [allIndexed_eq_true]

theorem Tree.check_sound : ∀ (tree : Tree (List Key)) (used : List Key) (policy : Policy Key),
    tree.check used policy = true → tree.viable used = true
  | .node request children, used, policy, wins => by
    obtain ⟨next, step, continuations⟩ := (Tree.check_node_iff request children used policy).mp wins
    apply (Tree.viable_node_iff request children used).mpr
    refine ⟨policy [], next, step, ?_⟩
    intro i
    exact Tree.check_sound children[i] next _ (continuations i)
termination_by tree => sizeOf tree
decreasing_by
  have smaller := List.sizeOf_lt_of_mem (List.getElem_mem i.isLt)
  simp_wf
  omega

theorem Tree.strategy_complete : ∀ (tree : Tree (List Key)) (used : List Key),
    tree.viable used = true → tree.check used (tree.strategy used) = true
  | .node request children, used, viable => by
    obtain ⟨⟨choice, plans⟩, chosen⟩ := Option.isSome_iff_exists.mp viable
    obtain ⟨legal, continuations⟩ := synthesize_node_legal chosen
    apply (Tree.check_node_iff request children used _).mpr
    refine ⟨choice.toList ++ used, ?_, ?_⟩
    · simpa [Tree.strategy, chosen, Plan.policy, Plan.choice] using legal
    · intro i
      obtain ⟨childPlan, childChosen, childAt⟩ := continuations i
      simp only [Fin.getElem_fin] at childChosen
      have subpolicy :
          (fun suffix => (Tree.node request children).strategy used (i.val :: suffix)) =
            children[i].strategy (choice.toList ++ used) := by
        funext suffix
        simp [Tree.strategy, chosen, childChosen, Plan.policy, childAt]
      rw [subpolicy]
      exact Tree.strategy_complete children[i] _ (by simp [Tree.viable, childChosen])
termination_by tree => sizeOf tree
decreasing_by
  have smaller := List.sizeOf_lt_of_mem (List.getElem_mem i.isLt)
  simp_wf
  omega

/-- Finite viability is equivalent to a single policy serving all delivered
prefixes. An explicit tree gives only finitely many policy calls to check. -/
theorem Tree.viable_iff_exists_policy (tree : Tree (List Key)) (used : List Key) :
    tree.viable used = true ↔ ∃ policy : Policy Key, tree.check used policy = true :=
  ⟨fun viable => ⟨tree.strategy used, tree.strategy_complete used viable⟩,
    fun ⟨policy, wins⟩ => tree.check_sound used policy wins⟩

variable {Request : Type u}

/-- One list of publication requests for each complete source path. Observation
nodes still determine the branching, but contribute no request to a matching. -/
def Tree.paths (tree : Tree Request) : List (List Request) :=
  match tree with
  | .node request [] => [request.toList]
  | .node request (first :: rest) =>
    (first :: rest).attach.flatMap fun child =>
      child.val.paths.map (fun path => request.toList ++ path)
termination_by sizeOf tree
decreasing_by
  have smaller := List.sizeOf_lt_of_mem child.property
  simp at smaller
  simp_wf
  omega

/-- A completed path can use hindsight to select a separate matching. -/
def Matches (used : List Key) : List (List Key) → Prop
  | [] => True
  | allowed :: later => ∃ key ∈ allowed, key ∉ used ∧ Matches (key :: used) later

def pathFits (used : List Key) : List (List Key) → Bool
  | [] => true
  | allowed :: later =>
    allowed.any (fun key => decide (key ∉ used) && pathFits (key :: used) later)

theorem pathFits_eq_true_iff (used : List Key) (path : List (List Key)) :
    pathFits used path = true ↔ Matches used path := by
  induction path generalizing used with
  | nil => simp [pathFits, Matches]
  | cons allowed later matched =>
    simp [pathFits, Matches, List.any_eq_true, matched]

def Tree.leafwise (tree : Tree (List Key)) (used : List Key) : Bool :=
  tree.paths.all (pathFits used)

private theorem match_prefix {request : Option (List Key)} {used next : List Key}
    {choice : Option Key} {path : List (List Key)}
    (step : advance request used choice = some next) (matched : Matches next path) :
    Matches used (request.toList ++ path) := by
  cases request <;> cases choice <;> simp [advance] at step
  · subst next
    exact matched
  · obtain ⟨⟨permitted, free⟩, rfl⟩ := step
    exact ⟨_, permitted, free, matched⟩

/-- Forgetting shared decisions leaves a feasible separate matching on every
complete path. The converse would allow each path to redo a common choice. -/
theorem Tree.viable_implies_leafwise :
    ∀ (tree : Tree (List Key)) (used : List Key),
      tree.viable used = true → tree.leafwise used = true
  | .node request children, used, viable => by
    obtain ⟨choice, next, legal, continuations⟩ :=
      (Tree.viable_node_iff request children used).mp viable
    apply List.all_eq_true.mpr
    intro path occurs
    apply (pathFits_eq_true_iff ..).mpr
    cases shape : children with
    | nil =>
      subst children
      rw [Tree.paths] at occurs
      obtain rfl := List.mem_singleton.mp occurs
      simpa using match_prefix (path := []) legal trivial
    | cons first rest =>
      subst children
      rw [Tree.paths] at occurs
      obtain ⟨child, _, prefixed⟩ := List.mem_flatMap.mp occurs
      obtain ⟨suffix, held, rfl⟩ := List.mem_map.mp prefixed
      obtain ⟨index, within, same⟩ := List.getElem_of_mem child.property
      let i : Fin (first :: rest).length := ⟨index, within⟩
      have viableChild : (first :: rest)[i].viable next = true := continuations i
      have sameChild : (first :: rest)[i] = child.val := same
      rw [← sameChild] at held
      have fitting := Tree.viable_implies_leafwise (first :: rest)[i] next viableChild
      exact match_prefix legal ((pathFits_eq_true_iff ..).mp (List.all_eq_true.mp fitting _ held))
termination_by tree => sizeOf tree
decreasing_by
  subst children
  have smaller := List.sizeOf_lt_of_mem (List.getElem_mem within)
  simp at smaller
  simp_wf
  omega

end Minerva.Experiments.FutureEvidence.FixedAliasPublication

/-- info: 'Minerva.Experiments.FutureEvidence.FixedAliasPublication.advance_preserves' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FixedAliasPublication.advance_preserves

/-- info: 'Minerva.Experiments.FutureEvidence.FixedAliasPublication.allIndexed_eq_true' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FixedAliasPublication.allIndexed_eq_true

/-- info: 'Minerva.Experiments.FutureEvidence.FixedAliasPublication.Tree.viable_node_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FixedAliasPublication.Tree.viable_node_iff

/-- info: 'Minerva.Experiments.FutureEvidence.FixedAliasPublication.Tree.check_node_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FixedAliasPublication.Tree.check_node_iff

/-- info: 'Minerva.Experiments.FutureEvidence.FixedAliasPublication.Tree.check_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FixedAliasPublication.Tree.check_sound

/-- info: 'Minerva.Experiments.FutureEvidence.FixedAliasPublication.Tree.strategy_complete' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FixedAliasPublication.Tree.strategy_complete

/-- info: 'Minerva.Experiments.FutureEvidence.FixedAliasPublication.Tree.viable_iff_exists_policy' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FixedAliasPublication.Tree.viable_iff_exists_policy

/-- info: 'Minerva.Experiments.FutureEvidence.FixedAliasPublication.pathFits_eq_true_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FixedAliasPublication.pathFits_eq_true_iff

/-- info: 'Minerva.Experiments.FutureEvidence.FixedAliasPublication.Tree.viable_implies_leafwise' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FixedAliasPublication.Tree.viable_implies_leafwise
