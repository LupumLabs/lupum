import Mathlib.Data.Fintype.EquivFin
import Std.Data.DHashMap.Lemmas
import Std.Data.HashMap.Lemmas
import Std.Data.HashSet.Lemmas

set_option autoImplicit false

/-!
# Finite rule search

Each rule requires a witness at every premise. The search expands one
layer of reachable nodes at a time and keeps a queue of rules to evaluate.
A rule waiting for a premise returns to the queue when that premise wins.
The search stops when the root wins or the reachable region is exhausted.
A losing list can be checked using the original enumerator.
-/

namespace Minerva.Transition.FiniteRuleSearch

universe u w x

variable {Node : Type u}

/-- An enumerated family of rules over a common type of premises. -/
structure Rules (Node : Type u) where
  Rule : Node → Type w
  choices : (n : Node) → List (Rule n)
  premises : {n : Node} → Rule n → List Node

/-- A tree stores the selected rule and a subtree at each of its premises. -/
inductive Tree (rules : Rules.{u,w} Node) : Node → Type (max u w) where
  | step {n : Node} (rule : rules.Rule n) (listed : rule ∈ rules.choices n)
      (children : (m : Node) → m ∈ rules.premises rule → Tree rules m) : Tree rules n

variable (rules : Rules.{u,w} Node) [DecidableEq Node] [Hashable Node]

/-- Check that the root is listed and that every enumerated rule at a listed
node has a listed premise. A rule with no premises falsifies the check at its
node. -/
def checkLosing (root : Node) (loss : List Node) : Bool :=
  let indexed := Std.HashSet.ofList loss
  indexed.contains root && loss.all (fun n =>
    (rules.choices n).all (fun r => (rules.premises r).any indexed.contains))

theorem checkLosing_iff (root : Node) (loss : List Node) :
    checkLosing rules root loss = true ↔ root ∈ loss ∧
      ∀ n ∈ loss, ∀ r ∈ rules.choices n, ∃ m ∈ rules.premises r, m ∈ loss := by
  simp only [checkLosing, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    Std.HashSet.contains_iff_mem, Std.HashSet.mem_ofList, List.contains_iff_mem]

/-- A checked losing list excludes a finite derivation at the root. -/
theorem checkLosing_sound {root : Node} {loss : List Node}
    (checked : checkLosing rules root loss = true) : ¬ Nonempty (Tree rules root) := by
  obtain ⟨inLoss, blocked⟩ := (checkLosing_iff rules root loss).1 checked
  clear checked
  intro ⟨tree⟩
  induction tree with
  | step r listed _ ih =>
    obtain ⟨m, premise, hm⟩ := blocked _ inLoss r listed
    exact ih m premise hm

-- Cache each expanded rule for the winning rounds.
private structure ListedRule (rules : Rules.{u,w} Node) (n : Node) where
  rule : rules.Rule n
  listed : rule ∈ rules.choices n
  premises : List Node
  expands : premises = rules.premises rule

private def cacheRule {n : Node} (r : {r : rules.Rule n // r ∈ rules.choices n}) :
    ListedRule rules n :=
  ⟨r.val, r.property, rules.premises r.val, rfl⟩

private def cacheRules (n : Node) : List (ListedRule rules n) :=
  (rules.choices n).attach.map (cacheRule rules)

private structure Vertex (rules : Rules.{u,w} Node) where
  node : Node
  choices : List (ListedRule rules node)
  enumerates : choices = cacheRules rules node

private def Vertex.expansion (v : Vertex rules) : List Node :=
  v.choices.flatMap ListedRule.premises

omit [DecidableEq Node] [Hashable Node] in
private theorem Vertex.mem_cached (v : Vertex rules) {r : rules.Rule v.node}
    (listed : r ∈ rules.choices v.node) : cacheRule rules ⟨r, listed⟩ ∈ v.choices :=
  v.enumerates.symm ▸ List.mem_map_of_mem (List.mem_attach _ _)

omit [DecidableEq Node] [Hashable Node] in
private theorem Vertex.mem_expansion (v : Vertex rules) {r : rules.Rule v.node}
    (listed : r ∈ rules.choices v.node) {m : Node} (required : m ∈ rules.premises r) :
    m ∈ v.expansion rules :=
  List.mem_flatMap.2 ⟨cacheRule rules ⟨r, listed⟩, v.mem_cached rules listed, required⟩

-- Every premise of an expanded node has been expanded or queued.
private structure Frontier (rules : Rules.{u,w} Node) (root : Node) where
  seen : Std.HashSet Node
  todo : List Node
  fresh : ∀ n ∈ todo, n ∉ seen
  containsRoot : root ∈ seen ∨ root ∈ todo
  covers : ∀ n ∈ seen, ∀ r ∈ rules.choices n,
    ∀ m ∈ rules.premises r, m ∈ seen ∨ m ∈ todo

private def Frontier.newVertices {root : Node} (f : Frontier rules root) : List (Vertex rules) :=
  f.todo.map fun n => ⟨n, cacheRules rules n, rfl⟩

private theorem mem_insertMany {s : Std.HashSet Node} {todo : List Node} {n : Node} :
    n ∈ s.insertMany todo ↔ n ∈ s ∨ n ∈ todo := by
  rw [Std.HashSet.mem_insertMany_list, List.contains_iff_mem]

private theorem mem_indexedList {xs : List Node} {n : Node} :
    n ∈ (Std.HashSet.ofList xs).toList ↔ n ∈ xs := by
  rw [Std.HashSet.mem_toList, Std.HashSet.mem_ofList, List.contains_iff_mem]

private def Frontier.advance {root : Node} (f : Frontier rules root)
    (layer : List (Vertex rules)) (enumerated : layer = f.newVertices rules) : Frontier rules root :=
  let seen := f.seen.insertMany f.todo
  let candidates := layer.flatMap (Vertex.expansion rules)
  let todo := (Std.HashSet.ofList (candidates.filter (fun n => decide (n ∉ seen)))).toList
  { seen := seen
    todo := todo
    fresh := fun _ hn => of_decide_eq_true (List.mem_filter.1 (mem_indexedList.1 hn)).2
    containsRoot := Or.inl (mem_insertMany.2 f.containsRoot)
    covers := by
      intro n hn r hr m hm
      rcases mem_insertMany.1 hn with expanded | queued
      · exact Or.inl (mem_insertMany.2 (f.covers n expanded r hr m hm))
      · by_cases hit : m ∈ seen
        · exact Or.inl hit
        · let v : Vertex rules := ⟨n, cacheRules rules n, rfl⟩
          have listed : v ∈ layer := enumerated.symm ▸ List.mem_map_of_mem queued
          have candidate : m ∈ candidates :=
            List.mem_flatMap.2 ⟨v, listed, v.mem_expansion rules hr hm⟩
          exact Or.inr (mem_indexedList.2 (List.mem_filter.2 ⟨candidate, decide_eq_true hit⟩)) }

private noncomputable def remaining [Finite Node] (seen : List Node) : Nat :=
  @Fintype.card Node (Fintype.ofFinite Node) - seen.toFinset.card

omit [Hashable Node] in
private theorem remaining_decreases [Finite Node] {before after : List Node} {n : Node}
    (subset : before ⊆ after) (fresh : n ∉ before) (hit : n ∈ after) :
    remaining after < remaining before := by
  letI := Fintype.ofFinite Node
  have incl : before.toFinset ⊆ after.toFinset := fun _ hn =>
    List.mem_toFinset.2 (subset (List.mem_toFinset.1 hn))
  have noReverse : ¬after.toFinset ⊆ before.toFinset := fun rev =>
    fresh (List.mem_toFinset.1 (rev (List.mem_toFinset.2 hit)))
  have grows := Finset.card_lt_card (ssubset_iff_subset_not_subset.2 ⟨incl, noReverse⟩)
  exact Nat.sub_lt_sub_left (grows.trans_le (Finset.card_le_univ _)) grows

private theorem Frontier.advance_decreases [Finite Node] {root : Node} (f : Frontier rules root)
    (layer : List (Vertex rules)) (enumerated : layer = f.newVertices rules)
    (more : f.todo ≠ []) :
    remaining (f.advance rules layer enumerated).seen.toList < remaining f.seen.toList := by
  obtain ⟨n, hn⟩ := List.exists_mem_of_ne_nil _ more
  refine remaining_decreases (fun _ h => Std.HashSet.mem_toList.2
    (mem_insertMany.2 (Or.inl (Std.HashSet.mem_toList.1 h))))
    (fun old => f.fresh n hn (Std.HashSet.mem_toList.1 old)) ?_
  exact Std.HashSet.mem_toList.2 (mem_insertMany.2 (Or.inr hn))

-- The builder keeps just the witnesses it can use for this rule. This leaves
-- the search's winner table available for in-place updates.
private def childWitnesses {W : Node → Type x} (won : Std.DHashMap Node W)
    (premises : List Node) (ready : ∀ n ∈ premises, n ∈ won) :
    {children : Std.DHashMap Node W // ∀ n ∈ premises, n ∈ children} :=
  let entries := premises.attach.map (fun n => (⟨n.val, won.get n.val (ready n.val n.property)⟩ :
    Σ n : Node, W n))
  ⟨Std.DHashMap.ofList entries, by
    intro n hn
    apply Std.DHashMap.mem_ofList.2
    apply List.contains_iff_mem.2
    simpa [entries, List.map_map, Function.comp_def, List.attach_map_subtype_val] using hn⟩

private abbrev Job (rules : Rules.{u,w} Node) := Σ n, ListedRule rules n

-- Keep the complete rule for witness construction and the suffix for the next scan.
private structure Cursor (rules : Rules.{u,w} Node) where
  job : Job rules
  pending : List Node
  required : pending ⊆ job.2.premises

private def Cursor.start (job : Job rules) : Cursor rules :=
  ⟨job, job.2.premises, fun _ h => h⟩

variable {W : Node → Type x}

private def Cursor.Checked (c : Cursor rules) (won : Std.DHashMap Node W) : Prop :=
  ∀ m ∈ c.job.2.premises, m ∈ c.pending ∨ m ∈ won

private theorem Cursor.start_checked (job : Job rules) (won : Std.DHashMap Node W) :
    (Cursor.start rules job).Checked rules won :=
  fun _ h => Or.inl h

private theorem Cursor.checked_insert {c : Cursor rules} {won : Std.DHashMap Node W}
    (checked : c.Checked rules won) {n : Node} (witness : W n) :
    c.Checked rules (won.insert n witness) :=
  fun m h => (checked m h).imp_right (fun hit => Std.DHashMap.mem_insert.2 (Or.inr hit))

omit [DecidableEq Node] [Hashable Node] in
private theorem true_of_mem_takeWhile {test : Node → Bool} {m : Node} {xs : List Node}
    (hit : m ∈ xs.takeWhile test) : test m = true := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases good : test x = true
    · rcases List.mem_cons.1 (List.takeWhile_cons_of_pos good ▸ hit) with same | later
      · exact same.symm ▸ good
      · exact ih later
    · simp [good] at hit

private def Cursor.skipWon (c : Cursor rules) (won : Std.DHashMap Node W) : Cursor rules :=
  ⟨c.job, c.pending.dropWhile (fun m => decide (m ∈ won)),
    fun _ h => c.required (List.dropWhile_subset _ h)⟩

private theorem Cursor.skipWon_checked {c : Cursor rules} {won : Std.DHashMap Node W}
    (checked : c.Checked rules won) : (c.skipWon rules won).Checked rules won := by
  intro m hm
  apply (checked m hm).elim ?_ Or.inr
  intro pending
  let test (n : Node) := decide (n ∈ won)
  have split : c.pending.takeWhile test ++ c.pending.dropWhile test = c.pending :=
    List.takeWhile_append_dropWhile
  have hit : m ∈ c.pending.takeWhile test ++ c.pending.dropWhile test := split.symm ▸ pending
  rcases List.mem_append.1 hit with skipped | suffix
  · have good : test m = true := true_of_mem_takeWhile skipped
    exact Or.inr (of_decide_eq_true good)
  · exact Or.inl suffix

private def Vertex.jobs (v : Vertex rules) : List (Cursor rules) :=
  v.choices.map (fun r => Cursor.start rules ⟨v.node, r⟩)

private abbrev WaitIndex (rules : Rules.{u,w} Node) := Std.HashMap Node (List (Cursor rules))

private def waitingAt (waiting : WaitIndex rules) (n : Node) : List (Cursor rules) :=
  waiting.getD n []

private def watch (waiting : WaitIndex rules) (n : Node) (c : Cursor rules) : WaitIndex rules :=
  waiting.insert n (c :: waitingAt rules waiting n)

private theorem watch_preserves (waiting : WaitIndex rules) (n : Node) (c : Cursor rules)
    {m : Node} {k : Cursor rules} (hk : k ∈ waitingAt rules waiting m) :
    k ∈ waitingAt rules (watch rules waiting n c) m := by
  rw [waitingAt, watch, Std.HashMap.getD_insert]
  split
  · rename_i same
    have equal := beq_iff_eq.1 same
    subst m
    exact List.mem_cons_of_mem c hk
  · exact hk

private theorem watch_checked {waiting : WaitIndex rules} {won : Std.DHashMap Node W}
    (previous : ∀ m, ∀ k ∈ waitingAt rules waiting m, k.Checked rules won)
    (n : Node) {c : Cursor rules} (checked : c.Checked rules won) :
    ∀ m, ∀ k ∈ waitingAt rules (watch rules waiting n c) m, k.Checked rules won := by
  intro m k hit
  by_cases same : m = n
  · subst m
    rw [waitingAt, watch, Std.HashMap.getD_insert_self] at hit
    exact (List.mem_cons.1 hit).elim (fun eq => eq.symm ▸ checked) (previous n k)
  · apply previous m k
    simpa only [waitingAt, watch, Std.HashMap.getD_insert, beq_iff_eq,
      Ne.symm same, if_false] using hit

private def Accounted (won : Std.DHashMap Node W) (queue : List (Cursor rules))
    (waiting : WaitIndex rules) (job : Job rules) : Prop :=
  job.1 ∈ won ∨ (∃ c ∈ queue, c.job = job) ∨
    ∃ m ∈ job.2.premises, m ∉ won ∧ ∃ c ∈ waitingAt rules waiting m, c.job = job

-- Skipped premises have witnesses. Every explored rule is still represented.
private structure Agenda (rules : Rules.{u,w} Node) (W : Node → Type x) (root : Node)
    (region : Std.HashSet Node) where
  won : Std.DHashMap Node W
  queue : List (Cursor rules)
  waiting : WaitIndex rules
  queueChecked : ∀ c ∈ queue, c.Checked rules won
  waitingChecked : ∀ m, ∀ c ∈ waitingAt rules waiting m, c.Checked rules won
  rootMissing : root ∉ won
  accounted : ∀ n ∈ region, ∀ (r : rules.Rule n) (listed : r ∈ rules.choices n),
    Accounted rules won queue waiting ⟨n, cacheRule rules ⟨r, listed⟩⟩

private def Agenda.includeLayer {root : Node} (f : Frontier rules root)
    (a : Agenda rules W root f.seen) (layer : List (Vertex rules))
    (enumerated : layer = f.newVertices rules) : Agenda rules W root (f.seen.insertMany f.todo) :=
  { won := a.won
    queue := layer.flatMap (Vertex.jobs rules) ++ a.queue
    waiting := a.waiting
    queueChecked := by
      intro c h
      rcases List.mem_append.1 h with fresh | old
      · obtain ⟨v, _, candidate⟩ := List.mem_flatMap.1 fresh
        obtain ⟨r, _, rfl⟩ := List.mem_map.1 candidate
        exact Cursor.start_checked rules ⟨v.node, r⟩ a.won
      · exact a.queueChecked c old
    waitingChecked := a.waitingChecked
    rootMissing := a.rootMissing
    accounted := by
      intro n hn r hr
      rcases mem_insertMany.1 hn with old | fresh
      · rcases a.accounted n old r hr with settled | ⟨c, queued, same⟩ | blocked
        · exact Or.inl settled
        · exact Or.inr (Or.inl ⟨c, List.mem_append_right _ queued, same⟩)
        · exact Or.inr (Or.inr blocked)
      · let v : Vertex rules := ⟨n, cacheRules rules n, rfl⟩
        have listed : v ∈ layer := enumerated.symm ▸ List.mem_map_of_mem fresh
        exact Or.inr (Or.inl ⟨Cursor.start rules ⟨n, cacheRule rules ⟨r, hr⟩⟩,
          List.mem_append_left _ (List.mem_flatMap.2
            ⟨v, listed, List.mem_map_of_mem (v.mem_cached rules hr)⟩), rfl⟩) }

private def Agenda.enqueue {root : Node} {region : Std.HashSet Node}
    (a : Agenda rules W root region) (jobs : List (Job rules)) : Agenda rules W root region :=
  { a with
    queue := a.queue ++ jobs.map (Cursor.start rules)
    queueChecked := by
      intro c h
      rcases List.mem_append.1 h with old | fresh
      · exact a.queueChecked c old
      · obtain ⟨job, _, rfl⟩ := List.mem_map.1 fresh
        exact Cursor.start_checked rules job a.won
    accounted := by
      intro n hn r hr
      rcases a.accounted n hn r hr with settled | ⟨c, queued, same⟩ | blocked
      · exact Or.inl settled
      · exact Or.inr (Or.inl ⟨c, List.mem_append_left _ queued, same⟩)
      · exact Or.inr (Or.inr blocked) }

private def Agenda.replaceHead {root : Node} {region : Std.HashSet Node}
    (a : Agenda rules W root region) {head : Cursor rules} {rest : List (Cursor rules)}
    (dequeued : a.queue = head :: rest) (update : WaitIndex rules → WaitIndex rules)
    (handled : Accounted rules a.won rest (update a.waiting) head.job)
    (preserve : ∀ {m k}, k ∈ waitingAt rules a.waiting m →
      k ∈ waitingAt rules (update a.waiting) m)
    (checked : ∀ m, ∀ c ∈ waitingAt rules (update a.waiting) m, c.Checked rules a.won) :
    Agenda rules W root region :=
  { a with
    queue := rest
    waiting := update a.waiting
    queueChecked := fun c hit => a.queueChecked c (dequeued.symm ▸ List.mem_cons_of_mem _ hit)
    waitingChecked := checked
    accounted := by
      intro n hn r hr
      rcases a.accounted n hn r hr with settled | ⟨c, queued, same⟩ |
        ⟨m, hm, missing, blocked, waiting, owner⟩
      · exact Or.inl settled
      · rcases List.mem_cons.1 (dequeued ▸ queued) with rfl | later
        · exact same ▸ handled
        · exact Or.inr (Or.inl ⟨c, later, same⟩)
      · exact Or.inr (Or.inr ⟨m, hm, missing, blocked, preserve waiting, owner⟩) }

private theorem waitingAt_erase_subset {waiting : WaitIndex rules} {m n : Node}
    {c : Cursor rules} (hit : c ∈ waitingAt rules (waiting.erase n) m) :
    c ∈ waitingAt rules waiting m := by
  rw [waitingAt, Std.HashMap.getD_erase] at hit
  split at hit
  · exact (List.not_mem_nil hit).elim
  · exact hit

private def Agenda.wake {root : Node} {region : Std.HashSet Node}
    (a : Agenda rules W root region) {head : Cursor rules} {rest : List (Cursor rules)}
    (dequeued : a.queue = head :: rest) (witness : W head.job.1) (other : head.job.1 ≠ root) :
    Agenda rules W root region :=
  let n := head.job.1
  { won := a.won.insert n witness
    queue := waitingAt rules a.waiting n ++ rest
    waiting := a.waiting.erase n
    queueChecked := by
      intro c hit
      exact Cursor.checked_insert rules ((List.mem_append.1 hit).elim (a.waitingChecked n c)
        (fun h => a.queueChecked c (dequeued.symm ▸ List.mem_cons_of_mem _ h))) witness
    waitingChecked := fun m c hit =>
      Cursor.checked_insert rules (a.waitingChecked m c (waitingAt_erase_subset rules hit)) witness
    rootMissing := by
      intro hit
      rcases Std.DHashMap.mem_insert.1 hit with same | old
      · exact other (eq_of_beq same)
      · exact a.rootMissing old
    accounted := by
      intro node hn r hr
      rcases a.accounted node hn r hr with settled | ⟨c, queued, owner⟩ |
        ⟨m, hm, missing, blocked, waiting, sameJob⟩
      · exact Or.inl (Std.DHashMap.mem_insert.2 (Or.inr settled))
      · rcases List.mem_cons.1 (dequeued ▸ queued) with same | later
        · have sameNode : n = node :=
            (congrArg (fun work : Cursor rules => work.job.1) same).symm.trans
              (congrArg Sigma.fst owner)
          exact Or.inl (Std.DHashMap.mem_insert.2 (Or.inl (beq_iff_eq.2 sameNode)))
        · exact Or.inr (Or.inl ⟨c, List.mem_append_right _ later, owner⟩)
      · by_cases same : m = n
        · exact Or.inr (Or.inl ⟨blocked, List.mem_append_left _ (same ▸ waiting), sameJob⟩)
        · have stillMissing : m ∉ a.won.insert n witness := by
            simp only [Std.DHashMap.mem_insert, beq_iff_eq, Ne.symm same, false_or, missing, not_false_eq_true]
          have stillWaiting : blocked ∈ waitingAt rules (a.waiting.erase n) m := by
            simpa only [waitingAt, Std.HashMap.getD_erase, beq_iff_eq, Ne.symm same, if_false] using waiting
          exact Or.inr (Or.inr ⟨m, hm, stillMissing, blocked, stillWaiting, sameJob⟩) }

variable (build : ∀ {n : Node} (r : rules.Rule n), r ∈ rules.choices n →
  ((m : Node) → m ∈ rules.premises r → W m) → W n)

private abbrev Settled (rules : Rules.{u,w} Node) (W : Node → Type x)
    (root : Node) (region : Std.HashSet Node) :=
  {a : Agenda rules W root region // a.queue = []}

private def saturate [Finite Node] {root : Node} {region : Std.HashSet Node}
    (a : Agenda rules W root region) : W root ⊕ Settled rules W root region :=
  match dequeued : a.queue with
  | [] => .inr ⟨a, dequeued⟩
  | head :: rest =>
    if known : head.job.1 ∈ a.won then
      saturate (a.replaceHead rules dequeued id (Or.inl known) (fun h => h) a.waitingChecked)
    else
      let next := head.skipWon rules a.won
      have checked := Cursor.skipWon_checked rules
        (a.queueChecked head (dequeued.symm ▸ List.mem_cons_self))
      match pending : next.pending with
      | m :: _ =>
        have required := next.required (pending.symm ▸ List.mem_cons_self)
        have missing : m ∉ a.won := by
          have stop := List.head?_dropWhile_not (fun x => decide (x ∈ a.won)) head.pending
          change (match next.pending.head? with
            | some x => decide (x ∈ a.won) = false
            | none => True) at stop
          exact of_decide_eq_false (by simpa only [pending, List.head?_cons] using stop)
        let update := fun waiting => watch rules waiting m next
        have waiting : next ∈ waitingAt rules (update a.waiting) m := by
          simp [update, watch, waitingAt, Std.HashMap.getD_insert_self]
        saturate (a.replaceHead rules dequeued update
          (Or.inr (Or.inr ⟨m, required, missing, next, waiting, rfl⟩))
          (watch_preserves rules a.waiting m next) (watch_checked rules a.waitingChecked m checked))
      | [] =>
        have ready (m : Node) (hm : m ∈ head.job.2.premises) : m ∈ a.won :=
          (checked m hm).resolve_left (fun h => List.not_mem_nil (pending ▸ h))
        let children := childWitnesses a.won head.job.2.premises ready
        let witness := build head.job.2.rule head.job.2.listed (fun m hm =>
          children.val.get m (children.property m (head.job.2.expands.symm ▸ hm)))
        if same : head.job.1 = root then .inl (same ▸ witness)
        else saturate (a.wake rules dequeued witness same)
termination_by (remaining a.won.keys, a.queue.length)
decreasing_by
  · rw [dequeued]
    exact Prod.Lex.right _ (Nat.lt_succ_self _)
  · rw [dequeued]
    exact Prod.Lex.right _ (Nat.lt_succ_self _)
  · apply Prod.Lex.left
    refine remaining_decreases ?_ (fun h => known (Std.DHashMap.mem_keys.1 h)) ?_
    · intro _ h
      exact Std.DHashMap.mem_keys.2 (Std.DHashMap.mem_insert.2 (Or.inr (Std.DHashMap.mem_keys.1 h)))
    · exact Std.DHashMap.mem_keys.2 (Std.DHashMap.mem_insert.2 (Or.inl (beq_iff_eq.2 rfl)))

private def losing {root : Node} (f : Frontier rules root) (finished : f.todo = [])
    (settled : Settled rules W root f.seen) : {loss : List Node // checkLosing rules root loss = true} :=
  let a := settled.val
  let loss := f.seen.toList.filter (fun n => decide (n ∉ a.won))
  ⟨loss, (checkLosing_iff rules root loss).2 (by
    have dismiss {n : Node} (h : n ∈ f.todo) : False :=
      List.not_mem_nil (finished ▸ h)
    refine ⟨List.mem_filter.2 ⟨Std.HashSet.mem_toList.2 (f.containsRoot.resolve_right dismiss),
      decide_eq_true a.rootMissing⟩, ?_⟩
    intro n hn r hr
    obtain ⟨reached, missing⟩ := List.mem_filter.1 hn
    rcases a.accounted n (Std.HashSet.mem_toList.1 reached) r hr with won | ⟨_, queued, _⟩ | ⟨m, hm, blocked, _⟩
    · exact (of_decide_eq_true missing won).elim
    · exact (List.not_mem_nil (settled.property ▸ queued)).elim
    · have covered := (f.covers _ (Std.HashSet.mem_toList.1 reached) r hr m hm).resolve_right dismiss
      exact ⟨m, hm, List.mem_filter.2 ⟨Std.HashSet.mem_toList.2 covered, decide_eq_true blocked⟩⟩)⟩

private abbrev EarlyRule (rules : Rules.{u,w} Node) (n : Node) :=
  {r : rules.Rule n // r ∈ rules.choices n ∧ rules.premises r = []}

private def earlyJobs (early : (n : Node) → Option (EarlyRule rules n))
    (todo : List Node) : List (Job rules) :=
  todo.filterMap (fun n => (early n).map (fun r =>
    ⟨n, ⟨r.val, r.property.1, [], r.property.2.symm⟩⟩))

private def search [Finite Node] (early : (n : Node) → Option (EarlyRule rules n))
    {root : Node} (f : Frontier rules root) (a : Agenda rules W root f.seen) :
    W root ⊕ {loss : List Node // checkLosing rules root loss = true} :=
  match saturate rules build a with
  | .inl found => .inl found
  | .inr settled =>
    if finished : f.todo = [] then .inr (losing rules f finished settled)
    else
      match saturate rules build (settled.val.enqueue rules (earlyJobs rules early f.todo)) with
      | .inl found => .inl found
      | .inr probed =>
        let layer := f.newVertices rules
        let next := f.advance rules layer rfl
        search early next (probed.val.includeLayer rules f layer rfl)
termination_by remaining f.seen.toList
decreasing_by exact f.advance_decreases rules _ rfl finished

/-- Build each winning node once, from previously built witnesses for its
premises. The optional probe supplies certified premise-free rules to try
before expanding each reachable layer. If exploration closes without a
root witness, return a checked losing list. -/
def solveWith [Finite Node] {W : Node → Type x}
    (build : ∀ {n : Node} (r : rules.Rule n), r ∈ rules.choices n →
      ((m : Node) → m ∈ rules.premises r → W m) → W n) (root : Node)
    (early : (n : Node) → Option {r : rules.Rule n //
        r ∈ rules.choices n ∧ rules.premises r = []} := fun _ => none) :
    W root ⊕ {loss : List Node // checkLosing rules root loss = true} :=
  let f : Frontier rules root :=
    ⟨∅, [root], (fun _ _ => Std.HashSet.not_mem_empty), Or.inr List.mem_cons_self,
      fun _ h => (Std.HashSet.not_mem_empty h).elim⟩
  search rules build early f ⟨∅, [], ∅,
    (fun _ h => (List.not_mem_nil h).elim), (fun _ _ h => by simp [waitingAt] at h),
    Std.DHashMap.not_mem_empty, fun _ h => (Std.HashSet.not_mem_empty h).elim⟩

/-- Return a finite derivation or a checked list of losing nodes. -/
def solve [Finite Node] (root : Node) :
    Tree rules root ⊕ {loss : List Node // checkLosing rules root loss = true} :=
  solveWith rules (fun r listed children => .step r listed children) root

end Minerva.Transition.FiniteRuleSearch

/-- info: 'Minerva.Transition.FiniteRuleSearch.checkLosing_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FiniteRuleSearch.checkLosing_iff

/-- info: 'Minerva.Transition.FiniteRuleSearch.checkLosing_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FiniteRuleSearch.checkLosing_sound

/-- info: 'Minerva.Transition.FiniteRuleSearch.solveWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FiniteRuleSearch.solveWith

/-- info: 'Minerva.Transition.FiniteRuleSearch.solve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FiniteRuleSearch.solve
