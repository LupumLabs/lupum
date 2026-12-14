import Minerva.Transition.FixedCapCoverDepth

set_option autoImplicit false

/-! # Counterexamples to unqualified pruning and FIFO probe ordering

Two finite typed tables have cap zero and fee-zero rows throughout. The
late-arrival table also has a one-row mutation to test grafting a suffix onto
an earlier prefix. Both tables use shared finite carriers. The halt view is
unreachable in the late-arrival table. The middle view and the additional
test states z and w are unreachable from the FIFO root.
-/

namespace Minerva.Transition.FixedCapCoverDepthExamples

open TypedExitTesting PairedRowSpend PairedRowBudget FixedCapHistory FixedCapNormal
  FixedCapCover FixedCapCoverDepth

inductive Model
  | late (extra : Bool)
  | fifo

inductive View | start | middle | test | halt
  deriving DecidableEq

inductive Endpoint | x | y | z | w
  deriving DecidableEq

def State : View → Type
  | .start | .middle => Bool
  | .test => Endpoint
  | .halt => Unit

inductive Action : View → Type
  | first : Action .start
  | second : Action .start
  | step : Action .middle
  | test : Action .test

def Reply : (m : Model) → {v : View} → Action v → Type
  | _, _, .first | _, _, .step | .late _, _, .second => Unit
  | .fifo, _, .second => Bool
  | _, _, .test => Empty

def destination : (m : Model) → {v : View} → Action v → View
  | .late _, _, .first => .middle
  | .late _, _, .second | .fifo, _, .first | _, _, .step => .test
  | .fifo, _, .second | _, _, .test => .halt

def targets : (m : Model) → {v : View} → (a : Action v) →
    Reply m a → State v → List (State (destination m a))
  | .late _, _, .first, (), s => [s]
  | .late _, _, .second, (), false => [.x]
  | .late _, _, .second, (), true => [.z, .w]
  | .fifo, _, .first, (), false => [.x]
  | .fifo, _, .first, (), true => [.y]
  | .fifo, _, .second, false, false | .fifo, _, .second, true, true => [()]
  | .fifo, _, .second, _, _ => []
  | .late _, _, .step, (), false | .fifo, _, .step, (), false => [.x, .y]
  | .late _, _, .step, (), true | .fifo, _, .step, (), true => [.z]
  | .late _, _, .test, r, _ | .fifo, _, .test, r, _ => nomatch r

/-- The reasons are p = false and q = true. The mutation adds q to w. -/
def reasons : Model → {v : View} → Action v → State v → List Bool
  | .late _, _, .test, .x | .late _, _, .test, .y => [false, true]
  | .late true, _, .test, .w => [false, true]
  | .late _, _, .test, _ => [false]
  | .fifo, _, .test, .x => [true]
  | .fifo, _, .test, _ => [false]
  | _, _, _, _ => []

def row {v : View} (m : Model) (s : State v) (a : Action v) :
    ((Σ _ : Reply m a, State (destination m a)) ⊕ Bool) → Prop
  | .inl ⟨r, t⟩ => t ∈ targets m a r s
  | .inr z => z ∈ reasons m a s

abbrev arena (m : Model) : Interface where
  View := View
  State := State
  Command := Action
  Response := Reply m
  next := fun {v} {a} _ => destination m a
  Terminal := Bool
  row := row m
  total := by
    intro v s a
    cases a with
    | first =>
      cases m <;> cases s <;> exact ⟨.inl ⟨(), _⟩, List.Mem.head _⟩
    | second =>
      cases m with
      | late _ => cases s <;> exact ⟨.inl ⟨(), _⟩, List.Mem.head _⟩
      | fifo => cases s <;> first | exact ⟨.inl ⟨false, ()⟩, List.Mem.head _⟩ | exact ⟨.inl ⟨true, ()⟩, List.Mem.head _⟩
    | step => cases m <;> cases s <;> exact ⟨.inl ⟨(), _⟩, List.Mem.head _⟩
    | test =>
      cases m with
      | late extra => cases extra <;> cases s <;> exact ⟨.inr _, List.Mem.head _⟩
      | fifo => cases s <;> exact ⟨.inr _, List.Mem.head _⟩

def price (m : Model) : Pricing (arena m) := uniform (fun _ => 0)

def replies : (m : Model) → {v : View} → (a : Action v) → List (Reply m a)
  | _, _, .first | _, _, .step | .late _, _, .second => [()]
  | .fifo, _, .second => [false, true]
  | _, _, .test => []

private theorem all_replies {m : Model} {v : View} {a : Action v} (r : Reply m a) :
    r ∈ replies m a := by
  cases a with
  | first | step => cases r; exact List.Mem.head _
  | second => cases m <;> cases r <;> simp [replies]
  | test => exact nomatch r

private def outcomes {v : View} (m : Model) (s : State v) (a : Action v) :
    List ((Σ _ : Reply m a, State (destination m a)) ⊕ Bool) :=
  (replies m a).flatMap (fun r => (targets m a r s).map fun t => .inl ⟨r, t⟩) ++
    (reasons m a s).map Sum.inr

private theorem outcomes_exact {m : Model} {v : View} (s : State v) (a : Action v)
    (o : (Σ _ : Reply m a, State (destination m a)) ⊕ Bool) : o ∈ outcomes m s a ↔ row m s a o := by
  cases o with
  | inl pair =>
    obtain ⟨r, t⟩ := pair
    simp only [outcomes, List.mem_append, List.mem_flatMap, List.mem_map, Sum.inl.injEq,
      reduceCtorEq, and_false, exists_const, or_false, row]
    constructor
    · rintro ⟨r', _, t', ht, eq⟩
      cases eq
      exact ht
    · exact fun ht => ⟨r, all_replies r, t, ht, rfl⟩
  | inr z => simp [outcomes, row]

def table (m : Model) : Table (price m) where
  views := [.start, .middle, .test, .halt]
  states
    | .start | .middle => [false, true]
    | .test => [.x, .y, .z, .w]
    | .halt => [()]
  commands
    | .start => [.first, .second]
    | .middle => [.step]
    | .test => [.test]
    | .halt => []
  responses := replies m
  allViews v := by cases v <;> simp
  allStates := by intro v s; cases v <;> cases s <;> simp
  allCommands := by intro v a; cases a <;> simp
  allResponses := all_replies
  rows s a := (outcomes m s a).map fun o => (o, 0)
  exactRow s a o inc := by
    simp only [List.mem_map, Prod.mk.injEq]
    change (∃ x, x ∈ outcomes m s a ∧ x = o ∧ 0 = inc) ↔ row m s a o ∧ inc = 0
    simp [outcomes_exact, eq_comm (a := 0)]

private def snapshot {v : View} (m : Model) (ss : List (State v)) (zs : List Bool) :
    Residual (arena m) v :=
  ⟨initial (fun s => s ∈ ss), fun z => z ∈ zs, True⟩

private def afterReasons {v : View} (m : Model) (ss : List (State v)) (zs : List Bool)
    (a : Action v) := zs ++ ss.flatMap (reasons m a)

private theorem mem_reasons {v : View} (m : Model) (ss : List (State v)) (zs : List Bool)
    (a : Action v) (z : Bool) :
    ReasonAt (snapshot m ss zs) a z ↔ z ∈ afterReasons m ss zs a := by
  change (z ∈ zs ∨ ∃ s k, (s ∈ ss ∧ k = 0) ∧ z ∈ reasons m a s) ↔ _
  simp [afterReasons]

private theorem all_affordable {v : View} (m : Model) (ss : List (State v)) (zs : List Bool)
    (a : Action v) : WithinAfter (price m) 0 (snapshot m ss zs) a := by
  apply (withinAfter_iff_rows ..).2
  refine ⟨True.intro, ?_⟩
  rintro s _ ⟨_, rfl⟩ o _ ⟨_, rfl⟩
  exact Nat.le_refl _

private theorem snapshot_step {v : View} (m : Model) (ss : List (State v)) (zs : List Bool)
    (a : Action v) (r : Reply m a) :
    step (price m) 0 (snapshot m ss zs) a r =
      snapshot m (ss.flatMap (targets m a r)) (afterReasons m ss zs a) := by
  have hist : advance (price m) (snapshot m ss zs).history a r =
      (snapshot m (ss.flatMap (targets m a r)) (afterReasons m ss zs a)).history := by
    funext t k
    apply propext
    change (∃ s past inc, (s ∈ ss ∧ past = 0) ∧ (t ∈ targets m a r s ∧ inc = 0) ∧
      k = past + inc) ↔ t ∈ ss.flatMap (targets m a r) ∧ k = 0
    simp only [List.mem_flatMap]
    constructor
    · rintro ⟨s, _, _, ⟨hs, rfl⟩, ⟨ht, rfl⟩, rfl⟩
      exact ⟨⟨s, hs, ht⟩, rfl⟩
    · rintro ⟨⟨s, hs, ht⟩, rfl⟩
      exact ⟨s, 0, 0, ⟨hs, rfl⟩, ⟨ht, rfl⟩, rfl⟩
  have zs' := funext (fun z => propext (mem_reasons m ss zs a z))
  have cost := propext (iff_true_intro (all_affordable m ss zs a))
  unfold step
  rw [hist, zs', cost]
  rfl

noncomputable def initialPair (m : Model) : Pair (arena m) 0 .start :=
  (normalize 0 (snapshot m [false] []), normalize 0 (snapshot m [true] []))

/-- Both initial nodes are the canonical roots of genuine singleton
zero-spend histories with empty earlier reason masks. -/
theorem initial_pair_from_histories (m : Model) :
    initialPair m =
      (normalize 0 (root (initial (fun s : (arena m).State .start => s = false))),
       normalize 0 (root (initial (fun s : (arena m).State .start => s = true)))) := by
  have singleton (side : Bool) :
      snapshot m (v := .start) [side] [] = root (initial (fun s => s = side)) := by
    have state : (fun s : State .start => s ∈ [side]) = (fun s => s = side) := by
      funext s
      exact propext List.mem_singleton
    have mask : (fun z : Bool => z ∈ ([] : List Bool)) = (fun _ => False) := by
      funext z
      simp
    exact congrArg₂ (fun U Z => (⟨initial U, Z, True⟩ : Residual (arena m) .start)) state mask
  exact Prod.ext (congrArg (normalize 0) (singleton false)) (congrArg (normalize 0) (singleton true))

private def value (m : Model) : {v : View} → Query (arena m) v →
    List (State v) → List Bool → Prop
  | _, .live, ss, _ => ss ≠ []
  | _, .seen z, _, zs => z ∈ zs
  | _, .within, _, _ | _, .withinAfter _, _, _ => True
  | _, .sourceAt a z, ss, zs => z ∈ afterReasons m ss zs a
  | _, .follow a r q, ss, zs => value m q (ss.flatMap (targets m a r)) (afterReasons m ss zs a)

private theorem holds_snapshot (m : Model) {v : (arena m).View} (q : Query (arena m) v)
    (ss : List (State v)) (zs : List Bool) :
    q.Holds (price m) 0 (snapshot m ss zs) ↔ value m q ss zs := by
  induction q generalizing zs with
  | live =>
    change (∃ s k, s ∈ ss ∧ k = 0) ↔ ss ≠ []
    cases ss <;> simp
  | seen _ => rfl
  | within =>
    exact iff_true_intro ⟨True.intro, fun _ _ ⟨_, e⟩ => Nat.le_of_eq e⟩
  | withinAfter a => exact iff_true_intro (all_affordable m ss zs a)
  | sourceAt a z => exact mem_reasons m ss zs a z
  | follow a r q ih =>
    change q.Holds _ _ (step _ _ _ _ _) ↔ _
    rw [snapshot_step]
    apply ih

private theorem eval_initial (m : Model) (q : Query (arena m) .start) :
    (Eval (price m) (initialPair m).1 q ↔ value m q [false] []) ∧
    (Eval (price m) (initialPair m).2 q ↔ value m q [true] []) :=
  ⟨(eval_normalize ..).symm.trans (holds_snapshot ..),
   (eval_normalize ..).symm.trans (holds_snapshot ..)⟩

private theorem differs_value (m : Model) (q : Query (arena m) .start) :
    Differs (price m) (initialPair m) q ↔
      match q.channel with
      | .cap => ¬ value m q [false] [] ∧ value m q [true] []
      | _ => value m q [false] [] ∧ ¬ value m q [true] [] := by
  have obs := eval_initial m q
  unfold Eval at obs
  unfold Differs Witness
  cases q.channel <;> simp only [obs.1, obs.2]

private theorem current_agrees (m : Model) {v : (arena m).View} (q : Query (arena m) v)
    (L R : List (State v)) (zs : List Bool) (l : L ≠ []) (r : R ≠ []) (d : q.depth = 0) :
    value m q L zs ↔ value m q R zs := by
  cases q with
  | live => exact ⟨fun _ => r, fun _ => l⟩
  | within | seen _ => rfl
  | _ => cases d

private theorem snapshot_next {v : View} (m : Model) (ss : List (State v)) (zs : List Bool)
    (a : Action v) (r : Reply m a) :
    FixedCapNormal.next (price m) (normalize 0 (snapshot m ss zs)) a r =
      normalize 0 (snapshot m (ss.flatMap (targets m a r)) (afterReasons m ss zs a)) := by
  rw [← normalize_step, snapshot_step]

private theorem normalized_sub {v : View} (m : Model) (L R : List (State v))
    (h : ∀ s ∈ L, s ∈ R) :
    Sub 0 (decode (normalize 0 (snapshot m L []))) (decode (normalize 0 (snapshot m R []))) := by
  apply (normalize_same (snapshot m L [])).2.trans
  apply Sub.trans _ (normalize_same (snapshot m R [])).1
  refine ⟨?_, fun _ => id, ?_⟩
  · rintro s ⟨k, hs, hk⟩
    exact ⟨k, h s hs, hk⟩
  · intro good
    refine ⟨⟨True.intro, fun _ _ ⟨_, e⟩ => Nat.le_of_eq e⟩, ?_⟩
    rintro s k ⟨hs, hk⟩
    exact ⟨k, ⟨h s hs, hk⟩, Nat.le_refl _⟩

def fast (extra : Bool) : Route (arena (.late extra)) .start .test :=
  .cons .second () .nil

def slow (extra : Bool) : Route (arena (.late extra)) .start .test :=
  .cons .first () (.cons .step () .nil)

def finalQ (m : Model) : Query (arena m) .test := .sourceAt .test true

/-- The earlier arrival has ({x}, {z,w}); the later one has ({x,y}, {z}).
The directed cover is valid in both versions of the table. -/
theorem later_covers (extra : Bool) :
    Covers ((fast extra).arrival (price (.late extra)) (initialPair (.late extra)))
      ((slow extra).arrival (price (.late extra)) (initialPair (.late extra))) := by
  cases extra <;>
    simp only [fast, slow, Route.arrival, derivative, initialPair, snapshot_next] <;>
    constructor
  all_goals
    apply normalized_sub
    intro s hs
    have e := List.mem_singleton.mp hs
    subst s
    exact List.Mem.head _

/-- The later arrival strictly dominates the earlier one: y can be reached
on the later left side and is absent from the earlier left side. -/
theorem fast_does_not_cover_later (extra : Bool) :
    ¬ Covers ((slow extra).arrival (price (.late extra)) (initialPair (.late extra)))
      ((fast extra).arrival (price (.late extra)) (initialPair (.late extra))) := by
  intro reverse
  have left := reverse.left
  cases extra <;> simp only [fast, slow, Route.arrival, derivative, initialPair, snapshot_next] at left
  all_goals
    have sub := ((normalize_same _).1.trans left).trans (normalize_same _).2
    have present := sub.support Endpoint.y ⟨0, List.Mem.tail _ (List.Mem.head _), rfl⟩
    obtain ⟨_, mem, _⟩ := present
    change Endpoint.y ∈ [Endpoint.x] at mem
    simp at mem

private def ShortShape (extra : Bool) :
    (u v : (arena (.late extra)).View) → Route (arena (.late extra)) u v → Prop
  | .start, .test, path => path = fast extra
  | _, _, _ => True

private theorem short_shape (extra : Bool) {u v : (arena (.late extra)).View}
    (path : Route (arena (.late extra)) u v) (short : path.length < 2) : ShortShape extra u v path := by
  cases path with
  | nil => cases u <;> trivial
  | cons a r tail =>
    cases tail with
    | nil =>
      cases a with
      | first | step => trivial
      | second => cases r; rfl
      | test => exact nomatch r
    | cons _ _ rest =>
      change rest.length + 1 + 1 < 2 at short
      omega

/-- In either late-arrival table, every route to the harder pair uses at
least two real commands. -/
theorem later_arrival_lower_bound (extra : Bool) (path : Route (arena (.late extra)) .start .test)
    (reaches : path.arrival (price (.late extra)) (initialPair (.late extra)) =
      (slow extra).arrival (price (.late extra)) (initialPair (.late extra))) : 2 ≤ path.length := by
  apply Nat.le_of_not_lt
  intro early
  have onlyFast : path = fast extra := short_shape extra path early
  rw [onlyFast] at reaches
  apply fast_does_not_cover_later extra
  rw [← reaches]
  simpa only [← reaches] using later_covers extra

private theorem layer_agrees (m : Model) {v : (arena m).View} (q : Query (arena m) v)
    (L R : List (State v)) (zs : List Bool) (bound : Nat) (short : q.depth < bound)
    (live : L ≠ [] ↔ R ≠ [])
    (mask : ∀ a (z : Bool), z ∈ afterReasons m L zs a ↔ z ∈ afterReasons m R zs a)
    (tail : ∀ (a : Action v) (r : Reply m a) (t : Query (arena m) (destination m a)),
      t.depth + 1 < bound →
      (value m t (L.flatMap (targets m a r)) (afterReasons m L zs a) ↔
       value m t (R.flatMap (targets m a r)) (afterReasons m R zs a))) :
    value m q L zs ↔ value m q R zs := by
  cases q with
  | live => exact live
  | within | seen _ | withinAfter _ => rfl
  | sourceAt a z => exact mask a z
  | follow a r q => exact tail a r q short

private theorem late_short_agree (extra : Bool) (q : Query (arena (.late extra)) .start)
    (short : q.depth < 2) : value (.late extra) q [false] [] ↔ value (.late extra) q [true] [] := by
  apply layer_agrees _ q _ _ _ 2 short
  · simp
  · intro a z; cases a <;> cases extra <;> rfl
  · intro a r t h
    have zero : t.depth = 0 := by omega
    cases a <;> cases r <;> cases extra <;> exact current_agrees _ t _ _ [] (by simp [targets]) (by simp [targets]) zero

/-- A valid cover with a later route changes the reported depth from two to
three. Every smaller query agrees in both orientations. -/
theorem later_harder_loses_minimum :
    let m := Model.late false
    let early := (fast false).prepend (finalQ m)
    let late := (slow false).prepend (finalQ m)
    (fast false).length = 1 ∧ (slow false).length = 2 ∧
    Covers ((fast false).arrival (price m) (initialPair m)) ((slow false).arrival (price m) (initialPair m)) ∧
    early.depth = 2 ∧ Differs (price m) (initialPair m) early ∧
    late.depth = 3 ∧ Differs (price m) (initialPair m) late ∧
    ∀ q, q.depth < early.depth → (Eval (price m) (initialPair m).1 q ↔ Eval (price m) (initialPair m).2 q) := by
  refine ⟨rfl, rfl, later_covers false, rfl, ?_, rfl, ?_, ?_⟩
  · rw [differs_value]
    change (true ∈ [false, true]) ∧ true ∉ [false, false]
    decide
  · rw [differs_value]
    change (true ∈ [false, true, false, true]) ∧ true ∉ [false]
    decide
  · intro q short
    exact (eval_initial _ q).1.trans ((late_short_agree false q short).trans (eval_initial _ q).2.symm)

def deeper : Route (arena .fifo) .start .test := .cons .first () .nil

def shallower : Route (arena .fifo) .start .halt := .cons .second false .nil

/-- Two equally long prefixes have pending local probes of different cost.
The first final-action hit has depth two, and the second current hit attains
the actual minimum of one. -/
theorem pending_current_beats_final :
    let early := shallower.prepend .live
    let late := deeper.prepend (finalQ .fifo)
    deeper.length = 1 ∧ shallower.length = 1 ∧
    early.depth = 1 ∧ Differs (price .fifo) (initialPair .fifo) early ∧
    late.depth = 2 ∧ Differs (price .fifo) (initialPair .fifo) late ∧
    ∀ q, q.depth < early.depth →
      (Eval (price .fifo) (initialPair .fifo).1 q ↔ Eval (price .fifo) (initialPair .fifo).2 q) := by
  refine ⟨rfl, rfl, rfl, ?_, rfl, ?_, ?_⟩
  · rw [differs_value]
    change ([()] : List Unit) ≠ [] ∧ ¬ ([] : List Unit) ≠ []
    decide
  · rw [differs_value]
    change (true ∈ [true]) ∧ true ∉ [false]
    decide
  · intro q h
    have zero : q.depth = 0 := Nat.lt_one_iff.mp h
    have h' := current_agrees .fifo q [false] [true] [] (by decide) (by decide) zero
    exact (eval_initial _ q).1.trans (h'.trans (eval_initial _ q).2.symm)

private theorem local_values_agree (m : Model) {v : (arena m).View} (q : Query (arena m) v)
    (L R : List (State v)) (zs : List Bool) (localProbe : Local q)
    (live : L ≠ [] ↔ R ≠ [])
    (mask : ∀ a (z : Bool), z ∈ afterReasons m L zs a ↔ z ∈ afterReasons m R zs a) :
    value m q L zs ↔ value m q R zs := by
  cases q with
  | live => exact live
  | within | seen _ | withinAfter _ => rfl
  | sourceAt a z => exact mask a z
  | follow _ _ _ => exact False.elim localProbe

/-- The FIFO trap survives a complete check of root probes, including both
root final actions. The first dequeued depth-one pair also agrees on every
current probe. Its final hit can therefore precede the pending current hit. -/
theorem fifo_root_and_deeper_current_agree :
    (∀ q, Local q → (Eval (price .fifo) (initialPair .fifo).1 q ↔ Eval (price .fifo) (initialPair .fifo).2 q)) ∧
    ∀ q : Query (arena .fifo) .test, q.depth = 0 →
      (Eval (price .fifo) (initialPair .fifo).1 (deeper.prepend q) ↔
       Eval (price .fifo) (initialPair .fifo).2 (deeper.prepend q)) := by
  constructor
  · intro q localProbe
    have obs := eval_initial .fifo q
    apply obs.1.trans (Iff.trans _ obs.2.symm)
    apply local_values_agree .fifo q _ _ _ localProbe
    · simp
    · intro a z; cases a <;> rfl
  · intro q zero
    have obs := eval_initial .fifo (deeper.prepend q)
    exact obs.1.trans ((current_agrees .fifo q [.x] [.y] [] (by simp) (by simp) zero).trans obs.2.symm)

private theorem middle_short_agree (extra : Bool) (q : Query (arena (.late extra)) .middle)
    (short : q.depth < 2) : value (.late extra) q [false] [] ↔ value (.late extra) q [true] [] := by
  apply layer_agrees _ q _ _ _ 2 short
  · simp
  · intro a z; cases a; cases extra <;> rfl
  · intro a r t h
    have zero : t.depth = 0 := by omega
    cases a; cases r; cases extra <;> exact current_agrees _ t _ _ [] (by simp [targets]) (by simp [targets]) zero

/-- No separator starting with the slow reply is shorter than three. Thus
deleting fast from the frontier really removes every depth-two separator. -/
theorem slow_branch_lower_bound (extra : Bool) (q : Query (arena (.late extra)) .middle)
    (short : (Query.follow (I := arena (.late extra)) .first () q).depth < 3) :
    let m := Model.late extra
    let probe := Query.follow (I := arena m) .first () q
    Eval (price m) (initialPair m).1 probe ↔ Eval (price m) (initialPair m).2 probe := by
  change q.depth + 1 < 3 at short
  have obs := eval_initial (.late extra) (.follow .first () q)
  apply obs.1.trans (Iff.trans _ obs.2.symm)
  cases extra <;> exact middle_short_agree _ q (by omega)

private theorem mutated_fast_agree (q : Query (arena (.late true)) .test) :
    value (.late true) q [.x] [] ↔ value (.late true) q [.z, .w] [] := by
  apply layer_agrees _ q _ _ _ (q.depth+1) (Nat.lt_succ_self _)
  · simp
  · intro a z
    cases a
    change z ∈ [false, true] ↔ z ∈ [false, false, true]
    simp
  · intro a r
    cases a
    exact nomatch r

private theorem mutated_short_agree (q : Query (arena (.late true)) .start) (h : q.depth < 3) :
    Eval (price (.late true)) (initialPair (.late true)).1 q ↔
    Eval (price (.late true)) (initialPair (.late true)).2 q := by
  have obs := eval_initial (.late true) q
  apply obs.1.trans (Iff.trans _ obs.2.symm)
  apply layer_agrees _ q _ _ _ 3 h
  · simp
  · intro a z; cases a <;> rfl
  · intro a r t h'
    have short : t.depth < 2 := by omega
    cases a with
    | first => cases r; exact middle_short_agree true t short
    | second => cases r; exact mutated_fast_agree t

private theorem agree_excludes_hit {I : Interface} {v : I.View} {b : Nat} {p : Pricing I}
    (pair : Pair I b v) (q : Query I v) (same : Eval p pair.1 q ↔ Eval p pair.2 q) : ¬ Differs p pair q := by
  unfold Differs Witness
  unfold Eval at same
  cases q.channel with
  | cap => exact fun ⟨no, yes⟩ => no (same.2 yes)
  | _ => exact fun ⟨yes, no⟩ => no (same.1 yes)

/-- Adding the q row at w leaves the cover valid but makes the grafted fast
witness fail. Three becomes the full root minimum, and every real route to
the hard pair now provably takes at least two commands. -/
theorem copied_level_cannot_supply_route :
    let m := Model.late true
    let rootPair := initialPair m
    let hard := (slow true).arrival (price m) rootPair
    let graft := (fast true).prepend (finalQ m)
    let actual := (slow true).prepend (finalQ m)
    Covers ((fast true).arrival (price m) rootPair) hard ∧
    graft.depth = 2 ∧ ¬ Differs (price m) rootPair graft ∧
    actual.depth = 3 ∧ Differs (price m) rootPair actual ∧
    (∀ q, q.depth < actual.depth → (Eval (price m) rootPair.1 q ↔ Eval (price m) rootPair.2 q)) ∧
    ∀ path : Route (arena m) .start .test, path.arrival (price m) rootPair = hard → 2 ≤ path.length := by
  let m := Model.late true
  have hit : Differs (price m) (initialPair m) ((slow true).prepend (finalQ m)) := by
    rw [differs_value]
    change true ∈ [false, true, false, true] ∧ true ∉ [false]
    decide
  exact ⟨later_covers true, rfl, agree_excludes_hit _ _ (mutated_short_agree _ (by decide)), rfl, hit,
    mutated_short_agree, later_arrival_lower_bound true⟩

end Minerva.Transition.FixedCapCoverDepthExamples

/-- info: 'Minerva.Transition.FixedCapCoverDepthExamples.later_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapCoverDepthExamples.later_covers

/-- info: 'Minerva.Transition.FixedCapCoverDepthExamples.fast_does_not_cover_later' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapCoverDepthExamples.fast_does_not_cover_later

/-- info: 'Minerva.Transition.FixedCapCoverDepthExamples.later_arrival_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapCoverDepthExamples.later_arrival_lower_bound

/-- info: 'Minerva.Transition.FixedCapCoverDepthExamples.later_harder_loses_minimum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapCoverDepthExamples.later_harder_loses_minimum

/-- info: 'Minerva.Transition.FixedCapCoverDepthExamples.pending_current_beats_final' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapCoverDepthExamples.pending_current_beats_final

/-- info: 'Minerva.Transition.FixedCapCoverDepthExamples.fifo_root_and_deeper_current_agree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapCoverDepthExamples.fifo_root_and_deeper_current_agree

/-- info: 'Minerva.Transition.FixedCapCoverDepthExamples.slow_branch_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapCoverDepthExamples.slow_branch_lower_bound

/-- info: 'Minerva.Transition.FixedCapCoverDepthExamples.copied_level_cannot_supply_route' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapCoverDepthExamples.copied_level_cannot_supply_route

/-- info: 'Minerva.Transition.FixedCapCoverDepthExamples.initial_pair_from_histories' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapCoverDepthExamples.initial_pair_from_histories
