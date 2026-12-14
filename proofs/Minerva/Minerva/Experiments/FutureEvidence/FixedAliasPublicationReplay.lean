import Minerva.Experiments.FutureEvidence.FixedAliasPublication

set_option warningAsError true

/-!
# Compiling mandatory replay restrictions

Subjects are authenticated identities supplied by the source. Initial bindings
come from a checked partial injection in the same scope. A fresh request installs
one binding and every mandatory replay checks its current immutable key. Source
branching, request lists and eligible delivery deadlines are fixed in advance
independently of the key choices. A nonpublication event never establishes a
binding. Removing a replay check from the allocation game preserves its visible
event and branch position. Conditional requests and key-dependent eligibility
need their own state game.
-/

namespace Minerva.Experiments.FutureEvidence.FixedAliasPublication.Replay

universe u v

structure Request (Subject : Type u) (Key : Type v) where
  subject : Subject
  allowed : List Key

variable {Subject : Type u} {Key : Type v} [DecidableEq Subject] [DecidableEq Key]

abbrev Bindings (Subject : Type u) (Key : Type v) := List (Subject × Key)

private def advance (request : Option (Request Subject Key)) (fixed : Bindings Subject Key)
    (choice : Option Key) : Option (Bindings Subject Key) :=
  match request, choice with
  | none, none => some fixed
  | some request, none =>
    match fixed.lookup request.subject with
    | none => none
    | some key => if key ∈ request.allowed then some fixed else none
  | some request, some key =>
    if fixed.lookup request.subject = none ∧ key ∈ request.allowed ∧
        key ∉ fixed.map Prod.snd then some ((request.subject, key) :: fixed)
    else none
  | none, some _ => none

/-- Check mandatory requests against an immutable subject-to-key assignment.
The policy selects keys at first publications. A replay uses the held key. -/
def check (tree : Tree (Request Subject Key)) (fixed : Bindings Subject Key)
    (policy : Policy Key) : Bool :=
  match tree with
  | .node request children =>
    match advance request fixed (policy []) with
    | none => false
    | some next =>
      allIndexed children fun index child =>
        check child.val next (fun suffix => policy (index :: suffix))
termination_by sizeOf tree
decreasing_by
  have smaller := List.sizeOf_lt_of_mem child.property
  simp_wf
  omega

private def allowsAt (request : Option (Request Subject Key)) (subject : Subject)
    (key : Key) : Bool :=
  match request with
  | none => true
  | some request => if request.subject = subject then decide (key ∈ request.allowed) else true

/-- Check a held key against all mandatory occurrences of its subject in a
cone, including the current request if it is for that subject. -/
def allowsReplay (tree : Tree (Request Subject Key)) (subject : Subject) (key : Key) : Bool :=
  match tree with
  | .node request children =>
    allowsAt request subject key &&
      children.attach.all (fun child => allowsReplay child.val subject key)
termination_by sizeOf tree
decreasing_by
  have smaller := List.sizeOf_lt_of_mem child.property
  simp_wf
  omega

private theorem all_eq_true_iff {α : Type u} {items : List α} {test : α → Bool} :
    items.all test = true ↔ ∀ i : Fin items.length, test items[i] = true := by
  exact ⟨fun passed i => List.all_eq_true.mp passed _ (List.getElem_mem i.isLt),
    fun passed => List.all_eq_true.mpr fun _ present => by
      obtain ⟨index, within, rfl⟩ := List.getElem_of_mem present
      exact passed ⟨index, within⟩⟩

private theorem allowsReplay_node (request : Option (Request Subject Key))
    (children : List (Tree (Request Subject Key))) (subject : Subject) (key : Key) :
    allowsReplay (.node request children) subject key =
      (allowsAt request subject key &&
        children.all (fun child => allowsReplay child subject key)) := by
  rw [allowsReplay, List.all_subtype (g := fun child => allowsReplay child subject key)
    (fun _ _ => rfl), List.unattach_attach]

private def effective (request : Request Subject Key)
    (children : List (Tree (Request Subject Key))) : List Key :=
  request.allowed.filter fun key =>
    children.all (fun child => allowsReplay child request.subject key)

/-- Intersect each first publication's list in its own cone. Retain all
observable nodes and extend the seen subjects only at a first publication. -/
def compile (tree : Tree (Request Subject Key)) (seen : List Subject) : Tree (List Key) :=
  match tree with
  | .node request children =>
    let first := request.filter fun request => decide (request.subject ∉ seen)
    .node (first.map fun request => effective request children)
      (children.map fun child => compile child (first.toList.map Request.subject ++ seen))
termination_by sizeOf tree
decreasing_by
  have smaller := List.sizeOf_lt_of_mem ‹child ∈ children›
  simp_wf
  omega

def FixedAllowed (tree : Tree (Request Subject Key)) (fixed : Bindings Subject Key) : Prop :=
  ∀ subject key, fixed.lookup subject = some key → allowsReplay tree subject key = true

private def AllowedHere (request : Option (Request Subject Key)) (fixed : Bindings Subject Key) :
    Prop :=
  ∀ subject key, fixed.lookup subject = some key → allowsAt request subject key = true

private theorem check_node_iff (request : Option (Request Subject Key))
    (children : List (Tree (Request Subject Key))) (fixed : Bindings Subject Key)
    (policy : Policy Key) :
    check (.node request children) fixed policy = true ↔
      ∃ next, advance request fixed (policy []) = some next ∧
        ∀ i : Fin children.length, check children[i] next (fun suffix => policy (i.val :: suffix)) = true := by
  rw [check]
  cases advance request fixed (policy []) <;> simp [allIndexed_eq_true]

private theorem fixedAllowed_node_iff (request : Option (Request Subject Key))
    (children : List (Tree (Request Subject Key))) (fixed : Bindings Subject Key) :
    FixedAllowed (.node request children) fixed ↔
      AllowedHere request fixed ∧ ∀ i : Fin children.length, FixedAllowed children[i] fixed := by
  unfold FixedAllowed AllowedHere
  simp only [allowsReplay_node, Bool.and_eq_true_iff, all_eq_true_iff, forall_and]
  exact ⟨fun ⟨current, later⟩ => ⟨current, fun i s k bound => later s k bound i⟩,
    fun ⟨current, later⟩ => ⟨current, fun s k bound i => later i s k bound⟩⟩

omit [DecidableEq Key] in
private theorem lookup_none_iff {fixed : Bindings Subject Key} {subject : Subject} :
    fixed.lookup subject = none ↔ subject ∉ fixed.map Prod.fst := by
  constructor
  · intro absent present
    obtain ⟨binding, held, rfl⟩ := List.mem_map.mp present
    have notSelf := List.lookup_eq_none_iff.mp absent binding held
    simp at notSelf
  · intro absent
    refine List.lookup_eq_none_iff.mpr fun binding held => bne_iff_ne.mpr ?_
    intro same
    exact absent (List.mem_map.mpr ⟨binding, held, same.symm⟩)

private theorem fixedAllowed_cons_iff {tree : Tree (Request Subject Key)}
    {subject : Subject} {key : Key} {fixed : Bindings Subject Key}
    (fresh : fixed.lookup subject = none) :
    FixedAllowed tree ((subject, key) :: fixed) ↔
      allowsReplay tree subject key = true ∧ FixedAllowed tree fixed := by
  constructor
  · intro held
    refine ⟨held subject key (by simp), ?_⟩
    intro s k found
    have other : s ≠ subject := by
      rintro rfl
      rw [fresh] at found
      contradiction
    exact held s k (by simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr other] using found)
  · rintro ⟨added, old⟩ s k held
    by_cases same : s = subject
    · subst s
      simp at held
      simpa [held] using added
    · exact old s k (by simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr same] using held)

private theorem allowedHere_none (fixed : Bindings Subject Key) :
    AllowedHere (none : Option (Request Subject Key)) fixed := fun _ _ _ => rfl

private theorem allowedHere_fresh {fixed : Bindings Subject Key} {request : Request Subject Key}
    (fresh : fixed.lookup request.subject = none) : AllowedHere (some request) fixed := by
  intro s k held
  have other : request.subject ≠ s := by
    rintro rfl
    rw [fresh] at held
    contradiction
  simp [allowsAt, other]

private theorem allowedHere_existing_iff {fixed : Bindings Subject Key} {request : Request Subject Key}
    {key : Key} (found : fixed.lookup request.subject = some key) :
    AllowedHere (some request) fixed ↔ key ∈ request.allowed := by
  constructor
  · intro held
    simpa [allowsAt] using held request.subject key found
  · intro permitted s k held
    by_cases same : request.subject = s
    · subst s
      rw [found] at held
      simpa [allowsAt, ← Option.some.inj held] using permitted
    · simp [allowsAt, same]

private theorem mem_effective_iff {request : Request Subject Key}
    {children : List (Tree (Request Subject Key))} {key : Key} :
    key ∈ effective request children ↔
      key ∈ request.allowed ∧ ∀ i : Fin children.length,
        allowsReplay children[i] request.subject key = true := by
  simp only [effective, List.mem_filter, all_eq_true_iff]

private theorem check_mapped_children_iff {Event : Type u} (request : Option (List Key))
    (children : List (Tree Event)) (transform : Tree Event → Tree (List Key))
    (used : List Key) (policy : Policy Key) :
    (Tree.node request (children.map transform)).check used policy = true ↔
      ∃ next, FixedAliasPublication.advance request used (policy []) = some next ∧
        ∀ i : Fin children.length,
          (transform children[i]).check next (fun suffix => policy (i.val :: suffix)) = true := by
  rw [Tree.check_node_iff]
  constructor
  · rintro ⟨next, step, passes⟩
    refine ⟨next, step, fun i => ?_⟩
    have inMapped : i.val < (children.map transform).length := by
      rw [List.length_map]
      exact i.isLt
    have pass := passes ⟨i.val, inMapped⟩
    change ((children.map transform)[i.val]'inMapped).check next _ = true at pass
    rw [List.getElem_map] at pass
    exact pass
  · rintro ⟨next, step, passes⟩
    refine ⟨next, step, fun i => ?_⟩
    change ((children.map transform)[i.val]'i.isLt).check next _ = true
    rw [List.getElem_map]
    exact passes ⟨i.val, by simpa only [List.length_map] using i.isLt⟩

/-- Compilation preserves the validity of each selected policy on the same
prefixes. Initially fixed keys must pass their own replay checks. -/
theorem check_iff_compiled :
    ∀ (tree : Tree (Request Subject Key)) (fixed : Bindings Subject Key) (policy : Policy Key),
      check tree fixed policy = true ↔
        FixedAllowed tree fixed ∧
          (compile tree (fixed.map Prod.fst)).check (fixed.map Prod.snd) policy = true
  | .node request children, fixed, policy => by
    have descendants (next : Bindings Subject Key) (i : Fin children.length) :=
      check_iff_compiled children[i] next (fun suffix => policy (i.val :: suffix))
    rw [check_node_iff, compile, check_mapped_children_iff, fixedAllowed_node_iff]
    simp only [descendants, forall_and]
    cases request with
    | none =>
      cases selected : policy [] <;>
        simp [advance, FixedAliasPublication.advance, allowedHere_none]
    | some request =>
      cases existing : fixed.lookup request.subject with
      | none =>
        have unseen := lookup_none_iff.mp existing
        cases selected : policy [] with
        | none =>
          simp [advance, FixedAliasPublication.advance, existing, unseen, Option.filter]
        | some key =>
          by_cases occupied : key ∈ fixed.map Prod.snd
          · simp only [advance, FixedAliasPublication.advance, Option.filter,
              decide_eq_true unseen, if_true, Option.map_some]
            rw [if_neg (fun legal => legal.2.2 occupied), if_neg (fun legal => legal.2 occupied)]
            simp
          · by_cases permitted : key ∈ request.allowed
            · simp [advance, FixedAliasPublication.advance, existing, unseen, occupied,
                permitted, Option.filter, allowedHere_fresh existing, mem_effective_iff,
                fixedAllowed_cons_iff existing, forall_and]
              constructor
              · rintro ⟨⟨candidate, earlier⟩, passes⟩
                exact ⟨earlier, _, ⟨candidate, rfl⟩, passes⟩
              · rintro ⟨earlier, _, ⟨candidate, rfl⟩, passes⟩
                exact ⟨⟨candidate, earlier⟩, passes⟩
            · simp [advance, FixedAliasPublication.advance, existing, unseen,
                permitted, Option.filter, mem_effective_iff]
      | some held =>
        have seen : request.subject ∈ fixed.map Prod.fst := by
          by_cases already : request.subject ∈ fixed.map Prod.fst
          · exact already
          · have absent := lookup_none_iff.mpr already
            rw [existing] at absent
            contradiction
        cases selected : policy [] with
        | none =>
          simp [advance, FixedAliasPublication.advance, existing, seen, Option.filter,
            allowedHere_existing_iff existing]
          constructor
          · rintro ⟨_, ⟨permitted, rfl⟩, earlier, passes⟩
            exact ⟨⟨permitted, earlier⟩, passes⟩
          · rintro ⟨⟨permitted, earlier⟩, passes⟩
            exact ⟨fixed, ⟨permitted, rfl⟩, earlier, passes⟩
        | some _ =>
          simp [advance, FixedAliasPublication.advance, existing, seen, Option.filter]
termination_by tree => sizeOf tree
decreasing_by
  have smaller := List.sizeOf_lt_of_mem (List.getElem_mem i.isLt)
  simp_wf
  omega

/-- The compiled strategy test is exact for mandatory replay on a fully
listed, key-independent delivery tree. -/
theorem viable_iff_compiled (tree : Tree (Request Subject Key)) (fixed : Bindings Subject Key) :
    (∃ policy : Policy Key, check tree fixed policy = true) ↔
      FixedAllowed tree fixed ∧
        (compile tree (fixed.map Prod.fst)).viable (fixed.map Prod.snd) = true := by
  rw [Tree.viable_iff_exists_policy]
  constructor
  · rintro ⟨policy, passed⟩
    obtain ⟨held, compiled⟩ := (check_iff_compiled tree fixed policy).mp passed
    exact ⟨held, policy, compiled⟩
  · rintro ⟨held, policy, passed⟩
    exact ⟨policy, (check_iff_compiled tree fixed policy).mpr ⟨held, passed⟩⟩

/-- Validate the exact held key for each subject fixed before the root. -/
def checkFixed (tree : Tree (Request Subject Key)) (fixed : Bindings Subject Key) : Bool :=
  (fixed.map Prod.fst).all fun subject =>
    (fixed.lookup subject).all (allowsReplay tree subject)

theorem checkFixed_eq_true_iff (tree : Tree (Request Subject Key)) (fixed : Bindings Subject Key) :
    checkFixed tree fixed = true ↔ FixedAllowed tree fixed := by
  constructor
  · intro passed subject key found
    obtain ⟨before, after, entries, _⟩ := List.lookup_eq_some_iff.mp found
    have held : (subject, key) ∈ fixed := by rw [entries]; simp
    have listed : subject ∈ fixed.map Prod.fst := List.mem_map.mpr ⟨(subject, key), held, rfl⟩
    have accepted := List.all_eq_true.mp passed subject listed
    simpa [found] using accepted
  · intro allowed
    apply List.all_eq_true.mpr
    intro subject _
    cases found : fixed.lookup subject with
    | none => rfl
    | some key => exact allowed subject key found

def viable (tree : Tree (Request Subject Key)) (fixed : Bindings Subject Key) : Bool :=
  checkFixed tree fixed &&
    (compile tree (fixed.map Prod.fst)).viable (fixed.map Prod.snd)

theorem viable_iff_exists_policy (tree : Tree (Request Subject Key))
    (fixed : Bindings Subject Key) :
    viable tree fixed = true ↔ ∃ policy : Policy Key, check tree fixed policy = true := by
  rw [viable, Bool.and_eq_true_iff, checkFixed_eq_true_iff, ← viable_iff_compiled]

end Minerva.Experiments.FutureEvidence.FixedAliasPublication.Replay

/-- info: 'Minerva.Experiments.FutureEvidence.FixedAliasPublication.Replay.check_iff_compiled' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FixedAliasPublication.Replay.check_iff_compiled

/-- info: 'Minerva.Experiments.FutureEvidence.FixedAliasPublication.Replay.viable_iff_compiled' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FixedAliasPublication.Replay.viable_iff_compiled

/-- info: 'Minerva.Experiments.FutureEvidence.FixedAliasPublication.Replay.checkFixed_eq_true_iff' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FixedAliasPublication.Replay.checkFixed_eq_true_iff

/-- info: 'Minerva.Experiments.FutureEvidence.FixedAliasPublication.Replay.viable_iff_exists_policy' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FixedAliasPublication.Replay.viable_iff_exists_policy
