import Init.Data.List.FinRange
import Std.Data.TreeSet.Lemmas
import Std.Data.TreeMap.Lemmas

set_option autoImplicit false

/-!
# Refuting a finite joint routing

A source chooses one position in its list of actual targets. A blocker closes an
assignment when every one of its keys occurs among the chosen targets. An
accepted tree proves that every total assignment is closed. Different leaves
can use different blockers.
-/

namespace Minerva.Transition.FiniteRoutingRefutation

universe u

structure Problem (Key : Type u) where
  sources : Nat
  choices : Fin sources → List Key
  blockers : List (List Key)

variable {Key : Type u}

def Problem.target (p : Problem Key) (s : Fin p.sources) (i : Fin (p.choices s).length) : Key :=
  (p.choices s).get i

abbrev Assignment (p : Problem Key) := (s : Fin p.sources) → Fin (p.choices s).length

def Selected (p : Problem Key) (route : Assignment p) (k : Key) : Prop :=
  ∃ s, p.target s (route s) = k

def Blocked (p : Problem Key) (route : Assignment p) : Prop :=
  ∃ b : Fin p.blockers.length, ∀ k ∈ p.blockers.get b, Selected p route k

abbrev Prefix (p : Problem Key) := (s : Fin p.sources) → Option (Fin (p.choices s).length)

def Prefix.empty (p : Problem Key) : Prefix p := fun _ => none

def Prefix.extend {p : Problem Key} (pre : Prefix p) (s : Fin p.sources)
    (i : Fin (p.choices s).length) : Prefix p :=
  fun t => if h : s = t then some (h ▸ i) else pre t

@[simp] theorem Prefix.extend_self {p : Problem Key} (pre : Prefix p) (s : Fin p.sources)
    (i : Fin (p.choices s).length) : pre.extend s i s = some i := by
  simp [Prefix.extend]

theorem Prefix.extend_other {p : Problem Key} (pre : Prefix p) {s t : Fin p.sources}
    (i : Fin (p.choices s).length) (different : s ≠ t) : pre.extend s i t = pre t := by
  simp [Prefix.extend, different]

def Completes (p : Problem Key) (pre : Prefix p) (route : Assignment p) : Prop :=
  ∀ s i, pre s = some i → route s = i

theorem completes_empty (p : Problem Key) (route : Assignment p) :
    Completes p (Prefix.empty p) route := by
  intro s i hit
  cases hit

theorem completes_extend_iff {p : Problem Key} {pre : Prefix p} {s : Fin p.sources}
    (fresh : pre s = none) (i : Fin (p.choices s).length) (route : Assignment p) :
    Completes p (pre.extend s i) route ↔ Completes p pre route ∧ route s = i := by
  constructor
  · intro completes
    refine ⟨?_, completes s i (Prefix.extend_self pre s i)⟩
    intro t j hit
    by_cases same : s = t
    · subst t
      rw [fresh] at hit
      cases hit
    · exact completes t j ((pre.extend_other i same).trans hit)
  · rintro ⟨completes, picked⟩ t j hit
    by_cases same : s = t
    · subst t
      exact picked.trans (Option.some.inj ((Prefix.extend_self pre s i).symm.trans hit))
    · exact completes t j ((pre.extend_other i same).symm.trans hit)

/-- Complete the prefix using an assignment on the other sources. -/
def Prefix.completeUsing {p : Problem Key} (pre : Prefix p) (fallback : Assignment p) :
    Assignment p := fun s => (pre s).getD (fallback s)

theorem completes_completeUsing {p : Problem Key} (pre : Prefix p) (fallback : Assignment p) :
    Completes p pre (pre.completeUsing fallback) := by
  intro s i hit
  simp [Prefix.completeUsing, hit]

/-- If the product is inhabited, each branch of a fresh split is reachable. -/
theorem branch_reachable {p : Problem Key} {pre : Prefix p} {s : Fin p.sources}
    (fresh : pre s = none) (i : Fin (p.choices s).length) (fallback : Assignment p) :
    ∃ route : Assignment p, Completes p pre route ∧ route s = i :=
  ⟨(pre.extend s i).completeUsing fallback,
    (completes_extend_iff fresh i _).1 (completes_completeUsing _ fallback)⟩

mutual
  inductive Tree (p : Problem Key) where
    | leaf (blocker : Fin p.blockers.length)
    | split (source : Fin p.sources) (branches : Branches p (p.choices source).length)

  /-- A materialized ordered branch for every position in the split domain. -/
  inductive Branches (p : Problem Key) : Nat → Type u where
    | nil : Branches p 0
    | cons {n : Nat} (first : Tree p) (rest : Branches p n) : Branches p (n + 1)
end

def Branches.get {p : Problem Key} {n : Nat} (branches : Branches p n) : Fin n → Tree p :=
  match branches with
  | .nil => Fin.elim0
  | .cons first rest => Fin.cases first (fun i => rest.get i)

private def singletonTarget : List Key → Option Key
  | [k] => some k
  | _ => none

private theorem singletonTarget_get {xs : List Key} {k : Key} (hit : singletonTarget xs = some k)
    (i : Fin xs.length) : xs.get i = k := by
  cases xs with
  | nil => cases hit
  | cons x xs =>
    cases xs with
    | nil => simpa [singletonTarget] using hit
    | cons y ys => cases hit

/-- A picked target is forced by the prefix. An untouched singleton domain
forces its sole target under every completion. -/
private def knownAt (p : Problem Key) (pre : Prefix p) (s : Fin p.sources) : Option Key :=
  match pre s with
  | some i => some (p.target s i)
  | none => singletonTarget (p.choices s)

def forcedTargets (p : Problem Key) (pre : Prefix p) : List Key :=
  (List.finRange p.sources).filterMap (knownAt p pre)

theorem forcedTargets_selected {p : Problem Key} {pre : Prefix p} {route : Assignment p}
    (completes : Completes p pre route) {k : Key} (hit : k ∈ forcedTargets p pre) :
    Selected p route k := by
  obtain ⟨s, _, known⟩ := List.mem_filterMap.1 hit
  refine ⟨s, ?_⟩
  cases picked : pre s with
  | none => exact singletonTarget_get (by simpa [knownAt, picked] using known) (route s)
  | some i =>
    rw [completes s i picked]
    simpa [knownAt, picked] using known

private theorem selected_forcedTargets {p : Problem Key} {pre : Prefix p} {route : Assignment p}
    (full : ∀ s, pre s = some (route s)) {k : Key} (hit : Selected p route k) :
    k ∈ forcedTargets p pre := by
  obtain ⟨s, rfl⟩ := hit
  exact List.mem_filterMap.2 ⟨s, List.mem_finRange s, by simp [knownAt, full s]⟩

variable [DecidableEq Key]

def checkLeaf (p : Problem Key) (pre : Prefix p) (b : Fin p.blockers.length) : Bool :=
  let forced := forcedTargets p pre
  (p.blockers.get b).all fun k => decide (k ∈ forced)

theorem checkLeaf_iff (p : Problem Key) (pre : Prefix p) (b : Fin p.blockers.length) :
    checkLeaf p pre b = true ↔ ∀ k ∈ p.blockers.get b, k ∈ forcedTargets p pre := by
  simp [checkLeaf, List.all_eq_true]

/-- Scan the blockers for a leaf at this prefix, without splitting any source. -/
def findLeaf (p : Problem Key) (pre : Prefix p) : Option (Fin p.blockers.length) :=
  (List.finRange p.blockers.length).find? (checkLeaf p pre)

theorem findLeaf_sound {p : Problem Key} {pre : Prefix p} {b : Fin p.blockers.length}
    (found : findLeaf p pre = some b) : checkLeaf p pre b = true :=
  List.find?_some found

theorem findLeaf_none_iff (p : Problem Key) (pre : Prefix p) :
    findLeaf p pre = none ↔ ∀ b, checkLeaf p pre b = false := by
  simp [findLeaf, List.find?_eq_none]

private structure CheckIndex (p : Problem Key) where
  domains : Vector (Array Key) p.sources
  blockers : Vector (List Key) p.blockers.length
  domain_eq : ∀ s, domains.get s = (p.choices s).toArray
  blocker_eq : ∀ b, blockers.get b = p.blockers.get b

private def prepare (p : Problem Key) : CheckIndex p where
  domains := ⟨((List.finRange p.sources).map fun s => (p.choices s).toArray).toArray, by
    rw [List.size_toArray, List.length_map, List.length_finRange]⟩
  blockers := ⟨p.blockers.toArray, List.size_toArray⟩
  domain_eq s := by
    unfold Vector.get
    rw [List.getElem_toArray, List.getElem_map, List.getElem_finRange]
    rfl
  blocker_eq b := by
    unfold Vector.get
    rw [List.getElem_toArray, List.get_eq_getElem]
    rfl

private def arraySingleton (domain : Array Key) : Option Key :=
  if only : domain.size = 1 then some (domain[0]'(by rw [only]; decide)) else none

omit [DecidableEq Key] in
private theorem arraySingleton_toArray (domain : List Key) :
    arraySingleton domain.toArray = singletonTarget domain := by
  cases domain with
  | nil => rfl
  | cons first rest =>
    cases rest with
    | nil => rfl
    | cons second rest =>
      apply dif_neg
      intro only
      have length : (rest.length + 1).succ = 1 := List.size_toArray.symm.trans only
      exact Nat.succ_ne_zero _ (Nat.succ.inj length)

private def CheckIndex.target {p : Problem Key} (index : CheckIndex p) (s : Fin p.sources)
    (i : Fin (p.choices s).length) : Key :=
  let domain := index.domains.get s
  domain[i.val]'(by
    rw [show domain = (p.choices s).toArray from index.domain_eq s, List.size_toArray]
    exact i.isLt)

private def CheckIndex.lookupTarget {p : Problem Key} (index : CheckIndex p) (pre : Prefix p)
    (s : Fin p.sources) : Option Key :=
  match pre s with
  | some i => some (index.target s i)
  | none => arraySingleton (index.domains.get s)

omit [DecidableEq Key] in
private theorem arrayGet_congr {left right : Array Key} (same : left = right)
    (i : Nat) (within : i < left.size) :
    left[i]'within = right[i]'(same ▸ within) := by
  cases same
  rfl

omit [DecidableEq Key] in
private theorem CheckIndex.target_eq {p : Problem Key} (index : CheckIndex p) (s : Fin p.sources)
    (i : Fin (p.choices s).length) : index.target s i = p.target s i :=
  (arrayGet_congr (index.domain_eq s) i.val _).trans
      ((List.getElem_toArray _).trans List.get_eq_getElem.symm)

omit [DecidableEq Key] in
private theorem CheckIndex.lookupTarget_eq {p : Problem Key} (index : CheckIndex p) (pre : Prefix p)
    (s : Fin p.sources) : index.lookupTarget pre s = knownAt p pre s := by
  unfold CheckIndex.lookupTarget knownAt
  split
  · exact congrArg some (index.target_eq s _)
  · rw [index.domain_eq, arraySingleton_toArray]

private def CheckIndex.checkKnown {p : Problem Key} (index : CheckIndex p) (known : List Key)
    (b : Fin p.blockers.length) : Bool :=
  (index.blockers.get b).all fun k => decide (k ∈ known)

private def CheckIndex.checkBlocker {p : Problem Key} (index : CheckIndex p) (pre : Prefix p)
    (b : Fin p.blockers.length) : Bool :=
  index.checkKnown ((List.finRange p.sources).filterMap (index.lookupTarget pre)) b

private theorem CheckIndex.checkBlocker_eq {p : Problem Key} (index : CheckIndex p) (pre : Prefix p)
    (b : Fin p.blockers.length) : index.checkBlocker pre b = checkLeaf p pre b := by
  unfold CheckIndex.checkBlocker CheckIndex.checkKnown checkLeaf
  rw [index.blocker_eq]
  exact congrArg
    (fun forced : List Key => (p.blockers.get b).all fun k => decide (k ∈ forced))
    (congrArg (fun lookup => (List.finRange p.sources).filterMap lookup)
      (funext (index.lookupTarget_eq pre)))

mutual
  private def checkIndexed (p : Problem Key) (index : CheckIndex p) (pre : Prefix p) :
      Tree p → Bool
    | .leaf b => index.checkBlocker pre b
    | .split s branches =>
      (pre s).isNone && checkBranches p index pre s 0
        ((Nat.zero_add _).symm ▸ Nat.le_refl _) branches

  private def checkBranches (p : Problem Key) (index : CheckIndex p) (pre : Prefix p)
      (s : Fin p.sources) (cursor : Nat) {n : Nat} (within : cursor + n ≤ (p.choices s).length) :
      Branches p n → Bool
    | .nil => true
    | .cons first rest =>
      let choice : Fin (p.choices s).length :=
        ⟨cursor, Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.zero_lt_succ _) _) within⟩
      checkIndexed p index (pre.extend s choice) first &&
        checkBranches p index pre s (cursor + 1) ((Nat.succ_add_eq_add_succ cursor _).symm ▸ within) rest
end

/-- Prepare indexable domains and blockers once, then traverse the supplied tree
in certificate order. -/
def checkFrom (p : Problem Key) (pre : Prefix p) (tree : Tree p) : Bool :=
  checkIndexed p (prepare p) pre tree

private structure CheckState (Key : Type u) where
  marked : Std.TreeSet Nat
  known : Std.TreeMap UInt64 (List Key)
  keyHash : Key → UInt64
  deduplicate : Bool

private def CheckState.mark (state : CheckState Key) (source : Nat) : CheckState Key :=
  { state with marked := state.marked.insert source }

private def CheckState.bucket (state : CheckState Key) (target : Key) : List Key :=
  state.known.getD (state.keyHash target) []

private def CheckState.addTarget (state : CheckState Key) (target : Key) : CheckState Key :=
  let bucket := state.bucket target
  if state.deduplicate && decide (target ∈ bucket) then state
  else { state with known := state.known.insert (state.keyHash target) (target :: bucket) }

private theorem CheckState.mem_addTarget (state : CheckState Key) (target k : Key) :
    k ∈ (state.addTarget target).bucket k ↔ k = target ∨ k ∈ state.bucket k := by
  simp only [CheckState.addTarget]
  split
  · rename_i present
    have known := of_decide_eq_true (Bool.and_eq_true_iff.1 present).2
    exact ⟨Or.inr, fun h => h.elim (fun e => e ▸ known) id⟩
  · change k ∈ (state.known.insert (state.keyHash target) (target :: state.bucket target)).getD
      (state.keyHash k) [] ↔ _
    rw [Std.TreeMap.getD_insert]
    by_cases same : state.keyHash target = state.keyHash k
    · rw [if_pos (Std.LawfulEqOrd.compare_eq_iff_eq.2 same), List.mem_cons]
      unfold CheckState.bucket
      rw [same]
    · rw [if_neg (fun eq => same (Std.LawfulEqOrd.compare_eq_iff_eq.1 eq))]
      exact ⟨Or.inr, fun h => h.elim (fun eq => (same (congrArg state.keyHash eq.symm)).elim) id⟩

private theorem CheckState.marked_addTarget (state : CheckState Key) (target : Key) :
    (state.addTarget target).marked = state.marked := by
  simp only [CheckState.addTarget]
  split <;> rfl

private theorem CheckState.marked_addTargets (targets : List Key) (state : CheckState Key) :
    (targets.foldl CheckState.addTarget state).marked = state.marked := by
  induction targets generalizing state with
  | nil => rfl
  | cons target rest ih => rw [List.foldl_cons, ih, CheckState.marked_addTarget]

private theorem CheckState.mem_addTargets (targets : List Key) (state : CheckState Key) (k : Key) :
    k ∈ (targets.foldl CheckState.addTarget state).bucket k ↔
      k ∈ state.bucket k ∨ k ∈ targets := by
  induction targets generalizing state with
  | nil => simp
  | cons target rest ih =>
    simp only [List.foldl_cons, ih, CheckState.mem_addTarget, List.mem_cons]
    simp only [or_assoc, or_left_comm]

private def initialEntry {p : Problem Key} (index : CheckIndex p) (pre : Prefix p)
    (s : Fin p.sources) : Option Nat × Option Key :=
  match pre s with
  | some i => (some s.val, some (index.target s i))
  | none => (none, arraySingleton (index.domains.get s))

private def prepareState {p : Problem Key} (index : CheckIndex p) (pre : Prefix p)
    (keyHash : Key → UInt64) (deduplicate : Bool) : CheckState Key :=
  let entries := (List.finRange p.sources).map (initialEntry index pre)
  (entries.filterMap Prod.snd).foldl CheckState.addTarget
    ⟨Std.TreeSet.ofList (entries.filterMap Prod.fst), ∅, keyHash, deduplicate⟩

private structure CheckState.Represents {p : Problem Key} (state : CheckState Key)
    (pre : Prefix p) : Prop where
  marked : ∀ s, state.marked.contains s.val = (pre s).isSome
  known : ∀ k, k ∈ state.bucket k ↔ k ∈ forcedTargets p pre

private theorem prepareState_represents {p : Problem Key} (index : CheckIndex p) (pre : Prefix p)
    (keyHash : Key → UInt64) (deduplicate : Bool) :
    (prepareState index pre keyHash deduplicate).Represents pre := by
  constructor
  · intro s
    unfold prepareState
    rw [CheckState.marked_addTargets, Std.TreeSet.contains_ofList]
    apply Bool.eq_iff_iff.2
    simp only [List.contains_iff_mem, List.filterMap_map, List.mem_filterMap, List.mem_finRange,
      true_and, Function.comp_apply]
    constructor
    · rintro ⟨t, hit⟩
      cases picked : pre t with
      | none => simp [initialEntry, picked] at hit
      | some i =>
        have same : t = s := Fin.ext (by simpa [initialEntry, picked] using hit)
        subst t
        simp [picked]
    · intro picked
      obtain ⟨i, selected⟩ := Option.isSome_iff_exists.1 picked
      exact ⟨s, by simp [initialEntry, selected]⟩
  · intro k
    have target : Prod.snd ∘ initialEntry index pre = knownAt p pre := by
      funext s
      change (initialEntry index pre s).2 = knownAt p pre s
      cases selected : pre s <;> simp [initialEntry, knownAt, selected, index.target_eq,
        index.domain_eq, arraySingleton_toArray]
    unfold prepareState
    rw [CheckState.mem_addTargets]
    simp only [CheckState.bucket, Std.TreeMap.getD_emptyc, List.not_mem_nil, false_or,
      List.filterMap_map, target, forcedTargets]

omit [DecidableEq Key] in
private theorem mem_forcedTargets {p : Problem Key} {pre : Prefix p} {k : Key} :
    k ∈ forcedTargets p pre ↔ ∃ t, knownAt p pre t = some k := by
  simp [forcedTargets, List.mem_filterMap]

private theorem CheckState.Represents.descend {p : Problem Key} {pre : Prefix p}
    {state : CheckState Key} (rep : state.Represents pre) (index : CheckIndex p)
    (s : Fin p.sources) (i : Fin (p.choices s).length) (fresh : pre s = none) :
    ((state.mark s.val).addTarget (index.target s i)).Represents (pre.extend s i) := by
  constructor
  · intro t
    rw [CheckState.marked_addTarget]
    change (state.marked.insert s.val).contains t.val = (pre.extend s i t).isSome
    by_cases same : s = t
    · subst t
      rw [Std.TreeSet.contains_insert_self, Prefix.extend_self]
      rfl
    · rw [Std.TreeSet.contains_insert, Prefix.extend_other _ _ same, rep.marked t]
      have different : (compare s.val t.val == .eq) = false := Bool.eq_false_iff.2 fun eq =>
        same (Fin.ext (Nat.compare_eq_eq.1 (beq_iff_eq.1 eq)))
      rw [different, Bool.false_or]
  · intro k
    rw [CheckState.mem_addTarget]
    change k = index.target s i ∨ k ∈ state.bucket k ↔ _
    rw [rep.known, mem_forcedTargets, mem_forcedTargets, index.target_eq]
    constructor
    · rintro (rfl | ⟨t, known⟩)
      · exact ⟨s, by simp [knownAt, Prefix.extend_self]⟩
      · by_cases same : s = t
        · subst t
          have singleton : singletonTarget (p.choices s) = some k := by
            simpa only [knownAt, fresh] using known
          refine ⟨s, ?_⟩
          rw [knownAt, Prefix.extend_self]
          exact congrArg some (singletonTarget_get singleton i)
        · exact ⟨t, by simpa only [knownAt, Prefix.extend_other pre i same] using known⟩
    · rintro ⟨t, known⟩
      by_cases same : s = t
      · subst t
        have picked : p.target s i = k := by simpa only [knownAt, Prefix.extend_self,
          Option.some.injEq] using known
        exact Or.inl picked.symm
      · exact Or.inr ⟨t, by simpa only [knownAt, Prefix.extend_other pre i same] using known⟩

private theorem CheckState.Represents.checkKnown_eq {p : Problem Key} {pre : Prefix p}
    {state : CheckState Key} (rep : state.Represents pre) (index : CheckIndex p)
    (b : Fin p.blockers.length) :
    ((index.blockers.get b).all fun k => decide (k ∈ state.bucket k)) = index.checkBlocker pre b := by
  rw [index.checkBlocker_eq]
  unfold checkLeaf
  rw [index.blocker_eq]
  exact List.all_congr rfl fun k => decide_eq_decide.2 (rep.known k)

mutual
  private def checkAccumulated (p : Problem Key) (index : CheckIndex p) (state : CheckState Key) :
      Tree p → Bool
    | .leaf b => (index.blockers.get b).all fun k => decide (k ∈ state.bucket k)
    | .split s branches =>
      !state.marked.contains s.val && checkAccumulatedBranches p index (state.mark s.val) s 0
        ((Nat.zero_add _).symm ▸ Nat.le_refl _) branches

  private def checkAccumulatedBranches (p : Problem Key) (index : CheckIndex p)
      (marked : CheckState Key) (s : Fin p.sources) (cursor : Nat) {n : Nat}
      (within : cursor + n ≤ (p.choices s).length) : Branches p n → Bool
    | .nil => true
    | .cons first rest =>
      let choice : Fin (p.choices s).length :=
        ⟨cursor, Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.zero_lt_succ _) _) within⟩
      checkAccumulated p index (marked.addTarget (index.target s choice)) first &&
        checkAccumulatedBranches p index marked s (cursor + 1)
          ((Nat.succ_add_eq_add_succ cursor _).symm ▸ within) rest
end

private theorem checkAccumulated_eq (p : Problem Key) (index : CheckIndex p) (tree : Tree p) :
    ∀ pre state, state.Represents pre →
      checkAccumulated p index state tree = checkIndexed p index pre tree := by
  induction tree using Tree.rec (motive_2 := fun n branches =>
    ∀ (pre : Prefix p) (state : CheckState Key) (s : Fin p.sources)
      (fresh : pre s = none) (cursor : Nat) (within : cursor + n ≤ (p.choices s).length),
      state.Represents pre →
      checkAccumulatedBranches p index (state.mark s.val) s cursor within branches =
        checkBranches p index pre s cursor within branches) with
  | leaf b =>
    intro pre state rep
    exact rep.checkKnown_eq index b
  | split s branches ih =>
    intro pre state rep
    cases fresh : pre s with
    | none =>
      have mark : state.marked.contains s.val = false := (rep.marked s).trans (by rw [fresh]; rfl)
      simp only [checkAccumulated, mark, Bool.not_false, Bool.true_and, checkIndexed, fresh,
        Option.isNone_none]
      exact ih pre state s fresh 0 _ rep
    | some i =>
      have mark : state.marked.contains s.val = true := (rep.marked s).trans (by rw [fresh]; rfl)
      simp only [checkAccumulated, mark, Bool.not_true, Bool.false_and, checkIndexed, fresh,
        Option.isNone_some]
  | nil => rfl
  | @cons n first rest ihFirst ihRest =>
    rename_i pre state s fresh cursor within rep
    let choice : Fin (p.choices s).length :=
      ⟨cursor, Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.zero_lt_succ _) _) within⟩
    have first_eq := ihFirst (pre.extend s choice)
      ((state.mark s.val).addTarget (index.target s choice)) (rep.descend index s choice fresh)
    have rest_eq := ihRest pre state s fresh (cursor + 1)
      ((Nat.succ_add_eq_add_succ cursor _).symm ▸ within) rep
    change (checkAccumulated p index ((state.mark s.val).addTarget (index.target s choice)) first &&
      checkAccumulatedBranches p index (state.mark s.val) s (cursor + 1) _ rest) =
      (checkIndexed p index (pre.extend s choice) first &&
        checkBranches p index pre s (cursor + 1) _ rest)
    rw [first_eq, rest_eq]

private inductive CheckJob (p : Problem Key) where
  | visit (state : CheckState Key) (tree : Tree p)
  | siblings (marked : CheckState Key) (s : Fin p.sources) (cursor : Nat) {n : Nat}
      (within : cursor + n ≤ (p.choices s).length) (branches : Branches p n)

private noncomputable def CheckJob.weight {p : Problem Key} : CheckJob p → Nat
  | .visit _ tree => sizeOf tree
  | .siblings _ _ _ _ branches => sizeOf branches

private noncomputable def checkJobsWeight {p : Problem Key} : List (CheckJob p) → Nat
  | [] => 0
  | job :: rest => job.weight + checkJobsWeight rest

-- A unary split has no pending sibling after its only child starts.
@[macro_inline] private def pushCheckSiblings {p : Problem Key} (marked : CheckState Key)
    (s : Fin p.sources) (cursor : Nat) {n : Nat} (within : cursor + n ≤ (p.choices s).length)
    (branches : Branches p n) (pending : List (CheckJob p)) : List (CheckJob p) :=
  match branches with
  | .nil => pending
  | .cons first rest => .siblings marked s cursor within (.cons first rest) :: pending

omit [DecidableEq Key] in
private theorem pushCheckSiblings_weight {p : Problem Key} (marked : CheckState Key)
    (s : Fin p.sources) (cursor : Nat) {n : Nat} (within : cursor + n ≤ (p.choices s).length)
    (branches : Branches p n) (pending : List (CheckJob p)) :
    checkJobsWeight (pushCheckSiblings marked s cursor within branches pending) ≤
      sizeOf branches + checkJobsWeight pending := by
  cases branches <;> simp [pushCheckSiblings, checkJobsWeight, CheckJob.weight]

private def checkJobs (p : Problem Key) (index : CheckIndex p) : List (CheckJob p) → Bool
  | [] => true
  | .visit state (.leaf b) :: pending =>
    if (index.blockers.get b).all (fun k => decide (k ∈ state.bucket k)) then
      checkJobs p index pending
    else false
  | .visit state (.split s branches) :: pending =>
    if state.marked.contains s.val then false
    else checkJobs p index (pushCheckSiblings (state.mark s.val) s 0 (by simp) branches pending)
  | .siblings _ _ _ _ .nil :: pending => checkJobs p index pending
  | .siblings marked s cursor within (.cons first rest) :: pending =>
    let choice : Fin (p.choices s).length :=
      ⟨cursor, Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.zero_lt_succ _) _) within⟩
    checkJobs p index (.visit (marked.addTarget (index.target s choice)) first ::
      pushCheckSiblings marked s (cursor + 1) ((Nat.succ_add_eq_add_succ cursor _).symm ▸ within) rest pending)
termination_by jobs => checkJobsWeight jobs
decreasing_by
  · simp [checkJobsWeight, CheckJob.weight]
    omega
  · have bound := pushCheckSiblings_weight (state.mark s.val) s 0 (by simp) branches pending
    simp [checkJobsWeight, CheckJob.weight]
    omega
  · simp [checkJobsWeight, CheckJob.weight]
  · have bound := pushCheckSiblings_weight marked s (cursor + 1)
      ((Nat.succ_add_eq_add_succ cursor _).symm ▸ within) rest pending
    simp [checkJobsWeight, CheckJob.weight]
    omega

private def CheckJob.reference {p : Problem Key} (index : CheckIndex p) : CheckJob p → Bool
  | .visit state tree => checkAccumulated p index state tree
  | .siblings marked s cursor within branches =>
    checkAccumulatedBranches p index marked s cursor within branches

private theorem pushCheckSiblings_reference {p : Problem Key} (index : CheckIndex p)
    (marked : CheckState Key) (s : Fin p.sources) (cursor : Nat) {n : Nat}
    (within : cursor + n ≤ (p.choices s).length) (branches : Branches p n)
    (pending : List (CheckJob p)) :
    (pushCheckSiblings marked s cursor within branches pending).all (CheckJob.reference index) =
      (checkAccumulatedBranches p index marked s cursor within branches &&
        pending.all (CheckJob.reference index)) := by
  cases branches <;> rfl

private theorem checkJobs_eq (p : Problem Key) (index : CheckIndex p) (jobs : List (CheckJob p)) :
    checkJobs p index jobs = jobs.all (CheckJob.reference index) := by
  induction jobs using checkJobs.induct p index with
  | case1 => rw [checkJobs]; rfl
  | case2 state b pending passes ih =>
    simp only [checkJobs, passes, if_true, List.all_cons, CheckJob.reference, checkAccumulated,
      Bool.true_and, ih]
  | case3 state b pending rejects =>
    have failed := Bool.eq_false_iff.2 rejects
    simp only [checkJobs, failed, Bool.false_eq_true, if_false, List.all_cons, CheckJob.reference,
      checkAccumulated, Bool.false_and]
  | case4 state s branches pending present =>
    simp only [checkJobs, present, if_true, List.all_cons, CheckJob.reference, checkAccumulated,
      Bool.not_true, Bool.false_and]
  | case5 state s branches pending fresh ih =>
    have absent := Bool.eq_false_iff.2 fresh
    simp only [checkJobs, absent, Bool.false_eq_true, if_false, List.all_cons, CheckJob.reference,
      checkAccumulated, Bool.not_false, Bool.true_and, ih, pushCheckSiblings_reference]
  | case6 marked s cursor within pending ih =>
    simp only [checkJobs, List.all_cons, CheckJob.reference, checkAccumulatedBranches, Bool.true_and, ih]
  | case7 =>
    rename_i choice ih
    simpa only [checkJobs, List.all_cons, CheckJob.reference, checkAccumulatedBranches,
      pushCheckSiblings_reference, Bool.and_assoc, choice] using ih

private def checkFromAccumulated (keyHash : Key → UInt64) (deduplicate : Bool)
    (p : Problem Key) (pre : Prefix p) (tree : Tree p) : Bool :=
  let index := prepare p
  checkJobs p index [.visit (prepareState index pre keyHash deduplicate) tree]

private theorem checkFromAccumulated_eq (keyHash : Key → UInt64) (deduplicate : Bool)
    (p : Problem Key) (pre : Prefix p) (tree : Tree p) :
    checkFromAccumulated keyHash deduplicate p pre tree = checkFrom p pre tree :=
  (checkJobs_eq p _ _).trans (by
    simp only [List.all_cons, CheckJob.reference, List.all_nil, Bool.and_true, checkFrom]
    exact checkAccumulated_eq p (prepare p) tree pre _
      (prepareState_represents (prepare p) pre keyHash deduplicate))

-- Equality-only callers use one bucket and retain constant-time insertion.
private def checkFromEquality (p : Problem Key) (pre : Prefix p) (tree : Tree p) : Bool :=
  checkFromAccumulated (fun _ => 0) false p pre tree

@[csimp] private theorem checkFrom_eq_equality : @checkFrom = @checkFromEquality := by
  funext Key inst p pre tree
  exact (checkFromAccumulated_eq (fun _ => 0) false p pre tree).symm

/-- Check a tree using persistent hash buckets. Key equality decides membership
within each bucket, including when different keys have the same hash. -/
def checkFromHashed [Hashable Key] (p : Problem Key) (pre : Prefix p) (tree : Tree p) : Bool :=
  checkFromAccumulated hash true p pre tree

theorem checkFromHashed_eq [Hashable Key] (p : Problem Key) (pre : Prefix p) (tree : Tree p) :
    checkFromHashed p pre tree = checkFrom p pre tree :=
  checkFromAccumulated_eq hash true p pre tree

def check (p : Problem Key) (tree : Tree p) : Bool := checkFrom p (Prefix.empty p) tree

private theorem checkFrom_leaf_eq (p : Problem Key) (pre : Prefix p) (b : Fin p.blockers.length) :
    checkFrom p pre (.leaf b) = checkLeaf p pre b :=
  (prepare p).checkBlocker_eq pre b

private def atCursor {limit n : Nat} (cursor : Nat) (within : cursor + n ≤ limit) (i : Fin n) :
    Fin limit :=
  ⟨cursor + i.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) within⟩

private theorem checkBranches_iff (p : Problem Key) (index : CheckIndex p) (pre : Prefix p)
    (s : Fin p.sources) {n : Nat} (branches : Branches p n) (cursor : Nat)
    (within : cursor + n ≤ (p.choices s).length) :
    checkBranches p index pre s cursor within branches = true ↔
      ∀ i, checkIndexed p index (pre.extend s (atCursor cursor within i)) (branches.get i) = true := by
  induction branches using Branches.rec (motive_1 := fun _ => True) generalizing cursor with
  | leaf => trivial
  | split => trivial
  | nil => exact ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | @cons n first rest _ ih =>
    simp only [checkBranches, Bool.and_eq_true, ih]
    have firstIndex : atCursor cursor within (0 : Fin (n + 1)) =
        ⟨cursor, Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.zero_lt_succ _) _) within⟩ :=
      Fin.ext (congrArg (cursor + ·) (Fin.val_zero (n + 1)))
    have shifted (i : Fin n) : atCursor (cursor + 1) ((Nat.succ_add_eq_add_succ cursor _).symm ▸ within) i =
        atCursor cursor within i.succ := by
      apply Fin.ext
      exact Nat.succ_add_eq_add_succ ..
    have onFirst :
        checkIndexed p index (pre.extend s (atCursor cursor within 0))
            ((Branches.cons first rest).get 0) =
          checkIndexed p index (pre.extend s
            ⟨cursor, Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.zero_lt_succ _) _) within⟩)
            first := by
      change checkIndexed p index (pre.extend s (atCursor cursor within 0)) first = _
      exact congrArg (fun choice => checkIndexed p index (pre.extend s choice) first) firstIndex
    have onTail (i : Fin n) :
        checkIndexed p index (pre.extend s (atCursor cursor within i.succ))
            ((Branches.cons first rest).get i.succ) =
          checkIndexed p index (pre.extend s
            (atCursor (cursor + 1) ((Nat.succ_add_eq_add_succ cursor _).symm ▸ within) i))
            (rest.get i) := by
      change checkIndexed p index (pre.extend s (atCursor cursor within i.succ))
        (Fin.cases first (fun j => rest.get j) i.succ) = _
      rw [Fin.cases_succ]
      exact congrArg (fun choice => checkIndexed p index (pre.extend s choice) (rest.get i))
        (shifted i).symm
    constructor
    · rintro ⟨first, rest⟩ i
      exact Fin.cases (onFirst.trans first) (fun j => (onTail j).trans (rest j)) i
    · intro all
      exact ⟨onFirst.symm.trans (all 0), fun i => (onTail i).symm.trans (all i.succ)⟩

theorem checkSplit_iff (p : Problem Key) (pre : Prefix p) (s : Fin p.sources)
    (branches : Branches p (p.choices s).length) :
    checkFrom p pre (.split s branches) = true ↔
      pre s = none ∧ ∀ i, checkFrom p (pre.extend s i) (branches.get i) = true := by
  let within : 0 + (p.choices s).length ≤ (p.choices s).length :=
    (Nat.zero_add _).symm ▸ Nat.le_refl _
  change ((pre s).isNone && checkBranches p (prepare p) pre s 0 within branches) = true ↔ _
  rw [Bool.and_eq_true, Option.isNone_iff_eq_none, checkBranches_iff]
  have atZero (i : Fin (p.choices s).length) :
      checkIndexed p (prepare p) (pre.extend s (atCursor 0 within i)) (branches.get i) =
        checkFrom p (pre.extend s i) (branches.get i) :=
    congrArg (fun choice => checkIndexed p (prepare p) (pre.extend s choice) (branches.get i))
      (Fin.ext (Nat.zero_add i.val))
  exact ⟨fun ⟨fresh, ok⟩ => ⟨fresh, fun i => (atZero i).symm.trans (ok i)⟩,
    fun ⟨fresh, ok⟩ => ⟨fresh, fun i => (atZero i).trans (ok i)⟩⟩

/-- A total completion follows precisely the child at its chosen position. -/
theorem follows_split {p : Problem Key} {pre : Prefix p} {s : Fin p.sources}
    {branches : Branches p (p.choices s).length}
    (ok : checkFrom p pre (.split s branches) = true) {route : Assignment p}
    (completes : Completes p pre route) :
    ∃ i : Fin (p.choices s).length,
      Completes p (pre.extend s i) route ∧
      checkFrom p (pre.extend s i) (branches.get i) = true ∧
      ∀ j, Completes p (pre.extend s j) route → j = i := by
  obtain ⟨fresh, checked⟩ := (checkSplit_iff p pre s branches).1 ok
  refine ⟨route s, (completes_extend_iff fresh _ _).2 ⟨completes, rfl⟩, checked _, ?_⟩
  intro j completed
  exact ((completes_extend_iff fresh j _).1 completed).2.symm

theorem checkFrom_sound (p : Problem Key) (pre : Prefix p) (tree : Tree p)
    (ok : checkFrom p pre tree = true) (route : Assignment p)
    (completes : Completes p pre route) : Blocked p route := by
  suffices sound : ∀ pre, checkFrom p pre tree = true → Completes p pre route → Blocked p route by
    exact sound pre ok completes
  clear pre ok completes
  induction tree using Tree.rec (motive_2 := fun n branches => ∀ (i : Fin n) pre,
      checkFrom p pre (branches.get i) = true → Completes p pre route → Blocked p route) with
  | leaf b =>
    intro pre ok completes
    have leaf := (checkFrom_leaf_eq p pre b).symm.trans ok
    exact ⟨b, fun k listed => forcedTargets_selected completes ((checkLeaf_iff p pre b).1 leaf k listed)⟩
  | split s branches ih =>
    intro pre ok completes
    obtain ⟨i, completed, checked, _⟩ := follows_split ok completes
    exact ih i _ checked completed
  | nil =>
    rename_i i _ _ _
    exact Fin.elim0 i
  | cons first rest ihFirst ihRest =>
    rename_i i pre checked completed
    refine Fin.cases (motive := fun i =>
      checkFrom p pre ((Branches.cons first rest).get i) = true → Blocked p route) ?_
      (fun j => ?_) i checked
    · intro zero
      exact ihFirst pre (by simpa [Branches.get] using zero) completed
    · intro succ
      exact ihRest j pre (by simpa [Branches.get] using succ) completed

theorem check_sound (p : Problem Key) (tree : Tree p) (ok : check p tree = true)
    (route : Assignment p) : Blocked p route :=
  checkFrom_sound p (Prefix.empty p) tree ok route (completes_empty p route)

private def Branches.collect {p : Problem Key} :
    (n : Nat) → (Fin n → Option (Tree p)) → Option (Branches p n)
  | 0, _ => some .nil
  | n + 1, fallbacks => do
    let first ← fallbacks 0
    let rest ← collect n (fun i => fallbacks i.succ)
    pure (.cons first rest)

private def Branches.reverseOnto {p : Problem Key} :
    {taken : Nat} → Branches p taken → {count : Nat} → Branches p count → Branches p (count + taken)
  | _, .nil, _, tail => tail
  | _, .cons (n := taken) tree rest, count, tail =>
    cast (congrArg (Branches p) (Nat.succ_add_eq_add_succ count taken))
      (reverseOnto rest (.cons tree tail))

-- Each successful callback prepends one result. Restore order only after the last one.
private def Branches.collectCursor {p : Problem Key} {n : Nat}
    (fallbacks : Fin n → Option (Tree p)) :
    (count : Nat) → {taken : Nat} → Branches p taken → count + taken = n → Option (Branches p n)
  | 0, _, rev, full => some (cast (congrArg (Branches p) full) (reverseOnto rev .nil))
  | count + 1, taken, rev, full =>
    match fallbacks ⟨taken, by omega⟩ with
    | none => none
    | some tree =>
      collectCursor fallbacks count (.cons tree rev)
        ((Nat.succ_add_eq_add_succ count taken).symm.trans full)

omit [DecidableEq Key] in
private theorem Branches.collectCursor_eq {p : Problem Key} {n : Nat} {taken count : Nat}
    (fallbacks : Fin n → Option (Tree p)) (rev : Branches p taken) (full : count + taken = n) :
    collectCursor fallbacks count rev full = (collect count (fun i =>
      fallbacks ⟨taken + i.val, by have := i.isLt; omega⟩)).map
      (fun tail => cast (congrArg (Branches p) full) (reverseOnto rev tail)) := by
  induction count generalizing taken with
  | zero => rfl
  | succ count ih =>
    simp only [collectCursor, collect, Fin.val_zero, Nat.add_zero]
    cases fallbacks ⟨taken, by omega⟩ with
    | none => rfl
    | some tree =>
      simp only [ih, Fin.val_succ, Nat.succ_add_eq_add_succ]
      cases collect count (fun i => fallbacks ⟨taken + (i.val + 1), by have := i.isLt; omega⟩) with
      | none => rfl
      | some tail => simp [reverseOnto]

private def Branches.collectIndexed {p : Problem Key} (n : Nat)
    (fallbacks : Fin n → Option (Tree p)) : Option (Branches p n) :=
  collectCursor fallbacks n .nil rfl

-- The cursor visits the same positions with a direct call to the original callback.
@[csimp] private theorem Branches.collect_eq_indexed : @collect = @collectIndexed := by
  funext Key p n fallbacks
  simpa [collectIndexed, reverseOnto] using (collectCursor_eq fallbacks .nil (Nat.add_zero n)).symm

omit [DecidableEq Key] in
private theorem Branches.collect_get {p : Problem Key} {n : Nat} {branches : Branches p n}
    (fallbacks : Fin n → Option (Tree p)) (built : collect n fallbacks = some branches) (i : Fin n) :
    fallbacks i = some (branches.get i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases first : fallbacks 0 with
    | none => simp [collect, first] at built
    | some firstTree =>
      cases rest : collect n (fun i => fallbacks i.succ) with
      | none => simp [collect, first, rest] at built
      | some restTrees =>
        have same : branches = .cons firstTree restTrees := by
          simpa [collect, first, rest] using built.symm
        subst branches
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa [Branches.get] using first
        · simpa [Branches.get] using ih (fun i => fallbacks i.succ) rest j

omit [DecidableEq Key] in
private theorem Branches.collect_complete {p : Problem Key} {n : Nat}
    (fallbacks : Fin n → Option (Tree p)) (all : ∀ i, ∃ tree, fallbacks i = some tree) :
    ∃ branches, collect n fallbacks = some branches := by
  induction n with
  | zero => exact ⟨.nil, rfl⟩
  | succ n ih =>
    obtain ⟨first, hFirst⟩ := all 0
    obtain ⟨rest, hRest⟩ := ih (fun i => fallbacks i.succ) (fun i => all i.succ)
    exact ⟨.cons first rest, by simp [collect, hFirst, hRest]⟩

private def exhaustiveFrom (p : Problem Key) (find : Prefix p → Option (Fin p.blockers.length))
    (pre : Prefix p) : List (Fin p.sources) → Option (Tree p)
  | [] => (find pre).map .leaf
  | s :: todo =>
    (Branches.collect _ fun i => exhaustiveFrom p find (pre.extend s i) todo).map (.split s)

private def firstEmptySource (p : Problem Key) (sources : List (Fin p.sources)) :
    Option { s : Fin p.sources // (p.choices s).length = 0 } :=
  sources.findSome? fun s =>
    if empty : (p.choices s).isEmpty then
      some ⟨s, List.isEmpty_iff_length_eq_zero.1 empty⟩
    else none

private def exhaustiveUsing (p : Problem Key) (sources : List (Fin p.sources))
    (run : Unit → Option (Tree p)) : Option (Tree p) :=
  match firstEmptySource p sources with
  | some s => some (.split s.val (s.property.symm ▸ .nil))
  | none => run ()

/-- Return a single zero-branch split at the first empty source. Otherwise,
enumerate complete routings in source order and build a tree when every routing is blocked. -/
def exhaustive (p : Problem Key) : Option (Tree p) :=
  let sources := List.finRange p.sources
  exhaustiveUsing p sources fun _ => exhaustiveFrom p (findLeaf p) (Prefix.empty p) sources

omit [DecidableEq Key] in
private theorem CheckIndex.domainSize_eq {p : Problem Key} (index : CheckIndex p)
    (s : Fin p.sources) : (index.domains.get s).size = (p.choices s).length := by
  rw [index.domain_eq, List.size_toArray]

private def Branches.collectSized {p : Problem Key} {n : Nat} (size : Nat) (eq : size = n)
    (fallbacks : Fin n → Option (Tree p)) : Option (Branches p n) :=
  collectCursor fallbacks size .nil ((Nat.add_zero size).trans eq)

omit [DecidableEq Key] in
private theorem Branches.collectSized_eq {p : Problem Key} {n : Nat} (size : Nat) (eq : size = n)
    (fallbacks : Fin n → Option (Tree p)) : collectSized size eq fallbacks = collect n fallbacks := by
  subst n
  simpa [collectSized, reverseOnto] using (collectCursor_eq fallbacks .nil (Nat.add_zero size))

private def findCarried {p : Problem Key} (index : CheckIndex p)
    (candidates : List (Fin p.blockers.length)) (state : CheckState Key) : Option (Fin p.blockers.length) :=
  candidates.find? fun b => (index.blockers.get b).all fun k => decide (k ∈ state.bucket k)

private def producerReference (p : Problem Key) (index : CheckIndex p)
    (candidates : List (Fin p.blockers.length)) : List (Fin p.sources) → CheckState Key → Option (Tree p)
  | [], state => (findCarried index candidates state).map .leaf
  | s :: todo, state =>
    let branches := Branches.collectSized (index.domains.get s).size (index.domainSize_eq s) fun i =>
      producerReference p index candidates todo ((state.mark s.val).addTarget (index.target s i))
    branches.map (.split s)

private theorem producerReference_eq (p : Problem Key) (index : CheckIndex p)
    (todo : List (Fin p.sources)) (pre : Prefix p) (state : CheckState Key) (rep : state.Represents pre)
    (fresh : ∀ s ∈ todo, pre s = none) (distinct : todo.Nodup) :
    producerReference p index (List.finRange p.blockers.length) todo state =
      exhaustiveFrom p (findLeaf p) pre todo := by
  induction todo generalizing pre state with
  | nil =>
    have tests : (fun b => (index.blockers.get b).all fun k => decide (k ∈ state.bucket k)) =
        checkLeaf p pre := funext fun b => (rep.checkKnown_eq index b).trans (index.checkBlocker_eq pre b)
    simp only [producerReference, exhaustiveFrom, findCarried, tests, findLeaf]
  | cons s todo ih =>
    obtain ⟨notListed, restDistinct⟩ := List.nodup_cons.1 distinct
    have child (i : Fin (p.choices s).length) :=
      ih (pre.extend s i) ((state.mark s.val).addTarget (index.target s i))
        (rep.descend index s i (fresh s List.mem_cons_self)) (fun t mem =>
          (pre.extend_other i (fun same => notListed (same ▸ mem))).trans
            (fresh t (List.mem_cons_of_mem s mem))) restDistinct
    simp only [producerReference, exhaustiveFrom, Branches.collectSized_eq, funext child]

-- A last-child frame carries no parent state. Its reversed successes suffice to rebuild the split.
private inductive ProducerFrame (p : Problem Key) where
  | finish (source : Fin p.sources) (taken : Nat) (reversed : Branches p taken)
      (full : taken + 1 = (p.choices source).length)
  | siblings (source : Fin p.sources) (todo : List (Fin p.sources)) (marked : CheckState Key)
      (count taken : Nat) (reversed : Branches p taken)
      (full : count + 1 + (taken + 1) = (p.choices source).length)

private def ProducerFrame.push {p : Problem Key} (s : Fin p.sources) (todo : List (Fin p.sources))
    (marked : CheckState Key) (count taken : Nat) (rev : Branches p taken)
    (full : count + (taken + 1) = (p.choices s).length) : ProducerFrame p :=
  match count with
  | 0 => .finish s taken rev ((Nat.zero_add _).symm.trans full)
  | n + 1 => .siblings s todo marked n taken rev full

private def finishSplit {p : Problem Key} (s : Fin p.sources) {taken : Nat}
    (rev : Branches p taken) (full : taken = (p.choices s).length) : Tree p :=
  .split s (cast (congrArg (Branches p) ((Nat.zero_add taken).trans full))
    (Branches.reverseOnto rev .nil))

private inductive ProducerTask (p : Problem Key) where
  | visit (todo : List (Fin p.sources)) (state : CheckState Key)
  | returned (tree : Tree p)

-- The measure appears only in the termination proof. The loop advances one event at a time.
private def producerWork {p : Problem Key} (index : CheckIndex p) : List (Fin p.sources) → Nat
  | [] => 1
  | s :: todo => (index.domains.get s).size * (producerWork index todo + 1) + 1

private def ProducerTask.work {p : Problem Key} (index : CheckIndex p) : ProducerTask p → Nat
  | .visit todo _ => producerWork index todo
  | .returned _ => 0

private def ProducerFrame.work {p : Problem Key} (index : CheckIndex p) : ProducerFrame p → Nat
  | .finish .. => 1
  | .siblings _ todo _ count _ _ _ => (count + 1) * (producerWork index todo + 1) + 1

omit [DecidableEq Key] in
private theorem ProducerFrame.push_work {p : Problem Key} (index : CheckIndex p) (s : Fin p.sources)
    (todo : List (Fin p.sources)) (marked : CheckState Key) (count taken : Nat) (rev : Branches p taken)
    (full : count + (taken + 1) = (p.choices s).length) :
    (push s todo marked count taken rev full).work index = count * (producerWork index todo + 1) + 1 := by
  cases count <;> simp [push, work]

private def producerStackWork {p : Problem Key} (index : CheckIndex p) : List (ProducerFrame p) → Nat
  | [] => 0
  | frame :: stack => frame.work index + producerStackWork index stack

private def producerStackLoop {p : Problem Key} (index : CheckIndex p)
    (candidates : List (Fin p.blockers.length)) (task : ProducerTask p) (stack : List (ProducerFrame p)) :
    Option (Tree p) :=
  match task with
  | .visit [] state =>
    match findCarried index candidates state with
    | none => none
    | some b => producerStackLoop index candidates (.returned (.leaf b)) stack
  | .visit (s :: todo) state =>
    let marked := state.mark s.val
    match width : (index.domains.get s).size with
    | 0 =>
      let full := width.symm.trans (index.domainSize_eq s)
      producerStackLoop index candidates (.returned (finishSplit s .nil full)) stack
    | count + 1 =>
      let full := width.symm.trans (index.domainSize_eq s)
      let first : Fin (p.choices s).length := ⟨0, by omega⟩
      let frame := ProducerFrame.push s todo marked count 0 .nil (by omega)
      producerStackLoop index candidates (.visit todo (marked.addTarget (index.target s first)))
        (frame :: stack)
  | .returned tree =>
    match stack with
    | [] => some tree
    | .finish s _ rev full :: rest =>
      producerStackLoop index candidates (.returned (finishSplit s (.cons tree rev) full)) rest
    | .siblings s todo marked count taken rev full :: rest =>
      let next : Fin (p.choices s).length := ⟨taken + 1, by omega⟩
      let frame := ProducerFrame.push s todo marked count (taken + 1) (.cons tree rev) (by omega)
      producerStackLoop index candidates (.visit todo (marked.addTarget (index.target s next)))
        (frame :: rest)
termination_by task.work index + producerStackWork index stack
decreasing_by
  all_goals
    simp only [ProducerTask.work, producerWork, producerStackWork]
    try rw [ProducerFrame.push_work]
    try simp only [ProducerFrame.work]
    try rw [show (index.domains.get s).size = 0 by assumption]
    try rw [show (index.domains.get s).size = count.succ by assumption]
    try simp only [Nat.zero_mul, Nat.succ_mul]
    all_goals omega

private def pendingSplit {p : Problem Key} (index : CheckIndex p)
    (candidates : List (Fin p.blockers.length)) (s : Fin p.sources) (todo : List (Fin p.sources))
    (marked : CheckState Key) (count : Nat) {taken : Nat} (rev : Branches p taken)
    (full : count + taken = (p.choices s).length) : Option (Tree p) :=
  (Branches.collectCursor (fun i => producerReference p index candidates todo
    (marked.addTarget (index.target s i))) count rev full).map (.split s)

private theorem producerReference_split {p : Problem Key} (index : CheckIndex p)
    (candidates : List (Fin p.blockers.length)) (s : Fin p.sources) (todo : List (Fin p.sources))
    (state : CheckState Key) (width : Nat) (same : (index.domains.get s).size = width) :
    producerReference p index candidates (s :: todo) state =
      pendingSplit index candidates s todo (state.mark s.val) width .nil
        ((Nat.add_zero width).trans (same.symm.trans (index.domainSize_eq s))) := by
  subst width
  rfl

private theorem pendingSplit_succ {p : Problem Key} (index : CheckIndex p)
    (candidates : List (Fin p.blockers.length)) (s : Fin p.sources) (todo : List (Fin p.sources))
    (marked : CheckState Key) (count : Nat) {taken : Nat} (rev : Branches p taken)
    (full : count + 1 + taken = (p.choices s).length) :
    pendingSplit index candidates s todo marked (count + 1) rev full =
      (producerReference p index candidates todo (marked.addTarget (index.target s ⟨taken, by omega⟩))).bind
        (fun child => pendingSplit index candidates s todo marked count (.cons child rev) (by omega)) := by
  unfold pendingSplit
  rw [Branches.collectCursor]
  cases producerReference p index candidates todo (marked.addTarget (index.target s ⟨taken, by omega⟩)) <;> rfl

private def ProducerFrame.result {p : Problem Key} (index : CheckIndex p)
    (candidates : List (Fin p.blockers.length)) (child : Tree p) : ProducerFrame p → Option (Tree p)
  | .finish s _ rev full => some (finishSplit s (.cons child rev) full)
  | .siblings s todo marked count _ rev full =>
    pendingSplit index candidates s todo marked (count + 1) (.cons child rev) full

private theorem ProducerFrame.push_result {p : Problem Key} (index : CheckIndex p)
    (candidates : List (Fin p.blockers.length)) (s : Fin p.sources) (todo : List (Fin p.sources))
    (marked : CheckState Key) (count taken : Nat) (rev : Branches p taken)
    (full : count + (taken + 1) = (p.choices s).length) (child : Tree p) :
    (push s todo marked count taken rev full).result index candidates child =
      pendingSplit index candidates s todo marked count (.cons child rev) full := by
  cases count <;> rfl

private def finishProducer {p : Problem Key} (index : CheckIndex p)
    (candidates : List (Fin p.blockers.length)) : List (ProducerFrame p) → Tree p → Option (Tree p)
  | [], tree => some tree
  | frame :: stack, tree => (frame.result index candidates tree).bind (finishProducer index candidates stack)

private def ProducerTask.result {p : Problem Key} (index : CheckIndex p)
    (candidates : List (Fin p.blockers.length)) : ProducerTask p → Option (Tree p)
  | .visit todo state => producerReference p index candidates todo state
  | .returned tree => some tree

private theorem producerStackLoop_eq {p : Problem Key} (index : CheckIndex p)
    (candidates : List (Fin p.blockers.length)) (task : ProducerTask p) (stack : List (ProducerFrame p)) :
    producerStackLoop index candidates task stack =
      (task.result index candidates).bind (finishProducer index candidates stack) := by
  fun_induction producerStackLoop index candidates task stack with
  | case1 stack state found => simp [ProducerTask.result, producerReference, found]
  | case2 stack state b found ih =>
    rw [ih]
    simp [ProducerTask.result, producerReference, found]
  | case3 stack s todo state width full ih =>
    rw [ih]
    simp only [ProducerTask.result, Option.bind_some]
    rw [producerReference_split index candidates s todo state 0 width]
    rfl
  | case4 stack s todo state marked count width full first frame ih =>
    rw [ih]
    simp only [ProducerTask.result, finishProducer]
    rw [producerReference_split index candidates s todo state (count + 1) width, pendingSplit_succ,
      Option.bind_assoc]
    simp only [frame, ProducerFrame.push_result]
    rfl
  | case5 tree => rfl
  | case6 tree s taken rev full rest ih => rw [ih]; rfl
  | case7 tree s todo marked count taken rev full rest next frame ih =>
    rw [ih]
    simp only [ProducerTask.result, Option.bind_some, finishProducer]
    simp only [frame, ProducerFrame.push_result]
    rw [ProducerFrame.result, pendingSplit_succ, Option.bind_assoc]

private def exhaustiveWith (keyHash : Key → UInt64) (deduplicate : Bool)
    (p : Problem Key) : Option (Tree p) :=
  let sources := List.finRange p.sources
  exhaustiveUsing p sources fun _ =>
    let index := prepare p
    let initial := prepareState index (Prefix.empty p) keyHash deduplicate
    producerStackLoop index (List.finRange p.blockers.length) (.visit sources initial) []

private theorem finRange_nodup (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.nodup_cons]
    constructor
    · simp [List.mem_map, Fin.succ_ne_zero]
    · simpa [List.Nodup, List.pairwise_map] using ih

private theorem exhaustiveWith_eq (keyHash : Key → UInt64) (deduplicate : Bool) (p : Problem Key) :
    exhaustiveWith keyHash deduplicate p = exhaustive p := by
  unfold exhaustiveWith exhaustive
  apply congrArg (exhaustiveUsing p (List.finRange p.sources))
  funext unused
  simp only [producerStackLoop_eq, ProducerTask.result, finishProducer, Option.bind_fun_some]
  exact producerReference_eq p (prepare p) (List.finRange p.sources) (Prefix.empty p)
    (prepareState (prepare p) (Prefix.empty p) keyHash deduplicate)
    (prepareState_represents (prepare p) (Prefix.empty p) keyHash deduplicate)
    (fun _ _ => rfl) (finRange_nodup p.sources)

-- Equality-only callers use a single membership bucket.
private def exhaustiveIndexed (p : Problem Key) : Option (Tree p) :=
  exhaustiveWith (fun _ => 0) false p

@[csimp] private theorem exhaustive_eq_indexed : @exhaustive = @exhaustiveIndexed := by
  funext Key inst p
  exact (exhaustiveWith_eq (fun _ => 0) false p).symm

/-- Synthesize the same ordered certificate with persistent hash buckets for
selected targets. Key equality resolves collisions. -/
def exhaustiveHashed [Hashable Key] (p : Problem Key) : Option (Tree p) :=
  exhaustiveWith hash true p

theorem exhaustiveHashed_eq [Hashable Key] (p : Problem Key) : exhaustiveHashed p = exhaustive p :=
  exhaustiveWith_eq hash true p

private theorem exhaustiveFrom_spec (p : Problem Key) (pre : Prefix p) (todo : List (Fin p.sources))
    (remaining : ∀ s, pre s = none ↔ s ∈ todo) (distinct : todo.Nodup) :
    (∀ tree, exhaustiveFrom p (findLeaf p) pre todo = some tree → checkFrom p pre tree = true) ∧
      ((∀ route, Completes p pre route → Blocked p route) →
        ∃ tree, exhaustiveFrom p (findLeaf p) pre todo = some tree) := by
  induction todo generalizing pre with
  | nil =>
    constructor
    · intro tree built
      obtain ⟨b, found, rfl⟩ := Option.map_eq_some_iff.1 built
      exact (checkFrom_leaf_eq p pre b).trans (findLeaf_sound found)
    · intro closed
      have assigned (s : Fin p.sources) : (pre s).isSome := Option.isSome_iff_ne_none.2
        (fun absent => List.not_mem_nil ((remaining s).1 absent))
      let route : Assignment p := fun s => (pre s).get (assigned s)
      have full (s : Fin p.sources) : pre s = some (route s) := Option.eq_some_of_isSome (assigned s)
      have completes : Completes p pre route :=
        fun s _ picked => Option.some.inj ((full s).symm.trans picked)
      obtain ⟨b, blocked⟩ := closed route completes
      have leaf := (checkLeaf_iff p pre b).2
        (fun k listed => selected_forcedTargets full (blocked k listed))
      cases found : findLeaf p pre with
      | none =>
        have failed := (findLeaf_none_iff p pre).1 found b
        simp [leaf] at failed
      | some b' => exact ⟨.leaf b', by simp [exhaustiveFrom, found]⟩
  | cons s todo ih =>
    have fresh := (remaining s).2 List.mem_cons_self
    obtain ⟨notListed, restDistinct⟩ := List.nodup_cons.1 distinct
    have next (i : Fin (p.choices s).length) (t : Fin p.sources) :
        pre.extend s i t = none ↔ t ∈ todo := by
      by_cases same : s = t
      · subst t
        simp [notListed]
      · simp [pre.extend_other i same, remaining, List.mem_cons, Ne.symm same]
    constructor
    · intro tree built
      obtain ⟨branches, collected, rfl⟩ := Option.map_eq_some_iff.1 built
      apply (checkSplit_iff p pre s branches).2
      refine ⟨fresh, fun i => ?_⟩
      exact (ih (pre.extend s i) (next i) restDistinct).1 _
        (Branches.collect_get _ collected i)
    · intro closed
      have child (i : Fin (p.choices s).length) :
          ∃ tree, exhaustiveFrom p (findLeaf p) (pre.extend s i) todo = some tree :=
        (ih (pre.extend s i) (next i) restDistinct).2 fun route completes =>
          closed route ((completes_extend_iff fresh i route).1 completes).1
      obtain ⟨branches, collected⟩ := Branches.collect_complete _ child
      exact ⟨.split s branches, by simp [exhaustiveFrom, collected]⟩

theorem exhaustive_checked (p : Problem Key) (tree : Tree p) (built : exhaustive p = some tree) :
    check p tree = true := by
  cases first : firstEmptySource p (List.finRange p.sources) with
  | some s =>
    simp only [exhaustive, exhaustiveUsing, first, Option.some.injEq] at built
    subst tree
    exact (checkSplit_iff p (Prefix.empty p) s.val _).2
      ⟨rfl, fun i => Fin.elim0 (i.cast s.property)⟩
  | none =>
    simp only [exhaustive, exhaustiveUsing, first] at built
    exact (exhaustiveFrom_spec p (Prefix.empty p) (List.finRange p.sources)
      (fun s => ⟨fun _ => List.mem_finRange s, fun _ => rfl⟩) (finRange_nodup _)).1 tree built

theorem exhaustive_complete (p : Problem Key) (closed : ∀ route, Blocked p route) :
    ∃ tree, exhaustive p = some tree := by
  simp only [exhaustive, exhaustiveUsing]
  split
  · exact ⟨_, rfl⟩
  · exact (exhaustiveFrom_spec p (Prefix.empty p) (List.finRange p.sources)
      (fun s => ⟨fun _ => List.mem_finRange s, fun _ => rfl⟩) (finRange_nodup _)).2
      (fun route _ => closed route)

theorem exists_check_iff (p : Problem Key) :
    (∃ tree, check p tree = true) ↔ ∀ route, Blocked p route := by
  constructor
  · rintro ⟨tree, ok⟩ route
    exact check_sound p tree ok route
  · intro closed
    obtain ⟨tree, built⟩ := exhaustive_complete p closed
    exact ⟨tree, exhaustive_checked p tree built⟩

namespace Controls

private abbrev wideProducerProblem (width : Nat) : Problem Nat :=
  ⟨0, Fin.elim0, List.replicate width []⟩

private def indexedLeaf {width : Nat} (i : Fin width) : Tree (wideProducerProblem width) :=
  .leaf (i.cast (List.length_replicate (a := ([] : List Nat))).symm)

private def orderedLeaves {width count : Nat} (cursor : Nat) :
    Branches (wideProducerProblem width) count → Bool
  | .nil => true
  | .cons (.leaf b) rest => b.val == cursor && orderedLeaves (cursor + 1) rest
  | .cons (.split _ _) _ => false

private def wideProducerOrdered (width : Nat) : Bool :=
  match Branches.collect width (fun i => some (indexedLeaf i)) with
  | some branches => orderedLeaves 0 branches
  | none => false

private def wideProducerLateFailure (width : Nat) : Bool :=
  (Branches.collect width fun i =>
    if i.val + 1 == width then none else some (indexedLeaf i)).isNone

#guard wideProducerOrdered 65536
#guard wideProducerLateFailure 65536

private def wideExhaustiveProblem (width : Nat) (last : Nat) : Problem Nat :=
  let targets := List.replicate (width - 1) 0 ++ [last]
  ⟨1, fun _ => targets, [[0]]⟩

#guard (exhaustive (wideExhaustiveProblem 4096 0)).isSome
#guard (exhaustive (wideExhaustiveProblem 4096 1)).isNone

private def lateEmptyProblem (binarySources : Nat) : Problem Nat :=
  ⟨binarySources + 2, fun s => if s.val < binarySources then [0, 1] else [], []⟩

private def noBranches {p : Problem Key} {count : Nat} : Branches p count → Bool
  | .nil => true
  | .cons _ _ => false

private def firstLateEmptySplit (binarySources : Nat) : Bool :=
  let p := lateEmptyProblem binarySources
  match exhaustive p with
  | some (tree@(.split s branches)) => s.val == binarySources && noBranches branches && check p tree
  | _ => false

#guard firstLateEmptySplit 26

def compactFamily (n : Nat) : Problem (Nat × Fin 2) where
  sources := n + 1
  choices := Fin.cases [(0, 0)] fun i => [(i.val + 1, 0), (i.val + 1, 1)]
  blockers := [[(0, 0)]]

def binaryRoute (n : Nat) (bits : Fin n → Fin 2) : Assignment (compactFamily n) :=
  Fin.cases (motive := fun s => Fin ((compactFamily n).choices s).length) (0 : Fin 1) bits

theorem binaryRoute_recovers (n : Nat) (route : Assignment (compactFamily n)) :
    binaryRoute n (fun i => route i.succ) = route := by
  funext s
  refine Fin.cases ?_ (fun i => ?_) s
  · exact (Fin.fin_one_eq_zero (route (0 : Fin (n + 1)))).symm
  · rfl

private theorem binaryRoute_target (n : Nat) (bits : Fin n → Fin 2) (i : Fin n) :
    (compactFamily n).target i.succ (binaryRoute n bits i.succ) = (i.val + 1, bits i) := by
  change [(i.val + 1, (0 : Fin 2)), (i.val + 1, 1)].get (bits i) = (i.val + 1, bits i)
  generalize bits i = b
  refine Fin.cases rfl (fun j => ?_) b
  rw [Fin.fin_one_eq_zero j]
  rfl

theorem binaryRoute_selected_iff (n : Nat) (bits : Fin n → Fin 2) (i : Fin n) (b : Fin 2) :
    Selected (compactFamily n) (binaryRoute n bits) (i.val + 1, b) ↔ bits i = b := by
  constructor
  · rintro ⟨s, picked⟩
    rcases Fin.eq_zero_or_eq_succ s with rfl | ⟨j, rfl⟩
    · have inconsistent : 0 = i.val + 1 := congrArg Prod.fst picked
      cases inconsistent
    · rw [binaryRoute_target] at picked
      have same : j = i := Fin.ext (Nat.succ.inj (congrArg Prod.fst picked))
      subst j
      exact congrArg Prod.snd picked
  · intro same
    exact ⟨i.succ, (binaryRoute_target n bits i).trans (congrArg (i.val + 1, ·) same)⟩

/-- Each binary vector gives a distinct selected union, so the family has `2^n`
routings and `2^n` different unions. -/
theorem binaryRoutes_distinct_unions (n : Nat) (bits more : Fin n → Fin 2)
    (same : ∀ k, Selected (compactFamily n) (binaryRoute n bits) k ↔
      Selected (compactFamily n) (binaryRoute n more) k) : bits = more := by
  funext i
  have selected := (binaryRoute_selected_iff n bits i (bits i)).2 rfl
  exact ((binaryRoute_selected_iff n more i (bits i)).1 ((same _).1 selected)).symm

theorem root_leaf_all_binary_vectors (n : Nat) :
    check (compactFamily n) (.leaf (0 : Fin 1)) = true := by
  rw [check, checkFrom_leaf_eq]
  apply (checkLeaf_iff (compactFamily n) (Prefix.empty _) (0 : Fin 1)).2
  intro k listed
  have same : k = (0, 0) := List.mem_singleton.1 listed
  subst k
  exact List.mem_filterMap.2 ⟨(0 : Fin (n + 1)), List.mem_finRange _, rfl⟩

theorem root_leaf_twenty_binary_sources :
    check (compactFamily 20) (.leaf (0 : Fin 1)) = true := by decide

def varyingBlocker : Problem (Bool × Nat) := ⟨1, fun _ => [(false, 0), (true, 0)],
  [[(false, 0)], [(true, 0)]]⟩

theorem varying_blocker_accepted :
    check varyingBlocker (.split (0 : Fin 1) (.cons (.leaf (0 : Fin 2))
      (.cons (.leaf (1 : Fin 2)) .nil))) = true := by decide

private def leftRoute : Assignment varyingBlocker := fun _ => (0 : Fin 2)
private def rightRoute : Assignment varyingBlocker := fun _ => (1 : Fin 2)

theorem no_uniform_blocker : ¬ ∃ b : Fin varyingBlocker.blockers.length,
    ∀ route : Assignment varyingBlocker, ∀ k ∈ varyingBlocker.blockers.get b,
      Selected varyingBlocker route k := by
  rintro ⟨b, universal⟩
  refine Fin.cases ?_ (fun j => ?_) b universal
  · intro all
    have hit := all rightRoute (false, 0) (by decide)
    simp [Selected, varyingBlocker, Problem.target, rightRoute] at hit
  · rw [Fin.fin_one_eq_zero j]
    intro all
    have hit := all leftRoute (true, 0) (by decide)
    simp [Selected, varyingBlocker, Problem.target, leftRoute] at hit

def missingChoice : Problem Bool := ⟨1, fun _ => [false, true], [[false]]⟩

/-- Padding an omitted branch by another branch's proof cannot certify it. -/
theorem omitted_choice_rejected :
    check missingChoice (.split (0 : Fin 1) (.cons (.leaf (0 : Fin 1))
      (.cons (.leaf (0 : Fin 1)) .nil))) = false := by decide

def pooledChoices : Problem Bool := ⟨1, fun _ => [false, true], [[false, true]]⟩

theorem pooled_choices_rejected : (exhaustive pooledChoices).isNone = true := by decide

theorem repeated_source_rejected :
    let left : Tree varyingBlocker := .leaf (0 : Fin 2)
    let right : Tree varyingBlocker := .leaf (1 : Fin 2)
    let bad := Tree.split (0 : Fin 1) (.cons left (.cons right .nil))
    check varyingBlocker (.split (0 : Fin 1) (.cons bad (.cons right .nil))) = false := by decide

def noReplies : Problem Bool := ⟨0, Fin.elim0, []⟩

theorem no_replies_empty_product : ¬ ∃ tree, check noReplies tree = true := by
  intro ⟨tree, ok⟩
  obtain ⟨b, _⟩ := check_sound noReplies tree ok (fun s => Fin.elim0 s)
  exact Fin.elim0 b

def noReplyRoute : Problem Bool := ⟨1, fun _ => [], []⟩

theorem no_replies_required_source :
    check noReplyRoute (.split (0 : Fin 1) .nil) = true := by decide

def emptyBlocker : Problem Bool := ⟨0, Fin.elim0, [[]]⟩

theorem empty_blocker : check emptyBlocker (.leaf (0 : Fin 1)) = true := by decide

private def deepProducerProblem (depth : Nat) (blocker : Nat) : Problem Nat where
  sources := depth
  choices s := [s.val]
  blockers := [[blocker]]

private def deepProducerAccepted (depth : Nat) : Bool :=
  let p := deepProducerProblem depth 0
  match exhaustive p with
  | some tree => check p tree
  | none => false

#guard deepProducerAccepted 8192
#guard (exhaustive (deepProducerProblem 8192 8192)).isNone

private def manyKeyProducerAccepted (depth : Nat) : Bool :=
  let p : Problem Nat := ⟨depth, fun s => [s.val], [List.range depth]⟩
  match exhaustiveHashed p with
  | some tree => checkFromHashed p (Prefix.empty p) tree
  | none => false

#guard manyKeyProducerAccepted 8192

private def deepFirstRouteRejected (depth : Nat) : Bool :=
  let p : Problem Nat := ⟨depth, fun _ => [0, 1], [[2]]⟩
  (exhaustive p).isNone

#guard deepFirstRouteRejected 65536

mutual
  private def producedLeaves {p : Problem Key} : Tree p → List Nat
    | .leaf b => [b.val]
    | .split _ branches => producedBranchLeaves branches

  private def producedBranchLeaves {p : Problem Key} {n : Nat} : Branches p n → List Nat
    | .nil => []
    | .cons tree rest => producedLeaves tree ++ producedBranchLeaves rest
end

private def orderedProducerAfterSiblings : Bool :=
  let p : Problem Nat := ⟨2, fun s => [s.val * 2, s.val * 2 + 1], [[0, 2], [1, 2], [0, 3], [1, 3], []]⟩
  match exhaustiveHashed p with
  | some tree => producedLeaves tree == [0, 2, 1, 3] && checkFromHashed p (Prefix.empty p) tree
  | none => false

#guard orderedProducerAfterSiblings

end Controls

namespace CheckerControls

private abbrev unaryProblem (depth : Nat) : Problem Nat :=
  ⟨depth, fun _ => [0], [[0], [1]]⟩

private def unaryCertificate (depth : Nat) (badLeaf : Bool) : Tree (unaryProblem depth) :=
  (List.finRange depth).reverse.foldl (fun tail s => .split s (.cons tail .nil))
    (.leaf (if badLeaf then 1 else 0))

private abbrev combProblem (depth : Nat) : Problem Nat :=
  ⟨depth, fun _ => [0, 1], [[0], [1]]⟩

private def combCertificate (depth : Nat) (badLastSibling : Bool) : Tree (combProblem depth) :=
  (List.finRange depth).reverse.foldl (fun tail s =>
    let sibling : Tree (combProblem depth) := .leaf (if badLastSibling && s.val == 0 then 0 else 1)
    .split s (.cons tail (.cons sibling .nil))) (.leaf 0)

private def checkVerdict (p : Problem Nat) (tree : Tree p) (expected : Bool) : Bool :=
  (check p tree == expected) && (checkFromHashed p (Prefix.empty p) tree == expected)

#guard checkVerdict (unaryProblem 65536) (unaryCertificate 65536 false) true
#guard checkVerdict (unaryProblem 65536) (unaryCertificate 65536 true) false
#guard checkVerdict (combProblem 16384) (combCertificate 16384 false) true
-- The last sibling has no zero target, even though its predecessor does.
#guard checkVerdict (combProblem 16384) (combCertificate 16384 true) false

private def checkSuppliedPrefix : Bool :=
  let p : Problem Nat := ⟨2, fun _ => [0, 1], [[0, 1], [1], [2]]⟩
  let pre : Prefix p := (Prefix.empty p).extend 0 1
  let valid : Tree p := .split 1 (.cons (.leaf 0) (.cons (.leaf 1) .nil))
  let missing : Tree p := .split 1 (.cons (.leaf 0) (.cons (.leaf 2) .nil))
  let repeated : Tree p := .split 0 (.cons (.leaf 1) (.cons (.leaf 1) .nil))
  letI : Hashable Nat := ⟨fun _ => 0⟩
  checkFrom p pre valid && checkFromHashed p pre valid &&
    (!checkFrom p pre missing) && (!checkFromHashed p pre missing) &&
    (!checkFrom p pre repeated) && (!checkFromHashed p pre repeated)

#guard checkSuppliedPrefix

end CheckerControls

end Minerva.Transition.FiniteRoutingRefutation

/-- info: 'Minerva.Transition.FiniteRoutingRefutation.check' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FiniteRoutingRefutation.check

/-- info: 'Minerva.Transition.FiniteRoutingRefutation.checkFromHashed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FiniteRoutingRefutation.checkFromHashed

/-- info: 'Minerva.Transition.FiniteRoutingRefutation.checkFromHashed_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FiniteRoutingRefutation.checkFromHashed_eq

/-- info: 'Minerva.Transition.FiniteRoutingRefutation.check_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FiniteRoutingRefutation.check_sound

/-- info: 'Minerva.Transition.FiniteRoutingRefutation.follows_split' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FiniteRoutingRefutation.follows_split

/-- info: 'Minerva.Transition.FiniteRoutingRefutation.branch_reachable' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FiniteRoutingRefutation.branch_reachable

/-- info: 'Minerva.Transition.FiniteRoutingRefutation.exhaustive' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FiniteRoutingRefutation.exhaustive

/-- info: 'Minerva.Transition.FiniteRoutingRefutation.exhaustiveHashed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FiniteRoutingRefutation.exhaustiveHashed

/-- info: 'Minerva.Transition.FiniteRoutingRefutation.exhaustiveHashed_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FiniteRoutingRefutation.exhaustiveHashed_eq

/-- info: 'Minerva.Transition.FiniteRoutingRefutation.exhaustive_checked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FiniteRoutingRefutation.exhaustive_checked

/-- info: 'Minerva.Transition.FiniteRoutingRefutation.exhaustive_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FiniteRoutingRefutation.exhaustive_complete

/-- info: 'Minerva.Transition.FiniteRoutingRefutation.exists_check_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FiniteRoutingRefutation.exists_check_iff

/-- info: 'Minerva.Transition.FiniteRoutingRefutation.Controls.binaryRoutes_distinct_unions' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FiniteRoutingRefutation.Controls.binaryRoutes_distinct_unions

/-- info: 'Minerva.Transition.FiniteRoutingRefutation.Controls.root_leaf_all_binary_vectors' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FiniteRoutingRefutation.Controls.root_leaf_all_binary_vectors

/-- info: 'Minerva.Transition.FiniteRoutingRefutation.Controls.root_leaf_twenty_binary_sources' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FiniteRoutingRefutation.Controls.root_leaf_twenty_binary_sources

/-- info: 'Minerva.Transition.FiniteRoutingRefutation.Controls.varying_blocker_accepted' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FiniteRoutingRefutation.Controls.varying_blocker_accepted

/-- info: 'Minerva.Transition.FiniteRoutingRefutation.Controls.no_uniform_blocker' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FiniteRoutingRefutation.Controls.no_uniform_blocker

/-- info: 'Minerva.Transition.FiniteRoutingRefutation.Controls.omitted_choice_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FiniteRoutingRefutation.Controls.omitted_choice_rejected

/-- info: 'Minerva.Transition.FiniteRoutingRefutation.Controls.pooled_choices_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FiniteRoutingRefutation.Controls.pooled_choices_rejected

/-- info: 'Minerva.Transition.FiniteRoutingRefutation.Controls.repeated_source_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FiniteRoutingRefutation.Controls.repeated_source_rejected

/-- info: 'Minerva.Transition.FiniteRoutingRefutation.Controls.no_replies_empty_product' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FiniteRoutingRefutation.Controls.no_replies_empty_product

/-- info: 'Minerva.Transition.FiniteRoutingRefutation.Controls.no_replies_required_source' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FiniteRoutingRefutation.Controls.no_replies_required_source

/-- info: 'Minerva.Transition.FiniteRoutingRefutation.Controls.empty_blocker' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FiniteRoutingRefutation.Controls.empty_blocker

/-- info: 'Minerva.Transition.FiniteRoutingRefutation.Controls.binaryRoute_recovers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FiniteRoutingRefutation.Controls.binaryRoute_recovers

/-- info: 'Minerva.Transition.FiniteRoutingRefutation.Controls.binaryRoute_selected_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FiniteRoutingRefutation.Controls.binaryRoute_selected_iff

/-- info: 'Minerva.Transition.FiniteRoutingRefutation.Prefix.extend_other' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FiniteRoutingRefutation.Prefix.extend_other

/-- info: 'Minerva.Transition.FiniteRoutingRefutation.Prefix.extend_self' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FiniteRoutingRefutation.Prefix.extend_self

/-- info: 'Minerva.Transition.FiniteRoutingRefutation.checkFrom_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FiniteRoutingRefutation.checkFrom_sound

/-- info: 'Minerva.Transition.FiniteRoutingRefutation.checkLeaf_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FiniteRoutingRefutation.checkLeaf_iff

/-- info: 'Minerva.Transition.FiniteRoutingRefutation.checkSplit_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FiniteRoutingRefutation.checkSplit_iff

/-- info: 'Minerva.Transition.FiniteRoutingRefutation.completes_completeUsing' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FiniteRoutingRefutation.completes_completeUsing

/-- info: 'Minerva.Transition.FiniteRoutingRefutation.completes_empty' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FiniteRoutingRefutation.completes_empty

/-- info: 'Minerva.Transition.FiniteRoutingRefutation.completes_extend_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FiniteRoutingRefutation.completes_extend_iff

/-- info: 'Minerva.Transition.FiniteRoutingRefutation.findLeaf_none_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FiniteRoutingRefutation.findLeaf_none_iff

/-- info: 'Minerva.Transition.FiniteRoutingRefutation.findLeaf_sound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FiniteRoutingRefutation.findLeaf_sound

/-- info: 'Minerva.Transition.FiniteRoutingRefutation.forcedTargets_selected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FiniteRoutingRefutation.forcedTargets_selected
