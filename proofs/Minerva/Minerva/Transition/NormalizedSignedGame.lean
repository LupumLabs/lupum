import Minerva.Transition.NormalizedSignedRules
import Minerva.Transition.WeightedFiniteDerivation

set_option autoImplicit false

/-! # Weighted search on a supplied signed profile graph

Each control has a view-indexed key and a signed profile. Its literal choices
are the actual rules at offset zero. A supplied successor gives a checked
key at the delivered view for each action and reply. Premise positions are
positions in the declared reply list, so two positions can target one key.

Each control supplies its complete catalog of actual rules at offset zero.
Preparation retains the order of those rules and materializes their costs and
reply edges. A checked packet selects a finite typed client at any legal
starting offset.
-/

namespace Minerva.Transition.NormalizedSignedGame

open TypedExitTesting (Interface Client)
open PairedRowSpend (Pricing)
open PairedRowBudget (Action Goal Rule Table haltAllowed halt_sound rules_act_complete
  rules_halt_complete preparePeaks prepareReplyMinimums prepareReplyMinimums_eq)
open NormalizedRowPeaks (Profile Ray SignedProfile ofPeaks requirement requirement_empty reply
  reply_profile_empty_iff ofPeaks_preparePeaks ofPeaks_history_iff normalize_offset)
open WeightedFiniteDerivation (System Tree)

universe i u j k
variable {I : Interface.{i}} {p : Pricing I} {T : Table p} {conv : I.Terminal → Bool}
  {b : Nat} {v : I.View} {Key : I.View → Type u}
  [stateEq : ∀ w, DecidableEq (I.State w)] [stateHash : ∀ w, Hashable (I.State w)]
  [responseEq : ∀ {w} (a : I.Command w), DecidableEq (I.Response a)]
  [responseHash : ∀ {w} (a : I.Command w), Hashable (I.Response a)]

/-- View-indexed keys supply the closed graph. Every legal zero-offset rule can
use its declared replies, even when a reply's budget support is empty. -/
structure Graph (T : Table p) (conv : I.Terminal → Bool) (b : Nat) (Key : I.View → Type u) where
  profile : {w : I.View} → Key w → SignedProfile I w
  legal : ∀ {w} (q : Key w), 0 + (profile q).height T ≤ b
  catalog : ∀ {w} (q : Key w), List (Rule T conv ((profile q).goal T 0 (legal q)))
  allListed : ∀ {w} (q : Key w) (rule : Rule T conv ((profile q).goal T 0 (legal q))),
    rule ∈ catalog q
  successor : ∀ {w} (q : Key w) {a : I.Command w},
    Action T conv ((profile q).goal T 0 (legal q)) a → (r : I.Response a) → Key (I.next r)
  successor_exact : ∀ {w} (q : Key w) {a : I.Command w}
    (step : Action T conv ((profile q).goal T 0 (legal q)) a) (r : I.Response a),
    profile (successor q step r) = SignedProfile.ofGoal T (step.child r)

variable (G : Graph T conv b Key)

abbrev Graph.zeroGoal (q : Key v) : Goal I b v := (G.profile q).goal T 0 (G.legal q)

abbrev Graph.Control (_ : Graph T conv b Key) := Σ w : I.View, Key w

/-- A premise retains its actual reply and the successor at that reply's view. -/
structure PreparedEdge (q : Key v) {a : I.Command v}
    (step : Action T conv (G.zeroGoal q) a) where
  tag : I.Response a
  target : Key (I.next tag)
  control : G.Control
  weight : Nat
  control_exact : control = ⟨I.next tag, target⟩
  target_exact : target = G.successor q step tag
  weight_exact : weight = (reply T (G.profile q).profile tag).offset

/-- A materialized action keeps every declared reply position in order and
indexes the first occurrence of each tag. -/
structure PreparedAction (q : Key v) {a : I.Command v}
    (step : Action T conv (G.zeroGoal q) a) where
  cost : Nat
  cost_exact : cost = requirement T (G.profile q).profile a
  edges : Array (PreparedEdge G q step)
  slots : Std.HashMap (I.Response a) Nat
  slots_exact : ∀ r, slots[r]? = some ((T.responses a).idxOf r)
  arity_exact : edges.size = (T.responses a).length
  order_exact : ∀ i : Fin edges.size, (edges[i]).tag = (T.responses a).get (Fin.cast arity_exact i)

inductive PreparedRule (q : G.Control) where
  | halt (pass : Bool) (permitted : haltAllowed (G.zeroGoal q.2) pass = true)
      (cost : Nat) (cost_exact : cost = (G.profile q.2).height T)
  | act {a : I.Command q.1} (step : Action T conv (G.zeroGoal q.2) a)
      (prepared : PreparedAction G q.2 step)

private theorem zeroGoal_ray (q : Key v) : ofPeaks T (G.zeroGoal q).peaks =
    (⟨(G.profile q).profile, 0, fun _ => rfl⟩ : Ray _) := by
  apply Ray.values_injective
  funext s
  apply Option.ext
  intro k
  rw [← ofPeaks_history_iff T, SignedProfile.goal_history]
  simp [Ray.values, Profile.shift]

private theorem preparePeakOffset (q : Key v) {a : I.Command v}
    (step : Action T conv (G.zeroGoal q) a) (r : I.Response a) :
    prepareReplyMinimums T (G.zeroGoal q).peaks a r = (reply T (G.profile q).profile r).offset := by
  rw [prepareReplyMinimums_eq T (G.zeroGoal q).peaks a step.pay r]
  have offset := normalize_offset (T.states (I.next r)) (fun t =>
    (preparePeaks T (G.zeroGoal q).peaks a step.pay r t).map Fin.val)
  change (ofPeaks T (preparePeaks T (G.zeroGoal q).peaks a step.pay r)).offset = _ at offset
  rw [← offset, ofPeaks_preparePeaks, zeroGoal_ray G q]
  have translate_zero (ray : Ray (I.State (I.next r))) : ray.translate 0 = ray := by
    apply Ray.values_injective
    funext t
    simp [Ray.translate_values]
  exact congrArg Ray.offset (translate_zero _)

-- Inserting from the end makes an earlier occurrence overwrite every later one.
private def firstSlotsFrom {R : Type i} [DecidableEq R] [Hashable R]
    (tags : List R) (start : Nat) : Std.HashMap R Nat :=
  (tags.zipIdx start).foldr (fun (tag, pos) index => index.insert tag pos) ∅

private theorem lookup_firstSlotsFrom {R : Type i} [DecidableEq R] [Hashable R]
    (tags : List R) (start : Nat) (r : R) : (firstSlotsFrom tags start)[r]? =
      if r ∈ tags then some (start + tags.idxOf r) else none := by
  induction tags generalizing start with
  | nil => simp [firstSlotsFrom]
  | cons head tail ih =>
    change ((firstSlotsFrom tail (start + 1)).insert head start)[r]? = _
    rw [Std.HashMap.getElem?_insert, ih]
    by_cases equal : head = r
    · subst r
      simp
    · by_cases later : r ∈ tail
      · simp [equal, Ne.symm equal, later]
        omega
      · simp [equal, Ne.symm equal, later]

private def prepareAction (q : Key v) {a : I.Command v}
    (step : Action T conv (G.zeroGoal q) a) : PreparedAction G q step := by
  let minimums := prepareReplyMinimums T (G.zeroGoal q).peaks a
  let tags := T.responses a
  let edge (r : I.Response a) : PreparedEdge G q step :=
    let target := G.successor q step r
    ⟨r, target, ⟨I.next r, target⟩, minimums r, rfl, rfl, preparePeakOffset G q step r⟩
  let edges := tags.toArray.map edge
  have size : edges.size = tags.length := by simp [edges]
  refine ⟨requirement T (G.profile q).profile a, rfl, edges, firstSlotsFrom tags 0, ?_, size, ?_⟩
  · intro r
    rw [lookup_firstSlotsFrom, if_pos (T.allResponses r), Nat.zero_add]
  · intro i
    simp [edges, edge, tags, List.get_eq_getElem]

private def prepareRule (q : G.Control) : Rule T conv (G.zeroGoal q.2) → PreparedRule G q
  | .halt pass permitted => .halt pass permitted ((G.profile q.2).height T) rfl
  | .act _ step => .act step (prepareAction G q.2 step)

/-- A finite vector stores the prepared rule list of each indexed control. -/
structure PreparedCatalog {n : Nat} (index : G.Control ≃ Fin n) where
  rows : Vector (Σ q : G.Control, List (PreparedRule G q)) n
  catalog_exact : ∀ q, rows[index q] = ⟨q, (G.catalog q.2).map (prepareRule G q)⟩

/-- Prepare each listed rule once. Subsequent rounds and packet checks can share the result. -/
def Graph.prepare {n : Nat} (index : G.Control ≃ Fin n) : PreparedCatalog G index := by
  let pack (q : G.Control) : Σ q, List (PreparedRule G q) :=
    ⟨q, (G.catalog q.2).map (prepareRule G q)⟩
  refine ⟨Vector.ofFn (fun i => pack (index.symm i)), ?_⟩
  intro q
  change (Vector.ofFn (fun i => pack (index.symm i)))[(index q).val] = pack q
  rw [Vector.getElem_ofFn]
  exact congrArg pack (index.symm_apply_apply q)

variable {n : Nat} {index : G.Control ≃ Fin n} (C : PreparedCatalog G index)

variable {G} in
private def PreparedCatalog.choices (q : G.Control) : List (PreparedRule G q) :=
  let row := C.rows[index q]
  have same : row.1 = q := congrArg Sigma.fst (C.catalog_exact q)
  same ▸ row.2

variable {G} in
private theorem PreparedCatalog.choices_exact (q : G.Control) :
    C.choices q = (G.catalog q.2).map (prepareRule G q) := by
  have castRow {row : Σ q, List (PreparedRule G q)} {rs : List (PreparedRule G q)}
      (equal : row = ⟨q, rs⟩) :
      ((show row.1 = q from congrArg Sigma.fst equal) ▸ row.2) = rs := by
    subst row
    rfl
  exact castRow (C.catalog_exact q)

variable {G} in
/-- Each weighted operation reads cached costs and positional edges. -/
def PreparedCatalog.system : System G.Control where
  Rule q := PreparedRule G q
  choices := C.choices
  arity rule := match rule with
    | .halt .. => 0
    | .act _ prepared => prepared.edges.size
  target rule := match rule with
    | .halt .. => Fin.elim0
    | .act _ prepared => fun i => (prepared.edges[i]).control
  weight rule := match rule with
    | .halt .. => Fin.elim0
    | .act _ prepared => fun i => (prepared.edges[i]).weight
  localCost rule := match rule with
    | .halt _ _ cost _ => cost
    | .act _ prepared => prepared.cost

variable {G} in
private theorem PreparedCatalog.listed (q : G.Control) (rule : Rule T conv (G.zeroGoal q.2)) :
    prepareRule G q rule ∈ C.system.choices q := by
  change _ ∈ C.choices q
  rw [C.choices_exact]
  exact List.mem_map_of_mem (G.allListed q.2 rule)

variable {G} in
private theorem PreparedEdge.profile_exact {q : Key v} {a : I.Command v}
    {step : Action T conv (G.zeroGoal q) a} (edge : PreparedEdge G q step) :
    G.profile edge.target = SignedProfile.ofGoal T (step.child edge.tag) := by
  rw [edge.target_exact]
  exact G.successor_exact q step edge.tag

private def preparedSlot {q : Key v} {a : I.Command v}
    {zero : Action T conv (G.zeroGoal q) a} (action : PreparedAction G q zero) (r : I.Response a) :
    {i : Fin action.edges.size // (action.edges[i]).tag = r} := by
  let slot := (action.slots[r]?).getD 0
  have exactSlot : slot = (T.responses a).idxOf r := by
    simp [slot, action.slots_exact r]
  have located := List.idxOf_lt_length_of_mem (T.allResponses r)
  have within : slot < action.edges.size := by
    rw [exactSlot, action.arity_exact]
    exact located
  let i : Fin action.edges.size := ⟨slot, within⟩
  have same : Fin.cast action.arity_exact i = ⟨(T.responses a).idxOf r, located⟩ := Fin.ext exactSlot
  refine ⟨i, (action.order_exact i).trans ?_⟩
  rw [same]
  exact beq_iff_eq.1 (List.findIdx_getElem (p := fun x => x == r) (w := located))

private theorem haltAllowed_at (q : Key v) (z : Nat)
    (ok : z + (G.profile q).height T ≤ b) (pass : Bool) :
    haltAllowed ((G.profile q).goal T z ok) pass = haltAllowed (G.zeroGoal q) pass := by
  cases pass <;> rfl

private theorem shifted_cost_le_iff {Q : Type j} (S : System.{j,k} Q) {q : Q} {r : S.Rule q}
    {listed : r ∈ S.choices q} {ts : (i : Fin (S.arity r)) → Tree S (S.target r i)}
    {z cap : Nat} : z + (Tree.step r listed ts).cost S ≤ cap ↔
      z + S.localCost r ≤ cap ∧ ∀ i, (z + S.weight r i) + (ts i).cost S ≤ cap := by
  constructor
  · intro h
    have cost : (Tree.step r listed ts).cost S ≤ cap - z := Nat.le_sub_of_add_le (by omega)
    obtain ⟨localBound, children⟩ := (WeightedFiniteDerivation.cost_le_iff S).1 cost
    exact ⟨by omega, fun i => by have child := children i; omega⟩
  · rintro ⟨localBound, children⟩
    have cost : (Tree.step r listed ts).cost S ≤ cap - z :=
      (WeightedFiniteDerivation.cost_le_iff S).2 ⟨by omega, fun i => by
        have child := children i
        omega⟩
    omega

omit stateEq stateHash responseEq responseHash in
private theorem goal_congr {left right : SignedProfile I v} (same : left = right) (z : Nat)
    {hl : z + left.height T ≤ b} {hr : z + right.height T ≤ b} :
    left.goal T z hl = right.goal T z hr := by
  cases same
  rfl

omit stateEq stateHash responseEq responseHash in
private theorem goal_shift_congr (root : SignedProfile I v) {x y : Nat} (same : x = y)
    {hx : x + root.height T ≤ b} {hy : y + root.height T ≤ b} :
    root.goal T x hx = root.goal T y hy := by
  cases same
  rfl

private theorem edge_legal {a : I.Command v} {root : SignedProfile I v} {z : Nat}
    {legal : z + root.height T ≤ b} (step : Action T conv (root.goal T z legal) a)
    (r : I.Response a) (q : SignedProfile I (I.next r))
    (same : q = SignedProfile.ofGoal T (step.child r)) :
    (z + (reply T root.profile r).offset) + q.height T ≤ b := by
  rw [same]
  exact SignedProfile.child_legal step r

private theorem edge_goal {a : I.Command v} {root : SignedProfile I v} {z : Nat}
    {legal : z + root.height T ≤ b} (step : Action T conv (root.goal T z legal) a)
    (r : I.Response a) (q : SignedProfile I (I.next r))
    (same : q = SignedProfile.ofGoal T (step.child r)) :
    q.goal T (z + (reply T root.profile r).offset) (edge_legal step r q same) = step.child r :=
  (goal_congr same _).trans (SignedProfile.child_goal step r)

private theorem tree_height_cast {Q : Type j} (S : System.{j,k} Q) {q r : Q}
    (same : q = r) (t : Tree S q) : (same ▸ t : Tree S r).height S = t.height S := by
  cases same
  rfl

private theorem tree_cost_cast {Q : Type j} (S : System.{j,k} Q) {q r : Q}
    (same : q = r) (t : Tree S q) : (same ▸ t : Tree S r).cost S = t.cost S := by
  cases same
  rfl

/-- Reconstruct a fitting typed client at any depth large enough for the tree.
The reply branch uses a declared position of its tag. -/
def Graph.clientOfTree : (h : Nat) → {q : Σ w : I.View, Key w} →
    (t : Tree C.system q) → t.height C.system ≤ h → (z : Nat) →
    (legal : z + (G.profile q.2).height T ≤ b) → z + t.cost C.system ≤ b →
    {c : Client I h q.1 // ((G.profile q.2).goal T z legal).Fits p conv c}
  | 0, _, .step _ _ _, height, _, _, _ => by
    change _ + 1 ≤ 0 at height
    omega
  | h + 1, q, .step rule listed children, height, z, legal, cost => by
    cases rule with
    | halt pass permitted _ _ =>
      exact ⟨.halt pass, halt_sound p conv _ ((haltAllowed_at G q.2 z legal pass).trans permitted)⟩
    | @act a zero prepared =>
      obtain ⟨localBound, childBound⟩ := (shifted_cost_le_iff C.system).1 cost
      have pay : z + requirement T (G.profile q.2).profile a ≤ b := by
        change z + prepared.cost ≤ b at localBound
        simpa only [prepared.cost_exact] using localBound
      let step : Action T conv ((G.profile q.2).goal T z legal) a :=
        SignedProfile.actionAt zero pay
      let slot (i : Fin prepared.edges.size) :
          {c : Client I h (I.next (prepared.edges[i]).tag) //
            (step.child (prepared.edges[i]).tag).Fits p conv c} := by
        let edge := prepared.edges[i]
        let shift := z + edge.weight
        have same : G.profile edge.target = SignedProfile.ofGoal T (step.child edge.tag) :=
          edge.profile_exact.trans (SignedProfile.actionAt_child zero pay edge.tag).symm
        have shiftExact : shift = z + (reply T (G.profile q.2).profile edge.tag).offset :=
          congrArg (z + ·) edge.weight_exact
        have childLegal : shift + (G.profile edge.target).height T ≤ b :=
          shiftExact.symm ▸ edge_legal step edge.tag (G.profile edge.target) same
        have childGoal : (G.profile edge.target).goal T shift childLegal = step.child edge.tag :=
          (goal_shift_congr _ shiftExact).trans (edge_goal step edge.tag (G.profile edge.target) same)
        let cached : Tree C.system edge.control := children i
        let subtree : Tree C.system ⟨I.next edge.tag, edge.target⟩ := edge.control_exact ▸ cached
        have depth : subtree.height C.system ≤ h := by
          change (edge.control_exact ▸ cached : Tree C.system _).height C.system ≤ h
          rw [tree_height_cast]
          exact (WeightedFiniteDerivation.height_le_succ_iff C.system (listed := listed)).1 height i
        have budget : shift + subtree.cost C.system ≤ b := by
          change shift + (edge.control_exact ▸ cached : Tree C.system _).cost C.system ≤ b
          rw [tree_cost_cast]
          exact childBound i
        let certified := clientOfTree h subtree depth shift childLegal budget
        exact ⟨certified.val, childGoal ▸ certified.property⟩
      let branch (r : I.Response a) : {c : Client I h (I.next r) // (step.child r).Fits p conv c} :=
        let i := preparedSlot G prepared r
        i.property ▸ slot i.val
      exact ⟨.act a (fun r => (branch r).val), Action.sound step _ (fun r => (branch r).property)⟩

/-- A fitting client determines a finite tree using the actual zero-offset rules.
Its tree height is at most one more than the client's depth bound. -/
theorem Graph.tree_of_fits {d : Nat} (c : Client I d v) (q : Key v) (z : Nat)
    (legal : z + (G.profile q).height T ≤ b)
    (fits : ((G.profile q).goal T z legal).Fits p conv c) :
    ∃ t : Tree C.system ⟨v, q⟩, z + t.cost C.system ≤ b ∧ t.height C.system ≤ d + 1 := by
  induction c generalizing z with
  | halt pass =>
    obtain ⟨permitted, _⟩ := rules_halt_complete (T := T) fits
    have atZero := (haltAllowed_at G q z legal pass).symm.trans permitted
    let rule := prepareRule G ⟨_, q⟩ (.halt pass atZero)
    have listed : rule ∈ C.system.choices ⟨_, q⟩ := C.listed _ _
    let children (i : Fin (C.system.arity rule)) : Tree C.system (C.system.target rule i) :=
      Fin.elim0 i
    refine ⟨.step rule listed children, (shifted_cost_le_iff C.system).2 ⟨legal, fun i => Fin.elim0 i⟩, ?_⟩
    exact (WeightedFiniteDerivation.height_le_succ_iff C.system).2 (fun i => Fin.elim0 i)
  | @act d w a branch ih =>
    obtain ⟨step, _, fitsChild⟩ := rules_act_complete (T := T) fits
    have pay : z + requirement T (G.profile q).profile a ≤ b :=
      ((G.profile q).affordable_iff T z legal a).1 step.pay
    have payZero : 0 + requirement T (G.profile q).profile a ≤ b := by omega
    let zero : Action T conv (G.zeroGoal q) a := SignedProfile.actionAt step payZero
    let prepared := prepareAction G q zero
    let rule : PreparedRule G ⟨w, q⟩ := .act zero prepared
    have listed : rule ∈ C.system.choices ⟨w, q⟩ := C.listed ⟨w, q⟩ (.act a zero)
    have each (i : Fin (C.system.arity rule)) :
        ∃ t : Tree C.system (C.system.target rule i),
          (z + C.system.weight rule i) + t.cost C.system ≤ b ∧ t.height C.system ≤ d + 1 := by
      let edge := prepared.edges[i]
      have same : G.profile edge.target = SignedProfile.ofGoal T (step.child edge.tag) :=
        edge.profile_exact.trans (SignedProfile.actionAt_child step payZero edge.tag)
      change ∃ t : Tree C.system edge.control,
        (z + edge.weight) + t.cost C.system ≤ b ∧ t.height C.system ≤ d + 1
      rw [edge.control_exact, edge.weight_exact]
      exact ih edge.tag edge.target _ (edge_legal step edge.tag (G.profile edge.target) same)
        ((edge_goal step edge.tag (G.profile edge.target) same).symm ▸ fitsChild edge.tag)
    choose children budget depth using each
    have localBound : z + C.system.localCost rule ≤ b := by
      change z + prepared.cost ≤ b
      simpa only [prepared.cost_exact] using pay
    exact ⟨.step rule listed children, (shifted_cost_le_iff C.system).2 ⟨localBound, budget⟩,
      (WeightedFiniteDerivation.height_le_succ_iff C.system).2 depth⟩

/-- At every legal scalar on a supplied control, a fitting typed client exists
exactly when a finite weighted tree fits the cap. -/
theorem Graph.tree_iff_fits (q : Key v) (z : Nat) (legal : z + (G.profile q).height T ≤ b) :
    (∃ t : Tree C.system ⟨v, q⟩, z + t.cost C.system ≤ b) ↔
      ∃ (d : Nat) (c : Client I d v), ((G.profile q).goal T z legal).Fits p conv c := by
  constructor
  · rintro ⟨t, ht⟩
    let client := G.clientOfTree C (t.height C.system) t le_rfl z legal ht
    exact ⟨_, client.val, client.property⟩
  · rintro ⟨d, c, fit⟩
    obtain ⟨t, ht, _⟩ := G.tree_of_fits C c q z legal fit
    exact ⟨t, ht⟩

/-- With empty support every finite proof has zero cost, including its actual reply edges. -/
theorem Graph.empty_tree_cost {q : Σ w : I.View, Key w} (t : Tree C.system q)
    (empty : (G.profile q.2).profile = .empty) : t.cost C.system = 0 := by
  induction t with
  | @step root rule listed children ih =>
    apply Nat.le_antisymm _ (Nat.zero_le _)
    apply (WeightedFiniteDerivation.cost_le_iff C.system).2
    cases rule with
    | halt pass permitted localCost costExact =>
      refine ⟨?_, fun i => Fin.elim0 i⟩
      change localCost ≤ 0
      rw [costExact]
      simp [SignedProfile.height, Profile.height, Profile.delta, empty]
    | @act a zero prepared =>
      constructor
      · change prepared.cost ≤ 0
        simp [prepared.cost_exact, empty, requirement_empty]
      · intro i
        let edge := prepared.edges[i]
        have noArrivals : (reply T (G.profile root.2).profile edge.tag).profile = .empty := by
          apply (reply_profile_empty_iff T (G.profile root.2).profile edge.tag).2
          simp [empty, Profile.delta]
        have childEmpty : (G.profile edge.target).profile = .empty := by
          rw [edge.profile_exact, SignedProfile.child_profile zero edge.tag]
          exact noArrivals
        have cachedEmpty : (G.profile edge.control.2).profile = .empty := by
          rw [edge.control_exact]
          exact childEmpty
        have childCost := ih i cachedEmpty
        have noCharge := (reply T (G.profile root.2).profile edge.tag).offset_empty noArrivals
        change edge.weight + (children i).cost C.system ≤ 0
        rw [edge.weight_exact, noCharge, childCost]

/-- The finite-tree optimum decides the exact signed obligations at a legal scalar. -/
theorem Graph.optimum_iff_fits (q : Key v) (z : Nat) (legal : z + (G.profile q).height T ≤ b) :
    (z : WeightedFiniteDerivation.Value) + WeightedFiniteDerivation.optimum C.system ⟨v, q⟩ ≤
      (b : WeightedFiniteDerivation.Value) ↔
        ∃ (d : Nat) (c : Client I d v), ((G.profile q).goal T z legal).Fits p conv c := by
  rw [← G.tree_iff_fits C q z legal]
  constructor
  · intro bound
    have finite : WeightedFiniteDerivation.optimum C.system ⟨v, q⟩ ≠ ⊤ := by
      intro top
      simp [top] at bound
    obtain ⟨t, attained⟩ := WeightedFiniteDerivation.optimum_attained C.system finite
    rw [← attained] at bound
    exact ⟨t, WithTop.coe_le_coe.1 bound⟩
  · rintro ⟨t, ht⟩
    exact (add_le_add_right (WeightedFiniteDerivation.optimum_le C.system ⟨v, q⟩ t) _).trans
      (WithTop.coe_le_coe.2 ht)

/-- Every accepted finite packet is exact for the actual signed client problem. -/
theorem Graph.checked_iff_fits
    {pkt : WeightedFiniteDerivation.Packet n} (checked : WeightedFiniteDerivation.check C.system index pkt = true)
    (q : Key v) (z : Nat) (legal : z + (G.profile q).height T ≤ b) :
    (z : WeightedFiniteDerivation.Value) + pkt.value index ⟨v, q⟩ ≤ (b : WeightedFiniteDerivation.Value) ↔
      ∃ (d : Nat) (c : Client I d v), ((G.profile q).goal T z legal).Fits p conv c := by
  rw [WeightedFiniteDerivation.checked_value C.system checked]
  exact G.optimum_iff_fits C q z legal

/-- Read a fitting typed client from an accepted packet. The selected rank
bounds its depth while recursive reply branches are constructed on demand. -/
def Graph.clientOfCheck
    {pkt : WeightedFiniteDerivation.Packet n} (checked : WeightedFiniteDerivation.check C.system index pkt = true)
    (q : Key v) (z : Nat) (legal : z + (G.profile q).height T ≤ b)
    (bound : (z : WeightedFiniteDerivation.Value) + pkt.value index ⟨v, q⟩ ≤ (b : WeightedFiniteDerivation.Value)) :
    Σ d, {c : Client I d v // ((G.profile q).goal T z legal).Fits p conv c} := by
  let certificate := WeightedFiniteDerivation.certificateOfCheck C.system checked
  have finite : pkt.value index ⟨v, q⟩ ≠ ⊤ := by
    intro top
    simp [top] at bound
  let t := certificate.witness C.system ⟨v, q⟩ finite
  have exactCost := certificate.witness_cost C.system ⟨v, q⟩ finite
  rw [← exactCost] at bound
  have cap : z + t.cost C.system ≤ b := WithTop.coe_le_coe.1 bound
  let depth := certificate.rank ⟨v, q⟩ + 1
  have height : t.height C.system ≤ depth := certificate.witness_height C.system ⟨v, q⟩ finite
  exact ⟨depth, G.clientOfTree C depth t height z legal cap⟩

/-- A checked value above the cap excludes every finite fitting client. -/
theorem Graph.checked_losing_iff
    {pkt : WeightedFiniteDerivation.Packet n} (checked : WeightedFiniteDerivation.check C.system index pkt = true)
    (q : Key v) (z : Nat) (legal : z + (G.profile q).height T ≤ b) :
    ¬ ((z : WeightedFiniteDerivation.Value) + pkt.value index ⟨v, q⟩ ≤ (b : WeightedFiniteDerivation.Value)) ↔
      ∀ d (c : Client I d v), ¬ ((G.profile q).goal T z legal).Fits p conv c := by
  rw [G.checked_iff_fits C checked q z legal]
  simp only [not_exists]

end Minerva.Transition.NormalizedSignedGame

/-- info: 'Minerva.Transition.NormalizedSignedGame.Graph.tree_of_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedSignedGame.Graph.tree_of_fits

/-- info: 'Minerva.Transition.NormalizedSignedGame.Graph.tree_iff_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedSignedGame.Graph.tree_iff_fits

/--
info: 'Minerva.Transition.NormalizedSignedGame.Graph.empty_tree_cost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedSignedGame.Graph.empty_tree_cost

/--
info: 'Minerva.Transition.NormalizedSignedGame.Graph.optimum_iff_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedSignedGame.Graph.optimum_iff_fits

/--
info: 'Minerva.Transition.NormalizedSignedGame.Graph.checked_iff_fits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedSignedGame.Graph.checked_iff_fits

/--
info: 'Minerva.Transition.NormalizedSignedGame.Graph.checked_losing_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedSignedGame.Graph.checked_losing_iff
