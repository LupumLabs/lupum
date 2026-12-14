import Minerva.Transition.NormalizedSignedGame

set_option autoImplicit false

/-! # A shared successor at unequal reply charges

The first reply routes the pending negative to a terminal test. Its target
maxima are one and two, with two fees at the first target. Two other replies share a single successor with only the positive sign and different
charges. A fourth reply has empty budget support and occurs twice. A ranked
client takes that reply as well. The packet value is three. Cap four admits
offset one and excludes legal offset two, where the root command itself is
still affordable.
-/

namespace Minerva.Transition.NormalizedSignedGameExamples

open TypedExitTesting (Interface Client)
open PairedRowSpend (Pricing)
open PairedRowBudget (Action Goal Rule Table RejectingTerminal Target)
open NormalizedRowPeaks (Profile Ray SignedProfile reply reply_values replyAmounts_eq_list_max
  replyAmounts_eq_none_iff reply_profile_empty_iff)
open NormalizedSignedGame (Graph)
open WeightedFiniteDerivation (Value Packet produce produce_checked)

private abbrev RootReply := Fin 4

private abbrev Reply : Bool → Type
  | false => RootReply
  | true => Empty

private abbrev Outcome (v : Bool) := (Σ _ : Reply v, Fin 3) ⊕ Bool

private def rows : (v : Bool) → Fin 3 → List (Outcome v × Nat)
  | false, s =>
    if s = 0 then [(.inl ⟨0, 0⟩, 0), (.inl ⟨1, 0⟩, 0), (.inl ⟨2, 0⟩, 0), (.inl ⟨3, 0⟩, 0)]
    else if s = 1 then [(.inl ⟨0, 1⟩, 0)]
    else [(.inl ⟨0, 2⟩, 1), (.inl ⟨0, 2⟩, 0), (.inl ⟨0, 1⟩, 2),
      (.inl ⟨1, 2⟩, 0), (.inl ⟨2, 2⟩, 2)]
  | true, s => [(.inr (decide (s = 0)), if s = 2 then 2 else 0)]

private abbrev interface : Interface where
  View := Bool
  State _ := Fin 3
  Command _ := Unit
  Response {v} _ := Reply v
  next _ := true
  Terminal := Bool
  row {v} s _ o := ∃ k, (o, k) ∈ rows v s
  total {v} s _ := by
    cases v with
    | false =>
      by_cases h0 : s = 0
      · exact ⟨.inl ⟨0, 0⟩, 0, by simp [rows, h0]⟩
      by_cases h1 : s = 1
      · exact ⟨.inl ⟨0, 1⟩, 0, by simp [rows, h1]⟩
      · exact ⟨.inl ⟨0, 2⟩, 1, by simp [rows, h0, h1]⟩
    | true => exact ⟨.inr (decide (s = 0)), if s = 2 then 2 else 0, List.Mem.head _⟩

private def pricing : Pricing interface where
  priced {v} s _ o k := (o, k) ∈ rows v s
  project _ _ _ := Iff.rfl

private def table : Table pricing where
  views := [false, true]
  states _ := List.finRange 3
  commands _ := [()]
  responses {v} _ := match v with
    | false => List.finRange 4 ++ [3, 0]
    | true => []
  allViews v := by cases v <;> simp
  allStates s := List.mem_finRange s
  allCommands a := by cases a; exact List.Mem.head _
  allResponses := by
    intro v _ r
    cases v with
    | false => exact List.mem_append_left _ (List.mem_finRange r)
    | true => exact r.elim
  rows {v} s _ := rows v s
  exactRow _ _ _ _ := Iff.rfl

local instance (v : interface.View) : DecidableEq (interface.State v) :=
  inferInstanceAs (DecidableEq (Fin 3))
local instance (v : interface.View) : Hashable (interface.State v) :=
  inferInstanceAs (Hashable (Fin 3))
local instance {v : interface.View} (a : interface.Command v) :
    DecidableEq (interface.Response (view := v) a) := by
  cases v with
  | false => exact inferInstanceAs (DecidableEq RootReply)
  | true => exact fun r _ => r.elim
local instance {v : interface.View} (a : interface.Command v) :
    Hashable (interface.Response (view := v) a) := by
  cases v with
  | false => exact inferInstanceAs (Hashable RootReply)
  | true => exact ⟨fun r => r.elim⟩

private abbrev Key : Bool → Type
  | false => Unit
  | true => Option Bool

private def childKey (r : RootReply) : Key true :=
  if r = 3 then none else some (decide (r = 0))

private def singleton : Profile (Fin 3) :=
  .supported (fun s => if s = 2 then some 0 else none) ⟨2, by simp⟩

private def firstReplyProfile : Profile (Fin 3) :=
  .supported (fun s => if s = 2 then some 0 else if s = 1 then some 1 else none) ⟨2, by simp⟩

private def profile {v : Bool} : Key v → SignedProfile interface v :=
  match v with
  | false => fun _ => ⟨{0}, {1}, singleton⟩
  | true => fun pending =>
    ⟨{0}, if pending = some true then {1} else ∅, match pending with
      | none => .empty
      | some false => singleton
      | some true => firstReplyProfile⟩

private theorem legal {v : Bool} (q : Key v) : 0 + (profile q).height table ≤ 4 := by
  cases v with
  | false => cases q; decide
  | true =>
    cases q with
    | none => decide
    | some pending => cases pending <;> decide

private abbrev root : Goal interface 4 false := (profile (v := false) ()).goal table 0 (legal ())
private abbrev rootCommand : interface.Command false := ()
private abbrev route : Target rootCommand := ⟨0, 1⟩

private theorem rootContinuation (r : RootReply) (t : Fin 3) :
    interface.row (view := false) 0 rootCommand (.inl ⟨r, t⟩) ↔ t = 0 := by
  change (∃ k, (.inl ⟨r, t⟩, k) ∈ rows false 0) ↔ t = 0
  fin_cases r <;> fin_cases t <;> simp [rows]

private theorem negativeOptions (x : Target rootCommand) :
    interface.row (view := false) 1 rootCommand (.inl x) ↔ x = route := by
  change (∃ k, (.inl x, k) ∈ rows false 1) ↔ x = route
  simp [rows]

private theorem selected (step : Action table id root rootCommand) (x : Target rootCommand) :
    x ∈ step.negative ↔ x = route := by
  obtain ⟨pick, actual, exactly⟩ := step.routing
  have pending : (1 : Fin 3) ∈ root.negative ∧ ¬ RejectingTerminal id rootCommand 1 := by
    constructor
    · exact Finset.mem_singleton_self _
    · rintro ⟨reason, ⟨fee, member⟩, _⟩
      change (.inr reason, fee) ∈ rows false 1 at member
      simp [rows] at member
  obtain ⟨chosen, hit, row⟩ := actual 1 pending
  obtain rfl := (negativeOptions chosen).1 row
  rw [exactly]
  constructor
  · rintro ⟨source, ⟨member, _⟩, found⟩
    have same : source = (1 : Fin 3) := Finset.mem_singleton.1 member
    subst source
    exact Option.some.inj (found.symm.trans hit)
  · rintro rfl
    exact ⟨1, pending, hit⟩

private def fee (r : RootReply) : Nat := if r = 0 then 1 else if r = 1 then 0 else 2

private def expectedRay (r : RootReply) : Ray (Fin 3) := match childKey r with
  | none => ⟨.empty, 0, fun _ => rfl⟩
  | some false => ⟨singleton, fee r, fun h => by cases h⟩
  | some true => ⟨firstReplyProfile, fee r, fun h => by cases h⟩

private theorem replyProfile (r : RootReply) :
    (reply (v := false) (a := rootCommand) table singleton r).profile =
      (profile (childKey r)).profile := by
  have exactRay : reply (v := false) (a := rootCommand) table singleton r = expectedRay r := by
    apply Ray.values_injective
    rw [reply_values (v := false) (a := rootCommand) table singleton r,
      replyAmounts_eq_list_max (v := false) (a := rootCommand) table singleton r]
    funext t
    fin_cases r <;> fin_cases t <;> rfl
  rw [exactRay]
  cases key : childKey r with
  | none => simp [expectedRay, key, profile]
  | some pending => cases pending <;> simp [expectedRay, key, profile]

private theorem successor_exact (step : Action table id root rootCommand) (r : RootReply) :
    profile (childKey r) = SignedProfile.ofGoal table (step.child r) := by
  rw [SignedProfile.ofGoal, SignedProfile.mk.injEq]
  refine ⟨?_, ?_, (SignedProfile.child_profile step r).trans (replyProfile r) |>.symm⟩
  · ext t
    rw [Action.mem_child_positive step r t]
    change t ∈ ({0} : Finset (Fin 3)) ↔ ∃ s ∈ ({0} : Finset (Fin 3)),
      interface.row (view := false) s rootCommand (.inl ⟨r, t⟩)
    simpa only [Finset.mem_singleton, exists_eq_left] using (rootContinuation r t).symm
  · ext t
    rw [Action.mem_child_negative step r t, selected step ⟨r, t⟩]
    change t ∈ (if childKey r = some true then {1} else ∅ : Finset (Fin 3)) ↔
      (⟨r, t⟩ : Target rootCommand) = route
    fin_cases r <;> simp [childKey]

private def graph : Graph table id 4 Key where
  profile := profile
  legal := legal
  catalog q := PairedRowBudget.rules table id ((profile q).goal table 0 (legal q))
  allListed _ rule := rule.mem_rules
  successor {v} _ {_} _ r := match v with
    | false => childKey r
    | true => r.elim
  successor_exact := by
    intro v q a step r
    cases v with
    | false => cases q; cases a; exact successor_exact step r
    | true => exact r.elim

private def index : (Σ v : Bool, Key v) ≃ Fin 4 where
  toFun
    | ⟨false, _⟩ => 0
    | ⟨true, none⟩ => 1
    | ⟨true, some false⟩ => 2
    | ⟨true, some true⟩ => 3
  invFun i := match i.val with
    | 0 => ⟨false, ()⟩
    | 1 => ⟨true, none⟩
    | 2 => ⟨true, some false⟩
    | _ => ⟨true, some true⟩
  left_inv := by
    rintro ⟨v, q⟩
    cases v with
    | false => cases q; rfl
    | true => cases q with
      | none => rfl
      | some pending => cases pending <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

local instance : Fintype (Σ v : Bool, Key v) := Fintype.ofEquiv (Fin 4) index.symm

private def prepared := graph.prepare index

private def packet : Packet 4 := produce prepared.system index

private theorem checked : WeightedFiniteDerivation.check prepared.system index packet = true :=
  produce_checked prepared.system index

private def sharedPositions : Bool :=
  (prepared.system.choices ⟨false, ()⟩).any fun
    | .halt .. => false
    | .act step action =>
      let rule : prepared.system.Rule ⟨false, ()⟩ := .act step action
      let second : Fin (prepared.system.arity rule) := ⟨1, by
        change 1 < action.edges.size
        rw [action.arity_exact]
        change 1 < 6
        decide⟩
      let third : Fin (prepared.system.arity rule) := ⟨2, by
        change 2 < action.edges.size
        rw [action.arity_exact]
        change 2 < 6
        decide⟩
      decide (index (prepared.system.target rule second) = index (prepared.system.target rule third) ∧
        prepared.system.weight rule second = 0 ∧ prepared.system.weight rule third = 2) &&
      action.slots[(3 : RootReply)]? == some 3 && action.slots[(0 : RootReply)]? == some 0 &&
      (action.edges[0]?).any (fun edge => edge.tag == 0 && edge.weight == 1) &&
      (action.edges[4]?).any (fun edge => edge.tag == 3 && edge.weight == 0 &&
        index edge.control == index ⟨true, none⟩)

#guard sharedPositions
#guard WeightedFiniteDerivation.check prepared.system index packet
#guard packet.value index ⟨false, ()⟩ == (3 : Value)

private def isTest {d : Nat} : Client interface d true → Bool
  | .halt _ => false
  | .act _ _ => true

private def expectedBranches {d : Nat} : Client interface d false → Bool
  | .halt _ => false
  | .act _ branch => isTest (branch 0) && !isTest (branch 1) && !isTest (branch 2) && !isTest (branch 3)

private def replay (z : Nat) : Option Bool :=
  let key : Key false := ()
  if legal : z + (graph.profile (w := false) key).height table ≤ 4 then
    if allowed : (z : Value) + packet.value index ⟨false, key⟩ ≤ (4 : Value) then
      some (expectedBranches (graph.clientOfCheck (v := false) prepared checked key z legal allowed).2.val)
    else none
  else none

#guard replay 1 == some true
#guard replay 2 == none
#guard 2 + (profile (v := false) ()).height table ≤ 4
#guard PairedRowBudget.affordable table
  ((profile (v := false) ()).goal (b := 4) table 2 (by decide)).peaks rootCommand

-- Two tags attain peaks in a view with 4096 states. Tag zero has two fees
-- for one target and occurs twice in the declaration. Its peak is one.
private abbrev WideReply := Fin 1024
private abbrev WideState := Fin 4096
private abbrev WideOutcome := (Σ _ : WideReply, WideState) ⊕ Unit

private def wideRows : List (WideOutcome × Nat) :=
  [(.inr (), 2), (.inl ⟨0, 0⟩, 0), (.inl ⟨0, 0⟩, 1), (.inl ⟨1023, 0⟩, 2)]

private abbrev wideInterface : Interface where
  View := Unit
  State _ := WideState
  Command _ := Unit
  Response _ := WideReply
  next _ := ()
  Terminal := Unit
  row _ _ o := ∃ k, (o, k) ∈ wideRows
  total _ _ := ⟨.inr (), 2, List.Mem.head _⟩

private def widePricing : Pricing wideInterface where
  priced _ _ o k := (o, k) ∈ wideRows
  project _ _ _ := Iff.rfl

-- Keep proof elaboration from expanding the large state enumeration.
@[irreducible] private def wideStates : List WideState := List.finRange 4096

private theorem allWideStates (s : WideState) : s ∈ wideStates := by
  unfold wideStates
  exact List.mem_finRange s

@[irreducible] private def wideTable : Table widePricing where
  views := [()]
  states _ := wideStates
  commands _ := [()]
  responses _ := List.finRange 1024 ++ [0]
  allViews v := by cases v; exact List.Mem.head _
  allStates s := allWideStates s
  allCommands a := by cases a; exact List.Mem.head _
  allResponses r := List.mem_append_left _ (List.mem_finRange r)
  rows _ _ := wideRows
  exactRow _ _ _ _ := Iff.rfl

private def wideSupport : Bool → Profile WideState
  | false => .empty
  | true => .supported (fun s => if s = 0 then some 0 else none) ⟨0, by simp⟩

private def wideProfile (supported : Bool) : SignedProfile wideInterface () :=
  ⟨∅, ∅, wideSupport supported⟩

private def wideSuccessor (supported : Bool) (r : WideReply) : Bool :=
  supported && (decide (r = 0) || decide (r = 1023))

private theorem wideRowTarget {r r' : WideReply} {t : WideState} {k l : Nat}
    (same : ((.inl ⟨r, t⟩ : WideOutcome), k) = ((.inl ⟨r', 0⟩ : WideOutcome), l)) :
    r = r' ∧ t = 0 := by
  have equal := Sum.inl.inj (Prod.mk.inj same).1
  exact ⟨congrArg Sigma.fst equal, congrArg (fun x : Σ _ : WideReply, WideState => x.2) equal⟩

private theorem wideArrival (supported : Bool) (r : WideReply) (t : WideState) :
    (∃ (s : WideState) (d inc : Nat), (wideSupport supported).delta s = some d ∧
      widePricing.priced (v := ()) s () (.inl ⟨r, t⟩) inc) ↔
        wideSuccessor supported r = true ∧ t = 0 := by
  cases supported with
  | false =>
    constructor
    · rintro ⟨_, _, _, absent, _⟩
      cases absent
    · rintro ⟨impossible, _⟩
      cases impossible
  | true =>
    change _ ↔ (decide (r = 0) || decide (r = 1023)) = true ∧ t = 0
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    constructor
    · rintro ⟨_, _, inc, _, paid⟩
      change ((.inl ⟨r, t⟩ : WideOutcome), inc) ∈ wideRows at paid
      rcases List.mem_cons.1 paid with terminal | remaining
      · have wrong := congrArg Prod.fst terminal
        cases wrong
      · rcases List.mem_cons.1 remaining with cheap | rest
        · obtain ⟨hr, ht⟩ := wideRowTarget cheap
          exact ⟨Or.inl hr, ht⟩
        · rcases List.mem_cons.1 rest with fee | last
          · obtain ⟨hr, ht⟩ := wideRowTarget fee
            exact ⟨Or.inl hr, ht⟩
          · obtain ⟨hr, ht⟩ := wideRowTarget (List.mem_singleton.1 last)
            exact ⟨Or.inr hr, ht⟩
    · rintro ⟨rfl | rfl, rfl⟩
      · exact ⟨0, 0, 0, rfl, List.Mem.tail _ (List.Mem.head _)⟩
      · exact ⟨0, 0, 2, rfl,
          List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩

private theorem wideNonempty (profile : Profile WideState) (nonempty : profile ≠ .empty)
    (only : ∀ t, t ≠ 0 → profile.delta t = none) : profile = wideSupport true := by
  cases profile with
  | empty => exact (nonempty rfl).elim
  | supported delta attained =>
    obtain ⟨t, zero⟩ := attained
    have atZero : t = 0 := by
      by_contra elsewhere
      have wrong := zero.symm.trans (only t elsewhere)
      cases wrong
    subst t
    have equal : delta = fun s => if s = 0 then some 0 else none := by
      funext s
      by_cases hit : s = 0
      · subst s
        simpa using zero
      · exact (only s hit).trans (if_neg hit).symm
    cases equal
    rfl

private theorem wideReplyProfile (supported : Bool) (r : WideReply) :
    (reply (v := ()) (a := ()) wideTable (wideSupport supported) r).profile =
      wideSupport (wideSuccessor supported r) := by
  have emptiness := reply_profile_empty_iff (v := ()) (a := ()) wideTable (wideSupport supported) r
  by_cases hit : wideSuccessor supported r = true
  · rw [hit]
    apply wideNonempty
    · intro absent
      exact (emptiness.1 absent 0) ((wideArrival supported r 0).2 ⟨hit, rfl⟩)
    · intro t elsewhere
      apply (Ray.values_eq_none_iff _ t).1
      rw [reply_values (v := ()) (a := ()) wideTable (wideSupport supported) r,
        replyAmounts_eq_none_iff (v := ()) (a := ()) wideTable (wideSupport supported) r t]
      exact fun arrived => elsewhere ((wideArrival supported r t).1 arrived).2
  · rw [Bool.eq_false_iff.2 hit]
    apply emptiness.2
    intro t arrived
    exact hit ((wideArrival supported r t).1 arrived).1

private abbrev WideKey (_ : Unit) := Bool

private theorem wideLegal (q : Bool) : 0 + (wideProfile q).height wideTable ≤ 2 := by
  let ray : Ray WideState := ⟨wideSupport q, 0, fun _ => rfl⟩
  apply (Ray.bounded_iff (wideTable.states ()) (fun s => wideTable.allStates s) ray 2).1
  intro s k hit
  cases q <;> by_cases origin : s = 0 <;>
    simp_all [ray, Ray.values, Profile.shift, Profile.delta, wideSupport]
  omega

private theorem wideProfile_eq {left right : SignedProfile wideInterface ()}
    (positive : left.positive = right.positive) (negative : left.negative = right.negative)
    (budget : left.profile = right.profile) : left = right := by
  cases left
  cases right
  cases positive
  cases negative
  cases budget
  rfl

private def wideGraph : Graph wideTable (fun _ => true) 2 WideKey where
  profile := wideProfile
  legal := wideLegal
  catalog q := PairedRowBudget.rules wideTable (fun _ => true)
    ((wideProfile q).goal wideTable 0 (wideLegal q))
  allListed _ rule := rule.mem_rules
  successor {_} q {_} _ r := wideSuccessor q r
  successor_exact := by
    intro w q a step r
    cases w
    cases a
    have none : step.negative = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.2
      intro x present
      obtain ⟨_, _, exactly⟩ := step.routing
      obtain ⟨s, ⟨mem, _⟩, _⟩ := (exactly x).1 present
      exact Finset.notMem_empty s mem
    have positive : (step.child r).positive = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.2
      intro t present
      obtain ⟨s, sign, _⟩ := (Action.mem_child_positive step r t).1 present
      exact Finset.notMem_empty s sign
    have negative : (step.child r).negative = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.2
      intro t present
      have tagged := (Action.mem_child_negative step r t).1 present
      rw [none] at tagged
      exact Finset.notMem_empty _ tagged
    have same := SignedProfile.child_profile (T := wideTable) (q := wideProfile q) (z := 0) step r
    exact wideProfile_eq positive.symm negative.symm ((wideReplyProfile q r).symm.trans same.symm)

private def wideIndex : (Σ w : Unit, WideKey w) ≃ Fin 2 where
  toFun q := if q.2 then 1 else 0
  invFun i := ⟨(), i.val == 1⟩
  left_inv := by rintro ⟨⟨⟩, q⟩; cases q <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

local instance : Fintype (Σ w : Unit, WideKey w) := Fintype.ofEquiv (Fin 2) wideIndex.symm

private def widePrepared := wideGraph.prepare wideIndex

private def widePositions : Bool :=
  (widePrepared.system.choices ⟨(), true⟩).any fun
    | .halt .. => false
    | .act _ action =>
      action.edges.size == 1025 && action.cost == 2 &&
        action.slots[(0 : WideReply)]? == some 0 && action.slots[(1023 : WideReply)]? == some 1023 &&
        (action.edges.toList.zip (List.finRange 1024 ++ [0])).all fun (edge, r) =>
          edge.tag == r && edge.target == wideSuccessor true r &&
            edge.weight == (if r = 0 then 1 else if r = 1023 then 2 else 0)

private def widePacket : Packet 2 := produce widePrepared.system wideIndex

#guard widePositions
#guard WeightedFiniteDerivation.check widePrepared.system wideIndex widePacket
#guard (2 : Value) + widePacket.value wideIndex ⟨(), false⟩ ≤ (2 : Value)

end Minerva.Transition.NormalizedSignedGameExamples
