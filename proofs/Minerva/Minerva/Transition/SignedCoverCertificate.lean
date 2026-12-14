import Minerva.Transition.PairedRowBudgetRules

set_option autoImplicit false

/-!
# Structural certificates for signed covers

A candidate is inactive or requires a hit in each of its positive and negative
covers. For each command at an active view, the certificate names a terminal
blocker, a pending-source blocker, one blocking reply, or one negative cover
whose selected actual tag determines the blocking reply.

The checker binds the evidence to the exact priced table. All row checks range
over actual rows independently of fees. Soundness uses the real budgeted rules
and their exact, reply-indexed child goals.
-/

namespace Minerva.Transition.PairedRowBudget.SignedCoverCertificate

open Minerva.Transition.TypedExitTesting (Interface Client)
open Minerva.Transition.PairedRowSpend (Pricing)

universe i
variable {I : Interface.{i}} {p : Pricing I} {v : I.View} {b : Nat}

abbrev Cover (S : Type i) := {states : Finset S // states.Nonempty}

structure Family (S : Type i) where
  first : Cover S
  rest : List (Cover S)

def Family.covers {S : Type i} (family : Family S) : List (Cover S) :=
  family.first :: family.rest

structure Active (S : Type i) where
  positive : Family S
  negative : Family S

inductive ViewCandidate (S : Type i) where
  | inactive
  | active (covers : Active S)

abbrev Candidate (I : Interface.{i}) := (w : I.View) → ViewCandidate (I.State w)

def Hit {S : Type i} (states : Finset S) (cover : Cover S) : Prop :=
  ∃ s ∈ cover.val, s ∈ states

def Active.Contains {S : Type i} (covers : Active S) (positive negative : Finset S) : Prop :=
  (∀ A ∈ covers.positive.covers, Hit positive A) ∧
  (∀ D ∈ covers.negative.covers, Hit negative D)

def Covered (C : Candidate I) (g : Goal I b v) : Prop :=
  match C v with
  | .inactive => False
  | .active covers => covers.Contains g.positive g.negative

/-- Additional signed requirements and arbitrary legal peaks preserve membership. -/
theorem covered_mono {C : Candidate I} {g h : Goal I b v}
    (covered : Covered C g) (positive : g.positive ⊆ h.positive)
    (negative : g.negative ⊆ h.negative) : Covered C h := by
  cases found : C v with
  | inactive => simp [Covered, found] at covered
  | active covers =>
    simp only [Covered, found] at covered ⊢
    refine ⟨?_, ?_⟩
    · intro A listed
      obtain ⟨s, hs, hg⟩ := covered.1 A listed
      exact ⟨s, hs, positive hg⟩
    · intro D listed
      obtain ⟨s, hs, hg⟩ := covered.2 D listed
      exact ⟨s, hs, negative hg⟩

private theorem row_iff_listed (T : Table p) (s : I.State v) (a : I.Command v)
    (o : Outcome a) : I.row s a o ↔ ∃ fee, (o, fee) ∈ T.rows s a := by
  exact (p.project s a o).trans (exists_congr fun fee => (T.exactRow s a o fee).symm)

private def rejecting (T : Table p) (conv : I.Terminal → Bool) (a : I.Command v)
    (s : I.State v) : Bool :=
  (T.rows s a).any fun row =>
    match row.1 with
    | .inl _ => false
    | .inr reason => !conv reason

private theorem rejecting_iff (T : Table p) (conv : I.Terminal → Bool) (a : I.Command v)
    (s : I.State v) : rejecting T conv a s = true ↔ RejectingTerminal conv a s := by
  simp only [rejecting, List.any_eq_true]
  constructor
  · rintro ⟨⟨o, fee⟩, listed, bad⟩
    cases o with
    | inl _ => contradiction
    | inr reason =>
      exact ⟨reason, (row_iff_listed T s a _).2 ⟨fee, listed⟩, fun good => by
        change conv reason = true at good
        simp [good] at bad⟩
  · rintro ⟨reason, row, bad⟩
    obtain ⟨fee, listed⟩ := (row_iff_listed T s a _).1 row
    change conv reason ≠ true at bad
    exact ⟨(.inr reason, fee), listed, by cases verdict : conv reason <;> simp_all⟩

private theorem noRejecting_iff (T : Table p) (conv : I.Terminal → Bool) (a : I.Command v)
    (s : I.State v) : (!rejecting T conv a s) = true ↔ ¬ RejectingTerminal conv a s := by
  rw [← rejecting_iff T conv a s]
  cases rejecting T conv a s <;> decide

/-- Every continuing row participates, including rows with unaffordable fees. -/
private def allTags (T : Table p) (a : I.Command v) (s : I.State v)
    (test : Target a → Bool) : Bool :=
  (T.rows s a).all fun row =>
    match row.1 with
    | .inl x => test x
    | .inr _ => true

private theorem allTags_iff (T : Table p) (a : I.Command v) (s : I.State v)
    (test : Target a → Bool) :
    allTags T a s test = true ↔ ∀ x, I.row s a (.inl x) → test x = true := by
  simp only [allTags, List.all_eq_true]
  constructor
  · intro checks x row
    obtain ⟨fee, listed⟩ := (row_iff_listed T s a _).1 row
    exact checks (.inl x, fee) listed
  · rintro checks ⟨o, fee⟩ listed
    cases o with
    | inl x => exact checks x ((row_iff_listed T s a _).2 ⟨fee, listed⟩)
    | inr _ => rfl

private def Cover.checkAll {S : Type i} (A : Cover S) (test : S → Bool) : Bool :=
  @decide (∀ s ∈ A.val.val, test s = true)
    (Multiset.decidableForallMultiset (m := A.val.val) (p := fun s => test s = true))

private theorem Cover.checkAll_iff {S : Type i} (A : Cover S) (test : S → Bool) :
    A.checkAll test = true ↔ ∀ s ∈ A.val, test s = true := by
  simp only [Cover.checkAll, decide_eq_true_eq, Finset.mem_def]

private def checkHit {S : Type i} [DecidableEq S] (states : Finset S) (A : Cover S) : Bool :=
  decide ((A.val ∩ states).Nonempty)

private theorem checkHit_iff {S : Type i} [DecidableEq S] (states : Finset S) (A : Cover S) :
    checkHit states A = true ↔ Hit states A := by
  simp [checkHit, Hit, Finset.Nonempty]

def checkCovered [DecidableEq (I.State v)] (C : Candidate I) (g : Goal I b v) : Bool :=
  match C v with
  | .inactive => false
  | .active covers =>
    covers.positive.covers.all (checkHit g.positive) &&
    covers.negative.covers.all (checkHit g.negative)

theorem checkCovered_iff [DecidableEq (I.State v)] (C : Candidate I) (g : Goal I b v) :
    checkCovered C g = true ↔ Covered C g := by
  cases found : C v with
  | inactive => simp [checkCovered, Covered, found]
  | active covers =>
    simp only [checkCovered, Covered, found, Active.Contains, Bool.and_eq_true_iff,
      List.all_eq_true, checkHit_iff]

/-- A uniform certificate retains the actual declared reply. A routed
certificate selects a parent negative cover. Its tags are regenerated. -/
inductive CommandEvidence (a : I.Command v) : Type i where
  | terminal (positiveCover : Nat)
  | dead (negativeCover : Nat)
  | uniform (reply : I.Response a)
  | routed (negativeCover : Nat)

abbrev Evidence (I : Interface.{i}) :=
  (w : I.View) → (a : I.Command w) → Option (CommandEvidence a)

variable [stateEq : ∀ w, DecidableEq (I.State w)]
  [responseEq : ∀ {w} (a : I.Command w), DecidableEq (I.Response a)]

private def outcomeHits {a : I.Command v} (r : I.Response a)
    (D : Cover (I.State (I.next r))) (o : Outcome a) : Bool :=
  (reachedState r o).any (fun t => decide (t ∈ D.val))

private theorem outcomeHits_iff {a : I.Command v} (r : I.Response a)
    (D : Cover (I.State (I.next r))) (o : Outcome a) :
    outcomeHits r D o = true ↔ ∃ t ∈ D.val, o = .inl ⟨r, t⟩ := by
  simp only [outcomeHits, Option.any_eq_true, decide_eq_true_eq, reachedState_eq_some]
  exact exists_congr fun _ => and_comm

private def prePositive (T : Table p) {a : I.Command v} (r : I.Response a)
    (A : Cover (I.State (I.next r))) (s : I.State v) : Bool :=
  (T.rows s a).any fun row => outcomeHits r A row.1

private theorem prePositive_iff (T : Table p) {a : I.Command v} (r : I.Response a)
    (A : Cover (I.State (I.next r))) (s : I.State v) :
    prePositive T r A s = true ↔ ∃ t ∈ A.val, I.row s a (.inl ⟨r, t⟩) := by
  simp only [prePositive, List.any_eq_true, outcomeHits_iff]
  constructor
  · rintro ⟨⟨o, fee⟩, listed, t, member, rfl⟩
    exact ⟨t, member, (row_iff_listed T s a _).2 ⟨fee, listed⟩⟩
  · rintro ⟨t, member, row⟩
    obtain ⟨fee, listed⟩ := (row_iff_listed T s a _).1 row
    exact ⟨(.inl ⟨r, t⟩, fee), listed, t, member, rfl⟩

private def checkPositive (T : Table p) {a : I.Command v} (r : I.Response a)
    (parent : Family (I.State v)) (child : Family (I.State (I.next r))) : Bool :=
  child.covers.all fun A =>
    parent.covers.any fun B => B.checkAll (prePositive T r A)

private def forceNegative (T : Table p) (conv : I.Terminal → Bool)
    {a : I.Command v} (r : I.Response a) (D : Cover (I.State (I.next r)))
    (s : I.State v) : Bool :=
  !rejecting T conv a s && allTags T a s (fun x => outcomeHits r D (.inl x))

private theorem forceNegative_iff (T : Table p) (conv : I.Terminal → Bool)
    {a : I.Command v} (r : I.Response a) (D : Cover (I.State (I.next r)))
    (s : I.State v) :
    forceNegative T conv r D s = true ↔
      ¬ RejectingTerminal conv a s ∧
        ∀ x, I.row s a (.inl x) → ∃ t ∈ D.val, x = ⟨r, t⟩ := by
  simp only [forceNegative, Bool.and_eq_true_iff, noRejecting_iff, allTags_iff,
    outcomeHits_iff, Sum.inl.injEq]

private def checkNegative (T : Table p) (conv : I.Terminal → Bool)
    {a : I.Command v} (r : I.Response a)
    (parent : Family (I.State v)) (child : Family (I.State (I.next r))) : Bool :=
  child.covers.all fun D =>
    parent.covers.any fun B => B.checkAll (forceNegative T conv r D)

private def checkRoutedPositive (T : Table p) (C : Candidate I) (parent : Active (I.State v))
    {a : I.Command v} (r : I.Response a) : Bool :=
  match C (I.next r) with
  | .inactive => false
  | .active child => checkPositive T r parent.positive child.positive

omit responseEq in
private def checkRoutedNegative (C : Candidate I) {a : I.Command v} (x : Target a) : Bool :=
  match C (I.next x.1) with
  | .inactive => false
  | .active child => child.negative.covers.all (fun D => decide (x.2 ∈ D.val))

-- A row scan is convenient for kernel reduction. The compiler uses the
-- equal indexed implementation below, so executable checks share transfers.
private def checkRouted [∀ w, Hashable (I.State w)]
    [∀ {w} (a : I.Command w), Hashable (I.Response a)] (T : Table p) (conv : I.Terminal → Bool) (C : Candidate I)
    (parent : Active (I.State v)) (a : I.Command v) (sources : Multiset (I.State v)) : Bool :=
  let verify := fun s => !rejecting T conv a s && allTags T a s fun x =>
    checkRoutedPositive T C parent x.1 && checkRoutedNegative C x
  @decide (∀ s ∈ sources, verify s = true)
    (Multiset.decidableForallMultiset (m := sources) (p := fun s => verify s = true))

variable [stateHash : ∀ w, Hashable (I.State w)]
  [responseHash : ∀ {w} (a : I.Command w), Hashable (I.Response a)]

local instance routedTargetEq (a : I.Command v) : DecidableEq (Target a) :=
  @Sigma.instDecidableEqSigma _ _ (responseEq a) (fun r => stateEq (I.next r))

local instance routedTargetHash (a : I.Command v) : Hashable (Target a) :=
  ⟨fun x => mixHash (hash x.1) (hash x.2)⟩

private def addRowTags {a : I.Command v} (rows : List (Outcome a × Nat))
    (seen : Std.HashSet (Target a)) : Std.HashSet (Target a) :=
  rows.foldl (fun tags row =>
    match row.1 with
    | .inl x => tags.insert x
    | .inr _ => tags) seen

private theorem mem_addRowTags {a : I.Command v} (rows : List (Outcome a × Nat))
    (seen : Std.HashSet (Target a)) (x : Target a) :
    x ∈ addRowTags rows seen ↔ x ∈ seen ∨ ∃ fee, (.inl x, fee) ∈ rows := by
  induction rows generalizing seen with
  | nil => simp [addRowTags]
  | cons row rows ih =>
    obtain ⟨o, fee⟩ := row
    rw [addRowTags, List.foldl_cons, ← addRowTags, ih]
    cases o with
    | inl y =>
      change x ∈ seen.insert y ∨ _ ↔ _
      rw [Std.HashSet.mem_insert, beq_iff_eq, eq_comm (a := y) (b := x)]
      simp [exists_or, or_assoc, or_left_comm]
    | inr reason => simp

private def addSourceTags (T : Table p) (a : I.Command v) (sources : List (I.State v))
    (seen : Std.HashSet (Target a)) : Std.HashSet (Target a) :=
  sources.foldl (fun tags s => addRowTags (T.rows s a) tags) seen

private theorem mem_addSourceTags (T : Table p) (a : I.Command v) (sources : List (I.State v))
    (seen : Std.HashSet (Target a)) (x : Target a) :
    x ∈ addSourceTags T a sources seen ↔ x ∈ seen ∨ ∃ s ∈ sources, I.row s a (.inl x) := by
  induction sources generalizing seen with
  | nil => simp [addSourceTags]
  | cons s sources ih =>
    rw [addSourceTags, List.foldl_cons, ← addSourceTags, ih, mem_addRowTags, ← row_iff_listed]
    simp [or_and_right, exists_or, or_assoc]

private def routedReplies {a : I.Command v} (tags : List (Target a)) : List (I.Response a) :=
  (Std.HashSet.ofList (tags.map Sigma.fst)).toList

omit stateEq stateHash in
private theorem mem_routedReplies {a : I.Command v} (tags : List (Target a)) (r : I.Response a) :
    r ∈ routedReplies tags ↔ ∃ x ∈ tags, x.1 = r := by
  simp only [routedReplies, Std.HashSet.mem_toList, Std.HashSet.mem_ofList,
    List.contains_iff_mem, List.mem_map]

-- Scan the cited sources, then check positive transfer once per reply and
-- check negative membership once per distinct typed target of that reply.
private def checkRoutedSources (T : Table p) (conv : I.Terminal → Bool) (C : Candidate I)
    (parent : Active (I.State v)) (a : I.Command v) (sources : List (I.State v)) : Bool :=
  sources.all (fun s => !rejecting T conv a s) &&
    let tags := (addSourceTags T a sources ∅).toList
    (routedReplies tags).all (checkRoutedPositive T C parent) &&
      tags.all (checkRoutedNegative C)

private theorem checkRoutedSources_iff (T : Table p) (conv : I.Terminal → Bool) (C : Candidate I)
    (parent : Active (I.State v)) (a : I.Command v) (sources : List (I.State v)) :
    checkRoutedSources T conv C parent a sources = true ↔
      ∀ s ∈ sources, ¬ RejectingTerminal conv a s ∧
        ∀ x, I.row s a (.inl x) →
          checkRoutedPositive T C parent x.1 = true ∧ checkRoutedNegative C x = true := by
  simp only [checkRoutedSources, Bool.and_eq_true_iff, List.all_eq_true, noRejecting_iff,
    mem_routedReplies, Std.HashSet.mem_toList, mem_addSourceTags, Std.HashSet.not_mem_empty,
    false_or]
  constructor
  · rintro ⟨noTerminal, positive, negative⟩ s listed
    refine ⟨noTerminal s listed, fun x row => ?_⟩
    have actual : ∃ t ∈ sources, I.row t a (.inl x) := ⟨s, listed, row⟩
    exact ⟨positive x.1 ⟨x, actual, rfl⟩, negative x actual⟩
  · intro checks
    refine ⟨fun s listed => (checks s listed).1, ?_, ?_⟩
    · rintro _ ⟨x, ⟨s, listed, row⟩, rfl⟩
      exact ((checks s listed).2 x row).1
    · rintro x ⟨s, listed, row⟩
      exact ((checks s listed).2 x row).2

-- The cover stores an unordered finite set. Its representative lets the
-- checker visit just its own sources, with the Boolean result order-invariant.
private def checkRoutedIndexed (T : Table p) (conv : I.Terminal → Bool) (C : Candidate I)
    (parent : Active (I.State v)) (a : I.Command v) (sources : Multiset (I.State v)) : Bool :=
  Quotient.lift (checkRoutedSources T conv C parent a)
    (fun xs ys perm => Bool.eq_iff_iff.2 (by
      simp only [checkRoutedSources_iff]
      exact ⟨fun h s listed => h s (perm.mem_iff.2 listed),
        fun h s listed => h s (perm.mem_iff.1 listed)⟩)) sources

private theorem checkRoutedIndexed_iff (T : Table p) (conv : I.Terminal → Bool) (C : Candidate I)
    (parent : Active (I.State v)) (a : I.Command v) (sources : Multiset (I.State v)) :
    checkRoutedIndexed T conv C parent a sources = true ↔
      ∀ s ∈ sources, ¬ RejectingTerminal conv a s ∧
        ∀ x, I.row s a (.inl x) →
          checkRoutedPositive T C parent x.1 = true ∧ checkRoutedNegative C x = true := by
  refine Quotient.inductionOn sources fun ls => ?_
  exact checkRoutedSources_iff T conv C parent a ls

private theorem checkRouted_iff (T : Table p) (conv : I.Terminal → Bool) (C : Candidate I)
    (parent : Active (I.State v)) (a : I.Command v) (sources : Multiset (I.State v)) :
    checkRouted T conv C parent a sources = true ↔
      ∀ s ∈ sources, ¬ RejectingTerminal conv a s ∧
        ∀ x, I.row s a (.inl x) →
          checkRoutedPositive T C parent x.1 = true ∧ checkRoutedNegative C x = true := by
  simp only [checkRouted, decide_eq_true_eq, Bool.and_eq_true_iff, noRejecting_iff, allTags_iff]

@[csimp] theorem checkRouted_eq_indexed : @checkRouted = @checkRoutedIndexed := by
  funext I p v stateEq responseEq stateHash responseHash T conv C parent a sources
  exact Bool.eq_iff_iff.2 ((checkRouted_iff T conv C parent a sources).trans
    (checkRoutedIndexed_iff T conv C parent a sources).symm)

def checkCommand (T : Table p) (conv : I.Terminal → Bool) (C : Candidate I)
    (parent : Active (I.State v)) (a : I.Command v) : CommandEvidence a → Bool
  | .terminal i => parent.positive.covers[i]?.any fun A => A.checkAll (rejecting T conv a)
  | .dead i => parent.negative.covers[i]?.any fun D =>
    D.checkAll fun s => !rejecting T conv a s && allTags T a s (fun _ => false)
  | .uniform r =>
    match C (I.next r) with
    | .inactive => false
    | .active child =>
      checkPositive T r parent.positive child.positive &&
      checkNegative T conv r parent.negative child.negative
  | .routed i => parent.negative.covers[i]?.any fun D =>
    checkRouted T conv C parent a D.val.val

/-- Check every actual command of every active view in the exact table. -/
def checkClosed (T : Table p) (conv : I.Terminal → Bool) (C : Candidate I) (E : Evidence I) :
    Bool :=
  T.views.all fun w =>
    match C w with
    | .inactive => true
    | .active parent => (T.commands w).all fun a =>
      (E w a).any (checkCommand T conv C parent a)

/-- Root peaks already have type `Option (Fin (b + 1))`. -/
def check (T : Table p) (conv : I.Terminal → Bool) (C : Candidate I) (E : Evidence I)
    (root : Goal I b v) : Bool :=
  checkCovered C root && checkClosed T conv C E

variable {T : Table p} {conv : I.Terminal → Bool} {g : Goal I b v} {a : I.Command v}

private theorem checkPositive_sound (step : Action T conv g a) (r : I.Response a)
    {parent : Family (I.State v)} {child : Family (I.State (I.next r))}
    (holds : ∀ B ∈ parent.covers, Hit g.positive B)
    (ok : checkPositive T r parent child = true) :
    ∀ A ∈ child.covers, Hit (step.child r).positive A := by
  simp only [checkPositive, List.all_eq_true, List.any_eq_true, Cover.checkAll_iff] at ok
  intro A listed
  obtain ⟨B, inParent, checks⟩ := ok A listed
  obtain ⟨s, inCover, positive⟩ := holds B inParent
  obtain ⟨t, member, row⟩ := (prePositive_iff T r A s).1 (checks s inCover)
  exact ⟨t, member, (step.mem_child_positive r t).2 ⟨s, positive, row⟩⟩

private theorem checkNegative_sound (step : Action T conv g a) (r : I.Response a)
    {parent : Family (I.State v)} {child : Family (I.State (I.next r))}
    (holds : ∀ B ∈ parent.covers, Hit g.negative B)
    (ok : checkNegative T conv r parent child = true) :
    ∀ D ∈ child.covers, Hit (step.child r).negative D := by
  simp only [checkNegative, List.all_eq_true, List.any_eq_true, Cover.checkAll_iff] at ok
  intro D listed
  obtain ⟨B, inParent, checks⟩ := ok D listed
  obtain ⟨s, inCover, negative⟩ := holds B inParent
  obtain ⟨noTerminal, onlyReply⟩ := (forceNegative_iff T conv r D s).1 (checks s inCover)
  have pending := And.intro negative noTerminal
  obtain ⟨pick, choices, chosen⟩ := step.routing
  obtain ⟨x, selected, row⟩ := choices s pending
  obtain ⟨t, member, rfl⟩ := onlyReply x row
  exact ⟨t, member, (step.mem_child_negative r t).2 ((chosen _).2 ⟨s, pending, selected⟩)⟩

private theorem checkRoutedTag_sound (step : Action T conv g a) (C : Candidate I)
    {parent : Active (I.State v)} (holds : parent.Contains g.positive g.negative)
    (x : Target a) (selected : x ∈ step.negative)
    (ok : checkRoutedPositive T C parent x.1 = true ∧ checkRoutedNegative C x = true) :
    Covered C (step.child x.1) := by
  obtain ⟨r, t⟩ := x
  cases found : C (I.next r) with
  | inactive => simp [checkRoutedPositive, found] at ok
  | active child =>
    simp only [checkRoutedPositive, checkRoutedNegative, found, List.all_eq_true,
      decide_eq_true_eq] at ok
    rw [Covered, found]
    refine ⟨checkPositive_sound step r holds.1 ok.1, ?_⟩
    intro D listed
    exact ⟨t, ok.2 D listed, (step.mem_child_negative r t).2 selected⟩

/-- The full child at one actual reply lies in the candidate for every legal
action satisfying the checked command evidence. -/
theorem checkCommand_sound (C : Candidate I) {parent : Active (I.State v)}
    (holds : parent.Contains g.positive g.negative) {e : CommandEvidence a}
    (ok : checkCommand T conv C parent a e = true) (step : Action T conv g a) :
    ∃ r, Covered C (step.child r) := by
  cases e with
  | terminal i =>
    simp only [checkCommand, Option.any_eq_true, Cover.checkAll_iff] at ok
    obtain ⟨A, listed, checks⟩ := ok
    obtain ⟨s, inCover, positive⟩ := holds.1 A (List.mem_of_getElem? listed)
    obtain ⟨reason, row, rejected⟩ := (rejecting_iff T conv a s).1 (checks s inCover)
    exact (rejected (step.terminal s positive reason row)).elim
  | dead i =>
    simp only [checkCommand, Option.any_eq_true, Cover.checkAll_iff] at ok
    obtain ⟨D, listed, checks⟩ := ok
    obtain ⟨s, inCover, negative⟩ := holds.2 D (List.mem_of_getElem? listed)
    have checked := checks s inCover
    simp only [Bool.and_eq_true_iff, noRejecting_iff, allTags_iff] at checked
    obtain ⟨_, choices, _⟩ := step.routing
    obtain ⟨x, _, row⟩ := choices s ⟨negative, checked.1⟩
    exact Bool.noConfusion (checked.2 x row)
  | uniform r =>
    cases found : C (I.next r) with
    | inactive => simp [checkCommand, found] at ok
    | active child =>
      simp only [checkCommand, found, Bool.and_eq_true_iff] at ok
      refine ⟨r, ?_⟩
      rw [Covered, found]
      exact ⟨checkPositive_sound step r holds.1 ok.1, checkNegative_sound step r holds.2 ok.2⟩
  | routed i =>
    simp only [checkCommand, Option.any_eq_true, checkRouted_iff] at ok
    obtain ⟨D, listed, checks⟩ := ok
    obtain ⟨s, inCover, negative⟩ := holds.2 D (List.mem_of_getElem? listed)
    have checked := checks s inCover
    have pending := And.intro negative checked.1
    obtain ⟨pick, choices, chosen⟩ := step.routing
    obtain ⟨x, selected, row⟩ := choices s pending
    exact ⟨x.1, checkRoutedTag_sound step C holds x ((chosen x).2 ⟨s, pending, selected⟩)
      (checked.2 x row)⟩

omit stateEq responseEq stateHash responseHash in
private theorem noHalt (C : Candidate I) (covered : Covered C g)
    (pass : Bool) : haltAllowed g pass ≠ true := by
  cases found : C v with
  | inactive => simp [Covered, found] at covered
  | active covers =>
    simp only [Covered, found] at covered
    have positive := covered.1 covers.positive.first List.mem_cons_self
    have negative := covered.2 covers.negative.first List.mem_cons_self
    cases pass with
    | false =>
      obtain ⟨s, _, member⟩ := positive
      simp [haltAllowed, Finset.card_eq_zero, Finset.ne_empty_of_mem member]
    | true =>
      obtain ⟨s, _, member⟩ := negative
      simp [haltAllowed, Finset.card_eq_zero, Finset.ne_empty_of_mem member]

/-- Closure is over every legal rule at every member, with one whole premise
in the candidate. -/
def Closed (T : Table p) (conv : I.Terminal → Bool) (C : Candidate I) (b : Nat) : Prop :=
  ∀ {w : I.View} (g : Goal I b w), Covered C g → ∀ rule : Rule T conv g,
    ∃ child ∈ rule.children, Covered C child.2

theorem checkClosed_sound (C : Candidate I) {E : Evidence I}
    (ok : checkClosed T conv C E = true) : Closed T conv C b := by
  intro w goal covered rule
  cases rule with
  | halt pass allowed => exact (noHalt C covered pass allowed).elim
  | act a step =>
    cases found : C w with
    | inactive => simp [Covered, found] at covered
    | active parent =>
      simp only [Covered, found] at covered
      have commandCheck := (List.all_eq_true.1 ok) w (T.allViews w)
      simp only [found, List.all_eq_true, Option.any_eq_true] at commandCheck
      obtain ⟨e, _, checked⟩ := commandCheck a (T.allCommands a)
      obtain ⟨r, subCovered⟩ := checkCommand_sound C covered checked step
      exact ⟨⟨I.next r, step.child r⟩, (Rule.mem_children_act_iff ..).2 ⟨r, rfl⟩, subCovered⟩

/-- Unfold a fitting finite client into its real rules and descend through the
covered premise at each action. -/
theorem sound {C : Candidate I} (closed : Closed T conv C b) {root : Goal I b v}
    (covered : Covered C root) {d : Nat} (client : Client I d v) :
    ¬ root.Fits p conv client := by
  induction client with
  | halt pass =>
    intro fits
    obtain ⟨allowed, _⟩ := rules_halt_complete (T := T) fits
    exact noHalt C covered pass allowed
  | act a branch ih =>
    intro fits
    obtain ⟨step, _, subFits⟩ := rules_act_complete (T := T) fits
    obtain ⟨child, premise, subCovered⟩ := closed root covered (.act a step)
    obtain ⟨r, rfl⟩ := (Rule.mem_children_act_iff step child).1 premise
    exact ih r subCovered (subFits r)

theorem check_certificate (C : Candidate I) {E : Evidence I} {root : Goal I b v}
    (ok : check T conv C E root = true) : Covered C root ∧ Closed T conv C b := by
  simp only [check, Bool.and_eq_true_iff, checkCovered_iff] at ok
  exact ⟨ok.1, checkClosed_sound C ok.2⟩

theorem check_sound (C : Candidate I) {E : Evidence I} {root : Goal I b v}
    (ok : check T conv C E root = true) {d : Nat} (client : Client I d v) :
    ¬ root.Fits p conv client :=
  let certified := check_certificate C ok
  sound certified.2 certified.1 client

end Minerva.Transition.PairedRowBudget.SignedCoverCertificate

/-- info: 'Minerva.Transition.PairedRowBudget.SignedCoverCertificate.covered_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowBudget.SignedCoverCertificate.covered_mono

/-- info: 'Minerva.Transition.PairedRowBudget.SignedCoverCertificate.checkCovered_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowBudget.SignedCoverCertificate.checkCovered_iff

/-- info: 'Minerva.Transition.PairedRowBudget.SignedCoverCertificate.checkRouted_eq_indexed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowBudget.SignedCoverCertificate.checkRouted_eq_indexed

/-- info: 'Minerva.Transition.PairedRowBudget.SignedCoverCertificate.checkCommand_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowBudget.SignedCoverCertificate.checkCommand_sound

/-- info: 'Minerva.Transition.PairedRowBudget.SignedCoverCertificate.checkClosed_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowBudget.SignedCoverCertificate.checkClosed_sound

/-- info: 'Minerva.Transition.PairedRowBudget.SignedCoverCertificate.sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowBudget.SignedCoverCertificate.sound

/-- info: 'Minerva.Transition.PairedRowBudget.SignedCoverCertificate.check_certificate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowBudget.SignedCoverCertificate.check_certificate

/-- info: 'Minerva.Transition.PairedRowBudget.SignedCoverCertificate.check_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowBudget.SignedCoverCertificate.check_sound
