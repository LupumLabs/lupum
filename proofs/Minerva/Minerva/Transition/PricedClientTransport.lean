import Minerva.Transition.PairedRowBudgetRules

set_option autoImplicit false

/-!
# Exact prefixes for related typed priced clients

A client match pairs two supplied finite-depth derivations. Each related invocation uses an
equivalence of its declared reply types, fixed before either concrete state is
chosen. Its certificate pairs whole priced alternatives in both directions.
The successor relation is used in the actual fibers given by the matched replies.

The interface adapter supplies the complete states and their relation, including
any store, authority, provenance, or history needed to run the residual client.
Live ceilings see the residual client and its state. A stopped row uses a sink
indexed by its reason and invocation. If a policy distinguishes additional
history, the supplied state or reason must retain it.

The results apply to the compared clients and separately covered goal supports.
Finite declared reply families give finite client trees. The adapter supplies row
adequacy and the meaning of its state and authority relation.
-/

namespace Minerva.Transition.PricedClientTransport

open Minerva.Transition.TypedExitTesting
open Minerva.Transition.PairedRowSpend (Pricing Runs History Safe)

universe i j

variable {I : Interface.{i}} {J : Interface.{j}} {d : Nat} {v : I.View} {w : J.View}

abbrev StateRel (I : Interface.{i}) (J : Interface.{j}) :=
  {v : I.View} → {w : J.View} → I.State v → J.State w → Prop

abbrev CommandRel (I : Interface.{i}) (J : Interface.{j}) :=
  {v : I.View} → {w : J.View} → I.Command v → J.Command w → Prop

abbrev Outcome (I : Interface.{i}) {v : I.View} (a : I.Command v) :=
  (Σ r : I.Response a, I.State (I.next r)) ⊕ I.Terminal

/-- A verdict ends at its live state for cost purposes. An actual source stop
has a separate sink, retaining the command and its concrete source. -/
inductive Cut (I : Interface.{i}) : Type i where
  | live {d : Nat} {v : I.View} (client : Client I d v) (state : I.State v)
  | verdict {d : Nat} {v : I.View} (pass : Bool) (state : I.State v)
  | stopped {d : Nat} {v : I.View} {a : I.Command v}
      (branch : (r : I.Response a) → Client I d (I.next r)) (state : I.State v)
      (reason : I.Terminal)

def Cut.ending : Cut I → Option (Ending I.Terminal)
  | .live _ _ => none
  | .verdict pass _ => some (.verdict pass)
  | .stopped _ _ reason => some (.source reason)

structure Ceiling (I : Interface.{i}) where
  live : {d : Nat} → {v : I.View} → Client I d v → I.State v → Nat
  stopped : {d : Nat} → {v : I.View} → {a : I.Command v} →
    ((r : I.Response a) → Client I d (I.next r)) → I.State v → I.Terminal → Nat

def Ceiling.at (ceil : Ceiling I) : Cut I → Nat
  | .live c s => ceil.live c s
  | .verdict (d := d) pass s => ceil.live (.halt (depth := d) pass) s
  | .stopped branch s reason => ceil.stopped branch s reason

def Ceiling.constant (cap : Nat) : Ceiling I where
  live _ _ := cap
  stopped _ _ _ := cap

structure Observation (I : Interface.{i}) where
  pricing : Pricing I
  classify : I.Terminal → Bool
  ceiling : Ceiling I

def Observation.scalar (p : Pricing I) (classify : I.Terminal → Bool) (cap : Nat) :
    Observation I :=
  ⟨p, classify, Ceiling.constant cap⟩

/-- A finite prefix takes actual priced rows, including at its final stop.
A verdict is a zero-cost observation at the same boundary as the empty prefix
of the halt. -/
inductive Prefix (p : Pricing I) : {d : Nat} → {v : I.View} →
    Client I d v → I.State v → Type i where
  | here {d : Nat} {v : I.View} {c : Client I d v} {s : I.State v} : Prefix p c s
  | verdict {d : Nat} {v : I.View} {pass : Bool} {s : I.State v} :
      Prefix p (.halt (depth := d) pass) s
  | stop {d : Nat} {v : I.View} {a : I.Command v}
      {branch : (r : I.Response a) → Client I d (I.next r)}
      {s : I.State v} (reason : I.Terminal) (fee : Nat)
      (paid : p.priced s a (.inr reason) fee) : Prefix p (.act a branch) s
  | deliver {d : Nat} {v : I.View} {a : I.Command v}
      {branch : (r : I.Response a) → Client I d (I.next r)}
      {s : I.State v} (r : I.Response a) (t : I.State (I.next r)) (fee : Nat)
      (paid : p.priced s a (.inl ⟨r, t⟩) fee) (tail : Prefix p (branch r) t) :
      Prefix p (.act a branch) s

def Prefix.cut {p : Pricing I} :
    {d : Nat} → {v : I.View} → {c : Client I d v} → {s : I.State v} →
      Prefix p c s → Cut I
  | _, _, c, s, .here => .live c s
  | d, _, _, s, .verdict (pass := pass) => .verdict (d := d) pass s
  | _, _, _, s, .stop (branch := branch) reason _ _ => .stopped branch s reason
  | _, _, _, _, .deliver _ _ _ _ tail => tail.cut

def Prefix.spend {p : Pricing I} :
    {d : Nat} → {v : I.View} → {c : Client I d v} → {s : I.State v} →
      Prefix p c s → Nat
  | _, _, _, _, .here => 0
  | _, _, _, _, .verdict => 0
  | _, _, _, _, .stop _ fee _ => fee
  | _, _, _, _, .deliver _ _ fee _ tail => fee + tail.spend

/-- The two amounts differ by the difference of the two ceilings, expressed
without truncated subtraction. -/
def Balanced (left leftCap right rightCap : Nat) : Prop :=
  right + leftCap = left + rightCap

theorem Balanced.affordable_iff {left leftCap right rightCap : Nat}
    (balance : Balanced left leftCap right rightCap) : left ≤ leftCap ↔ right ≤ rightCap := by
  constructor
  · intro affordable
    exact Nat.le_of_add_le_add_right (calc
      right + leftCap = left + rightCap := balance
      _ ≤ leftCap + rightCap := Nat.add_le_add_right affordable rightCap
      _ = rightCap + leftCap := Nat.add_comm _ _)
  · intro affordable
    exact Nat.le_of_add_le_add_right (calc
      left + rightCap = right + leftCap := balance.symm
      _ ≤ rightCap + leftCap := Nat.add_le_add_right affordable leftCap
      _ = leftCap + rightCap := Nat.add_comm _ _)

/-- The matched fee difference is the change in the ceiling difference. -/
def FeeBalance (leftFee rightFee leftBefore rightBefore leftAfter rightAfter : Nat) : Prop :=
  rightFee + leftAfter + rightBefore = leftFee + rightAfter + leftBefore

theorem FeeBalance.advance {leftFee rightFee leftBefore rightBefore leftAfter rightAfter : Nat}
    (edge : FeeBalance leftFee rightFee leftBefore rightBefore leftAfter rightAfter)
    {left right : Nat} (balance : Balanced left leftBefore right rightBefore) :
    Balanced (left + leftFee) leftAfter (right + rightFee) rightAfter := by
  exact Nat.add_right_cancel (calc
    right + rightFee + leftAfter + rightBefore =
        right + (rightFee + leftAfter + rightBefore) := by ac_rfl
    _ = right + (leftFee + rightAfter + leftBefore) := congrArg (right + ·) edge
    _ = (right + leftBefore) + (leftFee + rightAfter) := by ac_rfl
    _ = (left + rightBefore) + (leftFee + rightAfter) := congrArg (· + (leftFee + rightAfter)) balance
    _ = left + leftFee + rightAfter + rightBefore := by ac_rfl)

theorem feeBalance_constant_iff (leftFee rightFee leftCap rightCap : Nat) :
    FeeBalance leftFee rightFee leftCap rightCap leftCap rightCap ↔ leftFee = rightFee := by
  constructor
  · intro edge
    apply Eq.symm
    exact Nat.add_right_cancel (calc
      rightFee + (leftCap + rightCap) = rightFee + leftCap + rightCap := by ac_rfl
      _ = leftFee + rightCap + leftCap := edge
      _ = leftFee + (leftCap + rightCap) := by ac_rfl)
  · rintro rfl
    unfold FeeBalance
    ac_rfl

inductive RowMatch (A : Observation I) (B : Observation J) (R : StateRel I J)
    {a : I.Command v} {b : J.Command w} {left : (r : I.Response a) → Client I d (I.next r)}
    {right : (r : J.Response b) → Client J d (J.next r)}
    (replies : I.Response a ≃ J.Response b) (s : I.State v) (t : J.State w) :
    Outcome I a → Nat → Outcome J b → Nat → Prop where
  | deliver {r : I.Response a} {s' : I.State (I.next r)}
      {t' : J.State (J.next (replies r))} {k l : Nat}
      (successors : R s' t')
      (fees : FeeBalance k l (A.ceiling.live (.act a left) s) (B.ceiling.live (.act b right) t)
        (A.ceiling.live (left r) s') (B.ceiling.live (right (replies r)) t')) :
      RowMatch A B R (left := left) (right := right) replies s t
        (.inl ⟨r, s'⟩) k (.inl ⟨replies r, t'⟩) l
  | stop {reason : I.Terminal} {reason' : J.Terminal} {k l : Nat}
      (classified : A.classify reason = B.classify reason')
      (fees : FeeBalance k l (A.ceiling.live (.act a left) s) (B.ceiling.live (.act b right) t)
        (A.ceiling.stopped left s reason) (B.ceiling.stopped right t reason')) :
      RowMatch A B R (left := left) (right := right) replies s t (.inr reason) k (.inr reason') l

/-- The outcome and fee in each side of a match come from one actual row. -/
structure Alternatives (A : Observation I) (B : Observation J) (R : StateRel I J)
    {a : I.Command v} {b : J.Command w} (left : (r : I.Response a) → Client I d (I.next r))
    (right : (r : J.Response b) → Client J d (J.next r))
    (replies : I.Response a ≃ J.Response b) (s : I.State v) (t : J.State w) : Prop where
  forward : ∀ o k, A.pricing.priced s a o k → ∃ p l, B.pricing.priced t b p l ∧
    RowMatch A B R (left := left) (right := right) replies s t o k p l
  backward : ∀ p l, B.pricing.priced t b p l → ∃ o k, A.pricing.priced s a o k ∧
    RowMatch A B R (left := left) (right := right) replies s t o k p l

inductive ClientMatch (A : Observation I) (B : Observation J)
    (R : StateRel I J) (commands : CommandRel I J) :
    {d : Nat} → {v : I.View} → {w : J.View} → Client I d v → Client J d w → Prop where
  | halt {d : Nat} {v : I.View} {w : J.View} (pass : Bool) :
      ClientMatch A B (@R) (@commands) (.halt (depth := d) (view := v) pass)
        (.halt (view := w) pass)
  | act {d : Nat} {v : I.View} {w : J.View} {a : I.Command v} {b : J.Command w}
      {left : (r : I.Response a) → Client I d (I.next r)}
      {right : (r : J.Response b) → Client J d (J.next r)}
      (command : commands a b) (replies : I.Response a ≃ J.Response b)
      (rows : ∀ s t, R s t → Alternatives A B R left right replies s t)
      (branches : ∀ r, ClientMatch A B (@R) (@commands) (left r) (right (replies r))) :
      ClientMatch A B (@R) (@commands) (.act a left) (.act b right)

inductive CutMatch (A : Observation I) (B : Observation J) (R : StateRel I J) :
    Cut I → Cut J → Prop where
  | live {d : Nat} {v : I.View} {w : J.View} {c : Client I d v} {c' : Client J d w}
      {s : I.State v} {t : J.State w} (related : R s t) : CutMatch A B R (.live c s) (.live c' t)
  | verdict {d : Nat} {v : I.View} {w : J.View} {pass : Bool}
      {s : I.State v} {t : J.State w} (related : R s t) :
      CutMatch A B R (.verdict (d := d) pass s) (.verdict (d := d) pass t)
  | stopped {d : Nat} {v : I.View} {w : J.View} {a : I.Command v} {b : J.Command w}
      {left : (r : I.Response a) → Client I d (I.next r)}
      {right : (r : J.Response b) → Client J d (J.next r)}
      {s : I.State v} {t : J.State w} {reason : I.Terminal} {reason' : J.Terminal}
      (related : R s t) (classified : A.classify reason = B.classify reason') :
      CutMatch A B R (.stopped left s reason) (.stopped right t reason')

variable {A : Observation I} {B : Observation J} {R : StateRel I J} {commands : CommandRel I J}
variable {c : Client I d v} {c' : Client J d w} {s : I.State v} {t : J.State w}

/-- A match retains the alignment of every actual row in the two prefixes. -/
inductive PrefixMatch (A : Observation I) (B : Observation J)
    (R : StateRel I J) (commands : CommandRel I J) :
    {d : Nat} → {v : I.View} → {w : J.View} →
    {c : Client I d v} → {c' : Client J d w} → {s : I.State v} → {t : J.State w} →
    Prefix A.pricing c s → Prefix B.pricing c' t → Prop where
  | here {d : Nat} {v : I.View} {w : J.View} {c : Client I d v} {c' : Client J d w}
      {s : I.State v} {t : J.State w} (related : R s t) :
      PrefixMatch A B (@R) (@commands) (Prefix.here (c := c) (s := s))
        (Prefix.here (c := c') (s := t))
  | verdict {d : Nat} {v : I.View} {w : J.View} {pass : Bool}
      {s : I.State v} {t : J.State w} (related : R s t) :
      PrefixMatch A B (@R) (@commands) (Prefix.verdict (d := d) (pass := pass) (s := s))
        (Prefix.verdict (d := d) (pass := pass) (s := t))
  | stop {d : Nat} {v : I.View} {w : J.View} {a : I.Command v} {b : J.Command w}
      {left : (r : I.Response a) → Client I d (I.next r)}
      {right : (r : J.Response b) → Client J d (J.next r)}
      {s : I.State v} {t : J.State w} {reason : I.Terminal} {reason' : J.Terminal} {k l : Nat}
      {paid : A.pricing.priced s a (.inr reason) k}
      {paid' : B.pricing.priced t b (.inr reason') l}
      (related : R s t) (command : commands a b) (replies : I.Response a ≃ J.Response b)
      (row : RowMatch A B R (left := left) (right := right) replies s t
        (.inr reason) k (.inr reason') l) :
      PrefixMatch A B (@R) (@commands) (Prefix.stop (branch := left) reason k paid)
        (Prefix.stop (branch := right) reason' l paid')
  | deliver {d : Nat} {v : I.View} {w : J.View} {a : I.Command v} {b : J.Command w}
      {left : (r : I.Response a) → Client I d (I.next r)}
      {right : (r : J.Response b) → Client J d (J.next r)}
      {s : I.State v} {t : J.State w}
      {r : I.Response a} {s' : I.State (I.next r)} {r' : J.Response b} {t' : J.State (J.next r')}
      {k l : Nat} {paid : A.pricing.priced s a (.inl ⟨r, s'⟩) k}
      {paid' : B.pricing.priced t b (.inl ⟨r', t'⟩) l}
      {p : Prefix A.pricing (left r) s'} {p' : Prefix B.pricing (right r') t'}
      (related : R s t) (command : commands a b) (replies : I.Response a ≃ J.Response b)
      (row : RowMatch A B R (left := left) (right := right) replies s t
        (.inl ⟨r, s'⟩) k (.inl ⟨r', t'⟩) l)
      (tail : PrefixMatch A B (@R) (@commands) p p') :
      PrefixMatch A B (@R) (@commands) (Prefix.deliver r s' k paid p)
        (Prefix.deliver r' t' l paid' p')

theorem PrefixMatch.cut {left : Prefix A.pricing c s} {right : Prefix B.pricing c' t}
    (matched : PrefixMatch A B R commands left right) : CutMatch A B R left.cut right.cut := by
  induction matched with
  | here related => exact .live related
  | verdict related => exact .verdict related
  | stop related _ _ row =>
    cases row with
    | stop classified _ => exact .stopped related classified
  | deliver _ _ _ _ _ ih => exact ih

theorem PrefixMatch.balance {left : Prefix A.pricing c s} {right : Prefix B.pricing c' t}
    (matched : PrefixMatch A B R commands left right) :
    ∀ {k l}, Balanced k (A.ceiling.live c s) l (B.ceiling.live c' t) →
      Balanced (k + left.spend) (A.ceiling.at left.cut) (l + right.spend) (B.ceiling.at right.cut) := by
  induction matched with
  | here _ | verdict _ =>
    intro k l balance
    simpa only [Prefix.spend, Prefix.cut, Ceiling.at, Nat.add_zero] using balance
  | stop _ _ _ row =>
    cases row with
    | stop _ fees => exact fees.advance
  | deliver _ _ _ row tail ih =>
    cases row with
    | deliver _ fees =>
      intro k l balance
      simpa only [Prefix.spend, Prefix.cut, ← Nat.add_assoc] using ih (fees.advance balance)

theorem PrefixMatch.affordable_iff {left : Prefix A.pricing c s} {right : Prefix B.pricing c' t}
    (matched : PrefixMatch A B R commands left right) {k l : Nat}
    (balance : Balanced k (A.ceiling.live c s) l (B.ceiling.live c' t)) :
    k + left.spend ≤ A.ceiling.at left.cut ↔ l + right.spend ≤ B.ceiling.at right.cut :=
  (matched.balance balance).affordable_iff

/-- Every actual prefix has a row-by-row match on the other side. -/
theorem ClientMatch.prefixes (matched : ClientMatch A B R commands c c') :
    ∀ {s t}, R s t →
      (∀ left : Prefix A.pricing c s, ∃ right : Prefix B.pricing c' t,
        PrefixMatch A B R commands left right) ∧
      (∀ right : Prefix B.pricing c' t, ∃ left : Prefix A.pricing c s,
        PrefixMatch A B R commands left right) := by
  induction matched with
  | halt pass =>
    intro s t related
    constructor
    · intro left
      cases left with
      | here => exact ⟨.here, .here related⟩
      | verdict => exact ⟨.verdict, .verdict related⟩
    · intro right
      cases right with
      | here => exact ⟨.here, .here related⟩
      | verdict => exact ⟨.verdict, .verdict related⟩
  | act command replies rows _ ih =>
    intro s t related
    have alternatives := rows s t related
    constructor
    · intro left
      cases left with
      | here => exact ⟨.here, .here related⟩
      | stop reason fee paid =>
        obtain ⟨_, _, paid', paired⟩ := alternatives.forward _ _ paid
        cases paired with
        | stop classified fees =>
          exact ⟨.stop _ _ paid', .stop related command replies (.stop classified fees)⟩
      | deliver r successor fee paid tail =>
        obtain ⟨_, _, paid', paired⟩ := alternatives.forward _ _ paid
        cases paired with
        | deliver successors fees =>
          obtain ⟨tail', aligned⟩ := (ih r successors).1 tail
          exact ⟨.deliver (replies r) _ _ paid' tail',
            .deliver related command replies (.deliver successors fees) aligned⟩
    · intro right
      cases right with
      | here => exact ⟨.here, .here related⟩
      | stop reason fee paid =>
        obtain ⟨_, _, paid', paired⟩ := alternatives.backward _ _ paid
        cases paired with
        | stop classified fees =>
          exact ⟨.stop _ _ paid', .stop related command replies (.stop classified fees)⟩
      | deliver r successor fee paid tail =>
        obtain ⟨_, _, paid', paired⟩ := alternatives.backward _ _ paid
        cases paired with
        | deliver successors fees =>
          obtain ⟨tail', aligned⟩ := (ih _ successors).2 tail
          exact ⟨.deliver _ _ _ paid' tail',
            .deliver related command replies (.deliver successors fees) aligned⟩

private theorem Prefix.run_of_ending {p : Pricing I} (path : Prefix p c s) {e : Ending I.Terminal}
    (ending : path.cut.ending = some e) : Runs p c s e path.spend := by
  induction path with
  | here => cases ending
  | verdict =>
    cases ending
    exact ⟨rfl, rfl⟩
  | stop reason fee paid =>
    cases ending
    exact Or.inl ⟨reason, paid, rfl⟩
  | deliver r successor fee paid tail ih =>
    exact Or.inr ⟨r, successor, fee, tail.spend, paid, ih ending, rfl⟩

private theorem run_has_prefix {p : Pricing I} {e : Ending I.Terminal} {k : Nat}
    (run : Runs p c s e k) :
    ∃ path : Prefix p c s, path.spend = k ∧ path.cut.ending = some e := by
  induction c generalizing k with
  | halt pass =>
    obtain ⟨rfl, rfl⟩ := run
    exact ⟨.verdict, rfl, rfl⟩
  | act a branch ih =>
    rcases run with ⟨reason, paid, rfl⟩ | ⟨r, successor, fee, rest, paid, tail, rfl⟩
    · exact ⟨.stop reason _ paid, rfl, rfl⟩
    · obtain ⟨path, rfl, ending⟩ := ih r tail
      exact ⟨.deliver r successor fee paid path, rfl, ending⟩

private theorem Prefix.extends_to_run {p : Pricing I} (path : Prefix p c s) :
    ∃ e k, Runs p c s e k ∧ path.spend ≤ k := by
  induction path with
  | @here _ _ client state =>
    obtain ⟨e, ending⟩ := client.exists_ending state
    obtain ⟨k, run⟩ := (PairedRowSpend.ends_iff_exists_runs p _ _ _).1 ending
    exact ⟨e, k, run, Nat.zero_le _⟩
  | verdict => exact ⟨.verdict _, 0, ⟨rfl, rfl⟩, Nat.le_refl _⟩
  | stop reason fee paid => exact ⟨.source reason, fee, Or.inl ⟨reason, paid, rfl⟩, Nat.le_refl _⟩
  | deliver r successor fee paid tail ih =>
    obtain ⟨e, rest, run, bound⟩ := ih
    exact ⟨e, fee + rest, Or.inr ⟨r, successor, fee, rest, paid, run, rfl⟩,
      Nat.add_le_add_left bound fee⟩

private theorem CutMatch.endings {left : Cut I} {right : Cut J} (matched : CutMatch A B R left right) :
    (∀ e, left.ending = some e → ∃ f, right.ending = some f ∧
      (e.Accepted A.classify ↔ f.Accepted B.classify)) ∧
    (∀ f, right.ending = some f → ∃ e, left.ending = some e ∧
      (e.Accepted A.classify ↔ f.Accepted B.classify)) := by
  cases matched with
  | live => constructor <;> intro _ h <;> cases h
  | verdict => constructor <;> intro _ h <;> cases h <;> exact ⟨_, rfl, Iff.rfl⟩
  | stopped _ classified =>
    have accepts := Iff.of_eq (congrArg (fun pass : Bool => pass = true) classified)
    constructor <;> intro _ h <;> cases h <;> exact ⟨_, rfl, accepts⟩

theorem ClientMatch.endings (matched : ClientMatch A B R commands c c') (related : R s t) :
    (∀ e, c.Ends s e → ∃ f, c'.Ends t f ∧ (e.Accepted A.classify ↔ f.Accepted B.classify)) ∧
    (∀ f, c'.Ends t f → ∃ e, c.Ends s e ∧ (e.Accepted A.classify ↔ f.Accepted B.classify)) := by
  obtain ⟨forward, backward⟩ := matched.prefixes related
  constructor
  · intro e ends
    obtain ⟨k, run⟩ := (PairedRowSpend.ends_iff_exists_runs A.pricing c s e).1 ends
    obtain ⟨left, _, ending⟩ := run_has_prefix run
    obtain ⟨right, pair⟩ := forward left
    obtain ⟨f, ends', classified⟩ := pair.cut.endings.1 e ending
    exact ⟨f, (PairedRowSpend.ends_iff_exists_runs ..).2 ⟨right.spend, right.run_of_ending ends'⟩,
      classified⟩
  · intro f ends
    obtain ⟨k, run⟩ := (PairedRowSpend.ends_iff_exists_runs B.pricing c' t f).1 ends
    obtain ⟨right, _, ending⟩ := run_has_prefix run
    obtain ⟨left, pair⟩ := backward right
    obtain ⟨e, ends', classified⟩ := pair.cut.endings.2 f ending
    exact ⟨e, (PairedRowSpend.ends_iff_exists_runs ..).2 ⟨left.spend, left.run_of_ending ends'⟩,
      classified⟩

def PrefixSafe (p : Pricing I) (ceil : Ceiling I) (client : Client I d v) (history : History I v) :
    Prop :=
  ∀ state past, history state past → ∀ path : Prefix p client state,
    past + path.spend ≤ ceil.at path.cut

private theorem constant_at (cap : Nat) (cut : Cut I) : (Ceiling.constant cap).at cut = cap := by
  cases cut <;> rfl

/-- With a scalar cap, every prefix is affordable exactly when every full run
is affordable. Interface totality supplies an extension of a pending prefix,
and all fees are nonnegative. -/
theorem prefixSafe_constant_iff (p : Pricing I) (client : Client I d v) (history : History I v)
    (cap : Nat) : PrefixSafe p (Ceiling.constant cap) client history ↔ Safe p client history cap := by
  constructor
  · intro safe state past supports e k run
    obtain ⟨path, cost, _⟩ := run_has_prefix run
    simpa only [cost, constant_at] using safe state past supports path
  · intro safe state past supports path
    obtain ⟨e, k, run, bound⟩ := path.extends_to_run
    rw [constant_at]
    exact Nat.le_trans (Nat.add_le_add_left bound past) (safe state past supports e k run)

/-- Coverage pairs obligations within one support independently of the others. -/
def Covers {S : Type i} {T : Type j} (rel : S → T → Prop) (left : S → Prop) (right : T → Prop) :
    Prop :=
  (∀ s, left s → ∃ t, right t ∧ rel s t) ∧ (∀ t, right t → ∃ s, left s ∧ rel s t)

def HistoryCovers (rel : I.State v → Nat → J.State w → Nat → Prop)
    (left : History I v) (right : History J w) : Prop :=
  Covers (fun (s : I.State v × Nat) (t : J.State w × Nat) => rel s.1 s.2 t.1 t.2)
    (fun s => left s.1 s.2) (fun t => right t.1 t.2)

structure Goal (I : Interface.{i}) (v : I.View) where
  positive : I.State v → Prop
  negative : I.State v → Prop
  history : History I v

def Goal.Fits (A : Observation I) (g : Goal I v) (c : Client I d v) : Prop :=
  AffineProbeBudget.Signed A.classify c g.positive g.negative ∧
    PrefixSafe A.pricing A.ceiling c g.history

structure GoalCoverage (A : Observation I) (B : Observation J) (R : StateRel I J)
    (c : Client I d v) (c' : Client J d w) (g : Goal I v) (g' : Goal J w) : Prop where
  positive : Covers (@R v w) g.positive g'.positive
  negative : Covers (@R v w) g.negative g'.negative
  history : HistoryCovers (fun s k t l =>
    R s t ∧ Balanced k (A.ceiling.live c s) l (B.ceiling.live c' t)) g.history g'.history

theorem ClientMatch.signed_iff (matched : ClientMatch A B R commands c c')
    {P N : I.State v → Prop} {P' N' : J.State w → Prop}
    (positiveCovered : Covers (@R v w) P P') (negativeCovered : Covers (@R v w) N N') :
    AffineProbeBudget.Signed A.classify c P N ↔ AffineProbeBudget.Signed B.classify c' P' N' := by
  constructor
  · rintro ⟨positive, negative⟩
    constructor
    · intro t present f ends
      obtain ⟨s, covered, related⟩ := positiveCovered.2 t present
      obtain ⟨e, original, same⟩ := (matched.endings related).2 f ends
      exact same.1 (positive s covered e original)
    · intro t present
      obtain ⟨s, covered, related⟩ := negativeCovered.2 t present
      obtain ⟨e, ends, rejected⟩ := negative s covered
      obtain ⟨f, lifted, same⟩ := (matched.endings related).1 e ends
      exact ⟨f, lifted, fun accepted => rejected (same.2 accepted)⟩
  · rintro ⟨positive, negative⟩
    constructor
    · intro s present e ends
      obtain ⟨t, covered, related⟩ := positiveCovered.1 s present
      obtain ⟨f, lifted, same⟩ := (matched.endings related).1 e ends
      exact same.2 (positive t covered f lifted)
    · intro s present
      obtain ⟨t, covered, related⟩ := negativeCovered.1 s present
      obtain ⟨f, ends, rejected⟩ := negative t covered
      obtain ⟨e, original, same⟩ := (matched.endings related).2 f ends
      exact ⟨e, original, fun accepted => rejected (same.1 accepted)⟩

theorem ClientMatch.prefixSafe_iff (matched : ClientMatch A B R commands c c')
    {H : History I v} {H' : History J w}
    (covered : HistoryCovers (fun s k t l =>
      R s t ∧ Balanced k (A.ceiling.live c s) l (B.ceiling.live c' t)) H H') :
    PrefixSafe A.pricing A.ceiling c H ↔ PrefixSafe B.pricing B.ceiling c' H' := by
  constructor
  · intro safe t l present right
    obtain ⟨⟨s, k⟩, supports, related, balance⟩ := covered.2 (t, l) present
    obtain ⟨left, pair⟩ := (matched.prefixes related).2 right
    exact (pair.affordable_iff balance).1 (safe s k supports left)
  · intro safe s k present left
    obtain ⟨⟨t, l⟩, supports, related, balance⟩ := covered.1 (s, k) present
    obtain ⟨right, pair⟩ := (matched.prefixes related).1 left
    exact (pair.affordable_iff balance).2 (safe t l supports right)

/-- The same supplied client pair serves the three independently covered goal supports. -/
theorem ClientMatch.fits_iff (matched : ClientMatch A B R commands c c')
    {g : Goal I v} {g' : Goal J w} (covered : GoalCoverage A B R c c' g g') :
    g.Fits A c ↔ g'.Fits B c' :=
  and_congr (matched.signed_iff covered.positive covered.negative)
    (matched.prefixSafe_iff covered.history)

def Goal.ofScalar {cap : Nat} (g : PairedRowBudget.Goal I cap v) : Goal I v :=
  ⟨(· ∈ g.positive), (· ∈ g.negative), g.peaks.history⟩

theorem Goal.fits_ofScalar_iff {cap : Nat} (g : PairedRowBudget.Goal I cap v)
    (p : Pricing I) (conv : I.Terminal → Bool) (client : Client I d v) :
    (Goal.ofScalar g).Fits (Observation.scalar p conv cap) client ↔ g.Fits p conv client :=
  and_congr Iff.rfl (prefixSafe_constant_iff p client g.peaks.history cap)

theorem ClientMatch.fits_scalar_iff {cap cap' : Nat} {p : Pricing I} {p' : Pricing J}
    {conv : I.Terminal → Bool} {conv' : J.Terminal → Bool}
    (matched : ClientMatch (Observation.scalar p conv cap) (Observation.scalar p' conv' cap')
      R commands c c')
    {g : PairedRowBudget.Goal I cap v} {g' : PairedRowBudget.Goal J cap' w}
    (covered : GoalCoverage (Observation.scalar p conv cap) (Observation.scalar p' conv' cap')
      R c c' (Goal.ofScalar g) (Goal.ofScalar g')) :
    g.Fits p conv c ↔ g'.Fits p' conv' c' :=
  ((Goal.fits_ofScalar_iff g p conv c).symm.trans (matched.fits_iff covered)).trans
    (Goal.fits_ofScalar_iff g' p' conv' c')

theorem balanced_shift_iff (past past' cap shift : Nat) :
    Balanced past cap past' (cap + shift) ↔ past' = past + shift := by
  change (past' + cap = past + (cap + shift)) ↔ past' = past + shift
  constructor
  · intro balance
    exact Nat.add_right_cancel (balance.trans (by ac_rfl))
  · intro shifted
    rw [shifted]
    ac_rfl

/-- On constant ceilings, the local fee premise means equal fees.
An upward shift of the cap uses the same shift at each paired starting amount. -/
theorem ClientMatch.fits_shift_iff {cap shift : Nat} {p : Pricing I} {p' : Pricing J}
    {conv : I.Terminal → Bool} {conv' : J.Terminal → Bool}
    (matched : ClientMatch (Observation.scalar p conv cap) (Observation.scalar p' conv' (cap + shift))
      R commands c c')
    {g : PairedRowBudget.Goal I cap v} {g' : PairedRowBudget.Goal J (cap + shift) w}
    (positiveCovered : Covers (@R v w) (· ∈ g.positive) (· ∈ g'.positive))
    (negativeCovered : Covers (@R v w) (· ∈ g.negative) (· ∈ g'.negative))
    (historyCovered : HistoryCovers (fun s past t past' => R s t ∧ past' = past + shift)
      g.peaks.history g'.peaks.history) :
    g.Fits p conv c ↔ g'.Fits p' conv' c' := by
  apply matched.fits_scalar_iff
  refine ⟨positiveCovered, negativeCovered, ?_⟩
  simpa only [Goal.ofScalar, Observation.scalar, Ceiling.constant, balanced_shift_iff]
    using historyCovered

end Minerva.Transition.PricedClientTransport

/-- info: 'Minerva.Transition.PricedClientTransport.Balanced.affordable_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.PricedClientTransport.Balanced.affordable_iff

/-- info: 'Minerva.Transition.PricedClientTransport.FeeBalance.advance' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PricedClientTransport.FeeBalance.advance

/-- info: 'Minerva.Transition.PricedClientTransport.feeBalance_constant_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PricedClientTransport.feeBalance_constant_iff

/-- info: 'Minerva.Transition.PricedClientTransport.PrefixMatch.cut' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PricedClientTransport.PrefixMatch.cut

/-- info: 'Minerva.Transition.PricedClientTransport.PrefixMatch.balance' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PricedClientTransport.PrefixMatch.balance

/-- info: 'Minerva.Transition.PricedClientTransport.PrefixMatch.affordable_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PricedClientTransport.PrefixMatch.affordable_iff

/-- info: 'Minerva.Transition.PricedClientTransport.ClientMatch.prefixes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PricedClientTransport.ClientMatch.prefixes

/-- info: 'Minerva.Transition.PricedClientTransport.ClientMatch.endings' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PricedClientTransport.ClientMatch.endings

/-- info: 'Minerva.Transition.PricedClientTransport.prefixSafe_constant_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.PricedClientTransport.prefixSafe_constant_iff

/-- info: 'Minerva.Transition.PricedClientTransport.ClientMatch.signed_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PricedClientTransport.ClientMatch.signed_iff

/-- info: 'Minerva.Transition.PricedClientTransport.ClientMatch.prefixSafe_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PricedClientTransport.ClientMatch.prefixSafe_iff

/-- info: 'Minerva.Transition.PricedClientTransport.ClientMatch.fits_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PricedClientTransport.ClientMatch.fits_iff

/-- info: 'Minerva.Transition.PricedClientTransport.Goal.fits_ofScalar_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PricedClientTransport.Goal.fits_ofScalar_iff

/-- info: 'Minerva.Transition.PricedClientTransport.ClientMatch.fits_scalar_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PricedClientTransport.ClientMatch.fits_scalar_iff

/-- info: 'Minerva.Transition.PricedClientTransport.balanced_shift_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PricedClientTransport.balanced_shift_iff

/-- info: 'Minerva.Transition.PricedClientTransport.ClientMatch.fits_shift_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PricedClientTransport.ClientMatch.fits_shift_iff
