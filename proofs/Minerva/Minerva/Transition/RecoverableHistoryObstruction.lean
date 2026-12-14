import Minerva.Transition.PairedRowSpend

set_option autoImplicit false

/-!
# Recoverable FIFO obstructs finite exact quotients

An endpoint has one current renewal right, one reusable recovery receipt and one
result location. Renewal consumes the current invocation, installs its sole
replacement in place and appends the former generation to a private FIFO.
Recover takes the oldest stale
generation, or the current one when the queue is empty, and overwrites the
result. Renew and Recover return Unit and cost one. Compare costs zero, is
typed only at an occupied result and exposes only equality with the current
generation. Renewal preserves the stored result. There are no other calls or
source endings. The successor of each call is the provider's only actual row.

Monotone generation numbers implement fresh private names. The FIFO and result
contain equality names alone. The command type gives clients access to the
invocation, receipt and result locations, whose contents the provider manages.
-/

namespace Minerva.Transition.RecoverableHistoryObstruction

open Minerva.Transition.TypedExitTesting (Interface Client Ending)
open Minerva.Transition.PairedRowSpend

universe u

inductive Command : Bool → Type where
  | renew {occupied : Bool} : Command occupied
  | recover {occupied : Bool} : Command occupied
  | compare : Command true

def Response {occupied : Bool} : Command occupied → Type
  | .renew | .recover => Unit
  | .compare => Bool

def next {occupied : Bool} {a : Command occupied} (_ : Response a) : Bool :=
  match a with
  | .renew => occupied
  | .recover | .compare => true

inductive Slot (current : Nat) : Bool → Type where
  | empty : Slot current false
  | hold (name : Nat) (issued : name ≤ current) : Slot current true

structure State (occupied : Bool) where
  current : Nat
  queue : List Nat
  stale : ∀ n ∈ queue, n < current
  unique : queue.Nodup
  slot : Slot current occupied

namespace State

variable {occupied : Bool}

def renew (s : State occupied) : State occupied where
  current := s.current + 1
  queue := s.queue ++ [s.current]
  stale := by
    intro n mem
    rcases List.mem_append.1 mem with old | added
    · exact Nat.lt_succ_of_lt (s.stale n old)
    · obtain rfl : n = s.current := List.mem_singleton.1 added
      exact Nat.lt_succ_self _
  unique := by
    refine List.nodup_append.2 ⟨s.unique, by simp, ?_⟩
    intro old mem n added
    obtain rfl : n = s.current := List.mem_singleton.1 added
    exact Nat.ne_of_lt (s.stale old mem)
  slot :=
    match s.slot with
    | .empty => .empty
    | .hold name issued => .hold name (Nat.le_succ_of_le issued)

def recover (s : State occupied) : State true :=
  match head : s.queue with
  | [] => ⟨s.current, [], by simp, by simp, .hold s.current (Nat.le_refl _)⟩
  | n :: tail =>
      ⟨s.current, tail, fun k mem => s.stale k (head ▸ List.mem_cons_of_mem n mem),
        (List.nodup_cons.1 (head ▸ s.unique)).2,
        .hold n (Nat.le_of_lt (s.stale n (head ▸ List.mem_cons_self)))⟩

/-- The equality exposed by Compare when its result location is occupied. -/
def slotEqual (s : State occupied) : Bool :=
  match s.slot with
  | .empty => false
  | .hold name _ => decide (name = s.current)

private theorem empty_equal (s : State false) : s.slotEqual = false := by
  unfold slotEqual
  cases s.slot
  rfl

private theorem renew_length (s : State occupied) :
    s.renew.queue.length = s.queue.length + 1 := by
  simp [renew]

private theorem renew_equal (s : State occupied) : s.renew.slotEqual = false := by
  unfold renew slotEqual
  cases s.slot with
  | empty => rfl
  | hold name issued =>
    exact decide_eq_false (Nat.ne_of_lt (Nat.lt_succ_of_le issued))

private theorem recover_length (s : State occupied) :
    s.recover.queue.length = s.queue.length - 1 := by
  unfold recover
  split <;> simp_all

private theorem recover_equal (s : State occupied) :
    s.recover.slotEqual = decide (s.queue.length = 0) := by
  unfold recover
  split
  · simp_all [slotEqual]
  · rename_i n tail head
    have stale := s.stale n (head ▸ List.mem_cons_self)
    simp [slotEqual, head, Nat.ne_of_lt stale]

end State

private def step {occupied : Bool} (s : State occupied) :
    (a : Command occupied) → Σ r : Response a, State (next r)
  | .renew => ⟨(), s.renew⟩
  | .recover => ⟨(), s.recover⟩
  | .compare => ⟨s.slotEqual, s⟩

def model : Interface where
  View := Bool
  State := State
  Command := Command
  Response := Response
  next := next
  Terminal := Empty
  row s a result := result = .inl (step s a)
  total s a := ⟨.inl (step s a), rfl⟩

def fee {occupied : Bool} : Command occupied → Nat
  | .renew | .recover => 1
  | .compare => 0

def pricing : Pricing model := uniform (fun {_} a => fee a)

def root : Nat → State false
  | 0 => ⟨0, [], by simp, by simp, .empty⟩
  | k + 1 => (root k).renew

/-- Every next root is reached by the actual unit-priced renewal row. -/
theorem root_renew (k : Nat) :
    pricing.priced (root k) .renew (.inl ⟨(), root (k + 1)⟩) 1 :=
  ⟨rfl, rfl⟩

theorem root_length (k : Nat) : (root k).queue.length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [root, State.renew_length, ih]

variable {v : Bool} {d : Nat}

private theorem runs_act (s : State v) (a : Command v)
    (branch : (r : Response a) → Client model d (next r)) (e : Ending Empty) (spent : Nat) :
    Runs pricing (.act a branch) s e spent ↔
      ∃ rest, Runs pricing (branch (step s a).1) (step s a).2 e rest ∧
        spent = fee a + rest := by
  constructor
  · rintro (⟨reason, _, _⟩ | ⟨r, t, inc, rest, ⟨row, paid⟩, tail, sum⟩)
    · exact reason.elim
    · have pair : Sigma.mk r t = step s a := Sum.inl.inj row
      refine ⟨rest, ?_, sum.trans (congrArg (· + rest) paid)⟩
      rw [← pair]
      exact tail
  · rintro ⟨rest, tail, sum⟩
    exact Or.inr ⟨(step s a).1, (step s a).2, fee a, rest, ⟨rfl, rfl⟩, tail, sum⟩

/-- Recover k+1 times, overwriting the same slot, then issue one Compare. -/
def separator : (k : Nat) → {v : Bool} → Client model (k + 2) v
  | 0, _ => .act .recover fun _ => .act .compare fun equal => .halt equal
  | k + 1, _ => .act .recover fun _ => separator k

/-- Every execution uses k+1 unit-priced recovery rows. Its only verdict
reports whether the selected recovery reached the current generation. -/
theorem separator_runs (k : Nat) (s : State v) (e : Ending Empty) (spent : Nat) :
    Runs pricing (separator k) s e spent ↔
      e = .verdict (decide (s.queue.length ≤ k)) ∧ spent = k + 1 := by
  induction k generalizing v spent with
  | zero =>
    rw [separator, runs_act]
    change (∃ rest,
      Runs pricing (.act .compare fun equal => .halt equal) s.recover e rest ∧
      spent = 1 + rest) ↔ _
    simp only [runs_act, step, fee]
    change (∃ rest, (∃ remaining, (e = .verdict s.recover.slotEqual ∧ remaining = 0) ∧
      rest = 0 + remaining) ∧ spent = 1 + rest) ↔ _
    simp [State.recover_equal]
  | succ k ih =>
    have le (length : Nat) : length - 1 ≤ k ↔ length ≤ k + 1 := by omega
    simp only [separator, runs_act, step, fee]
    constructor
    · rintro ⟨rest, run, rfl⟩
      obtain ⟨verdict, rfl⟩ := (ih s.recover rest).1 run
      exact ⟨by simpa only [State.recover_length, le] using verdict, Nat.add_comm 1 (k + 1)⟩
    · rintro ⟨verdict, rfl⟩
      refine ⟨k + 1, (ih s.recover _).2 ⟨?_, rfl⟩, Nat.add_comm (k + 1) 1⟩
      simpa only [State.recover_length, le] using verdict

theorem separator_at_roots {k m : Nat} (less : k < m) (e : Ending Empty) (spent : Nat) :
    (Runs pricing (separator k) (root k) e spent ↔ e = .verdict true ∧ spent = k + 1) ∧
    (Runs pricing (separator k) (root m) e spent ↔ e = .verdict false ∧ spent = k + 1) := by
  simp only [separator_runs, root_length, decide_eq_true (Nat.le_refl k),
    decide_eq_false (Nat.not_le_of_gt less), iff_self, and_self]

/-- The verdict is the entire ending support and k+1 is the attained maximum
spend. Exactly the budgets at or above k+1 admit this client. -/
theorem separator_observations (k : Nat) (s : State v) :
    (∀ e, (separator k).Ends s e ↔ e = .verdict (decide (s.queue.length ≤ k))) ∧
      (∀ b, Safe pricing (separator k) (initial (· = s)) b ↔ k + 1 ≤ b) := by
  constructor
  · intro e
    rw [ends_iff_exists_runs]
    constructor
    · rintro ⟨spent, run⟩
      exact ((separator_runs k s e spent).1 run).1
    · intro verdict
      exact ⟨k + 1, (separator_runs k s e _).2 ⟨verdict, rfl⟩⟩
  · intro b
    rw [safe_initial_iff]
    constructor
    · intro safe
      exact safe s rfl _ _ ((separator_runs k s _ _).2 ⟨rfl, rfl⟩)
    · intro enough t same e spent run
      subst t
      rw [((separator_runs k s e spent).1 run).2]
      exact enough

/-- A future Compare can read the result only at positive depth. A queue
length difference can matter only after enough Recover calls and a Compare. -/
private structure Related (depth : Nat) (s t : State v) : Prop where
  slot : 0 < depth → s.slotEqual = t.slotEqual
  queue : s.queue.length = t.queue.length ∨
    (depth ≤ s.queue.length + 1 ∧ depth ≤ t.queue.length + 1)

private theorem Related.drop {s t : State v} (h : Related (d + 1) s t) : Related d s t := by
  refine ⟨fun _ => h.slot (Nat.zero_lt_succ d), h.queue.imp_right ?_⟩
  rintro ⟨left, right⟩
  exact ⟨by omega, by omega⟩

private theorem Related.renew {s t : State v} (h : Related (d + 1) s t) :
    Related d s.renew t.renew := by
  constructor
  · intro _
    rw [State.renew_equal, State.renew_equal]
  · rw [State.renew_length, State.renew_length]
    rcases h.queue with same | ⟨left, right⟩
    · exact Or.inl (congrArg (· + 1) same)
    · exact Or.inr ⟨by omega, by omega⟩

private theorem Related.recover {s t : State v} (h : Related (d + 1) s t) :
    Related d s.recover t.recover := by
  constructor
  · intro positive
    rw [State.recover_equal, State.recover_equal]
    rcases h.queue with same | ⟨left, right⟩
    · rw [same]
    · rw [decide_eq_false (by omega : ¬ s.queue.length = 0),
        decide_eq_false (by omega : ¬ t.queue.length = 0)]
  · rw [State.recover_length, State.recover_length]
    rcases h.queue with same | ⟨left, right⟩
    · exact Or.inl (congrArg (· - 1) same)
    · exact Or.inr ⟨by omega, by omega⟩

private theorem related_runs {view : model.View} (c : Client model d view) (e : Ending Empty)
    (spent : Nat) :
    ∀ {s t : model.State view}, Related d s t →
      (Runs pricing c s e spent ↔ Runs pricing c t e spent) := by
  induction c generalizing spent with
  | halt _ => intros; rfl
  | @act depth view a branch ih =>
    intro s t h
    rw [runs_act, runs_act]
    cases a <;> simp only [step]
    · exact exists_congr fun rest => and_congr (ih () rest h.renew) Iff.rfl
    · exact exists_congr fun rest => and_congr (ih () rest h.recover) Iff.rfl
    · change State true at s t
      have equal := h.slot (Nat.zero_lt_succ depth)
      rw [equal]
      exact exists_congr fun rest => and_congr (ih t.slotEqual rest h.drop) Iff.rfl

/-- Concrete FIFO behavior factors through the private queue length and the
result's equality bit. This preserves every exact priced run in the public view. -/
theorem runs_agree_of_summary (c : Client model d v) {s t : State v}
    (length : s.queue.length = t.queue.length) (equal : s.slotEqual = t.slotEqual)
    (e : Ending Empty) (spent : Nat) :
    Runs pricing c s e spent ↔ Runs pricing c t e spent :=
  related_runs c e spent ⟨fun _ => equal, Or.inl length⟩

/-- Even clients that renew and branch on Compare cannot distinguish the roots
at depth at most k+1. Together with separator_at_roots this gives minimum
separator depth k+2, counting Recover, Compare and Renew as one call each. -/
theorem short_clients_agree {k m : Nat} (less : k < m) (bound : d ≤ k + 1)
    (c : Client model d false) (e : Ending Empty) (spent : Nat) :
    Runs pricing c (root k) e spent ↔ Runs pricing c (root m) e spent := by
  apply related_runs
  refine ⟨fun _ => ?_, Or.inr ⟨?_, ?_⟩⟩
  · rw [State.empty_equal, State.empty_equal]
  · rw [root_length]
    exact bound
  · rw [root_length]
    omega

/-- Contextual agreement compares exact ending support and every all-run budget,
the same observations as PairedRowObservation.Match.observations. -/
def Contextual (s t : State false) : Prop :=
  ∀ (d : Nat) (c : Client model d false),
    (∀ e, c.Ends s e ↔ c.Ends t e) ∧
      (∀ b, Safe pricing c (initial (· = s)) b ↔ Safe pricing c (initial (· = t)) b)

theorem roots_distinct {k m : Nat} (less : k < m) : ¬ Contextual (root k) (root m) := by
  intro agreement
  have pass : (separator k).Ends (root k) (.verdict true) :=
    (ends_iff_exists_runs ..).2 ⟨k + 1, (separator_at_roots less _ _).1.2 ⟨rfl, rfl⟩⟩
  have ends := ((agreement _ (separator k)).1 _).1 pass
  obtain ⟨spent, run⟩ := (ends_iff_exists_runs ..).1 ends
  cases ((separator_at_roots less _ spent).2.1 run).1

/-- A finite class map cannot preserve exact typed-client observations of
the reachable empty-slot roots, even without a converse condition. -/
theorem no_finite_exact_quotient {Class : Type u} [Finite Class]
    (classify : State false → Class)
    (sound : ∀ k m, classify (root k) = classify (root m) → Contextual (root k) (root m)) :
    False := by
  apply not_injective_infinite_finite (classify ∘ root)
  intro k m same
  rcases Nat.lt_trichotomy k m with less | equal | greater
  · exact (roots_distinct less (sound _ _ same)).elim
  · exact equal
  · exact (roots_distinct greater (sound _ _ same.symm)).elim

example :
    Runs pricing (separator 0) (root 0) (.verdict true) 1 ∧
    Runs pricing (separator 0) (root 1) (.verdict false) 1 :=
  ⟨(separator_at_roots (by decide : 0 < 1) _ _).1.2 ⟨rfl, rfl⟩,
    (separator_at_roots (by decide : 0 < 1) _ _).2.2 ⟨rfl, rfl⟩⟩

example :
    Runs pricing (separator 1) (root 1) (.verdict true) 2 ∧
    Runs pricing (separator 1) (root 3) (.verdict false) 2 :=
  ⟨(separator_at_roots (by decide : 1 < 3) _ _).1.2 ⟨rfl, rfl⟩,
    (separator_at_roots (by decide : 1 < 3) _ _).2.2 ⟨rfl, rfl⟩⟩

/-- Renewal stales the previously recovered result and preserves its occupancy. -/
example :
    Runs pricing (show Client model 3 false from
      .act .recover fun _ => .act .renew fun _ => .act .compare fun equal => .halt equal)
      (root 0) (.verdict false) 2 := by
  apply (runs_act ..).2
  refine ⟨1, ?_, rfl⟩
  apply (runs_act ..).2
  refine ⟨0, ?_, rfl⟩
  apply (runs_act ..).2
  exact ⟨0, ⟨rfl, rfl⟩, rfl⟩

namespace GenerationFee

/-!
The provider retains only a private natural number. Its single deterministic
Probe returns Unit, leaves the state fixed and charges that number. There are
no names, slots, histories, source endings or additional commands.
-/

def model : Interface where
  View := Unit
  State _ := Nat
  Command _ := Unit
  Response _ := Unit
  next _ := ()
  Terminal := Empty
  row generation _ result := result = .inl ⟨(), generation⟩
  total generation _ := ⟨.inl ⟨(), generation⟩, rfl⟩

def pricing : Pricing model where
  priced generation call result spent := model.row generation call result ∧ spent = generation
  project generation _ _ :=
    ⟨fun row => ⟨generation, row, rfl⟩, fun ⟨_, row, _⟩ => row⟩

def probe : Client model 1 () := .act () fun _ => .halt true

theorem probe_runs (generation : Nat) (e : Ending Empty) (spent : Nat) :
    Runs pricing probe generation e spent ↔ e = .verdict true ∧ spent = generation := by
  constructor
  · rintro (⟨reason, _, _⟩ | ⟨_, _, _, _, ⟨_, rfl⟩, ⟨verdict, rfl⟩, rfl⟩)
    · exact reason.elim
    · exact ⟨verdict, Nat.add_zero _⟩
  · rintro ⟨verdict, paid⟩
    subst e
    subst spent
    exact Or.inr ⟨(), generation, generation, 0, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
      (Nat.add_zero _).symm⟩

theorem probe_budget (generation budget : Nat) :
    Safe pricing probe (initial (· = generation)) budget ↔ generation ≤ budget := by
  rw [safe_initial_iff]
  constructor
  · intro safe
    exact safe generation rfl _ _ ((probe_runs generation _ _).2 ⟨rfl, rfl⟩)
  · intro enough g same e spent run
    subst g
    rw [((probe_runs generation e spent).1 run).2]
    exact enough

/-- Preserving only the budgets of one typed client already rules out a finite
class map in the name-free generation fee model. -/
theorem no_finite_exact_quotient {Class : Type u} [Finite Class] (classify : Nat → Class)
    (sound : ∀ g h, classify g = classify h → ∀ budget,
      Safe pricing probe (initial (· = g)) budget ↔ Safe pricing probe (initial (· = h)) budget) :
    False := by
  apply not_injective_infinite_finite classify
  intro g h same
  have agree (budget : Nat) : g ≤ budget ↔ h ≤ budget := by
    simpa only [probe_budget] using sound g h same budget
  exact Nat.le_antisymm ((agree h).2 (Nat.le_refl _)) ((agree g).1 (Nat.le_refl _))

example :
    Runs pricing probe (2 : Nat) (.verdict true) 2 ∧ Runs pricing probe (7 : Nat) (.verdict true) 7 :=
  ⟨(probe_runs 2 _ _).2 ⟨rfl, rfl⟩, (probe_runs 7 _ _).2 ⟨rfl, rfl⟩⟩

end GenerationFee

end Minerva.Transition.RecoverableHistoryObstruction

/-- info: 'Minerva.Transition.RecoverableHistoryObstruction.root_renew' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.RecoverableHistoryObstruction.root_renew

/-- info: 'Minerva.Transition.RecoverableHistoryObstruction.root_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.RecoverableHistoryObstruction.root_length

/-- info: 'Minerva.Transition.RecoverableHistoryObstruction.separator_runs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.RecoverableHistoryObstruction.separator_runs

/-- info: 'Minerva.Transition.RecoverableHistoryObstruction.separator_at_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.RecoverableHistoryObstruction.separator_at_roots

/-- info: 'Minerva.Transition.RecoverableHistoryObstruction.separator_observations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.RecoverableHistoryObstruction.separator_observations

/-- info: 'Minerva.Transition.RecoverableHistoryObstruction.runs_agree_of_summary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.RecoverableHistoryObstruction.runs_agree_of_summary

/-- info: 'Minerva.Transition.RecoverableHistoryObstruction.short_clients_agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.RecoverableHistoryObstruction.short_clients_agree

/-- info: 'Minerva.Transition.RecoverableHistoryObstruction.roots_distinct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.RecoverableHistoryObstruction.roots_distinct

/-- info: 'Minerva.Transition.RecoverableHistoryObstruction.no_finite_exact_quotient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.RecoverableHistoryObstruction.no_finite_exact_quotient

/-- info: 'Minerva.Transition.RecoverableHistoryObstruction.GenerationFee.probe_runs' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.RecoverableHistoryObstruction.GenerationFee.probe_runs

/-- info: 'Minerva.Transition.RecoverableHistoryObstruction.GenerationFee.probe_budget' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.RecoverableHistoryObstruction.GenerationFee.probe_budget

/-- info: 'Minerva.Transition.RecoverableHistoryObstruction.GenerationFee.no_finite_exact_quotient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.RecoverableHistoryObstruction.GenerationFee.no_finite_exact_quotient
