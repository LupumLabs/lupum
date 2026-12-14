import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Fintype.EquivFin
import Minerva.Transition.BoundedNameTransport
import Minerva.Transition.PairedRowObservation

set_option autoImplicit false

/-! History erasure for closed typed calls. A row schema selects its reply,
charge, next data and a simultaneous slot update. Actual allocators supply
their own fresh choices. The exactness premises quantify over all states in
each view, including reached states with the updated private history. -/

namespace Minerva.Transition.FreshHistoryErasure

open Minerva.Transition.BoundedNameTransport
open Minerva.Transition.TypedExitTesting (Interface Client)
open Minerva.Transition.PairedRowSpend (Pricing Safe initial)
open Minerva.Transition.PairedRowObservation (Match)

universe u i d
variable {A : Type u} {n m : Nat}

/-- Observer allocation checks only the joint layout. Global allocation uses
its own finite issued set, including discarded names. -/
inductive Memory (A : Type u) where
  | observer
  | global (issued : Finset A)

def Memory.Covers (h : Memory A) (x : Layout n A) : Prop :=
  match h with
  | .observer => True
  | .global issued => ∀ a, Retained x a → a ∈ issued

def Memory.Fresh (h : Memory A) (x : Layout n A) (a : A) : Prop :=
  match h with
  | .observer => ¬ Retained x a
  | .global issued => a ∉ issued

theorem Memory.fresh_not_retained {h : Memory A} {x : Layout n A} {a : A}
    (hc : h.Covers x) (hf : h.Fresh x a) : ¬ Retained x a := by
  cases h with
  | observer => exact hf
  | global issued => exact fun ha => hf (hc a ha)

def Memory.record [DecidableEq A] (h : Memory A) (a : A) : Memory A :=
  match h with
  | .observer => .observer
  | .global issued => .global (insert a issued)

/-- A finite private history always leaves a candidate on an infinite supply.
Realization of an enabled paid row is a separate condition on the allocator. -/
theorem Memory.exists_fresh [Infinite A] [DecidableEq A] (h : Memory A) (x : Layout n A) :
    ∃ a, h.Fresh x a := by
  cases h with
  | global issued => exact Infinite.exists_notMem_finset issued
  | observer =>
    let fallback : A := Classical.ofNonempty
    obtain ⟨a, fresh⟩ := Infinite.exists_notMem_finset (Finset.univ.image fun i => (x i).getD fallback)
    refine ⟨a, fun ⟨i, hi⟩ => fresh (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩)⟩
    simp [hi]

/-- Sources can clear or copy old slots. An issuance adds one fresh binder
before writeback. Retained public and provider positions share its scope. -/
inductive Update (n m : Nat) where
  | reuse (slots : Fin m → Option (Fin n))
  | issue (slots : Fin m → Option (Fin (n+1)))

def Update.Effect [DecidableEq A] (q : Update n m) (x : Layout n A) (h : Memory A)
    (x' : Layout m A) (h' : Memory A) : Prop :=
  match q with
  | .reuse slots => x' = write slots x ∧ h' = h
  | .issue slots => ∃ a, h.Fresh x a ∧ x' = write slots (bind a x) ∧ h' = h.record a

private theorem Update.observer_witness_of_fresh [DecidableEq A] (q : Update n m) (x : Layout n A)
    (available : ∃ a, ¬ Retained x a) :
    ∃ x', q.Effect x .observer x' .observer := by
  cases q with
  | reuse slots => exact ⟨_, rfl, rfl⟩
  | issue slots =>
    obtain ⟨a, fresh⟩ := available
    exact ⟨_, a, fresh, rfl, rfl⟩

theorem Update.observer_witness [Infinite A] [DecidableEq A] (q : Update n m) (x : Layout n A) :
    ∃ x', q.Effect x .observer x' .observer :=
  q.observer_witness_of_fresh x (Memory.observer.exists_fresh x)

/-- The actual two allocations may be chosen by unrelated policies on different
atom types and different histories. Their restricted binder graph suffices. -/
theorem Update.transport {B : Type*} [DecidableEq A] [DecidableEq B] (q : Update n m)
    {x : Layout n A} {y : Layout n B} {x' : Layout m A} {y' : Layout m B}
    {h h' : Memory A} {g g' : Memory B}
    (related : Transport x y) (hc : h.Covers x) (gc : g.Covers y)
    (xe : q.Effect x h x' h') (ye : q.Effect y g y' g') : Transport x' y' := by
  cases q with
  | reuse slots =>
    obtain ⟨rfl, rfl⟩ := xe
    obtain ⟨rfl, rfl⟩ := ye
    exact related.write slots
  | issue slots =>
    obtain ⟨a, ha, rfl, rfl⟩ := xe
    obtain ⟨b, hb, rfl, rfl⟩ := ye
    exact (related.bind (h.fresh_not_retained hc ha) (g.fresh_not_retained gc hb)).write slots

/-- Arbitrary other private state is allowed. Each actual state supplies the
complete recoverable layout, a data summary and its own allocation mode. -/
structure Projection (I : Interface.{i}) (A : Type u) where
  width : I.View → Nat
  Data : I.View → Type d
  summary : {v : I.View} → I.State v → Data v
  names : {v : I.View} → I.State v → Layout (width v) A
  history : {v : I.View} → I.State v → Memory A
  covers : ∀ {v} (s : I.State v), (history s).Covers (names s)

variable {I : Interface.{i}} [DecidableEq A] (P : Projection I A)

def Projection.key {v : I.View} (s : I.State v) : P.Data v × Code (P.width v) :=
  (P.summary s, code (P.names s))

omit [DecidableEq A] in
theorem Projection.key_finite (v : I.View) [Fintype (P.Data v)] :
    Finite (P.Data v × Code (P.width v)) := inferInstance

omit [DecidableEq A] in
theorem Projection.keySpace_finite [Finite I.View] [∀ v : I.View, Fintype (P.Data v)] :
    Finite (Σ v : I.View, P.Data v × Code (P.width v)) := by
  letI (v : I.View) := P.key_finite v
  infer_instance

/-- Only the retained code and the declared data enter schema availability.
The reply, entire slot update and next data stay paired with this row's fee. -/
structure Schemas where
  continuing : {v : I.View} → (a : I.Command v) → (r : I.Response a) →
    (P.Data v × Code (P.width v)) → P.Data (I.next r) →
    Update (P.width v) (P.width (I.next r)) → Nat → Prop
  terminal : {v : I.View} → I.Command v → (P.Data v × Code (P.width v)) →
    I.Terminal → Nat → Prop

variable {P} (S : Schemas P) (p : Pricing I)

/-- Soundness describes each actual continuing row. Realization returns a row
from this particular source, with that very fee, summary and writeback. It
only needs one actual binder per enabled schema. -/
structure Exact : Prop where
  sound : ∀ {v} {s : I.State v} {a : I.Command v} {r : I.Response a}
    {s' : I.State (I.next r)} {fee}, p.priced s a (.inl ⟨r, s'⟩) fee →
      ∃ q, S.continuing a r (P.key s) (P.summary s') q fee ∧
        q.Effect (P.names s) (P.history s) (P.names s') (P.history s')
  realize : ∀ {v} (s : I.State v) {a : I.Command v} {r : I.Response a} {data q fee},
    S.continuing a r (P.key s) data q fee →
      ∃ s' : I.State (I.next r), p.priced s a (.inl ⟨r, s'⟩) fee ∧
        P.summary s' = data ∧ q.Effect (P.names s) (P.history s) (P.names s') (P.history s')
  terminal : ∀ {v} (s : I.State v) (a : I.Command v) (reason : I.Terminal) (fee : Nat),
    p.priced s a (.inr reason) fee ↔ S.terminal a (P.key s) reason fee

variable {S p}

/-- The name-only observer semantics takes any locally fresh binder. It has
no slot for previously issued names or other hidden source state. -/
def Schemas.ObserverContinue {B : Type*} [DecidableEq B] {v : I.View}
    (S : Schemas P) (a : I.Command v) (r : I.Response a) (data : P.Data v)
    (y : Layout (P.width v) B) (nextData : P.Data (I.next r))
    (y' : Layout (P.width (I.next r)) B) (fee : Nat) : Prop :=
  ∃ q, S.continuing a r (data, code y) nextData q fee ∧ q.Effect y .observer y' .observer

private theorem Exact.toObserverOfFresh {B : Type*} [DecidableEq B] (E : Exact S p)
    {v} {s : I.State v} {a : I.Command v} {r : I.Response a} {s' : I.State (I.next r)}
    {fee} {y : Layout (P.width v) B} (available : ∃ b, ¬ Retained y b)
    (old : Transport (P.names s) y)
    (row : p.priced s a (.inl ⟨r, s'⟩) fee) :
    ∃ y', S.ObserverContinue a r (P.summary s) y (P.summary s') y' fee ∧
      Transport (P.names s') y' := by
  obtain ⟨q, schema, actual⟩ := E.sound row
  obtain ⟨y', effect⟩ := q.observer_witness_of_fresh y available
  have keyEq : P.key s = (P.summary s, code y) := Prod.ext rfl (code_eq_iff_transport.2 old)
  exact ⟨y', ⟨q, keyEq ▸ schema, effect⟩, q.transport (g := .observer) old (P.covers s) trivial actual effect⟩

/-- Every actual row has an observer witness on any independent infinite atom
supply, with the same response, summary and fee. -/
theorem Exact.toObserver {B : Type*} [Infinite B] [DecidableEq B] (E : Exact S p)
    {v} {s : I.State v} {a : I.Command v} {r : I.Response a} {s' : I.State (I.next r)}
    {fee} {y : Layout (P.width v) B} (old : Transport (P.names s) y)
    (row : p.priced s a (.inl ⟨r, s'⟩) fee) :
    ∃ y', S.ObserverContinue a r (P.summary s) y (P.summary s') y' fee ∧
      Transport (P.names s') y' :=
  E.toObserverOfFresh (Memory.observer.exists_fresh y) old row

/-- One spare atom beyond the source layout width realizes the same row on a
finite observer supply. Writeback follows the binding. -/
theorem Exact.toObserver_finite {B : Type*} [Fintype B] [DecidableEq B] (E : Exact S p)
    {v} {s : I.State v} {a : I.Command v} {r : I.Response a} {s' : I.State (I.next r)}
    {fee} {y : Layout (P.width v) B} (room : P.width v < Fintype.card B)
    (old : Transport (P.names s) y) (row : p.priced s a (.inl ⟨r, s'⟩) fee) :
    ∃ y', S.ObserverContinue a r (P.summary s) y (P.summary s') y' fee ∧
      Transport (P.names s') y' :=
  E.toObserverOfFresh (exists_fresh_of_width_lt_card y room) old row

/-- Even an observer binder that literally repeats a forgotten global identity
is represented by an actual row from the original source and its own history. -/
theorem Exact.fromObserver {B : Type*} [DecidableEq B] (E : Exact S p)
    {v} {s : I.State v} {a : I.Command v} {r : I.Response a} {fee nextData}
    {y : Layout (P.width v) B} {y' : Layout (P.width (I.next r)) B}
    (old : Transport (P.names s) y)
    (obs : S.ObserverContinue a r (P.summary s) y nextData y' fee) :
    ∃ s', p.priced s a (.inl ⟨r, s'⟩) fee ∧ P.summary s' = nextData ∧
      Transport (P.names s') y' := by
  obtain ⟨q, schema, effect⟩ := obs
  have keyEq : P.key s = (P.summary s, code y) := Prod.ext rfl (code_eq_iff_transport.2 old)
  obtain ⟨s', paid, data, actual⟩ := E.realize s (keyEq.symm ▸ schema)
  exact ⟨s', paid, data, q.transport (g := .observer) old (P.covers s) trivial actual effect⟩

theorem Exact.observerTerminal {B : Type*} [DecidableEq B] (E : Exact S p)
    {v} {s : I.State v} {y : Layout (P.width v) B} (old : Transport (P.names s) y)
    (a : I.Command v) (reason : I.Terminal) (fee : Nat) :
    p.priced s a (.inr reason) fee ↔ S.terminal a (P.summary s, code y) reason fee := by
  have keyEq : P.key s = (P.summary s, code y) := Prod.ext rfl (code_eq_iff_transport.2 old)
  rw [E.terminal, keyEq]

/-- A matched prefix keeps the actual reached successor, the same public reply
and the exact charge. The key equality can be used again at that successor. -/
theorem Exact.continuing {v : I.View} {s t : I.State v} {a : I.Command v} {r : I.Response a}
    {s' : I.State (I.next r)} {fee} (E : Exact S p) (same : P.key s = P.key t)
    (row : p.priced s a (.inl ⟨r, s'⟩) fee) :
    ∃ t', p.priced t a (.inl ⟨r, t'⟩) fee ∧ P.key s' = P.key t' := by
  obtain ⟨q, schema, xe⟩ := E.sound row
  rw [same] at schema
  obtain ⟨t', row', eq, ye⟩ := E.realize t schema
  have old : Transport (P.names s) (P.names t) := code_eq_iff_transport.1 (congrArg Prod.snd same)
  have next := q.transport old (P.covers s) (P.covers t) xe ye
  exact ⟨t', row', Prod.ext eq.symm (code_eq_iff_transport.2 next)⟩

theorem Exact.matchRows (E : Exact S p) : Match p (fun {_} s t => P.key s = P.key t) where
  continuing same row := by
    obtain ⟨t', paid, next⟩ := E.continuing same row
    exact ⟨t', _, paid, next, Nat.le_refl _⟩
  terminalReason := by
    intro v s t a reason fee same row
    exact ⟨_, (E.terminal t ..).2 (same ▸ (E.terminal s ..).1 row)⟩
  terminalSpend := by
    intro v s t a reason fee same row
    exact ⟨_, _, (E.terminal t ..).2 (same ▸ (E.terminal s ..).1 row), Nat.le_refl _⟩

/-- Every bounded-depth typed client preserves ending support and all-run
budgets from equal keys, irrespective of either root's allocation history. -/
theorem Exact.observations {v : I.View} {depth : Nat} (E : Exact S p)
    (c : Client I depth v) {s t : I.State v} (same : P.key s = P.key t) :
    (∀ e, c.Ends s e ↔ c.Ends t e) ∧
    (∀ b, Safe p c (initial (· = s)) b ↔ Safe p c (initial (· = t)) b) :=
  E.matchRows.observations (fun h => h.symm) c same

namespace CounterControl

/-- The global counter has issued every name up to its current value. The
observer reuses 0 and 1 in alternation. Each renew overwrites the sole slot. -/
inductive State where
  | counter (last : Nat)
  | alternating (current : Bool)

def atom : State → Nat
  | .counter k => k
  | .alternating b => b.toNat

def step : State → State
  | .counter k => .counter (k+1)
  | .alternating b => .alternating (!b)

def memory : State → Memory Nat
  | .counter k => .global (Finset.range (k+1))
  | .alternating _ => .observer

def boundary : Interface where
  View := Unit
  State _ := State
  Command _ := Unit
  Response _ := Unit
  next _ := ()
  Terminal := Empty
  row s _ o := o = .inl ⟨(), step s⟩
  total _ _ := ⟨_, rfl⟩

def pricing : Pricing boundary where
  priced s _ o fee := o = .inl ⟨(), step s⟩ ∧ fee = 1
  project _ _ _ := ⟨fun h => ⟨1, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩

def projection : Projection boundary Nat where
  width _ := 1
  Data _ := Unit
  summary _ := ()
  names s _ := some (atom s)
  history := memory
  covers s := by
    cases s with
    | counter k =>
      rintro a ⟨_, eq⟩
      cases Option.some.inj eq
      exact Finset.mem_range.mpr (Nat.lt_succ_self _)
    | alternating => trivial

private def renew : Update 1 1 := .issue (fun _ => some 0)

private def schemas : Schemas projection where
  continuing _ _ _ _ q fee := q = renew ∧ fee = 1
  terminal _ _ reason _ := nomatch reason

private theorem stepEffect (s : State) :
    renew.Effect (projection.names (v := ()) s) (memory s)
      (projection.names (v := ()) (step s)) (memory (step s)) := by
  refine ⟨atom (step s), ?_, rfl, ?_⟩
  · cases s with
    | counter k => exact Finset.notMem_range_self
    | alternating b =>
      cases b <;> simp [memory, Memory.Fresh, Retained, projection, atom, step]
  · cases s with
    | counter k => exact congrArg Memory.global Finset.range_add_one
    | alternating => rfl

private theorem exactRows : Exact schemas pricing where
  sound := by
    rintro _ s _ _ _ fee ⟨eq, rfl⟩
    cases eq
    exact ⟨renew, ⟨rfl, rfl⟩, stepEffect s⟩
  realize := by
    rintro _ s _ _ _ q fee ⟨rfl, rfl⟩
    exact ⟨step s, ⟨rfl, rfl⟩, rfl, stepEffect s⟩
  terminal := by rintro _ _ _ ⟨⟩

private def finiteSlots (atom : Bool) : Layout 1 Bool := fun _ => some atom

/-- A two-name observer realizes each counter step by alternating the retained name. -/
theorem finite_counter_step (k : Nat) (old : Bool) :
    schemas.ObserverContinue (v := ()) () () () (finiteSlots old) () (finiteSlots (!old)) 1 ∧
      Transport (projection.names (v := ()) (.counter (k + 1))) (finiteSlots (!old)) := by
  have related : Transport (projection.names (v := ()) (.counter k)) (finiteSlots old) := by
    apply code_eq_iff_transport.1
    refine Prod.ext ?_ ?_
    · funext i
      simp [projection, finiteSlots, code]
    · funext i j
      simp [projection, finiteSlots, code]
  obtain ⟨next, row, kept⟩ := exactRows.toObserver_finite (v := ()) (B := Bool)
    (s := .counter k) (a := ()) (r := ()) (s' := .counter (k + 1)) (fee := 1)
    (by decide) related ⟨rfl, rfl⟩
  have nextEq : next = finiteSlots (!old) := by
    obtain ⟨update, ⟨same, _⟩, effect⟩ := row
    change update = renew at same
    subst update
    obtain ⟨fresh, available, writeback, _⟩ := effect
    have different : old ≠ fresh := by
      intro same
      exact available ⟨(0 : Fin 1), congrArg some same⟩
    have atom : fresh = !old := by
      cases old <;> cases fresh
      · exact (different rfl).elim
      · rfl
      · rfl
      · exact (different rfl).elim
    subst fresh
    exact writeback
  subst next
  exact ⟨row, kept⟩

/-- In particular the two counters can start with histories of sizes k+1
and l+1 for any k,l. Each also agrees with the recycling observer. -/
theorem observations {d : Nat} (c : Client boundary d ()) (s t : State) :
    (∀ e, c.Ends s e ↔ c.Ends t e) ∧
    (∀ b, Safe pricing c (initial (· = s)) b ↔ Safe pricing c (initial (· = t)) b) := by
  apply exactRows.observations c
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext i
    simp [Projection.key, projection, code]
  · funext i j
    simp [Projection.key, projection, code]

end CounterControl

end Minerva.Transition.FreshHistoryErasure

/-- info: 'Minerva.Transition.FreshHistoryErasure.Memory.fresh_not_retained' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FreshHistoryErasure.Memory.fresh_not_retained

/-- info: 'Minerva.Transition.FreshHistoryErasure.Memory.exists_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FreshHistoryErasure.Memory.exists_fresh

/-- info: 'Minerva.Transition.FreshHistoryErasure.Update.observer_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FreshHistoryErasure.Update.observer_witness

/-- info: 'Minerva.Transition.FreshHistoryErasure.Update.transport' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FreshHistoryErasure.Update.transport

/-- info: 'Minerva.Transition.FreshHistoryErasure.Projection.key_finite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FreshHistoryErasure.Projection.key_finite

/-- info: 'Minerva.Transition.FreshHistoryErasure.Projection.keySpace_finite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FreshHistoryErasure.Projection.keySpace_finite

/-- info: 'Minerva.Transition.FreshHistoryErasure.Exact.toObserver' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FreshHistoryErasure.Exact.toObserver

/-- info: 'Minerva.Transition.FreshHistoryErasure.Exact.toObserver_finite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FreshHistoryErasure.Exact.toObserver_finite

/-- info: 'Minerva.Transition.FreshHistoryErasure.Exact.fromObserver' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FreshHistoryErasure.Exact.fromObserver

/-- info: 'Minerva.Transition.FreshHistoryErasure.Exact.observerTerminal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FreshHistoryErasure.Exact.observerTerminal

/-- info: 'Minerva.Transition.FreshHistoryErasure.Exact.continuing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FreshHistoryErasure.Exact.continuing

/-- info: 'Minerva.Transition.FreshHistoryErasure.Exact.matchRows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FreshHistoryErasure.Exact.matchRows

/-- info: 'Minerva.Transition.FreshHistoryErasure.Exact.observations' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FreshHistoryErasure.Exact.observations

/-- info: 'Minerva.Transition.FreshHistoryErasure.CounterControl.observations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FreshHistoryErasure.CounterControl.observations

/-- info: 'Minerva.Transition.FreshHistoryErasure.CounterControl.finite_counter_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FreshHistoryErasure.CounterControl.finite_counter_step
