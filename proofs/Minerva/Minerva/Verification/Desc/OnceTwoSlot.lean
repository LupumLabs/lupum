import Minerva.Verification.Desc.OnceSpend

set_option autoImplicit false

/-!
# Two returning suspension ports

The two fixed empty programs return the addressed cells. Their one-bit public
projection reads the allowance of the returned resource. A foreign Store
refuses at startup. Only the two initially offered suspensions have ports:
force transfers the renewed handle to the endpoint, discard transfers nothing,
and refusal leaves the original suspension callable. The public history records
successful calls in order; a refusal changes neither the inventory nor the Store.
-/

open Aeneas Aeneas.Std Result
open affectio

namespace Minerva.Verification.Desc.OnceTwoSlot

open _root_.Desc _root_.Desc.FrameSchedule OnceSpend
open Minerva.Transition.TypedExitTesting (Interface)
open Minerva.Transition.PairedRowSpend (Pricing)

inductive Side where
  | left | right
  deriving DecidableEq

def Side.other : Side → Side
  | .left => .right
  | .right => .left

def key : Side → Std.Usize
  | .left => 0#usize
  | .right => 1#usize

inductive Port where
  | force | discard
  deriving DecidableEq

inductive View where
  | both
  | one (used : Side) (first : Port)
  | done (used : Side) (first second : Port)

/-- A client can select either suspension initially, then the remaining one. -/
inductive Pick : View → Type where
  | first (side : Side) : Pick .both
  | last (used : Side) (first : Port) : Pick (.one used first)

def Pick.side {v : View} : Pick v → Side
  | .first s => s
  | .last used _ => used.other

def Pick.finish {v : View} : Pick v → Port → View
  | .first s, op => .one s op
  | .last s prior, op => .done s prior op

structure Command (v : View) where
  pick : Pick v
  port : Port

/-- Startup refusal delivers none. Entered force delivers a bit, successful
discard delivers unit. This type exposes neither the Store nor a raw receipt. -/
def Reply : Port → Type
  | .force => Option Bool
  | .discard => Option Unit

def next {v : View} (a : Command v) : Reply a.port → View :=
  match a.port with
  | .force => fun r => if r.isSome then a.pick.finish .force else v
  | .discard => fun r => if r.isSome then a.pick.finish .discard else v

inductive Entrance where
  | home (left right : Bool)
  | foreign

private def bitAt (left right : Bool) : Side → Bool
  | .left => left
  | .right => right

def generation (s : Side) (n : Std.U64) : desc.Handle :=
  ⟨7#u32, key s, n⟩

def emptyProgram : desc.Program := ⟨0#usize, alloc.vec.Vec.new _⟩

def suspension (s : Side) : desc.Once := ⟨emptyProgram, generation s 1#u64, noEnv⟩

def allowance (bit : Bool) : Std.U64 := if bit then 1#u64 else 0#u64

private def cell (s : Side) (bit live : Bool) : desc.State :=
  { Frame.cell (key s) with allowance := allowance bit, live }

private def previous : View → Side → Option Port
  | .both, _ => none
  | .one s first, i => if s = i then some first else none
  | .done s first second, i => some (if s = i then first else second)

private def openCell (done : Option Port) : Bool := decide (done ≠ some .discard)

private def closeEvents (s : Side) : Port → List desc.Event
  | .force => []
  | .discard => [.Close (key s) 0#usize]

private def events : View → List desc.Event
  | .both => []
  | .one s op => closeEvents s op
  | .done s first second => closeEvents s first ++ closeEvents s.other second

private theorem events_small (v : View) : (events v).length ≤ 2 := by
  cases v with
  | both => decide
  | one s op => cases s <;> cases op <;> decide
  | done s first second => cases s <;> cases first <;> cases second <;> decide

private def homeStore (left right : Bool) (v : View) : desc.Store :=
  { identity := 7#u32
    resources := ⟨[cell .left left (openCell (previous v .left)),
      cell .right right (openCell (previous v .right))], by scalar_tac⟩
    leases := ⟨[if (previous v .left).isSome then 2#u64 else 1#u64,
      if (previous v .right).isSome then 2#u64 else 1#u64], by scalar_tac⟩
    trace := ⟨events v, (events_small v).trans (by scalar_tac)⟩ }

def emptyStore (identity : Std.U32) : desc.Store :=
  ⟨identity, alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩

def store (v : View) : Entrance → desc.Store
  | .home l r => homeStore l r v
  | .foreign => emptyStore 8#u32

theorem store_invariant (v : View) (i : Entrance) : StoreInvariant (store v i) := by
  cases i with
  | foreign => exact StoreInvariant.empty _
  | home l r =>
    refine ⟨rfl, ?_⟩
    intro k hk
    change k < 2 at hk
    match k, hk with
    | 0, _ => rfl
    | 1, _ => rfl

/-- The endpoint holds a suspension, a renewed handle, or no owner at a slot. -/
def holding (v : View) (i : Side) : Option Holding :=
  match previous v i with
  | none => some (.suspended (suspension i))
  | some .force => some (.handle (generation i 2#u64))
  | some .discard => none

def rawInitial (l r : Bool) (leftLease rightLease : Std.U64) : desc.Store :=
  { homeStore l r .both with leases := ⟨[leftLease, rightLease], by scalar_tac⟩ }

private theorem store_ext {a b : desc.Store} (id : a.identity = b.identity)
    (cells : a.resources.val = b.resources.val) (leases : a.leases.val = b.leases.val)
    (tr : a.trace = b.trace) : a = b := by
  cases a; cases b
  simp_all only [Subtype.val_inj]

/-- Two generated allocations produce the fresh handles used to prepare the
pair. The supplied empty Store identity is the boundary of the identity mint. -/
theorem allocated_pair (l r : Bool) :
    ∃ middle, desc.desc_store_allocate_extraction_root (emptyStore 7#u32) (allowance l) =
      ok (generation .left 0#u64, middle) ∧
      desc.desc_store_allocate_extraction_root middle (allowance r) =
      ok (generation .right 0#u64, rawInitial l r 0#u64 0#u64) := by
  let middle : desc.Store := { emptyStore 7#u32 with
    resources := ⟨[cell .left l true], by scalar_tac⟩, leases := ⟨[0#u64], by scalar_tac⟩ }
  refine ⟨middle, ?_, ?_⟩
  · obtain ⟨h, written, run, spec⟩ := allocate_spec (emptyStore 7#u32) (allowance l)
      rfl (by change 0 < Usize.max; scalar_tac)
    have same : written = middle := store_ext spec.identity spec.resources spec.leases spec.trace
    have index : (emptyStore 7#u32).resources.len = 0#usize :=
      UScalar.eq_of_val_eq (by simp [emptyStore])
    rw [spec.handle_eq, same, index] at run
    exact run
  · obtain ⟨h, written, run, spec⟩ := allocate_spec middle (allowance r)
      rfl (by change 1 < Usize.max; scalar_tac)
    have same : written = rawInitial l r 0#u64 0#u64 :=
      store_ext spec.identity spec.resources spec.leases spec.trace
    have index : middle.resources.len = 1#usize := UScalar.eq_of_val_eq (by simp [middle])
    rw [spec.handle_eq, same, index] at run
    exact run

/-- Both generated suspend calls succeed in sequence. Their returned Once values
are the very same pair for every choice of the cells' initial allowances. -/
theorem prepared_pair (l r : Bool) :
    desc.desc_once_suspend_extraction_root (rawInitial l r 0#u64 0#u64)
      emptyProgram (generation .left 0#u64) noEnv =
      ok (.Ok (suspension .left), rawInitial l r 1#u64 0#u64) ∧
    desc.desc_once_suspend_extraction_root (rawInitial l r 1#u64 0#u64)
      emptyProgram (generation .right 0#u64) noEnv =
      ok (.Ok (suspension .right), store .both (.home l r)) := by
  have prep (s : Side) (before : desc.Store) (hwf : Wf before)
      (current : Current before (generation s 0#u64))
      (live : (slot before (generation s 0#u64) hwf current).live = true) :
      desc.Once.suspend before emptyProgram (generation s 0#u64) noEnv =
        ok (.Ok (suspension s), {before with leases := before.leases.set (key s) 1#u64}) := by
    obtain ⟨n, hn, call⟩ := suspend_ok (program := emptyProgram) (env := noEnv)
      hwf current live (by simp [generation]; scalar_tac) rfl
    have eq : n = 1#u64 := UScalar.eq_of_val_eq (by simpa [generation] using hn)
    simpa only [eq, ← current.identity, generation, suspension] using call
  exact ⟨prep .left _ rfl ⟨rfl, rfl⟩ rfl, prep .right _ rfl ⟨rfl, rfl⟩ rfl⟩

private def returned (state : desc.State) : desc.Outcome :=
  ⟨.Ok, alloc.vec.Vec.new _, some state, alloc.vec.Vec.new _⟩

private theorem evaluated (state : desc.State) :
    desc.run_admitted emptyProgram noEnv.deref state = ok (returned state) := by
  unfold desc.run_admitted desc.run_admitted_loop
  rw [state_clone, bind_tc_ok, loop.eq_1]
  simp [desc.run_admitted_loop.body, emptyProgram, returned]

abbrev Raw : Port → Type
  | .force => core.result.Result (desc.Outcome × Option desc.Handle) (desc.Refusal × desc.Once)
  | .discard => core.result.Result Unit (desc.Refusal × desc.Once)

def project : (op : Port) → Raw op → Reply op
  | .force, .Ok (outcome, _) => some (outcome.resource.any fun s => s.allowance == 1#u64)
  | .force, .Err _ => none
  | .discard, .Ok () => some ()
  | .discard, .Err _ => none

def Call : (op : Port) → desc.Once → desc.Store → Raw op → desc.Store → Option Holding → Nat → Prop
  | .force => ForceRow
  | .discard => DiscardRow

def root : (op : Port) → desc.Once → desc.Store → Result (Raw op × desc.Store)
  | .force => desc.desc_once_force_extraction_root
  | .discard => desc.desc_once_discard_extraction_root

def rawAnswer : (op : Port) → Side → Entrance → Raw op
  | .force, s, .home l r =>
    .Ok (returned (cell s (bitAt l r s) true), some (generation s 2#u64))
  | .discard, _, .home _ _ => .Ok ()
  | .force, s, .foreign => .Err (.Foreign, suspension s)
  | .discard, s, .foreign => .Err (.Foreign, suspension s)

def answer : (op : Port) → Side → Entrance → Reply op
  | .force, s, .home l r => some (bitAt l r s)
  | .discard, _, .home _ _ => some ()
  | .force, _, .foreign => none
  | .discard, _, .foreign => none

def fee : Port → Entrance → Nat
  | .force, .home _ _ => 1
  | _, _ => 0

private theorem answer_project (op : Port) (s : Side) (i : Entrance) :
    project op (rawAnswer op s i) = answer op s i := by
  cases i with
  | foreign => cases op <;> rfl
  | home l r =>
    cases op with
    | discard => rfl
    | force => cases s <;> cases l <;> cases r <;> rfl

private theorem offered {v : View} (p : Pick v) :
    holding v p.side = some (.suspended (suspension p.side)) := by
  cases p with
  | first => rfl
  | last s op => cases s <;> rfl

private theorem framed {v : View} (a : Command v) (r : Reply a.port) :
    holding (next a r) a.pick.side.other = holding v a.pick.side.other := by
  obtain ⟨p, op⟩ := a
  cases p with
  | first s => cases s <;> cases op <;> cases r <;> rfl
  | last s first => cases s <;> cases op <;> cases r <;> rfl

private theorem homeEffects {v : View} (p : Pick v) (l r : Bool) :
    (∀ op, let q := answer op p.side (.home l r)
      Call op (suspension p.side) (homeStore l r v) (rawAnswer op p.side (.home l r))
        (homeStore l r (next ⟨p, op⟩ q)) (holding (next ⟨p, op⟩ q) p.side)
        (fee op (.home l r))) := by
  let before := homeStore l r v
  let h := (suspension p.side).handle
  have wf : Wf before := rfl
  have current : Current before h := by
    cases p with
    | first s => cases s <;> exact ⟨rfl, rfl⟩
    | last s op => cases s <;> exact ⟨rfl, rfl⟩
  have looked : slot before h wf current = cell p.side (bitAt l r p.side) true := by
    cases p with
    | first s => cases s <;> rfl
    | last s op => cases s <;> rfl
  have live : (slot before h wf current).live = true := by rw [looked]; rfl
  have room : h.lease.val < U64.max := by change (1#u64).val < _; scalar_tac
  have traceRoom : before.trace.val.length < Usize.max :=
    Nat.lt_of_le_of_lt (events_small v) (by scalar_tac)
  intro op
  cases op with
  | force =>
    obtain ⟨n, hn, tr, ht, keep, _⟩ := run_ok wf current live
      (program := emptyProgram) (env := noEnv.deref) rfl room
      (evaluated (slot before h wf current)) (by simpa [returned] using before.trace.property)
    have eqn : n = 2#u64 := UScalar.eq_of_val_eq (by simpa [h, suspension, generation] using hn)
    have eqt : tr = before.trace := Subtype.ext (by simpa [returned] using ht)
    have run := keep _ rfl
    rw [eqn, eqt, looked] at run
    cases p with
    | first s => cases s <;> exact .entered run
    | last s op => cases s <;> cases op <;> exact .entered run
  | discard =>
    obtain ⟨n, hn, tr, ht, close⟩ := close_ok wf current live room traceRoom
    have eqn : n = 2#u64 := UScalar.eq_of_val_eq (by simpa [h, suspension, generation] using hn)
    rw [eqn, looked] at close
    have eqt : tr = (homeStore l r (p.finish .discard)).trace := by
      apply Subtype.ext
      rw [ht, looked]
      cases p with
      | first s => cases s <;> rfl
      | last s op => cases s <;> cases op <;> rfl
    rw [eqt] at close
    cases p with
    | first s => cases s <;> exact .closed close
    | last s op => cases s <;> exact .closed close

private theorem actual {v : View} (a : Command v) (i : Entrance) :
    let q := answer a.port a.pick.side i
    Call a.port (suspension a.pick.side) (store v i) (rawAnswer a.port a.pick.side i)
      (store (next a q) i) (holding (next a q) a.pick.side) (fee a.port i) := by
  cases i with
  | home l r => exact homeEffects a.pick l r a.port
  | foreign =>
    have look : desc.Store.view (store v .foreign) (suspension a.pick.side).handle = ok (.Err .Foreign) :=
      view_foreign (show (7#u32) ≠ 8#u32 by decide)
    obtain ⟨p, op⟩ := a
    cases op with
    | force =>
      change ForceRow _ _ _ (store v .foreign) (holding v p.side) 0
      rw [offered p]
      exact .startupRefusal (run_refused _ _ look)
    | discard =>
      change DiscardRow _ _ _ (store v .foreign) (holding v p.side) 0
      rw [offered p]
      exact .startupRefusal (close_refused look)

/-- Either port on the foreign Store returns the still-callable suspension and
identical Store. Any finite number of retries can take this very row again. -/
theorem foreign_refusals {v : View} (p : Pick v) :
    let once := suspension p.side
    let before := store v .foreign
    ForceRow once before (.Err (.Foreign, once)) before (some (.suspended once)) 0 ∧
    DiscardRow once before (.Err (.Foreign, once)) before (some (.suspended once)) 0 := by
  have force := actual (Command.mk p .force) .foreign
  have discard := actual (Command.mk p .discard) .foreign
  change ForceRow _ _ _ _ (holding v p.side) 0 at force
  change DiscardRow _ _ _ _ (holding v p.side) 0 at discard
  rw [offered p] at force discard
  exact ⟨force, discard⟩

/-- A free home discard closes the original live cell, advances its lease to
two and appends the Close event. Its writeback strictly changes the Store. -/
theorem discard_effect {v : View} (p : Pick v) (l r : Bool) :
    let i := Entrance.home l r
    let after := store (p.finish .discard) i
    let before := store v i
    DiscardRow (suspension p.side) before (.Ok ()) after none 0 ∧
    (after.resources.val[(key p.side).val]?).map (·.live) = some false ∧
    after.leases.val[(key p.side).val]? = some 2#u64 ∧
    after.trace.val = before.trace.val ++ [.Close (key p.side) 0#usize] ∧ after ≠ before := by
  have discard := actual (Command.mk p .discard) (.home l r)
  have changed {a b : desc.Store} {event : desc.Event}
      (trace : a.trace.val = b.trace.val ++ [event]) : a ≠ b := by
    rintro rfl
    have impossible := congrArg List.length trace
    simp at impossible
  cases p with
  | first s => cases s <;> exact ⟨discard, rfl, rfl, rfl, changed rfl⟩
  | last s prior => cases s <;> cases prior <;> exact ⟨discard, rfl, rfl, rfl, changed rfl⟩

private theorem root_iff (op : Port) (once : desc.Once) (before : desc.Store)
    (raw : Raw op) (after : desc.Store) :
    root op once before = ok (raw, after) ↔ ∃ owned k, Call op once before raw after owned k := by
  cases op with
  | force => exact force_root_iff
  | discard => exact discard_root_iff

private theorem call_unique {op : Port} {once : desc.Once} {before after : desc.Store}
    {raw : Raw op} {x y : Option Holding} {m n : Nat}
    (p : Call op once before raw after x m) (q : Call op once before raw after y n) :
    x = y ∧ m = n := by
  cases op <;> cases p <;> cases q <;> exact ⟨rfl, rfl⟩

/-- Inversion quantifies over unrestricted raw returns, writebacks, holdings and
prices. The finite description accounts for every returning generated call. -/
theorem call_iff {v : View} (a : Command v) (i : Entrance) (raw : Raw a.port)
    (after : desc.Store) (owned : Option Holding) (k : Nat) :
    let q := answer a.port a.pick.side i
    Call a.port (suspension a.pick.side) (store v i) raw after owned k ↔
      raw = rawAnswer a.port a.pick.side i ∧ after = store (next a q) i ∧
      owned = holding (next a q) a.pick.side ∧ k = fee a.port i := by
  dsimp only
  have witness := actual a i
  constructor
  · intro row
    have observed := (root_iff ..).2 ⟨_, _, row⟩
    have expected := (root_iff ..).2 ⟨_, _, witness⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok.inj (observed.symm.trans expected))
    exact ⟨rfl, rfl, call_unique row witness⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    exact witness

/-- The selected native return determines the complete next Store. The other
slot keeps its holding, cell and lease. At the selected port this also pins
the precise generation, open/closed cell and ordered trace in the decoder. -/
theorem generated_return {v : View} (a : Command v) (i : Entrance) :
    let s := a.pick.side
    let q := answer a.port s i
    let after := store (next a q) i
    holding v s = some (.suspended (suspension s)) ∧
    root a.port (suspension s) (store v i) = ok (rawAnswer a.port s i, after) ∧
    project a.port (rawAnswer a.port s i) = q ∧
    holding (next a q) s.other = holding v s.other ∧
    after.resources.val[(key s.other).val]? = (store v i).resources.val[(key s.other).val]? ∧
    after.leases.val[(key s.other).val]? = (store v i).leases.val[(key s.other).val]? := by
  refine ⟨offered _, (root_iff ..).2 ⟨_, _, actual a i⟩, answer_project .., framed .., ?_⟩
  obtain ⟨p, op⟩ := a
  cases i with
  | foreign => exact ⟨rfl, rfl⟩
  | home l r =>
    cases p with
    | first s => cases s <;> cases op <;> exact ⟨rfl, rfl⟩
    | last s prior => cases s <;> cases op <;> exact ⟨rfl, rfl⟩

/-- A priced interface row calls the selected suspension at this Store. It
delivers only the projected raw return and threads that very row's writeback
and transferred holding into the decoded successor. The private entrance
identifies the initial world throughout the run. -/
def Step {v : View} (i : Entrance) (a : Command v) (q : Reply a.port)
    (j : Entrance) (k : Nat) : Prop :=
  j = i ∧ holding v a.pick.side = some (.suspended (suspension a.pick.side)) ∧
    holding (next a q) a.pick.side.other = holding v a.pick.side.other ∧
    ∃ raw, project a.port raw = q ∧
      Call a.port (suspension a.pick.side) (store v i) raw (store (next a q) j)
        (holding (next a q) a.pick.side) k

/-- Invert an arbitrary delivered row before looking at the finite table. The
selected root returns exactly the Store used by the next call, together with
the holding at its addressed slot. The other slot remains in the frame. -/
theorem Step.generated {v : View} {i j : Entrance} {a : Command v} {q : Reply a.port} {k : Nat}
    (step : Step i a q j k) :
    let s := a.pick.side
    let after := store (next a q) j
    let moved := holding (next a q) s
    holding v s = some (.suspended (suspension s)) ∧
      holding (next a q) s.other = holding v s.other ∧
      ∃ raw, root a.port (suspension s) (store v i) = ok (raw, after) ∧
        project a.port raw = q ∧ Call a.port (suspension s) (store v i) raw after moved k := by
  obtain ⟨_, owns, frame, raw, observed, call⟩ := step
  exact ⟨owns, frame, raw, (root_iff ..).2 ⟨_, _, call⟩, observed, call⟩

theorem step_iff {v : View} (i : Entrance) (a : Command v) (q : Reply a.port)
    (j : Entrance) (k : Nat) :
    Step i a q j k ↔ q = answer a.port a.pick.side i ∧ j = i ∧ k = fee a.port i := by
  constructor
  · rintro ⟨rfl, _, _, raw, projected, row⟩
    obtain ⟨rfl, _, _, cost⟩ := (call_iff ..).1 row
    exact ⟨projected.symm.trans (answer_project ..), rfl, cost⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨rfl, offered _, framed .., _, answer_project .., actual a _⟩

def interface : Interface where
  View := View
  State _ := Entrance
  Command := Command
  Response a := Reply a.port
  next {_} {a} := next a
  Terminal := Empty
  row i a
    | .inl ⟨q, j⟩ => ∃ k, Step i a q j k
    | .inr terminal => nomatch terminal
  total i a := ⟨.inl ⟨answer a.port a.pick.side i, i⟩, _, (step_iff ..).2 ⟨rfl, rfl, rfl⟩⟩

def pricing : Pricing interface where
  priced i a o k :=
    match o with
    | .inl ⟨q, j⟩ => Step i a q j k
    | .inr terminal => nomatch terminal
  project _ _ o := by
    cases o with
    | inl => rfl
    | inr z => exact z.elim

end Minerva.Verification.Desc.OnceTwoSlot

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.Side' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.Side

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.Side.other' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.Side.other

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.key

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.Port' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.Port

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.View' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.View

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.Pick' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.Pick

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.Pick.side' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.Pick.side

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.Pick.finish' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.Pick.finish

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.Command' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.Command

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.Reply' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.Reply

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.next' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.next

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.Entrance' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.Entrance

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.generation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.generation

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.emptyProgram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.emptyProgram

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.suspension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.suspension

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.allowance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.allowance

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.emptyStore' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.emptyStore

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.store

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.store_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.store_invariant

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.holding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.holding

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.rawInitial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.rawInitial

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.allocated_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.allocated_pair

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.prepared_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.prepared_pair

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.Raw' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.Raw

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.project' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.project

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.Call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.Call

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.root

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.rawAnswer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.rawAnswer

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.answer' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.answer

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.fee' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.fee

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.foreign_refusals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.foreign_refusals

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.discard_effect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.discard_effect

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.call_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.call_iff

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.generated_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.generated_return

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.Step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.Step

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.Step.generated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.Step.generated

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.step_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.step_iff

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.interface' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.interface

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.pricing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.pricing
