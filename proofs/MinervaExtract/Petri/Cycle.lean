import Petri.Dense
import Kripke.Proofs
import MinervaOrder.PetriCycle

/-! Concrete permit/obligation callbacks and their reachable Petri correspondence. -/

namespace Petri.Cycle

open Aeneas Aeneas.Std Result WP
open minerva minerva.metis.petri minerva.metis.petri.cycle

abbrev model := cycle.Cycle.Insts.MinervaKripkeModelMarkingActionPetriSelectionError
abbrev invariant := OneToken.Insts.MinervaKripkeInvariantMarkingCapacityViolation
abbrev final := kripke.NoTerminal.Insts.MinervaKripkeFinalSTerminated cycle.Marking

theorem equality (a b : cycle.Marking) :
    ∃ result, model.corecmpEqInst.partialEqInst.eq a b = ok result ∧
      (result = true ↔ a = b) := by
  rcases a with ⟨a0, a1, a2⟩
  rcases b with ⟨b0, b1, b2⟩
  by_cases h0 : a0 = b0 <;> by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2 <;>
    simp [Marking.Insts.CoreCmpPartialEqMarking.eq, h0, h1, h2, Marking.mk.injEq]

theorem initial (i : Std.Usize) :
    model.initial () i = ok (.Ok (if i = 0#usize then
      some ⟨1#u64, 0#u64, 0#u64⟩ else none)) := by
  simp only [cycle.Cycle.Insts.MinervaKripkeModelMarkingActionPetriSelectionError.initial]
  split <;> rfl

theorem holds_total (m : cycle.Marking) : ∃ r, invariant.holds () m = ok r := by
  simp only [OneToken.Insts.MinervaKripkeInvariantMarkingCapacityViolation.holds]
  repeat first | split | exact ⟨_, rfl⟩

@[local step]
private theorem prepare_total (source pre post scratch : Slice Std.U64)
    (preWidth : pre.val.length = source.val.length)
    (postWidth : post.val.length = source.val.length)
    (scratchWidth : scratch.val.length = source.val.length) :
    firing.prepare source pre post 1#u64 scratch ⦃ _ => True ⦄ := by
  obtain ⟨result, returned, _⟩ := prepare_spec source pre post scratch 1#u64
    preWidth postWidth scratchWidth
  rw [returned]
  simp [spec_ok]

theorem successor_total (m : cycle.Marking) (i : Std.Usize) :
    ∃ r, model.successor () m i = ok r := by
  have h : model.successor () m i ⦃ _ => True ⦄ := by
    simp only [cycle.Cycle.Insts.MinervaKripkeModelMarkingActionPetriSelectionError.successor]
    split
    all_goals try simp only [lift, bind_tc_ok, Array.to_slice_mut]
    all_goals try solve | simp [spec_ok]
    all_goals step
    all_goals
      rename_i result returned
      cases hr : result with
      | Ok value => step*
      | Err error => cases error <;> simp [spec_ok]
  obtain ⟨r, hr, _⟩ := spec_imp_exists h
  exact ⟨r, hr⟩

private theorem prepare_same (source post scratch : Slice Std.U64)
    (postWidth : post.val.length = source.val.length)
    (scratchWidth : scratch.val.length = source.val.length) :
    firing.prepare source source post 1#u64 scratch = ok (.Ok (), post) := by
  have fits (i : ℕ) (_ : i < source.val.length) :
      balance source source post i ≤ U64.max := by
    simp only [balance, Nat.sub_self, Nat.zero_add, count]
    have bound := (post.val[i]?.getD 0#u64).hBounds
    scalar_tac
  obtain ⟨target, returned, written⟩ := prepare_success source source post scratch 1#u64
    rfl postWidth scratchWidth (fun _ _ => Nat.le_refl _) (by decide) fits
  have eq : target = post := by
    apply (Slice.eq_iff _ _).mpr
    apply List.ext_getElem (written.width.trans postWidth.symm)
    intro i hi hj
    apply UScalar.eq_of_val_eq
    have before := written.before i (by omega)
    simpa only [balance, Nat.sub_self, Nat.zero_add, count,
      List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some] using before
  simpa only [eq] using returned

open MinervaOrder.PetriNet (ReachableMarking ResourceCertificate Enabled)
open MinervaOrder.PetriNet.Cycle (Place next net)

def state : Place → cycle.Marking
  | .available => ⟨1#u64, 0#u64, 0#u64⟩
  | .active => ⟨0#u64, 1#u64, 0#u64⟩
  | .obligation => ⟨0#u64, 0#u64, 1#u64⟩

def label : Place → Action
  | .available => .Acquire
  | .active => .Finish
  | .obligation => .Discharge

def slot : Place → Std.Usize
  | .available => 0#usize
  | .active => 1#usize
  | .obligation => 2#usize

private def row (phase : Place) : Slice Std.U64 :=
  let m := state phase
  (Array.make 3#usize [m.available, m.active, m.obligation]).to_slice

private theorem prepare_row (phase action : Place) :
    firing.prepare (row phase) (row action) (row (next action)) 1#u64
      (Array.repeat 3#usize 0#u64).to_slice =
      if action = phase then ok (.Ok (), row (next action))
      else ok (.Err .Disabled, (Array.repeat 3#usize 0#u64).to_slice) := by
  by_cases eq : action = phase
  · subst action
    simp only [ite_true]
    exact prepare_same _ _ _ (by simp [row]) (by simp [row])
  · have unavailable : ¬Available (row phase) (row action) := by
      intro available
      have h := available (slot action).val (by cases action <;> simp [row, slot])
      cases phase <;> cases action <;> simp_all [row, state, slot, count, Array.make]
    obtain ⟨result, returned, disabled, _⟩ := prepare_spec (row phase) (row action)
      (row (next action)) (Array.repeat 3#usize 0#u64).to_slice 1#u64
      (by simp [row]) (by simp [row]) (by simp [row])
    simpa only [if_neg eq, disabled unavailable] using returned

theorem successor_slot (phase action : Place) :
    model.successor () (state phase) (slot action) =
      ok (.Ok (if action = phase then .Step (label action) (state (next action))
        else .Disabled)) := by
  have prepared := prepare_row phase action
  cases phase <;> cases action <;>
    simp [row, state, next, Array.to_slice, Array.make, Array.repeat] at prepared <;>
    simp [slot, Cycle.Insts.MinervaKripkeModelMarkingActionPetriSelectionError.successor,
      state, label, next, lift, bind_tc_ok, Array.to_slice_mut, prepared,
      Array.from_slice, Array.index_usize, Array.to_slice, Array.make, Array.repeat]

theorem successor_end (m : cycle.Marking) (i : Std.Usize) (endSlot : 3 ≤ i.val) :
    model.successor () m i = ok (.Ok .End) := by
  simp only [Cycle.Insts.MinervaKripkeModelMarkingActionPetriSelectionError.successor]
  split <;> rename_i h <;> simp_all

private theorem slot_exists (i : Std.Usize) (beforeEnd : i.val < 3) :
    ∃ p, i = slot p := by
  have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  rcases cases with h | h | h
  · exact ⟨.available, UScalar.eq_of_val_eq h⟩
  · exact ⟨.active, UScalar.eq_of_val_eq h⟩
  · exact ⟨.obligation, UScalar.eq_of_val_eq h⟩

theorem row_open (phase : Place) : Kripke.Open model () (state phase) 3#usize := by
  intro i beforeEnd
  obtain ⟨action, rfl⟩ := slot_exists i beforeEnd
  refine ⟨_, successor_slot phase action, ?_⟩
  split <;> simp

theorem step_iff (phase : Place) (a : Action) (target : cycle.Marking) :
    (Kripke.enumerated model ()).step (state phase) a target ↔
      a = label phase ∧ target = state (next phase) := by
  constructor
  · rintro ⟨i, returned, prefixOpen⟩
    have beforeEnd := Kripke.step_lt_end model () returned prefixOpen
      (successor_end (state phase) 3#usize (by decide))
    obtain ⟨action, rfl⟩ := slot_exists i beforeEnd
    change model.successor () (state phase) (slot action) = _ at returned
    rw [successor_slot] at returned
    by_cases eq : action = phase
    · subst action
      simpa using returned.symm
    · simp [eq] at returned
  · rintro ⟨rfl, rfl⟩
    refine ⟨slot phase, ?_, ?_⟩
    · simpa [Kripke.Slot] using successor_slot phase phase
    · intro i hi
      exact row_open phase i (by cases phase <;> simp_all [slot]; omega)

theorem root_iff (m : cycle.Marking) : Kripke.Root model () m ↔ m = state .available := by
  constructor
  · intro root
    obtain ⟨i, hi, returned⟩ := Kripke.root_lt_none model () root
      (show model.initial () 1#usize = ok (.Ok none) by rw [Petri.Cycle.initial]; simp)
    have eq : i = 0#usize := UScalar.eq_of_val_eq (by simp at hi ⊢; omega)
    rw [Petri.Cycle.initial, eq] at returned
    simpa [state] using returned.symm
  · rintro rfl
    exact ⟨0#usize, by rw [Petri.Cycle.initial]; rfl, fun j hj => by simp at hj⟩

theorem callbacks_total : Kripke.Total model invariant () () where
  cancelled := ⟨false, rfl⟩
  holds := holds_total
  initial i := ⟨_, initial i⟩
  successor := successor_total
  eq a b := by obtain ⟨r, h, _⟩ := equality a b; exact ⟨r, h⟩

/-- `NoTerminal` answers every marking with its refusal. -/
theorem final_answers : Kripke.Answers final () := fun _ => ⟨_, rfl⟩

theorem not_accepts (m : cycle.Marking) : ¬Kripke.Accepts final () m := by
  intro accepted
  cases (ok.inj accepted : core.result.Result.Err () = core.result.Result.Ok ())

theorem equality_sound : Kripke.EqSound model := by
  intro a b returned
  obtain ⟨r, h, sound⟩ := equality a b
  rw [returned] at h
  exact sound.mp (ok.inj h).symm

private theorem encoded_bound (m : ReachableMarking net) (p : Place) :
    m.val p ≤ UScalar.cMax .U64 := by
  have bound := MinervaOrder.PetriNet.Cycle.bounded m.val m.property p
  scalar_tac

def decode (m : ReachableMarking net) : cycle.Marking :=
  ⟨U64.ofNat (m.val .available) (encoded_bound m .available),
    U64.ofNat (m.val .active) (encoded_bound m .active),
    U64.ofNat (m.val .obligation) (encoded_bound m .obligation)⟩

theorem decode_phase (m : ReachableMarking net) (phase : Place)
    (eq : m.val = MinervaOrder.PetriNet.Cycle.marking phase) : decode m = state phase := by
  cases phase <;> simp [decode, eq, MinervaOrder.PetriNet.Cycle.marking, state, U64.ofNat]

theorem decode_injective : Function.Injective decode := by
  intro m n eq
  apply Subtype.ext
  funext p
  cases p
  · simpa [decode] using congrArg (fun s => s.available.val) eq
  · simpa [decode] using congrArg (fun s => s.active.val) eq
  · simpa [decode] using congrArg (fun s => s.obligation.val) eq

theorem holds_iff (m : cycle.Marking) :
    Kripke.Holds invariant () m ↔ ∃ phase, m = state phase := by
  have phases : (∃ phase, m = state phase) ↔
      m = state .available ∨ m = state .active ∨ m = state .obligation := by
    constructor
    · rintro ⟨phase, eq⟩; cases phase <;> simp_all
    · rintro (eq | eq | eq)
      · exact ⟨.available, eq⟩
      · exact ⟨.active, eq⟩
      · exact ⟨.obligation, eq⟩
  rw [phases]
  clear phases
  rcases m with ⟨available, active, obligation⟩
  simp only [Kripke.Holds, OneToken.Insts.MinervaKripkeInvariantMarkingCapacityViolation.holds]
  repeat' split
  all_goals simp_all [Petri.Cycle.state, cycle.Marking.mk.injEq, bind_tc_ok]
  all_goals
    have zero : (0#64#uscalar : Std.U64) = 0#u64 := rfl
    have one : (1#64#uscalar : Std.U64) = 1#u64 := rfl
    simp_all only
    scalar_tac

private theorem decode_advance (m : ReachableMarking net) (action : Place)
    (enabled : Enabled net m.val action) :
    decode (m.advance action enabled) = state (next action) := by
  obtain ⟨phase, eq⟩ := MinervaOrder.PetriNet.Cycle.reachable_marking m.property
  have enabled' : Enabled net (MinervaOrder.PetriNet.Cycle.marking phase) action := eq ▸ enabled
  have actionEq := (MinervaOrder.PetriNet.Cycle.enabled_iff phase action).mp enabled'
  subst action
  apply decode_phase
  change MinervaOrder.PetriNet.fire net m.val phase enabled = _
  funext p
  change m.val p - net.pre p phase + net.post p phase = _
  rw [eq]
  exact congrFun (MinervaOrder.PetriNet.Cycle.fire_marking phase enabled') p

def certificate : ResourceCertificate net (Kripke.enumerated model ()) (state .available) where
  label := label
  decode := decode
  initial_eq := decode_phase (.start net) .available rfl
  sound m action enabled := by
    obtain ⟨phase, eq⟩ := MinervaOrder.PetriNet.Cycle.reachable_marking m.property
    have actionEq := (MinervaOrder.PetriNet.Cycle.enabled_iff phase action).mp (eq ▸ enabled)
    rw [decode_phase m phase eq, step_iff]
    exact ⟨congrArg label actionEq, (decode_advance m action enabled).trans (congrArg (state ∘ next) actionEq)⟩
  complete m a target step := by
    obtain ⟨phase, eq⟩ := MinervaOrder.PetriNet.Cycle.reachable_marking m.property
    rw [decode_phase m phase eq, step_iff] at step
    have enabled : Enabled net m.val phase := by
      rw [eq]
      exact (MinervaOrder.PetriNet.Cycle.enabled_iff phase phase).mpr rfl
    exact ⟨phase, enabled, step.1.symm, (decode_advance m phase enabled).trans step.2.symm⟩

theorem holds_iff_one_token (m : cycle.Marking) :
    Kripke.Holds invariant () m ↔ m.available.val + m.active.val + m.obligation.val = 1 := by
  rw [holds_iff]
  constructor
  · rintro ⟨phase, rfl⟩
    cases phase <;> decide
  · intro one
    have phases :
        (m.available.val = 1 ∧ m.active.val = 0 ∧ m.obligation.val = 0) ∨
        (m.available.val = 0 ∧ m.active.val = 1 ∧ m.obligation.val = 0) ∨
        (m.available.val = 0 ∧ m.active.val = 0 ∧ m.obligation.val = 1) := by omega
    rcases m with ⟨available, active, obligation⟩
    rcases phases with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
    · exact ⟨.available, (cycle.Marking.mk.injEq _ _ _ _ _ _).mpr
        ⟨UScalar.eq_of_val_eq a, UScalar.eq_of_val_eq b, UScalar.eq_of_val_eq c⟩⟩
    · exact ⟨.active, (cycle.Marking.mk.injEq _ _ _ _ _ _).mpr
        ⟨UScalar.eq_of_val_eq a, UScalar.eq_of_val_eq b, UScalar.eq_of_val_eq c⟩⟩
    · exact ⟨.obligation, (cycle.Marking.mk.injEq _ _ _ _ _ _).mpr
        ⟨UScalar.eq_of_val_eq a, UScalar.eq_of_val_eq b, UScalar.eq_of_val_eq c⟩⟩

theorem check_total (limits : kripke.Limits) : ∃ outcome, check_cycle limits = ok outcome :=
  Kripke.check_total model invariant () () final () callbacks_total equality_sound final_answers
    limits

theorem complete_safe (limits : kripke.Limits) (stats : kripke.Statistics)
    (returned : check_cycle limits = ok (.Complete stats))
    (m : ReachableMarking net) (reachable : certificate.system.Reach (.start net) m) :
    m.val .available + m.val .active + m.val .obligation = 1 := by
  obtain ⟨s, reach, eq⟩ := certificate.bisimulation.1.reach certificate.initial_eq reachable
  have holds := Kripke.complete_sound model invariant () () final () callbacks_total
    equality_sound final_answers limits stats returned s
    ⟨state .available, (root_iff _).mpr rfl, reach⟩
  rw [← eq] at holds
  simpa [decode] using (holds_iff_one_token (decode m)).mp holds

theorem violation_path (limits : kripke.Limits) (trace : kripke.Trace cycle.Marking Action)
    (stats : kripke.Statistics) (returned : check_cycle limits = ok (.Violation () trace stats)) :
    ∃ m : ReachableMarking net,
      certificate.system.Path (trace.steps.val.map (·.action)) (.start net) m ∧
      decode m = Kripke.lastState trace.initial trace.steps.val ∧
      m.val .available + m.val .active + m.val .obligation ≠ 1 := by
  obtain ⟨root, path, refused⟩ := Kripke.violation_path model invariant () () final ()
    callbacks_total equality_sound final_answers limits () trace stats returned
  obtain ⟨m, lifted, eq⟩ := certificate.bisimulation.2.path
    (certificate.initial_eq.trans ((root_iff _).mp root).symm) path
  refine ⟨m, lifted, eq, ?_⟩
  intro one
  have holds : Kripke.Holds invariant () (decode m) :=
    (holds_iff_one_token _).mpr (by simpa [decode] using one)
  change invariant.holds () (decode m) = _ at holds
  change decode m = _ at eq
  rw [eq, refused] at holds
  cases holds

theorem no_violation (limits : kripke.Limits) (trace : kripke.Trace cycle.Marking Action)
    (stats : kripke.Statistics) : check_cycle limits ≠ ok (.Violation () trace stats) := by
  intro returned
  obtain ⟨m, _, _, violates⟩ := violation_path limits trace stats returned
  obtain ⟨phase, eq⟩ := MinervaOrder.PetriNet.Cycle.reachable_marking m.property
  apply violates
  cases phase <;> simp [eq, MinervaOrder.PetriNet.Cycle.marking]

/-- Under `NoTerminal`, a complete run certifies that no reachable marking is terminal. -/
theorem complete_no_terminal (limits : kripke.Limits) (stats : kripke.Statistics)
    (returned : check_cycle limits = ok (.Complete stats))
    (m : ReachableMarking net) (reachable : certificate.system.Reach (.start net) m) :
    ¬(Kripke.enumerated model ()).Terminal (decode m) := by
  obtain ⟨s, reach, eq⟩ := certificate.bisimulation.1.reach certificate.initial_eq reachable
  intro terminal
  have stopped : (Kripke.enumerated model ()).Terminal s := by
    rw [← eq]
    exact terminal
  exact not_accepts s (Kripke.complete_final model invariant () () final () callbacks_total
    equality_sound final_answers limits stats returned s
    ⟨state .available, (root_iff _).mpr rfl, reach⟩ stopped)

/-- Deadlock freedom of the declared net under the empty final designation: after
a complete run, no reachable marking of the net is terminal. -/
theorem complete_deadlock_free (limits : kripke.Limits) (stats : kripke.Statistics)
    (returned : check_cycle limits = ok (.Complete stats)) :
    certificate.system.interior (fun m => certificate.system.Terminal m → False)
      (.start net) := by
  intro m reachable terminal
  exact complete_no_terminal limits stats returned m reachable
    ((certificate.bisimulation.terminal_iff (p := m) (q := certificate.decode m) rfl).mp terminal)

/-- The cycle never reports a stuck state: every reachable marking has a step. -/
theorem no_stuck (limits : kripke.Limits) (trace : kripke.Trace cycle.Marking Action)
    (stats : kripke.Statistics) : check_cycle limits ≠ ok (.Stuck () trace stats) := by
  intro returned
  obtain ⟨root, path, exhausted, _⟩ := Kripke.stuck_path model invariant () () final ()
    callbacks_total equality_sound final_answers limits () trace stats returned
  obtain ⟨m, _, eq⟩ := certificate.bisimulation.2.path
    (certificate.initial_eq.trans ((root_iff _).mp root).symm) path
  obtain ⟨phase, marking⟩ := MinervaOrder.PetriNet.Cycle.reachable_marking m.property
  have last : Kripke.lastState trace.initial trace.steps.val = state phase := by
    change decode m = _ at eq
    rw [← eq, decode_phase m phase marking]
  rw [last] at exhausted
  exact Kripke.Exhausted.terminal model () exhausted (label phase) (state (next phase))
    ((step_iff phase _ _).mpr ⟨rfl, rfl⟩)

end Petri.Cycle

/-- info: 'Petri.Cycle.equality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Cycle.equality

/-- info: 'Petri.Cycle.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Cycle.initial

/-- info: 'Petri.Cycle.holds_total' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Petri.Cycle.holds_total

/-- info: 'Petri.Cycle.successor_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Cycle.successor_total

/-- info: 'Petri.Cycle.successor_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Cycle.successor_slot

/-- info: 'Petri.Cycle.successor_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Cycle.successor_end

/-- info: 'Petri.Cycle.row_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Cycle.row_open

/-- info: 'Petri.Cycle.step_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Cycle.step_iff

/-- info: 'Petri.Cycle.root_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Cycle.root_iff

/-- info: 'Petri.Cycle.callbacks_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Cycle.callbacks_total

/-- info: 'Petri.Cycle.final_answers' does not depend on any axioms -/
#guard_msgs in
#print axioms Petri.Cycle.final_answers

/-- info: 'Petri.Cycle.not_accepts' does not depend on any axioms -/
#guard_msgs in
#print axioms Petri.Cycle.not_accepts

/-- info: 'Petri.Cycle.equality_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Cycle.equality_sound

/-- info: 'Petri.Cycle.decode_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Cycle.decode_phase

/-- info: 'Petri.Cycle.decode_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Cycle.decode_injective

/-- info: 'Petri.Cycle.holds_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Cycle.holds_iff

/-- info: 'Petri.Cycle.holds_iff_one_token' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Cycle.holds_iff_one_token

/-- info: 'Petri.Cycle.check_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Cycle.check_total

/-- info: 'Petri.Cycle.complete_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Cycle.complete_safe

/-- info: 'Petri.Cycle.violation_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Cycle.violation_path

/-- info: 'Petri.Cycle.no_violation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Cycle.no_violation

/-- info: 'Petri.Cycle.certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Cycle.certificate

/-- info: 'Petri.Cycle.complete_no_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Cycle.complete_no_terminal

/-- info: 'Petri.Cycle.no_stuck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Cycle.no_stuck

/-- info: 'Petri.Cycle.complete_deadlock_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.Cycle.complete_deadlock_free
