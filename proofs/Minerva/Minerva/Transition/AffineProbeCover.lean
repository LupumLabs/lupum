import Minerva.Transition.TypedExitTesting

set_option autoImplicit false

/-!
# Static Boolean probes with one positive entrance

Every action spends one of the interchangeable coupons and reads one Boolean.
The hidden state is unchanged, and the next public view records the remaining
stock. Halting needs no coupon. For one positive entrance, the threshold problem
is exactly whether the probes of a bounded list cover the negative entrances
by disagreeing with the positive reply.
-/

namespace Minerva.Transition.AffineProbeCover

open TypedExitTesting

universe u

variable {State Probe : Type u}

/-- Every probe is available whenever the remaining stock is positive. -/
def interface (reply : State → Probe → Bool) : Interface.{u} where
  View := ULift.{u} Nat
  State _ := State
  Command stock := Subtype fun _ : Probe => 0 < stock.down
  Response _ := ULift.{u} Bool
  next := fun {stock} {_} _ => ⟨stock.down - 1⟩
  Terminal := PEmpty
  row state command result := result = .inl ⟨⟨reply state command.val⟩, state⟩
  total state command := ⟨.inl ⟨⟨reply state command.val⟩, state⟩, rfl⟩

variable {reply : State → Probe → Bool}

abbrev Test (reply : State → Probe → Bool) (depth stock : Nat) :=
  Client (interface reply) depth ⟨stock⟩

/-- The unique actual run, recording the paid probes in order and the verdict. -/
def run : {depth : Nat} → {stock : (interface reply).View} →
    Client (interface reply) depth stock → State → List Probe × Bool
  | _, _, .halt pass, _ => ([], pass)
  | _, _, .act command branch, state =>
      let tail := run (branch ⟨reply state command.val⟩) state
      (command.val :: tail.1, tail.2)

theorem ends_iff {depth : Nat} {stock : (interface reply).View}
    (client : Client (interface reply) depth stock) (state : State)
    (ending : Ending (interface reply).Terminal) :
    client.Ends state ending ↔ ending = .verdict (run client state).2 := by
  induction client with
  | halt pass => rfl
  | act command branch ih =>
      constructor
      · intro ends
        rcases ends with ⟨reason, _, _⟩ | ⟨response, successor, row, rest⟩
        · exact PEmpty.elim reason
        · have pair : (⟨response, successor⟩ : Σ _ : ULift.{u} Bool, State) =
              ⟨⟨reply state command.val⟩, state⟩ := Sum.inl.inj row
          cases pair
          exact (ih _).1 rest
      · intro h
        exact Or.inr ⟨_, state, rfl, (ih _).2 h⟩

theorem mustPass_iff {depth : Nat} {stock : (interface reply).View}
    (client : Client (interface reply) depth stock) (state : State) :
    client.MustPass PEmpty.elim state ↔ (run client state).2 = true := by
  constructor
  · intro passes
    exact passes (.verdict _) ((ends_iff client state _).2 rfl)
  · intro pass ending ends
    rw [(ends_iff client state ending).1 ends]
    exact pass

theorem run_length_le_stock {depth : Nat} {stock : (interface reply).View}
    (client : Client (interface reply) depth stock) (state : State) :
    (run client state).1.length ≤ stock.down := by
  induction client with
  | halt pass => exact Nat.zero_le _
  | act command branch ih =>
      have le := ih ⟨reply state command.val⟩
      change _ ≤ _ - 1 at le
      have pos := command.property
      change (run (branch ⟨reply state command.val⟩) state).1.length + 1 ≤ _
      calc
        _ ≤ _ - 1 + 1 := Nat.succ_le_succ le
        _ = _ := Nat.sub_add_cancel pos

/-- If a second state ends differently, a probe on the first run separates them. -/
theorem separating_probe {depth : Nat} {stock : (interface reply).View}
    (client : Client (interface reply) depth stock) (first second : State)
    (different : (run client first).2 ≠ (run client second).2) :
    ∃ probe ∈ (run client first).1, reply first probe ≠ reply second probe := by
  induction client with
  | halt pass => exact False.elim (different rfl)
  | act command branch ih =>
      by_cases same : reply first command.val = reply second command.val
      · have tailDiff : (run (branch ⟨reply first command.val⟩) first).2 ≠
            (run (branch ⟨reply first command.val⟩) second).2 := by
          intro eq
          apply different
          change (run (branch ⟨reply first command.val⟩) first).2 =
            (run (branch ⟨reply second command.val⟩) second).2
          rw [← same]
          exact eq
        obtain ⟨probe, member, distinguishes⟩ := ih ⟨reply first command.val⟩ tailDiff
        exact ⟨probe, List.mem_cons_of_mem _ member, distinguishes⟩
      · exact ⟨command.val, List.mem_cons_self, same⟩

/-- Use the listed probes in order. Halt and reject at the first difference. -/
def compile (reply : State → Probe → Bool) (positive : State) :
    (probes : List Probe) → (stock : Nat) → probes.length ≤ stock →
      Test reply probes.length stock
  | [], _, _ => .halt true
  | probe :: rest, 0, enough => False.elim (by simp at enough)
  | probe :: rest, stock + 1, enough =>
      .act ⟨probe, Nat.zero_lt_succ stock⟩ fun response =>
        if response.down = reply positive probe then
          compile reply positive rest stock (Nat.le_of_succ_le_succ enough)
        else .halt false

/-- The compiled client spends at most the list length from any start and
passes exactly when every listed reply agrees with the positive entrance. -/
theorem compile_run (positive state : State) (probes : List Probe)
    (stock : Nat) (enough : probes.length ≤ stock) :
    (run (compile reply positive probes stock enough) state).1.length ≤ probes.length ∧
      ((run (compile reply positive probes stock enough) state).2 = true ↔
        ∀ probe ∈ probes, reply state probe = reply positive probe) := by
  induction probes generalizing stock with
  | nil => simp [compile, run]
  | cons probe rest ih =>
      cases stock with
      | zero => simp at enough
      | succ stock =>
          have tail := ih stock (Nat.le_of_succ_le_succ enough)
          by_cases same : reply state probe = reply positive probe
          · simp [compile, run, same]
            constructor
            · exact tail.1
            · exact tail.2
          · simp [compile, run, same]

/-- A client fits the budget on the positive and every supplied negative state
iff a list within both the offered stock and the budget separates each negative
from the positive. The compiled client actually bounds spend on every state. -/
theorem threshold_iff (reply : State → Probe → Bool) (positive : State)
    (negative : State → Prop) (stock budget : Nat) :
    (∃ depth, ∃ client : Test reply depth stock,
      client.MustPass PEmpty.elim positive ∧
        (∀ state, negative state → client.Ends state (.verdict false)) ∧
        (∀ state, state = positive ∨ negative state → (run client state).1.length ≤ budget)) ↔
    ∃ probes : List Probe, probes.length ≤ stock ∧ probes.length ≤ budget ∧
      ∀ state, negative state → ∃ probe ∈ probes, reply positive probe ≠ reply state probe := by
  constructor
  · rintro ⟨depth, client, passes, fails, within⟩
    refine ⟨(run client positive).1, run_length_le_stock client positive, within _ (Or.inl rfl), ?_⟩
    intro state neg
    have hpos := (mustPass_iff client positive).1 passes
    have hneg := (ends_iff client state (.verdict false)).1 (fails state neg)
    have diff : (run client positive).2 ≠ (run client state).2 := by
      intro eq
      rw [← eq, hpos] at hneg
      cases hneg
    exact separating_probe client positive state diff
  · rintro ⟨probes, fits, within, covers⟩
    let client := compile reply positive probes stock fits
    refine ⟨probes.length, client, (mustPass_iff client positive).2 ?_, ?_, ?_⟩
    · exact (compile_run positive positive probes stock fits).2.2 (fun _ _ => rfl)
    · intro state neg
      refine (ends_iff client state _).2 ?_
      obtain ⟨probe, member, different⟩ := covers state neg
      cases verdict : (run client state).2 with
      | false => rfl
      | true =>
          exact False.elim (different
            (((compile_run positive state probes stock fits).2.1 verdict) probe member).symm)
    · intro state _
      exact Nat.le_trans (compile_run positive state probes stock fits).1 within

end Minerva.Transition.AffineProbeCover

/-- info: 'Minerva.Transition.AffineProbeCover.ends_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.AffineProbeCover.ends_iff

/-- info: 'Minerva.Transition.AffineProbeCover.mustPass_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.AffineProbeCover.mustPass_iff

/-- info: 'Minerva.Transition.AffineProbeCover.run_length_le_stock' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineProbeCover.run_length_le_stock

/-- info: 'Minerva.Transition.AffineProbeCover.separating_probe' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.AffineProbeCover.separating_probe

/-- info: 'Minerva.Transition.AffineProbeCover.compile_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineProbeCover.compile_run

/-- info: 'Minerva.Transition.AffineProbeCover.threshold_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AffineProbeCover.threshold_iff
