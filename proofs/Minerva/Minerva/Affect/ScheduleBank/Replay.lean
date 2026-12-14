import Minerva.Affect.ScheduleBank.Source
import Minerva.Affect.ScheduleBank.Basic

/-! Source-bound replay of finite, ordered Boolean occurrence certificates. -/

namespace Minerva.Affect.ScheduleBank.Replay

/-- Each node retains its proposed ordered bank and the complete source children. -/
inductive Certificate where
  | empty (bank : Bank Bool)
  | emit (release : Nat) (value : Bool) (bank : Bank Bool)
  | choice (first second : Certificate) (bank : Bank Bool)
  | gate (release : Nat) (child : Certificate) (bank : Bank Bool)
  | negate (child : Certificate) (bank : Bank Bool)
  | joinCaptured (children : List (Nat × Certificate)) (bank : Bank Bool)

private def fields (bank : Bank Bool) : List (Nat × Bool) :=
  List.map (fun event => (event.release, event.value)) bank

private theorem fields_injective : Function.Injective fields := by
  intro first second same
  induction first generalizing second with
  | nil =>
      cases second with
      | nil => rfl
      | cons event rest => simp [fields] at same
  | cons event rest ih =>
      cases second with
      | nil => simp [fields] at same
      | cons other tail =>
          have matched : (event.release, event.value) = (other.release, other.value) ∧
              fields rest = fields tail := List.cons.inj same
          have event_same : event = other := by
            cases event
            cases other
            simpa only [Prod.mk.injEq, Event.mk.injEq] using matched.1
          exact congrArg₂ List.cons event_same (ih matched.2)

private def sameBank (first second : Bank Bool) : Bool :=
  decide (fields first = fields second)

private theorem sameBank_true_iff (first second : Bank Bool) :
    sameBank first second = true ↔ first = second := by
  simp only [sameBank, decide_eq_true_eq]
  exact ⟨fun same => fields_injective same, congrArg fields⟩

private def checkBank (proposed expected : Bank Bool) : Option (Bank Bool) :=
  if sameBank proposed expected then some proposed else none

@[simp] private theorem checkBank_self (bank : Bank Bool) :
    checkBank bank bank = some bank := by
  simp [checkBank, sameBank]

private theorem checkBank_sound {proposed expected bank : Bank Bool}
    (accepted : checkBank proposed expected = some bank) : bank = expected := by
  simp only [checkBank] at accepted
  split at accepted
  next same =>
    have equal := (sameBank_true_iff proposed expected).mp same
    cases Option.some.inj accepted
    exact equal
  next absent => cases accepted

mutual
  /-- Replay checks the actual source, every child and every ordered local result. -/
  def replay (source : Source) (certificate : Certificate) : Option (Bank Bool) :=
    match source, certificate with
    | .empty, .empty bank => checkBank bank []
    | .emit release value, .emit statedRelease statedValue bank =>
        if release = statedRelease ∧ value = statedValue then
          checkBank bank [{ release, value }]
        else none
    | .choice first second, .choice firstCert secondCert bank => do
        let firstBank ← replay first firstCert
        let secondBank ← replay second secondCert
        checkBank bank (firstBank ++ secondBank)
    | .gate release child, .gate statedRelease childCert bank =>
        if release = statedRelease then do
          let childBank ← replay child childCert
          checkBank bank (Bank.raiseTime release childBank)
        else none
    | .negate child, .negate childCert bank => do
        let childBank ← replay child childCert
        checkBank bank (Bank.map Bool.not childBank)
    | .joinCaptured children, .joinCaptured childCerts bank => do
        let captured ← replayChildren children childCerts
        checkBank bank (Bank.flatten captured)
    | _, _ => none
  termination_by sizeOf source

  /-- Exact alignment rejects omitted, reordered and extra captured source children. -/
  def replayChildren (children : List (Nat × Source))
      (certificates : List (Nat × Certificate)) : Option (Bank (Bank Bool)) :=
    match children, certificates with
    | [], [] => some []
    | (release, source) :: rest, (statedRelease, certificate) :: remaining =>
        if release = statedRelease then do
          let bank ← replay source certificate
          let tail ← replayChildren rest remaining
          pure ({ release, value := bank } :: tail)
        else none
    | _, _ => none
  termination_by sizeOf children
end

/-- The root proposal is checked separately from the certificate's stored banks. -/
def verify (source : Source) (proposed : Bank Bool) (certificate : Certificate) : Bool :=
  match replay source certificate with
  | none => false
  | some bank => sameBank proposed bank

/-- A successful replay accepts that same complete root bank. -/
theorem verify_of_replay (source : Source) (bank : Bank Bool) (certificate : Certificate)
    (accepted : replay source certificate = some bank) :
    verify source bank certificate = true := by
  simp [verify, accepted, sameBank]

private theorem replayChildren_sound (children : List (Nat × Source))
    (certificates : List (Nat × Certificate)) (captured : Bank (Bank Bool))
    (childSound : ∀ child ∈ children, ∀ certificate bank,
      replay child.2 certificate = some bank →
        ∀ n, Bank.query bank n = child.2.queryDen n)
    (accepted : replayChildren children certificates = some captured) :
    ∀ n, (Bank.query captured n).flatMap (fun bank => Bank.query bank n) =
      Source.queryCaptured children n := by
  induction children generalizing certificates captured with
  | nil =>
      cases certificates with
      | nil =>
          rw [replayChildren] at accepted
          have same : captured = [] := (Option.some.inj accepted).symm
          subst captured
          intro n
          rfl
      | cons head tail => simp [replayChildren] at accepted
  | cons head rest ih =>
      rcases head with ⟨release, source⟩
      cases certificates with
      | nil => simp [replayChildren] at accepted
      | cons head remaining =>
          rcases head with ⟨statedRelease, certificate⟩
          rw [replayChildren] at accepted
          split at accepted
          next release_same =>
            rcases Option.bind_eq_some_iff.mp accepted with ⟨bank, childAccepted, pending⟩
            rcases Option.bind_eq_some_iff.mp pending with ⟨tail, tailAccepted, result⟩
            have same : captured = { release, value := bank } :: tail :=
              (Option.some.inj result).symm
            subst captured
            have headSound := childSound (release, source) (by simp) certificate bank childAccepted
            have tailSound : ∀ child ∈ rest, ∀ certificate bank,
                replay child.2 certificate = some bank →
                  ∀ n, Bank.query bank n = child.2.queryDen n := by
              intro child member
              exact childSound child (List.mem_cons_of_mem _ member)
            intro n
            have tailCorrect := ih remaining tail tailSound tailAccepted n
            rw [Bank.query_cons, Source.queryCaptured_cons]
            split <;> simp [headSound n, tailCorrect]
          next mismatched => cases accepted

/-- Accepted replay covers the independent ordered denotation at every endpoint. -/
theorem replay_sound (source : Source) :
    ∀ certificate bank, replay source certificate = some bank →
      ∀ n, Bank.query bank n = source.queryDen n := by
  refine Source.induction_all (P := fun source =>
    ∀ certificate bank, replay source certificate = some bank →
      ∀ n, Bank.query bank n = source.queryDen n) source ?_ ?_ ?_ ?_ ?_ ?_
  · intro certificate bank accepted
    cases certificate <;> simp only [replay, reduceCtorEq] at accepted
    rename_i proposed
    intro n
    rw [checkBank_sound accepted]
    simp only [Bank.query_nil, Source.queryDen_empty]
  · intro release value certificate bank accepted
    cases certificate <;> simp only [replay, reduceCtorEq] at accepted
    rename_i statedRelease statedValue proposed
    split at accepted
    next same =>
      intro n
      rw [checkBank_sound accepted]
      simp only [Bank.query_cons, Bank.query_nil, Source.queryDen_emit]
    next mismatched => cases accepted
  · intro first second firstSound secondSound certificate bank accepted
    cases certificate <;> simp only [replay, reduceCtorEq] at accepted
    rename_i firstCert secondCert proposed
    rcases Option.bind_eq_some_iff.mp accepted with ⟨firstBank, firstAccepted, pending⟩
    rcases Option.bind_eq_some_iff.mp pending with ⟨secondBank, secondAccepted, result⟩
    intro n
    rw [checkBank_sound result, Bank.query_append, Source.queryDen_choice,
      firstSound firstCert firstBank firstAccepted n,
      secondSound secondCert secondBank secondAccepted n]
  · intro release child childSound certificate bank accepted
    cases certificate <;> simp only [replay, reduceCtorEq] at accepted
    rename_i statedRelease childCert proposed
    split at accepted
    next same =>
      rcases Option.bind_eq_some_iff.mp accepted with ⟨childBank, childAccepted, result⟩
      intro n
      rw [checkBank_sound result, Source.queryDen_gate]
      by_cases released : release ≤ n
      · rw [if_pos released, Bank.query_raiseTime release childBank n released]
        exact childSound childCert childBank childAccepted n
      · rw [if_neg released]
        exact Bank.query_raiseTime_before release childBank n (Nat.lt_of_not_ge released)
    next mismatched => cases accepted
  · intro child childSound certificate bank accepted
    cases certificate <;> simp only [replay, reduceCtorEq] at accepted
    rename_i childCert proposed
    rcases Option.bind_eq_some_iff.mp accepted with ⟨childBank, childAccepted, result⟩
    intro n
    rw [checkBank_sound result, Bank.query_map, Source.queryDen_negate,
      childSound childCert childBank childAccepted n]
  · intro children childSound certificate bank accepted
    cases certificate <;> simp only [replay, reduceCtorEq] at accepted
    rename_i childCerts proposed
    rcases Option.bind_eq_some_iff.mp accepted with ⟨captured, childrenAccepted, result⟩
    intro n
    rw [checkBank_sound result, Bank.query_flatten, Source.queryDen_joinCaptured]
    exact replayChildren_sound children childCerts captured childSound childrenAccepted n

/-- Acceptance binds the externally proposed bank to this source's whole denotation. -/
theorem verify_sound (source : Source) (proposed : Bank Bool) (certificate : Certificate)
    (accepted : verify source proposed certificate = true) :
    ∀ n, Bank.query proposed n = source.queryDen n := by
  cases result : replay source certificate with
  | none => simp [verify, result] at accepted
  | some bank =>
      have same : proposed = bank := (sameBank_true_iff proposed bank).mp (by
        simpa [verify, result] using accepted)
      subst proposed
      exact replay_sound source certificate bank result

/-- A verified summary decides predicate existence over the complete future chain. -/
theorem verify_observe_true (source : Source) (proposed : Bank Bool)
    (certificate : Certificate) (accepted : verify source proposed certificate = true)
    (predicate : Bool → Bool) (c : Nat) :
    Bank.observe predicate proposed = true ↔
      ∃ n, c ≤ n ∧ ∃ value ∈ source.queryDen n, predicate value = true := by
  simpa only [verify_sound source proposed certificate accepted] using
    Bank.observe_true proposed predicate c

/-- Predicate absence requires accepted complete source coverage, not a query horizon. -/
theorem verify_observe_false (source : Source) (proposed : Bank Bool)
    (certificate : Certificate) (accepted : verify source proposed certificate = true)
    (predicate : Bool → Bool) (c : Nat) :
    Bank.observe predicate proposed = false ↔
      ¬ ∃ n, c ≤ n ∧ ∃ value ∈ source.queryDen n, predicate value = true := by
  simpa only [verify_sound source proposed certificate accepted] using
    Bank.observe_false proposed predicate c

end Minerva.Affect.ScheduleBank.Replay

/-- info: 'Minerva.Affect.ScheduleBank.Replay.Certificate' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Replay.Certificate

/-- info: 'Minerva.Affect.ScheduleBank.Replay.replay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Replay.replay

/-- info: 'Minerva.Affect.ScheduleBank.Replay.replayChildren' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Replay.replayChildren

/-- info: 'Minerva.Affect.ScheduleBank.Replay.verify' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Replay.verify

/-- info: 'Minerva.Affect.ScheduleBank.Replay.verify_of_replay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Replay.verify_of_replay

/-- info: 'Minerva.Affect.ScheduleBank.Replay.replay_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Replay.replay_sound

/-- info: 'Minerva.Affect.ScheduleBank.Replay.verify_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Replay.verify_sound

/-- info: 'Minerva.Affect.ScheduleBank.Replay.verify_observe_true' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Replay.verify_observe_true

/-- info: 'Minerva.Affect.ScheduleBank.Replay.verify_observe_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.Replay.verify_observe_false
