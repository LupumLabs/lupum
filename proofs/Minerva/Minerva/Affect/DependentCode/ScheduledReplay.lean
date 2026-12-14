import Minerva.Affect.DependentCode.ScheduledSource
import Minerva.Affect.ScheduleBank.Basic
import Mathlib.Data.List.OfFn

/-! Independent replay binds complete raw syntax and whole finite packet values. -/

namespace Minerva.Affect.DependentCode.Scheduled.Replay

open Minerva.Affect.ScheduleBank

deriving instance DecidableEq for Expr, EqPlan
attribute [-instance] instDecidableEqExpr instDecidableEqEqPlan
attribute [local instance] instDecidableEqExpr instDecidableEqEqPlan

/-- Function-valued bit packets are compared by all coordinates in their actual fibre. -/
def packetEncoding : (family : Family) → Packet family → Nat × Nat × List Bool
  | .ordinal, packet => (packet.1.val, packet.2.val, [])
  | .bits, packet => (packet.1.1.val, packet.1.2.val, List.ofFn packet.2)

/-- The encoding retains both dependent indices and every child coordinate. -/
theorem packetEncoding_injective (family : Family) : Function.Injective (packetEncoding family) := by
  cases family with
  | ordinal =>
      intro first second same
      rcases first with ⟨firstOrigin, firstValue⟩
      rcases second with ⟨secondOrigin, secondValue⟩
      have origins : firstOrigin = secondOrigin :=
        Fin.ext (congrArg Prod.fst same)
      subst secondOrigin
      have values : firstValue = secondValue :=
        Fin.ext (congrArg (fun key => key.2.1) same)
      subst secondValue
      rfl
  | bits =>
      intro first second same
      rcases first with ⟨⟨firstDescriptor, firstOrdinal⟩, firstBits⟩
      rcases second with ⟨⟨secondDescriptor, secondOrdinal⟩, secondBits⟩
      have descriptors : firstDescriptor = secondDescriptor :=
        Fin.ext (congrArg Prod.fst same)
      subst secondDescriptor
      have ordinals : firstOrdinal = secondOrdinal :=
        Fin.ext (congrArg (fun key => key.2.1) same)
      subst secondOrdinal
      have bits : firstBits = secondBits :=
        List.ofFn_injective (congrArg (fun key => key.2.2) same)
      subst secondBits
      rfl

private def bankEncoding {family : Family} (bank : Bank (Packet family)) :
    List (Nat × (Nat × Nat × List Bool)) :=
  List.map (fun event => (event.release, packetEncoding family event.value)) bank

private theorem bankEncoding_injective (family : Family) :
    Function.Injective (bankEncoding (family := family)) := by
  intro first second same
  induction first generalizing second with
  | nil =>
      cases second with
      | nil => rfl
      | cons event rest => simp [bankEncoding] at same
  | cons event rest ih =>
      cases second with
      | nil => simp [bankEncoding] at same
      | cons other tail =>
          have matched : (event.release, packetEncoding family event.value) =
              (other.release, packetEncoding family other.value) ∧
              bankEncoding rest = bankEncoding tail := List.cons.inj same
          have values := packetEncoding_injective family (congrArg Prod.snd matched.1)
          have releases := congrArg Prod.fst matched.1
          have eventSame : event = other := by
            cases event
            cases other
            simp_all
          exact congrArg₂ List.cons eventSame (ih matched.2)

private def sameBank {family : Family} (first second : Bank (Packet family)) : Bool :=
  decide (bankEncoding first = bankEncoding second)

private theorem sameBank_true_iff {family : Family} (first second : Bank (Packet family)) :
    sameBank first second = true ↔ first = second := by
  simp only [sameBank, decide_eq_true_eq]
  exact ⟨fun same => bankEncoding_injective family same, congrArg bankEncoding⟩

private def checkBank {family : Family} (proposed expected : Bank (Packet family)) :
    Option (Bank (Packet family)) :=
  if sameBank proposed expected then some proposed else none

@[simp] private theorem checkBank_self {family : Family} (bank : Bank (Packet family)) :
    checkBank bank bank = some bank := by
  simp [checkBank, sameBank]

private theorem checkBank_sound {family : Family} {proposed expected bank : Bank (Packet family)}
    (accepted : checkBank proposed expected = some bank) : bank = expected := by
  simp only [checkBank] at accepted
  split at accepted
  next same =>
    have equal := (sameBank_true_iff proposed expected).mp same
    cases Option.some.inj accepted
    exact equal
  next absent => cases accepted

/-- Each constructor retains its proposed ordered bank and exact source data. -/
inductive Certificate (family : Family) where
  | empty (bank : Bank (Packet family))
  | emit (release : Nat) (expression : Expr) (bank : Bank (Packet family))
  | choice (first second : Certificate family) (bank : Bank (Packet family))
  | gate (release : Nat) (child : Certificate family) (bank : Bank (Packet family))
  | joinCaptured (children : List (Nat × Certificate family)) (bank : Bank (Packet family))

mutual
  /-- Replay evaluates original emissions and checks every ordered local bank. -/
  def replay {ctx : Context} {family : Family} {origin : Expr} {code : Code} {carrier : Type}
      (formed : Formed ctx family origin code) (env : BareEnv ctx carrier) (state : carrier)
      (certificate : Certificate family) : Option (Bank (Packet family)) :=
    match formed, certificate with
    | .empty, .empty bank => checkBank bank []
    | .emit (release := release) (expression := expression) value,
        .emit statedRelease statedExpression bank =>
        if release = statedRelease ∧ expression = statedExpression then
          checkBank bank [⟨release, evalOperation value env state⟩]
        else none
    | .choice first second, .choice firstCert secondCert bank => do
        let firstBank ← replay first env state firstCert
        let secondBank ← replay second env state secondCert
        checkBank bank (firstBank ++ secondBank)
    | .gate (release := release) child, .gate statedRelease childCert bank =>
        if release = statedRelease then do
          let childBank ← replay child env state childCert
          checkBank bank (Bank.raiseTime release childBank)
        else none
    | .joinCaptured (children := children) childFormed, .joinCaptured childCerts bank => do
        let captured ← replayChildren children childFormed env state childCerts
        checkBank bank (Bank.flatten captured)
    | _, _ => none
  termination_by sizeOf code

  /-- Exact alignment checks missing, extra, reordered and retimed captured children. -/
  def replayChildren {ctx : Context} {family : Family} {origin : Expr} {carrier : Type}
      (children : List (Nat × Code))
      (formed : ∀ child ∈ children, Formed ctx family origin child.2)
      (env : BareEnv ctx carrier) (state : carrier)
      (certificates : List (Nat × Certificate family)) : Option (Bank (Bank (Packet family))) :=
    match children, certificates with
    | [], [] => some []
    | (release, code) :: rest, (statedRelease, certificate) :: remaining =>
        if release = statedRelease then do
          let bank ← replay (formed (release, code) (List.mem_cons_self ..)) env state certificate
          let tail ← replayChildren rest
            (fun child member => formed child (List.mem_cons_of_mem _ member)) env state remaining
          pure (⟨release, bank⟩ :: tail)
        else none
    | _, _ => none
  termination_by sizeOf children
end

/-- The externally proposed root bank must equal the replayed root exactly. -/
def verify {ctx : Context} {family : Family} {origin : Expr} {code : Code} {carrier : Type}
    (formed : Formed ctx family origin code) (env : BareEnv ctx carrier) (state : carrier)
    (proposed : Bank (Packet family)) (certificate : Certificate family) : Bool :=
  match replay formed env state certificate with
  | none => false
  | some bank => sameBank proposed bank

/-- Successful replay accepts that same complete proposed bank. -/
theorem verify_of_replay {ctx : Context} {family : Family} {origin : Expr} {code : Code} {carrier : Type}
    (formed : Formed ctx family origin code) (env : BareEnv ctx carrier) (state : carrier)
    (bank : Bank (Packet family)) (certificate : Certificate family)
    (accepted : replay formed env state certificate = some bank) :
    verify formed env state bank certificate = true := by
  simp [verify, accepted, sameBank]

private theorem replayChildren_sound {ctx : Context} {family : Family} {origin : Expr} {carrier : Type}
    (children : List (Nat × Code))
    (formed : ∀ child ∈ children, Formed ctx family origin child.2)
    (env : BareEnv ctx carrier) (state : carrier)
    (certificates : List (Nat × Certificate family)) (captured : Bank (Bank (Packet family)))
    (childSound : ∀ child (member : child ∈ children), ∀ certificate bank,
      replay (formed child member) env state certificate = some bank →
        ∀ endpoint, Bank.query bank endpoint = queryDen (formed child member) env state endpoint)
    (accepted : replayChildren children formed env state certificates = some captured) :
    ∀ endpoint, (Bank.query captured endpoint).flatMap (fun bank => Bank.query bank endpoint) =
      queryCaptured children formed env state endpoint := by
  induction children generalizing certificates captured with
  | nil =>
      cases certificates with
      | nil =>
          rw [replayChildren] at accepted
          have same : captured = [] := (Option.some.inj accepted).symm
          subst captured
          intro endpoint
          rfl
      | cons head tail => simp [replayChildren] at accepted
  | cons head rest ih =>
      rcases head with ⟨release, code⟩
      cases certificates with
      | nil => simp [replayChildren] at accepted
      | cons head remaining =>
          rcases head with ⟨statedRelease, certificate⟩
          rw [replayChildren] at accepted
          split at accepted
          next releaseSame =>
            rcases Option.bind_eq_some_iff.mp accepted with ⟨bank, childAccepted, pending⟩
            rcases Option.bind_eq_some_iff.mp pending with ⟨tail, tailAccepted, result⟩
            have same : captured = ⟨release, bank⟩ :: tail := (Option.some.inj result).symm
            subst captured
            have headSound := childSound (release, code) (List.mem_cons_self ..) certificate bank childAccepted
            have tailSound : ∀ child (member : child ∈ rest), ∀ certificate bank,
                replay (formed child (List.mem_cons_of_mem _ member)) env state certificate = some bank →
                  ∀ endpoint, Bank.query bank endpoint =
                    queryDen (formed child (List.mem_cons_of_mem _ member)) env state endpoint := by
              intro child member
              exact childSound child (List.mem_cons_of_mem _ member)
            intro endpoint
            have tailCorrect := ih
              (fun child member => formed child (List.mem_cons_of_mem _ member))
              remaining tail tailSound tailAccepted endpoint
            rw [Bank.query_cons, queryCaptured_cons]
            split <;> simp [headSound endpoint, tailCorrect]
          next mismatched => cases accepted

/-- Accepted replay covers the independent complete ordered denotation at every endpoint. -/
theorem replay_sound {ctx : Context} {family : Family} {origin : Expr} {code : Code} {carrier : Type}
    (formed : Formed ctx family origin code) (env : BareEnv ctx carrier) (state : carrier) :
    ∀ certificate bank, replay formed env state certificate = some bank →
      ∀ endpoint, Bank.query bank endpoint = queryDen formed env state endpoint := by
  induction formed with
  | empty =>
      intro certificate bank accepted
      cases certificate <;> simp only [replay, reduceCtorEq] at accepted
      intro endpoint
      rw [checkBank_sound accepted]
      simp only [Bank.query_nil, queryDen_empty]
  | emit value =>
      intro certificate bank accepted
      cases certificate <;> simp only [replay, reduceCtorEq] at accepted
      split at accepted
      next same =>
        intro endpoint
        rw [checkBank_sound accepted]
        simp only [Bank.query_cons, Bank.query_nil, queryDen_emit]
        rfl
      next mismatched => cases accepted
  | choice first second firstSound secondSound =>
      intro certificate bank accepted
      cases certificate <;> simp only [replay, reduceCtorEq] at accepted
      rcases Option.bind_eq_some_iff.mp accepted with ⟨firstBank, firstAccepted, pending⟩
      rcases Option.bind_eq_some_iff.mp pending with ⟨secondBank, secondAccepted, result⟩
      intro endpoint
      rw [checkBank_sound result, Bank.query_append, queryDen_choice,
        firstSound _ firstBank firstAccepted endpoint, secondSound _ secondBank secondAccepted endpoint]
  | @gate release code child childSound =>
      intro certificate bank accepted
      cases certificate <;> simp only [replay, reduceCtorEq] at accepted
      split at accepted
      next same =>
        rcases Option.bind_eq_some_iff.mp accepted with ⟨childBank, childAccepted, result⟩
        intro endpoint
        rw [checkBank_sound result, queryDen_gate]
        by_cases released : release ≤ endpoint
        · rw [if_pos released, Bank.query_raiseTime release childBank endpoint released]
          exact childSound _ childBank childAccepted endpoint
        · rw [if_neg released]
          exact Bank.query_raiseTime_before release childBank endpoint (Nat.lt_of_not_ge released)
      next mismatched => cases accepted
  | @joinCaptured children childFormed childSound =>
      intro certificate bank accepted
      cases certificate <;> simp only [replay, reduceCtorEq] at accepted
      rcases Option.bind_eq_some_iff.mp accepted with ⟨captured, childrenAccepted, result⟩
      intro endpoint
      rw [checkBank_sound result, Bank.query_flatten, queryDen_joinCaptured]
      exact replayChildren_sound children childFormed env state _ captured childSound childrenAccepted endpoint

/-- Root acceptance binds the proposed bank to this source and this captured environment. -/
theorem verify_sound {ctx : Context} {family : Family} {origin : Expr} {code : Code} {carrier : Type}
    (formed : Formed ctx family origin code) (env : BareEnv ctx carrier) (state : carrier)
    (proposed : Bank (Packet family)) (certificate : Certificate family)
    (accepted : verify formed env state proposed certificate = true) :
    ∀ endpoint, Bank.query proposed endpoint = queryDen formed env state endpoint := by
  cases result : replay formed env state certificate with
  | none => simp [verify, result] at accepted
  | some bank =>
      have same : proposed = bank := (sameBank_true_iff proposed bank).mp (by
        simpa [verify, result] using accepted)
      subst proposed
      exact replay_sound formed env state certificate bank result

/-- Predicate existence is exact over the complete future chain from any anchor. -/
theorem verify_observe_true {ctx : Context} {family : Family} {origin : Expr} {code : Code} {carrier : Type}
    (formed : Formed ctx family origin code) (env : BareEnv ctx carrier) (state : carrier)
    (proposed : Bank (Packet family)) (certificate : Certificate family)
    (accepted : verify formed env state proposed certificate = true)
    (predicate : Packet family → Bool) (anchor : Nat) :
    Bank.observe predicate proposed = true ↔
      ∃ endpoint, anchor ≤ endpoint ∧ ∃ value ∈ queryDen formed env state endpoint,
        predicate value = true := by
  simpa only [verify_sound formed env state proposed certificate accepted] using
    Bank.observe_true proposed predicate anchor

/-- Predicate absence relies on accepted whole-source coverage, without a finite horizon. -/
theorem verify_observe_false {ctx : Context} {family : Family} {origin : Expr} {code : Code} {carrier : Type}
    (formed : Formed ctx family origin code) (env : BareEnv ctx carrier) (state : carrier)
    (proposed : Bank (Packet family)) (certificate : Certificate family)
    (accepted : verify formed env state proposed certificate = true)
    (predicate : Packet family → Bool) (anchor : Nat) :
    Bank.observe predicate proposed = false ↔
      ¬∃ endpoint, anchor ≤ endpoint ∧ ∃ value ∈ queryDen formed env state endpoint,
        predicate value = true := by
  simpa only [verify_sound formed env state proposed certificate accepted] using
    Bank.observe_false proposed predicate anchor

end Minerva.Affect.DependentCode.Scheduled.Replay

/-! Exact public declaration axiom guards. -/

/-- info: 'Minerva.Affect.DependentCode.Scheduled.Replay.instDecidableEqExpr' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.Replay.instDecidableEqExpr

/-- info: 'Minerva.Affect.DependentCode.Scheduled.Replay.instDecidableEqEqPlan' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.Replay.instDecidableEqEqPlan

/-- info: 'Minerva.Affect.DependentCode.Scheduled.Replay.packetEncoding' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.Replay.packetEncoding

/-- info: 'Minerva.Affect.DependentCode.Scheduled.Replay.packetEncoding_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.Replay.packetEncoding_injective

/-- info: 'Minerva.Affect.DependentCode.Scheduled.Replay.Certificate' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.Replay.Certificate

/-- info: 'Minerva.Affect.DependentCode.Scheduled.Replay.replay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.Replay.replay

/-- info: 'Minerva.Affect.DependentCode.Scheduled.Replay.replayChildren' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.Replay.replayChildren

/-- info: 'Minerva.Affect.DependentCode.Scheduled.Replay.verify' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.Replay.verify

/-- info: 'Minerva.Affect.DependentCode.Scheduled.Replay.verify_of_replay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.Replay.verify_of_replay

/-- info: 'Minerva.Affect.DependentCode.Scheduled.Replay.replay_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.Replay.replay_sound

/-- info: 'Minerva.Affect.DependentCode.Scheduled.Replay.verify_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.Replay.verify_sound

/-- info: 'Minerva.Affect.DependentCode.Scheduled.Replay.verify_observe_true' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.Replay.verify_observe_true

/-- info: 'Minerva.Affect.DependentCode.Scheduled.Replay.verify_observe_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.Replay.verify_observe_false
