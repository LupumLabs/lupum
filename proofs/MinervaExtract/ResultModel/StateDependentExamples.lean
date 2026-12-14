import ResultModel.StateDependent

namespace MinervaExtract.ResultModel.State.Examples

open Aeneas Aeneas.Std Result

private def Tail : Computation Nat String Nat → Type
  | .ok (.Ok n, s) => Fin (n + s + 1)
  | _ => Unit

private def Target : (r : Computation Nat String Nat) → Tail r → Type
  | .ok (.Ok _, s), t => Nat × Fin (t.val + 1) × Fin (s + 1)
  | _, _ => Empty

private def step (n s : Nat) (t : Tail (ok (.Ok n, s))) :
    Computation (Target (ok (.Ok n, s)) t) String Nat :=
  ok (.Ok (n, ⟨t.val, Nat.lt_succ_self _⟩, ⟨s, Nat.lt_succ_self _⟩), s + 1)

private def erase : ∀ r t, Target r t → Nat
  | .ok (.Ok _, _), _, p => p.1
  | .ok (.Err _, _), _, p => nomatch p
  | .fail _, _, p => nomatch p
  | .div, _, p => nomatch p

private def next (n s : Nat) : Computation Nat String Nat := ok (.Ok n, s + 1)

theorem actual_state_tail :
    extendTail (T := Tail) (B := Target) step (ok (.Ok 2, 3)) (⟨4, by decide⟩ : Fin 6) =
      ok (.Ok (2, (⟨4, by decide⟩ : Fin 5), (⟨3, by decide⟩ : Fin 4)), 4) := rfl

theorem empty_targets (e : String) (f : Error) (s : Nat) :
    extendTail (T := Tail) (B := Target) step (ok (.Err e, s)) () = ok (.Err e, s) ∧
    extendTail (T := Tail) (B := Target) step (fail f) () = fail f ∧
    extendTail (T := Tail) (B := Target) step div () = div := ⟨rfl, rfl, rfl⟩

theorem dependent_erasure (r : Computation Nat String Nat) (t : Tail r) :
    mapValue (erase r t) (extendTail (T := Tail) (B := Target) step r t) = chain r next :=
  extendTail_erases step erase next (fun _ _ _ => rfl) r t

private def refuse (n s : Nat) (t : Tail (ok (.Ok n, s))) :
    Computation (Target (ok (.Ok n, s)) t) String Nat := ok (.Err "capacity", s + 1)

theorem refusal_after_write :
    extendTail (T := Tail) (B := Target) refuse (ok (.Ok 2, 3)) (⟨4, by decide⟩ : Fin 6) =
      ok (.Err "capacity", 4) := rfl

theorem refusal_keeps_updated_state :
    extendTail (T := Tail) (B := Target) refuse (ok (.Ok 2, 3)) (⟨4, by decide⟩ : Fin 6) ≠
      ok (.Err "capacity", 3) := by
  intro same
  have wrong : (4 : Nat) = 3 := congrArg Prod.snd (Result.ok.inj same)
  cases wrong

theorem tail_projection (r : Computation Nat String Nat) (t : Tail r) :
    extendTail (T := fun q => Tail q × Bool) (B := fun q d => Target q d.1)
        (fun n s d => step n s d.1) r (t, false) =
      extendTail (T := fun q => Tail q × Bool) (B := fun q d => Target q d.1)
        (fun n s d => step n s d.1) r (t, true) := by
  exact (extendTail_reindex (T := Tail) (D := fun q => Tail q × Bool) (B := Target)
    (fun _ d => d.1) step r (t, false)).trans
      (extendTail_reindex (T := Tail) (D := fun q => Tail q × Bool) (B := Target)
        (fun _ d => d.1) step r (t, true)).symm

theorem intermediate_state :
    extendTail (T := Tail) (B := Target) step
        (chain (ok (.Ok (1 : Nat), (2 : Nat))) (fun n s => ok (.Ok (n + 1), s + 2)))
        (⟨5, by decide⟩ : Fin 7) =
      ok (.Ok (2, (⟨5, by decide⟩ : Fin 6), (⟨4, by decide⟩ : Fin 5)), 5) := rfl

private def widen (n : Fin 2) : Fin 3 := ⟨n.val, Nat.lt_trans n.isLt (by decide)⟩

theorem inclusion_observation (r : Computation (Fin 2) String Nat) :
    mapValue (fun n : Fin 3 => n.val) (mapValue widen r) =
      mapValue (fun n : Fin 2 => n.val) r :=
  mapValue_observation widen _ _ (fun _ => rfl) r

theorem changed_payload_not_erasure :
    mapValue id (mapValue Bool.not (ok (.Ok false, 9) : Computation Bool String Nat)) ≠
      mapValue id (ok (.Ok false, 9) : Computation Bool String Nat) := by
  intro same
  have impossible : true = false :=
    core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok.inj same))
  cases impossible

-- A tail or payload from the preceding state cannot be reused at the returned state.
example (_t : Tail (ok (.Ok 2, 3))) : True := by
  fail_if_success
    have wrong := extendTail (T := Tail) (B := Target) step (ok (.Ok 2, 4)) _t
  -- State 4 requires Fin 5; Fin 4 retains state 3's payload bound.
  fail_if_success
    have wrong : Computation (Nat × Fin 6 × Fin 4) String Nat :=
      extendTail (T := Tail) (B := Target) step (ok (.Ok 2, 4)) (⟨5, by decide⟩ : Fin 7)
  trivial

end MinervaExtract.ResultModel.State.Examples

/-- info: 'MinervaExtract.ResultModel.State.Examples.actual_state_tail' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.Examples.actual_state_tail

/-- info: 'MinervaExtract.ResultModel.State.Examples.empty_targets' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.Examples.empty_targets

/-- info: 'MinervaExtract.ResultModel.State.Examples.dependent_erasure' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.Examples.dependent_erasure

/-- info: 'MinervaExtract.ResultModel.State.Examples.refusal_after_write' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.Examples.refusal_after_write

/-- info: 'MinervaExtract.ResultModel.State.Examples.refusal_keeps_updated_state' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.Examples.refusal_keeps_updated_state

/-- info: 'MinervaExtract.ResultModel.State.Examples.tail_projection' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.Examples.tail_projection

/-- info: 'MinervaExtract.ResultModel.State.Examples.intermediate_state' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.Examples.intermediate_state

/-- info: 'MinervaExtract.ResultModel.State.Examples.inclusion_observation' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.Examples.inclusion_observation

/-- info: 'MinervaExtract.ResultModel.State.Examples.changed_payload_not_erasure' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.Examples.changed_payload_not_erasure
