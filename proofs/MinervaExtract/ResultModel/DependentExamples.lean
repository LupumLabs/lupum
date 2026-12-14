import ResultModel.Dependent

namespace MinervaExtract.ResultModel.Dependent.Examples

open Aeneas Aeneas.Std Result

private def Tail : Computation Nat String → Type
  | .ok (.Ok n) => Fin (n + 1)
  | _ => Unit

private def Target : (r : Computation Nat String) → Tail r → Type
  | .ok (.Ok _), t => Fin (t.val + 1)
  | _, _ => Empty

private def step (n : Nat) (t : Tail (ok (.Ok n))) :
    Computation (Target (ok (.Ok n)) t) String :=
  ok (.Ok ⟨t.val, Nat.lt_succ_self _⟩)

theorem actual_tail : extendTail (T := Tail) (B := Target) step
    (ok (.Ok 2)) (⟨1, by decide⟩ : Fin 3) = ok (.Ok (⟨1, by decide⟩ : Fin 2)) := rfl

/-- Propagation requires no inhabitant of the target fibre. -/
theorem empty_targets (e : String) (f : Error) :
    extendTail (T := Tail) (B := Target) step (ok (.Err e)) () = ok (.Err e) ∧
    extendTail (T := Tail) (B := Target) step (fail f) () = fail f ∧
    extendTail (T := Tail) (B := Target) step div () = div := ⟨rfl, rfl, rfl⟩

theorem distinct_evidence :
    certifyType (E := String) (fun _ : Unit => Bool) (ok (.Ok ())) (fun _ _ => false) ≠
      certifyType (E := String) (fun _ : Unit => Bool) (ok (.Ok ())) (fun _ _ => true) := by
  intro h
  have same : false = true := congrArg (fun p : Σ _ : Unit, Bool => p.2)
    (core.result.Result.Ok.inj (Result.ok.inj h))
  cases same

-- The preceding result determines which tail and target can be used.
example (_t : Tail (ok (.Ok 1))) : True := by
  fail_if_success
    have wrong := extendTail (T := Tail) (B := Target) step (ok (.Ok 2)) _t
  fail_if_success
    have wrong : Computation (Fin 3) String :=
      extendTail (T := Tail) (B := Target) step (ok (.Ok 2)) (⟨1, by decide⟩ : Fin 3)
  trivial

end MinervaExtract.ResultModel.Dependent.Examples

/-- info: 'MinervaExtract.ResultModel.Dependent.Examples.actual_tail' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.Dependent.Examples.actual_tail

/-- info: 'MinervaExtract.ResultModel.Dependent.Examples.empty_targets' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.Dependent.Examples.empty_targets

/-- info: 'MinervaExtract.ResultModel.Dependent.Examples.distinct_evidence' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.Dependent.Examples.distinct_evidence
