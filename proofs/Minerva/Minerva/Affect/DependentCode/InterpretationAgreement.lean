import Minerva.Affect.DependentCode.Interpretation

/-! Evaluation depends only on the root and the whole packets it can look up. -/

namespace Minerva.Affect.DependentCode

/-- Lookup-preserving weakening preserves evaluation at agreeing environment points.
No field-origin law or formation of the target context is required. -/
theorem eval_weaken_of_agreement {source target : Context} {S T : Type}
    {e : Expr} {sort : JSort} (inclusion : Context.Inclusion source target)
    (h : Has source e sort) (before : BareEnv source S) (after : BareEnv target T)
    (s : S) (t : T) (roots : after.root t = before.root s)
    (packets : ∀ (f : Family) (j : Nat) (r : Expr)
      (lookup : source[j]? = some ⟨f, r⟩),
      after.packet f j r (inclusion j ⟨f, r⟩ lookup) t = before.packet f j r lookup s) :
    evalOperation (h.weaken inclusion) after t = evalOperation h before s := by
  cases h with
  | root => exact roots
  | tri _ => rfl
  | bit _ => rfl
  | ordinalConst _ _ _ => rfl
  | pair left right =>
    exact Prod.ext (eval_weaken_of_agreement inclusion left before after s t roots packets)
      (eval_weaken_of_agreement inclusion right before after s t roots packets)
  | fst paired =>
    exact congrArg Prod.fst
      (eval_weaken_of_agreement inclusion paired before after s t roots packets)
  | snd paired =>
    exact congrArg Prod.snd
      (eval_weaken_of_agreement inclusion paired before after s t roots packets)
  | field lookup _ => exact packets _ _ _ lookup
  | pack _ value => exact eval_weaken_of_agreement inclusion value before after s t roots packets
  | ordinalZero origin =>
    exact congrArg (fun d : Fin 3 => (⟨d, ⟨0, by omega⟩⟩ : Packet .ordinal))
      (eval_weaken_of_agreement inclusion origin before after s t roots packets)
  | ordinalLast origin =>
    exact congrArg (fun d : Fin 3 => (⟨d, Fin.last (d.val + 1)⟩ : Packet .ordinal))
      (eval_weaken_of_agreement inclusion origin before after s t roots packets)
  | bitsFill origin bit =>
    exact congrArg₂ (fun p : Packet .ordinal => fun b : Bool => (⟨p, fun _ => b⟩ : Packet .bits))
      (eval_weaken_of_agreement inclusion origin before after s t roots packets)
      (eval_weaken_of_agreement inclusion bit before after s t roots packets)
  | bitsPattern origin head rest =>
    have bits :
        (evalOperation (head.weaken inclusion) after t, evalOperation (rest.weaken inclusion) after t) =
          (evalOperation head before s, evalOperation rest before s) := Prod.ext
      (eval_weaken_of_agreement inclusion head before after s t roots packets)
      (eval_weaken_of_agreement inclusion rest before after s t roots packets)
    exact congrArg₂ (fun p : Packet .ordinal => fun bs : Bool × Bool =>
      (⟨p, fun i => if i.val = 0 then bs.1 else bs.2⟩ : Packet .bits))
      (eval_weaken_of_agreement inclusion origin before after s t roots packets) bits
  | convert value _ => exact eval_weaken_of_agreement inclusion value before after s t roots packets
termination_by sizeOf e
decreasing_by all_goals simp_all <;> omega

end Minerva.Affect.DependentCode

/-- info: 'Minerva.Affect.DependentCode.eval_weaken_of_agreement' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.eval_weaken_of_agreement
