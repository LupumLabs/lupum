import Minerva.Transition.AdapterLeast
import Mathlib.Data.Finite.Prod

set_option autoImplicit false

/-!
# The clock of the hard family

 over the generic adapter model, continued from `Minerva.Transition.AdapterWitness`.
The source premises of `TheoremN` read a TM0 machine over `Bool` through `run`,
`FirstHalt`, and `haltedBy`. This module connects `run` to the Mathlib evaluation
`TM0.eval`, and it proves that the bounded clock is primitive recursive for a finite control.

Definitions. `LCfg Q` is a list configuration: the control, the scanned symbol, and the left
and right tape symbols by distance, as lists. `toCfg` reads a list configuration as a TM0
configuration through `ListBlank.mk`, and `linit` is the initial list configuration.
`stmtCode` codes a TM0 statement in `Bool ⊕ Bool`. `entry M` is the table entry of `M` at a
control and a scanned symbol, with a coded statement, and `applyEntry` applies one entry to
a list configuration. `lstep` is the partial list step, `lnext` is the total list successor
(it stutters at a halt), and `lhalted` is the halting test.

Proofs. `reaches_run` and `exists_run_of_reaches`: the configurations that `TM0.step`
reaches from the initial configuration are the run positions. `mem_eval_iff`: the value of
`StateTransition.eval` is the configuration at the first halt. `eval_dom_iff`: the domain
of `TM0.eval` is the existence of a first halt. `mem_eval_iff'`: the value of `TM0.eval` is
the right tape at the first halt. `lstep_toCfg`: the list step commutes with `TM0.step`
under `toCfg`. `toCfg_lrun`: the list run is the run of the machine. `haltedBy_eq_list`: the
list clock is `haltedBy`, for each bound. `primrec_lnext`, `primrec_lhalted`,
`primrec_lclock`, and `primrec_haltedBy`: with a finite primcodable control, the list
successor, the halting test, the list clock, and `haltedBy` are primitive recursive.
`clockComputable_of`: a computable input map gives `ClockComputable`.
`clockComputable_fin` is the same for the control `Fin n`, with any start control. The
clock counts the steps of the machine itself.

Stated, proof owed. Nothing. The module states no new proposition.

Evaluations. The module carries none; the clock checks are in
`Minerva.Transition.AdapterHardExamples`.
-/

namespace Minerva.Transition.Adapter.Hard

open Turing

/-! ## Evaluation and the first halt -/

section Eval

variable {Q : Type} [Inhabited Q]

/-- Each run position is reachable from the initial configuration. -/
theorem reaches_run (M : TM0.Machine Bool Q) (inp : List Bool) (n : ℕ) :
    StateTransition.Reaches (TM0.step M) (TM0.init inp) (run M inp n) := by
  induction n with
  | zero => exact Relation.ReflTransGen.refl
  | succ n ih =>
    rw [run_succ]
    cases h : TM0.step M (run M inp n) with
    | none =>
      have e : next M (run M inp n) = run M inp n := by unfold next; rw [h]; rfl
      rw [e]
      exact ih
    | some d =>
      have e : next M (run M inp n) = d := by unfold next; rw [h]; rfl
      rw [e]
      exact ih.tail h

/-- Each reachable configuration is a run position. -/
theorem exists_run_of_reaches {M : TM0.Machine Bool Q} {inp : List Bool} {b : TM0.Cfg Bool Q}
    (h : StateTransition.Reaches (TM0.step M) (TM0.init inp) b) : ∃ n, run M inp n = b := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ hcd ih =>
    obtain ⟨n, rfl⟩ := ih
    refine ⟨n + 1, ?_⟩
    rw [run_succ]
    unfold next
    rw [Option.mem_def.mp hcd]
    rfl

/-- The value of `StateTransition.eval` from the initial configuration is the configuration
at the first halt. -/
theorem mem_eval_iff {M : TM0.Machine Bool Q} {inp : List Bool} {b : TM0.Cfg Bool Q} :
    b ∈ StateTransition.eval (TM0.step M) (TM0.init inp) ↔
      ∃ t, FirstHalt M inp t ∧ run M inp t = b := by
  rw [StateTransition.mem_eval]
  constructor
  · rintro ⟨hr, hb⟩
    obtain ⟨n, rfl⟩ := exists_run_of_reaches hr
    have hk : haltedBy M inp n = true := by
      unfold haltedBy
      rw [hb]
      rfl
    obtain ⟨t, htn, ht⟩ := haltedBy_iff.mp hk
    refine ⟨t, ht, ?_⟩
    rw [show n = t + (n - t) by omega, run_add, iterate_of_halted ht.1]
  · rintro ⟨t, ht, rfl⟩
    exact ⟨reaches_run M inp t, Option.isNone_iff_eq_none.mp ht.1⟩

/-- The domain of `TM0.eval` is the existence of a first halt. -/
theorem eval_dom_iff (M : TM0.Machine Bool Q) (inp : List Bool) :
    (TM0.eval M inp).Dom ↔ ∃ t, FirstHalt M inp t := by
  unfold TM0.eval
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨b, hb, -⟩ := (Part.mem_map_iff _).mp hy
    obtain ⟨t, ht, -⟩ := mem_eval_iff.mp hb
    exact ⟨t, ht⟩
  · rintro ⟨t, ht⟩
    exact ⟨_, Part.mem_map _ (mem_eval_iff.mpr ⟨t, ht, rfl⟩)⟩

/-- The value of `TM0.eval` is the right tape at the first halt. -/
theorem mem_eval_iff' (M : TM0.Machine Bool Q) (inp : List Bool) (y : ListBlank Bool) :
    y ∈ TM0.eval M inp ↔ ∃ t, FirstHalt M inp t ∧ (run M inp t).Tape.right₀ = y := by
  unfold TM0.eval
  rw [Part.mem_map_iff]
  constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨t, ht, rfl⟩ := mem_eval_iff.mp hb
    exact ⟨t, ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, mem_eval_iff.mpr ⟨t, ht, rfl⟩, rfl⟩

end Eval

/-! ## The list simulator -/

section List

variable {Q : Type}

/-- A list configuration: the control, the scanned symbol, and the left and right tape
symbols by distance, as lists. It has no quotient. -/
abbrev LCfg (Q : Type) : Type := Q × Bool × List Bool × List Bool

/-- A list configuration as a TM0 configuration, through `ListBlank.mk`. -/
def toCfg (c : LCfg Q) : TM0.Cfg Bool Q :=
  ⟨c.1, ⟨c.2.1, ListBlank.mk c.2.2.1, ListBlank.mk c.2.2.2⟩⟩

/-- The initial list configuration. -/
def linit [Inhabited Q] (inp : List Bool) : LCfg Q := (default, inp.headI, [], inp.tail)

/-- The initial list configuration reads as the initial TM0 configuration. -/
theorem toCfg_linit [Inhabited Q] (inp : List Bool) :
    toCfg (linit inp : LCfg Q) = TM0.init inp := rfl

/-- A statement as a finite code: `inl false` moves left, `inl true` moves right, and
`inr b` writes `b`. -/
def stmtCode : TM0.Stmt Bool → Bool ⊕ Bool
  | .move .left => .inl false
  | .move .right => .inl true
  | .write b => .inr b

/-- The table entry at a control and a scanned symbol, with a coded statement. -/
def entry [Inhabited Q] (M : TM0.Machine Bool Q) (p : Q × Bool) : Option (Q × (Bool ⊕ Bool)) :=
  (M p.1 p.2).map fun x => (x.1, stmtCode x.2)

/-- One entry on a list configuration. A move pads the empty side with the blank through
`headI`. -/
def applyEntry (p : Q × (Bool ⊕ Bool)) (c : LCfg Q) : LCfg Q :=
  Sum.casesOn (motive := fun _ => LCfg Q) p.2
    (fun d => bif d then (p.1, c.2.2.2.headI, c.2.1 :: c.2.2.1, c.2.2.2.tail)
      else (p.1, c.2.2.1.headI, c.2.2.1.tail, c.2.1 :: c.2.2.2))
    (fun b => (p.1, b, c.2.2.1, c.2.2.2))

variable [Inhabited Q]

/-- The partial list step. -/
def lstep (M : TM0.Machine Bool Q) (c : LCfg Q) : Option (LCfg Q) :=
  (entry M (c.1, c.2.1)).map fun p => applyEntry p c

/-- The total list successor. It stutters at a halt. -/
def lnext (M : TM0.Machine Bool Q) (c : LCfg Q) : LCfg Q :=
  Option.casesOn (motive := fun _ => LCfg Q) (entry M (c.1, c.2.1)) c fun p => applyEntry p c

/-- The halting test on a list configuration. -/
def lhalted (M : TM0.Machine Bool Q) (c : LCfg Q) : Bool := (entry M (c.1, c.2.1)).isNone

/-- The list step commutes with `TM0.step` under `toCfg`. -/
theorem lstep_toCfg (M : TM0.Machine Bool Q) (c : LCfg Q) :
    (lstep M c).map toCfg = TM0.step M (toCfg c) := by
  obtain ⟨q, h, L, R⟩ := c
  unfold lstep entry toCfg TM0.step
  simp only
  cases M q h with
  | none => rfl
  | some x =>
    obtain ⟨q', s⟩ := x
    cases s with
    | move d => cases d <;> rfl
    | write b => rfl

/-- The total list successor is the partial list step with a stutter. -/
theorem lnext_eq (M : TM0.Machine Bool Q) (c : LCfg Q) : lnext M c = (lstep M c).getD c := by
  unfold lnext lstep
  cases entry M (c.1, c.2.1) <;> rfl

/-- The list successor commutes with `next` under `toCfg`. -/
theorem lnext_toCfg (M : TM0.Machine Bool Q) (c : LCfg Q) :
    toCfg (lnext M c) = next M (toCfg c) := by
  rw [lnext_eq, next, ← lstep_toCfg]
  cases lstep M c <;> rfl

/-- The list halting test is the halting test of the machine. -/
theorem lhalted_eq (M : TM0.Machine Bool Q) (c : LCfg Q) :
    lhalted M c = (TM0.step M (toCfg c)).isNone := by
  rw [← lstep_toCfg]
  unfold lhalted lstep
  cases entry M (c.1, c.2.1) <;> rfl

/-- The iterates of the list successor commute with the iterates of `next`. -/
theorem toCfg_iterate (M : TM0.Machine Bool Q) (c : LCfg Q) (n : ℕ) :
    toCfg ((lnext M)^[n] c) = (next M)^[n] (toCfg c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, lnext_toCfg]

/-- The list run is the run of the machine. -/
theorem toCfg_lrun (M : TM0.Machine Bool Q) (inp : List Bool) (n : ℕ) :
    toCfg ((lnext M)^[n] (linit inp)) = run M inp n := by
  rw [toCfg_iterate, toCfg_linit]
  rfl

/-- The list clock is `haltedBy`, step for step. -/
theorem haltedBy_eq_list (M : TM0.Machine Bool Q) (inp : List Bool) (k : ℕ) :
    haltedBy M inp k = lhalted M ((lnext M)^[k] (linit inp)) := by
  rw [lhalted_eq, toCfg_lrun]
  rfl

end List

/-! ## Primitive recursion of the clock -/

section Primrec

variable {Q : Type} [Inhabited Q] [Primcodable Q] [Finite Q]

/-- The table entry is primitive recursive: its domain is finite. -/
theorem primrec_entry (M : TM0.Machine Bool Q) : Primrec (entry M) := Primrec.dom_finite _

omit [Inhabited Q] [Finite Q] in
/-- One entry on a list configuration is primitive recursive. -/
theorem primrec_applyEntry :
    Primrec₂ (applyEntry : Q × (Bool ⊕ Bool) → LCfg Q → LCfg Q) := by
  have hq : Primrec fun x : (Q × (Bool ⊕ Bool)) × LCfg Q => x.1.1 :=
    Primrec.fst.comp Primrec.fst
  have hh : Primrec fun x : (Q × (Bool ⊕ Bool)) × LCfg Q => x.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hL : Primrec fun x : (Q × (Bool ⊕ Bool)) × LCfg Q => x.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hR : Primrec fun x : (Q × (Bool ⊕ Bool)) × LCfg Q => x.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hright : Primrec fun x : (Q × (Bool ⊕ Bool)) × LCfg Q =>
      ((x.1.1, x.2.2.2.2.headI, x.2.2.1 :: x.2.2.2.1, x.2.2.2.2.tail) : LCfg Q) :=
    hq.pair ((Primrec.list_headI.comp hR).pair
      ((Primrec.list_cons.comp hh hL).pair (Primrec.list_tail.comp hR)))
  have hleft : Primrec fun x : (Q × (Bool ⊕ Bool)) × LCfg Q =>
      ((x.1.1, x.2.2.2.1.headI, x.2.2.2.1.tail, x.2.2.1 :: x.2.2.2.2) : LCfg Q) :=
    hq.pair ((Primrec.list_headI.comp hL).pair
      ((Primrec.list_tail.comp hL).pair (Primrec.list_cons.comp hh hR)))
  have hmove : Primrec₂ fun (x : (Q × (Bool ⊕ Bool)) × LCfg Q) (d : Bool) =>
      (bif d then (x.1.1, x.2.2.2.2.headI, x.2.2.1 :: x.2.2.2.1, x.2.2.2.2.tail)
        else (x.1.1, x.2.2.2.1.headI, x.2.2.2.1.tail, x.2.2.1 :: x.2.2.2.2) : LCfg Q) :=
    Primrec.cond Primrec.snd (hright.comp Primrec.fst) (hleft.comp Primrec.fst)
  have hwrite : Primrec₂ fun (x : (Q × (Bool ⊕ Bool)) × LCfg Q) (b : Bool) =>
      ((x.1.1, b, x.2.2.2.1, x.2.2.2.2) : LCfg Q) :=
    (hq.comp Primrec.fst).pair
      (Primrec.snd.pair ((hL.comp Primrec.fst).pair (hR.comp Primrec.fst)))
  exact (Primrec.sumCasesOn (Primrec.snd.comp Primrec.fst) hmove hwrite).of_eq fun x => rfl

/-- The list successor is primitive recursive. -/
theorem primrec_lnext (M : TM0.Machine Bool Q) : Primrec (lnext M) := by
  have ho : Primrec fun c : LCfg Q => entry M (c.1, c.2.1) :=
    (primrec_entry M).comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd))
  exact (Primrec.option_casesOn ho Primrec.id
    (primrec_applyEntry.comp Primrec.snd Primrec.fst).to₂).of_eq fun c => rfl

/-- The list halting test is primitive recursive. -/
theorem primrec_lhalted (M : TM0.Machine Bool Q) : Primrec (lhalted M) := by
  have ho : Primrec fun c : LCfg Q => entry M (c.1, c.2.1) :=
    (primrec_entry M).comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd))
  have hn : Primrec fun c : LCfg Q => !(entry M (c.1, c.2.1)).isSome :=
    Primrec.not.comp (Primrec.option_isSome.comp ho)
  exact hn.of_eq fun c => by unfold lhalted; cases entry M (c.1, c.2.1) <;> rfl

omit [Finite Q] in
/-- The initial list configuration is primitive recursive in the input. -/
theorem primrec_linit : Primrec (linit : List Bool → LCfg Q) :=
  (Primrec.const default).pair (Primrec.list_headI.pair
    ((Primrec.const []).pair Primrec.list_tail))

/-- The list clock is primitive recursive in the list configuration and the bound. -/
theorem primrec_lclock (M : TM0.Machine Bool Q) :
    Primrec₂ fun (c : LCfg Q) (k : ℕ) => lhalted M ((lnext M)^[k] c) :=
  (primrec_lhalted M).comp
    (Primrec.nat_iterate Primrec.snd Primrec.fst ((primrec_lnext M).comp Primrec.snd).to₂)

/-- With a finite control, `haltedBy` is primitive recursive in the input and the bound. -/
theorem primrec_haltedBy (M : TM0.Machine Bool Q) : Primrec₂ (haltedBy M) :=
  ((primrec_lclock M).comp (primrec_linit.comp Primrec.fst) Primrec.snd).of_eq fun p =>
    (haltedBy_eq_list M p.1 p.2).symm

/-- `ClockComputable` from a computable input map, for a finite primcodable control. -/
theorem clockComputable_of (U : TM0.Machine Bool Q) {inputOf : Nat.Partrec.Code → List Bool}
    (hin : Computable inputOf) : ClockComputable U inputOf :=
  (primrec_haltedBy U).to_comp.comp (hin.comp Computable.fst) Computable.snd

end Primrec

/-- `ClockComputable` from a computable input map, for the control `Fin n` with any start
control `s`. -/
theorem clockComputable_fin {n : ℕ} (s : Fin n) (U : @TM0.Machine Bool (Fin n) ⟨s⟩)
    {inputOf : Nat.Partrec.Code → List Bool} (hin : Computable inputOf) :
    @ClockComputable (Fin n) ⟨s⟩ U inputOf :=
  @clockComputable_of (Fin n) ⟨s⟩ _ _ U inputOf hin

end Minerva.Transition.Adapter.Hard

/-- info: 'Minerva.Transition.Adapter.Hard.reaches_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.reaches_run

/-- info: 'Minerva.Transition.Adapter.Hard.exists_run_of_reaches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.exists_run_of_reaches

/-- info: 'Minerva.Transition.Adapter.Hard.mem_eval_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.mem_eval_iff

/-- info: 'Minerva.Transition.Adapter.Hard.eval_dom_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.eval_dom_iff

/-- info: 'Minerva.Transition.Adapter.Hard.mem_eval_iff'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.mem_eval_iff'

/-- info: 'Minerva.Transition.Adapter.Hard.LCfg' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.LCfg

/-- info: 'Minerva.Transition.Adapter.Hard.toCfg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.toCfg

/-- info: 'Minerva.Transition.Adapter.Hard.linit' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.linit

/-- info: 'Minerva.Transition.Adapter.Hard.toCfg_linit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.toCfg_linit

/-- info: 'Minerva.Transition.Adapter.Hard.stmtCode' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.stmtCode

/-- info: 'Minerva.Transition.Adapter.Hard.entry' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.entry

/-- info: 'Minerva.Transition.Adapter.Hard.applyEntry' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.applyEntry

/-- info: 'Minerva.Transition.Adapter.Hard.lstep' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.lstep

/-- info: 'Minerva.Transition.Adapter.Hard.lnext' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.lnext

/-- info: 'Minerva.Transition.Adapter.Hard.lhalted' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.lhalted

/-- info: 'Minerva.Transition.Adapter.Hard.lstep_toCfg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.lstep_toCfg

/-- info: 'Minerva.Transition.Adapter.Hard.lnext_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.lnext_eq

/-- info: 'Minerva.Transition.Adapter.Hard.lnext_toCfg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.lnext_toCfg

/-- info: 'Minerva.Transition.Adapter.Hard.lhalted_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.lhalted_eq

/-- info: 'Minerva.Transition.Adapter.Hard.toCfg_iterate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.toCfg_iterate

/-- info: 'Minerva.Transition.Adapter.Hard.toCfg_lrun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.toCfg_lrun

/-- info: 'Minerva.Transition.Adapter.Hard.haltedBy_eq_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.haltedBy_eq_list

/-- info: 'Minerva.Transition.Adapter.Hard.primrec_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.primrec_entry

/-- info: 'Minerva.Transition.Adapter.Hard.primrec_applyEntry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.primrec_applyEntry

/-- info: 'Minerva.Transition.Adapter.Hard.primrec_lnext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.primrec_lnext

/-- info: 'Minerva.Transition.Adapter.Hard.primrec_lhalted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.primrec_lhalted

/-- info: 'Minerva.Transition.Adapter.Hard.primrec_linit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.primrec_linit

/-- info: 'Minerva.Transition.Adapter.Hard.primrec_lclock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.primrec_lclock

/-- info: 'Minerva.Transition.Adapter.Hard.primrec_haltedBy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.primrec_haltedBy

/-- info: 'Minerva.Transition.Adapter.Hard.clockComputable_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.clockComputable_of

/-- info: 'Minerva.Transition.Adapter.Hard.clockComputable_fin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Hard.clockComputable_fin
