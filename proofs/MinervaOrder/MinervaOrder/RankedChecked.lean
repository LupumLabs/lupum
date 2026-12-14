import MinervaOrder.RankedForest

/-!
# Checked flat ranked programs

Rows own the finite coordinate domain. The checker resolves raw forest roots
and blocker ranges before constructing the literal semantic certificate. Lists
and natural arithmetic are a reference model, not a complexity or extraction claim.
-/

namespace MinervaOrder.RankedChecked

open MinervaOrder.RankedForest MinervaOrder.RankedProgram
open MinervaOrder.EnvelopeExpr MinervaOrder.SignedEnvelope

structure Row where
  height : ℕ
  rank : ℕ
  demand : ℕ
  guard : ℕ
  blockersStart : ℕ
  blockersLen : ℕ
  deriving DecidableEq, Repr

structure Syntax (n : ℕ) where
  numeric : List Numeric
  guards : List Boolean
  rows : Fin n → Row
  blockers : List ℕ

structure Limits where
  coordinates : ℕ
  numeric : ℕ
  guards : ℕ
  blockers : ℕ

variable {n : ℕ}

def Syntax.blockersAt (raw : Syntax n) (i : Fin n) : List ℕ :=
  (raw.blockers.drop (raw.rows i).blockersStart).take (raw.rows i).blockersLen

def Syntax.blockerSet (raw : Syntax n) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun j => j.val ∈ raw.blockersAt i)

def Numeric.operands : Numeric → List ℕ
  | .min a b | .max a b | .satAdd a b _ => [a, b]
  | _ => []

def Boolean.numericOperands : Boolean → List ℕ
  | .le a b | .eq a b => [a, b]
  | _ => []

def Boolean.operands : Boolean → List ℕ
  | .not a => [a]
  | .and a b | .or a b => [a, b]
  | _ => []

/-- Counts supplied occurrences, including duplicate operands. -/
def Syntax.forest (raw : Syntax n) : Bool :=
  let numericUses := raw.numeric.flatMap Numeric.operands ++
    raw.guards.flatMap Boolean.numericOperands ++ (List.ofFn raw.rows).map Row.demand
  let guardUses := raw.guards.flatMap Boolean.operands ++ (List.ofFn raw.rows).map Row.guard
  (List.range raw.numeric.length).all (fun i => numericUses.count i == 1) &&
    (List.range raw.guards.length).all (fun i => guardUses.count i == 1)

/-- Natural offsets cannot overflow; accepted ranges partition the entire storage. -/
def Syntax.ranges (raw : Syntax n) : Bool :=
  let rows := List.ofFn raw.rows
  (List.finRange n).all (fun i =>
    (raw.rows i).blockersStart == ((rows.take i.val).map Row.blockersLen).sum) &&
    (rows.map Row.blockersLen).sum == raw.blockers.length

def Numeric.width : Numeric → Bool
  | .constant value | .satAdd _ _ value => value ≤ 2 ^ 64 - 1
  | _ => true

def Syntax.widths (raw : Syntax n) : Bool :=
  raw.numeric.all Numeric.width && (List.ofFn raw.rows).all
    (fun row => row.height ≤ 2 ^ 64 - 1 && row.rank ≤ 2 ^ 64 - 1)

def Syntax.within (raw : Syntax n) (limits : Limits) : Bool :=
  n ≤ limits.coordinates && raw.numeric.length ≤ limits.numeric &&
    raw.guards.length ≤ limits.guards && raw.blockers.length ≤ limits.blockers

/-- Invalid blocker references are refused before the finite-set interpretation. -/
def Syntax.references (raw : Syntax n) : Bool := raw.blockers.all (· < n)

/-- This executable decision inspects edges, never states or numeric heights. -/
def Syntax.descending (raw : Syntax n) : Bool :=
  (List.finRange n).all (fun i => (raw.blockersAt i).all (fun j =>
    if h : j < n then (raw.rows ⟨j, h⟩).rank < (raw.rows i).rank else false))

structure Checked (raw : Syntax n) where
  numeric : List (Expr (Fin n))
  guards : List (Guard (Fin n))
  numericDecoded : scan (Numeric.decode n) raw.numeric [] = some numeric
  guardsDecoded : scan (Boolean.decode numeric) raw.guards [] = some guards
  roots : ∀ i, (raw.rows i).demand < numeric.length ∧ (raw.rows i).guard < guards.length
  forest : raw.forest = true
  ranges : raw.ranges = true
  widths : raw.widths = true
  references : raw.references = true
  descending : raw.descending = true

/-- Resource preflight precedes decoding. Refusal supplies no semantic credential. -/
def check (raw : Syntax n) (limits : Limits) : Option (Checked raw) :=
  if !raw.within limits then none else
    if hf : raw.forest = true then
      if hp : raw.ranges = true then
        if hw : raw.widths = true then
          if hb : raw.references = true then
            if hd : raw.descending = true then
              match hn : scan (Numeric.decode n) raw.numeric [] with
              | none => none
              | some numeric =>
                match hg : scan (Boolean.decode numeric) raw.guards [] with
                | none => none
                | some guards =>
                  if hr : ∀ i, (raw.rows i).demand < numeric.length ∧
                      (raw.rows i).guard < guards.length then
                    some ⟨numeric, guards, hn, hg, hr, hf, hp, hw, hb, hd⟩
                  else none
            else none
          else none
        else none
      else none
    else none

theorem check_within (raw : Syntax n) (limits : Limits) (checked : Checked raw)
    (accepted : check raw limits = some checked) : raw.within limits = true := by
  cases hw : raw.within limits with
  | false => simp [check, hw] at accepted
  | true => rfl

def Checked.program {raw : Syntax n} (checked : Checked raw) : Program (Fin n) := fun i =>
  ⟨checked.numeric[(raw.rows i).demand]'(checked.roots i).1,
    checked.guards[(raw.rows i).guard]'(checked.roots i).2, raw.blockerSet i⟩

theorem Checked.ranked {raw : Syntax n} (checked : Checked raw) :
    Ranked checked.program (fun i => (raw.rows i).rank) := by
  intro i j hj
  have edge : j.val ∈ raw.blockersAt i := by
    simpa [Checked.program, Syntax.blockerSet] using hj
  have allRows := List.all_eq_true.mp checked.descending
  have row := allRows i (by simp)
  have block := List.all_eq_true.mp row j.val edge
  simpa only [Fin.eta, dif_pos j.isLt, decide_eq_true_eq] using block

/-- Acceptance constructs support, blocking, and global rank evidence for these roots. -/
theorem Checked.certificate {raw : Syntax n} (checked : Checked raw) :
    MinervaOrder.RankedDemand.Certificate
      (target (h := fun i => (raw.rows i).height) checked.program)
      (demand checked.program) (fun i => (raw.rows i).rank) :=
  MinervaOrder.RankedProgram.certificate checked.program checked.ranked

end MinervaOrder.RankedChecked

/-- info: 'MinervaOrder.RankedChecked.check_within' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.RankedChecked.check_within

/-- info: 'MinervaOrder.RankedChecked.Checked.ranked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RankedChecked.Checked.ranked

/-- info: 'MinervaOrder.RankedChecked.Checked.certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RankedChecked.Checked.certificate
