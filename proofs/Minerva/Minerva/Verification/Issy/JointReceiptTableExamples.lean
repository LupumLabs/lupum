import Minerva.Verification.Issy.JointReceiptTable

/-! Two externally named frame positions have identical generated issue data,
the same successful prelude, and the same complete two-call returns. -/

namespace Minerva.Verification.Issy.JointReceiptTable.Examples

open Aeneas Aeneas.Std Result issy_lifecycle bounds shared_bounds
open Minerva.Verification.ReceiptLetJoin
open SharedBoundsFutureCore

private def root : State :=
  ⟨⟨⟨⟨3#u32, 6#u32⟩⟩, ⟨⟨1#u32, 2#u32⟩⟩, ⟨2#u32⟩⟩,
    by constructor <;> unfold BoundsObservation.Valid <;> decide⟩

def issuance : Issuance :=
  ⟨3#u32, 6#u32, 1#u32, 2#u32, 2#u32, root, by rw [SharedBoundsGenerated.issue_complete]; rfl⟩

/-- The external registration assigns the two equal generated issuance values
to distinct modeled occurrences. -/
def registry : Registration [issuance, issuance] Bool (fun _ => issuance) where
  position := fun issuer => if issuer then ⟨1, by decide⟩ else ⟨0, by decide⟩
  unique := by
    intro a b same
    cases a <;> cases b <;> first | rfl | cases (by simpa using congrArg Fin.val same : False)
  recorded := by intro issuer; cases issuer <;> rfl

private def prelude : Request := ⟨.Left, 3#u32, 8#u32, 11#u32⟩

private def siteAt (position : Fin [issuance, issuance].length) : CallSite [issuance, issuance] where
  position := position
  prior := [(prelude, SharedBoundsGenerated.complete [issuance, issuance][position].root.val prelude)]
  current := afterCall [issuance, issuance][position].root prelude
  reached := .cons (actual_step _ _) (.nil _)
  request := SharedBoundsFollowup.refusalRequest

def domain : Domain registry where
  names := [false, true]
  distinct := by decide
  site := fun n => siteAt (registry.position n.val)
  registered := by intro n; rfl

def atIssuer (issuer : Bool) : Row domain :=
  rowFor domain ⟨issuer, by cases issuer <;> simp [domain]⟩

/-- Both emitted rows come from evaluating the table in its declared order. -/
theorem two_rows : table domain = ok [atIssuer false, atIssuer true] := (table_exact domain).1

/-- Both complete issue inputs and roots, prior traces, current owners,
requests, raw first and second returns, and whole generated returns agree.
The original receipt sites occupy distinct registered positions. -/
theorem equal_registered_runs :
    let a := atIssuer false
    let b := atIssuer true
    let c := domain.site a.input
    let d := domain.site b.input
    a.input.val ≠ b.input.val ∧ c.position ≠ d.position ∧ c.issued ≠ d.issued ∧
      [issuance, issuance][c.position] = [issuance, issuance][d.position] ∧
      shared_bounds_client.issue 3#u32 6#u32 1#u32 2#u32 2#u32 = ok (.Ok c.root.val) ∧
      shared_bounds_client.issue 3#u32 6#u32 1#u32 2#u32 2#u32 = ok (.Ok d.root.val) ∧
      c.prior = d.prior ∧ c.prior.length = 1 ∧ c.current = d.current ∧ c.request = d.request ∧
      a.first.reply = b.first.reply ∧ a.second.reply = b.second.reply ∧
      SignedReceiptLet.erase a.answer = SignedReceiptLet.erase b.answer ∧
      SharedBounds.invoke_with_followup c.current.val c.request = ok (SignedReceiptLet.erase a.answer) ∧
      SharedBounds.invoke_with_followup d.current.val d.request = ok (SignedReceiptLet.erase b.answer) := by
  let a := atIssuer false
  let b := atIssuer true
  let c := domain.site a.input
  let d := domain.site b.input
  have names : a.input.val ≠ b.input.val := by decide
  have separate := registered_issuances registry names c d (domain.registered a.input) (domain.registered b.input)
  exact ⟨names, by decide, separate.2.2, rfl, issuance.returned, issuance.returned, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, SignedReceiptLet.erase_actual a.answer, SignedReceiptLet.erase_actual b.answer⟩

/-- Both crossed pairs can be assembled from the independent marginals of
this very table. Only the two pairs from their own positions survive the join. -/
theorem crossed_marginals_rejected :
    let a := atIssuer false
    let b := atIssuer true
    ∃ rows, table domain = ok rows ∧ join rows = [(a.first, a.second), (b.first, b.second)] ∧
      (a.first, b.second) ∈ (firsts rows).product (seconds rows) ∧
      (b.first, a.second) ∈ (firsts rows).product (seconds rows) ∧
      (a.first, a.second) ∈ join rows ∧ (b.first, b.second) ∈ join rows ∧
      (a.first, b.second) ∉ join rows ∧ (b.first, a.second) ∉ join rows := by
  let a := atIssuer false
  let b := atIssuer true
  let rows := [a,b]
  have ha : a ∈ rows := .head _
  have hb : b ∈ rows := .tail _ (.head _)
  have left (x : Row domain) (hx : x ∈ rows) : x.first ∈ firsts rows := List.mem_map.mpr ⟨x, hx, rfl⟩
  have right (x : Row domain) (hx : x ∈ rows) : x.second ∈ seconds rows := List.mem_map.mpr ⟨x, hx, rfl⟩
  exact ⟨rows, two_rows, rfl, List.mem_product.mpr ⟨left a ha, right b hb⟩,
    List.mem_product.mpr ⟨left b hb, right a ha⟩,
    (common_row_iff rows _ _).mpr ⟨a, ha, rfl, rfl⟩, (common_row_iff rows _ _).mpr ⟨b, hb, rfl, rfl⟩,
    different_issuers rows _ _ (by decide), different_issuers rows _ _ (by decide)⟩

/-- The prelude consumes one credit. The first call refuses with the retained
lower bound, the second enters on that exact owner and spends the last credit. -/
theorem continuing_refusal {rows : List (Row domain)} (returned : table domain = ok rows) (issuer : Bool) :
    let row := atIssuer issuer
    let site := domain.site row.input
    let first := row.first.reply
    let second := row.second.reply
    row ∈ rows ∧
      site.prior = [(prelude, SharedBoundsGenerated.complete issuance.root.val prelude)] ∧
      SharedBounds.invoke site.current.val site.request = ok first ∧
      first.invocation.decision = .Refused .Unordered ∧ first.invocation.canonical = .Err ⟨3#u32⟩ ∧
      first.owner = site.current.val ∧ first.owner.allowance.remaining = 1#u32 ∧
      second.invocation.request = SharedBoundsFollowup.followupRequest first.invocation ∧
      second.invocation.request = ⟨.Right, 0#u32, 4294967295#u32, 3#u32⟩ ∧
      SharedBounds.invoke first.owner second.invocation.request = ok second ∧
      second.invocation.canonical = .Ok 1#u32 ∧ second.owner.allowance.remaining = 0#u32 ∧
      second.owner ≠ first.owner ∧
      SharedBounds.invoke_with_followup site.current.val site.request =
        ok ⟨first.invocation, second.invocation, second.owner⟩ := by
  cases Result.ok.inj (two_rows.symm.trans returned)
  cases issuer <;>
    refine ⟨by simp, rfl, (atIssuer _).first.entered, rfl, rfl, rfl, rfl, rfl, rfl,
      (atIssuer _).second.entered, rfl, rfl, ?_, SignedReceiptLet.erase_actual (atIssuer _).answer⟩ <;>
    intro same <;>
    exact (by decide : (0 : Nat) ≠ 1) (congrArg (fun owner : SharedBounds => owner.allowance.remaining.val) same)

end Minerva.Verification.Issy.JointReceiptTable.Examples

/-- info: 'Minerva.Verification.Issy.JointReceiptTable.Examples.issuance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.JointReceiptTable.Examples.issuance

/-- info: 'Minerva.Verification.Issy.JointReceiptTable.Examples.registry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.JointReceiptTable.Examples.registry

/-- info: 'Minerva.Verification.Issy.JointReceiptTable.Examples.domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.JointReceiptTable.Examples.domain

/-- info: 'Minerva.Verification.Issy.JointReceiptTable.Examples.atIssuer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.JointReceiptTable.Examples.atIssuer

/-- info: 'Minerva.Verification.Issy.JointReceiptTable.Examples.two_rows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.JointReceiptTable.Examples.two_rows

/-- info: 'Minerva.Verification.Issy.JointReceiptTable.Examples.equal_registered_runs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.JointReceiptTable.Examples.equal_registered_runs

/-- info: 'Minerva.Verification.Issy.JointReceiptTable.Examples.crossed_marginals_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.JointReceiptTable.Examples.crossed_marginals_rejected

/-- info: 'Minerva.Verification.Issy.JointReceiptTable.Examples.continuing_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.JointReceiptTable.Examples.continuing_refusal
