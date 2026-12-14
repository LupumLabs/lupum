import EvidenceQuery.Funs

namespace EvidenceQuery.Factory

open Aeneas Aeneas.Std evidence_query

/-- Entering a child may increase local work; the enclosing phase or request still decreases. -/
def workRank (rows : Slice Predecessor) (requests : Slice factory.Request)
    (state : factory.State) : Nat × Nat × Nat :=
  match state.phase with
  | .Producer cursor => (requests.val.length - cursor.val, 4, 0)
  | .Factory token remaining => (requests.val.length - token.position.val, 3, remaining.val)
  | .Child token cursor =>
      (requests.val.length - token.position.val, 2, 2 * (rows.val.length - cursor.val) + 1)
  | .Insert token cursor _ =>
      (requests.val.length - token.position.val, 2, 2 * (rows.val.length - cursor.val))
  | .Retire token => (requests.val.length - token.position.val, 1, 0)
  | .Complete => (0, 0, 0)

def WorkLess (rows : Slice Predecessor) (requests : Slice factory.Request) :
    factory.State → factory.State → Prop :=
  InvImage (Prod.Lex (fun a b : Nat => a < b)
    (Prod.Lex (fun a b : Nat => a < b) (fun a b : Nat => a < b))) (workRank rows requests)

theorem work_wellFounded (rows : Slice Predecessor) (requests : Slice factory.Request) :
    WellFounded (WorkLess rows requests) :=
  InvImage.wf _ (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel)).wf

end EvidenceQuery.Factory

/-- info: 'EvidenceQuery.Factory.workRank' depends on axioms: [propext] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.workRank

/-- info: 'EvidenceQuery.Factory.WorkLess' depends on axioms: [propext] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.WorkLess

/-- info: 'EvidenceQuery.Factory.work_wellFounded' depends on axioms: [propext] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.work_wellFounded
