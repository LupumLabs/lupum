import Minerva.Verification.Issy.SignedReceiptLet

/-! A finite joint table for the generated two-call shared-bounds caller.
Each listed occurrence selects one reached call in an externally registered
frame. Both projections retain that domain and its protected position. -/

namespace Minerva.Verification.Issy.JointReceiptTable

open Aeneas Aeneas.Std Result issy_lifecycle shared_bounds
open Minerva.Verification.ReceiptLetJoin
open SignedReceiptLet (Answer Suffix continuation)

variable {frame : List Issuance} {Name : Type} {event : Name → Issuance}
variable {registry : Registration frame Name event}

/-- Each listed external occurrence names one reached call. The registration
supplies the occurrence assignment, and sites are required only inside this domain. -/
structure Domain (registry : Registration frame Name event) where
  names : List Name
  distinct : names.Nodup
  site : {n // n ∈ names} → CallSite frame
  registered : ∀ n, (site n).position = registry.position n.val

abbrev Input (d : Domain registry) := {n // n ∈ d.names}

structure Row (d : Domain registry) where
  input : Input d
  suffix : Suffix (d.site input).issued

def Row.answer {d : Domain registry} (r : Row d) : Answer frame := ⟨(d.site r.input).issued, r.suffix⟩

/-- The first projection keeps the full native first return and the reached
call, including the protected position and the path from the issuing root. -/
structure First (d : Domain registry) where
  input : Input d
  reply : Reply
  entered : (d.site input).invoke = ok reply

/-- The second projection carries its native return and its actual input
equation at this declared call's middle owner. -/
structure Second (d : Domain registry) where
  input : Input d
  reply : Reply
  entered : SharedBounds.invoke (d.site input).issued.reply.owner
    (SharedBoundsFollowup.followupRequest (d.site input).issued.reply.invocation) = ok reply

def Row.first {d : Domain registry} (r : Row d) : First d :=
  ⟨r.input, r.answer.1.reply, r.answer.1.actual⟩

def Row.second {d : Domain registry} (r : Row d) : Second d :=
  ⟨r.input, r.suffix.second, r.suffix.entered⟩

/-- The external registration binds the selected frame event to the entire
native path from its issuing root. -/
theorem Row.origin {d : Domain registry} (r : Row d) :
    let site := d.site r.input
    let issuance := event r.input.val
    site.position = registry.position r.input.val ∧ frame.get site.position = issuance ∧
    shared_bounds_client.issue issuance.leftLower issuance.leftUpper issuance.rightLower
      issuance.rightUpper issuance.allowance = ok (.Ok issuance.root.val) ∧
    SharedBoundsFutureCore.calls.Path site.prior issuance.root site.current := by
  let site := d.site r.input
  have entry : frame.get site.position = event r.input.val :=
    (congrArg frame.get (d.registered r.input)).trans (registry.recorded r.input.val)
  exact ⟨d.registered r.input, entry, (event r.input.val).returned, entry ▸ site.reached⟩

/-- The operational relation is specified directly with the three extracted
equations and the exact selected request. Its witness belongs to the input domain. -/
def NativePair (d : Domain registry) (l : First d) (r : Second d) : Prop :=
  ∃ n : Input d, l.input = n ∧ r.input = n ∧
    SharedBounds.invoke (d.site n).current.val (d.site n).request = ok l.reply ∧
    SharedBounds.invoke l.reply.owner (SharedBoundsFollowup.followupRequest l.reply.invocation) = ok r.reply ∧
    r.reply.invocation.request = SharedBoundsFollowup.followupRequest l.reply.invocation ∧
    SharedBounds.invoke_with_followup (d.site n).current.val (d.site n).request =
      ok ⟨l.reply.invocation, r.reply.invocation, r.reply.owner⟩

theorem Row.native {d : Domain registry} (r : Row d) : NativePair d r.first r.second := by
  let i := (d.site r.input).issued
  exact ⟨r.input, rfl, rfl, i.actual, r.suffix.entered,
    SharedBoundsGenerated.request_retained _ _ _ r.suffix.entered, SignedReceiptLet.erase_actual r.answer⟩

/-- The certified binder's expected row at one reached input. -/
def rowFor (d : Domain registry) (n : Input d) : Row d := ⟨n, continuation (d.site n).issued⟩

/-- Run the whole generated caller. Its returned second invocation and final
owner supply the row. The first issued return and its middle owner are
identified by inversion of this particular call. -/
def emit (d : Domain registry) (n : Input d) : Result (Row d) :=
  let site := d.site n
  match actual : SharedBounds.invoke_with_followup site.current.val site.request with
  | .ok whole =>
    let i := site.issued
    have path := SignedReceiptLet.actual_path site whole actual
    have first : i.reply.invocation = whole.first := congrArg TwoReply.first path.2.2.2
    let suffix : Suffix i :=
      ⟨payload i.reply.invocation.canonical, rfl, ⟨whole.second, whole.owner⟩, by
        rw [first]
        exact path.2.1⟩
    ok ⟨n, suffix⟩
  | .fail error => .fail error
  | .div => .div

theorem emit_exact (d : Domain registry) (n : Input d) :
    emit d n = ok (rowFor d n) := by
  let site := d.site n
  have returned := (SignedReceiptLet.caller_exact site).2
  dsimp only [emit]
  split
  next whole actual =>
    cases Result.ok.inj (actual.symm.trans returned)
    rfl
  next _ actual => rw [returned] at actual; contradiction
  next actual => rw [returned] at actual; contradiction

/-- Each entry evaluates one generated two-call caller, in domain order. -/
def table (d : Domain registry) : Result (List (Row d)) := d.names.attach.mapM (emit d)

private theorem collect (d : Domain registry) (inputs : List (Input d)) :
    inputs.mapM (emit d) = ok (inputs.map (rowFor d)) := by
  induction inputs with
  | nil => rfl
  | cons head tail ih =>
    rw [List.mapM_cons, emit_exact, ih]
    rfl

theorem table_exact (d : Domain registry) :
    table d = ok (d.names.attach.map (rowFor d)) ∧
      (d.names.attach.map (rowFor d)).length = d.names.length :=
  ⟨collect d _, by simp⟩

/-- Erasing rows to their registered names recovers the ordered domain exactly. -/
theorem table_names (d : Domain registry) {rows : List (Row d)} (returned : table d = ok rows) :
    rows.map (fun r => r.input.val) = d.names ∧ (rows.map (fun r => r.input.val)).Nodup := by
  have names : rows.map (fun r => r.input.val) = d.names := by
    rw [← Result.ok.inj ((table_exact d).1.symm.trans returned), List.map_map]
    change d.names.attach.map Subtype.val = d.names
    simp
  exact ⟨names, names.symm ▸ d.distinct⟩

/-- Every listed name produces one row and no unlisted call is emitted. -/
theorem mem_table_iff (d : Domain registry) {rows : List (Row d)} (returned : table d = ok rows) (r : Row d) :
    r ∈ rows ↔ ∃ n : Input d, rowFor d n = r := by
  rw [← Result.ok.inj ((table_exact d).1.symm.trans returned)]
  simp

def firsts {d : Domain registry} (rows : List (Row d)) : List (First d) := rows.map Row.first
def seconds {d : Domain registry} (rows : List (Row d)) : List (Second d) := rows.map Row.second

/-- Join independently projected marginals from the same domain using the
actual first site's frame position and the second occurrence's registry entry. -/
def join {d : Domain registry} (rows : List (Row d)) : List (First d × Second d) :=
  (firsts rows).flatMap fun l =>
    ((seconds rows).filter fun r => decide ((d.site l.input).position = registry.position r.input.val)).map
      fun r => (l, r)

theorem mem_join_iff {d : Domain registry} (rows : List (Row d)) (l : First d) (r : Second d) :
    (l,r) ∈ join rows ↔ l ∈ firsts rows ∧ r ∈ seconds rows ∧ (d.site l.input).position = registry.position r.input.val := by
  simp only [join, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨left, hl, right, ⟨hr, same⟩, rfl, rfl⟩
    exact ⟨hl, hr, same⟩
  · rintro ⟨hl, hr, same⟩
    exact ⟨l, hl, r, ⟨hr, same⟩, rfl, rfl⟩

private theorem row_eq {d : Domain registry} {a b : Row d} (same : a.input = b.input) : a = b := by
  rcases a with ⟨x, a⟩
  rcases b with ⟨y, b⟩
  change x = y at same
  subst y
  rw [a.eq_continuation, b.eq_continuation]

/-- A joined pair comes from a single original row. The protected position
identifies its registered name, which has one reached call in this domain. -/
theorem common_row_iff {d : Domain registry} (rows : List (Row d)) (l : First d) (r : Second d) :
    (l,r) ∈ join rows ↔ ∃ row ∈ rows, row.first = l ∧ row.second = r := by
  rw [mem_join_iff]
  constructor
  · rintro ⟨hl, hr, same⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hl
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hr
    have key : a.input = b.input := Subtype.ext (registry.unique ((d.registered a.input).symm.trans same))
    cases row_eq key
    exact ⟨a, ha, rfl, rfl⟩
  · rintro ⟨row, included, rfl, rfl⟩
    exact ⟨List.mem_map.mpr ⟨row, included, rfl⟩, List.mem_map.mpr ⟨row, included, rfl⟩,
      d.registered row.input⟩

/-- Soundness and completeness concern the original, registered calls on the
declared finite input only. The native specification is independent of table evaluation. -/
theorem native_join_iff (d : Domain registry) {rows : List (Row d)} (returned : table d = ok rows)
    (l : First d) (r : Second d) : (l,r) ∈ join rows ↔ NativePair d l r := by
  rw [common_row_iff]
  constructor
  · rintro ⟨row, _, rfl, rfl⟩
    exact row.native
  · obtain ⟨li, first, firstCall⟩ := l
    obtain ⟨ri, second, secondCall⟩ := r
    rintro ⟨n, hl, hr, enteredFirst, enteredSecond, _, _⟩
    change li = n at hl
    change ri = n at hr
    subst li
    subst ri
    have one : first = (d.site n).issued.reply := Result.ok.inj (enteredFirst.symm.trans (d.site n).issued.actual)
    subst first
    have two : second = (continuation (d.site n).issued).second :=
      Result.ok.inj (enteredSecond.symm.trans (continuation (d.site n).issued).entered)
    subst second
    exact ⟨rowFor d n, (mem_table_iff d returned _).mpr ⟨n, rfl⟩, rfl, rfl⟩

/-- External names in distinct registered positions cannot be crossed even
when the projected replies agree in every native field. -/
theorem different_issuers {d : Domain registry} (rows : List (Row d)) (l : First d) (r : Second d)
    (different : l.input.val ≠ r.input.val) : (l,r) ∉ join rows := by
  intro paired
  have position := ((mem_join_iff rows l r).mp paired).2.2
  exact different (registry.unique ((d.registered l.input).symm.trans position))

end Minerva.Verification.Issy.JointReceiptTable

/-- info: 'Minerva.Verification.Issy.JointReceiptTable.Domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.JointReceiptTable.Domain

/-- info: 'Minerva.Verification.Issy.JointReceiptTable.Input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.JointReceiptTable.Input

/-- info: 'Minerva.Verification.Issy.JointReceiptTable.Row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.JointReceiptTable.Row

/-- info: 'Minerva.Verification.Issy.JointReceiptTable.Row.answer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.JointReceiptTable.Row.answer

/-- info: 'Minerva.Verification.Issy.JointReceiptTable.First' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.JointReceiptTable.First

/-- info: 'Minerva.Verification.Issy.JointReceiptTable.Second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.JointReceiptTable.Second

/-- info: 'Minerva.Verification.Issy.JointReceiptTable.Row.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.JointReceiptTable.Row.first

/-- info: 'Minerva.Verification.Issy.JointReceiptTable.Row.second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.JointReceiptTable.Row.second

/-- info: 'Minerva.Verification.Issy.JointReceiptTable.Row.origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.JointReceiptTable.Row.origin

/-- info: 'Minerva.Verification.Issy.JointReceiptTable.NativePair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.JointReceiptTable.NativePair

/-- info: 'Minerva.Verification.Issy.JointReceiptTable.Row.native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.JointReceiptTable.Row.native

/-- info: 'Minerva.Verification.Issy.JointReceiptTable.rowFor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.JointReceiptTable.rowFor

/-- info: 'Minerva.Verification.Issy.JointReceiptTable.emit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.JointReceiptTable.emit

/-- info: 'Minerva.Verification.Issy.JointReceiptTable.emit_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.JointReceiptTable.emit_exact

/-- info: 'Minerva.Verification.Issy.JointReceiptTable.table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.JointReceiptTable.table

/-- info: 'Minerva.Verification.Issy.JointReceiptTable.table_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.JointReceiptTable.table_exact

/-- info: 'Minerva.Verification.Issy.JointReceiptTable.table_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.JointReceiptTable.table_names

/-- info: 'Minerva.Verification.Issy.JointReceiptTable.mem_table_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.JointReceiptTable.mem_table_iff

/-- info: 'Minerva.Verification.Issy.JointReceiptTable.firsts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.JointReceiptTable.firsts

/-- info: 'Minerva.Verification.Issy.JointReceiptTable.seconds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.JointReceiptTable.seconds

/-- info: 'Minerva.Verification.Issy.JointReceiptTable.join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.JointReceiptTable.join

/-- info: 'Minerva.Verification.Issy.JointReceiptTable.mem_join_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.JointReceiptTable.mem_join_iff

/-- info: 'Minerva.Verification.Issy.JointReceiptTable.common_row_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.JointReceiptTable.common_row_iff

/-- info: 'Minerva.Verification.Issy.JointReceiptTable.native_join_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.JointReceiptTable.native_join_iff

/-- info: 'Minerva.Verification.Issy.JointReceiptTable.different_issuers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.JointReceiptTable.different_issuers
