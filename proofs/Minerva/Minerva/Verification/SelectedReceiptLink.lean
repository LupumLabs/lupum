import Minerva.Verification.FiniteReceiptAlignment

/-!
# Selected replay across independently declared receipt tables

Both presentations share the protected caller. A bridge changes the dependent
middle and arms, and stores a partial lift of whole right rows. Positive replay
certifies immutable descriptions in the declared experiment. A functional bridge
uses a total typed transport. A span lists permitted incidences on its used rows.
Operational adequacy, complete outcomes and live authority require separate evidence.
-/

namespace Minerva.Verification.SelectedReceiptLink

open FiniteReceiptAlignment

universe u
variable {Caller : Type u} {A L R D : Fibres Caller}

structure Bridge (L R : Fibres Caller) where
  transport : Transport L R
  lift : R.Triple → Option L.Triple

/-- A section is required at the downstream selector of each eligible endpoint. -/
structure Bridge.Valid (bridge : Bridge L R) (left : Table L) (right : Table R)
    (target : Table D) (pickLast : D.Triple → Option R.Triple) : Prop where
  forward : ∀ l, left.Eligible l → right.Eligible (bridge.transport.mapTriple l)
  selected : ∀ d, target.Eligible d → ∃ r l, pickLast d = some r ∧
    bridge.lift r = some l ∧ left.Eligible l ∧ bridge.transport.mapTriple l = r

section Checker

variable [DecidableEq L.Middle] [DecidableEq R.Middle] [DecidableEq D.Middle]
variable [DecidableEq L.Triple] [DecidableEq R.Triple]

def Bridge.check (bridge : Bridge L R) (left : Table L) (right : Table R)
    (target : Table D) (pickLast : D.Triple → Option R.Triple) : Bool :=
  let lefts := left.join
  let rights := right.join
  (lefts.all fun l => decide (bridge.transport.mapTriple l ∈ rights)) &&
    target.join.all fun d =>
      match pickLast d with
      | none => false
      | some r =>
        match bridge.lift r with
        | none => false
        | some l => decide (l ∈ lefts ∧ bridge.transport.mapTriple l = r)

theorem Bridge.check_iff (bridge : Bridge L R) (left : Table L) (right : Table R)
    (target : Table D) (pickLast : D.Triple → Option R.Triple) :
    bridge.check left right target pickLast = true ↔ bridge.Valid left right target pickLast := by
  simp only [Bridge.check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Table.mem_join_iff]
  constructor
  · rintro ⟨forward, selected⟩
    refine ⟨forward, fun d hd => ?_⟩
    specialize selected d hd
    cases hr : pickLast d with
    | none => simp [hr] at selected
    | some r =>
      cases hl : bridge.lift r with
      | none => simp [hr, hl] at selected
      | some l =>
        exact ⟨r, l, rfl, hl, by simpa [hr, hl, Table.mem_join_iff] using selected⟩
  · intro valid
    refine ⟨valid.forward, fun d hd => ?_⟩
    obtain ⟨r, l, hr, hl, eligible, mapped⟩ := valid.selected d hd
    simp [hr, hl, Table.mem_join_iff, eligible, mapped]

end Checker

/-- The four exact rows, in the order visited by backward replay. -/
structure Trace (A L R D : Fibres Caller) where
  target : D.Triple
  right : R.Triple
  left : L.Triple
  source : A.Triple

/-- Read the three stored selections. `Bridge.Valid.replay` certifies the returned rows. -/
def Bridge.replay (bridge : Bridge L R) (pickFirst : L.Triple → Option A.Triple)
    (pickLast : D.Triple → Option R.Triple) (d : D.Triple) : Option (Trace A L R D) := do
  let r ← pickLast d
  let l ← bridge.lift r
  let a ← pickFirst l
  return ⟨d, r, l, a⟩

theorem Bridge.replay_eq_some_iff (bridge : Bridge L R) (pickFirst : L.Triple → Option A.Triple)
    (pickLast : D.Triple → Option R.Triple) (d : D.Triple) (t : Trace A L R D) :
    bridge.replay pickFirst pickLast d = some t ↔
      t.target = d ∧ pickLast d = some t.right ∧ bridge.lift t.right = some t.left ∧
        pickFirst t.left = some t.source := by
  change ((pickLast d).bind fun r => (bridge.lift r).bind fun l =>
    (pickFirst l).bind fun a => some ⟨d, r, l, a⟩) = some t ↔ _
  simp only [Option.bind_eq_some_iff, Option.some.injEq]
  constructor
  · rintro ⟨r, hr, l, hl, a, ha, rfl⟩
    exact ⟨rfl, hr, hl, ha⟩
  · rcases t with ⟨z, r, l, a⟩
    rintro ⟨rfl, hr, hl, ha⟩
    exact ⟨r, hr, l, hl, a, ha, rfl⟩

/-- Eligibility and the three forward equations at the retained rows. -/
structure LegalPath (first : Experiment A L) (bridge : Bridge L R) (last : Experiment R D)
    (t : Trace A L R D) : Prop where
  sourceEligible : first.source.Eligible t.source
  leftEligible : first.target.Eligible t.left
  rightEligible : last.source.Eligible t.right
  targetEligible : last.target.Eligible t.target
  toLeft : first.transport.mapTriple t.source = t.left
  toRight : bridge.transport.mapTriple t.left = t.right
  toTarget : last.transport.mapTriple t.right = t.target

theorem LegalPath.callers {first : Experiment A L} {bridge : Bridge L R} {last : Experiment R D}
    {t : Trace A L R D} (path : LegalPath first bridge last t) :
    t.source.1.1 = t.left.1.1 ∧ t.left.1.1 = t.right.1.1 ∧ t.right.1.1 = t.target.1.1 :=
  ⟨congrArg (fun r : L.Triple => r.1.1) path.toLeft,
    congrArg (fun r : R.Triple => r.1.1) path.toRight,
    congrArg (fun r : D.Triple => r.1.1) path.toTarget⟩

def Bridge.map (bridge : Bridge L R) (first : Transport A L) (last : Transport R D)
    (a : A.Triple) : D.Triple :=
  last.mapTriple (bridge.transport.mapTriple (first.mapTriple a))

theorem LegalPath.image {first : Experiment A L} {bridge : Bridge L R} {last : Experiment R D}
    {t : Trace A L R D} (path : LegalPath first bridge last t) :
    bridge.map first.transport last.transport t.source = t.target := by
  rw [Bridge.map, path.toLeft, path.toRight, path.toTarget]

variable {first : Experiment A L} {bridge : Bridge L R} {last : Experiment R D}
variable {pickFirst : L.Triple → Option A.Triple} {pickLast : D.Triple → Option R.Triple}

theorem Bridge.Valid.replay (valid : bridge.Valid first.target last.source last.target pickLast)
    (firstAligned : first.Alignment pickFirst) (lastAligned : last.Alignment pickLast)
    (d : D.Triple) (eligible : last.target.Eligible d) :
    ∃ t, bridge.replay pickFirst pickLast d = some t ∧ LegalPath first bridge last t := by
  obtain ⟨r, l, hr, hl, leftLegal, toRight⟩ := valid.selected d eligible
  obtain ⟨r', hr', rightLegal, toTarget⟩ := lastAligned.replay d eligible
  cases Option.some.inj (hr'.symm.trans hr)
  obtain ⟨a, ha, sourceLegal, toLeft⟩ := firstAligned.replay l leftLegal
  exact ⟨⟨d, _, l, a⟩, (bridge.replay_eq_some_iff _ _ _ _).mpr ⟨rfl, hr, hl, ha⟩,
    ⟨sourceLegal, leftLegal, rightLegal, eligible, toLeft, toRight, toTarget⟩⟩

/-- The legal-intermediate contract quantifies forward uses at original sources. -/
structure Bridge.Contract (bridge : Bridge L R) (first : Experiment A L) (last : Experiment R D)
    (pickFirst : L.Triple → Option A.Triple) (pickLast : D.Triple → Option R.Triple) : Prop where
  forward : ∀ a, first.source.Eligible a →
    first.target.Eligible (first.transport.mapTriple a) ∧
    last.source.Eligible (bridge.transport.mapTriple (first.transport.mapTriple a)) ∧
    last.target.Eligible (bridge.map first.transport last.transport a)
  replay : ∀ d, last.target.Eligible d →
    ∃ t, bridge.replay pickFirst pickLast d = some t ∧ LegalPath first bridge last t

theorem Bridge.valid_iff_contract (firstAligned : first.Alignment pickFirst)
    (lastAligned : last.Alignment pickLast) :
    bridge.Valid first.target last.source last.target pickLast ↔
      bridge.Contract first last pickFirst pickLast := by
  constructor
  · intro valid
    refine ⟨fun a ha => ?_, valid.replay firstAligned lastAligned⟩
    have left := firstAligned.forward a ha
    have right := valid.forward _ left
    exact ⟨left, right, lastAligned.forward _ right⟩
  · intro contract
    constructor
    · intro l hl
      obtain ⟨a, _, ha, toLeft⟩ := firstAligned.replay l hl
      exact toLeft ▸ (contract.forward a ha).2.1
    · intro d hd
      obtain ⟨t, selected, path⟩ := contract.replay d hd
      obtain ⟨_, hr, hl, _⟩ := (bridge.replay_eq_some_iff _ _ _ _).mp selected
      exact ⟨t.right, t.left, hr, hl, path.leftEligible, path.toRight⟩

theorem Bridge.Valid.exact (valid : bridge.Valid first.target last.source last.target pickLast)
    (firstAligned : first.Alignment pickFirst) (lastAligned : last.Alignment pickLast) (d : D.Triple) :
    last.target.Eligible d ↔ ∃ a, first.source.Eligible a ∧
      bridge.map first.transport last.transport a = d := by
  have contract := (Bridge.valid_iff_contract firstAligned lastAligned).mp valid
  constructor
  · intro hd
    obtain ⟨t, selected, path⟩ := contract.replay d hd
    have target := ((bridge.replay_eq_some_iff _ _ _ _).mp selected).1
    exact ⟨t.source, path.sourceEligible, path.image.trans target⟩
  · rintro ⟨a, ha, rfl⟩
    exact (contract.forward a ha).2.2


/-- Each permitted witness names both complete dependent rows over one caller. -/
structure Span (L R : Fibres Caller) where
  Witness : Type u
  permitted : List Witness
  left : Witness → L.Triple
  right : Witness → R.Triple
  sameCaller : ∀ w, (left w).1.1 = (right w).1.1
  lift : R.Triple → Option Witness

structure Span.Valid (span : Span L R) (left : Table L) (right : Table R)
    (target : Table D) (pickLast : D.Triple → Option R.Triple) : Prop where
  outgoing : ∀ l, left.Eligible l → ∃ w ∈ span.permitted, span.left w = l
  eligible : ∀ w ∈ span.permitted, left.Eligible (span.left w) ∧ right.Eligible (span.right w)
  selected : ∀ d, target.Eligible d → ∃ r w, pickLast d = some r ∧ span.lift r = some w ∧
    w ∈ span.permitted ∧ span.right w = r

section SpanChecker

variable [DecidableEq L.Middle] [DecidableEq R.Middle] [DecidableEq D.Middle]
variable [DecidableEq L.Triple] [DecidableEq R.Triple]

def Span.check (span : Span L R) [DecidableEq span.Witness] (left : Table L) (right : Table R)
    (target : Table D) (pickLast : D.Triple → Option R.Triple) : Bool :=
  let lefts := left.join
  let rights := right.join
  (lefts.all fun l => span.permitted.any fun w => decide (span.left w = l)) &&
    (span.permitted.all fun w => decide (span.left w ∈ lefts ∧ span.right w ∈ rights)) &&
    target.join.all fun d =>
      match pickLast d with
      | none => false
      | some r =>
        match span.lift r with
        | none => false
        | some w => decide (w ∈ span.permitted ∧ span.right w = r)

theorem Span.check_iff (span : Span L R) [DecidableEq span.Witness] (left : Table L)
    (right : Table R) (target : Table D) (pickLast : D.Triple → Option R.Triple) :
    span.check left right target pickLast = true ↔ span.Valid left right target pickLast := by
  simp only [Span.check, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq,
    Table.mem_join_iff]
  constructor
  · rintro ⟨⟨outgoing, eligible⟩, selected⟩
    refine ⟨outgoing, eligible, fun d hd => ?_⟩
    specialize selected d hd
    cases hr : pickLast d with
    | none => simp [hr] at selected
    | some r =>
      cases hw : span.lift r with
      | none => simp [hr, hw] at selected
      | some w =>
        exact ⟨r, w, rfl, hw, by simpa [hr, hw] using selected⟩
  · intro valid
    refine ⟨⟨valid.outgoing, valid.eligible⟩, fun d hd => ?_⟩
    obtain ⟨r, w, hr, hw, allowed, targetRow⟩ := valid.selected d hd
    simp [hr, hw, allowed, targetRow]

end SpanChecker

/-- Read the stored common witness and retain its identity alongside the rows. -/
def Span.replay (span : Span L R) (pickFirst : L.Triple → Option A.Triple)
    (pickLast : D.Triple → Option R.Triple) (d : D.Triple) : Option (span.Witness × Trace A L R D) := do
  let r ← pickLast d
  let w ← span.lift r
  let a ← pickFirst (span.left w)
  return (w, ⟨d, r, span.left w, a⟩)

def Span.Relates (span : Span L R) (first : Transport A L) (last : Transport R D)
    (a : A.Triple) (d : D.Triple) : Prop :=
  ∃ w ∈ span.permitted, first.mapTriple a = span.left w ∧ last.mapTriple (span.right w) = d

variable {span : Span L R}

theorem Span.Relates.caller {f : Transport A L} {g : Transport R D} {a : A.Triple} {d : D.Triple}
    (related : span.Relates f g a d) : a.1.1 = d.1.1 := by
  obtain ⟨w, _, left, right⟩ := related
  exact (congrArg (fun t : L.Triple => t.1.1) left).trans
    ((span.sameCaller w).trans (congrArg (fun t : D.Triple => t.1.1) right))

/-- Replay returns the witness chosen at the actual downstream selection. -/
theorem Span.Valid.replay (valid : span.Valid first.target last.source last.target pickLast)
    (firstAligned : first.Alignment pickFirst) (lastAligned : last.Alignment pickLast)
    (d : D.Triple) (eligible : last.target.Eligible d) :
    ∃ w a, span.replay pickFirst pickLast d = some (w, ⟨d, span.right w, span.left w, a⟩) ∧
      w ∈ span.permitted ∧ first.source.Eligible a ∧ first.transport.mapTriple a = span.left w ∧
      last.transport.mapTriple (span.right w) = d := by
  obtain ⟨r, w, hr, hw, allowed, right⟩ := valid.selected d eligible
  obtain ⟨r', hr', _, toTarget⟩ := lastAligned.replay d eligible
  cases Option.some.inj (hr'.symm.trans hr)
  obtain ⟨a, ha, source, toLeft⟩ := firstAligned.replay _ (valid.eligible w allowed).1
  exact ⟨w, a, by simp [Span.replay, hr, hw, ha, right], allowed, source, toLeft, right ▸ toTarget⟩

theorem Span.Valid.total (valid : span.Valid first.target last.source last.target pickLast)
    (firstAligned : first.Alignment pickFirst) (lastAligned : last.Alignment pickLast)
    (a : A.Triple) (eligible : first.source.Eligible a) :
    ∃ d, last.target.Eligible d ∧ span.Relates first.transport last.transport a d := by
  have hl := firstAligned.forward a eligible
  obtain ⟨w, allowed, left⟩ := valid.outgoing _ hl
  exact ⟨_, lastAligned.forward _ (valid.eligible w allowed).2, w, allowed, left.symm, rfl⟩

theorem Span.Valid.exact (valid : span.Valid first.target last.source last.target pickLast)
    (firstAligned : first.Alignment pickFirst) (lastAligned : last.Alignment pickLast) (d : D.Triple) :
    last.target.Eligible d ↔ ∃ a, first.source.Eligible a ∧ span.Relates first.transport last.transport a d := by
  constructor
  · intro hd
    obtain ⟨w, a, _, allowed, ha, toLeft, toTarget⟩ := valid.replay firstAligned lastAligned d hd
    exact ⟨a, ha, w, allowed, toLeft, toTarget⟩
  · rintro ⟨_, _, w, allowed, _, rfl⟩
    exact lastAligned.forward _ (valid.eligible w allowed).2

/-- A fixed fibrewise choice uses the source of the supplied backward witness. -/
def Span.asBridge (span : Span L R) (transport : Transport L R) : Bridge L R :=
  ⟨transport, fun r => (span.lift r).map span.left⟩

/-- A permitted forward choice preserves the stored right rows exactly when its
right projection agrees at the sources of the selected backward witnesses. -/
theorem Span.Valid.asBridge_iff {left : Table L} {right : Table R} {target : Table D}
    (valid : span.Valid left right target pickLast) (transport : Transport L R)
    (chosen : ∀ l, left.Eligible l → ∃ w ∈ span.permitted,
      span.left w = l ∧ span.right w = transport.mapTriple l) :
    (span.asBridge transport).Valid left right target pickLast ↔
      ∀ d, target.Eligible d → ∀ r w, pickLast d = some r → span.lift r = some w →
        transport.mapTriple (span.left w) = r := by
  constructor
  · intro bridgeValid d hd r w hr hw
    obtain ⟨r', l, hr', hl, _, mapped⟩ := bridgeValid.selected d hd
    cases Option.some.inj (hr'.symm.trans hr)
    change (span.lift _).map span.left = some l at hl
    rw [hw] at hl
    exact Option.some.inj hl ▸ mapped
  · intro sync
    constructor
    · intro l hl
      obtain ⟨w, allowed, _, dest⟩ := chosen l hl
      exact dest ▸ (valid.eligible w allowed).2
    · intro d hd
      obtain ⟨r, w, hr, hw, allowed, _⟩ := valid.selected d hd
      have lifted : (span.lift r).map span.left = some (span.left w) := by rw [hw]; rfl
      exact ⟨r, span.left w, hr, lifted, (valid.eligible w allowed).1, sync d hd r w hr hw⟩

/-- With one eligible right description per protected caller, a nonempty
forward use at that caller already supplies a lift for any eligible selection. -/
theorem lift_of_unique_right (transport : Transport L R) (left : Table L) (right : Table R)
    (forward : ∀ l, left.Eligible l → right.Eligible (transport.mapTriple l))
    (unique : ∀ r s, right.Eligible r → right.Eligible s → r.1.1 = s.1.1 → r = s)
    (l : L.Triple) (r : R.Triple) (hl : left.Eligible l) (hr : right.Eligible r)
    (atCaller : l.1.1 = r.1.1) :
    ∃ x, left.Eligible x ∧ transport.mapTriple x = r :=
  ⟨l, hl, unique _ _ (forward _ hl) hr atCaller⟩

/-- Store each row of a fixed heterogeneous sequence of partial selectors. -/
inductive Selectors : Fibres Caller → Fibres Caller → Type (u + 1) where
  | done (F : Fibres Caller) : Selectors F F
  | step {X Y Z : Fibres Caller} (pick : X.Triple → Option Y.Triple) (tail : Selectors Y Z) :
      Selectors X Z

namespace Selectors

variable {X Y Z W : Fibres Caller}

def Rows : {X Y : Fibres Caller} → Selectors X Y → Type u
  | _, _, .done F => F.Triple
  | X, _, .step _ tail => X.Triple × tail.Rows

def run : {X Y : Fibres Caller} → (chain : Selectors X Y) → X.Triple → Option chain.Rows
  | _, _, .done _, x => some x
  | _, _, .step pick tail, x => do
    let y ← pick x
    let rows ← tail.run y
    return (x, rows)

def append : {X Y : Fibres Caller} → Selectors X Y → Selectors Y Z → Selectors X Z
  | _, _, .done _, q => q
  | _, _, .step pick tail, q => .step pick (tail.append q)

theorem append_assoc (p : Selectors X Y) (q : Selectors Y Z) (r : Selectors Z W) :
    (p.append q).append r = p.append (q.append r) := by
  induction p with
  | done => rfl
  | step pick tail ih => exact congrArg (step pick) (ih q)

/-- The dependent result contains the original row and every intermediate row. -/
theorem run_append_assoc (p : Selectors X Y) (q : Selectors Y Z) (r : Selectors Z W) (x : X.Triple) :
    HEq (((p.append q).append r).run x) ((p.append (q.append r)).run x) := by
  rw [append_assoc]

end Selectors

theorem Bridge.replay_eq_run (bridge : Bridge L R) (pickFirst : L.Triple → Option A.Triple)
    (pickLast : D.Triple → Option R.Triple) (d : D.Triple) :
    bridge.replay pickFirst pickLast d =
      ((Selectors.step pickLast (.step bridge.lift (.step pickFirst (.done A)))).run d).map
        (fun rows => ⟨rows.1, rows.2.1, rows.2.2.1, rows.2.2.2⟩) := by
  cases hr : pickLast d with
  | none => simp [Bridge.replay, Selectors.run, hr]
  | some r =>
    cases hl : bridge.lift r with
    | none => simp [Bridge.replay, Selectors.run, hr, hl]
    | some l => cases ha : pickFirst l <;> simp [Bridge.replay, Selectors.run, hr, hl, ha]

/-- Compare the promised source selections on the finite positive endpoint table. -/
def agree [DecidableEq D.Middle] [DecidableEq A.Triple] (target : Table D)
    (upper lower : D.Triple → Option A.Triple) : Bool :=
  target.join.all fun d => decide (upper d = lower d)

theorem agree_iff [DecidableEq D.Middle] [DecidableEq A.Triple] (target : Table D)
    (upper lower : D.Triple → Option A.Triple) :
    agree target upper lower = true ↔ ∀ d, target.Eligible d → upper d = lower d := by
  simp only [agree, List.all_eq_true, decide_eq_true_eq, Table.mem_join_iff]

end Minerva.Verification.SelectedReceiptLink

/-- info: 'Minerva.Verification.SelectedReceiptLink.Bridge.check_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.SelectedReceiptLink.Bridge.check_iff

/-- info: 'Minerva.Verification.SelectedReceiptLink.Bridge.replay_eq_some_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.SelectedReceiptLink.Bridge.replay_eq_some_iff

/-- info: 'Minerva.Verification.SelectedReceiptLink.LegalPath.callers' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.SelectedReceiptLink.LegalPath.callers

/-- info: 'Minerva.Verification.SelectedReceiptLink.LegalPath.image' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.SelectedReceiptLink.LegalPath.image

/-- info: 'Minerva.Verification.SelectedReceiptLink.Bridge.Valid.replay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.SelectedReceiptLink.Bridge.Valid.replay

/-- info: 'Minerva.Verification.SelectedReceiptLink.Bridge.valid_iff_contract' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.SelectedReceiptLink.Bridge.valid_iff_contract

/-- info: 'Minerva.Verification.SelectedReceiptLink.Bridge.Valid.exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.SelectedReceiptLink.Bridge.Valid.exact

/-- info: 'Minerva.Verification.SelectedReceiptLink.Span.check_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.SelectedReceiptLink.Span.check_iff

/-- info: 'Minerva.Verification.SelectedReceiptLink.Span.Relates.caller' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.SelectedReceiptLink.Span.Relates.caller

/-- info: 'Minerva.Verification.SelectedReceiptLink.Span.Valid.replay' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.SelectedReceiptLink.Span.Valid.replay

/-- info: 'Minerva.Verification.SelectedReceiptLink.Span.Valid.total' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.SelectedReceiptLink.Span.Valid.total

/-- info: 'Minerva.Verification.SelectedReceiptLink.Span.Valid.exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.SelectedReceiptLink.Span.Valid.exact

/-- info: 'Minerva.Verification.SelectedReceiptLink.Span.Valid.asBridge_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.SelectedReceiptLink.Span.Valid.asBridge_iff

/-- info: 'Minerva.Verification.SelectedReceiptLink.lift_of_unique_right' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.SelectedReceiptLink.lift_of_unique_right

/-- info: 'Minerva.Verification.SelectedReceiptLink.Selectors.append_assoc' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.SelectedReceiptLink.Selectors.append_assoc

/-- info: 'Minerva.Verification.SelectedReceiptLink.Selectors.run_append_assoc' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.SelectedReceiptLink.Selectors.run_append_assoc

/-- info: 'Minerva.Verification.SelectedReceiptLink.Bridge.replay_eq_run' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.SelectedReceiptLink.Bridge.replay_eq_run

/-- info: 'Minerva.Verification.SelectedReceiptLink.agree_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.SelectedReceiptLink.agree_iff
