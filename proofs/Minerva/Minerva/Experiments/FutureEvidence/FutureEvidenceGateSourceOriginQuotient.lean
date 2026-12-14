import Minerva.Experiments.FutureEvidence.FutureEvidenceGateSourceDemand

/-! A private invocation relabeling acts on a typed source demand, including
its saved continuation. Slots and entry payloads are coordinates of the
source journal. The model issues a fresh slot in that journal on acceptance. -/

namespace Minerva.Experiments.FutureEvidence.GateSource.Origin

variable (ρ : Nat ≃ Nat)

def Anchor.relabel (anchor : Anchor) : Anchor :=
  ⟨ρ anchor.invocation, anchor.slot⟩

def Commit.relabel (commit : Commit) : Commit :=
  ⟨commit.anchor.relabel ρ, commit.entry, commit.snapshot⟩

def Journal.relabel (journal : Journal) : Journal :=
  ⟨ρ journal.invocation, journal.entries⟩

/-- Transport at the actual retained index preserves the checked payload.
The entry, including its width and capture, is unchanged by the action. -/
def Readout.relabel {commit : Commit} (readout : Readout commit) : Readout (commit.relabel ρ) :=
  ⟨readout.entries, readout.ordered⟩

def Record.relabel (record : Record) : Record :=
  ⟨record.1.relabel ρ, record.2.relabel ρ⟩

def Binding.relabel (binding : Binding) : Binding :=
  ⟨binding.value, binding.origin.map (Commit.relabel ρ)⟩

def Ty.relabelValue : (sort : Ty) → sort.Value → sort.Value
  | .bit, value => value
  | .display, value => value
  | .binding, value => value.relabel ρ
  | .record, value => value.relabel ρ

def Env.relabel {context : List Ty} : Env context → Env context
  | .empty => .empty
  | @Env.cons _ sort value rest => .cons (sort.relabelValue ρ value) (relabel rest)

def Returned.relabel {sort : Ty} (result : Returned sort) : Returned sort :=
  ⟨sort.relabelValue ρ result.value, result.origin.map (Commit.relabel ρ)⟩

theorem Anchor.relabel_injective : Function.Injective (Anchor.relabel ρ) := by
  rintro ⟨left, i⟩ ⟨right, j⟩ equal
  have invocation := ρ.injective (congrArg Anchor.invocation equal)
  have slot := congrArg Anchor.slot equal
  cases invocation
  cases slot
  rfl

/-- A partial matching of receipt occurrences may be taken as the restriction
of this one injective action. In particular, all aliases have the same image. -/
theorem Anchor.relabel_eq_iff {left right : Anchor} :
    left.relabel ρ = right.relabel ρ ↔ left = right :=
  ⟨fun equal => Anchor.relabel_injective ρ equal, congrArg (Anchor.relabel ρ)⟩

theorem Journal.contains_relabel (journal : Journal) (commit : Commit) :
    (journal.relabel ρ).Contains (commit.relabel ρ) ↔ journal.Contains commit := by
  simp [Journal.Contains, Journal.relabel, Commit.relabel, Anchor.relabel]

theorem Journal.relabel_append (journal : Journal) (entry : Entry) :
    (journal.append entry).relabel ρ = (journal.relabel ρ).append entry := rfl

theorem Journal.relabel_issued (journal : Journal) (entry : Entry) :
    (journal.issued entry).relabel ρ = (journal.relabel ρ).issued entry := rfl

/-- The old occurrence remains at its original snapshot and the one new
mapped occurrence is different from it. This is slot freshness within the
source journal, where every retained target covered by `Contains` is issued. -/
theorem Journal.relabel_append_preserves_old {journal : Journal} {old : Commit}
    (known : journal.Contains old) (entry : Entry) :
    ((journal.relabel ρ).append entry).Contains (old.relabel ρ) ∧
      ((journal.relabel ρ).issued entry).anchor ≠ (old.relabel ρ).anchor := by
  have mapped := (Journal.contains_relabel ρ journal old).mpr known
  exact ⟨Journal.contains_extend mapped (Journal.extends_append _ _),
    Journal.issued_ne_of_contains mapped entry⟩

theorem Binding.resolve_relabel (binding : Binding) (journal : Journal) :
    (binding.relabel ρ).resolve (journal.relabel ρ) =
      (binding.resolve journal).map (Commit.relabel ρ) := by
  rcases binding with ⟨value, origin⟩
  cases origin with
  | none => rfl
  | some commit =>
    have display : (commit.relabel ρ).entry.display = commit.entry.display := rfl
    simp only [Binding.relabel, Option.map_some, Binding.resolve, display,
      Journal.contains_relabel]
    split
    · split <;> rfl
    · rfl

theorem borrowed_relabel (commit : Commit) :
    (borrowed commit).relabel ρ = borrowed (commit.relabel ρ) := rfl

theorem Endpoint.select_relabel (endpoint : Endpoint) (record : Record) :
    endpoint.select (record.relabel ρ) = endpoint.select record := rfl

theorem Ref.lookup_relabel {context : List Ty} {sort : Ty} (ref : Ref context sort)
    (env : Env context) :
    ref.lookup (env.relabel ρ) = sort.relabelValue ρ (ref.lookup env) := by
  induction ref with
  | here => cases env; rfl
  | there older ih =>
    cases env with
    | cons _ tail => simpa only [Env.relabel, Ref.lookup] using ih tail

theorem Expr.eval_relabel {context : List Ty} {sort : Ty} (expression : Expr context sort)
    (env : Env context) :
    expression.eval (env.relabel ρ) = sort.relabelValue ρ (expression.eval env) := by
  cases expression with
  | var ref => exact ref.lookup_relabel ρ env
  | bit | display => rfl
  | returned ref => simp [Expr.eval, Ref.lookup_relabel, Ty.relabelValue, Binding.relabel]

def Request.relabel (request : Request) : Request :=
  ⟨request.context, request.env.relabel ρ, request.before.relabel ρ, request.entry⟩

theorem Request.commit_relabel (request : Request) :
    (request.relabel ρ).commit = request.commit.relabel ρ := rfl

def Demand.relabel {sort : Ty} : Demand sort → Demand sort
  | .done result journal => .done (result.relabel ρ) (journal.relabel ρ)
  | .refused reason journal => .refused reason (journal.relabel ρ)
  | .request pending resume => .request (pending.relabel ρ) fun () => relabel (resume ())

theorem Demand.relabel_thenDo {a b : Ty} (demand : Demand a)
    {left right : Returned a → Journal → Demand b}
    (bodies : ∀ value journal, (left value journal).relabel ρ =
      right (value.relabel ρ) (journal.relabel ρ)) :
    (demand.thenDo left).relabel ρ = (demand.relabel ρ).thenDo right := by
  induction demand with
  | done value journal => exact bodies value journal
  | refused => rfl
  | request pending resume ih =>
    simpa only [Demand.thenDo, Demand.relabel] using
      congrArg (Demand.request (pending.relabel ρ)) (funext fun _ => ih ())

/-- The same relabeling applies to all binding positions and every suspended
body. The statement is polymorphic in the entire incoming typing context. -/
theorem Code.demand_relabel {context : List Ty} {sort : Ty} (code : Code context sort)
    (env : Env context) (journal : Journal) :
    (code.demand env journal).relabel ρ = code.demand (env.relabel ρ) (journal.relabel ρ) := by
  induction code generalizing journal with
  | pure expression => simp only [Code.demand, Demand.relabel, Returned.relabel, Expr.eval_relabel,
      Option.map_none]
  | append selection capture =>
    simp only [Code.demand, Expr.eval_relabel, Ty.relabelValue, Demand.relabel, Request.relabel,
      Returned.relabel, Option.map_some, Journal.relabel_issued, Journal.relabel_append]
  | choose test left right leftIH rightIH =>
    cases value : test.eval env <;>
      simp [Code.demand, Expr.eval_relabel, Ty.relabelValue, value, leftIH, rightIH]
  | bind producer body producerIH bodyIH =>
    rw [Code.demand, Code.demand, ← producerIH env journal]
    exact Demand.relabel_thenDo ρ _ fun value journal => bodyIH (.cons value.value env) journal
  | letOrigin producer body producerIH bodyIH =>
    rw [Code.demand, Code.demand, ← producerIH env journal]
    exact Demand.relabel_thenDo ρ _ fun value journal => bodyIH (.cons value.binding env) journal
  | read ref =>
    simp only [Code.demand]
    change (match (ref.lookup env).resolve journal with
        | .ok commit => Demand.done (sort := .record) ⟨borrowed commit, none⟩ journal
        | .error reason => Demand.refused reason journal).relabel ρ =
      match (ref.lookup (env.relabel ρ)).resolve (journal.relabel ρ) with
      | .ok commit => .done ⟨borrowed commit, none⟩ (journal.relabel ρ)
      | .error reason => .refused reason (journal.relabel ρ)
    rw [Ref.lookup_relabel, Ty.relabelValue, Binding.resolve_relabel]
    cases (ref.lookup env).resolve journal <;> rfl
  | project endpoint ref =>
    simp only [Code.demand]
    change (match (ref.lookup env).resolve journal with
        | .ok commit => Demand.done (sort := .bit) ⟨endpoint.select (borrowed commit), none⟩ journal
        | .error reason => Demand.refused reason journal).relabel ρ =
      match (ref.lookup (env.relabel ρ)).resolve (journal.relabel ρ) with
      | .ok commit => .done ⟨endpoint.select (borrowed commit), none⟩ (journal.relabel ρ)
      | .error reason => .refused reason (journal.relabel ρ)
    rw [Ref.lookup_relabel, Ty.relabelValue, Binding.resolve_relabel]
    cases (ref.lookup env).resolve journal <;> rfl
  | forward ref =>
    simp only [Code.demand]
    change (match (ref.lookup env).resolve journal with
        | .ok commit => Demand.done (sort := .display) ⟨(ref.lookup env).value, some commit⟩ journal
        | .error reason => Demand.refused reason journal).relabel ρ =
      match (ref.lookup (env.relabel ρ)).resolve (journal.relabel ρ) with
      | .ok commit => .done ⟨(ref.lookup (env.relabel ρ)).value, some commit⟩ (journal.relabel ρ)
      | .error reason => .refused reason (journal.relabel ρ)
    rw [Ref.lookup_relabel, Ty.relabelValue, Binding.resolve_relabel]
    cases (ref.lookup env).resolve journal <;> rfl

/-- Denial leaves the logical demand alone. Acceptance advances the same
saved body and publishes the same entry at the relabeled occurrence. -/
theorem Demand.attempt_relabel {sort : Ty} (accepted : Bool) (demand : Demand sort) :
    (demand.relabel ρ).attempt accepted =
      ((demand.attempt accepted).1.relabel ρ, (demand.attempt accepted).2.map (Commit.relabel ρ)) := by
  cases accepted with
  | false => rfl
  | true => cases demand <;> rfl

/-- Replay an explicit matched sequence of preparation answers. Acceptance on
a terminal demand is inert, as in `attempt`. Denials contribute no commits. -/
def Demand.replay {sort : Ty} (demand : Demand sort) : List Bool → Demand sort × List Commit
  | [] => (demand, [])
  | accepted :: rest =>
    let step := demand.attempt accepted
    let tail := step.1.replay rest
    (tail.1, step.2 ++ tail.2)

theorem Demand.replay_relabel {sort : Ty} (demand : Demand sort) (answers : List Bool) :
    (demand.relabel ρ).replay answers =
      ((demand.replay answers).1.relabel ρ, (demand.replay answers).2.map (Commit.relabel ρ)) := by
  induction answers generalizing demand with
  | nil => rfl
  | cons accepted rest ih =>
    simp only [Demand.replay, Demand.attempt_relabel, ih, List.map_append]

/-- The chosen transport is invertible at every actual dependent index. -/
def Readout.relabelEquiv {commit : Commit} : Readout commit ≃ Readout (commit.relabel ρ) where
  toFun := Readout.relabel ρ
  invFun readout := ⟨readout.entries, readout.ordered⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (σ : Nat ≃ Nat)

private theorem Commit.relabel_trans (commit : Commit) :
    (commit.relabel ρ).relabel σ = commit.relabel (ρ.trans σ) := rfl

private theorem Ty.relabelValue_refl (sort : Ty) (value : sort.Value) :
    sort.relabelValue (Equiv.refl _) value = value := by
  cases sort with
  | bit | display | record => rfl
  | binding =>
    rcases value with ⟨display, origin⟩
    cases origin <;> rfl

private theorem Ty.relabelValue_trans (sort : Ty) (value : sort.Value) :
    sort.relabelValue σ (sort.relabelValue ρ value) = sort.relabelValue (ρ.trans σ) value := by
  cases sort with
  | bit | display | record => rfl
  | binding =>
    cases value
    simp [Ty.relabelValue, Binding.relabel, Option.map_map, Function.comp_def, Commit.relabel_trans]

private theorem Env.relabel_refl {context : List Ty} (env : Env context) :
    env.relabel (Equiv.refl _) = env := by
  induction env with
  | empty => rfl
  | cons _ _ ih => simp only [Env.relabel, Ty.relabelValue_refl, ih]

private theorem Env.relabel_trans {context : List Ty} (env : Env context) :
    (env.relabel ρ).relabel σ = env.relabel (ρ.trans σ) := by
  induction env with
  | empty => rfl
  | cons _ _ ih => simp only [Env.relabel, Ty.relabelValue_trans, ih]

private theorem Returned.relabel_refl {sort : Ty} (result : Returned sort) :
    result.relabel (Equiv.refl _) = result := by
  rcases result with ⟨value, origin⟩
  cases origin <;> simp only [Returned.relabel, Ty.relabelValue_refl] <;> rfl

private theorem Returned.relabel_trans {sort : Ty} (result : Returned sort) :
    (result.relabel ρ).relabel σ = result.relabel (ρ.trans σ) := by
  cases result
  simp [Returned.relabel, Ty.relabelValue_trans, Option.map_map, Function.comp_def,
    Commit.relabel_trans]

private theorem Request.relabel_refl (request : Request) :
    request.relabel (Equiv.refl _) = request := by
  cases request
  simp only [Request.relabel, Env.relabel_refl]
  rfl

private theorem Request.relabel_trans (request : Request) :
    (request.relabel ρ).relabel σ = request.relabel (ρ.trans σ) := by
  cases request
  simp only [Request.relabel, Env.relabel_trans]
  rfl

theorem Demand.relabel_refl {sort : Ty} (demand : Demand sort) :
    demand.relabel (Equiv.refl _) = demand := by
  induction demand with
  | done result journal => simp only [Demand.relabel, Returned.relabel_refl]; rfl
  | refused => rfl
  | request pending resume ih =>
    simp only [Demand.relabel, Request.relabel_refl, ih]

theorem Demand.relabel_trans {sort : Ty} (demand : Demand sort) :
    (demand.relabel ρ).relabel σ = demand.relabel (ρ.trans σ) := by
  induction demand with
  | done result journal => simp only [Demand.relabel, Returned.relabel_trans]; rfl
  | refused => rfl
  | request pending resume ih =>
    simp only [Demand.relabel, Request.relabel_trans, ih]

theorem Demand.relabel_symm {sort : Ty} (demand : Demand sort) :
    (demand.relabel ρ).relabel ρ.symm = demand := by
  rw [Demand.relabel_trans, Equiv.self_trans_symm, Demand.relabel_refl]

/-- Public anchors are designated independently of the demand being relabeled. -/
def FixesPublic (anchors : List Anchor) : Prop :=
  ∀ anchor ∈ anchors, anchor.relabel ρ = anchor

theorem Compatible.relabel_fixed {anchors : List Anchor} (fixed : FixesPublic ρ anchors)
    {expected : Anchor} (retained : expected ∈ anchors) (journal : Journal) (candidate : Commit) :
    Compatible expected (journal.relabel ρ) (candidate.relabel ρ) ↔
      Compatible expected journal candidate := by
  unfold Compatible
  rw [Journal.contains_relabel]
  change candidate.anchor.relabel ρ = expected ∧ journal.Contains candidate ↔ _
  rw [← fixed expected retained, Anchor.relabel_eq_iff, fixed expected retained]

theorem FixesPublic.symm {anchors : List Anchor} (fixed : FixesPublic ρ anchors) :
    FixesPublic ρ.symm anchors := by
  intro anchor retained
  apply Anchor.relabel_injective ρ
  change Anchor.mk (ρ (ρ.symm anchor.invocation)) anchor.slot = anchor.relabel ρ
  rw [ρ.apply_symm_apply]
  exact (fixed anchor retained).symm

def Demand.anchoredSetoid (anchors : List Anchor) (sort : Ty) : Setoid (Demand sort) where
  r left right := ∃ rename : Nat ≃ Nat, FixesPublic rename anchors ∧ left.relabel rename = right
  iseqv := by
    constructor
    · intro demand
      exact ⟨Equiv.refl _, fun _ _ => rfl, demand.relabel_refl⟩
    · rintro left right ⟨rename, fixed, rfl⟩
      exact ⟨rename.symm, FixesPublic.symm rename fixed, left.relabel_symm rename⟩
    · rintro left right last ⟨first, firstFixed, rfl⟩ ⟨next, nextFixed, rfl⟩
      refine ⟨first.trans next, ?_, (left.relabel_trans first next).symm⟩
      intro anchor retained
      change (anchor.relabel first).relabel next = anchor
      rw [firstFixed anchor retained, nextFixed anchor retained]

/-- Quotient the whole demand, including its continuation. -/
abbrev Demand.Orbit (anchors : List Anchor) (sort : Ty) :=
  Quotient (Demand.anchoredSetoid anchors sort)

def Demand.Orbit.of {sort : Ty} (anchors : List Anchor) (demand : Demand sort) :
    Demand.Orbit anchors sort :=
  Quotient.mk _ demand

theorem Demand.Orbit.of_relabel {sort : Ty} {anchors : List Anchor}
    (fixed : FixesPublic ρ anchors) (demand : Demand sort) :
    Demand.Orbit.of anchors (demand.relabel ρ) = Demand.Orbit.of anchors demand := by
  symm
  apply Quotient.sound
  exact ⟨ρ, fixed, rfl⟩

theorem Code.demand_orbit {context : List Ty} {sort : Ty} {anchors : List Anchor}
    (code : Code context sort) (env : Env context) (journal : Journal)
    (fixed : FixesPublic ρ anchors) :
    Demand.Orbit.of anchors (code.demand (env.relabel ρ) (journal.relabel ρ)) =
      Demand.Orbit.of anchors (code.demand env journal) := by
  rw [← Code.demand_relabel ρ, Demand.Orbit.of_relabel ρ fixed]

/-- Expose the original anchor at a publicly designated occurrence. Every
publication still exposes its slot, entry, and immutable snapshot. -/
def Commit.publication (anchors : List Anchor) (commit : Commit) :
    Option Anchor × Nat × Entry × List Entry :=
  (if commit.anchor ∈ anchors then some commit.anchor else none,
    commit.anchor.slot, commit.entry, commit.snapshot)

theorem Commit.publication_relabel {anchors : List Anchor} (fixed : FixesPublic ρ anchors)
    (commit : Commit) : (commit.relabel ρ).publication anchors = commit.publication anchors := by
  have membership : commit.anchor.relabel ρ ∈ anchors ↔ commit.anchor ∈ anchors := by
    constructor
    · intro retained
      have same := (Anchor.relabel_eq_iff ρ).mp (fixed _ retained)
      exact same ▸ retained
    · intro retained
      rwa [fixed _ retained]
  change (if commit.anchor.relabel ρ ∈ anchors then some (commit.anchor.relabel ρ) else none,
    commit.anchor.slot, commit.entry, commit.snapshot) = _
  by_cases retained : commit.anchor ∈ anchors
  · simp only [retained, if_true, fixed _ retained, Commit.publication]
  · simp only [membership, retained, if_false, Commit.publication]

/-- Run one matched answer on a quotient demand while reporting the ordered
publications, with each public expected anchor kept literal. -/
def Demand.Orbit.attempt {sort : Ty} {anchors : List Anchor} (accept : Bool)
    (orbit : Demand.Orbit anchors sort) :
    Demand.Orbit anchors sort × List (Option Anchor × Nat × Entry × List Entry) :=
  Quotient.lift
    (fun demand =>
      let step := Demand.attempt accept demand
      (Demand.Orbit.of anchors step.1, step.2.map (Commit.publication anchors)))
    (by
      rintro left right ⟨rename, fixed, rfl⟩
      simp only [Demand.attempt_relabel, Demand.Orbit.of_relabel rename fixed,
        List.map_map, Function.comp_def, Commit.publication_relabel rename fixed])
    orbit

theorem Demand.Orbit.attempt_of {sort : Ty} (anchors : List Anchor) (accept : Bool)
    (demand : Demand sort) :
    (Demand.Orbit.of anchors demand).attempt accept =
      (Demand.Orbit.of anchors (demand.attempt accept).1,
        (demand.attempt accept).2.map (Commit.publication anchors)) := rfl

def Demand.bitResult : Demand .bit → Option Bool
  | .done result _ => some result.value
  | .refused .. | .request .. => none

def Demand.Orbit.bitResult {anchors : List Anchor} (orbit : Demand.Orbit anchors .bit) : Option Bool :=
  Quotient.lift Demand.bitResult
    (by rintro left right ⟨rename, fixed, rfl⟩; cases left <;> rfl) orbit

theorem Demand.Orbit.bitResult_of (anchors : List Anchor) (demand : Demand .bit) :
    (Demand.Orbit.of anchors demand).bitResult = demand.bitResult := rfl

end Minerva.Experiments.FutureEvidence.GateSource.Origin

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Readout.relabelEquiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Readout.relabelEquiv

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Anchor.relabel_eq_iff' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Anchor.relabel_eq_iff

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Journal.relabel_append_preserves_old' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Journal.relabel_append_preserves_old

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Binding.resolve_relabel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Binding.resolve_relabel

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Code.demand_relabel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Code.demand_relabel

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Demand.attempt_relabel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Demand.attempt_relabel

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Demand.replay_relabel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Demand.replay_relabel

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Demand.relabel_trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Demand.relabel_trans

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Compatible.relabel_fixed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Compatible.relabel_fixed

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Code.demand_orbit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Code.demand_orbit

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Demand.Orbit.attempt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Demand.Orbit.attempt

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Demand.Orbit.bitResult' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Demand.Orbit.bitResult

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Anchor.relabel_injective' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Anchor.relabel_injective

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Journal.contains_relabel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Journal.contains_relabel

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Journal.relabel_append' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Journal.relabel_append

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Journal.relabel_issued' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Journal.relabel_issued

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.borrowed_relabel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.borrowed_relabel

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Endpoint.select_relabel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Endpoint.select_relabel

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Ref.lookup_relabel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Ref.lookup_relabel

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Expr.eval_relabel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Expr.eval_relabel

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Request.commit_relabel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Request.commit_relabel

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Demand.relabel_thenDo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Demand.relabel_thenDo

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Demand.relabel_refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Demand.relabel_refl

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Demand.relabel_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Demand.relabel_symm

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.FixesPublic.symm' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.FixesPublic.symm

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Demand.Orbit.of_relabel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Demand.Orbit.of_relabel

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Commit.publication_relabel' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Commit.publication_relabel

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Demand.Orbit.attempt_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Demand.Orbit.attempt_of

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Origin.Demand.Orbit.bitResult_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Origin.Demand.Orbit.bitResult_of
