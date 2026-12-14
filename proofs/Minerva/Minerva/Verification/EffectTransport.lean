import Minerva.Verification.PeerRelativeDelivery

/-! Pointwise schema loss across the two captured contacts used by
`Dotted::merge_from`. CapturedDelivery checks concrete pairing. Custody and authentication are external. -/

open Aeneas Aeneas.Std Result
open minerva metis.dot_fun.store.ExcludedTraitImpl_0

noncomputable section

namespace Minerva.Verification.EffectTransport

open DotFunCausalMerge PeerRelativeDelivery Station

local instance : LinearOrder Dot := dotOrder
local notation "readEntry" => DotFunCausalMergeEntries.read

variable {V W : Type}

abbrev Frame (V : Type) := Store V × WholeState

def Valid (s : Frame V) : Prop :=
  Canonical s.1 ∧ WholeCanonical s.2 ∧ Covered s.1 s.2

/-- The payload sees the receiver's original context. -/
def deliver (clone : core.clone.Clone V) (s msg : Frame V) : Result (Frame V) := do
  let payload ← causal_merge_from clone s.1 s.2 msg.1 msg.2
  let seen ← metis.dot_set.algebra.dot_set_merge_from_extraction_root s.2 msg.2
  ok (payload, seen)

/-- All exposed frames after delivery, in order. -/
def trace (clone : core.clone.Clone V) (s : Frame V) : List (Frame V) → Result (List (Frame V))
  | [] => ok []
  | msg :: rest => do
    let next ← deliver clone s msg
    let tail ← trace clone next rest
    ok (next :: tail)

def project (f : Dot → V → W) (s : Frame V) : Frame W :=
  (⟨⟨s.1.entries.entries.map fun (d, v) => (d, f d v)⟩⟩, s.2)

theorem project_read (f : Dot → V → W) (s : Frame V) (d : Dot) :
    readEntry d (project f s).1.entries.entries =
      (readEntry d s.1.entries.entries).map (f d) := by
  simp only [project]
  induction s.1.entries.entries with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨key, value⟩ := entry
    by_cases same : d = key
    · subst key; simp [DotFunCausalMergeEntries.read]
    · by_cases lt : d < key <;> simp [DotFunCausalMergeEntries.read, same, lt, ih]

theorem project_valid (f : Dot → V → W) {s : Frame V} (hs : Valid s) :
    Valid (project f s) := by
  refine ⟨?_, hs.2.1, fun d live => hs.2.2 d ?_⟩
  · simpa only [DotFunCausalMerge.Canonical, DotFunCausalMergeEntries.Ordered, project, List.pairwise_map]
      using hs.1
  · simpa only [project_read, Option.isSome_map] using live

theorem delivery (clone : core.clone.Clone V) (normal : ∀ v, clone.clone v = ok v)
    {s msg : Frame V} (hs : Valid s) (hm : Valid msg) :
    ∃ out, deliver clone s msg = ok out ∧ Valid out ∧
      ∀ d, stateOf out.1 out.2 d =
        (stateOf s.1 s.2 d).merge (effectOf msg.1 msg.2 d) := by
  obtain ⟨payload, call, _, _, _⟩ := merge_payload_spec clone normal s.1 msg.1 s.2 msg.2 hs.1 hm.1
  obtain ⟨seen, joined, _, _⟩ :=
    WP.spec_imp_exists (DotSetInplace.merge_from_spec s.2 msg.2 hs.2.1 hm.2.1)
  obtain ⟨hp, hc, covered, semantics⟩ :=
    delivery_state_exact clone normal hs.1 hm.1 hs.2.1 hm.2.1 hs.2.2 hm.2.2 call joined
  exact ⟨(payload, seen), by simp only [deliver, call, joined, bind_tc_ok],
    ⟨hp, hc, covered⟩, semantics⟩

/-- Even a successor-only value can receive an old context-only removal.
The selector's completeness at its origin is a separate obligation. -/
theorem remove_instances (clone : core.clone.Clone W) (normal : ∀ v, clone.clone v = ok v)
    {s : Frame W} (hs : Valid s) (targets : WholeState) (ht : WholeCanonical targets) :
    ∃ out, deliver clone s (⟨⟨[]⟩⟩, targets) = ok out ∧ Valid out ∧
      ∀ d, stateOf out.1 out.2 d =
        if contextRead targets d then .removed else stateOf s.1 s.2 d := by
  have valid : Valid ((⟨⟨[]⟩⟩, targets) : Frame W) :=
    ⟨List.Pairwise.nil, ht, fun _ h => by contradiction⟩
  obtain ⟨out, returned, hv, step⟩ := delivery clone normal hs valid
  refine ⟨out, returned, hv, fun d => ?_⟩
  rw [step]
  cases h : contextRead targets d <;>
    simp [effectOf, DotFunCausalMergeEntries.read, h, PeerRelativeSummary.DotState.merge]

open PeerRelativeSummary

def effects (messages : List (Frame V)) : List (Effect Dot) :=
  messages.map fun msg => effectOf msg.1 msg.2

def reads (frames : List (Frame V)) (d : Dot) : List Bool :=
  frames.map fun s => (stateOf s.1 s.2 d).visible

/-- Successor-only messages need no old preimage. -/
theorem trace_reads (clone : core.clone.Clone V) (normal : ∀ v, clone.clone v = ok v)
    {s : Frame V} (hs : Valid s) (messages : List (Frame V))
    (valid : ∀ msg ∈ messages, Valid msg) :
    ∃ frames, trace clone s messages = ok frames ∧
      ∀ d, reads frames d = outputs (stateOf s.1 s.2 d) ((effects messages).map (· d)) := by
  induction messages generalizing s with
  | nil => exact ⟨[], rfl, fun _ => rfl⟩
  | cons msg tail ih =>
    obtain ⟨next, step, hv, state⟩ := delivery clone normal hs (valid msg List.mem_cons_self)
    obtain ⟨frames, run, observed⟩ := ih hv (fun m h => valid m (List.mem_cons_of_mem _ h))
    refine ⟨next :: frames, by simp only [trace, step, run, bind_tc_ok], fun d => ?_⟩
    change (stateOf next.1 next.2 d).visible :: reads frames d = _
    rw [observed, state]
    rfl

/-- A fixed language of admissible future deliveries determines exactly
which seen bits can affect a visible read. This compares dot visibility,
not payload values, admission, or eligibility for the common language. -/
theorem retirement_iff (clone : core.clone.Clone V) (normal : ∀ v, clone.clone v = ok v)
    {a b : Frame V} (ha : Valid a) (hb : Valid b)
    (visible : ∀ d, (stateOf a.1 a.2 d).visible = (stateOf b.1 b.2 d).visible)
    (legal : Set (List (Frame V))) (valid : ∀ ms ∈ legal, ∀ msg ∈ ms, Valid msg) :
    (∀ ms ∈ legal, ∃ left right,
      trace clone a ms = ok left ∧ trace clone b ms = ok right ∧ reads left = reads right) ↔
    ∀ d, Relevant (effects '' legal) d → (stateOf a.1 a.2 d).seen = (stateOf b.1 b.2 d).seen := by
  rw [← sameOutputs_iff visible]
  constructor
  · rintro equal _ ⟨ms, allowed, rfl⟩ d
    obtain ⟨left, right, l, r, agree⟩ := equal ms allowed
    obtain ⟨xs, lx, ox⟩ := trace_reads clone normal ha ms (valid ms allowed)
    obtain ⟨ys, ry, oy⟩ := trace_reads clone normal hb ms (valid ms allowed)
    have := Result.ok.inj (lx.symm.trans l)
    subst xs
    have := Result.ok.inj (ry.symm.trans r)
    subst ys
    rw [← ox, ← oy, agree]
  · intro equal ms allowed
    obtain ⟨left, l, ox⟩ := trace_reads clone normal ha ms (valid ms allowed)
    obtain ⟨right, r, oy⟩ := trace_reads clone normal hb ms (valid ms allowed)
    refine ⟨left, right, l, r, funext fun d => ?_⟩
    rw [ox, oy]
    exact equal _ ⟨ms, allowed, rfl⟩ d

variable (source : core.clone.Clone V) (target : core.clone.Clone W)
  (sourceNormal : ∀ v, source.clone v = ok v) (targetNormal : ∀ w, target.clone w = ok w)
  (f : Dot → V → W)

include sourceNormal targetNormal

/-- No inverse or injectivity of the value map is required. This is an
ordered computation law, independent of same-dot payload agreement. -/
theorem square {s msg : Frame V} (hs : Valid s) (hm : Valid msg) :
    ∃ out, deliver source s msg = ok out ∧ Valid out ∧
      deliver target (project f s) (project f msg) = ok (project f out) := by
  obtain ⟨left, ret, _, canon, obs⟩ :=
    merge_payload_spec source sourceNormal s.1 msg.1 s.2 msg.2 hs.1 hm.1
  obtain ⟨right, mapped, _, ordered, view⟩ :=
    merge_payload_spec target targetNormal (project f s).1 (project f msg).1 s.2 msg.2
      (project_valid f hs).1 (project_valid f hm).1
  obtain ⟨seen, joined, _, _⟩ :=
    WP.spec_imp_exists (DotSetInplace.merge_from_spec s.2 msg.2 hs.2.1 hm.2.1)
  obtain ⟨_, hc, covered, _⟩ :=
    delivery_state_exact source sourceNormal hs.1 hm.1 hs.2.1 hm.2.1 hs.2.2 hm.2.2 ret joined
  have valid : Valid (left, seen) := ⟨canon, hc, covered⟩
  have entries := DotFunCausalMergeEntries.ext ordered (project_valid f valid).1 (by
    intro d
    rw [view, project_read, project_read, project_read]
    dsimp only
    rw [obs]
    unfold keep
    rw [project_read, Option.isSome_map]
    cases readEntry d s.1.entries.entries <;>
      cases contextRead s.2 d <;> cases contextRead msg.2 d <;>
      cases readEntry d msg.1.entries.entries <;> rfl)
  have equal : right = (project f (left, seen)).1 :=
    congrArg (fun rows => (⟨⟨rows⟩⟩ : Store W)) entries
  refine ⟨(left, seen), by simp only [deliver, ret, joined, bind_tc_ok], valid, ?_⟩
  change (do
    let payload ← causal_merge_from target (project f s).1 s.2 (project f msg).1 msg.2
    let ctx ← metis.dot_set.algebra.dot_set_merge_from_extraction_root s.2 msg.2
    ok (payload, ctx)) = _
  rw [mapped, joined, equal]
  rfl

/-- Migrate before delivery or at every read cut. Both executions return
normally and agree on the complete projected frames, including old context. -/
theorem trace_square {s : Frame V} (hs : Valid s) (messages : List (Frame V))
    (valid : ∀ msg ∈ messages, Valid msg) :
    ∃ outputs, trace source s messages = ok outputs ∧
      trace target (project f s) (messages.map (project f)) = ok (outputs.map (project f)) := by
  induction messages generalizing s with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons msg tail ih =>
    obtain ⟨next, step, hv, mapped⟩ :=
      square source target sourceNormal targetNormal f hs (valid msg List.mem_cons_self)
    obtain ⟨outputs, run, migrated⟩ := ih hv (fun m h => valid m (List.mem_cons_of_mem _ h))
    exact ⟨next :: outputs, by simp only [trace, step, run, bind_tc_ok],
      by simp only [List.map_cons, trace, mapped, migrated, bind_tc_ok]⟩

end Minerva.Verification.EffectTransport

/-- info: 'Minerva.Verification.EffectTransport.project_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.EffectTransport.project_read

/-- info: 'Minerva.Verification.EffectTransport.project_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.EffectTransport.project_valid

/-- info: 'Minerva.Verification.EffectTransport.delivery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.EffectTransport.delivery

/-- info: 'Minerva.Verification.EffectTransport.remove_instances' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.EffectTransport.remove_instances

/-- info: 'Minerva.Verification.EffectTransport.trace_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.EffectTransport.trace_reads

/-- info: 'Minerva.Verification.EffectTransport.retirement_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.EffectTransport.retirement_iff

/-- info: 'Minerva.Verification.EffectTransport.square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.EffectTransport.square

/-- info: 'Minerva.Verification.EffectTransport.trace_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.EffectTransport.trace_square
