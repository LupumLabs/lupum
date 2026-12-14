import Minerva.Verification.CapturedDelivery
import Minerva.Verification.DotFunObserved

/-! Characterize support-preserving byte-to-flag migrations on valid frames.
A singleton carrying the same binding is an admissible probe in both orders. -/

open Aeneas Aeneas.Std Result minerva
open minerva.metis.dot_fun.store.ExcludedTraitImpl_0

noncomputable section

namespace Minerva.Verification.DeliveryProjection

open CapturedDelivery EffectTransport DotFunCausalMerge Station

local instance : LinearOrder Dot := dotOrder

abbrev Migration := Frame Std.U8 → Frame Bool

def lookup {V : Type} (s : Frame V) (d : Dot) :=
  DotFunCausalMergeEntries.read d s.1.entries.entries

def PreservesShape (p : Migration) : Prop :=
  ∀ s, Valid s → Valid (p s) ∧ (p s).2 = s.2 ∧
    ∀ d, (lookup (p s) d).isSome = (lookup s d).isSome

def PreservesMerge (p : Migration) (a b : Frame Std.U8) : Prop :=
  ∃ out,
    bytes (pack a) (pack b) = ok (pack out) ∧
    flags (pack (p a)) (pack (p b)) = ok (pack (p out))

def Commutes (p : Migration) : Prop :=
  ∀ a b, Valid a → Valid b → PreservesMerge p a b

private theorem frame_ext {V : Type} {a b : Frame V} (ha : Valid a) (hb : Valid b)
    (ctx : a.2 = b.2) (reads : ∀ d, lookup a d = lookup b d) : a = b :=
  Prod.ext (congrArg (fun rows => (⟨⟨rows⟩⟩ : Store V))
    (DotFunCausalMergeEntries.ext ha.1 hb.1 reads)) ctx

private theorem step_spec {V : Type} (c : core.clone.Clone V)
    (normal : ∀ v, c.clone v = ok v) {a b t : Frame V} (ha : Valid a) (hb : Valid b)
    (returned : (do let u ← deliver c a b; ok (pack u)) = ok (pack t)) :
    Valid t ∧ denoteWhole t.2 = pure.FrameSupport.merge (denoteWhole a.2) (denoteWhole b.2) ∧
    ∀ d, lookup t d =
      match lookup a d with
      | some v => if (lookup b d).isSome || !contextRead b.2 d then some v else none
      | none => if contextRead a.2 d then none else lookup b d := by
  obtain ⟨payload, call, _, _, read⟩ := merge_payload_spec c normal a.1 b.1 a.2 b.2 ha.1 hb.1
  obtain ⟨seen, join, _, den⟩ :=
    WP.spec_imp_exists (DotSetInplace.merge_from_spec a.2 b.2 ha.2.1 hb.2.1)
  obtain ⟨hp, hc, cov, _⟩ := PeerRelativeDelivery.delivery_state_exact c normal
    ha.1 hb.1 ha.2.1 hb.2.1 ha.2.2 hb.2.2 call join
  simp only [deliver, call, join, bind_tc_ok, pack, Result.ok.injEq,
    metis.causal_store.pair.Dotted.mk.injEq] at returned
  have eq : (payload, seen) = t := Prod.ext returned.1 returned.2
  subst t
  exact ⟨⟨hp, hc, cov⟩, den, read⟩

/-- On valid inputs the two returned frames differ exactly when a shared
dot names unequal values. Context-only removals cannot cause order bias. -/
theorem order_iff {V : Type} (c : core.clone.Clone V) (normal : ∀ v, c.clone v = ok v)
    {a b x y : Frame V} (ha : Valid a) (hb : Valid b)
    (forward : (do let u ← deliver c a b; ok (pack u)) = ok (pack x))
    (reverse : (do let u ← deliver c b a; ok (pack u)) = ok (pack y)) :
    x = y ↔ ∀ d v w, lookup a d = some v → lookup b d = some w → v = w := by
  obtain ⟨hx, cx, rx⟩ := step_spec c normal ha hb forward
  obtain ⟨hy, cy, ry⟩ := step_spec c normal hb ha reverse
  constructor
  · rintro rfl d v w l r
    have both := (rx d).symm.trans (ry d)
    simpa [l, r] using both
  · intro agree
    apply frame_ext hx hy
    · apply whole_eq_of_denote_eq hx.2.1 hy.2.1
      rw [cx, cy]
      simp [pure.FrameSupport.merge, Finset.union_comm]
    · intro key
      rw [rx, ry]
      cases l : lookup a key <;> cases r : lookup b key <;>
        cases contextRead a.2 key <;> cases contextRead b.2 key <;>
        simp <;> exact agree key _ _ l r

/-- Two agreeing offers can be delivered in either order. At a shared dot
the projected caller keeps its local value. Equal results therefore force
the projected values to agree too. -/
theorem shared_value {p : Migration} (shape : PreservesShape p)
    {a b : Frame Std.U8} (ha : Valid a) (hb : Valid b)
    (forward : PreservesMerge p a b) (reverse : PreservesMerge p b a)
    (agree : ∀ d v w, lookup a d = some v → lookup b d = some w → v = w)
    (d : Dot) (liveA : (lookup a d).isSome) (liveB : (lookup b d).isSome) :
    lookup (p a) d = lookup (p b) d := by
  obtain ⟨x, sx, tx⟩ := forward
  obtain ⟨y, sy, ty⟩ := reverse
  rw [bytes_exact] at sx sy
  rw [flags_exact] at tx ty
  have same := (order_iff core.clone.CloneU8 (fun _ => rfl) ha hb sx sy).mpr agree
  subst y
  obtain ⟨va, _, sa⟩ := shape a ha
  obtain ⟨vb, _, sb⟩ := shape b hb
  have left := (step_spec core.clone.CloneBool (fun _ => rfl) va vb tx).2.2 d
  have right := (step_spec core.clone.CloneBool (fun _ => rfl) vb va ty).2.2 d
  have la := (sa d).trans liveA
  have lb := (sb d).trans liveB
  have both := left.symm.trans right
  cases l : lookup (p a) d <;> cases r : lookup (p b) d <;>
    simp [l, r] at la lb both ⊢
  exact both

private def singleton (d : Dot) (v : Std.U8) : Store Std.U8 := ⟨⟨[(d, v)]⟩⟩

/-- Use the captured observed-support loop to manufacture a minimal probe. -/
def probe (d : Dot) (v : Std.U8) : Frame Std.U8 :=
  (singleton d v, match metis.dot_fun.dot_fun_observed_extraction_root (singleton d v) with
    | .ok (_, ctx) => ctx
    | _ => ⟨⟨[]⟩⟩)

theorem probe_read (d q : Dot) (v : Std.U8) :
    lookup (probe d v) q = if q = d then some v else none := by
  by_cases e : q = d
  · subst q; simp [lookup, probe, singleton, DotFunCausalMergeEntries.read]
  · by_cases lt : q < d <;> simp [lookup, probe, singleton, DotFunCausalMergeEntries.read, e, lt]

theorem probe_valid (d : Dot) (v : Std.U8) : Valid (probe d v) := by
  obtain ⟨ctx, call, canonical, keys⟩ := DotFunObserved.complete (singleton d v)
  refine ⟨by simp [DotFunCausalMerge.Canonical, DotFunCausalMergeEntries.Ordered, probe, singleton],
    by simp only [probe, call]; exact canonical, ?_⟩
  intro key live
  change (lookup (probe d v) key).isSome = true at live
  rw [probe_read] at live
  split at live
  · subst key
    have seen := dot_set_contains_exact ctx canonical d
    unfold metis.dot_set.dot_set_contains_extraction_root at seen
    rw [context_read_exact, bind_tc_ok] at seen
    simp only [probe, call]
    apply (congrArg Prod.snd (Result.ok.inj seen)).trans
    simp [keys, DotFunObserved.support, DotFunObserved.keys, singleton]
  · contradiction

def onBinding (p : Migration) (d : Dot) (v : Std.U8) : Bool :=
  (lookup (p (probe d v)) d).getD false

/-- Each live binding contributes two ordered merge pairs at a given frame. -/
def SingletonTests (p : Migration) : Prop :=
  ∀ s, Valid s → ∀ d v, lookup s d = some v →
    PreservesMerge p s (probe d v) ∧ PreservesMerge p (probe d v) s

private theorem necessary {p : Migration} (law : Commutes p) : SingletonTests p := by
  intro s hs d v _
  exact ⟨law _ _ hs (probe_valid d v), law _ _ (probe_valid d v) hs⟩

private theorem local_of_tests {p : Migration} (shape : PreservesShape p)
    (law : SingletonTests p) : ∀ s, Valid s → p s = project (onBinding p) s := by
  intro s hs
  obtain ⟨vp, ctx, live⟩ := shape s hs
  apply frame_ext vp (project_valid _ hs) ctx
  intro d
  change lookup (p s) d = DotFunCausalMergeEntries.read d _
  rw [project_read]
  change lookup (p s) d = (lookup s d).map (onBinding p d)
  have support := live d
  cases h : lookup s d with
  | none =>
    rw [h] at support
    cases he : lookup (p s) d <;> simp [he] at support ⊢
  | some v =>
    have agree : ∀ q x y, lookup s q = some x → lookup (probe d v) q = some y → x = y := by
      intro q x y hx hy
      rw [probe_read] at hy
      split at hy
      · subst q; exact Option.some.inj ((hx.symm.trans h).trans hy)
      · contradiction
    obtain ⟨forward, reverse⟩ := law s hs d v h
    have localValue := shared_value shape hs (probe_valid d v) forward reverse agree d
      (by simp [h]) (by simp [probe_read])
    rw [h, localValue] at support
    rw [localValue]
    unfold onBinding
    cases he : lookup (p (probe d v)) d <;> simp [he] at support ⊢

/-- On valid frames every commuting shape-preserving migration is exactly
the map read off its singleton images. No inverse is required. -/
theorem characterization (p : Migration) (shape : PreservesShape p) :
    Commutes p ↔ ∀ s, Valid s → p s = project (onBinding p) s := by
  constructor
  · exact fun law => local_of_tests shape (necessary law)
  · intro pointwise a b ha hb
    obtain ⟨out, call, valid, mapped⟩ := square core.clone.CloneU8 core.clone.CloneBool
      (fun _ => rfl) (fun _ => rfl) (onBinding p) ha hb
    refine ⟨out, ?_, ?_⟩
    · rw [bytes_exact, call]; rfl
    · rw [pointwise _ ha, pointwise _ hb, pointwise _ valid, flags_exact, mapped]; rfl

/-- It suffices to test compatible singleton pairs, even though the
conclusion also covers arbitrary ordered collisions. -/
theorem complete_tests (p : Migration) (shape : PreservesShape p) :
    Commutes p ↔ SingletonTests p :=
  ⟨necessary, fun tests => (characterization p shape).mpr (local_of_tests shape tests)⟩

end Minerva.Verification.DeliveryProjection

/-- info: 'Minerva.Verification.DeliveryProjection.order_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DeliveryProjection.order_iff

/-- info: 'Minerva.Verification.DeliveryProjection.probe_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DeliveryProjection.probe_read

/-- info: 'Minerva.Verification.DeliveryProjection.probe_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DeliveryProjection.probe_valid

/-- info: 'Minerva.Verification.DeliveryProjection.shared_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DeliveryProjection.shared_value

/-- info: 'Minerva.Verification.DeliveryProjection.characterization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DeliveryProjection.characterization

/-- info: 'Minerva.Verification.DeliveryProjection.complete_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DeliveryProjection.complete_tests
