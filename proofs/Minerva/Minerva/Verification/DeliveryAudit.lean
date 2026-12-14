import Minerva.Verification.DeliveryProjection

/-! Can agreement between two delivery orders be checked after projecting
the same inputs to Boolean payloads? Each retained check compares the two
successful generated returns, including their contexts. -/

open Aeneas Aeneas.Std Result minerva

noncomputable section

namespace Minerva.Verification.DeliveryAudit

open CapturedDelivery DeliveryProjection DotFunCausalMerge EffectTransport

abbrev Flag := Dot → Std.U8 → Bool

def SameResult {V : Type} (call : Dotted V → Dotted V → Result (Dotted V))
    (a b : Frame V) : Prop :=
  ∃ out, call (pack a) (pack b) = ok out ∧ call (pack b) (pack a) = ok out

private theorem sameResult_iff {V : Type}
    (call : Dotted V → Dotted V → Result (Dotted V))
    (c : core.clone.Clone V) (normal : ∀ v, c.clone v = ok v)
    (step : ∀ s m, call (pack s) (pack m) = (do let u ← deliver c s m; ok (pack u)))
    {a b : Frame V} (ha : Valid a) (hb : Valid b) :
    SameResult call a b ↔ ∀ d v w, lookup a d = some v → lookup b d = some w → v = w := by
  obtain ⟨x, left, _⟩ := delivery c normal ha hb
  obtain ⟨y, right, _⟩ := delivery c normal hb ha
  have forward : (do let u ← deliver c a b; ok (pack u)) = ok (pack x) := by rw [left]; rfl
  have reverse : (do let u ← deliver c b a; ok (pack u)) = ok (pack y) := by rw [right]; rfl
  rw [← order_iff c normal ha hb forward reverse]
  unfold SameResult
  rw [step, step, forward, reverse]
  constructor
  · rintro ⟨out, l, r⟩
    have same := Result.ok.inj (l.trans r.symm)
    exact congrArg (fun u : Dotted V => (u.store, u.context)) same
  · rintro rfl
    exact ⟨_, rfl, rfl⟩

theorem bytes_iff {a b : Frame Std.U8} (ha : Valid a) (hb : Valid b) :
    SameResult bytes a b ↔ ∀ d v w, lookup a d = some v → lookup b d = some w → v = w :=
  sameResult_iff bytes core.clone.CloneU8 (fun _ => rfl) bytes_exact ha hb

theorem flags_iff (f : Flag) {a b : Frame Std.U8} (ha : Valid a) (hb : Valid b) :
    SameResult flags (project f a) (project f b) ↔
      ∀ d v w, lookup a d = some v → lookup b d = some w → f d v = f d w := by
  rw [sameResult_iff flags core.clone.CloneBool (fun _ => rfl) flags_exact
    (project_valid f ha) (project_valid f hb)]
  have read (s : Frame Std.U8) (d : Dot) :
      lookup (project f s) d = (lookup s d).map (f d) := project_read f s d
  constructor
  · intro agree d v w l r
    exact agree d _ _ (by rw [read, l]; rfl) (by rw [read, r]; rfl)
  · intro agree d v w l r
    rw [read, Option.map_eq_some_iff] at l r
    obtain ⟨x, hx, rfl⟩ := l
    obtain ⟨y, hy, rfl⟩ := r
    exact agree d _ _ hx hy

variable {ι : Type}

/-- Every retained check must use the same two byte frames. -/
def CompleteOn (p : ι → Flag) (keep : ι → Prop) : Prop :=
  ∀ a b, Valid a → Valid b →
    ((∀ i, keep i → SameResult flags (project (p i) a) (project (p i) b)) ↔ SameResult bytes a b)

def Separates (p : ι → Flag) (keep : ι → Prop) : Prop :=
  ∀ d v w, (∀ i, keep i → p i d v = p i d w) → v = w

/-- A missed distinction has a witness on just one dot, even with both
contexts computed by the captured observed-support loop. -/
theorem singleton_iff (d : Dot) (v w : Std.U8) (f : Flag) :
    (SameResult bytes (probe d v) (probe d w) ↔ v = w) ∧
    (SameResult flags (project f (probe d v)) (project f (probe d w)) ↔ f d v = f d w) := by
  rw [bytes_iff (probe_valid ..) (probe_valid ..), flags_iff f (probe_valid ..) (probe_valid ..)]
  have atDot (x) : lookup (probe d x) d = some x := by simp [probe_read]
  refine ⟨⟨fun h => h d _ _ (atDot _) (atDot _), ?_⟩,
    ⟨fun h => h d _ _ (atDot _) (atDot _), ?_⟩⟩ <;>
    intro same q x y l r <;> rw [probe_read] at l r <;>
    by_cases e : q = d <;> simp_all

/-- No assumption that a shared dot already has an immutable value. -/
theorem complete_iff (p : ι → Flag) (keep : ι → Prop) :
    CompleteOn p keep ↔ Separates p keep := by
  constructor
  · intro complete d v w equal
    have same := (complete _ _ (probe_valid d v) (probe_valid d w)).mp
      (fun i hi => (singleton_iff d v w (p i)).2.mpr (equal i hi))
    exact (bytes_iff (probe_valid ..) (probe_valid ..)).mp same d _ _
      (by simp [probe_read]) (by simp [probe_read])
  · intro separates a b ha hb
    rw [bytes_iff ha hb]
    constructor
    · intro checks d v w l r
      exact separates d v w (fun i hi => (flags_iff (p i) ha hb).mp (checks i hi) d v w l r)
    · intro agree i _
      exact (flags_iff (p i) ha hb).mpr fun d v w l r => congrArg (p i d) (agree d v w l r)

end Minerva.Verification.DeliveryAudit

/-- info: 'Minerva.Verification.DeliveryAudit.bytes_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DeliveryAudit.bytes_iff

/-- info: 'Minerva.Verification.DeliveryAudit.flags_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DeliveryAudit.flags_iff

/-- info: 'Minerva.Verification.DeliveryAudit.singleton_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DeliveryAudit.singleton_iff

/-- info: 'Minerva.Verification.DeliveryAudit.complete_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DeliveryAudit.complete_iff
