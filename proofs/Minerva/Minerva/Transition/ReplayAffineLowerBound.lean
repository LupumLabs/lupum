import Minerva.Transition.FixedCapCover

set_option autoImplicit false

/-!
# Root-specific lower certificates for repeated typed words

The returning effect is separate from the maximum exposure and source mask.
Absence is the bottom element of `Option Nat`. All translation equations
are uncapped. A coverage certificate below relates the parameters of each
schema to both evaluations of the same typed query at its exact depth.
-/

namespace Minerva.Transition.ReplayAffineLowerBound

universe u v

abbrev Peak := Option Nat
abbrev Vector (ι : Type u) := ι → Peak

def fee (d : Nat) (p : Peak) : Peak := p.map (· + d)
def shift {ι : Type u} (d : Nat) (x : Vector ι) : Vector ι := fun i => fee d (x i)
def support {ι : Type u} (x : Vector ι) : ι → Prop := fun i => (x i).isSome

private theorem peak_assoc (a b c : Peak) : max (max a b) c = max a (max b c) := by
  cases a <;> cases b <;> cases c <;> simp [max_assoc]
private theorem peak_le {a b : Peak} (h : a ≤ b) : max a b = b := by
  cases a <;> cases b <;> simp_all
private theorem peak_bound (a b : Peak) (B : Nat) :
    max a b ≤ some B ↔ a ≤ some B ∧ b ≤ some B := by
  cases a <;> cases b <;> simp
private theorem fee_zero (p : Peak) : fee 0 p = p := by cases p <;> simp [fee]
private theorem fee_add (a b : Nat) (p : Peak) : fee a (fee b p) = fee (b+a) p := by
  cases p <;> simp [fee, Nat.add_assoc]
private theorem fee_max (d : Nat) (p q : Peak) : fee d (max p q) = max (fee d p) (fee d q) := by
  cases p <;> cases q <;> simp [fee]
private theorem fee_mono (p : Peak) {a b : Nat} (h : a ≤ b) : fee a p ≤ fee b p := by
  cases p <;> simp [fee, h]
private theorem shift_zero {ι : Type u} (x : Vector ι) : shift 0 x = x :=
  funext fun i => fee_zero (x i)
private theorem shift_add {ι : Type u} (a b : Nat) (x : Vector ι) :
    shift a (shift b x) = shift (b + a) x := funext fun i => fee_add a b (x i)
private theorem support_shift {ι : Type u} (d : Nat) (x : Vector ι) :
    support (shift d x) = support x := by
  funext i
  cases h : x i <;> simp [support, shift, fee, h]

/-- A complete loop summary. Emission is a function of support only.
The hazard includes every exposed alternative, even if it does not return. -/
structure Lap (ι : Type u) (Z : Type v) where
  advance : Vector ι → Vector ι
  hazard : Vector ι → Peak
  emit : (ι → Prop) → Z → Prop
  advance_shift (d : Nat) (x : Vector ι) : advance (shift d x) = shift d (advance x)
  hazard_shift (d : Nat) (x : Vector ι) : hazard (shift d x) = fee d (hazard x)

structure State (ι : Type u) (Z : Type v) where
  active : Vector ι
  exposure : Peak
  seen : Z → Prop

variable {ι : Type u} {Z : Type v}

def Lap.step (L : Lap ι Z) (s : State ι Z) : State ι Z :=
  ⟨L.advance s.active, max s.exposure (L.hazard s.active),
    fun z => s.seen z ∨ L.emit (support s.active) z⟩

def Lap.run (L : Lap ι Z) (s : State ι Z) : Nat → State ι Z
  | 0 => s
  | n + 1 => L.step (L.run s n)

/-- The input to the shift test is definitionally the first return from the supplied state. -/
def RootShift (L : Lap ι Z) (s : State ι Z) (rate : Nat) : Prop :=
  L.advance (L.advance s.active) = shift rate (L.advance s.active)

theorem active_after_first (L : Lap ι Z) (s : State ι Z) (rate : Nat)
    (h : RootShift L s rate) (k : Nat) :
    (L.run s (k+1)).active = shift (k*rate) (L.advance s.active) := by
  induction k with
  | zero => simp [Lap.run, Lap.step, shift_zero]
  | succ k ih =>
    change L.advance (L.run s (k+1)).active = _
    rw [ih, L.advance_shift, h, shift_add, Nat.succ_mul, Nat.add_comm rate]

theorem exposure_after_second (L : Lap ι Z) (s : State ι Z) (rate : Nat)
    (h : RootShift L s rate) (k : Nat) :
    (L.run s (k+2)).exposure =
      max (max s.exposure (L.hazard s.active)) (fee (k*rate) (L.hazard (L.advance s.active))) := by
  induction k with
  | zero => simp [Lap.run, Lap.step, fee_zero]
  | succ k ih =>
    change max (L.run s (k+2)).exposure (L.hazard (L.run s (k+2)).active) = _
    rw [ih, active_after_first L s rate h (k+1), L.hazard_shift, peak_assoc]
    rw [peak_le (fee_mono _ (Nat.mul_le_mul_right rate (Nat.le_succ k)))]

theorem seen_after_second (L : Lap ι Z) (s : State ι Z) (rate : Nat)
    (h : RootShift L s rate) (k : Nat) (z : Z) :
    (L.run s (k+2)).seen z ↔
      (s.seen z ∨ L.emit (support s.active) z) ∨ L.emit (support (L.advance s.active)) z := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (L.run s (k+2)).seen z ∨ L.emit (support (L.run s (k+2)).active) z ↔ _
    rw [ih, active_after_first L s rate h (k+1), support_shift]
    exact or_iff_left_of_imp Or.inr

/-- One suffix and its current or final-command probe. The caller obtains
these operations by composing the suffix with the chosen local observation. -/
inductive Probe (ι : Type u) (Z : Type v) where
  | live (test : (ι → Prop) → Prop)
  | source (z : Z) (extra : (ι → Prop) → Z → Prop)
  | cap (tail : Vector ι → Peak)
      (equiv : ∀ d x, tail (shift d x) = fee d (tail x))

def Probe.holds (p : Probe ι Z) (B : Nat) (s : State ι Z) : Prop :=
  match p with
  | .live test => test (support s.active)
  | .source z extra => s.seen z ∨ extra (support s.active) z
  | .cap tail _ => max s.exposure (tail s.active) ≤ some B

theorem probe_exposure (L : Lap ι Z) (s : State ι Z) (rate : Nat)
    (h : RootShift L s rate) (tail : Vector ι → Peak)
    (equiv : ∀ d x, tail (shift d x) = fee d (tail x)) (k : Nat) :
    max (L.run s (k+2)).exposure (tail (L.run s (k+2)).active) =
      max (max s.exposure (L.hazard s.active))
        (fee (k*rate) (max (L.hazard (L.advance s.active)) (fee rate (tail (L.advance s.active))))) := by
  rw [exposure_after_second L s rate h, active_after_first L s rate h (k+1), equiv,
    fee_max, fee_add, Nat.succ_mul, Nat.add_comm rate (k*rate), peak_assoc]

/-- An absolute lap number. `none` denotes a tail that never goes unsafe. -/
def firstUnsafe (B : Nat) (K J : Peak) (rate : Nat) : Option Nat :=
  if B < K.getD 0 then some 2 else
    match J with
    | none => none
    | some j => if B < j then some 2 else
      if rate = 0 then none else some ((B-j)/rate + 3)

def before (n : Nat) : Option Nat → Prop
  | none => True
  | some cutoff => n < cutoff

theorem firstUnsafe_exact (B : Nat) (K J : Peak) (rate k : Nat) :
    max K (fee (k*rate) J) ≤ some B ↔ before (k+2) (firstUnsafe B K J rate) := by
  have within : K ≤ some B ↔ K.getD 0 ≤ B := by cases K <;> simp
  rw [peak_bound, within]
  by_cases over : B < K.getD 0
  · simp [firstUnsafe, over, not_le.mpr over, before]
  · have bound := le_of_not_gt over
    cases J with
    | none => simp [firstUnsafe, over, fee, before, bound]
    | some j =>
      by_cases high : B < j
      · simp only [firstUnsafe, over, ↓reduceIte, high, before, fee, Option.map_some,
          Option.some_le_some, bound, true_and]
        omega
      · by_cases zero : rate = 0
        · subst rate
          simp [firstUnsafe, over, high, fee, before, bound, Nat.le_of_not_gt high]
        · have pos := Nat.pos_of_ne_zero zero
          simp only [firstUnsafe, over, ↓reduceIte, high, zero, before, fee, Option.map_some,
            Option.some_le_some, bound, true_and]
          have div := @Nat.le_div_iff_mul_le rate k (B-j) pos
          omega


/-- Clipping infinity to the first excluded count makes the comparison entirely finite. -/
def clip (U : Nat) (t : Option Nat) : Nat := min (t.getD (U+1)) (U+1)

private theorem before_clip (n U : Nat) (t : Option Nat) (h : n ≤ U) :
    before n t ↔ n < clip U t := by
  cases t <;> simp [before, clip, Nat.lt_succ_of_le h]

private theorem threshold_large (B : Nat) (K J : Peak) (rate : Nat) :
    ∀ t, firstUnsafe B K J rate = some t → 2 ≤ t := by
  intro t eq
  by_cases h : B < K.getD 0
  · simp only [firstUnsafe, h, ↓reduceIte, Option.some.injEq] at eq
    omega
  · cases J with
    | none => simp [firstUnsafe, h] at eq
    | some j =>
      by_cases high : B < j
      · simp only [firstUnsafe, h, high, ↓reduceIte, Option.some.injEq] at eq
        omega
      · by_cases zero : rate = 0
        · simp [firstUnsafe, h, high, zero] at eq
        · simp only [firstUnsafe, h, high, zero, ↓reduceIte, Option.some.injEq] at eq
          rw [← eq]
          exact (by decide : 2 ≤ 3).trans (Nat.le_add_left 3 _)

/-- The cutoff equality is necessary as well as sufficient. Rates at the
two roots may differ. The two predicates use one and the same lap count. -/
theorem clip_eq_iff (U : Nat) (l r : Option Nat)
    (hl : ∀ t, l = some t → 2 ≤ t) (hr : ∀ t, r = some t → 2 ≤ t) :
    clip U l = clip U r ↔ ∀ n, 2 ≤ n → n ≤ U → (before n l ↔ before n r) := by
  constructor
  · intro eq n _ bound
    rw [before_clip n U l bound, before_clip n U r bound, eq]
  · intro same
    have one {a b : Option Nat} (ha : ∀ t, a = some t → 2 ≤ t)
        (agree : ∀ n, 2 ≤ n → n ≤ U → (before n a ↔ before n b)) :
        ¬ clip U a < clip U b := by
      intro lt
      have hb : clip U b ≤ U+1 := Nat.min_le_right _ _
      have small : clip U a ≤ U := by omega
      have low : 2 ≤ clip U a := by
        cases a with
        | none => simp [clip] at small; omega
        | some t =>
          have ht := ha t rfl
          simp [clip] at small ⊢
          omega
      have eq := agree (clip U a) low small
      rw [before_clip _ U a small, before_clip _ U b small] at eq
      exact Nat.lt_irrefl _ (eq.mpr lt)
    exact Nat.le_antisymm (Nat.le_of_not_gt (one hr (fun n h b => (same n h b).symm)))
      (Nat.le_of_not_gt (one hl same))

/-- Fixed-phase paired cap check, exact on the specified tail interval. -/
theorem paired_threshold (B U : Nat) (Kl Jl Kr Jr : Peak) (rateL rateR : Nat) :
    clip U (firstUnsafe B Kl Jl rateL) = clip U (firstUnsafe B Kr Jr rateR) ↔
    ∀ k, k+2 ≤ U →
      (max Kl (fee (k*rateL) Jl) ≤ some B ↔ max Kr (fee (k*rateR) Jr) ≤ some B) := by
  rw [clip_eq_iff _ _ _ (threshold_large B Kl Jl rateL) (threshold_large B Kr Jr rateR)]
  constructor
  · intro same k bound
    rw [firstUnsafe_exact, firstUnsafe_exact]
    exact same (k+2) (by omega) bound
  · intro same n low bound
    obtain ⟨k, rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
    simpa only [← firstUnsafe_exact] using same k bound

/-- A tail certificate has two explicit warmup observations. The rest of the
sequence is an optional first unsafe count. Fixed support or source values
use infinity or two. -/
structure Profile where
  zero : Prop
  one : Prop
  cutoff : Option Nat
  cutoff_ge : ∀ n, cutoff = some n → 2 ≤ n

def Profile.holds (P : Profile) : Nat → Prop
  | 0 => P.zero
  | 1 => P.one
  | k+2 => before (k+2) P.cutoff

private noncomputable def constantCut (P : Prop) : Option Nat := by
  classical
  exact if P then none else some 2

private theorem constantCut_ge (P : Prop) : ∀ n, constantCut P = some n → 2 ≤ n := by
  classical
  by_cases h : P <;> simp [constantCut, h]

private theorem before_constant (P : Prop) (k : Nat) : before (k+2) (constantCut P) ↔ P := by
  classical
  by_cases h : P <;> simp [constantCut, h, before]

noncomputable def profile (L : Lap ι Z) (s : State ι Z) (p : Probe ι Z) (B rate : Nat) : Profile :=
  let y := L.advance s.active
  let constProfile := fun (P : Prop) =>
    Profile.mk (p.holds B s) (p.holds B (L.step s)) (constantCut P) (constantCut_ge P)
  match p with
  | .live test => constProfile (test (support y))
  | .source z extra => constProfile (((s.seen z ∨ L.emit (support s.active) z) ∨
      L.emit (support y) z) ∨ extra (support y) z)
  | .cap tail _ =>
    ⟨p.holds B s, p.holds B (L.step s),
      firstUnsafe B (max s.exposure (L.hazard s.active)) (max (L.hazard y) (fee rate (tail y))) rate,
      threshold_large _ _ _ _⟩

theorem profile_exact (L : Lap ι Z) (s : State ι Z) (p : Probe ι Z) (B rate : Nat)
    (h : RootShift L s rate) (n : Nat) :
    (profile L s p B rate).holds n ↔ p.holds B (L.run s n) := by
  cases n with
  | zero => cases p <;> rfl
  | succ n =>
    cases n with
    | zero => cases p <;> rfl
    | succ k =>
      cases p with
      | live test =>
        simp only [profile, Profile.holds, before_constant, Probe.holds,
          active_after_first L s rate h (k+1), support_shift]
      | source z extra =>
        simp only [profile, Profile.holds, before_constant, Probe.holds,
          seen_after_second L s rate h k, active_after_first L s rate h (k+1), support_shift]
      | cap tail equiv =>
        simpa only [profile, Profile.holds, Probe.holds, probe_exposure L s rate h tail equiv k]
          using (firstUnsafe_exact B (max s.exposure (L.hazard s.active))
            (max (L.hazard (L.advance s.active)) (fee rate (tail (L.advance s.active)))) rate k).symm

def Profile.checkThrough (P Q : Profile) (U : Nat) : Prop :=
  (P.zero ↔ Q.zero) ∧ (1 ≤ U → (P.one ↔ Q.one)) ∧ clip U P.cutoff = clip U Q.cutoff

theorem checkThrough_exact (P Q : Profile) (U : Nat) :
    P.checkThrough Q U ↔ ∀ n, n ≤ U → (P.holds n ↔ Q.holds n) := by
  simp only [Profile.checkThrough, clip_eq_iff _ _ _ P.cutoff_ge Q.cutoff_ge]
  constructor
  · rintro ⟨z, o, tail⟩ (_ | _ | k) bound
    · exact z
    · exact o bound
    · exact tail (k+2) (by omega) bound
  · intro agree
    refine ⟨agree 0 (Nat.zero_le _), agree 1, ?_⟩
    intro n low bound
    obtain ⟨k, rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
    exact agree (k+2) bound



/-- Data consumed by the Boolean interval comparison. Live/source observations
need just their fixed value from lap two, supplied by the local evaluator. -/
structure CheckedBits where
  zero : Bool
  one : Bool
  cutoff : Option Nat
deriving DecidableEq

def CheckedBits.compare (P Q : CheckedBits) (U : Nat) : Bool :=
  P.zero == Q.zero && (U == 0 || P.one == Q.one) && clip U P.cutoff == clip U Q.cutoff

def bits (L : Lap ι Z) (s : State ι Z) (p : Probe ι Z) (B rate : Nat)
    (first : Vector ι) (_exactFirst : first = L.advance s.active)
    (zero one : Bool) (two : Unit → Bool) : CheckedBits :=
  let cutoff := match p with
    | .live _ | .source .. => if two () then none else some 2
    | .cap tail _ =>
      firstUnsafe B (max s.exposure (L.hazard s.active))
        (max (L.hazard first) (fee rate (tail first))) rate
  ⟨zero, one, cutoff⟩

def CheckedBits.Models (D : CheckedBits) (P : Profile) : Prop :=
  (D.zero = true ↔ P.zero) ∧ (D.one = true ↔ P.one) ∧ D.cutoff = P.cutoff

theorem bits_model (L : Lap ι Z) (s : State ι Z) (p : Probe ι Z) (B rate : Nat)
    (h : RootShift L s rate) (first : Vector ι) (exactFirst : first = L.advance s.active)
    (zero one : Bool) (two : Unit → Bool)
    (hz : zero = true ↔ p.holds B (L.run s 0))
    (ho : one = true ↔ p.holds B (L.run s 1))
    (ht : two () = true ↔ p.holds B (L.run s 2)) :
    (bits L s p B rate first exactFirst zero one two).Models (profile L s p B rate) := by
  subst first
  cases p with
  | cap tail equiv => exact ⟨hz, ho, rfl⟩
  | live test =>
    refine ⟨hz, ho, ?_⟩
    simp only [Probe.holds, active_after_first L s rate h 1, support_shift] at ht
    simp only [bits, profile, constantCut]
    cases htwo : two () <;> simp_all [Probe.holds]
  | source z extra =>
    refine ⟨hz, ho, ?_⟩
    simp only [Probe.holds, seen_after_second L s rate h 0,
      active_after_first L s rate h 1, support_shift] at ht
    simp only [bits, profile, constantCut]
    cases htwo : two () <;> simp_all

theorem compare_bits_exact (D E : CheckedBits) (P Q : Profile) (U : Nat)
    (left : D.Models P) (right : E.Models Q) :
    D.compare E U = true ↔ P.checkThrough Q U := by
  obtain ⟨z, o, cut⟩ := left
  obtain ⟨z', o', cut'⟩ := right
  simp only [CheckedBits.compare, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, cut, cut',
    Profile.checkThrough, ← z, ← o, ← z', ← o']
  cases D.zero <;> cases E.zero <;> cases D.one <;> cases E.one <;> cases U <;> simp

private theorem run_add (L : Lap ι Z) (s : State ι Z) (a b : Nat) :
    L.run s (a+b) = L.run (L.run s a) b := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg L.step ih


/-- Additional structural fact supplied by a returning relation: its output
support is the image of its input support. This constructs complete powers
using the same support-based interface as an ordinary lap. -/
structure SupportedLap (ι : Type u) (Z : Type v) extends Lap ι Z where
  push : (ι → Prop) → ι → Prop
  push_exact (x : Vector ι) : support (advance x) = push (support x)

def SupportedLap.id : SupportedLap ι Z where
  advance := fun x => x
  hazard := fun _ => none
  emit := fun _ _ => False
  advance_shift := fun _ _ => rfl
  hazard_shift := fun _ _ => rfl
  push := fun s => s
  push_exact := fun _ => rfl

def SupportedLap.thenDo (A B : SupportedLap ι Z) : SupportedLap ι Z where
  advance := fun x => B.advance (A.advance x)
  hazard := fun x => max (A.hazard x) (B.hazard (A.advance x))
  emit := fun S z => A.emit S z ∨ B.emit (A.push S) z
  advance_shift := by intros; rw [A.advance_shift, B.advance_shift]
  hazard_shift := by intros; rw [A.advance_shift, A.hazard_shift, B.hazard_shift, fee_max]
  push := fun S => B.push (A.push S)
  push_exact := by intros; rw [B.push_exact, A.push_exact]

private theorem id_step (s : State ι Z) :
    (SupportedLap.id : SupportedLap ι Z).step s = s := by
  rcases s with ⟨x, e, reasons⟩
  simp [SupportedLap.id, Lap.step]

private theorem thenDo_step (A B : SupportedLap ι Z) (s : State ι Z) :
    (A.thenDo B).step s = B.step (A.step s) := by
  simp [SupportedLap.thenDo, Lap.step, peak_assoc, A.push_exact, or_assoc]

def SupportedLap.block (L : SupportedLap ι Z) : Nat → SupportedLap ι Z
  | 0 => .id
  | p+1 => (L.block p).thenDo L

theorem block_step (L : SupportedLap ι Z) (s : State ι Z) (p : Nat) :
    (L.block p).step s = L.run s p := by
  induction p with
  | zero => exact id_step s
  | succ p ih => rw [SupportedLap.block, thenDo_step, ih]; rfl

theorem block_run (L : SupportedLap ι Z) (s : State ι Z) (p k : Nat) :
    (L.block p).run s k = L.run s (k*p) := by
  induction k with
  | zero => simp [Lap.run]
  | succ k ih => rw [Lap.run, ih, block_step, Nat.succ_mul, run_add]

/-- An equality of the exact active vector at two actual iterates suffices.
A checked delayed matrix identity supplies this premise for every root. -/
def DelayedShift (L : Lap ι Z) (s : State ι Z) (warm period rate : Nat) : Prop :=
  (L.run s (warm+period)).active = shift rate (L.run s warm).active

private theorem run_active_shift (L : Lap ι Z) (s t : State ι Z) (d : Nat)
    (h : s.active = shift d t.active) (k : Nat) :
    (L.run s k).active = shift d (L.run t k).active := by
  induction k with
  | zero => exact h
  | succ k ih =>
    change L.advance (L.run s k).active = shift d (L.advance (L.run t k).active)
    rw [ih, L.advance_shift]

private theorem residue_eigen (L : SupportedLap ι Z) (s : State ι Z) (warm period rate : Nat)
    (h : DelayedShift L.toLap s warm period rate) (r : Nat) :
    (L.block period).advance (L.run s (warm+r)).active = shift rate (L.run s (warm+r)).active := by
  change ((L.block period).step (L.run s (warm+r))).active = _
  rw [block_step, ← run_add, Nat.add_right_comm warm r period, run_add L.toLap s (warm+period) r,
    run_add L.toLap s warm r]
  exact run_active_shift L.toLap _ _ _ h r

theorem residue_profile_exact (L : SupportedLap ι Z) (s : State ι Z) (p : Probe ι Z)
    (B warm period rate : Nat) (h : DelayedShift L.toLap s warm period rate) (r k : Nat) :
    (profile (L.block period).toLap (L.run s (warm+r)) p B rate).holds k ↔
      p.holds B (L.run s (warm+r+k*period)) := by
  have eigen := residue_eigen L s warm period rate h r
  have nextShift : RootShift (L.block period).toLap (L.run s (warm+r)) rate := by
    unfold RootShift
    rw [eigen, (L.block period).advance_shift]
    rw [eigen]
  rw [run_add L.toLap s (warm+r) (k*period), ← block_run]
  exact profile_exact _ _ _ _ _ nextShift _

/-- A finite warmup followed by one clipped check per admitted residue. -/
def ResidueChecks (L : SupportedLap ι Z) (s t : State ι Z) (p : Probe ι Z)
    (B warm period l r U : Nat) : Prop :=
  (∀ n, n < warm → n ≤ U → (p.holds B (L.run s n) ↔ p.holds B (L.run t n))) ∧
      ∀ j : Fin period, warm+j.val ≤ U →
        (profile (L.block period).toLap (L.run s (warm+j.val)) p B l).checkThrough
          (profile (L.block period).toLap (L.run t (warm+j.val)) p B r)
          ((U-(warm+j.val))/period)

/-- Exact synchronized comparison over all counts up to U: a finite warmup
and one clipped check for each admissible residue. The number of residues
is the *value* of the positive period. -/
theorem periodic_check_iff (L : SupportedLap ι Z) (s t : State ι Z) (p : Probe ι Z)
    (B warm period l r U : Nat) (positive : 0 < period)
    (hl : DelayedShift L.toLap s warm period l) (hr : DelayedShift L.toLap t warm period r) :
    ResidueChecks L s t p B warm period l r U ↔
      ∀ n, n ≤ U → (p.holds B (L.run s n) ↔ p.holds B (L.run t n)) := by
  constructor
  · rintro ⟨early, residues⟩ n bound
    by_cases short : n < warm
    · exact early n short bound
    · let j : Fin period := ⟨(n-warm)%period, Nat.mod_lt _ positive⟩
      let k := (n-warm)/period
      have dec : warm+j.val+k*period = n := by
        have h := Nat.mod_add_div (n-warm) period
        dsimp [j, k]
        rw [Nat.mul_comm ((n-warm)/period) period]
        omega
      have startBound : warm+j.val ≤ U := by omega
      have kBound : k ≤ (U-(warm+j.val))/period :=
        (Nat.le_div_iff_mul_le positive).mpr (by omega)
      have same := (checkThrough_exact ..).mp (residues j startBound) k kBound
      rw [← dec]
      exact (residue_profile_exact L s p B warm period l hl _ _).symm.trans
        (same.trans (residue_profile_exact L t p B warm period r hr _ _))
  · intro all
    refine ⟨fun n _ bound => all n bound, ?_⟩
    intro j startBound
    apply (checkThrough_exact ..).mpr
    intro k kBound
    have product := (Nat.le_div_iff_mul_le positive).mp kBound
    exact (residue_profile_exact L s p B warm period l hl _ _).trans
      ((all (warm+j.val+k*period) (by omega)).trans
        (residue_profile_exact L t p B warm period r hr _ _).symm)

section Typed

open TypedExitTesting PairedRowSpend FixedCapHistory

universe i
variable {I : Interface.{i}} {v : I.View}

/-- A common typed prefix operation for one lap. The real suffix query
includes the chosen phase, exit and its final probe. Its syntactic depth
therefore already includes any last command. A finite index (e.g. `Fin k`)
models an enumerated list. An arbitrary terminal type is also permitted. -/
structure Phases (I : Interface.{i}) (v : I.View) where
  Index : Type i
  suffix : Index → Query I v
  wrap : Query I v → Query I v
  length : Nat
  positive : 0 < length
  depth_wrap (q : Query I v) : (wrap q).depth = length + q.depth

def Phases.word (C : Phases I v) (j : C.Index) : Nat → Query I v
  | 0 => C.suffix j
  | n+1 => C.wrap (C.word j n)

def Phases.Covers (C : Phases I v) : Prop :=
  ∀ q : Query I v, ∃ (j : C.Index) (n : Nat), q = C.word j n

theorem word_depth (C : Phases I v) (j : C.Index) (n : Nat) :
    (C.word j n).depth = n*C.length + (C.suffix j).depth := by
  induction n with
  | zero => simp [Phases.word]
  | succ n ih => simp only [Phases.word, C.depth_wrap, ih, Nat.succ_mul]; omega

/-- A local semantic adapter. It needs a root link, a single lap and the
indexed suffix/probe observations. No all-count agreement occurs in it. -/
structure Interpretation (C : Phases I v) (L : Lap ι Z) (p : Pricing I) (B : Nat) where
  related : Residual I v → State ι Z → Prop
  probe : C.Index → Probe ι Z
  suffix_exact {F s} : related F s → ∀ j, (C.suffix j).Holds p B F ↔ (probe j).holds B s
  lap_exact {F s} : related F s → ∃ G, related G (L.step s) ∧
    ∀ q, (C.wrap q).Holds p B F ↔ q.Holds p B G

theorem word_exact {C : Phases I v} {L : Lap ι Z} {p : Pricing I} {B : Nat}
    (A : Interpretation C L p B) {F s} (rel : A.related F s) (j : C.Index) (n : Nat) :
    (C.word j n).Holds p B F ↔ (A.probe j).holds B (L.run s n) := by
  induction n generalizing F s with
  | zero => exact A.suffix_exact rel j
  | succ n ih =>
    obtain ⟨G, rel', eq⟩ := A.lap_exact rel
    have rr := run_add L s 1 n
    rw [Nat.add_comm] at rr
    rw [rr]
    exact (eq (C.word j n)).trans (ih rel')

/-- When the suffix alone exceeds the horizon it imposes no check.
Otherwise one exact clipped threshold and the two warmups suffice. -/
def LowerChecks {C : Phases I v} {L : Lap ι Z} {p : Pricing I} {B : Nat}
    (A : Interpretation C L p B) (s t : State ι Z) (l r h : Nat) : Prop :=
  ∀ j, (C.suffix j).depth ≤ h →
    (profile L s (A.probe j) B l).checkThrough (profile L t (A.probe j) B r)
      ((h - (C.suffix j).depth) / C.length)

private theorem queries_of_counts {C : Phases I v} {L : Lap ι Z} {p : Pricing I} {B : Nat}
    (A : Interpretation C L p B) (cover : C.Covers) {F G s t} (left : A.related F s)
    (right : A.related G t) {h : Nat}
    (all : ∀ j, (C.suffix j).depth ≤ h → ∀ n, n ≤ (h-(C.suffix j).depth)/C.length →
      ((A.probe j).holds B (L.run s n) ↔ (A.probe j).holds B (L.run t n)))
    (q : Query I v) (bound : q.depth ≤ h) : q.Holds p B F ↔ q.Holds p B G := by
  obtain ⟨j, n, rfl⟩ := cover q
  rw [word_depth] at bound
  have suffixBound : (C.suffix j).depth ≤ h := by omega
  have countBound : n ≤ (h - (C.suffix j).depth) / C.length :=
    (Nat.le_div_iff_mul_le C.positive).mpr (by omega)
  exact (word_exact A left j n).trans
    ((all j suffixBound n countBound).trans (word_exact A right j n).symm)

theorem queries_through {C : Phases I v} {L : Lap ι Z} {p : Pricing I} {B : Nat}
    (A : Interpretation C L p B) (cover : C.Covers) {F G s t} (left : A.related F s)
    (right : A.related G t) {l r h : Nat} (hl : RootShift L s l) (hr : RootShift L t r)
    (checks : LowerChecks A s t l r h) (q : Query I v) (bound : q.depth ≤ h) :
    q.Holds p B F ↔ q.Holds p B G := by
  apply queries_of_counts A cover left right _ q bound
  intro j suffixBound n countBound
  have obs := (checkThrough_exact ..).mp (checks j suffixBound) n countBound
  exact (profile_exact _ _ _ _ _ hl _).symm.trans (obs.trans (profile_exact _ _ _ _ _ hr _))

/-- The same query coverage applies to a delayed-period proof. Its local
checks use the full suffix cost and positive public cycle length. -/
theorem periodic_clients_through {C : Phases I v} {L : SupportedLap ι Z}
    {p : Pricing I} {B : Nat} (A : Interpretation C L.toLap p B) (cover : C.Covers)
    {F G s t} (left : A.related F s) (right : A.related G t) {warm period l r h d : Nat}
    (positive : 0 < period) (hl : DelayedShift L.toLap s warm period l)
    (hr : DelayedShift L.toLap t warm period r)
    (checks : ∀ j, (C.suffix j).depth ≤ h →
      ResidueChecks L s t (A.probe j) B warm period l r ((h-(C.suffix j).depth)/C.length))
    (client : Client I d v) (hd : d ≤ h) : ClientAgree p B F G client := by
  apply FixedCapCover.client_of_bounded_queries
  intro q bound
  apply queries_of_counts A cover left right _ q (bound.trans hd)
  intro j hj
  exact (periodic_check_iff L s t (A.probe j) B warm period l r _ positive hl hr).mp (checks j hj)

theorem clients_through {C : Phases I v} {L : Lap ι Z} {p : Pricing I} {B : Nat}
    (A : Interpretation C L p B) (cover : C.Covers) {F G s t} (left : A.related F s)
    (right : A.related G t) {l r h d : Nat} (hl : RootShift L s l) (hr : RootShift L t r)
    (checks : LowerChecks A s t l r h) (c : Client I d v) (hd : d ≤ h) :
    ClientAgree p B F G c :=
  FixedCapCover.client_of_bounded_queries F G c
    (fun q bound => queries_through A cover left right hl hr checks q (bound.trans hd))

/-- An upper replay can exhibit either direction of discrepancy. The lower
certificate controls all smaller branching clients, including depth zero. -/
theorem minimum_client {C : Phases I v} {L : Lap ι Z} {p : Pricing I} {B : Nat}
    [∀ {w} (a : I.Command w), DecidableEq (I.Response a)]
    (A : Interpretation C L p B) (cover : C.Covers) {F G s t} (left : A.related F s)
    (right : A.related G t) {l r : Nat} (hl : RootShift L s l) (hr : RootShift L t r)
    (q : Query I v) (hit : ¬ (q.Holds p B F ↔ q.Holds p B G))
    (checks : 0 < q.depth → LowerChecks A s t l r (q.depth-1)) :
    (¬ ClientAgree p B F G (q.spine.toClient false)) ∧
      ∀ d (c : Client I d v), ¬ ClientAgree p B F G c → q.depth ≤ d := by
  constructor
  · intro agree
    exact hit ((q.observes_spine p B F).symm.trans
      ((agree.observes p B q.channel).trans (q.observes_spine p B G)))
  · intro d c sep
    by_contra notLe
    have hd : d < q.depth := Nat.lt_of_not_ge notLe
    exact sep (clients_through A cover left right hl hr (checks (by omega)) c (by omega))

end Typed


section Controls

/-- A zero-fee private two-cycle emits one reason from its second position.
Its exposure includes both possible returning source peaks. -/
private def swapLap : SupportedLap Bool Unit where
  advance := fun x i => x (!i)
  hazard := fun x => max (x false) (x true)
  emit := fun S _ => S true
  advance_shift := fun _ _ => rfl
  hazard_shift := fun d x => (fee_max d (x false) (x true)).symm
  push := fun S i => S (!i)
  push_exact := fun _ => rfl

private def flatState : State Bool Unit := ⟨fun _ => some 0, none, fun _ => False⟩
private def spike : State Bool Unit := ⟨fun i => if i then none else some 0, none, fun _ => False⟩

/-- A single actual root passes a shift check while no common global scalar
works. The other initial vector has genuine period two and a delayed reason. -/
theorem swap_boundary :
    RootShift swapLap.toLap flatState 0 ∧
    (¬ ∃ d, ∀ s : State Bool Unit, RootShift swapLap.toLap s d) ∧
    DelayedShift swapLap.toLap spike 0 2 0 ∧
    (¬ (swapLap.run spike 1).seen ()) ∧ (swapLap.run spike 2).seen () := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · rintro ⟨d, h⟩
    have bad := congrFun (h spike) false
    change some 0 = none at bad
    cases bad
  · funext b; cases b <;> rfl
  · simp [Lap.run, Lap.step, swapLap, spike, support]
  · simp [Lap.run, Lap.step, swapLap, spike, support]

/-- Testing the same fixed cutoff at two *different* counts can fabricate a
discrepancy even for two copies of the same root. -/
theorem count_desynchronization :
    (∀ n, before n (some 3) ↔ before n (some 3)) ∧
      before 2 (some 3) ∧ ¬ before 3 (some 3) := ⟨fun _ => Iff.rfl, by simp [before], by simp [before]⟩

private def surchargeLap (extra : Nat) : Lap Unit Unit where
  advance := fun x => x
  hazard := fun x => fee extra (x ())
  emit := fun _ _ => False
  advance_shift := fun _ _ => rfl
  hazard_shift d x := by
    change fee extra (fee d (x ())) = fee d (fee extra (x ()))
    rw [fee_add, fee_add, Nat.add_comm]

private def single (n : Nat) : State Unit Unit := ⟨fun _ => some n, none, fun _ => False⟩

/-- Identical returning vectors are compatible with different off-spine
hazards. The full local cap probe detects the discrepancy after one lap. -/
theorem returning_only_boundary :
    (surchargeLap 0).advance = (surchargeLap 8).advance ∧
      ((surchargeLap 0).run (single 0) 1).exposure = some 0 ∧
      ((surchargeLap 8).run (single 0) 1).exposure = some 8 := ⟨rfl, rfl, rfl⟩

private def unitFee : Lap Unit Unit where
  advance := shift 1
  hazard := fun x => fee 1 (x ())
  emit := fun _ _ => False
  advance_shift d x := by rw [shift_add, shift_add, Nat.add_comm]
  hazard_shift d x := (surchargeLap 1).hazard_shift d x

private def currentPeak : Probe Unit Unit := .cap (fun x => x ()) (fun _ _ => rfl)

private def binaryControl (B : Nat) : Bool :=
  let check s := bits unitFee s currentPeak B 1 (unitFee.advance s.active) rfl true true (fun _ => true)
  let left := check (single 0)
  let right := check (single 1)
  left.cutoff == some (B+1) && right.cutoff == some B &&
    left.compare right (B-1) && !(left.compare right B)

set_option exponentiation.threshold 4096 in
set_option maxRecDepth 16384 in
/-- The 4,097-bit cap is handled by arithmetic on its encoding. No unrolling
of the lap count occurs in this control. -/
theorem binary_cap_control : binaryControl (2^4096) = true := by decide

/-- Absent and zero peaks, a previously exceeded cap, a zero shift and
an equality exactly at cap all have different boundary cases. -/
theorem threshold_edges :
    firstUnsafe 0 none none 7 = none ∧
    firstUnsafe 0 none (some 0) 0 = none ∧
    firstUnsafe 0 none (some 0) 2 = some 3 ∧
    firstUnsafe 0 none (some 1) 0 = some 2 ∧
    firstUnsafe 0 (some 1) none 0 = some 2 ∧
    firstUnsafe 9 (some 0) (some 3) 2 = some 6 := by decide

end Controls

end Minerva.Transition.ReplayAffineLowerBound

/-- info: 'Minerva.Transition.ReplayAffineLowerBound.active_after_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ReplayAffineLowerBound.active_after_first

/-- info: 'Minerva.Transition.ReplayAffineLowerBound.exposure_after_second' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ReplayAffineLowerBound.exposure_after_second

/-- info: 'Minerva.Transition.ReplayAffineLowerBound.seen_after_second' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ReplayAffineLowerBound.seen_after_second

/-- info: 'Minerva.Transition.ReplayAffineLowerBound.probe_exposure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ReplayAffineLowerBound.probe_exposure

/-- info: 'Minerva.Transition.ReplayAffineLowerBound.firstUnsafe_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ReplayAffineLowerBound.firstUnsafe_exact

/-- info: 'Minerva.Transition.ReplayAffineLowerBound.clip_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ReplayAffineLowerBound.clip_eq_iff

/-- info: 'Minerva.Transition.ReplayAffineLowerBound.paired_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ReplayAffineLowerBound.paired_threshold

/-- info: 'Minerva.Transition.ReplayAffineLowerBound.profile_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ReplayAffineLowerBound.profile_exact

/-- info: 'Minerva.Transition.ReplayAffineLowerBound.checkThrough_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ReplayAffineLowerBound.checkThrough_exact

/-- info: 'Minerva.Transition.ReplayAffineLowerBound.bits_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ReplayAffineLowerBound.bits_model

/-- info: 'Minerva.Transition.ReplayAffineLowerBound.compare_bits_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ReplayAffineLowerBound.compare_bits_exact

/-- info: 'Minerva.Transition.ReplayAffineLowerBound.block_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ReplayAffineLowerBound.block_step

/-- info: 'Minerva.Transition.ReplayAffineLowerBound.block_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ReplayAffineLowerBound.block_run

/-- info: 'Minerva.Transition.ReplayAffineLowerBound.residue_profile_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ReplayAffineLowerBound.residue_profile_exact

/-- info: 'Minerva.Transition.ReplayAffineLowerBound.periodic_check_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ReplayAffineLowerBound.periodic_check_iff

/-- info: 'Minerva.Transition.ReplayAffineLowerBound.word_depth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ReplayAffineLowerBound.word_depth

/-- info: 'Minerva.Transition.ReplayAffineLowerBound.word_exact' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.ReplayAffineLowerBound.word_exact

/-- info: 'Minerva.Transition.ReplayAffineLowerBound.queries_through' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ReplayAffineLowerBound.queries_through

/-- info: 'Minerva.Transition.ReplayAffineLowerBound.periodic_clients_through' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ReplayAffineLowerBound.periodic_clients_through

/-- info: 'Minerva.Transition.ReplayAffineLowerBound.clients_through' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ReplayAffineLowerBound.clients_through

/-- info: 'Minerva.Transition.ReplayAffineLowerBound.minimum_client' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ReplayAffineLowerBound.minimum_client

/-- info: 'Minerva.Transition.ReplayAffineLowerBound.swap_boundary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ReplayAffineLowerBound.swap_boundary

/-- info: 'Minerva.Transition.ReplayAffineLowerBound.count_desynchronization' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ReplayAffineLowerBound.count_desynchronization

/-- info: 'Minerva.Transition.ReplayAffineLowerBound.returning_only_boundary' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ReplayAffineLowerBound.returning_only_boundary

/-- info: 'Minerva.Transition.ReplayAffineLowerBound.binary_cap_control' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ReplayAffineLowerBound.binary_cap_control

/-- info: 'Minerva.Transition.ReplayAffineLowerBound.threshold_edges' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.ReplayAffineLowerBound.threshold_edges
