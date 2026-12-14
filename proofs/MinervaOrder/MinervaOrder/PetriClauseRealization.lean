import MinervaOrder.PetriClauses
import MinervaOrder.OccurrenceNet

/-!
# The clause constructor's resource certificate

Run induction confines reachable markings to encoded source states. Chain
tokens make that state unique; decoding needs no malformed-marking default.
The existing certificate then supplies the exact passive history observer.
-/

namespace MinervaOrder.PetriClauses.Clauses

open OccurrenceHistory PetriNet Spine

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {h : ι → ℕ} {C : Context h}

theorem encode_injective (K : Clauses C) : Function.Injective K.encode := by
  intro s t encoded
  apply Subtype.ext
  apply Subtype.ext
  funext i
  have point := congrFun encoded
    (.inl ⟨i, ⟨⟨s.1.1 i, Nat.lt_succ_of_le (s.1.2 i)⟩, s.2 i⟩⟩)
  by_contra different
  simp [encode, different] at point

theorem runs_encode (K : Clauses C) (valid : K.GuardEvidence)
    {s : State C} {w : List (Increment C)} {m : K.Place → ℕ}
    (run : Runs K.net (K.encode s) w m) :
    ∃ t, (OccurrenceHistory.system C).Path w s t ∧ m = K.encode t := by
  induction w generalizing s m with
  | nil => cases run; exact ⟨s, .nil _, rfl⟩
  | cons a w ih =>
    cases run with
    | cons _ enabled tail =>
      have ha := (K.enabled_encode_iff valid s a).mp enabled
      rw [K.fire_encode s a ha enabled] at tail
      obtain ⟨t, path, hm⟩ := ih tail
      exact ⟨t, .cons ⟨ha, rfl⟩ path, hm⟩

theorem path_runs (K : Clauses C) (valid : K.GuardEvidence)
    {s t : State C} {w : List (Increment C)}
    (path : (OccurrenceHistory.system C).Path w s t) :
    Runs K.net (K.encode s) w (K.encode t) := by
  induction path with
  | nil s => exact .nil _
  | @cons a s t u w step _ ih =>
    obtain ⟨ha, rfl⟩ := step
    have enabled := (K.enabled_encode_iff valid s a).mpr ha
    refine .cons a enabled ?_
    simpa only [K.fire_encode s a ha enabled] using ih

theorem reachable_image (K : Clauses C) (valid : K.GuardEvidence) (m : K.Place → ℕ) :
    Reachable K.net m ↔ ∃ s, (OccurrenceHistory.system C).Reach (seed C) s ∧ m = K.encode s := by
  constructor
  · rintro ⟨w, run⟩
    obtain ⟨s, path, hm⟩ := K.runs_encode valid run
    exact ⟨s, path.reach, hm⟩
  · rintro ⟨s, reachable, rfl⟩
    obtain ⟨w, path⟩ := (OccurrenceHistory.system C).reach_iff_path.mp reachable
    exact ⟨w, K.path_runs valid path⟩

noncomputable def decode (K : Clauses C) (valid : K.GuardEvidence)
    (m : ReachableMarking K.net) : State C :=
  ((K.reachable_image valid m.1).mp m.2).choose

theorem encode_decode (K : Clauses C) (valid : K.GuardEvidence)
    (m : ReachableMarking K.net) : K.encode (K.decode valid m) = m.1 :=
  ((K.reachable_image valid m.1).mp m.2).choose_spec.2.symm

theorem decode_eq (K : Clauses C) (valid : K.GuardEvidence)
    (m : ReachableMarking K.net) (s : State C) (hm : m.1 = K.encode s) :
    K.decode valid m = s :=
  K.encode_injective ((K.encode_decode valid m).trans hm)

theorem enabled_decode_iff (K : Clauses C) (valid : K.GuardEvidence)
    (m : ReachableMarking K.net) (a : Increment C) :
    Enabled K.net m.1 a ↔ Available C (K.decode valid m) a := by
  rw [← K.encode_decode valid m]
  exact K.enabled_encode_iff valid _ a

theorem decode_advance (K : Clauses C) (valid : K.GuardEvidence)
    (m : ReachableMarking K.net) (a : Increment C) (enabled : Enabled K.net m.1 a) :
    K.decode valid (m.advance a enabled) = advance C (K.decode valid m) a.coordinate := by
  apply K.decode_eq valid
  have ha := (K.enabled_decode_iff valid m a).mp enabled
  have en : Enabled K.net (K.encode (K.decode valid m)) a :=
    (K.enabled_encode_iff valid _ a).mpr ha
  change PetriNet.fire K.net m.1 a enabled = _
  funext p
  have point := congrFun (K.fire_encode (K.decode valid m) a ha en) p
  change K.encode (K.decode valid m) p - K.net.pre p a + K.net.post p a = _ at point
  rw [K.encode_decode valid m] at point
  exact point

noncomputable def certificate (K : Clauses C) (valid : K.GuardEvidence) :
    OccurrenceNet.Certificate K.net C where
  label := id
  decode := K.decode valid
  initial_eq := K.decode_eq valid (ReachableMarking.start K.net) (seed C) rfl
  sound m a enabled :=
    ⟨(K.enabled_decode_iff valid m a).mp enabled, (K.decode_advance valid m a enabled).symm⟩
  complete m a s step := by
    obtain ⟨ha, hs⟩ := step
    have enabled := (K.enabled_decode_iff valid m a).mpr ha
    exact ⟨a, enabled, rfl, (K.decode_advance valid m a enabled).trans hs⟩

theorem capacity_bound (K : Clauses C) (valid : K.GuardEvidence) :
    Bounded K.net K.capacity := by
  intro m reachable p
  obtain ⟨s, _, rfl⟩ := (K.reachable_image valid m).mp reachable
  exact K.encode_bounded s p

end MinervaOrder.PetriClauses.Clauses

/-- info: 'MinervaOrder.PetriClauses.Clauses.encode_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriClauses.Clauses.encode_injective

/-- info: 'MinervaOrder.PetriClauses.Clauses.runs_encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriClauses.Clauses.runs_encode

/-- info: 'MinervaOrder.PetriClauses.Clauses.path_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriClauses.Clauses.path_runs

/-- info: 'MinervaOrder.PetriClauses.Clauses.reachable_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriClauses.Clauses.reachable_image

/-- info: 'MinervaOrder.PetriClauses.Clauses.encode_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriClauses.Clauses.encode_decode

/-- info: 'MinervaOrder.PetriClauses.Clauses.decode_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriClauses.Clauses.decode_eq

/-- info: 'MinervaOrder.PetriClauses.Clauses.enabled_decode_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriClauses.Clauses.enabled_decode_iff

/-- info: 'MinervaOrder.PetriClauses.Clauses.decode_advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriClauses.Clauses.decode_advance

/-- info: 'MinervaOrder.PetriClauses.Clauses.certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriClauses.Clauses.certificate

/-- info: 'MinervaOrder.PetriClauses.Clauses.capacity_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriClauses.Clauses.capacity_bound
