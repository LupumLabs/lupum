import Lupum.Order.CheckpointFour
import Lupum.Order.CheckpointFourSharp
import Lupum.Order.CheckpointUnion
import Lupum.Order.CheckpointWord
import Minerva.Verification.VersionVectorCapacity

/-!
# Checking both endpoints of a veto with generated version-vector operations

The two station keys are local to one root. They mark the start and end
conditions of its cone. Merging markers across roots would lose their
pairing. The enclosing axis is retained or dropped as a whole.
-/

noncomputable section

namespace Minerva.Verification.VersionVectorCheckpoint

open Lupum.Order.Checkpoint Minerva.Verification.VersionVectorCapacity
open VersionVector Aeneas Aeneas.Std Result
open scoped Classical

private def key (side : Bool) : Key := if side then U32.ofNat 1 else U32.ofNat 0

private def mark (side : Bool) : Label :=
  ⟨⟨⟨[(key side, U64.ofNat 1)]⟩⟩, ⟨⟨by decide, trivial⟩, .singleton _⟩⟩

private theorem marker (side atKey : Bool) :
    weights mark key side atKey = if side = atKey then 1 else 0 := by
  cases side <;> cases atKey <;> decide +kernel

/-- A successful zero read on either side clears this root. -/
def Clear (events : List Bool) : Prop :=
  ∃ side, run mark events ⦃ out =>
    minerva.metis.version_vector.VersionVector.get out (key side)
      ⦃ value => value.val = 0 ⦄ ⦄

theorem clear_iff (events : List Bool) :
    Clear events ↔ ∃ side : Bool, side ∉ events := by
  apply exists_congr
  intro side
  obtain ⟨v, ok, post⟩ := WP.spec_imp_exists (get mark key events side)
  rw [get_eq_pure, WP.spec_ok] at post
  rw [ok, WP.spec_ok, get_eq_pure, WP.spec_ok, post, Finset.sup_apply]
  change _ = (⊥ : ℕ) ↔ _
  rw [Finset.sup_eq_bot_iff]
  cases side <;> simp [marker]

/-- With only one observed station the two-marker maximum is already a
singleton reading. No decoder can separate it from both singletons. -/
theorem one_station {label : Bool → Label} {keys : Unit → Key} {ok : Finset (Unit → ℕ)}
    (left : Accepts label keys ok [false]) (right : Accepts label keys ok [true]) :
    Accepts label keys ok [false, true] := by
  rw [accepts_iff] at left right ⊢
  simp only [List.toFinset_cons, List.toFinset_nil, Finset.sup_insert,
    Finset.sup_empty, sup_bot_eq] at left right ⊢
  rcases le_total (weights label keys false ()) (weights label keys true ()) with le | le
  · rwa [sup_eq_right.mpr (show weights label keys false ≤ weights label keys true from
      fun _ => le)]
  · rwa [sup_eq_left.mpr (show weights label keys true ≤ weights label keys false from
      fun _ => le)]

variable {α : Type} [LinearOrder α]

def markers (O : α → Prop) (r : α × α) (i j : α) : List Bool :=
  (if i = r.1 ∨ i < r.1 ∧ O r.1 then [false] else []) ++
  (if j = r.2 ∨ r.2 < j ∧ O r.2 then [true] else [])

theorem clear_markers (O : α → Prop) (r : α × α) (i j : α) :
    Clear (markers O r i j) ↔ ¬ Covers O r.1 r.2 i j := by
  rw [clear_iff]
  unfold markers Covers
  split_ifs <;> simp_all

def replay (O : α → Prop) (roots : Finset (α × α)) (i j : α) : Prop :=
  ∀ r ∈ roots, Clear (markers O r i j)

theorem replay_legal (O : α → Prop) (roots : Finset (α × α)) : Legal O (replay O roots) := by
  intro s t i j _ cover edge r mem
  rw [clear_markers]
  exact fun inner => (clear_markers ..).mp (edge r mem) (inner.trans cover)

/-- Filtering owners commutes with decoding their individual veto cones.
This equality also covers shared and duplicate roots. -/
theorem joint_replay {ι : Type} (O : α → Prop) (roots : ι → Finset (α × α)) (S : Finset ι) :
    joint (replay O ∘ roots) S = avoids O (selectedRoots roots S) := by
  funext i j
  apply propext
  constructor
  · rintro accepted s t ⟨a, ha, root⟩
    exact (clear_markers ..).mp (accepted a ha (s,t) root)
  · intro accepted a ha r hr
    exact (clear_markers ..).mpr (accepted ⟨a, ha, hr⟩)

/-- The exact price claim combines a successful check of all exceptional
cut sets with lower evidence over the original owner inventory. -/
theorem cheapest_replay_iff {ι : Type} [DecidableEq ι] {O : α → Prop}
    (roots : ι → Finset (α × α)) (w : ι → ℕ) (A S : Finset ι) (b : ℕ)
    {x y : α} {E : Finset α} (lt : x < y) (start : O x) (finish : O y)
    (cover : ∀ v, x < v → v < y → ¬ O v → v ∈ E)
    (valid : ∀ ⦃s t⦄, selectedRoots roots A s t → x ≤ s ∧ s < t ∧ t ≤ y) :
    Cheapest (replay O ∘ roots) w x y b A S ↔ S ⊆ A ∧
      (∀ P ∈ scenarios E b, BlocksScenario O roots x y b S P) ∧
      PriceBound (replay O ∘ roots) w x y b A ∅ (∑ a ∈ S, w a) := by
  rw [cheapest_iff, ← refuses_iff_potential, joint_replay]
  refine and_congr_right fun sub => and_congr_left' (refuses_iff_blocks lt start finish cover ?_)
  rintro s t ⟨a, ha, r⟩
  exact valid ⟨a, sub ha, r⟩

/-- The implementation can express exactly the legal predicates on
increasing pairs, with no bound on the number of roots per axis. -/
theorem representable_iff [Fintype α] (O : α → Prop) (G : α → α → Prop) :
    (∃ roots, ∀ i j, i < j → (replay O roots i j ↔ G i j)) ↔ Legal O G := by
  constructor
  · rintro ⟨roots, law⟩ s t i j st cover edge
    have ij : i < j := (cover.1.elim le_of_eq fun h => h.1.le).trans_lt
      (st.trans_le (cover.2.elim ge_of_eq fun h => h.1.le))
    exact (law _ _ st).mp (replay_legal O roots st cover ((law _ _ ij).mpr edge))
  · intro legal
    refine ⟨Finset.univ.filter fun r => MinimalForbidden O G r.1 r.2, ?_⟩
    intro i j lt
    constructor
    · intro accepted
      by_contra bad
      obtain ⟨s, t, root, cover⟩ := exists_minimalForbidden O lt bad
      exact (clear_markers ..).mp (accepted (s,t)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, root⟩)) cover
    · intro edge r hr
      have root := (Finset.mem_filter.mp hr).2
      exact (clear_markers ..).mpr fun cover => root.forbidden (legal root.lt cover edge)

/-- The size bound counts selected axes, even when an axis vetoes many blocks. -/
theorem certificate [Fintype α] [BoundedOrder α] {ι : Type} (O : α → Prop)
    (roots : ι → Finset (α × α)) (S : Finset ι) {h : ℕ}
    (bot : O ⊥) (top : O ⊤) (exceptions : Nat.card {v // ¬ O v} ≤ h)
    (refusal : Refuses (joint (replay O ∘ roots) S) ⊥ ⊤ 4) :
    ∃ T ⊆ S, Refuses (joint (replay O ∘ roots) T) ⊥ ⊤ 4 ∧ T.card ≤ 4 + h + h ^ 2 / 4 :=
  four_certificate bot top exceptions (fun _ _ => replay_legal ..) refusal

/-- Every axis projection, including all single deletions, has exactly
the same bounded response under replay. -/
theorem compile [Fintype α] {ι : Type} (O : α → Prop) (F : ι → α → α → Prop)
    (legal : ∀ a, Legal O (F a)) :
    ∃ roots : ι → Finset (α × α), ∀ S x y b,
      Refuses (joint (replay O ∘ roots) S) x y b ↔ Refuses (joint F S) x y b := by
  choose roots law using fun a => (representable_iff O (F a)).mpr (legal a)
  refine ⟨roots, fun S x y b => ?_⟩
  constructor
  · exact fun no k le p => no k le (p.mono fun i j lt edge a mem =>
      (law a i j lt).mpr (edge a mem))
  · exact fun no k le p => no k le (p.mono fun i j lt edge a mem =>
      (law a i j lt).mp (edge a mem))

/-- The same worst-case thresholds apply to the generated merge and read client. -/
theorem replay_bound_iff_wordBound {b h c : ℕ} (hb : 3 ≤ b) :
    (∀ {β ι : Type} [LinearOrder β] [Fintype β] [BoundedOrder β]
      {P : β → Prop} (roots : ι → Finset (β × β)) (S : Finset ι),
      P ⊥ → P ⊤ → Nat.card {v // ¬ P v} ≤ h →
      Refuses (joint (replay P ∘ roots) S) ⊥ ⊤ b →
      ∃ T ⊆ S, Refuses (joint (replay P ∘ roots) T) ⊥ ⊤ b ∧ T.card ≤ c) ↔
    WordBound b h c := by
  rw [← ownerBound_iff_wordBound hb]
  constructor
  · intro bound β ι _ _ _ P F S bot top exceptions legal noPlan
    -- No legality assumption is available for owners outside the inventory.
    let listed (a : ι) (i j : β) := a ∈ S → F a i j
    have closed : ∀ a, Legal P (listed a) :=
      fun a _ _ _ _ lt cov edge ha => legal a ha lt cov (edge ha)
    obtain ⟨roots, law⟩ := compile P listed closed
    have eq (T : Finset ι) (sub : T ⊆ S) : joint listed T = joint F T := by
      funext i j
      exact propext ⟨fun ok a ha => ok a ha (sub ha), fun ok a ha _ => ok a ha⟩
    obtain ⟨T, sub, refused, size⟩ := bound roots S bot top exceptions
      ((law S _ _ _).mpr (by rwa [eq S Finset.Subset.rfl]))
    exact ⟨T, sub, by rw [← eq T sub, ← law]; exact refused, size⟩
  · intro bound β ι _ _ _ P roots S bot top exceptions noPlan
    exact bound bot top exceptions (fun _ _ => replay_legal ..) noPlan

/-- Sharpness survives the restriction to generated folds and reads. -/
theorem sharp (h : ℕ) :
    ∃ (n : ℕ) (O : Fin (n + 1) → Prop)
      (roots : Fin (4 + h + h ^ 2 / 4) → Finset (Fin (n + 1) × Fin (n + 1))),
      O 0 ∧ O (Fin.last n) ∧ Nat.card {v // ¬ O v} = h ∧
      ∀ S, Refuses (joint (replay O ∘ roots) S) 0 (Fin.last n) 4 ↔ S = Finset.univ := by
  obtain ⟨n, O, F, bot, top, count, legal, full, minimal⟩ := four_sharp h
  obtain ⟨roots, law⟩ := compile O F legal
  refine ⟨n, O, roots, bot, top, count, fun S => ?_⟩
  rw [law]
  exact ⟨minimal S, fun eq => eq.symm ▸ full⟩

end Minerva.Verification.VersionVectorCheckpoint

/-- info: 'Minerva.Verification.VersionVectorCheckpoint.Clear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VersionVectorCheckpoint.Clear

/-- info: 'Minerva.Verification.VersionVectorCheckpoint.clear_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VersionVectorCheckpoint.clear_iff

/-- info: 'Minerva.Verification.VersionVectorCheckpoint.one_station' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VersionVectorCheckpoint.one_station

/-- info: 'Minerva.Verification.VersionVectorCheckpoint.markers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VersionVectorCheckpoint.markers

/-- info: 'Minerva.Verification.VersionVectorCheckpoint.clear_markers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VersionVectorCheckpoint.clear_markers

/-- info: 'Minerva.Verification.VersionVectorCheckpoint.replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VersionVectorCheckpoint.replay

/-- info: 'Minerva.Verification.VersionVectorCheckpoint.replay_legal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VersionVectorCheckpoint.replay_legal

/-- info: 'Minerva.Verification.VersionVectorCheckpoint.representable_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VersionVectorCheckpoint.representable_iff

/-- info: 'Minerva.Verification.VersionVectorCheckpoint.certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VersionVectorCheckpoint.certificate

/-- info: 'Minerva.Verification.VersionVectorCheckpoint.compile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VersionVectorCheckpoint.compile

/-- info: 'Minerva.Verification.VersionVectorCheckpoint.sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VersionVectorCheckpoint.sharp
/-- info: 'Minerva.Verification.VersionVectorCheckpoint.joint_replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VersionVectorCheckpoint.joint_replay

/-- info: 'Minerva.Verification.VersionVectorCheckpoint.cheapest_replay_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VersionVectorCheckpoint.cheapest_replay_iff

/-- info: 'Minerva.Verification.VersionVectorCheckpoint.replay_bound_iff_wordBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VersionVectorCheckpoint.replay_bound_iff_wordBound
