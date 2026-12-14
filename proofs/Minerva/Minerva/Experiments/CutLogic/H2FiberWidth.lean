import Minerva.Experiments.CutLogic.BinaryLayerWitness
import Mathlib.Data.Fintype.Sum

/-! A fixed five-world future with two initially enabled events and arbitrarily
many maximal representatives of a middle world. -/

namespace Minerva.Experiments.CutLogic.H2FiberWidth

open MinervaOrder.FloorFamily MinervaOrder.ResidualReindexing
open BinaryLayerWitness (Target world)

variable {D : Type*} [Fintype D]

private abbrev Event (D : Type*) := Bool ⊕ D
private abbrev gate (b : Bool) : Event D := .inl b
private abbrev delayed (d : D) : Event D := .inr d

private def isDelayed : Event D → Bool
  | .inl _ => false
  | .inr _ => true

private def hidden : Finset (Event D) := Finset.univ.filter (fun e => isDelayed e)

@[simp] private theorem gate_not_hidden (b : Bool) : gate b ∉ (hidden : Finset (Event D)) := by
  simp [hidden, isDelayed]

@[simp] private theorem delayed_hidden (d : D) : delayed d ∈ (hidden : Finset (Event D)) := by
  simp [hidden, isDelayed]

/-- Either gate makes every hidden event independently available. -/
def family (D : Type*) [Fintype D] [DecidableEq D] : Family (Event D) :=
  Finset.univ.powerset.filter fun x => x = ∅ ∨ gate false ∈ x ∨ gate true ∈ x

variable [DecidableEq D]

@[simp] private theorem mem_family (x : Finset (Event D)) :
    x ∈ family D ↔ x = ∅ ∨ gate false ∈ x ∨ gate true ∈ x := by
  simp [family]

@[simp] private theorem full_carrier : carrier (family D) = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro e
  exact mem_carrier.mpr ⟨Finset.univ, (mem_family _).mpr (Or.inr (Or.inl (by simp))), by simp⟩

theorem family_antimatroid : Antimatroid (family D) ∧ Rooted (family D) := by
  have accessible : Accessible (family D) := by
    intro x hx ne
    have gate_in : ∃ b, gate b ∈ x := by
      rcases (mem_family x).mp hx with empty | left | right
      · exact (ne empty).elim
      · exact ⟨false, left⟩
      · exact ⟨true, right⟩
    obtain ⟨b, bIn⟩ := gate_in
    by_cases only : x = {gate b}
    · subst x
      exact ⟨gate b, by simp, by simp⟩
    · obtain ⟨e, eIn, eNe⟩ : ∃ e ∈ x, e ≠ gate b := by
        by_contra! none
        exact only (Finset.Subset.antisymm (fun e he => Finset.mem_singleton.mpr (none e he))
          (Finset.singleton_subset_iff.mpr bIn))
      have stays : gate b ∈ x.erase e := Finset.mem_erase.mpr ⟨eNe.symm, bIn⟩
      cases b
      · exact ⟨e, eIn, (mem_family _).mpr (Or.inr (Or.inl stays))⟩
      · exact ⟨e, eIn, (mem_family _).mpr (Or.inr (Or.inr stays))⟩
  refine ⟨⟨accessible, ?_⟩, (mem_family _).mpr (Or.inl rfl)⟩
  intro x xMem y yMem
  rcases (mem_family x).mp xMem with rfl | left | right
  · simpa using yMem
  · exact (mem_family _).mpr (Or.inr (Or.inl (Finset.mem_union_left _ left)))
  · exact (mem_family _).mpr (Or.inr (Or.inr (Finset.mem_union_left _ right)))

abbrev Source (D : Type*) [Fintype D] [DecidableEq D] := FeasiblePunctured (family D)

def root : Source D := ⟨∅, by simp, by
  intro empty
  have present : gate false ∈ carrier (family D) := by simp
  rw [← empty] at present
  exact Finset.notMem_empty _ present⟩

theorem root_enabled : (enabled (family D) (root : Source D).1).card = 2 := by
  have eq : enabled (family D) (root : Source D).1 = {gate false, gate true} := by
    ext e
    cases e with
    | inl b => cases b <;> simp [root, mem_enabled]
    | inr d => simp [root, mem_enabled]
  rw [eq]
  simp

private abbrev View := Bool × Bool × Bool

private def view (x : Finset (Event D)) : View :=
  (decide (gate false ∈ x), decide (gate true ∈ x), decide (hidden ⊆ x))

private def viewIndex : View → Fin 9
  | (false, false, _) => 3
  | (true, false, false) => 5
  | (false, true, false) => 6
  | (true, true, false) => 7
  | (_, _, true) => 8

private def viewValid (v : View) : Prop := v.2.2 = true → v.1 ≠ v.2.1

private def viewLe (v w : View) : Prop :=
  (v.1 = true → w.1 = true) ∧ (v.2.1 = true → w.2.1 = true) ∧
    (v.2.2 = true → w.2.2 = true)

private instance (v : View) : Decidable (viewValid v) := inferInstanceAs (Decidable (_ → _))
private instance (v w : View) : Decidable (viewLe v w) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private theorem view_univ :
    view (Finset.univ : Finset (Event D)) = (true, true, true) := by
  simp [view]

private theorem view_mono {x y : Finset (Event D)} (xy : x ⊆ y) :
    viewLe (view x) (view y) := by
  simpa [viewLe, view] using
    (show (gate false ∈ x → gate false ∈ y) ∧
      (gate true ∈ x → gate true ∈ y) ∧
      (hidden ⊆ x → hidden ⊆ y) from ⟨fun h => xy h, fun h => xy h, fun sub => sub.trans xy⟩)

variable [Nonempty D] in
private theorem valid_view (x : Source D) : viewValid (view x.1) := by
  intro full same
  have hSub : (hidden : Finset (Event D)) ⊆ x.1 := of_decide_eq_true full
  have gates : gate false ∈ x.1 ↔ gate true ∈ x.1 := by simpa [view] using same
  have nonempty : x.1 ≠ ∅ := by
    obtain ⟨d⟩ := ‹Nonempty D›
    intro empty
    simpa [empty] using hSub (delayed_hidden d)
  have hL : gate false ∈ x.1 := by
    rcases (mem_family _).mp x.2.1 with empty | lo | hi
    · exact (nonempty empty).elim
    · exact lo
    · exact gates.mpr hi
  have universal : ∀ e, e ∈ x.1 := by
    intro e
    cases e with
    | inl b => cases b
               · exact hL
               · exact gates.mp hL
    | inr d => exact hSub (delayed_hidden d)
  exact x.2.2 ((Finset.eq_univ_of_forall universal).trans (full_carrier (D := D)).symm)

private theorem map_mono_bits :
    ∀ v w : View, viewValid v → viewValid w → viewLe v w →
      world (viewIndex v) ≤ world (viewIndex w) := by decide +kernel

private def liftView (v : View) (q : Fin 9) : View :=
  if q = 3 then v else if q = 5 then (true, false, false) else
  if q = 6 then (false, true, false) else if q = 7 then (true, true, false) else
  if v.2.1 then (false, true, true) else (true, false, true)

private theorem lift_bits :
    ∀ v : View, viewValid v → ∀ q : Fin 9, world (viewIndex v) ≤ world q →
      viewValid (liftView v q) ∧ viewLe v (liftView v q) ∧ viewIndex (liftView v q) = q := by
  decide +kernel

private theorem world_surjective : ∀ q : Target, ∃ i : Fin 9, world i = q := by decide +kernel

private def selects (v : View) : Event D → Bool
  | .inl false => v.1
  | .inl true => v.2.1
  | .inr _ => v.2.2

private def extend (x : Finset (Event D)) (v : View) : Finset (Event D) :=
  x ∪ Finset.univ.filter (fun e => selects v e)

private theorem extend_above {x : Finset (Event D)} {v : View} : x ⊆ extend x v :=
  Finset.subset_union_left

private theorem extend_view {x : Finset (Event D)} {v : View} (h : viewLe (view x) v) :
    view (extend x v) = v := by
  have lo : gate false ∈ x → v.1 = true := by simpa [view] using h.1
  have hi : gate true ∈ x → v.2.1 = true := by simpa [view] using h.2.1
  have all : (hidden : Finset (Event D)) ⊆ x → v.2.2 = true := by
    simpa [view] using h.2.2
  have left : gate false ∈ extend x v ↔ v.1 = true := by
    simp [extend, selects, or_iff_right_of_imp lo]
  have right : gate true ∈ extend x v ↔ v.2.1 = true := by
    simp [extend, selects, or_iff_right_of_imp hi]
  have hiddenFull : (hidden : Finset (Event D)) ⊆ extend x v ↔ v.2.2 = true := by
    constructor
    · intro added
      by_contra absent
      apply absent
      apply all
      intro e he
      cases e with
      | inl b => exact (gate_not_hidden b he).elim
      | inr d => simpa [extend, selects, absent] using added he
    · intro present e he
      cases e with
      | inl b => exact (gate_not_hidden b he).elim
      | inr d => simp [extend, selects, present]
  apply Prod.ext
  · change decide (gate false ∈ extend x v) = v.1
    simp [left]
  · apply Prod.ext
    · change decide (gate true ∈ extend x v) = v.2.1
      simp [right]
    · change decide (hidden ⊆ extend x v) = v.2.2
      simp [hiddenFull]

private theorem extend_mem {x : Finset (Event D)} {v : View}
    (hx : x ∈ family D) (vValid : viewValid v) (matching : view (extend x v) = v) :
    extend x v ∈ family D := by
  have none : ∀ b, gate b ∉ extend x v → (if b then v.2.1 else v.1) = false := by
    intro b absent
    cases b
    · have := congrArg Prod.fst matching
      simpa [view, absent] using this.symm
    · have := congrArg (fun a => a.2.1) matching
      simpa [view, absent] using this.symm
  apply (mem_family _).mpr
  by_cases lo : gate false ∈ extend x v
  · exact Or.inr (Or.inl lo)
  by_cases hi : gate true ∈ extend x v
  · exact Or.inr (Or.inr hi)
  left
  have xEmpty : x = ∅ := ((mem_family _).mp hx).resolve_right
    (fun chosen => chosen.elim (fun hit => lo (extend_above hit)) (fun hit => hi (extend_above hit)))
  have left : v.1 = false := none false lo
  have right : v.2.1 = false := none true hi
  have last : v.2.2 = false :=
    Bool.eq_false_iff.mpr (fun h => vValid h (left.trans right.symm))
  cases v with
  | mk l rest =>
    obtain ⟨r, g⟩ := rest
    simp only at left right last
    subst l r g
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e
    cases e with
    | inl b => cases b <;> simp [extend, selects, xEmpty]
    | inr d => simp [extend, selects, xEmpty]

variable [Nonempty D]

def projection : Source D →o Target where
  toFun x := world (viewIndex (view x.1))
  monotone' := fun x y xy => map_mono_bits _ _ (valid_view x) (valid_view y) (view_mono xy)

theorem lifts : UpLift (projection : Source D →o Target) := by
  intro x q above
  obtain ⟨q, rfl⟩ := world_surjective q
  let v := liftView (view x.1) q
  obtain ⟨valid, le, index⟩ := lift_bits (view x.1) (valid_view x) q above
  have matching : view (extend x.1 v) = v := extend_view le
  have proper : extend x.1 v ≠ carrier (family D) := by
    intro complete
    have bad : v = (true, true, true) := matching.symm.trans
      ((congrArg view (complete.trans full_carrier)).trans view_univ)
    have validV : viewValid v := valid
    rw [bad] at validV
    exact validV rfl rfl
  exact ⟨⟨extend x.1 v, extend_mem x.2.1 valid matching, proper⟩, extend_above,
    by change world (viewIndex (view (extend x.1 v))) = world q; rw [matching, index]⟩

private theorem root_bits :
    ∀ v : View, world (viewIndex v) = world 3 ↔ v.1 = false ∧ v.2.1 = false := by
  decide +kernel

theorem root_fiber (x : Source D) : projection x = world 3 ↔ x = root := by
  constructor
  · intro image
    have flags := (root_bits (view x.1)).mp image
    have noGates : gate false ∉ x.1 ∧ gate true ∉ x.1 := by simpa [view] using flags
    exact Subtype.ext (((mem_family _).mp x.2.1).resolve_right
      (fun choose => choose.elim noGates.1 noGates.2))
  · rintro rfl
    apply (root_bits (view (root : Source D).1)).mpr
    simp [view, root]

theorem image_exact (q : Target) :
    (∃ x : Source D, projection x = q) ↔ world 3 ≤ q := by
  have atRoot := (root_fiber (root : Source D)).mpr rfl
  constructor
  · rintro ⟨x, rfl⟩
    rw [← atRoot]
    exact projection.monotone (Finset.empty_subset x.1)
  · intro below
    obtain ⟨x, _, label⟩ := lifts (atRoot ▸ below)
    exact ⟨x, label⟩

def middle (b : Bool) : Target := world (if b then 6 else 5)

private theorem middle_bits :
    ∀ b : Bool, ∀ v : View, world (viewIndex v) = middle b ↔ v = (!b, b, false) := by
  decide +kernel

private def almost (b : Bool) (d : D) : Source D :=
  ⟨insert (gate b) (hidden.erase (delayed d)), by
    apply (mem_family _).mpr
    cases b
    · exact Or.inr (Or.inl (Finset.mem_insert_self _ _))
    · exact Or.inr (Or.inr (Finset.mem_insert_self _ _)),
    by
      intro complete
      have present : delayed d ∈ carrier (family D) := by simp
      rw [← complete] at present
      simp at present⟩

omit [Nonempty D] in
@[simp] private theorem gate_mem_almost (b c : Bool) (d : D) :
    gate c ∈ (almost b d).1 ↔ c = b := by simp [almost]

omit [Nonempty D] in
@[simp] private theorem delayed_mem_almost (b : Bool) (d e : D) :
    delayed e ∈ (almost b d).1 ↔ e ≠ d := by simp [almost]

omit [Nonempty D] in
private theorem almost_view (b : Bool) (d : D) : view (almost b d).1 = (!b, b, false) := by
  have missing : ¬hidden ⊆ (almost b d).1 := by
    intro full
    exact (delayed_mem_almost b d d).mp (full (delayed_hidden d)) rfl
  cases b <;> simp [view, missing]

private theorem almost_label (b : Bool) (d : D) : projection (almost b d) = middle b :=
  (middle_bits b _).mpr (almost_view b d)

private theorem almost_maximal (b : Bool) (d : D) : MaximalFiber projection (almost b d) := by
  intro y above label
  have bits := (middle_bits b _).mp (label.trans (almost_label b d))
  have noOtherGate : ∀ c, gate c ∈ y.1 → c = b := by
    have left := congrArg Prod.fst bits
    have right := congrArg (fun v => v.2.1) bits
    intro c has
    cases b <;> cases c <;> simp_all [view]
  have notFull : ¬hidden ⊆ y.1 := by
    have fullBit := congrArg (fun v => v.2.2) bits
    simpa [view] using fullBit
  have omits : delayed d ∉ y.1 := by
    intro filled
    apply notFull
    intro e hd
    cases e with
    | inl c => exact (gate_not_hidden c hd).elim
    | inr e =>
      by_cases same : e = d
      · simpa [same] using filled
      · exact above ((delayed_mem_almost b d e).mpr same)
  intro e has
  cases e with
  | inl c => exact (gate_mem_almost b c d).mpr (noOtherGate c has)
  | inr e => exact (delayed_mem_almost b d e).mpr (fun equal => omits (equal ▸ has))

/-- Each hidden event gives a distinct maximal representative in either fixed
middle fibre. This already makes the number of maximal representatives unbounded
for one target with two initially enabled events. -/
def maximalMiddleRepresentatives (b : Bool) :
    D ↪ {x : Source D // projection x = middle b ∧ MaximalFiber projection x} where
  toFun d := ⟨almost b d, almost_label b d, almost_maximal b d⟩
  inj' := by
    intro d e equal
    by_contra different
    have sameCut := congrArg Subtype.val equal
    have has := (delayed_mem_almost b e d).mpr different
    rw [← show almost b d = almost b e from sameCut] at has
    exact (delayed_mem_almost b d d).mp has rfl

/-- Identifying hidden events collapses differently labelled old cuts.
Their common image remains proper if the opposite gate has a singleton class. -/
theorem identifying_hidden_events_loses_labels {Q : Type*} [DecidableEq Q]
    (pi : Event D → Q) {d e : D} (different : d ≠ e)
    (identified : pi (delayed d) = pi (delayed e)) :
    ∃ x y : Source D, x.1.image pi = y.1.image pi ∧ projection x ≠ projection y ∧
      ((∀ g, pi g = pi (gate true) → g = gate true) →
        x.1.image pi ≠ (carrier (family D)).image pi) := by
  let full : Source D := ⟨insert (gate false) hidden,
    (mem_family _).mpr (Or.inr (Or.inl (Finset.mem_insert_self _ _))), by
      intro complete
      have present : gate true ∈ carrier (family D) := by simp
      rw [← complete] at present
      simp at present⟩
  have fullView : view full.1 = (true, false, true) := by
    have included : (hidden : Finset (Event D)) ⊆ full.1 := Finset.subset_insert _ _
    simp [view, full, included]
  refine ⟨almost false d, full, Finset.Subset.antisymm ?_ ?_, ?_, ?_⟩
  · apply Finset.image_subset_image
    exact Finset.insert_subset_insert (gate false) (Finset.erase_subset _ _)
  · intro q hit
    obtain ⟨p, present, rfl⟩ := Finset.mem_image.mp hit
    apply Finset.mem_image.mpr
    cases p with
    | inl b =>
      have bFalse : b = false := by simpa [full] using present
      exact ⟨gate b, (gate_mem_almost false b d).mpr bFalse, rfl⟩
    | inr h =>
      by_cases same : h = d
      · exact ⟨delayed e, (delayed_mem_almost false d e).mpr different.symm, by
          subst h
          exact identified.symm⟩
      · exact ⟨delayed h, (delayed_mem_almost false d h).mpr same, rfl⟩
  · rw [almost_label]
    change middle false ≠ world (viewIndex (view full.1))
    rw [fullView]
    decide
  · intro separate equal
    have right : pi (gate true) ∈ (carrier (family D)).image pi :=
      Finset.mem_image_of_mem _ (by simp)
    obtain ⟨g, present, same⟩ := Finset.mem_image.mp (equal.symm ▸ right)
    rw [separate g same] at present
    exact Bool.noConfusion ((gate_mem_almost false true d).mp present)

end Minerva.Experiments.CutLogic.H2FiberWidth

/-- info: 'Minerva.Experiments.CutLogic.H2FiberWidth.family_antimatroid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.H2FiberWidth.family_antimatroid

/-- info: 'Minerva.Experiments.CutLogic.H2FiberWidth.root_enabled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.H2FiberWidth.root_enabled

/-- info: 'Minerva.Experiments.CutLogic.H2FiberWidth.lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.H2FiberWidth.lifts

/-- info: 'Minerva.Experiments.CutLogic.H2FiberWidth.root_fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.H2FiberWidth.root_fiber

/-- info: 'Minerva.Experiments.CutLogic.H2FiberWidth.image_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.H2FiberWidth.image_exact

/-- info: 'Minerva.Experiments.CutLogic.H2FiberWidth.maximalMiddleRepresentatives' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.H2FiberWidth.maximalMiddleRepresentatives

/-- info: 'Minerva.Experiments.CutLogic.H2FiberWidth.identifying_hidden_events_loses_labels' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.H2FiberWidth.identifying_hidden_events_loses_labels
