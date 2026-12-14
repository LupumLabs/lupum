import Minerva.Transition.FixedCapCutoff

set_option autoImplicit false

/-! # Reachable reason support of a finite priced table

The terminal type can be infinite. The concrete table lists only finitely many
terminal reasons. Every joint derivative retains its initial reason bits outside this finite
list, including when that initial mask has infinite support.
-/

namespace Minerva.Transition.FixedCapTableCutoff

open TypedExitTesting PairedRowSpend PairedRowBudget FixedCapHistory FixedCapNormal FixedCapCutoff

universe i
variable {I : Interface.{i}} {p : Pricing I} {v : I.View} {b : Nat}

private def terminalOf {a : I.Command v} : (Outcome a × Nat) → Option I.Terminal
  | (.inr z, _) => some z
  | (.inl _, _) => none

def reasons (T : Table p) : List I.Terminal :=
  T.views.flatMap fun v => (T.states v).flatMap fun s =>
    (T.commands v).flatMap fun a => (T.rows s a).filterMap terminalOf

theorem reason_mem (T : Table p) (s : I.State v) (a : I.Command v) (z : I.Terminal)
    (row : I.row s a (.inr z)) : z ∈ reasons T := by
  obtain ⟨inc, paid⟩ := (p.project ..).1 row
  simp only [reasons, List.mem_flatMap, List.mem_filterMap]
  exact ⟨v, T.allViews v, s, T.allStates s, a, T.allCommands a,
    (.inr z, inc), (T.exactRow ..).2 paid, rfl⟩

theorem mem_reasons_iff (T : Table p) (z : I.Terminal) :
    z ∈ reasons T ↔ ∃ (v : I.View) (s : I.State v) (a : I.Command v), I.row s a (.inr z) := by
  constructor
  · simp only [reasons, List.mem_flatMap, List.mem_filterMap]
    rintro ⟨w, _, s, _, a, _, ⟨o, k⟩, present, found⟩
    cases o with
    | inl _ => cases found
    | inr reason =>
      obtain rfl := Option.some.inj found
      exact ⟨w, s, a, (p.project ..).2 ⟨k, (T.exactRow ..).1 present⟩⟩
  · exact fun ⟨_, s, a, hit⟩ => reason_mem T s a z hit

def FixedOutside (labels : Finset I.Terminal) (base : I.Terminal → Bool) (n : Node I b v) : Prop :=
  ∀ z, z ∉ labels → n.1 z = base z

private theorem decode_seen (n : Node I b v) (z : I.Terminal) :
    (decode n).seen z ↔ n.1 z = true := by
  obtain ⟨seen, support | peaks⟩ := n <;> rfl

private theorem normalize_seen (F : Residual I v) (z : I.Terminal) :
    (normalize b F).1 z = true ↔ F.seen z := by
  classical simp [normalize]

theorem fixedOutside_next (labels : Finset I.Terminal)
    (contains : ∀ {w} (s : I.State w) (a : I.Command w) z, I.row s a (.inr z) → z ∈ labels)
    (base : I.Terminal → Bool) (n : Node I b v) (h : FixedOutside labels base n)
    (a : I.Command v) (r : I.Response a) :
    FixedOutside labels base (FixedCapNormal.next p n a r) := by
  intro z outside
  apply Eq.trans _ (h z outside)
  apply Bool.eq_iff_iff.2
  constructor
  · intro atChild
    rcases (normalize_seen ..).1 atChild with old | ⟨s, _, _, row⟩
    · exact (decode_seen ..).1 old
    · exact (outside (contains s a z row)).elim
  · exact fun old => (normalize_seen ..).2 (Or.inl ((decode_seen ..).2 old))

def PairFixed (labels : Finset I.Terminal) (left right : I.Terminal → Bool) (n : StatePair I b) : Prop :=
  FixedOutside labels left n.2.1 ∧ FixedOutside labels right n.2.2

private abbrev SmallNode (labels : Finset I.Terminal) (b : Nat) (v : I.View) :=
  ({z // z ∈ labels} → Bool) × ((I.State v → Bool) ⊕ Peaks I b v)

private abbrev SmallPair (I : Interface.{i}) (labels : Finset I.Terminal) (b : Nat) :=
  Σ v : I.View, SmallNode labels b v × SmallNode labels b v

private def restrict (labels : Finset I.Terminal) (n : Node I b v) : SmallNode labels b v :=
  (fun z => n.1 z.val, n.2)

private noncomputable def expand (labels : Finset I.Terminal) (base : I.Terminal → Bool) (n : SmallNode labels b v) :
    Node I b v := by
  classical exact (fun z => if h : z ∈ labels then n.1 ⟨z, h⟩ else base z, n.2)

private theorem expand_restrict (labels : Finset I.Terminal) (base : I.Terminal → Bool) (n : Node I b v)
    (h : FixedOutside labels base n) : expand labels base (restrict labels n) = n := by
  classical
  refine Prod.ext ?_ rfl
  funext z
  by_cases mem : z ∈ labels
  · simp [expand, restrict, mem]
  · simp [expand, mem, h z mem]

private def shrinkPair (labels : Finset I.Terminal) (x : StatePair I b) : SmallPair I labels b :=
  ⟨x.1, restrict labels x.2.1, restrict labels x.2.2⟩

private noncomputable def expandPair (labels : Finset I.Terminal) (left right : I.Terminal → Bool)
    (x : SmallPair I labels b) : StatePair I b := pair (expand labels left x.2.1) (expand labels right x.2.2)

private theorem roundTrip (labels : Finset I.Terminal) (left right : I.Terminal → Bool)
    (x : StatePair I b) (h : PairFixed labels left right x) :
    expandPair labels left right (shrinkPair labels x) = x := by
  obtain ⟨v, L, R⟩ := x
  change pair (expand labels left (restrict labels L)) (expand labels right (restrict labels R)) = pair L R
  rw [expand_restrict labels _ L h.1, expand_restrict labels _ R h.2]

private theorem shrink_injective
    (labels : Finset I.Terminal)
    (contains : ∀ {w} (s : I.State w) (a : I.Command w) z, I.row s a (.inr z) → z ∈ labels)
    (s : StatePair I b) :
    Function.Injective (fun x : Reachable p s => shrinkPair labels x.val) := by
  let left := s.2.1.1
  let right := s.2.2.1
  have init : PairFixed labels left right s := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have inv : ∀ x : Reachable p s, PairFixed labels left right x.val := reachable_invariant p s _ init (by
    rintro x _ ⟨hL, hR⟩ ⟨a, r, rfl⟩
    exact ⟨fixedOutside_next labels contains _ _ hL a r, fixedOutside_next labels contains _ _ hR a r⟩)
  intro x y eq
  exact Subtype.ext ((roundTrip labels left right x.val (inv x)).symm.trans
    ((congrArg (expandPair labels left right) eq).trans (roundTrip labels left right y.val (inv y))))

/-- Exact rows give a finite reachable comparison graph even for an infinite
ambient reason alphabet. Each side may start with an arbitrary reason set.
Outside the supplied finite list, that side's original bits stay constant. -/
theorem finite_reachable_of_labels [Fintype I.View] [∀ w, Fintype (I.State w)]
    (labels : Finset I.Terminal)
    (contains : ∀ {w} (s : I.State w) (a : I.Command w) z, I.row s a (.inr z) → z ∈ labels)
    (s : StatePair I b) : Finite (Reachable p s) := by
  classical
  letI : Fintype (SmallPair I labels b) := by unfold SmallPair SmallNode Peaks; infer_instance
  exact Finite.of_injective _ (shrink_injective labels contains s)

/-- An explicit count available before exploring the comparison graph. At a
view with n states there are 2^n saturated supports and (b+2)^n bounded
peak maps, independently of the bits for the finitely many actual reasons. -/
theorem reachableCount_le [Fintype I.View] [∀ w, Fintype (I.State w)]
    (labels : Finset I.Terminal)
    (contains : ∀ {w} (s : I.State w) (a : I.Command w) z, I.row s a (.inr z) → z ∈ labels)
    (s : StatePair I b) :
    reachableCount p s ≤ ∑ w : I.View,
      (2 ^ labels.card * (2 ^ Fintype.card (I.State w) + (b+2) ^ Fintype.card (I.State w))) ^ 2 := by
  classical
  letI : Fintype (SmallPair I labels b) := by unfold SmallPair SmallNode Peaks; infer_instance
  apply Nat.le_trans (Nat.card_le_card_of_injective _ (shrink_injective labels contains s))
  apply Nat.le_of_eq
  simp only [SmallPair, SmallNode, Peaks, Nat.card_sigma, Nat.card_prod, Nat.card_sum, Nat.card_fun]
  simp [Nat.card_eq_fintype_card, pow_two]

theorem table_finite_reachable (T : Table p) (s : StatePair I b) : Finite (Reachable p s) := by
  classical
  letI : Fintype I.View := ⟨T.views.toFinset, fun w => List.mem_toFinset.2 (T.allViews w)⟩
  letI : ∀ w, Fintype (I.State w) := fun w =>
    ⟨(T.states w).toFinset, fun s => List.mem_toFinset.2 (T.allStates s)⟩
  exact finite_reachable_of_labels (reasons T).toFinset
    (fun s a z h => List.mem_toFinset.2 (reason_mem T s a z h)) s

theorem table_contextual_iff_bounded (T : Table p) (b : Nat) (H G : History I v)
    [∀ {w} (a : I.Command w), DecidableEq (I.Response a)] :
    Contextual p b H G ↔ ∀ q : Query I v, q.depth ≤ bound p b (root H) (root G) →
      (q.Holds p b (root H) ↔ q.Holds p b (root G)) := by
  letI := table_finite_reachable T (pair (normalize b (root H)) (normalize b (root G)))
  exact contextual_iff_bounded ..

end Minerva.Transition.FixedCapTableCutoff

/-- info: 'Minerva.Transition.FixedCapTableCutoff.reason_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapTableCutoff.reason_mem

/-- info: 'Minerva.Transition.FixedCapTableCutoff.mem_reasons_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapTableCutoff.mem_reasons_iff

/-- info: 'Minerva.Transition.FixedCapTableCutoff.fixedOutside_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapTableCutoff.fixedOutside_next

/-- info: 'Minerva.Transition.FixedCapTableCutoff.finite_reachable_of_labels' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapTableCutoff.finite_reachable_of_labels

/-- info: 'Minerva.Transition.FixedCapTableCutoff.reachableCount_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapTableCutoff.reachableCount_le

/-- info: 'Minerva.Transition.FixedCapTableCutoff.table_finite_reachable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapTableCutoff.table_finite_reachable

/-- info: 'Minerva.Transition.FixedCapTableCutoff.table_contextual_iff_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapTableCutoff.table_contextual_iff_bounded
