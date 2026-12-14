import Minerva.Verification.PermittedObservationCoalitions

/-! A single implementation must answer *every* permitted plan from the
same code. The observer executes just one such plan on its copies. The
two quantifiers give different privacy thresholds. -/

noncomputable section

namespace Minerva.Verification.DotMapRekey.Display.Permission

open scoped Classical

variable {L W I Code : Type}

/-- The evaluator has the code and the chosen plan. It must supply all
the replies, with no fresh access to the input shares. -/
def Exact (M : Menu L I) (encode : Shares L W → Code) : Prop :=
  ∃ read : Code → Plan (L × W) I → List Bool,
    ∀ x p, Admitted M p → read (encode x) p = (observe p x).1

/-- The least information required is exactly the restriction to the
union of all available lanes. No joint cover is required. -/
theorem exact_iff (M : Menu L I) (encode : Shares L W → Code) :
    Exact M encode ↔
      ∀ x y, encode x = encode y → ∀ l, Accessible M l → x l = y l := by
  constructor
  · rintro ⟨read, correct⟩ x y eq
    apply (agreement_iff M x y).mp
    intro p ok
    rw [← correct x p ok, ← correct y p ok, eq]
  · intro retains
    refine ⟨fun c p => (observe p (Function.invFun encode c)).1, ?_⟩
    intro x p ok
    exact (agreement_iff M _ _).mpr
      (retains _ _ (Function.invFun_eq ⟨x, rfl⟩)) p ok

abbrev Visible (M : Menu L I) := {l // Accessible M l}

def project (M : Menu L I) (x : Shares L W) : Shares (Visible M) W :=
  fun l => x l.val

theorem project_exact (M : Menu L I) : Exact M (project (W := W) M) :=
  (exact_iff ..).mpr fun _ _ eq l hl => congrFun eq ⟨l, hl⟩

/-- This is the size of the projection code. Every other exact code has
at least as many values. -/
theorem sharp_size [Fintype L] [Fintype W] [Fintype Code] {M : Menu L I}
    {encode : Shares L W → Code} (exactRead : Exact M encode) :
    Fintype.card (Shares (Visible M) W) =
      2 ^ (Fintype.card W * Fintype.card (Visible M)) ∧
    Fintype.card (Shares (Visible M) W) ≤ Fintype.card Code := by
  let extend (x : Shares (Visible M) W) : Shares L W :=
    fun l => if h : Accessible M l then x ⟨l, h⟩ else fun _ => false
  constructor
  · unfold Shares
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Nat.pow_mul]
  · apply Fintype.card_le_of_injective (fun x => encode (extend x))
    intro x y eq
    funext l
    have atLane := (exact_iff ..).mp exactRead (extend x) (extend y) eq l l.property
    simpa only [extend, dif_pos l.property] using atLane

theorem exact_injective {M : Menu L I} (all : ∀ l, Accessible M l)
    {encode : Shares L W → Code} (exactRead : Exact M encode) : Function.Injective encode :=
  fun x y eq => funext fun l => (exact_iff ..).mp exactRead x y eq l (all l)

/-- Concealment by the code itself is possible precisely when at least
one share lies outside every choice available to every copy. -/
theorem private_code_iff [Fintype L] [Nonempty W] (M : Menu L I) :
    (∃ Code : Type, ∃ encode : Shares L W → Code, Exact M encode ∧ Balanced encode) ↔
    ∃ l, ¬ Accessible M l := by
  constructor
  · rintro ⟨Code, encode, correct, secure⟩
    by_contra! all
    exact injective_unbalanced (exact_injective all correct) secure
  · rintro ⟨l, missing⟩
    refine ⟨_, project M, project_exact M, balance_of_free_lane ?_⟩
    exact fun _ => ⟨l, fun _ _ _ same =>
      funext fun k => same k (fun eq => missing (eq ▸ k.property))⟩

/-- One slot authorizes one lane. Repeated and unused slots are allowed.
Slots can be reassigned on every delivery. -/
def slots (L : Type) (budget : I → Nat) : Menu L I :=
  fun i => {s | ∃ name : Fin (budget i) → Option L, ∀ l ∈ s, ∃ j, name j = some l}

/-- Heterogeneous budgets add across copies, regardless of how many
messages can be sent to each. -/
theorem cover_slots [Fintype L] [Fintype I] (budget : I → Nat) :
    Cover (slots L budget) ↔ Fintype.card L ≤ ∑ i, budget i := by
  have size : Fintype.card (Σ i, Fin (budget i)) = ∑ i, budget i := by
    simp only [Fintype.card_sigma, Fintype.card_fin]
  rw [← size, ← Function.Embedding.nonempty_iff_card_le]
  constructor
  · rintro ⟨s, allowed, covers⟩
    have offers (i : I) : ∃ name : Fin (budget i) → Option L,
        ∀ l ∈ s i, ∃ j, name j = some l := by
      rcases allowed i with none | ⟨t, ⟨name, ok⟩, sub⟩
      · exact ⟨fun _ => Option.none, by simp [none]⟩
      · exact ⟨name, fun l mem => ok l (sub mem)⟩
    choose name ok using offers
    let lookup (a : Σ i, Fin (budget i)) := name a.1 a.2
    have found (l : L) : ∃ a, lookup a = some l := by
      obtain ⟨i, mem⟩ := covers l
      obtain ⟨j, hit⟩ := ok i l mem
      exact ⟨⟨i, j⟩, hit⟩
    choose addr hit using found
    exact ⟨⟨addr, fun x y eq => Option.some.inj
      ((hit x).symm.trans ((congrArg lookup eq).trans (hit y)))⟩⟩
  · rintro ⟨addr⟩
    let name (i : I) (j : Fin (budget i)) := Function.partialInv addr ⟨i, j⟩
    let s (i : I) := {l | ∃ j, name i j = some l}
    refine ⟨s, fun i => Or.inr ⟨s i, ⟨name i, fun _ h => h⟩, Set.Subset.rfl⟩, ?_⟩
    exact fun l => ⟨(addr l).1, (addr l).2, Function.partialInv_left addr.injective l⟩

/-- Arbitrarily many perfectly private observations within one plan,
even though the common code must disclose every share if exposed. -/
theorem separation [Fintype L] [Fintype W] [Nonempty W] [Fintype I]
    (budget : I → Nat) (useful : ∃ i, 0 < budget i) (short : ∑ i, budget i < Fintype.card L) :
    Private (slots L budget) W ∧
    ∀ (Code : Type) (encode : Shares L W → Code), Exact (slots L budget) encode →
      Function.Injective encode ∧ ¬ Balanced encode := by
  have all (l : L) : Accessible (slots L budget) l := by
    obtain ⟨i, pos⟩ := useful
    refine ⟨i, {l}, ⟨fun _ => some l, ?_⟩, rfl⟩
    rintro k (rfl : k = l)
    exact ⟨⟨0, pos⟩, rfl⟩
  refine ⟨(private_iff _).mpr (mt (cover_slots budget).mp (not_le.mpr short)), ?_⟩
  exact fun _ _ correct =>
    ⟨exact_injective all correct, injective_unbalanced (exact_injective all correct)⟩

/-- Any proper subcoalition is perfectly balanced. Adding the last
copy exposes all shares by a fixed schedule. Even with only one copy
the common code already needs a distinct value for each input. -/
theorem collusion (n : Nat) (W : Type) [Fintype W] [Nonempty W] :
    (∀ m < n + 2, Private (slots (Fin (n + 2)) (fun _ : Fin m => 1)) W) ∧
    (∃ ds : Fin (n + 2) → List (Fin (n + 2) × W),
      Admitted (slots _ (fun _ => 1)) (schedule ds Finset.univ.toList) ∧
      Function.Injective (fun x => (observe (schedule ds Finset.univ.toList) x).1)) ∧
    ∀ (Code : Type) (encode : Shares (Fin (n + 2)) W → Code),
      Exact (slots _ (fun _ : Fin 1 => 1)) encode → Function.Injective encode := by
  have count (m : Nat) : (∑ _ : Fin m, (1 : Nat)) = m := by
    rw [Finset.sum_const_nat (m := 1) (fun _ _ => rfl), Finset.card_univ, Fintype.card_fin,
      Nat.mul_one]
  refine ⟨?_, fixed_recovery ((cover_slots _).mpr ?_), ?_⟩
  · intro m short
    rw [private_iff, cover_slots, count, Fintype.card_fin]
    exact not_le.mpr short
  · rw [count, Fintype.card_fin]
  · intro Code encode correct
    have short : (∑ _ : Fin 1, (1 : Nat)) < Fintype.card (Fin (n + 2)) := by
      rw [count, Fintype.card_fin]
      omega
    exact ((separation _ ⟨0, Nat.zero_lt_one⟩ short).2 Code encode correct).1

end Minerva.Verification.DotMapRekey.Display.Permission

/-- info: 'Minerva.Verification.DotMapRekey.Display.Permission.exact_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.Permission.exact_iff

/-- info: 'Minerva.Verification.DotMapRekey.Display.Permission.project_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.Permission.project_exact

/-- info: 'Minerva.Verification.DotMapRekey.Display.Permission.sharp_size' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.Permission.sharp_size

/-- info: 'Minerva.Verification.DotMapRekey.Display.Permission.exact_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.Permission.exact_injective

/-- info: 'Minerva.Verification.DotMapRekey.Display.Permission.private_code_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.Permission.private_code_iff

/-- info: 'Minerva.Verification.DotMapRekey.Display.Permission.cover_slots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.Permission.cover_slots

/-- info: 'Minerva.Verification.DotMapRekey.Display.Permission.separation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.Permission.separation

/-- info: 'Minerva.Verification.DotMapRekey.Display.Permission.collusion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.Permission.collusion
