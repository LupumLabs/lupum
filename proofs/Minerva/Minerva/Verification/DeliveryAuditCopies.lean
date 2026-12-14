import Minerva.Verification.DeliveryAuditCost
import Minerva.Verification.DeliveryAuditReports

/-! Two live dots at a fixed cut. Each Boolean projection can inspect
a different bit at each dot, but reports only one whole-frame verdict. -/

open Aeneas Aeneas.Std

noncomputable section

namespace Minerva.Verification.DeliveryAudit.Copies

open DotFunCausalMerge CapturedDelivery DeliveryProjection EffectTransport

local instance : LinearOrder Dot := dotOrder

private def first : Dot := ⟨1#u32, ⟨1#u64, by decide⟩⟩
private def second : Dot := ⟨1#u32, ⟨2#u64, by decide⟩⟩
private theorem before : first < second := by decide

abbrev Payload := Std.U8 × Std.U8

def row (x : Payload) : Frame Std.U8 :=
  (⟨⟨[(first, x.1), (second, x.2)]⟩⟩, ⟨⟨[(1#u32, ⟨2#u64, ⟨[]⟩⟩)]⟩⟩)

private theorem valid (x : Payload) : Valid (row x) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [DotFunCausalMerge.Canonical, DotFunCausalMergeEntries.Ordered, row, before]
  · simp [row, Station.WholeCanonical, Station.RowsOrdered, Station.Canonical, Station.Ordered]
    exact ⟨1, (Station.counter_mem_denote 1#u64 _ (by decide)).mpr (Or.inl (by decide))⟩
  · intro d live
    by_cases l : d = first
    · subst d; rfl
    by_cases r : d = second
    · subst d; rfl
    simp [row, DotFunCausalMergeEntries.read, l, r] at live

private theorem bytes_equal (x y : Payload) :
    SameResult bytes (row x) (row y) ↔ x = y := by
  rw [bytes_iff (valid x) (valid y)]
  constructor
  · intro same
    exact Prod.ext (same first _ _ rfl rfl) (same second _ _ rfl rfl)
  · rintro rfl _ _ _ l r
    exact Option.some.inj (l.symm.trans r)

private theorem flags_equal (x y : Payload) (f : Flag) :
    SameResult flags (project f (row x)) (project f (row y)) ↔
      (f first x.1, f second x.2) = (f first y.1, f second y.2) := by
  rw [flags_iff f (valid x) (valid y)]
  constructor
  · intro same
    exact Prod.ext (same first _ _ rfl rfl) (same second _ _ rfl rfl)
  · intro equal d v w l r
    by_cases a : d = first
    · subst d
      exact (Option.some.inj (show some x.1 = some v from l)) ▸
        (Option.some.inj (show some y.1 = some w from r)) ▸ congrArg Prod.fst equal
    by_cases b : d = second
    · subst d
      exact (Option.some.inj (show some x.2 = some v from l)) ▸
        (Option.some.inj (show some y.2 = some w from r)) ▸ congrArg Prod.snd equal
    simp [lookup, row, DotFunCausalMergeEntries.read, a, b] at l

variable {α : Type} {n : Nat}

def pairs (source : α → Payload) : Admission :=
  fun a b => ∃ x y, a = row (source x) ∧ b = row (source y)

def word (p : Fin n → Flag) (x : Payload) (i : Fin n) :=
  (p i first x.1, p i second x.2)

/-- Compare distance in pairs of bits. Two changes at one index still
produce only one failed check. -/
theorem pairs_iff [Nonempty α] (source : α → Payload) (inj : Function.Injective source)
    (p : Fin n → Flag) (miss alarm : Nat) :
    (∃ accept, CorrectOn (pairs source) p miss alarm accept) ↔
      ∀ x y, x ≠ y → miss + alarm < hammingDist (word p (source x)) (word p (source y)) := by
  obtain ⟨z⟩ := ‹Nonempty α›
  have count (x y : Payload) : (failures p (row x) (row y)).card =
      hammingDist (word p x) (word p y) := by
    unfold hammingDist failures
    congr 1
    ext i
    simp only [Finset.mem_filter, flags_equal, ne_eq, word]
  rw [restricted_iff _ _ _ _ ⟨_, _, valid (source z), valid (source z),
    ⟨z, z, rfl, rfl⟩, (bytes_equal ..).mpr rfl⟩]
  constructor
  · intro many x y ne
    rw [← count]
    exact many _ _ (valid _) (valid _) ⟨x, y, rfl, rfl⟩ fun same =>
      ne (inj ((bytes_equal ..).mp same))
  · rintro far _ _ _ _ ⟨x, y, rfl, rfl⟩ conflict
    rw [count]
    exact far x y fun same => conflict ((bytes_equal ..).mpr (congrArg source same))

def copied (x : Fin 256) : Payload := (byteEquiv x, byteEquiv x)

private theorem copies_inj : Function.Injective copied :=
  fun _ _ same => byteEquiv.injective (congrArg Prod.fst same)

def halves (i : Fin 4) : Flag := fun d v =>
  v.val.testBit (if d = first then i.val else i.val + 4)

/-- Four exact checks suffice to cover all 256 copies. -/
theorem four_suffice : ∃ accept, CorrectOn (pairs copied) halves 0 0 accept := by
  apply (pairs_iff _ copies_inj ..).mpr
  intro x y ne
  apply hammingDist_pos.mpr
  intro same
  apply ne
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases low : i < 4
  · simpa [word, halves, copied, byteEquiv] using congrArg Prod.fst (congrFun same ⟨i, low⟩)
  by_cases high : i < 8
  · have bit := congrArg Prod.snd (congrFun same ⟨i - 4, by omega⟩)
    simpa [word, halves, copied, byteEquiv, ne_of_gt before, Nat.sub_add_cancel (by omega : 4 ≤ i)]
      using bit
  have bound := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 8 ≤ i by omega)
  rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le x.isLt bound),
    Nat.testBit_eq_false_of_lt (lt_of_lt_of_le y.isLt bound)]

private theorem capacity [Fintype α] [Nonempty α] {source : α → Payload}
    (inj : Function.Injective source) (p : Fin n → Flag)
    (ok : ∃ accept, CorrectOn (pairs source) p 0 0 accept) : Fintype.card α ≤ 4 ^ n := by
  have distinct : Function.Injective (word p ∘ source) := by
    intro x y same
    by_contra ne
    exact hammingDist_pos.mp ((pairs_iff _ inj ..).mp ok x y ne) same
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ distinct

theorem four_necessary (p : Fin n → Flag) (ok : ∃ accept, CorrectOn (pairs copied) p 0 0 accept) :
    4 ≤ n := by
  have size := capacity copies_inj p ok
  rw [Fintype.card_fin] at size
  by_contra! small
  have upper := Nat.pow_le_pow_right (by decide : 0 < 4) (show n ≤ 3 by omega)
  omega

def extended (extra : Payload) : Option (Fin 256) → Payload
  | none => extra
  | some x => copied x

/-- Admitting even one mismatched row against the same population
invalidates every four-check solution, regardless of decoder. -/
theorem one_exception (extra : Payload) (ne : extra.1 ≠ extra.2) (p : Fin 4 → Flag) :
    ¬ ∃ accept, CorrectOn (pairs (extended extra)) p 0 0 accept := by
  have inj : Function.Injective (extended extra) := by
    rintro (_ | x) (_ | y) same
    · rfl
    · exact (ne ((congrArg Prod.fst same).trans (congrArg Prod.snd same).symm)).elim
    · exact (ne ((congrArg Prod.fst same).symm.trans (congrArg Prod.snd same))).elim
    · exact congrArg some (copies_inj same)
  intro ok
  have size := capacity inj p ok
  simp at size

end Minerva.Verification.DeliveryAudit.Copies

/-- info: 'Minerva.Verification.DeliveryAudit.Copies.pairs_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DeliveryAudit.Copies.pairs_iff

/-- info: 'Minerva.Verification.DeliveryAudit.Copies.four_suffice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DeliveryAudit.Copies.four_suffice

/-- info: 'Minerva.Verification.DeliveryAudit.Copies.four_necessary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DeliveryAudit.Copies.four_necessary

/-- info: 'Minerva.Verification.DeliveryAudit.Copies.one_exception' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DeliveryAudit.Copies.one_exception
