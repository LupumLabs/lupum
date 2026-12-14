import MinervaOrder.FiniteRelation
import Mathlib.Data.Finset.Card

/-! List realizations preserve finite relations while retaining representation costs. -/

namespace MinervaOrder.FiniteRelation.Lists

variable {A B D : Type}

def Covers (r : Table A B) (a : A) (values : List B) : Prop :=
  ∀ b, b ∈ values ↔ r a b = true

theorem covers_iff [Fintype B] [DecidableEq B] (r : Table A B) (a : A) (values : List B) :
    Covers r a values ↔ values.toFinset = row r a := by
  simp only [Covers, Finset.ext_iff, List.mem_toFinset, mem_row]

theorem covers_comp [Fintype B] {r : Table A B} {s : Table B D} {a : A}
    {values : List B} (tails : B → List D) (first : Covers r a values)
    (second : ∀ b ∈ values, Covers s b (tails b)) :
    Covers (comp r s) a (values.flatMap tails) := by
  intro d
  rw [List.mem_flatMap, comp_true]
  constructor
  · rintro ⟨b, hb, hd⟩
    exact ⟨b, (first b).mp hb, (second b hb d).mp hd⟩
  · rintro ⟨b, hb, hd⟩
    have member := (first b).mpr hb
    exact ⟨b, member, (second b member d).mpr hd⟩

theorem covers_choice {r s : Table A B} {a : A} {left right : List B}
    (hl : Covers r a left) (hr : Covers s a right) :
    Covers (choice r s) a (left ++ right) := by
  intro b
  simp only [List.mem_append, hl b, hr b, choice, Bool.or_eq_true]

theorem covers_duplicate {r : Table A B} {a : A} {values : List B}
    (covered : Covers r a values) : Covers r a (values ++ values) := by
  simpa only [choice_self] using covers_choice covered covered

theorem card_le_length [Fintype B] [DecidableEq B] {r : Table A B} {a : A}
    {values : List B} (covered : Covers r a values) : (row r a).card ≤ values.length := by
  rw [← (covers_iff r a values).mp covered]
  exact List.toFinset_card_le (l := values)

theorem card_eq_length [Fintype B] [DecidableEq B] {r : Table A B} {a : A}
    {values : List B} (covered : Covers r a values) (unique : values.Nodup) :
    (row r a).card = values.length := by
  rw [← (covers_iff r a values).mp covered]
  exact List.toFinset_card_of_nodup unique

def retain {P : A → Type} (values : List A) (tails : ∀ a, List (P a)) : List (Sigma P) :=
  values.flatMap fun a => (tails a).map (Sigma.mk a)

theorem mem_retain {P : A → Type} (values : List A) (tails : ∀ a, List (P a))
    (a : A) (p : P a) : ⟨a, p⟩ ∈ retain values tails ↔ a ∈ values ∧ p ∈ tails a := by
  simp only [retain, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨b, hb, q, hq, same⟩
    cases same
    exact ⟨hb, hq⟩
  · rintro ⟨ha, hp⟩
    exact ⟨a, ha, p, hp, rfl⟩

end MinervaOrder.FiniteRelation.Lists

/-- info: 'MinervaOrder.FiniteRelation.Lists.Covers' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FiniteRelation.Lists.Covers

/-- info: 'MinervaOrder.FiniteRelation.Lists.covers_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteRelation.Lists.covers_iff

/-- info: 'MinervaOrder.FiniteRelation.Lists.covers_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteRelation.Lists.covers_comp

/-- info: 'MinervaOrder.FiniteRelation.Lists.covers_choice' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteRelation.Lists.covers_choice

/-- info: 'MinervaOrder.FiniteRelation.Lists.covers_duplicate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteRelation.Lists.covers_duplicate

/-- info: 'MinervaOrder.FiniteRelation.Lists.card_le_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteRelation.Lists.card_le_length

/-- info: 'MinervaOrder.FiniteRelation.Lists.card_eq_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteRelation.Lists.card_eq_length

/-- info: 'MinervaOrder.FiniteRelation.Lists.retain' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FiniteRelation.Lists.retain

/-- info: 'MinervaOrder.FiniteRelation.Lists.mem_retain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FiniteRelation.Lists.mem_retain
