import Issy.Bisimulation.Quotient

namespace Issy.Bisimulation.Quotient

open MinervaOrder.Spine

variable {A X Y : Type*}

/-- The pair in every record belongs to the declared state ranges. -/
def PairsInBounds (G : SpoilerGraph Nat Nat A) (ls rs : Nat) : Prop :=
  ∀ i (hi : i < G.records.length), G.records[i].left < ls ∧ G.records[i].right < rs

private theorem eq_of_keys {T : LTS X A} {U : LTS Y A} {G : SpoilerGraph X Y A}
    (h : Exact T U G) {i j : Nat} (hi : i < G.records.length) (hj : j < G.records.length)
    (eq : (G.records[i].left, G.records[i].right) = (G.records[j].left, G.records[j].right)) :
    i = j := by
  exact (h.keys.getElem_inj_iff (hi := by simpa using hi) (hj := by simpa using hj)).1
    (by simpa only [List.getElem_map] using eq)

variable {T : LTS Nat A} {U : LTS Nat A} {G : SpoilerGraph Nat Nat A} {ls rs : Nat}

/-- Unique pair keys bound the number of records by the product of the state counts. -/
theorem Exact.records_length_le (h : Exact T U G) (bounds : PairsInBounds G ls rs) :
    G.records.length ≤ ls * rs := by
  let pair (i : Fin G.records.length) : Fin ls × Fin rs :=
    (⟨G.records[i.val].left, (bounds i.val i.isLt).1⟩,
      ⟨G.records[i.val].right, (bounds i.val i.isLt).2⟩)
  have injective : Function.Injective pair := by
    intro i j eq
    apply Fin.ext
    apply eq_of_keys h i.isLt j.isLt
    exact congrArg (fun p : Fin ls × Fin rs => (p.1.val, p.2.val)) eq
  simpa using Fintype.card_le_of_injective pair injective

/-- On a fixed challenge, the reply state determines the cited pair. Therefore each
record has at most as many citations as there are states on the defending side. -/
theorem Exact.replies_length_le (h : Exact T U G) (bounds : PairsInBounds G ls rs)
    (i : Nat) (hi : i < G.records.length) :
    G.records[i].replies.length ≤
      (match G.records[i].challenge with | .left _ _ => rs | .right _ _ => ls) := by
  let cited (k : Fin G.records[i].replies.length) : Fin G.records.length :=
    ⟨G.records[i].replies[k.val], (h.legal i hi _ (List.getElem_mem k.isLt)).choose⟩
  have responds (k : Fin G.records[i].replies.length) :
      Responds T U G.records[i].left G.records[i].right G.records[i].challenge
        G.records[(cited k).val].left G.records[(cited k).val].right :=
    (h.legal i hi _ (List.getElem_mem k.isLt)).choose_spec
  have cited_injective : Function.Injective cited := by
    intro k l eq
    exact (h.replies i hi).injective_get (congrArg Fin.val eq)
  let count := match G.records[i].challenge with | .left _ _ => rs | .right _ _ => ls
  let defender (k : Fin G.records[i].replies.length) : Nat :=
    match G.records[i].challenge with
    | .left _ _ => G.records[(cited k).val].right
    | .right _ _ => G.records[(cited k).val].left
  let state (k : Fin G.records[i].replies.length) : Fin count :=
    ⟨defender k, by
      unfold defender count
      split
      · exact (bounds _ (cited k).isLt).2
      · exact (bounds _ (cited k).isLt).1⟩
  have state_injective : Function.Injective state := by
    intro k l eq
    apply cited_injective
    apply Fin.ext
    apply eq_of_keys h (cited k).isLt (cited l).isLt
    have heq : defender k = defender l := congrArg Fin.val eq
    have hk := responds k
    have hl := responds l
    cases hc : G.records[i].challenge with
    | left a target =>
      simp only [hc, Responds] at hk hl
      exact Prod.ext (hk.1.trans hl.1.symm) (by simpa only [defender, hc] using heq)
    | right a target =>
      simp only [hc, Responds] at hk hl
      exact Prod.ext (by simpa only [defender, hc] using heq) (hk.1.trans hl.1.symm)
  simpa [count] using Fintype.card_le_of_injective state state_injective

/-- The flat reply storage is bounded by the number of rows times the larger state count. -/
theorem Exact.flatMap_replies_length_le (h : Exact T U G) (bounds : PairsInBounds G ls rs) :
    (G.records.flatMap Record.replies).length ≤ G.records.length * max ls rs := by
  rw [List.length_flatMap, Nat.mul_comm G.records.length]
  apply SpoilerGraph.sum_replies_le
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
  apply Nat.le_trans (h.replies_length_le bounds i hi)
  split
  · exact Nat.le_max_right ls rs
  · exact Nat.le_max_left ls rs

private theorem foldl_max_le {values : List Nat} {start bound : Nat} (hstart : start ≤ bound)
    (hval : ∀ value ∈ values, value ≤ bound) : values.foldl max start ≤ bound := by
  induction values generalizing start with
  | nil => exact hstart
  | cons v vs ih =>
    exact ih (max_le hstart (hval v (.head _))) (fun w hw => hval w (.tail _ hw))

/-- The height of a record is at most the number of records through its position. -/
theorem Exact.depth_le_index_succ {T : LTS X A} {U : LTS Y A} {G : SpoilerGraph X Y A}
    (h : Exact T U G) (i : Nat) (hi : i < G.records.length) : G.records[i].depth ≤ i + 1 := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    have hmax :
        (G.records[i].replies.map (fun j => ((G.records[j]?).map Record.depth).getD 0)).foldl max 0
          ≤ i := by
      apply foldl_max_le (Nat.zero_le i)
      intro d hd
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hd
      obtain ⟨hbound, hearlier, _⟩ := (h.valid.1 i hi).2.1 j hj
      simpa only [List.getElem?_eq_getElem hbound, Option.map_some, Option.getD_some] using
        Nat.le_trans (ih j hearlier hbound) (Nat.succ_le_of_lt hearlier)
    rw [h.depth i hi, Nat.add_comm 1]
    exact Nat.add_le_add_right hmax 1

end Issy.Bisimulation.Quotient

/-- info: 'Issy.Bisimulation.Quotient.Exact.records_length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Quotient.Exact.records_length_le

/-- info: 'Issy.Bisimulation.Quotient.Exact.replies_length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Quotient.Exact.replies_length_le

/-- info: 'Issy.Bisimulation.Quotient.Exact.flatMap_replies_length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Quotient.Exact.flatMap_replies_length_le

/-- info: 'Issy.Bisimulation.Quotient.Exact.depth_le_index_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Quotient.Exact.depth_le_index_succ
