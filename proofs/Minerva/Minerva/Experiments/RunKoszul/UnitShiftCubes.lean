import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Signed deletion cubes for the unit shift in six states

Keep a violating support inside a five-axis face. The signed coefficient
of the full cube is obtained by taking differences of the coefficients on
such faces, so a finite check gives an arbitrary-dimensional restriction.
-/

namespace Minerva.Experiments.RunKoszul.UnitShiftCubes

open scoped BigOperators

private def states (base : ZMod 6) : List (ZMod 6) → List (ZMod 6)
  | [] => [base]
  | w :: rest => states base rest ++ states (base - w) rest

private def signed (R : Type*) [Ring R] (base : ZMod 6) : List (ZMod 6) → R
  | [] => if base = 0 then 1 else 0
  | w :: rest => signed R base rest - signed R (base - w) rest

private theorem base_mem_states (base : ZMod 6) (axes : List (ZMod 6)) : base ∈ states base axes := by
  induction axes with
  | nil => simp [states]
  | cons w rest ih => exact List.mem_append_left _ ih

private theorem mem_states_append {state base : ZMod 6} {initial : List (ZMod 6)}
    (extra : List (ZMod 6)) (member : state ∈ states base initial) :
    state ∈ states base (initial ++ extra) := by
  induction initial generalizing base with
  | nil =>
    simp only [states, List.mem_singleton] at member
    simpa [member] using base_mem_states base extra
  | cons w rest ih =>
    simp only [List.cons_append, states, List.mem_append] at member ⊢
    exact member.imp ih ih

private def residues : List (ZMod 6) := [0, 1, 2, 3, 4, 5]

private theorem mem_residues (w : ZMod 6) : w ∈ residues := by
  fin_cases w <;> decide

-- A prefix already reaching one discharges every extension of that prefix.
private def checkFaces (R : Type*) [Ring R] [DecidableEq R] (base : ZMod 6) :
    Nat → List (ZMod 6) → Bool
  | 0, initial => if 1 ∈ states base initial then true else decide (signed R base initial = 0)
  | n + 1, initial =>
    if 1 ∈ states base initial then true
    else residues.all fun w => checkFaces R base n (initial ++ [w])

private theorem checkFaces_sound (R : Type*) [Ring R] [DecidableEq R] (base : ZMod 6)
    (initial extra : List (ZMod 6)) (checked : checkFaces R base extra.length initial = true)
    (avoids : 1 ∉ states base (initial ++ extra)) : signed R base (initial ++ extra) = 0 := by
  induction extra generalizing initial with
  | nil =>
    have prior : 1 ∉ states base initial := by simpa using avoids
    simpa [checkFaces, prior] using checked
  | cons w rest ih =>
    have prior : 1 ∉ states base initial := fun bad => avoids (mem_states_append (w :: rest) bad)
    have branches : (residues.all fun v => checkFaces R base rest.length (initial ++ [v])) = true := by
      simpa only [List.length_cons, checkFaces, if_neg prior] using checked
    have onBranch := List.all_eq_true.mp branches w (mem_residues w)
    simpa only [List.append_assoc, List.singleton_append] using
      ih (initial ++ [w]) onBranch (by simpa only [List.append_assoc, List.singleton_append] using avoids)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem five_axes_mod_two (r a : ZMod 6) (bad : a ≠ 2 ∧ a ≠ 4) :
    ∀ b c d e : ZMod 6, 1 ∉ states r [a, b, c, d, e] →
      signed (ZMod 2) r [a, b, c, d, e] = 0 := by
  obtain ⟨notTwo, notFour⟩ := bad
  have checked : checkFaces (ZMod 2) r 4 [a] = true := by
    fin_cases a <;> first | contradiction | (fin_cases r <;> decide +kernel)
  intro b c d e avoids
  exact checkFaces_sound (ZMod 2) r [a] [b, c, d, e] checked avoids

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem five_axes_mod_three (r a b : ZMod 6) (badA : a ≠ 3) (badB : b ≠ 3) :
    ∀ c d e : ZMod 6, 1 ∉ states r [a, b, c, d, e] →
      signed (ZMod 3) r [a, b, c, d, e] = 0 := by
  have checked : checkFaces (ZMod 3) r 3 [a, b] = true := by
    fin_cases a <;> try contradiction
    all_goals fin_cases b <;> try contradiction
    all_goals fin_cases r <;> decide +kernel
  intro c d e avoids
  exact checkFaces_sound (ZMod 3) r [a, b] [c, d, e] checked avoids

variable {Name : Type*} [DecidableEq Name]

private def Avoids (base : ZMod 6) (weight : Name → ZMod 6) (axes : Finset Name) : Prop :=
  ∀ S ⊆ axes, base - (∑ x ∈ S, weight x) ≠ 1

private def coefficient (R : Type*) [Ring R] (base : ZMod 6) (weight : Name → ZMod 6)
    (axes : Finset Name) : R :=
  ∑ S ∈ axes.powerset, (-1 : R) ^ S.card * (if base - (∑ x ∈ S, weight x) = 0 then 1 else 0)

private theorem state_insert (base : ZMod 6) (weight : Name → ZMod 6)
    {a : Name} {S : Finset Name} (fresh : a ∉ S) :
    base - (∑ x ∈ insert a S, weight x) = base - weight a - (∑ x ∈ S, weight x) := by
  rw [Finset.sum_insert fresh, sub_sub]

private theorem avoids_insert (base : ZMod 6) (weight : Name → ZMod 6)
    {a : Name} {axes : Finset Name} (fresh : a ∉ axes) :
    Avoids base weight (insert a axes) ↔ Avoids base weight axes ∧ Avoids (base - weight a) weight axes := by
  constructor
  · intro avoids
    refine ⟨fun S sub => avoids S (sub.trans (Finset.subset_insert _ _)), fun S sub => ?_⟩
    rw [← state_insert base weight (fun member => fresh (sub member))]
    exact avoids (insert a S) (Finset.insert_subset_insert a sub)
  · rintro ⟨left, right⟩ S sub
    have vertex := Finset.mem_powerset.mpr sub
    rw [Finset.powerset_insert, Finset.mem_union] at vertex
    rcases vertex with member | member
    · exact left S (Finset.mem_powerset.mp member)
    · obtain ⟨T, inside, rfl⟩ := Finset.mem_image.mp member
      have sub := Finset.mem_powerset.mp inside
      rw [state_insert base weight (fun member => fresh (sub member))]
      exact right T sub

private theorem coefficient_insert (R : Type*) [Ring R] (base : ZMod 6) (weight : Name → ZMod 6)
    {a : Name} {axes : Finset Name} (fresh : a ∉ axes) :
    coefficient R base weight (insert a axes) =
      coefficient R base weight axes - coefficient R (base - weight a) weight axes := by
  rw [coefficient, Finset.sum_powerset_insert fresh, coefficient, coefficient, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro S member
  have freshS : a ∉ S := fun memberS => fresh ((Finset.mem_powerset.mp member) memberS)
  simp [Finset.card_insert_of_notMem freshS, state_insert base weight freshS, pow_succ]
  split <;> simp_all

private theorem list_agrees (R : Type*) [Ring R] (weight : Name → ZMod 6)
    {axes : List Name} (distinct : axes.Nodup) (base : ZMod 6) :
    (Avoids base weight axes.toFinset ↔ 1 ∉ states base (axes.map weight)) ∧
      coefficient R base weight axes.toFinset = signed R base (axes.map weight) := by
  induction axes generalizing base with
  | nil => simp [Avoids, coefficient, states, signed, ne_comm]
  | cons a rest ih =>
    obtain ⟨fresh, restDistinct⟩ := List.nodup_cons.mp distinct
    have freshSet : a ∉ rest.toFinset := fun member => fresh (List.mem_toFinset.mp member)
    have ordinary := ih restDistinct base
    have shifted := ih restDistinct (base - weight a)
    simp only [List.toFinset_cons, List.map_cons, avoids_insert base weight freshSet,
      coefficient_insert R base weight freshSet, states, signed, List.mem_append, not_or,
      ordinary.1, shifted.1, ordinary.2, shifted.2, and_self, iff_self]

private theorem coefficient_mod_two_on_five (base : ZMod 6) (weight : Name → ZMod 6)
    {face : Finset Name} (count : face.card = 5) {a : Name} (member : a ∈ face)
    (bad : weight a ≠ 2 ∧ weight a ≠ 4) (avoids : Avoids base weight face) :
    coefficient (ZMod 2) base weight face = 0 := by
  have length : (face.erase a).toList.length = 4 := by
    rw [Finset.length_toList, Finset.card_erase_of_mem member, count]
  obtain ⟨b, c, d, e, order⟩ := List.length_eq_four.mp length
  let ordered := a :: (face.erase a).toList
  have distinct : ordered.Nodup := by simp [ordered, Finset.nodup_toList]
  have names : ordered.toFinset = face := by simp [ordered, Finset.insert_erase member]
  obtain ⟨valid, equals⟩ := list_agrees (ZMod 2) weight distinct base
  rw [names] at valid equals
  rw [equals]
  simpa [ordered, order] using
    five_axes_mod_two base (weight a) bad (weight b) (weight c) (weight d) (weight e)
      (by simpa [ordered, order] using valid.mp avoids)

private theorem coefficient_mod_three_on_five (base : ZMod 6) (weight : Name → ZMod 6)
    {face : Finset Name} (count : face.card = 5) {a b : Name} (memberA : a ∈ face)
    (memberB : b ∈ face) (different : a ≠ b) (badA : weight a ≠ 3) (badB : weight b ≠ 3)
    (avoids : Avoids base weight face) : coefficient (ZMod 3) base weight face = 0 := by
  have memberBAfterA := Finset.mem_erase.mpr ⟨different.symm, memberB⟩
  have length : ((face.erase a).erase b).toList.length = 3 := by
    rw [Finset.length_toList, Finset.card_erase_of_mem memberBAfterA,
      Finset.card_erase_of_mem memberA, count]
  obtain ⟨c, d, e, order⟩ := List.length_eq_three.mp length
  let ordered := a :: b :: ((face.erase a).erase b).toList
  have distinct : ordered.Nodup := by simp [ordered, different, Finset.nodup_toList]
  have names : ordered.toFinset = face := by
    simp [ordered, Finset.insert_erase memberBAfterA, Finset.insert_erase memberA]
  obtain ⟨valid, equals⟩ := list_agrees (ZMod 3) weight distinct base
  rw [names] at valid equals
  rw [equals]
  simpa [ordered, order] using
    five_axes_mod_three base (weight a) (weight b) badA badB (weight c) (weight d) (weight e)
      (by simpa [ordered, order] using valid.mp avoids)

-- Adjoin every axis outside the chosen face. At each step the coefficient
-- is the difference of two smaller-face coefficients with shifted bases.
private theorem coefficient_eq_zero_of_face (R : Type*) [Ring R] (weight : Name → ZMod 6)
    {face axes : Finset Name} (inside : face ⊆ axes)
    (zero : ∀ base, Avoids base weight face → coefficient R base weight face = 0)
    (base : ZMod 6) (avoids : Avoids base weight axes) : coefficient R base weight axes = 0 := by
  induction axes using Finset.strongInductionOn generalizing base with
  | _ axes ih =>
    by_cases reverse : axes ⊆ face
    · obtain rfl := Finset.Subset.antisymm inside reverse
      exact zero base avoids
    · obtain ⟨a, member⟩ := Finset.sdiff_nonempty.mpr reverse
      obtain ⟨inAxes, outFace⟩ := Finset.mem_sdiff.mp member
      have smaller : axes.erase a ⊂ axes := Finset.erase_ssubset inAxes
      have stillInside : face ⊆ axes.erase a := fun x hx =>
        Finset.mem_erase.mpr ⟨fun eq => outFace (eq ▸ hx), inside hx⟩
      have restore := Finset.insert_erase inAxes
      have inserted : Avoids base weight (insert a (axes.erase a)) := by rwa [restore]
      have sides := (avoids_insert base weight (Finset.notMem_erase a axes)).mp inserted
      rw [← restore, coefficient_insert R base weight (Finset.notMem_erase a axes),
        ih _ smaller stillInside base sides.1, ih _ smaller stillInside (base - weight a) sides.2,
        sub_self]

/-- Over characteristic two, a coefficient on more than four axes
vanishes as soon as one axis has weight outside the nonzero even residues. -/
theorem sum_signed_zeroIndicator_sub_eq_zero_mod_two (base : ZMod 6) (weight : Name → ZMod 6)
    {axes : Finset Name} (large : 4 < axes.card)
    (avoids : ∀ S ⊆ axes, base - (∑ x ∈ S, weight x) ≠ 1)
    (bad : ∃ a ∈ axes, weight a ≠ 2 ∧ weight a ≠ 4) :
    (∑ S ∈ axes.powerset, (-1 : ZMod 2) ^ S.card *
      (if base - (∑ x ∈ S, weight x) = 0 then 1 else 0)) = 0 := by
  obtain ⟨a, member, outside⟩ := bad
  obtain ⟨face, includes, inside, count⟩ :=
    Finset.exists_subsuperset_card_eq (Finset.singleton_subset_iff.mpr member) (n := 5) (by simp) large
  exact coefficient_eq_zero_of_face (ZMod 2) weight inside
    (fun r => coefficient_mod_two_on_five r weight count (includes (Finset.mem_singleton_self a)) outside)
    base avoids

/-- Over characteristic three, a coefficient on more than four axes
vanishes as soon as two different axes have weight other than three. -/
theorem sum_signed_zeroIndicator_sub_eq_zero_mod_three (base : ZMod 6) (weight : Name → ZMod 6)
    {axes : Finset Name} (large : 4 < axes.card)
    (avoids : ∀ S ⊆ axes, base - (∑ x ∈ S, weight x) ≠ 1)
    (bad : 1 < (axes.filter fun x => weight x ≠ 3).card) :
    (∑ S ∈ axes.powerset, (-1 : ZMod 3) ^ S.card *
      (if base - (∑ x ∈ S, weight x) = 0 then 1 else 0)) = 0 := by
  obtain ⟨a, aMem, b, bMem, different⟩ := Finset.one_lt_card.mp bad
  obtain ⟨aAxis, aBad⟩ := Finset.mem_filter.mp aMem
  obtain ⟨bAxis, bBad⟩ := Finset.mem_filter.mp bMem
  have pairInside : ({a, b} : Finset Name) ⊆ axes := Finset.insert_subset_iff.mpr
    ⟨aAxis, Finset.singleton_subset_iff.mpr bAxis⟩
  obtain ⟨face, includes, inside, count⟩ :=
    Finset.exists_subsuperset_card_eq pairInside (n := 5) (by simp [different]) large
  exact coefficient_eq_zero_of_face (ZMod 3) weight inside
    (fun r => coefficient_mod_three_on_five r weight count (includes (by simp)) (includes (by simp))
      different aBad bBad) base avoids

private theorem state_sdiff (source : ZMod 6) (weight : Name → ZMod 6) {S names : Finset Name}
    (inside : S ⊆ names) :
    source + (∑ x ∈ names \ S, weight x) =
      source + (∑ x ∈ names, weight x) - (∑ x ∈ S, weight x) := by
  rw [← Finset.sum_sdiff inside, ← add_assoc, add_sub_cancel_right]

/-- The characteristic-two statement for weights remaining after deletion. -/
theorem sum_signed_zeroIndicator_sdiff_eq_zero_mod_two (source : ZMod 6) (weight : Name → ZMod 6)
    {names axes : Finset Name} (axes_in : axes ⊆ names) (large : 4 < axes.card)
    (avoids : ∀ S ⊆ axes, source + (∑ x ∈ names \ S, weight x) ≠ 1)
    (bad : ∃ a ∈ axes, weight a ≠ 2 ∧ weight a ≠ 4) :
    (∑ S ∈ axes.powerset, (-1 : ZMod 2) ^ S.card *
      (if source + (∑ x ∈ names \ S, weight x) = 0 then 1 else 0)) = 0 := by
  let base := source + (∑ x ∈ names, weight x)
  calc
    _ = coefficient (ZMod 2) base weight axes := by
      apply Finset.sum_congr rfl
      intro S member
      rw [state_sdiff source weight ((Finset.mem_powerset.mp member).trans axes_in)]
    _ = 0 := sum_signed_zeroIndicator_sub_eq_zero_mod_two base weight large
      (fun S sub => state_sdiff source weight (sub.trans axes_in) ▸ avoids S sub) bad

/-- The characteristic-three statement for weights remaining after deletion. -/
theorem sum_signed_zeroIndicator_sdiff_eq_zero_mod_three (source : ZMod 6) (weight : Name → ZMod 6)
    {names axes : Finset Name} (axes_in : axes ⊆ names) (large : 4 < axes.card)
    (avoids : ∀ S ⊆ axes, source + (∑ x ∈ names \ S, weight x) ≠ 1)
    (bad : 1 < (axes.filter fun x => weight x ≠ 3).card) :
    (∑ S ∈ axes.powerset, (-1 : ZMod 3) ^ S.card *
      (if source + (∑ x ∈ names \ S, weight x) = 0 then 1 else 0)) = 0 := by
  let base := source + (∑ x ∈ names, weight x)
  calc
    _ = coefficient (ZMod 3) base weight axes := by
      apply Finset.sum_congr rfl
      intro S member
      rw [state_sdiff source weight ((Finset.mem_powerset.mp member).trans axes_in)]
    _ = 0 := sum_signed_zeroIndicator_sub_eq_zero_mod_three base weight large
      (fun S sub => state_sdiff source weight (sub.trans axes_in) ▸ avoids S sub) bad

private theorem repeated_axes_agree (R : Type*) [Ring R] (base w : ZMod 6) (n : Nat) :
    (Avoids base (fun _ => w) (Finset.univ : Finset (Fin n)) ↔
      1 ∉ states base (List.replicate n w)) ∧
    coefficient R base (fun _ => w) (Finset.univ : Finset (Fin n)) =
      signed R base (List.replicate n w) := by
  simpa [List.map_const', Finset.length_toList] using
    list_agrees R (fun _ => w) (Finset.univ : Finset (Fin n)).nodup_toList base

/-- Eight distinct axes of weight two avoid state one but have odd zero parity. -/
theorem eight_weight_two_axes_obstruction :
    (∀ S ⊆ (Finset.univ : Finset (Fin 8)), (0 : ZMod 6) - (∑ _x ∈ S, 2) ≠ 1) ∧
    (∑ S ∈ (Finset.univ : Finset (Fin 8)).powerset, (-1 : ZMod 2) ^ S.card *
      (if (0 : ZMod 6) - (∑ _x ∈ S, 2) = 0 then 1 else 0)) = 1 := by
  obtain ⟨avoids, equals⟩ := repeated_axes_agree (ZMod 2) 0 2 8
  exact ⟨avoids.mpr (by decide +kernel), equals.trans (by decide +kernel)⟩

/-- Five distinct axes of weight three avoid state one but have a nonzero
coefficient in characteristic three. -/
theorem five_weight_three_axes_obstruction :
    (∀ S ⊆ (Finset.univ : Finset (Fin 5)), (0 : ZMod 6) - (∑ _x ∈ S, 3) ≠ 1) ∧
    (∑ S ∈ (Finset.univ : Finset (Fin 5)).powerset, (-1 : ZMod 3) ^ S.card *
      (if (0 : ZMod 6) - (∑ _x ∈ S, 3) = 0 then 1 else 0)) = 1 := by
  obtain ⟨avoids, equals⟩ := repeated_axes_agree (ZMod 3) 0 3 5
  exact ⟨avoids.mpr (by decide +kernel), equals.trans (by decide +kernel)⟩

/--
info: 'Minerva.Experiments.RunKoszul.UnitShiftCubes.sum_signed_zeroIndicator_sub_eq_zero_mod_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_signed_zeroIndicator_sub_eq_zero_mod_two

/--
info: 'Minerva.Experiments.RunKoszul.UnitShiftCubes.sum_signed_zeroIndicator_sub_eq_zero_mod_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_signed_zeroIndicator_sub_eq_zero_mod_three

/--
info: 'Minerva.Experiments.RunKoszul.UnitShiftCubes.sum_signed_zeroIndicator_sdiff_eq_zero_mod_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_signed_zeroIndicator_sdiff_eq_zero_mod_two

/--
info: 'Minerva.Experiments.RunKoszul.UnitShiftCubes.sum_signed_zeroIndicator_sdiff_eq_zero_mod_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_signed_zeroIndicator_sdiff_eq_zero_mod_three

/--
info: 'Minerva.Experiments.RunKoszul.UnitShiftCubes.eight_weight_two_axes_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eight_weight_two_axes_obstruction

/--
info: 'Minerva.Experiments.RunKoszul.UnitShiftCubes.five_weight_three_axes_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms five_weight_three_axes_obstruction

end Minerva.Experiments.RunKoszul.UnitShiftCubes
