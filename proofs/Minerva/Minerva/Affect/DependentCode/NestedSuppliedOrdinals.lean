import Minerva.Affect.DependentCode.NestedSuppliedTransport

/-! Semantic ordinals enumerate actual supplied tokens in stored bank order.
Filtered fibers may be empty and need no complete descendant. -/

namespace Minerva.Affect.DependentCode.Nested

open Minerva.Affect.ScheduleBank
open scoped Classical

namespace Supplied

variable {ctx : Context} {code : Code} {formed : Formed ctx code}
  {snapshot : LawfulPackets ctx}

/-- This is a semantic enumeration, not a compact executable index. -/
def tokens (supplied : Supplied formed snapshot) : List supplied.Token :=
  List.map Event.value supplied.bank

private theorem values_bindSigma {A : Type} {B : A → Type}
    (outer : Bank A) (inner : (a : A) → Bank (B a)) :
    List.map Event.value (Bank.bindSigma outer inner) =
      (List.map Event.value outer).sigma (fun a => List.map Event.value (inner a)) := by
  simp only [Bank.bindSigma, Bank.flatten, Bank.map, Bank.raiseTime,
    List.map_flatMap, List.flatMap_map, List.map_map, List.sigma]
  rfl

theorem mem_tokens (supplied : Supplied formed snapshot) (token : supplied.Token) :
    token ∈ supplied.tokens := by
  obtain ⟨event, member, _, same⟩ := Bank.mem_query.mp (supplied.mem_query token)
  exact List.mem_map.mpr ⟨event, member, same⟩

theorem tokens_nodup (supplied : Supplied formed snapshot) : supplied.tokens.Nodup := by
  induction supplied with
  | done => exact List.nodup_singleton _
  | call annotation prescribed body snapshot actual compatible next ih =>
      change (List.map Event.value (Bank.bindSigma (siteBank actual.raw) (fun site => (next site).bank))).Nodup
      rw [values_bindSigma]
      have sites : List.map Event.value (siteBank actual.raw) = Scheduled.sites actual.raw := by
        simp only [siteBank, List.map_map, Function.comp_def]
        exact List.map_id _
      rw [sites]
      exact (Scheduled.sites_nodup actual.raw).sigma ih

/-- The inverse reads the exact retained list at its ordinal. -/
noncomputable def ordinal (supplied : Supplied formed snapshot) :
    supplied.Token ≃ Fin supplied.tokens.length :=
  (Equiv.ofBijective supplied.tokens.get
    ⟨supplied.tokens_nodup.injective_get, fun token =>
      List.mem_iff_get.mp (supplied.mem_tokens token)⟩).symm

theorem ordinal_symm (supplied : Supplied formed snapshot) (index : Fin supplied.tokens.length) :
    supplied.ordinal.symm index = supplied.tokens.get index := rfl

theorem get_ordinal (supplied : Supplied formed snapshot) (token : supplied.Token) :
    supplied.tokens.get (supplied.ordinal token) = token :=
  supplied.ordinal.symm_apply_apply token

theorem ordinal_get (supplied : Supplied formed snapshot) (index : Fin supplied.tokens.length) :
    supplied.ordinal (supplied.tokens.get index) = index :=
  supplied.ordinal.apply_symm_apply index

/-- Ordered filtering is used without a contiguity or equal-arity assumption. -/
noncomputable def filtered (supplied : Supplied formed snapshot)
    (predicate : supplied.Token → Prop) : List supplied.Token :=
  supplied.tokens.filter fun token => decide (predicate token)

theorem mem_filtered (supplied : Supplied formed snapshot) (predicate : supplied.Token → Prop)
    (token : supplied.Token) : token ∈ supplied.filtered predicate ↔ predicate token := by
  simp only [filtered, List.mem_filter, decide_eq_true_eq, supplied.mem_tokens token, true_and]

theorem filtered_nodup (supplied : Supplied formed snapshot) (predicate : supplied.Token → Prop) :
    (supplied.filtered predicate).Nodup := supplied.tokens_nodup.filter _

noncomputable def filteredOrdinal (supplied : Supplied formed snapshot)
    (predicate : supplied.Token → Prop) :
    {token : supplied.Token // predicate token} ≃ Fin (supplied.filtered predicate).length :=
  (Equiv.ofBijective
    (fun index : Fin (supplied.filtered predicate).length =>
      (⟨(supplied.filtered predicate).get index,
        (supplied.mem_filtered predicate _).mp (List.get_mem _ _)⟩ : {token // predicate token}))
    ⟨fun first second same => (supplied.filtered_nodup predicate).injective_get
      (congrArg Subtype.val same), fun token => by
        obtain ⟨index, same⟩ := List.mem_iff_get.mp
          ((supplied.mem_filtered predicate token.val).mpr token.property)
        exact ⟨index, Subtype.ext same⟩⟩).symm

theorem filteredOrdinal_symm (supplied : Supplied formed snapshot)
    (predicate : supplied.Token → Prop) (index : Fin (supplied.filtered predicate).length) :
    (supplied.filteredOrdinal predicate |>.symm index).val =
      (supplied.filtered predicate).get index := rfl

theorem get_filteredOrdinal (supplied : Supplied formed snapshot)
    (predicate : supplied.Token → Prop) (token : {token // predicate token}) :
    (supplied.filtered predicate).get (supplied.filteredOrdinal predicate token) = token.val :=
  congrArg Subtype.val ((supplied.filteredOrdinal predicate).symm_apply_apply token)

def cutTokens (supplied : Supplied formed snapshot) (depth : Nat) :
    List (supplied.take depth).Token := (supplied.take depth).tokens

theorem mem_cutTokens (supplied : Supplied formed snapshot) (depth : Nat)
    (token : (supplied.take depth).Token) : token ∈ supplied.cutTokens depth :=
  (supplied.take depth).mem_tokens token

theorem cutTokens_nodup (supplied : Supplied formed snapshot) (depth : Nat) :
    (supplied.cutTokens depth).Nodup := (supplied.take depth).tokens_nodup

noncomputable def cutOrdinal (supplied : Supplied formed snapshot) (depth : Nat) :
    (supplied.take depth).Token ≃ Fin (supplied.cutTokens depth).length :=
  (supplied.take depth).ordinal

theorem cutOrdinal_symm (supplied : Supplied formed snapshot) (depth : Nat)
    (index : Fin (supplied.cutTokens depth).length) :
    (supplied.cutOrdinal depth).symm index = (supplied.cutTokens depth).get index := rfl

/-- A live parent can have an empty later fiber. -/
noncomputable def fiber (supplied : Supplied formed snapshot) (m n : Nat) (bounded : m ≤ n)
    (parent : (supplied.take m).Token) : List (supplied.take n).Token :=
  (supplied.take n).filtered (fun token => supplied.restrictCut m n bounded token = parent)

theorem mem_fiber (supplied : Supplied formed snapshot) (m n : Nat) (bounded : m ≤ n)
    (parent : (supplied.take m).Token) (token : (supplied.take n).Token) :
    token ∈ supplied.fiber m n bounded parent ↔
      supplied.restrictCut m n bounded token = parent :=
  (supplied.take n).mem_filtered _ token

theorem fiber_nodup (supplied : Supplied formed snapshot) (m n : Nat) (bounded : m ≤ n)
    (parent : (supplied.take m).Token) : (supplied.fiber m n bounded parent).Nodup :=
  (supplied.take n).filtered_nodup _

theorem fiber_sublist (supplied : Supplied formed snapshot) (m n : Nat) (bounded : m ≤ n)
    (parent : (supplied.take m).Token) :
    (supplied.fiber m n bounded parent).Sublist (supplied.cutTokens n) := List.filter_sublist

noncomputable def fiberOrdinal (supplied : Supplied formed snapshot) (m n : Nat)
    (bounded : m ≤ n) (parent : (supplied.take m).Token) :
    {token : (supplied.take n).Token // supplied.restrictCut m n bounded token = parent} ≃
      Fin (supplied.fiber m n bounded parent).length :=
  (supplied.take n).filteredOrdinal _

theorem fiberOrdinal_symm (supplied : Supplied formed snapshot) (m n : Nat) (bounded : m ≤ n)
    (parent : (supplied.take m).Token) (index : Fin (supplied.fiber m n bounded parent).length) :
    ((supplied.fiberOrdinal m n bounded parent).symm index).val =
      (supplied.fiber m n bounded parent).get index := rfl

theorem get_fiberOrdinal (supplied : Supplied formed snapshot) (m n : Nat) (bounded : m ≤ n)
    (parent : (supplied.take m).Token)
    (token : {token : (supplied.take n).Token // supplied.restrictCut m n bounded token = parent}) :
    (supplied.fiber m n bounded parent).get (supplied.fiberOrdinal m n bounded parent token) = token.val :=
  (supplied.take n).get_filteredOrdinal _ token

namespace Transport

variable {left right : Supplied formed snapshot}

theorem cut_tokens (transport : Transport left right) (depth : Nat) :
    (left.cutTokens depth).map (transport.cutEquiv depth) = right.cutTokens depth := by
  have same := congrArg (List.map Event.value) (transport.cut_bank depth)
  simpa only [cutTokens, tokens, Bank.map, List.map_map, Function.comp_def] using same

theorem cut_length (transport : Transport left right) (depth : Nat) :
    (left.cutTokens depth).length = (right.cutTokens depth).length := by
  simpa only [List.length_map] using congrArg List.length (transport.cut_tokens depth)

private theorem get_mapped {A B : Type} (first : List A) (second : List B) (f : A → B)
    (same : first.map f = second) (index : Fin first.length) :
    second.get (Fin.cast (by simpa only [List.length_map] using congrArg List.length same) index) =
      f (first.get index) := by
  subst second
  simp only [List.get_eq_getElem, List.getElem_map, Fin.val_cast]

private theorem ordinal_natural {A B : Type} (first : List A) (second : List B)
    (source : A ≃ Fin first.length) (target : B ≃ Fin second.length) (equiv : A ≃ B)
    (source_get : ∀ token, first.get (source token) = token)
    (target_get : ∀ token, second.get (target token) = token)
    (unique : second.Nodup) (same : first.map equiv = second) (token : A) :
    (target (equiv token)).val = (source token).val := by
  have lengths : first.length = second.length := by
    simpa only [List.length_map] using congrArg List.length same
  let index : Fin second.length := Fin.cast lengths (source token)
  have at_index : second.get index = equiv token := by
    exact (get_mapped first second equiv same (source token)).trans
      (congrArg equiv (source_get token))
  have equal := unique.injective_get ((target_get (equiv token)).trans at_index.symm)
  exact congrArg Fin.val equal

theorem cut_ordinal (transport : Transport left right) (depth : Nat)
    (token : (left.take depth).Token) :
    Fin.cast (transport.cut_length depth) (left.cutOrdinal depth token) =
      right.cutOrdinal depth (transport.cutEquiv depth token) := by
  apply Fin.ext
  exact (ordinal_natural _ _ (left.cutOrdinal depth) (right.cutOrdinal depth)
    (transport.cutEquiv depth) ((left.take depth).get_ordinal) ((right.take depth).get_ordinal)
    (right.cutTokens_nodup depth) (transport.cut_tokens depth) token).symm

theorem cut_ordinal_inverse (transport : Transport left right) (depth : Nat)
    (token : (right.take depth).Token) :
    Fin.cast (transport.cut_length depth).symm (right.cutOrdinal depth token) =
      left.cutOrdinal depth ((transport.cutEquiv depth).symm token) := by
  apply Fin.ext
  have same := congrArg Fin.val (transport.cut_ordinal depth ((transport.cutEquiv depth).symm token))
  simpa only [Fin.val_cast, Equiv.apply_symm_apply] using same.symm

theorem cut_filtered (transport : Transport left right) (depth : Nat)
    (first : (left.take depth).Token → Prop) (second : (right.take depth).Token → Prop)
    (compatible : ∀ token, second (transport.cutEquiv depth token) ↔ first token) :
    ((left.take depth).filtered first).map (transport.cutEquiv depth) =
      (right.take depth).filtered second := by
  unfold filtered
  change _ = List.filter _ (right.cutTokens depth)
  rw [← transport.cut_tokens depth, List.filter_map]
  congr 1
  apply List.filter_congr
  intro token _
  simp only [Function.comp_apply, compatible token]

theorem fiber_list (transport : Transport left right) (m n : Nat) (bounded : m ≤ n)
    (parent : (left.take m).Token) :
    (left.fiber m n bounded parent).map (transport.cutEquiv n) =
      right.fiber m n bounded (transport.cutEquiv m parent) := by
  apply transport.cut_filtered
  intro token
  rw [transport.naturality bounded token, Equiv.apply_eq_iff_eq]

theorem fiber_length (transport : Transport left right) (m n : Nat) (bounded : m ≤ n)
    (parent : (left.take m).Token) :
    (left.fiber m n bounded parent).length =
      (right.fiber m n bounded (transport.cutEquiv m parent)).length := by
  simpa only [List.length_map] using congrArg List.length (transport.fiber_list m n bounded parent)

theorem fiber_list_inverse (transport : Transport left right) (m n : Nat) (bounded : m ≤ n)
    (parent : (left.take m).Token) :
    (right.fiber m n bounded (transport.cutEquiv m parent)).map (transport.cutEquiv n).symm =
      left.fiber m n bounded parent := by
  rw [← transport.fiber_list m n bounded parent, List.map_map]
  simp only [Function.comp_def, Equiv.symm_apply_apply]
  exact List.map_id _

def fiberEquiv (transport : Transport left right) (m n : Nat) (bounded : m ≤ n)
    (parent : (left.take m).Token) :
    {token : (left.take n).Token // left.restrictCut m n bounded token = parent} ≃
      {token : (right.take n).Token //
        right.restrictCut m n bounded token = transport.cutEquiv m parent} where
  toFun token := ⟨transport.cutEquiv n token.val, by
    rw [transport.naturality bounded token.val, token.property]⟩
  invFun token := ⟨(transport.cutEquiv n).symm token.val, by
    apply (transport.cutEquiv m).injective
    rw [← transport.naturality bounded, Equiv.apply_symm_apply, token.property]⟩
  left_inv token := Subtype.ext ((transport.cutEquiv n).symm_apply_apply token.val)
  right_inv token := Subtype.ext ((transport.cutEquiv n).apply_symm_apply token.val)

theorem fiber_ordinal (transport : Transport left right) (m n : Nat) (bounded : m ≤ n)
    (parent : (left.take m).Token)
    (token : {token : (left.take n).Token // left.restrictCut m n bounded token = parent}) :
    Fin.cast (transport.fiber_length m n bounded parent) (left.fiberOrdinal m n bounded parent token) =
      right.fiberOrdinal m n bounded (transport.cutEquiv m parent)
        (transport.fiberEquiv m n bounded parent token) := by
  apply Fin.ext
  let source := left.fiberOrdinal m n bounded parent
  let target := right.fiberOrdinal m n bounded (transport.cutEquiv m parent)
  have lengths := transport.fiber_length m n bounded parent
  let index := Fin.cast lengths (source token)
  apply congrArg Fin.val
  apply (right.fiber_nodup m n bounded (transport.cutEquiv m parent)).injective_get
  have mapped : (right.fiber m n bounded (transport.cutEquiv m parent)).get index =
      transport.cutEquiv n token.val := by
    exact (get_mapped _ _ (transport.cutEquiv n) (transport.fiber_list m n bounded parent)
      (source token)).trans
        (congrArg (transport.cutEquiv n) (left.get_fiberOrdinal m n bounded parent token))
  exact mapped.trans (right.get_fiberOrdinal m n bounded (transport.cutEquiv m parent)
    (transport.fiberEquiv m n bounded parent token)).symm

theorem fiber_ordinal_inverse (transport : Transport left right) (m n : Nat) (bounded : m ≤ n)
    (parent : (left.take m).Token)
    (token : {token : (right.take n).Token //
      right.restrictCut m n bounded token = transport.cutEquiv m parent}) :
    Fin.cast (transport.fiber_length m n bounded parent).symm
        (right.fiberOrdinal m n bounded (transport.cutEquiv m parent) token) =
      left.fiberOrdinal m n bounded parent ((transport.fiberEquiv m n bounded parent).symm token) := by
  apply Fin.ext
  have same := congrArg Fin.val
    (transport.fiber_ordinal m n bounded parent ((transport.fiberEquiv m n bounded parent).symm token))
  simpa only [Fin.val_cast, Equiv.apply_symm_apply] using same.symm

/-- Ordinal and release facts have separate proofs; final and parent observations stay actual. -/
theorem fiber_observations (transport : Transport left right) (m n : Nat) (bounded : m ≤ n)
    (parent : (left.take m).Token)
    (token : {token : (left.take n).Token // left.restrictCut m n bounded token = parent}) :
    let mapped := transport.fiberEquiv m n bounded parent token
    (right.take n).release mapped.val = (left.take n).release token.val ∧
    (right.take n).final mapped.val = (left.take n).final token.val ∧
    right.restrictCut m n bounded mapped.val = transport.cutEquiv m parent ∧
    (right.take m).final (transport.cutEquiv m parent) = (left.take m).final parent :=
  ⟨transport.cut_release n token.val, transport.cut_final n token.val,
    (transport.fiberEquiv m n bounded parent token).property, transport.cut_final m parent⟩

end Transport
end Supplied
end Minerva.Affect.DependentCode.Nested

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.tokens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.tokens

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.mem_tokens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.mem_tokens

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.tokens_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.tokens_nodup

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.ordinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.ordinal

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.ordinal_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.ordinal_symm

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.get_ordinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.get_ordinal

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.ordinal_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.ordinal_get

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.filtered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.filtered

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.mem_filtered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.mem_filtered

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.filtered_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.filtered_nodup

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.filteredOrdinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.filteredOrdinal

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.filteredOrdinal_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.filteredOrdinal_symm

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.get_filteredOrdinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.get_filteredOrdinal

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.cutTokens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.cutTokens

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.mem_cutTokens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.mem_cutTokens

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.cutTokens_nodup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.cutTokens_nodup

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.cutOrdinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.cutOrdinal

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.cutOrdinal_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.cutOrdinal_symm

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.fiber

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.mem_fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.mem_fiber

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.fiber_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.fiber_nodup

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.fiber_sublist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.fiber_sublist

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.fiberOrdinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.fiberOrdinal

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.fiberOrdinal_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.fiberOrdinal_symm

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.get_fiberOrdinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.get_fiberOrdinal

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.Transport.cut_tokens' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.Transport.cut_tokens

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.Transport.cut_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.Transport.cut_length

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.Transport.cut_ordinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.Transport.cut_ordinal

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.Transport.cut_ordinal_inverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.Transport.cut_ordinal_inverse

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.Transport.cut_filtered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.Transport.cut_filtered

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.Transport.fiber_list' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.Transport.fiber_list

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.Transport.fiber_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.Transport.fiber_length

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.Transport.fiber_list_inverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.Transport.fiber_list_inverse

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.Transport.fiberEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.Transport.fiberEquiv

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.Transport.fiber_ordinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.Transport.fiber_ordinal

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.Transport.fiber_ordinal_inverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.Transport.fiber_ordinal_inverse

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.Transport.fiber_observations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.Transport.fiber_observations
