import Minerva.Affect.DependentCode.NestedSuppliedOrdinals

/-! A residual is selected from the original supplied witness by a cut token.
It exists even when that token has no complete descendant. -/

namespace Minerva.Affect.DependentCode.Nested

open Minerva.Affect.ScheduleBank
open scoped Classical

set_option backward.isDefEq.respectTransparency false

def Code.drop : Code → Nat → Code
  | .done, _ => .done
  | code@(.call _ _ _ _), 0 => code
  | .call _ _ _ body, depth + 1 => body.drop depth

def Formed.drop : {ctx : Context} → {code : Code} → (formed : Formed ctx code) →
    (depth : Nat) → Formed ((code.prefix depth).finalContext ctx) (code.drop depth)
  | _, _, .done, _ => .done
  | _, _, .call annotation producer body, 0 => .call annotation producer body
  | _, _, .call _ _ body, depth + 1 => body.drop depth

/-- Follow the original stored continuation, using the actual prefix sites. -/
def Supplied.after : {ctx : Context} → {code : Code} → {formed : Formed ctx code} →
    {snapshot : LawfulPackets ctx} → (supplied : Supplied formed snapshot) →
    (depth : Nat) → (parent : (supplied.take depth).Token) →
      Supplied (formed.drop depth) ((supplied.take depth).final parent)
  | _, _, _, _, .done snapshot, _, _ => .done snapshot
  | _, _, _, _, .call annotation prescribed body snapshot actual compatible next, 0, _ =>
      .call annotation prescribed body snapshot actual compatible next
  | _, _, _, _, .call _ _ _ _ _ _ next, depth + 1, parent =>
      (next parent.1).after depth parent.2

/-- Attach a residual token to its original prefix; no complete token is required. -/
def Supplied.attach : {ctx : Context} → {code : Code} → {formed : Formed ctx code} →
    {snapshot : LawfulPackets ctx} → (supplied : Supplied formed snapshot) →
    (depth extra : Nat) → (parent : (supplied.take depth).Token) →
    ((supplied.after depth parent).take extra).Token → (supplied.take (extra + depth)).Token
  | _, _, _, _, .done _, _, _, _, _ => ()
  | _, _, _, _, .call _ _ _ _ _ _ _, 0, _, _, tail => tail
  | _, _, _, _, .call _ _ _ _ _ _ next, depth + 1, extra, parent, tail =>
      ⟨parent.1, (next parent.1).attach depth extra parent.2 tail⟩

theorem Supplied.restrict_attach {ctx : Context} {code : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Supplied formed snapshot)
    (depth extra : Nat) (parent : (supplied.take depth).Token)
    (tail : ((supplied.after depth parent).take extra).Token) :
    supplied.restrictCut depth (extra + depth) (Nat.le_add_left _ _) (supplied.attach depth extra parent tail) =
      parent := by
  induction supplied generalizing depth with
  | done => cases parent; rfl
  | call annotation prescribed body snapshot actual compatible next ih =>
      cases depth with
      | zero => cases parent; rfl
      | succ depth =>
          exact Sigma.ext rfl (heq_of_eq (ih parent.1 depth parent.2 tail))

theorem Supplied.attach_injective {ctx : Context} {code : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Supplied formed snapshot)
    (depth extra : Nat) (parent : (supplied.take depth).Token) :
    Function.Injective (supplied.attach depth extra parent) := by
  induction supplied generalizing depth with
  | done => intro first second _; cases first; cases second; rfl
  | call annotation prescribed body snapshot actual compatible next ih =>
      cases depth with
      | zero => exact Function.injective_id
      | succ depth =>
          intro first second same
          exact ih parent.1 depth parent.2 (eq_of_heq (Sigma.mk.inj same).2)

theorem Supplied.attach_surjective {ctx : Context} {code : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Supplied formed snapshot)
    (depth extra : Nat) (parent : (supplied.take depth).Token)
    (token : (supplied.take (extra + depth)).Token)
    (retained : supplied.restrictCut depth (extra + depth) (Nat.le_add_left _ _) token = parent) :
    ∃ tail, supplied.attach depth extra parent tail = token := by
  induction supplied generalizing depth with
  | done => exact ⟨(), by cases token; rfl⟩
  | call annotation prescribed body snapshot actual compatible next ih =>
      cases depth with
      | zero => cases parent; exact ⟨token, rfl⟩
      | succ depth =>
          rcases parent with ⟨site, parent⟩
          rcases token with ⟨selected, token⟩
          have same : selected = site := congrArg Sigma.fst retained
          subst selected
          obtain ⟨tail, attached⟩ := ih site depth parent token
            (eq_of_heq (Sigma.mk.inj retained).2)
          exact ⟨tail, congrArg (Sigma.mk site) attached⟩

/-- The inverse exists by the original finite structural attachment, not by a complete extension. -/
noncomputable def Supplied.suffixEquiv {ctx : Context} {code : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Supplied formed snapshot)
    (depth extra : Nat) (parent : (supplied.take depth).Token) :
    ((supplied.after depth parent).take extra).Token ≃
      {token : (supplied.take (extra + depth)).Token //
        supplied.restrictCut depth (extra + depth) (Nat.le_add_left _ _) token = parent} :=
  Equiv.ofBijective
    (fun tail => ⟨supplied.attach depth extra parent tail, supplied.restrict_attach depth extra parent tail⟩)
    ⟨fun first second same => supplied.attach_injective depth extra parent (congrArg Subtype.val same),
      fun token => by
        obtain ⟨tail, same⟩ := supplied.attach_surjective depth extra parent token.val token.property
        exact ⟨tail, Subtype.ext same⟩⟩

theorem Supplied.fiber_length_suffix {ctx : Context} {code : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Supplied formed snapshot)
    (depth extra : Nat) (parent : (supplied.take depth).Token) :
    (supplied.fiber depth (extra + depth) (Nat.le_add_left _ _) parent).length =
      ((supplied.after depth parent).take extra).bank.length := by
  let suffix := (supplied.after depth parent).take extra
  let equivalence := suffix.ordinal.symm.trans ((supplied.suffixEquiv depth extra parent).trans
    (supplied.fiberOrdinal depth (extra + depth) (Nat.le_add_left _ _) parent))
  have same := Fintype.card_congr equivalence
  simpa only [Fintype.card_fin, Supplied.tokens, List.length_map] using same.symm

/-- Restriction to the exact requested target, with truncated subtraction justified first. -/
noncomputable def Supplied.suffixEquivAt {ctx : Context} {code : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Supplied formed snapshot)
    (depth target : Nat) (bounded : depth ≤ target) (parent : (supplied.take depth).Token) :
    ((supplied.after depth parent).take (target - depth)).Token ≃
      {token : (supplied.take target).Token // supplied.restrictCut depth target bounded token = parent} := by
  generalize extraEq : target - depth = extra
  have targetEq : target = extra + depth := by omega
  subst target
  exact supplied.suffixEquiv depth extra parent

theorem Supplied.attach_release {ctx : Context} {code : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Supplied formed snapshot)
    (depth extra : Nat) (parent : (supplied.take depth).Token)
    (tail : ((supplied.after depth parent).take extra).Token) :
    (supplied.take (extra + depth)).release (supplied.attach depth extra parent tail) =
      max ((supplied.take depth).release parent) ((supplied.after depth parent).take extra |>.release tail) := by
  induction supplied generalizing depth with
  | done => rfl
  | call annotation prescribed body snapshot actual compatible next ih =>
      cases depth with
      | zero => exact (Nat.zero_max _).symm
      | succ depth =>
          rcases parent with ⟨site, parent⟩
          change max site.release (((next site).take (extra + depth)).release
            ((next site).attach depth extra parent tail)) =
              max (max site.release (((next site).take depth).release parent))
                ((((next site).after depth parent).take extra).release tail)
          rw [ih site depth parent tail, Nat.max_assoc]

theorem Supplied.attach_final {ctx : Context} {code : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Supplied formed snapshot)
    (depth extra : Nat) (parent : (supplied.take depth).Token)
    (tail : ((supplied.after depth parent).take extra).Token) :
    HEq ((supplied.take (extra + depth)).final (supplied.attach depth extra parent tail))
      (((supplied.after depth parent).take extra).final tail) := by
  induction supplied generalizing depth with
  | done => rfl
  | call annotation prescribed body snapshot actual compatible next ih =>
      cases depth with
      | zero => rfl
      | succ depth => exact ih parent.1 depth parent.2 tail

/-- Endpoint filtering retains the actual restriction fiber and actual maximum release. -/
noncomputable def Supplied.timedSuffixEquiv {ctx : Context} {code : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Supplied formed snapshot)
    (depth extra endpoint : Nat) (parent : (supplied.take depth).Token) :
    {tail : ((supplied.after depth parent).take extra).Token //
      max ((supplied.take depth).release parent) (((supplied.after depth parent).take extra).release tail) ≤ endpoint} ≃
    {token : (supplied.take (extra + depth)).Token //
      supplied.restrictCut depth (extra + depth) (Nat.le_add_left _ _) token = parent ∧
        (supplied.take (extra + depth)).release token ≤ endpoint} where
  toFun tail := ⟨supplied.attach depth extra parent tail.val,
    supplied.restrict_attach depth extra parent tail.val,
    by rw [supplied.attach_release]; exact tail.property⟩
  invFun token := by
    let tail := (supplied.suffixEquiv depth extra parent).symm ⟨token.val, token.property.1⟩
    refine ⟨tail, ?_⟩
    have same : supplied.attach depth extra parent tail = token.val :=
      congrArg Subtype.val ((supplied.suffixEquiv depth extra parent).apply_symm_apply
        ⟨token.val, token.property.1⟩)
    rw [← supplied.attach_release, same]
    exact token.property.2
  left_inv tail := by
    apply Subtype.ext
    exact (supplied.suffixEquiv depth extra parent).symm_apply_apply tail.val
  right_inv token := by
    refine Subtype.ext ?_
    change supplied.attach depth extra parent
      ((supplied.suffixEquiv depth extra parent).symm ⟨token.val, token.property.1⟩) = token.val
    exact congrArg Subtype.val ((supplied.suffixEquiv depth extra parent).apply_symm_apply
      ⟨token.val, token.property.1⟩)

private theorem query_values_sublist {A : Type} (bank : Bank A) (endpoint : Nat) :
    (bank.query endpoint).Sublist (List.map Event.value bank) := by
  induction bank with
  | nil => exact List.Sublist.refl _
  | cons event rest ih =>
      rw [Bank.query_cons, List.map_cons]
      split
      · exact ih.cons_cons _
      · exact ih.cons _

/-- Query ordinals are derived from complete original enumeration and release membership. -/
noncomputable def Supplied.queryOrdinal {ctx : Context} {code : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Supplied formed snapshot) (endpoint : Nat) :
    {token : supplied.Token // supplied.release token ≤ endpoint} ≃
      Fin (supplied.bank.query endpoint).length := by
  have unique : (supplied.bank.query endpoint).Nodup :=
    (query_values_sublist supplied.bank endpoint).nodup supplied.tokens_nodup
  exact (Equiv.ofBijective
    (fun index : Fin (supplied.bank.query endpoint).length =>
      (⟨(supplied.bank.query endpoint).get index,
        (supplied.mem_query_iff _ endpoint).mp (List.get_mem _ _)⟩ : {token // supplied.release token ≤ endpoint}))
    ⟨fun first second same => unique.injective_get (congrArg Subtype.val same), fun token => by
      obtain ⟨index, same⟩ := List.mem_iff_get.mp ((supplied.mem_query_iff token.val endpoint).mpr token.property)
      exact ⟨index, Subtype.ext same⟩⟩).symm

/-- The timed descendant list keeps the target bank's original order. -/
noncomputable def Supplied.timedFiber {ctx : Context} {code : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Supplied formed snapshot)
    (depth extra endpoint : Nat) (parent : (supplied.take depth).Token) :
    List (supplied.take (extra + depth)).Token :=
  (supplied.take (extra + depth)).filtered (fun token =>
    supplied.restrictCut depth (extra + depth) (Nat.le_add_left _ _) token = parent ∧
      (supplied.take (extra + depth)).release token ≤ endpoint)

theorem Supplied.timedFiber_length {ctx : Context} {code : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Supplied formed snapshot)
    (depth extra endpoint : Nat) (parent : (supplied.take depth).Token) :
    (supplied.timedFiber depth extra endpoint parent).length =
      if (supplied.take depth).release parent ≤ endpoint then
        (((supplied.after depth parent).take extra).bank.query endpoint).length else 0 := by
  let suffix := (supplied.after depth parent).take extra
  let predicate := fun tail : suffix.Token =>
    max ((supplied.take depth).release parent) (suffix.release tail) ≤ endpoint
  have same : (suffix.filtered predicate).length = (supplied.timedFiber depth extra endpoint parent).length := by
    let equivalence := (suffix.filteredOrdinal predicate).symm.trans
      ((supplied.timedSuffixEquiv depth extra endpoint parent).trans
        ((supplied.take (extra + depth)).filteredOrdinal _))
    exact Fintype.card_fin _ |>.symm.trans ((Fintype.card_congr equivalence).trans (Fintype.card_fin _))
  rw [← same]
  by_cases active : (supplied.take depth).release parent ≤ endpoint
  · rw [if_pos active]
    have pointwise : ∀ tail : suffix.Token, predicate tail ↔ suffix.release tail ≤ endpoint := by
      intro tail
      exact max_le_iff.trans ⟨And.right, fun h => ⟨active, h⟩⟩
    let equivalence := (suffix.filteredOrdinal predicate).symm.trans
      ((Equiv.subtypeEquivRight pointwise).trans (suffix.queryOrdinal endpoint))
    exact Fintype.card_fin _ |>.symm.trans ((Fintype.card_congr equivalence).trans (Fintype.card_fin _))
  · rw [if_neg active]
    suffices absent : suffix.filtered predicate = [] by rw [absent]; rfl
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro tail member
    exact active (max_le_iff.mp ((suffix.mem_filtered predicate tail).mp member)).1

/-- Targets before the anchor have no descendants; the prefix is still independently retained. -/
noncomputable def Supplied.descendants {ctx : Context} {code : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Supplied formed snapshot)
    (depth target : Nat) (parent : (supplied.take depth).Token) : List (supplied.take target).Token :=
  if bounded : depth ≤ target then supplied.fiber depth target bounded parent else []

noncomputable def Supplied.timedDescendants {ctx : Context} {code : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Supplied formed snapshot)
    (depth target endpoint : Nat) (parent : (supplied.take depth).Token) : List (supplied.take target).Token :=
  if bounded : depth ≤ target then
    (supplied.take target).filtered (fun token => supplied.restrictCut depth target bounded token = parent ∧
      (supplied.take target).release token ≤ endpoint)
  else []

theorem Supplied.descendants_length {ctx : Context} {code : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Supplied formed snapshot)
    (depth target : Nat) (parent : (supplied.take depth).Token) :
    (supplied.descendants depth target parent).length =
      if target < depth then 0 else ((supplied.after depth parent).take (target - depth)).bank.length := by
  by_cases bounded : depth ≤ target
  · generalize extraEq : target - depth = extra
    have targetEq : target = extra + depth := by omega
    subst target
    rw [Supplied.descendants, dif_pos bounded, if_neg (by omega : ¬extra + depth < depth)]
    exact supplied.fiber_length_suffix depth extra parent
  · simp only [Supplied.descendants, dif_neg bounded, if_pos (by omega : target < depth), List.length_nil]

theorem Supplied.timedDescendants_length {ctx : Context} {code : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Supplied formed snapshot)
    (depth target endpoint : Nat) (parent : (supplied.take depth).Token) :
    (supplied.timedDescendants depth target endpoint parent).length =
      if target < depth then 0 else
        if (supplied.take depth).release parent ≤ endpoint then
          (((supplied.after depth parent).take (target - depth)).bank.query endpoint).length else 0 := by
  by_cases bounded : depth ≤ target
  · generalize extraEq : target - depth = extra
    have targetEq : target = extra + depth := by omega
    subst target
    rw [Supplied.timedDescendants, dif_pos bounded, if_neg (by omega : ¬extra + depth < depth)]
    exact supplied.timedFiber_length depth extra endpoint parent
  · simp only [Supplied.timedDescendants, dif_neg bounded, if_pos (by omega : target < depth), List.length_nil]

end Minerva.Affect.DependentCode.Nested

/- Exact public declaration axiom guards. -/

/--
info: 'Minerva.Affect.DependentCode.Nested.Code.drop' does not depend on any axioms
-/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Code.drop

/--
info: 'Minerva.Affect.DependentCode.Nested.Formed.drop' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Formed.drop

/--
info: 'Minerva.Affect.DependentCode.Nested.Supplied.after' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.after

/--
info: 'Minerva.Affect.DependentCode.Nested.Supplied.attach' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.attach

/--
info: 'Minerva.Affect.DependentCode.Nested.Supplied.restrict_attach' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.restrict_attach

/--
info: 'Minerva.Affect.DependentCode.Nested.Supplied.attach_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.attach_injective

/--
info: 'Minerva.Affect.DependentCode.Nested.Supplied.attach_surjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.attach_surjective

/--
info: 'Minerva.Affect.DependentCode.Nested.Supplied.suffixEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.suffixEquiv

/--
info: 'Minerva.Affect.DependentCode.Nested.Supplied.fiber_length_suffix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.fiber_length_suffix

/--
info: 'Minerva.Affect.DependentCode.Nested.Supplied.suffixEquivAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.suffixEquivAt

/--
info: 'Minerva.Affect.DependentCode.Nested.Supplied.attach_release' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.attach_release

/--
info: 'Minerva.Affect.DependentCode.Nested.Supplied.attach_final' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.attach_final

/--
info: 'Minerva.Affect.DependentCode.Nested.Supplied.timedSuffixEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.timedSuffixEquiv

/--
info: 'Minerva.Affect.DependentCode.Nested.Supplied.queryOrdinal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.queryOrdinal

/--
info: 'Minerva.Affect.DependentCode.Nested.Supplied.timedFiber' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.timedFiber

/--
info: 'Minerva.Affect.DependentCode.Nested.Supplied.timedFiber_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.timedFiber_length

/--
info: 'Minerva.Affect.DependentCode.Nested.Supplied.descendants' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.descendants

/--
info: 'Minerva.Affect.DependentCode.Nested.Supplied.timedDescendants' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.timedDescendants

/--
info: 'Minerva.Affect.DependentCode.Nested.Supplied.descendants_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.descendants_length

/--
info: 'Minerva.Affect.DependentCode.Nested.Supplied.timedDescendants_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.timedDescendants_length
