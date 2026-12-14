/- Relational transport of the kernel consistency verifier.

   The walk `runWalk` reads only its two counters for control flow. Thus related
   accumulators and related paths give related results, and `verify` transports
   along each bi-unique relation between two digest carriers that the node hashes
   respect. `Verifier` uses this to move acceptance from generated digests to
   statement digests. -/
import MinervaOrder.HistoryTreeCompleteness

open MinervaOrder.HistoryTree

namespace Minerva.Verification.Titania

/-- Walk results related componentwise: digests by `R`, counters equal. -/
def WalkRel {α β : Type} (R : α → β → Prop) :
    Option (α × α × ℕ × ℕ) → Option (β × β × ℕ × ℕ) → Prop
  | some (a, b, f, s), some (a', b', f', s') => R a a' ∧ R b b' ∧ f = f' ∧ s = s'
  | none, none => True
  | _, _ => False

/-- Related accumulators and related paths give related walk results: the walk
takes the same arm at each step on both carriers. -/
theorem runWalk_rel {α β : Type} (R : α → β → Prop)
    (node : α → α → α) (node' : β → β → β)
    (node_rel : ∀ {a b a' b'}, R a a' → R b b' → R (node a b) (node' a' b'))
    {path : List α} {path' : List β} (path_rel : List.Forall₂ R path path') :
    ∀ {fe fl : α} {fe' fl' : β} (f s : ℕ), R fe fe' → R fl fl' →
      WalkRel R (runWalk node (fe, fl) f s path) (runWalk node' (fe', fl') f s path') := by
  induction path_rel with
  | nil =>
      intro fe fl fe' fl' f s hfe hfl
      exact ⟨hfe, hfl, rfl, rfl⟩
  | cons hsib _ ih =>
      intro fe fl fe' fl' f s hfe hfl
      rw [runWalk_cons, runWalk_cons]
      by_cases hs : s = 0
      · simp only [if_pos hs]
        trivial
      · simp only [if_neg hs]
        by_cases houter : f % 2 = 1 ∨ f = s
        · simp only [if_pos houter]
          by_cases hinner : f % 2 = 0
          · simp only [if_pos hinner]
            exact ih _ _ (node_rel hsib hfe) (node_rel hsib hfl)
          · simp only [if_neg hinner]
            exact ih _ _ (node_rel hsib hfe) (node_rel hsib hfl)
        · simp only [if_neg houter]
          exact ih _ _ hfe (node_rel hfl hsib)

/-- Walk acceptance transports along a bi-unique relation that the node hashes
respect. -/
theorem walkAccept_rel {α β : Type} (R : α → β → Prop)
    (node : α → α → α) (node' : β → β → β)
    (node_rel : ∀ {a b a' b'}, R a a' → R b b' → R (node a b) (node' a' b'))
    (eq_iff : ∀ {a a' b b'}, R a b → R a' b' → (a = a' ↔ b = b'))
    {m n : ℕ} {e l s : α} {e' l' s' : β} {path : List α} {path' : List β}
    (he : R e e') (hl : R l l') (hs : R s s') (hpath : List.Forall₂ R path path') :
    walkAccept node m n e l s path ↔ walkAccept node' m n e' l' s' path' := by
  unfold walkAccept
  have related := runWalk_rel R node node' node_rel hpath
    ((m - 1) / 2 ^ trailingOnes (m - 1)) ((n - 1) / 2 ^ trailingOnes (m - 1)) hs hs
  generalize runWalk node (s, s) ((m - 1) / 2 ^ trailingOnes (m - 1))
    ((n - 1) / 2 ^ trailingOnes (m - 1)) path = first at related
  generalize runWalk node' (s', s') ((m - 1) / 2 ^ trailingOnes (m - 1))
    ((n - 1) / 2 ^ trailingOnes (m - 1)) path' = second at related
  rcases first with _ | ⟨a, b, f, t⟩ <;> rcases second with _ | ⟨a', b', f', t'⟩
  · simp
  · exact related.elim
  · exact related.elim
  · obtain ⟨ha, hb, hf, ht⟩ := related
    subst hf ht
    simp only [Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨ce, cl, final, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
      exact ⟨a', b', f, ⟨rfl, rfl, rfl, rfl⟩, (eq_iff ha he).mp rfl, (eq_iff hb hl).mp rfl⟩
    · rintro ⟨ce, cl, final, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
      exact ⟨a, b, f, ⟨rfl, rfl, rfl, rfl⟩, (eq_iff ha he).mpr rfl, (eq_iff hb hl).mpr rfl⟩

/-- The kernel verifier transports along a bi-unique relation that the node
hashes respect, on every input: the size guards, the equal-size clause, both seed
modes, and every refusal. -/
theorem verify_rel {α β : Type} (R : α → β → Prop)
    (node : α → α → α) (node' : β → β → β)
    (node_rel : ∀ {a b a' b'}, R a a' → R b b' → R (node a b) (node' a' b'))
    (eq_iff : ∀ {a a' b b'}, R a b → R a' b' → (a = a' ↔ b = b'))
    {m n : ℕ} {e l : α} {e' l' : β} {p : List α} {p' : List β}
    (he : R e e') (hl : R l l') (hp : List.Forall₂ R p p') :
    verify node m n e l p ↔ verify node' m n e' l' p' := by
  unfold verify
  by_cases guard : m = 0 ∨ n < m
  · simp only [if_pos guard]
  · simp only [if_neg guard]
    by_cases equal : m = n
    · simp only [if_pos equal]
      have nil_iff : p = [] ↔ p' = [] := by
        cases hp <;> simp
      rw [nil_iff, eq_iff he hl]
    · simp only [if_neg equal]
      by_cases power : pow2 m
      · simp only [if_pos power]
        exact walkAccept_rel R node node' node_rel eq_iff he hl he hp
      · simp only [if_neg power]
        cases hp with
        | nil => exact Iff.rfl
        | cons hs hpath => exact walkAccept_rel R node node' node_rel eq_iff he hl hs hpath

end Minerva.Verification.Titania

/-- info: 'Minerva.Verification.Titania.WalkRel' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Titania.WalkRel

/-- info: 'Minerva.Verification.Titania.runWalk_rel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Titania.runWalk_rel

/-- info: 'Minerva.Verification.Titania.walkAccept_rel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Titania.walkAccept_rel

/-- info: 'Minerva.Verification.Titania.verify_rel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Titania.verify_rel
