/-
Local persistence, the exact language criterion.

The question. Commitment to a canonical word
(`CanonicalWords.connected_iff_canon_eq`) is sound for the basic words
of a union-closed family. The reachable family of a gate can be an
antimatroid while the gate's language is smaller than its basic words.
Which gates have the basic-word language of an antimatroid? The answer
is an exact criterion. A gate is locally persistent when, at every
reachable set, of two distinct fresh occurrences that are both enabled,
the second stays enabled after the first.

What the module owns:

* the reachable sets of a gate on executed sets, the legal words that
  reach them, and accessibility (`Reachable`,
  `exists_legal_of_reachable`, `reachable_of_legalFrom`,
  `reachable_accessible`);
* the criterion, both ways: a gate is locally persistent exactly when
  its legal words are the basic words of an antimatroid
  (`locallyPersistent_iff`);
* the forward direction: an enabled occurrence absorbs into every
  legal continuation (`absorb`); two legal continuations merge
  (`merge`); the reachable family is union-closed (`reachable_union`)
  and an antimatroid (`family_isAntimatroid`); saturation: a fresh
  occurrence is enabled at a reachable set exactly when its extension
  is reachable (`enabled_iff`); the legal words are the basic words of
  the reachable family (`legal_iff`);
* the converse needs union closure only: if the legal words are the
  basic words of a union-closed family, the gate is locally persistent
  (`of_legal_iff`); the antimatroid is the reachable family
  (`feasible_iff_reachable`);
* monotone gates are locally persistent and reach the same sets
  (`monotone_locallyPersistent`, `monotone_reachable_iff`); a
  union-closed family with a feasible empty set has a monotone
  continuation gate whose legal words are its basic words
  (`continuationGate_legal_iff`); every locally persistent gate has a
  monotone gate with the same legal words
  (`exists_monotone_of_locallyPersistent`); on a finite carrier the
  monotone half is the alternative precedence characterization:
  Björner and Ziegler 1992, (8.11), p. 322, and Proposition 8.7.4,
  (i) iff (ii), p. 323, which the chapter's notes credit to Korte and
  Lovász 1984 (sections not opened); local persistence as the exact
  condition for an arbitrary gate, and the arbitrary ambient type, are
  ours;
* local persistence from an inductive invariant (`of_invariant`);
* commitment for legal words: two legal words of a locally persistent
  gate are joined by a path exactly when the canonical words of their
  executed sets agree (`legal_connected_iff_canon_eq`);
* the exhibits, decided: the exclusive-or gate and the early-read
  fence fail the criterion; the late-read fence passes; the guard in
  which `2` reads `¬1 ∨ 0` passes and is not monotone; the
  exclusive-or reachable family is an antimatroid, and the gate
  rejects its basic word `[0, 1, 2]`.

Placement. This module extends the existing schedule-language family
of `FiberConnectivity` and `CanonicalWords` and adds no new family to
the flat `MinervaOrder` tree. It is a leaf of that family because its
commitment corollary needs `CanonicalWords`, which imports
`FiberConnectivity`. As in the other modules of the family, the
namespace follows the module name.

Premise. As in `FiberConnectivity`: enabling reads the executed set
only, and no endpoint filter selects among the legal words.

Statement discipline. `LocallyPersistent` quantifies over reachable
sets only. `IsAntimatroid` carries a feasible empty set and
accessibility. The converse uses union closure only. The exhibits
decide their verdicts on `Fin 2` and `Fin 3`; reachability comes from
explicit steps or from an invariant.

Non-claims. No decision procedure for local persistence and no
complexity statement for guard formulas. No fence compilation here.
`FenceCompilation` compiles fences over a state equation, and
`FenceBridge` supplies the state equation of the base machine of
`TwoPlaneRealizability`. Its delivery guard and author count are
equalities; on invariant states they are precedences
(`FenceBridge.Skeleton.succ_eq_iff_precedes`). There, the run prefixes
of a realized skeleton are the legal words of a locally persistent
gate (`FenceBridge.Skeleton.runPrefix_iff_late`,
`FenceBridge.Skeleton.runPrefix_locallyPersistent`). The machine
prefixes that check each observation when it shows are not locally
persistent in general (`FenceBridge.spoilSk_not_locallyPersistent`),
and a run with a repeated object receipt is outside the bridge.
No prefix semantics here: a legal word is any legal prefix, and no
theorem here says that it completes to a full skeleton.
-/
import MinervaOrder.CanonicalWords

namespace MinervaOrder

namespace LocalPersistence

open FiberConnectivity

variable {α : Type*} [DecidableEq α]

/-! ## Reachable sets and legal words -/

/-- The reachable executed sets of a gate: from the empty set, by
enabled fresh steps. -/
inductive Reachable (E : α → Finset α → Prop) : Finset α → Prop
  | empty : Reachable E ∅
  | insert {s : Finset α} {x : α} :
      Reachable E s → x ∉ s → E x s → Reachable E (insert x s)

/-- **Local persistence.** At every reachable set, of two distinct
fresh occurrences that are both enabled, the second stays enabled
after the first. -/
def LocallyPersistent (E : α → Finset α → Prop) : Prop :=
  ∀ s, Reachable E s → ∀ x y, x ≠ y → x ∉ s → y ∉ s → E x s → E y s → E y (insert x s)

variable {E : α → Finset α → Prop}

/-- One legal step, then a legal continuation. -/
theorem legalFrom_cons (s : Finset α) (x : α) (v : List α) :
    LegalFrom E s (x :: v) ↔ x ∉ s ∧ E x s ∧ LegalFrom E (insert x s) v :=
  Iff.rfl

/-- A legal word splits at any point: the suffix runs from the
executed set that the prefix leaves. -/
theorem legalFrom_append :
    ∀ (s : Finset α) (u v : List α),
      LegalFrom E s (u ++ v) ↔ LegalFrom E s u ∧ LegalFrom E (u.toFinset ∪ s) v
  | s, [], v => by simp [LegalFrom]
  | s, x :: u, v => by
    rw [List.cons_append, legalFrom_cons, legalFrom_cons, legalFrom_append (insert x s) u v,
      List.toFinset_cons, Finset.insert_union, ← Finset.union_insert]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, h4⟩, fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

/-- The basic words of a family are the legal words of its extension
gate. -/
theorem basicFrom_iff_legalFrom (F : UnionClosed α) :
    ∀ (s : Finset α) (w : List α),
      BasicFrom F s w ↔ LegalFrom (fun x s => F.Feasible (insert x s)) s w
  | _, [] => Iff.rfl
  | s, x :: v => and_congr_right fun _ => and_congr_right fun _ =>
    basicFrom_iff_legalFrom F (insert x s) v

/-- Legal words are duplicate-free and avoid the executed set. -/
theorem legalFrom_nodup :
    ∀ (s : Finset α) (w : List α), LegalFrom E s w → w.Nodup ∧ ∀ x ∈ w, x ∉ s
  | _, [], _ => ⟨List.nodup_nil, fun _ h => (List.not_mem_nil h).elim⟩
  | s, x :: v, ⟨hx, _, hv⟩ => by
    obtain ⟨hnd, hout⟩ := legalFrom_nodup (insert x s) v hv
    refine ⟨List.nodup_cons.mpr ⟨fun hxv => hout x hxv (Finset.mem_insert_self x s), hnd⟩, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hyv
    · exact hx
    · exact fun hys => hout y hyv (Finset.mem_insert_of_mem hys)

/-- A legal word from a reachable set reaches the set it leaves. -/
theorem reachable_of_legalFrom :
    ∀ {s : Finset α} {w : List α}, Reachable E s → LegalFrom E s w →
      Reachable E (w.toFinset ∪ s)
  | _, [], hs, _ => by simpa using hs
  | s, x :: v, hs, ⟨hx, hen, hv⟩ => by
    have := reachable_of_legalFrom (Reachable.insert hs hx hen) hv
    rwa [List.toFinset_cons, Finset.insert_union, ← Finset.union_insert]

/-- Every reachable set is the executed set of a legal word. -/
theorem exists_legal_of_reachable {s : Finset α} (hs : Reachable E s) :
    ∃ w, Legal E w ∧ w.toFinset = s := by
  induction hs with
  | empty => exact ⟨[], trivial, rfl⟩
  | @insert s x _ hx hen ih =>
    obtain ⟨w, hw, rfl⟩ := ih
    refine ⟨w ++ [x], ?_, ?_⟩
    · unfold Legal
      rw [legalFrom_append, Finset.union_empty]
      exact ⟨hw, hx, hen, trivial⟩
    · ext y
      simp

/-- **Accessibility.** A nonempty reachable set loses its last
occurrence to a reachable set. -/
theorem reachable_accessible {s : Finset α} (hs : Reachable E s) (hne : s.Nonempty) :
    ∃ x ∈ s, Reachable E (s.erase x) := by
  cases hs with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | @insert s x hs hx _ =>
    exact ⟨x, Finset.mem_insert_self x s, by rwa [Finset.erase_insert hx]⟩

/-! ## Absorption, merge, and union closure -/

/-- **Absorption.** Under local persistence, an occurrence `a` enabled
at a reachable set absorbs into every legal continuation: some legal
continuation from the extended set, with `a` added, covers the
occurrences of the original continuation with `a` added. -/
theorem absorb (h : LocallyPersistent E) {a : α} :
    ∀ {s : Finset α} (v : List α), Reachable E s → a ∉ s → E a s → LegalFrom E s v →
      ∃ v', LegalFrom E (insert a s) v' ∧ insert a v'.toFinset = insert a v.toFinset
  | _, [], _, _, _, _ => ⟨[], trivial, rfl⟩
  | s, b :: v, hs, ha, hea, ⟨hb, heb, hv⟩ => by
    by_cases hab : b = a
    · subst hab
      exact ⟨v, hv, by simp⟩
    · have heb' : E b (insert a s) := h s hs a b (Ne.symm hab) ha hb hea heb
      have hea' : E a (insert b s) := h s hs b a hab hb ha heb hea
      have ha' : a ∉ insert b s := by
        rw [Finset.mem_insert, not_or]
        exact ⟨Ne.symm hab, ha⟩
      obtain ⟨v', hv', hset⟩ := absorb h v (Reachable.insert hs hb heb) ha' hea' hv
      refine ⟨b :: v', ⟨?_, heb', ?_⟩, ?_⟩
      · rw [Finset.mem_insert, not_or]
        exact ⟨hab, hb⟩
      · rwa [Finset.insert_comm]
      · rw [List.toFinset_cons, List.toFinset_cons, Finset.insert_comm a b, hset,
          Finset.insert_comm]

/-- **The merge lemma.** Under local persistence, two legal
continuations from a reachable set merge: the first extends by a legal
word to the union of both. -/
theorem merge (h : LocallyPersistent E) :
    ∀ {s : Finset α} (u v : List α), Reachable E s → LegalFrom E s u → LegalFrom E s v →
      ∃ g, LegalFrom E s (u ++ g) ∧ (u ++ g).toFinset = u.toFinset ∪ v.toFinset
  | _, [], v, _, _, hv => ⟨v, by simpa using hv, by simp⟩
  | s, a :: u, v, hs, ⟨ha, hea, hu⟩, hv => by
    obtain ⟨v', hv', hset⟩ := absorb h v hs ha hea hv
    obtain ⟨g, hg, hset'⟩ := merge h u v' (Reachable.insert hs ha hea) hu hv'
    refine ⟨g, ⟨ha, hea, hg⟩, ?_⟩
    rw [List.cons_append, List.toFinset_cons, hset', List.toFinset_cons, ← Finset.union_insert,
      hset, Finset.union_insert, Finset.insert_union]

/-- **Union closure.** Under local persistence, reachable sets are
closed under union. -/
theorem reachable_union (h : LocallyPersistent E) (s t : Finset α) :
    Reachable E s → Reachable E t → Reachable E (s ∪ t) := by
  intro hs ht
  obtain ⟨u, hu, rfl⟩ := exists_legal_of_reachable hs
  obtain ⟨v, hv, rfl⟩ := exists_legal_of_reachable ht
  obtain ⟨g, hg, hset⟩ := merge h u v Reachable.empty hu hv
  have := reachable_of_legalFrom Reachable.empty hg
  rwa [Finset.union_empty, hset] at this

/-- The union-closed reachable family of a locally persistent gate. -/
def family (h : LocallyPersistent E) : UnionClosed α where
  Feasible := Reachable E
  union := reachable_union h

/-- The feasible sets of the family are the reachable sets. -/
theorem family_feasible (h : LocallyPersistent E) (s : Finset α) :
    (family h).Feasible s ↔ Reachable E s :=
  Iff.rfl

/-! ## Saturation and the language theorem -/

/-- **Saturation.** Under local persistence, at a reachable set a fresh
occurrence is enabled exactly when the extended set is reachable. -/
theorem enabled_iff (h : LocallyPersistent E) {s : Finset α} (hs : Reachable E s) {x : α}
    (hx : x ∉ s) : E x s ↔ Reachable E (insert x s) := by
  refine ⟨Reachable.insert hs hx, fun hxs => ?_⟩
  obtain ⟨u, hu, rfl⟩ := exists_legal_of_reachable hs
  obtain ⟨v, hv, hvs⟩ := exists_legal_of_reachable hxs
  obtain ⟨g, hg, hset⟩ := merge h u v Reachable.empty hu hv
  have hg' := ((legalFrom_append ∅ u g).mp hg).2
  rw [Finset.union_empty] at hg'
  rw [hvs] at hset
  cases g with
  | nil =>
    exfalso
    apply hx
    have hmem : x ∈ (u ++ []).toFinset := by
      rw [hset]
      exact Finset.mem_union_right _ (Finset.mem_insert_self x _)
    simpa using hmem
  | cons c g =>
    obtain ⟨hc, hec, -⟩ := hg'
    have hcmem : c ∈ u.toFinset ∪ insert x u.toFinset := by
      rw [← hset]
      simp
    have hcx : c = x := by
      rcases Finset.mem_union.mp hcmem with h1 | h1
      · exact absurd h1 hc
      · rcases Finset.mem_insert.mp h1 with h2 | h2
        · exact h2
        · exact absurd h2 hc
    rw [← hcx]
    exact hec

/-- **Legal words are the basic words**, from every reachable set. -/
theorem legalFrom_iff (h : LocallyPersistent E) :
    ∀ (s : Finset α) (w : List α), Reachable E s →
      (LegalFrom E s w ↔ BasicFrom (family h) s w)
  | _, [], _ => Iff.rfl
  | s, x :: v, hs => by
    show x ∉ s ∧ E x s ∧ LegalFrom E (insert x s) v ↔
      x ∉ s ∧ Reachable E (insert x s) ∧ BasicFrom (family h) (insert x s) v
    constructor
    · rintro ⟨hx, hen, hv⟩
      have hf := (enabled_iff h hs hx).mp hen
      exact ⟨hx, hf, (legalFrom_iff h _ v hf).mp hv⟩
    · rintro ⟨hx, hf, hv⟩
      exact ⟨hx, (enabled_iff h hs hx).mpr hf, (legalFrom_iff h _ v hf).mpr hv⟩

/-- **The language theorem.** Under local persistence, the legal words
at every length are exactly the basic words of the reachable family. -/
theorem legal_iff (h : LocallyPersistent E) (w : List α) :
    Legal E w ↔ Basic (family h) w :=
  legalFrom_iff h ∅ w Reachable.empty

/-- An antimatroid over a union-closed family: the empty set is
feasible and every nonempty feasible set loses some occurrence to a
feasible set. -/
def IsAntimatroid (F : UnionClosed α) : Prop :=
  F.Feasible ∅ ∧ ∀ s, F.Feasible s → s.Nonempty → ∃ x ∈ s, F.Feasible (s.erase x)

/-- The reachable family of a locally persistent gate is an
antimatroid. -/
theorem family_isAntimatroid (h : LocallyPersistent E) : IsAntimatroid (family h) :=
  ⟨Reachable.empty, fun _ hs hne => reachable_accessible hs hne⟩

/-- A basic word from a feasible set reaches a feasible set. -/
theorem feasible_of_basicFrom (F : UnionClosed α) :
    ∀ {s : Finset α} {w : List α}, F.Feasible s → BasicFrom F s w →
      F.Feasible (w.toFinset ∪ s)
  | _, [], hs, _ => by simpa using hs
  | s, x :: v, _, ⟨_, hf, hv⟩ => by
    have := feasible_of_basicFrom F hf hv
    rwa [List.toFinset_cons, Finset.insert_union, ← Finset.union_insert]

/-- **The converse.** If the legal words are the basic words of some
union-closed family, the gate is locally persistent. -/
theorem of_legal_iff (F : UnionClosed α) (hF : ∀ w, Legal E w ↔ Basic F w) :
    LocallyPersistent E := by
  intro s hs x y hxy hx hy hex hey
  obtain ⟨u, hu, rfl⟩ := exists_legal_of_reachable hs
  have hbu : Basic F u := (hF u).mp hu
  have step : ∀ z, z ∉ u.toFinset → E z u.toFinset → F.Feasible (insert z u.toFinset) := by
    intro z hz hez
    have hl : Legal E (u ++ [z]) := by
      unfold Legal
      rw [legalFrom_append, Finset.union_empty]
      exact ⟨hu, hz, hez, trivial⟩
    have hb := (hF _).mp hl
    unfold Basic at hb
    rw [basicFrom_iff_legalFrom, legalFrom_append, Finset.union_empty] at hb
    exact hb.2.2.1
  have hfx := step x hx hex
  have hfy := step y hy hey
  have hfxy : F.Feasible (insert y (insert x u.toFinset)) := by
    have := F.union _ _ hfx hfy
    rwa [Finset.union_insert, Finset.insert_union, Finset.union_self] at this
  have hb : Basic F (u ++ [x, y]) := by
    unfold Basic
    rw [basicFrom_iff_legalFrom, legalFrom_append, Finset.union_empty]
    refine ⟨(basicFrom_iff_legalFrom F ∅ u).mp hbu, hx, hfx, ?_, hfxy, trivial⟩
    rw [Finset.mem_insert, not_or]
    exact ⟨Ne.symm hxy, hy⟩
  have hl := (hF _).mpr hb
  unfold Legal at hl
  rw [legalFrom_append, Finset.union_empty] at hl
  exact hl.2.2.2.2.1

/-- **The criterion.** A gate is locally persistent exactly when its
legal words, at every length, are the basic words of an antimatroid. -/
theorem locallyPersistent_iff :
    LocallyPersistent E ↔ ∃ F : UnionClosed α, IsAntimatroid F ∧ ∀ w, Legal E w ↔ Basic F w :=
  ⟨fun h => ⟨family h, family_isAntimatroid h, legal_iff h⟩,
    fun ⟨F, _, hF⟩ => of_legal_iff F hF⟩

/-- Spanned sets of a family whose basic words are the legal words are
the reachable sets. -/
theorem reachable_iff_spanned (F : UnionClosed α) (hF : ∀ w, Legal E w ↔ Basic F w)
    (s : Finset α) : Reachable E s ↔ CanonicalWords.Spanned F s := by
  constructor
  · intro hs
    obtain ⟨w, hw, hws⟩ := exists_legal_of_reachable hs
    exact ⟨w, (hF w).mp hw, hws⟩
  · rintro ⟨w, hw, rfl⟩
    have := reachable_of_legalFrom Reachable.empty ((hF w).mpr hw)
    rwa [Finset.union_empty] at this

/-- **The antimatroid is the reachable family.** -/
theorem feasible_iff_reachable (F : UnionClosed α) (hA : IsAntimatroid F)
    (hF : ∀ w, Legal E w ↔ Basic F w) (s : Finset α) : F.Feasible s ↔ Reachable E s := by
  rw [reachable_iff_spanned F hF]
  constructor
  · intro hs
    induction hn : s.card generalizing s with
    | zero =>
      rw [Finset.card_eq_zero] at hn
      subst hn
      exact ⟨[], trivial, rfl⟩
    | succ n ih =>
      have hne : s.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x, hxs, hfe⟩ := hA.2 s hs hne
      have hcard : (s.erase x).card = n := by
        rw [Finset.card_erase_of_mem hxs]
        omega
      obtain ⟨w, hw, hws⟩ := ih (s.erase x) hfe hcard
      refine ⟨w ++ [x], ?_, ?_⟩
      · unfold Basic
        rw [basicFrom_iff_legalFrom, legalFrom_append, Finset.union_empty, hws]
        refine ⟨(basicFrom_iff_legalFrom F ∅ w).mp hw, Finset.notMem_erase x s, ?_, trivial⟩
        show F.Feasible (insert x (s.erase x))
        rwa [Finset.insert_erase hxs]
      · rw [List.toFinset_append, hws]
        ext y
        by_cases hyx : y = x
        · subst hyx
          simp [hxs]
        · simp [hyx]
  · rintro ⟨w, hw, rfl⟩
    have := feasible_of_basicFrom F hA.1 hw
    rwa [Finset.union_empty] at this

/-! ## Monotone gates and the continuation gate -/

/-- **Monotone gates are locally persistent.** Monotonicity is
sufficient and not necessary (`guard_locallyPersistent`,
`guard_not_mono`). -/
theorem monotone_locallyPersistent (G : MonotoneGate α) : LocallyPersistent G.Enabled :=
  fun s _ x y _ _ _ _ hey => G.mono y s (insert x s) (Finset.subset_insert x s) hey

/-- A monotone gate reaches the same sets under both readings. -/
theorem monotone_reachable_iff (G : MonotoneGate α) (s : Finset α) :
    G.Feasible s ↔ Reachable G.Enabled s := by
  constructor
  · intro hs
    induction hs with
    | empty => exact Reachable.empty
    | insert _ hx hen ih => exact Reachable.insert ih hx hen
  · intro hs
    induction hs with
    | empty => exact MonotoneGate.Feasible.empty
    | insert _ hx hen ih => exact MonotoneGate.Feasible.insert ih hx hen

/-- The continuation gate of a family: an occurrence is enabled at a
set when it extends some feasible subset to a feasible set. -/
def continuationGate (F : UnionClosed α) : MonotoneGate α where
  Enabled x s := ∃ A ⊆ s, F.Feasible A ∧ F.Feasible (insert x A)
  mono _ _ _ hst := fun ⟨A, hA, hf, hfx⟩ => ⟨A, hA.trans hst, hf, hfx⟩

/-- At a feasible set the continuation gate enables exactly the
feasible extensions. -/
theorem continuationGate_enabled_iff (F : UnionClosed α) {s : Finset α} (hs : F.Feasible s)
    (x : α) : (continuationGate F).Enabled x s ↔ F.Feasible (insert x s) := by
  constructor
  · rintro ⟨A, hA, -, hfx⟩
    have := F.union _ _ hs hfx
    rwa [Finset.union_insert, Finset.union_eq_left.mpr hA] at this
  · exact fun hf => ⟨s, subset_rfl, hs, hf⟩

/-- From a feasible set, the legal words of the continuation gate are
the basic words. -/
theorem continuationGate_legalFrom_iff (F : UnionClosed α) :
    ∀ (s : Finset α) (w : List α), F.Feasible s →
      (LegalFrom (continuationGate F).Enabled s w ↔ BasicFrom F s w)
  | _, [], _ => Iff.rfl
  | s, x :: v, hs => by
    show x ∉ s ∧ (continuationGate F).Enabled x s ∧
        LegalFrom (continuationGate F).Enabled (insert x s) v ↔
      x ∉ s ∧ F.Feasible (insert x s) ∧ BasicFrom F (insert x s) v
    constructor
    · rintro ⟨hx, hen, hv⟩
      have hf := (continuationGate_enabled_iff F hs x).mp hen
      exact ⟨hx, hf, (continuationGate_legalFrom_iff F _ v hf).mp hv⟩
    · rintro ⟨hx, hf, hv⟩
      exact ⟨hx, (continuationGate_enabled_iff F hs x).mpr hf,
        (continuationGate_legalFrom_iff F _ v hf).mpr hv⟩

/-- **The continuation gate.** A union-closed family with a feasible
empty set, every antimatroid in particular, has a monotone gate whose
legal words are its basic words. -/
theorem continuationGate_legal_iff (F : UnionClosed α) (h0 : F.Feasible ∅) (w : List α) :
    Legal (continuationGate F).Enabled w ↔ Basic F w :=
  continuationGate_legalFrom_iff F ∅ w h0

/-- **Monotone completeness.** Every locally persistent gate has a
monotone gate with the same legal words. -/
theorem exists_monotone_of_locallyPersistent (h : LocallyPersistent E) :
    ∃ G : MonotoneGate α, ∀ w, Legal G.Enabled w ↔ Legal E w :=
  ⟨continuationGate (family h), fun w =>
    (continuationGate_legal_iff (family h) Reachable.empty w).trans (legal_iff h w).symm⟩

/-- **Local persistence on an invariant.** A predicate that holds at
the empty set and is kept by enabled fresh steps contains every
reachable set, so local persistence on it suffices. -/
theorem of_invariant (I : Finset α → Prop) (h0 : I ∅)
    (hstep : ∀ s x, I s → x ∉ s → E x s → I (insert x s))
    (hlp : ∀ s, I s → ∀ x y, x ≠ y → x ∉ s → y ∉ s → E x s → E y s → E y (insert x s)) :
    LocallyPersistent E := by
  intro s hs
  apply hlp s
  induction hs with
  | empty => exact h0
  | insert _ hx hen ih => exact hstep _ _ ih hx hen

/-! ## Commitment

Under local persistence the sound commitment of `CanonicalWords`
applies to the legal words themselves. -/

section Commitment

variable [LinearOrder α] (h : LocallyPersistent E) [DecidablePred (family h).Feasible]

/-- The canonical word of a reachable set is legal. -/
theorem canon_legal {X : Finset α} (hX : Reachable E X) :
    Legal E (CanonicalWords.canon (family h) X) := by
  rw [legal_iff h]
  exact CanonicalWords.canon_basic (family h)
    ((reachable_iff_spanned (family h) (legal_iff h) X).mp hX)

/-- **Sound commitment for legal words.** Two legal words of a locally
persistent gate are joined by a path of basic transpositions exactly
when the canonical words of their executed sets agree. -/
theorem legal_connected_iff_canon_eq {u v : List α} (hu : Legal E u) (hv : Legal E v) :
    CanonicalWords.Connected (family h) u v ↔
      CanonicalWords.canon (family h) u.toFinset = CanonicalWords.canon (family h) v.toFinset :=
  CanonicalWords.connected_iff_canon_eq (family h) ((legal_iff h u).mp hu) ((legal_iff h v).mp hv)

end Commitment

/-- Every step of a path over the reachable family lands on a legal
word. -/
theorem step_legal (h : LocallyPersistent E) {w w' : List α} (s : Step (family h) w w') :
    Legal E w' :=
  (legal_iff h w').mpr s.2

/-- On a finite carrier the reachable family of a locally persistent
gate is an antimatroid in the sense of `FloorFamily`. -/
theorem reachableFamily_antimatroid [Fintype α] (h : LocallyPersistent E)
    [DecidablePred (Reachable E)] :
    FloorFamily.Antimatroid (Finset.univ.filter (Reachable E)) := by
  refine ⟨fun x hx hne => ?_, fun x hx y hy => ?_⟩
  · rw [Finset.mem_filter] at hx
    obtain ⟨e, he, hr⟩ := reachable_accessible hx.2 (Finset.nonempty_iff_ne_empty.mpr hne)
    exact ⟨e, he, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
  · rw [Finset.mem_filter] at hx hy ⊢
    exact ⟨Finset.mem_univ _, reachable_union h x y hx.2 hy.2⟩

/-! ## Exhibits

Letters are `Fin n`. Each criterion verdict is decided at carrier size;
reachability is witnessed by explicit steps or bounded by an invariant. -/

/-- **The exclusive-or gate fails the criterion.** At the reachable set
`{0}`, `1` and `2` are enabled; after `1`, `2` is not. -/
theorem xorGate_not_locallyPersistent : ¬LocallyPersistent xorGateEnabled := by
  intro h
  have hr : Reachable xorGateEnabled (insert 0 ∅) :=
    Reachable.insert Reachable.empty (Finset.notMem_empty 0) trivial
  have := h _ hr 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  revert this
  decide

/-- The reachable sets of the exclusive-or gate: every set but `{2}`. -/
theorem xorGate_reachable_iff (s : Finset (Fin 3)) :
    Reachable xorGateEnabled s ↔ s ≠ {2} := by
  constructor
  · intro hs
    induction hs with
    | empty => decide
    | @insert s x hs hx hen ih =>
      intro heq
      have hx2 : x = 2 := by
        have : x ∈ ({2} : Finset (Fin 3)) := heq ▸ Finset.mem_insert_self x s
        simpa using this
      subst hx2
      have hs0 : s = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro y hy
        have : y ∈ ({2} : Finset (Fin 3)) := heq ▸ Finset.mem_insert_of_mem hy
        rw [Finset.mem_singleton] at this
        subst this
        exact hx hy
      subst hs0
      revert hen
      decide
  · intro hs
    have r0 : Reachable xorGateEnabled {0} := by
      have := Reachable.insert (E := xorGateEnabled) Reachable.empty (Finset.notMem_empty 0) trivial
      simpa using this
    have r1 : Reachable xorGateEnabled {1} := by
      have := Reachable.insert (E := xorGateEnabled) Reachable.empty (Finset.notMem_empty 1) trivial
      simpa using this
    have r01 : Reachable xorGateEnabled {0, 1} :=
      Reachable.insert r1 (by decide) trivial
    have r02 : Reachable xorGateEnabled {2, 0} :=
      Reachable.insert r0 (by decide) (by decide)
    have r12 : Reachable xorGateEnabled {2, 1} :=
      Reachable.insert r1 (by decide) (by decide)
    have r012 : Reachable xorGateEnabled {1, 2, 0} :=
      Reachable.insert r02 (by decide) trivial
    have key : ∀ s : Finset (Fin 3), s ≠ {2} → s = ∅ ∨ s = {0} ∨ s = {1} ∨ s = {0, 1} ∨
        s = {2, 0} ∨ s = {2, 1} ∨ s = {1, 2, 0} := by
      decide
    rcases key s hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Reachable.empty
    · exact r0
    · exact r1
    · exact r01
    · exact r02
    · exact r12
    · exact r012

/-- The reachable family of the exclusive-or gate. -/
def xorFamily : UnionClosed (Fin 3) where
  Feasible := Reachable xorGateEnabled
  union s t hs ht := by
    rw [xorGate_reachable_iff] at hs ht ⊢
    revert hs ht
    revert s t
    decide

/-- **The family certifies the family only.** The exclusive-or
reachable family is an antimatroid, and `[0, 1, 2]` is one of its basic
words that the gate rejects. -/
theorem xorFamily_word :
    IsAntimatroid xorFamily ∧ Basic xorFamily [0, 1, 2] ∧ ¬Legal xorGateEnabled [0, 1, 2] := by
  refine ⟨⟨Reachable.empty, fun _ hs hne => reachable_accessible hs hne⟩, ?_, by decide⟩
  show BasicFrom xorFamily ∅ [0, 1, 2]
  simp only [basicFrom_cons]
  show _ ∧ Reachable xorGateEnabled _ ∧ _ ∧ Reachable xorGateEnabled _ ∧ _ ∧
    Reachable xorGateEnabled _ ∧ True
  simp only [xorGate_reachable_iff]
  decide

/-- A two-letter fence read early: the reader `0` must not see the
receipt `1`. -/
def earlyFenceEnabled : Fin 2 → Finset (Fin 2) → Prop
  | 0, s => 1 ∉ s
  | _, _ => True

instance : ∀ x s, Decidable (earlyFenceEnabled x s)
  | 0, s => inferInstanceAs (Decidable (1 ∉ s))
  | 1, _ => inferInstanceAs (Decidable True)

/-- **The early-read fence fails the criterion.** At the empty set both
letters are enabled; after the receipt, the reader is not. -/
theorem earlyFence_not_locallyPersistent : ¬LocallyPersistent earlyFenceEnabled := by
  intro h
  have := h ∅ Reachable.empty 1 0 (by decide) (by decide) (by decide) (by decide) (by decide)
  revert this
  decide

/-- Every set of the early-read fence is reachable, yet the word with
the receipt first is not legal. -/
theorem earlyFence_words :
    (∀ s, Reachable earlyFenceEnabled s) ∧ Legal earlyFenceEnabled [0, 1] ∧
      Legal earlyFenceEnabled [1] ∧ ¬Legal earlyFenceEnabled [1, 0] := by
  refine ⟨fun s => ?_, by decide, by decide, by decide⟩
  have r0 : Reachable earlyFenceEnabled {0} := by
    have := Reachable.insert (E := earlyFenceEnabled) Reachable.empty (Finset.notMem_empty 0)
      (by decide)
    simpa using this
  have r1 : Reachable earlyFenceEnabled {1} := by
    have := Reachable.insert (E := earlyFenceEnabled) Reachable.empty (Finset.notMem_empty 1)
      trivial
    simpa using this
  have r01 : Reachable earlyFenceEnabled {1, 0} := Reachable.insert r0 (by decide) trivial
  have key : ∀ s : Finset (Fin 2), s = ∅ ∨ s = {0} ∨ s = {1} ∨ s = {1, 0} := by decide
  rcases key s with rfl | rfl | rfl | rfl
  · exact Reachable.empty
  · exact r0
  · exact r1
  · exact r01

/-- The same fence read late: the receipt `1` waits for the reader
`0`. -/
def lateFenceEnabled : Fin 2 → Finset (Fin 2) → Prop
  | 1, s => 0 ∈ s
  | _, _ => True

instance : ∀ x s, Decidable (lateFenceEnabled x s)
  | 1, s => inferInstanceAs (Decidable (0 ∈ s))
  | 0, _ => inferInstanceAs (Decidable True)

/-- The late-read fence is monotone. -/
theorem lateFence_mono : ∀ (x : Fin 2) (s t : Finset (Fin 2)), s ⊆ t →
    lateFenceEnabled x s → lateFenceEnabled x t := by
  decide

/-- The late-read fence. -/
def lateFence : MonotoneGate (Fin 2) := ⟨lateFenceEnabled, lateFence_mono⟩

/-- **The late-read fence passes the criterion**, by monotonicity. -/
theorem lateFence_locallyPersistent : LocallyPersistent lateFenceEnabled :=
  monotone_locallyPersistent lateFence

/-- The late-read language is the chain `ε`, `0`, `0 1`. -/
theorem lateFence_words :
    Legal lateFenceEnabled [0] ∧ Legal lateFenceEnabled [0, 1] ∧
      ¬Legal lateFenceEnabled [1] ∧ ¬Legal lateFenceEnabled [1, 0] := by
  decide

/-- A guard with a negative literal: `0` is free, `1` requires `0`,
and `2` reads `¬1 ∨ 0`. -/
def guardEnabled : Fin 3 → Finset (Fin 3) → Prop
  | 1, s => 0 ∈ s
  | 2, s => 1 ∉ s ∨ 0 ∈ s
  | _, _ => True

instance : ∀ x s, Decidable (guardEnabled x s)
  | 1, s => inferInstanceAs (Decidable (0 ∈ s))
  | 2, s => inferInstanceAs (Decidable (1 ∉ s ∨ 0 ∈ s))
  | 0, _ => inferInstanceAs (Decidable True)

/-- The guard is not monotone: `2` is enabled at the empty set and not
at `{1}`. -/
theorem guard_not_mono :
    ¬∀ (x : Fin 3) (s t : Finset (Fin 3)), s ⊆ t → guardEnabled x s → guardEnabled x t := by
  decide

/-- The guard's invariant: a set that holds `1` holds `0`. The sets
where the guard of `2` is false, `{1}` and `{1, 2}`, violate it. -/
def guardInvariant (s : Finset (Fin 3)) : Prop := 1 ∈ s → 0 ∈ s

instance : DecidablePred guardInvariant := fun s => inferInstanceAs (Decidable (1 ∈ s → 0 ∈ s))

/-- **A negative literal can pass.** The guard is locally persistent:
every reachable set satisfies the invariant, and on the invariant the
criterion is decided. -/
theorem guard_locallyPersistent : LocallyPersistent guardEnabled :=
  of_invariant guardInvariant (by decide) (by decide) (by decide)

/-- Of the six orders, exactly the three with `0` before `1` are legal,
as in the poset with `0` below `1` and `2` free. -/
theorem guard_words :
    Legal guardEnabled [0, 1, 2] ∧ Legal guardEnabled [0, 2, 1] ∧
      Legal guardEnabled [2, 0, 1] ∧ ¬Legal guardEnabled [1, 0, 2] ∧
      ¬Legal guardEnabled [1, 2, 0] ∧ ¬Legal guardEnabled [2, 1, 0] := by
  decide

end LocalPersistence

/-! ## Axiom footprints -/

/-- info: 'MinervaOrder.LocalPersistence.legalFrom_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.LocalPersistence.legalFrom_cons

/-- info: 'MinervaOrder.LocalPersistence.legalFrom_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.LocalPersistence.legalFrom_append

/-- info: 'MinervaOrder.LocalPersistence.basicFrom_iff_legalFrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.LocalPersistence.basicFrom_iff_legalFrom

/-- info: 'MinervaOrder.LocalPersistence.legalFrom_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.LocalPersistence.legalFrom_nodup

/-- info: 'MinervaOrder.LocalPersistence.reachable_of_legalFrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.LocalPersistence.reachable_of_legalFrom

/-- info: 'MinervaOrder.LocalPersistence.exists_legal_of_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.LocalPersistence.exists_legal_of_reachable

/-- info: 'MinervaOrder.LocalPersistence.reachable_accessible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.LocalPersistence.reachable_accessible

/-- info: 'MinervaOrder.LocalPersistence.absorb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.LocalPersistence.absorb

/-- info: 'MinervaOrder.LocalPersistence.merge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.LocalPersistence.merge

/-- info: 'MinervaOrder.LocalPersistence.reachable_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.LocalPersistence.reachable_union

/-- info: 'MinervaOrder.LocalPersistence.family_feasible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.LocalPersistence.family_feasible

/-- info: 'MinervaOrder.LocalPersistence.enabled_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.LocalPersistence.enabled_iff

/-- info: 'MinervaOrder.LocalPersistence.legalFrom_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.LocalPersistence.legalFrom_iff

/-- info: 'MinervaOrder.LocalPersistence.legal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.LocalPersistence.legal_iff

/-- info: 'MinervaOrder.LocalPersistence.family_isAntimatroid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.LocalPersistence.family_isAntimatroid

/-- info: 'MinervaOrder.LocalPersistence.feasible_of_basicFrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.LocalPersistence.feasible_of_basicFrom

/-- info: 'MinervaOrder.LocalPersistence.of_legal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.LocalPersistence.of_legal_iff

/-- info: 'MinervaOrder.LocalPersistence.locallyPersistent_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.LocalPersistence.locallyPersistent_iff

/-- info: 'MinervaOrder.LocalPersistence.reachable_iff_spanned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.LocalPersistence.reachable_iff_spanned

/-- info: 'MinervaOrder.LocalPersistence.feasible_iff_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.LocalPersistence.feasible_iff_reachable

/-- info: 'MinervaOrder.LocalPersistence.monotone_locallyPersistent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.LocalPersistence.monotone_locallyPersistent

/-- info: 'MinervaOrder.LocalPersistence.monotone_reachable_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.LocalPersistence.monotone_reachable_iff

/-- info: 'MinervaOrder.LocalPersistence.continuationGate_enabled_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.LocalPersistence.continuationGate_enabled_iff

/-- info: 'MinervaOrder.LocalPersistence.continuationGate_legalFrom_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.LocalPersistence.continuationGate_legalFrom_iff

/-- info: 'MinervaOrder.LocalPersistence.continuationGate_legal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.LocalPersistence.continuationGate_legal_iff

/-- info: 'MinervaOrder.LocalPersistence.exists_monotone_of_locallyPersistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.LocalPersistence.exists_monotone_of_locallyPersistent

/-- info: 'MinervaOrder.LocalPersistence.of_invariant' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.LocalPersistence.of_invariant

/-- info: 'MinervaOrder.LocalPersistence.canon_legal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.LocalPersistence.canon_legal

/-- info: 'MinervaOrder.LocalPersistence.legal_connected_iff_canon_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.LocalPersistence.legal_connected_iff_canon_eq

/-- info: 'MinervaOrder.LocalPersistence.step_legal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.LocalPersistence.step_legal

/-- info: 'MinervaOrder.LocalPersistence.reachableFamily_antimatroid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.LocalPersistence.reachableFamily_antimatroid

/-- info: 'MinervaOrder.LocalPersistence.xorGate_not_locallyPersistent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.LocalPersistence.xorGate_not_locallyPersistent

/-- info: 'MinervaOrder.LocalPersistence.xorGate_reachable_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.LocalPersistence.xorGate_reachable_iff

/-- info: 'MinervaOrder.LocalPersistence.xorFamily_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.LocalPersistence.xorFamily_word

/-- info: 'MinervaOrder.LocalPersistence.earlyFence_not_locallyPersistent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.LocalPersistence.earlyFence_not_locallyPersistent

/-- info: 'MinervaOrder.LocalPersistence.earlyFence_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.LocalPersistence.earlyFence_words

/-- info: 'MinervaOrder.LocalPersistence.lateFence_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.LocalPersistence.lateFence_mono

/-- info: 'MinervaOrder.LocalPersistence.lateFence_locallyPersistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.LocalPersistence.lateFence_locallyPersistent

/-- info: 'MinervaOrder.LocalPersistence.lateFence_words' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.LocalPersistence.lateFence_words

/-- info: 'MinervaOrder.LocalPersistence.guard_not_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.LocalPersistence.guard_not_mono

/-- info: 'MinervaOrder.LocalPersistence.guard_locallyPersistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.LocalPersistence.guard_locallyPersistent

/-- info: 'MinervaOrder.LocalPersistence.guard_words' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.LocalPersistence.guard_words
end MinervaOrder
