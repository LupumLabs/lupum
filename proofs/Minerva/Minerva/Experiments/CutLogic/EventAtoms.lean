import Minerva.Experiments.CutLogic.Antimatroids
import Minerva.Experiments.CutLogic.WeakExcludedMiddle

/-!
# Event-occurrence atoms

The question. An implementation supplies atoms built from `occ(e)`, "event `e` has occurred".
Which formulas are forced under such valuations, and is that set closed under substitution? The
brief claims that `¬¬p` is valid on cut frames under event atoms while its instance `¬¬¬q` is
not; that at the root of a cut frame the event valuations are exactly the up-sets that contain
the complete cut and omit the empty one; and that the atomic split law
`SplitAt = (p → q ∨ r) → (p → q) ∨ (p → r)` holds under conjunctive atoms on cut frames and
fails on `A0`. The statements proved are listed below with their exact hypotheses.

What the module owns:

* the regimes, for any frame whose worlds carry event sets (`content`): `occOf content S`, the
  worlds containing every event of `S`; `ConjOf` (V-conj), a nonempty conjunction `occ(S)`; and
  `EventOf` (V-event), a nonempty disjunction of nonempty conjunctions. `ValidUnder R φ`:
  every model whose atoms denote `R`-admitted up-sets forces `φ` everywhere;
* `forces_negneg_of_cofinal`: a formula true at some future of every world has its double
  negation forced everywhere. Hence `¬¬p` for an atom `p` is valid under V-event on the cut
  frame of every preorder, finite or not (`negneg_validUnder_cuts`), on the frame of every
  union-closed family whose union contains every event of the type
  (`negneg_validUnder_feasible`), and on the finite cuts of every preorder whose events have
  finitely many predecessors (`negneg_validUnder_finiteCuts`);
* `negnegneg_not_validUnder_cuts`: on the cut frame of any preorder with at least one event `e`,
  `¬¬¬q` is not valid under V-event; the countermodel makes every atom `occ(e)` and refutes
  `¬¬¬q` at the empty cut. So over a nonempty atom type the event-valid set of F1
  (`eventCutLogic`) is not closed under substitution (`eventCutLogic_not_subst_closed`);
* `eventOf_cuts_iff`: over a finite poset, a set of cuts is a V-event valuation exactly when it
  is an up-set that contains the complete cut and omits the empty cut;
* `split φ ψ χ = (φ → ψ ∨ χ) → (φ → ψ) ∨ (φ → χ)`, and `OrFree φ`: `φ` is built from atoms,
  `⊥`, conjunction and implication. `forces_split_of_least`: if the futures of `w` forcing `φ`
  have a least element whenever they are nonempty (`LeastFuture`), then `φ → ψ ∨ χ` at `w`
  gives `(φ → ψ) ∨ (φ → χ)` at `w`; with this at every world, `split φ ψ χ` is forced
  everywhere (`forces_split`);
* principal truth sets: if every atom denotes some `occ(S)`, a formula without disjunction
  denotes in `J(E)` the empty set or the cuts above one cut (`truthSet_cuts_of_orFree`), and in
  `J(E) - {E}` the proper cuts above one cut, possibly none (`truthSet_punctured_of_orFree`),
  for every preorder `E`; the implication case uses `d ≤ X ⊔ c ↔ down(d - c) ≤ X`
  (`le_sup_iff_lowerClosure_sdiff_le`). Such truth sets give least futures
  (`leastFuture_of_principal`, `leastFuture_of_principal_punctured`), so under V-conj the split
  of a formula without disjunction is valid on `J(E)` and on `J(E) - {E}` for arbitrary `ψ`, `χ`
  (`split_validUnder_cuts`, `split_validUnder_punctured`, `split_mem_conjCutLogic`). The atomic
  split law `SplitAt` is the case of an atom (`splitAt_validUnder_cuts`,
  `splitAt_validUnder_punctured`);
* `split_or_not_validUnder_conj_cuts`: the disjunction matters. For distinct atoms `p`, `q`, the
  split of `p ∨ q` into `p` and `q` is not valid under V-conj on `J(E)` whenever `E` has two
  incomparable events, with `p = occ(a)`, `q = occ(b)`. Its instance on two independent events,
  the fewest events with an incomparable pair, is `split_or_not_validUnder_conj_pair`, and the
  class statement is `split_or_not_mem_conjCutLogic`;
* `a0_refutes_splitAt`: in `A0` at the empty cut, `p = occ(e)`, `q = occ(a)`, `r = occ(b)`
  refute `SplitAt` (`decide`); so for three pairwise distinct atoms, V-conj separates F1 from
  F2 (`splitAt_mem_conjCutLogic`, `splitAt_not_mem_conjAntimatroidLogic`);
* `splitAt_not_validUnder_event_cuts`: for three pairwise distinct atoms `p`, `q`, `r`,
  `SplitAt` is not valid under V-event on `J(E)` whenever `E` has two incomparable events `a`,
  `b`. The theorem requires the atoms to be pairwise distinct; with `p = q`, for instance, the
  consequent contains `p → p`. The countermodel takes `p = occ(a) ∨ occ(b)`, `q = occ(a)`,
  `r = occ(b)`; two independent events are the case the brief names.

Non-claims. The regimes constrain every atom of a model. Excluding constants on the futures of
a cut, and empty conjunctions or disjunctions, are not compared here; `ConjOf` and `EventOf`
are the brief's nonempty forms.
-/

namespace Minerva.Experiments.CutLogic

open MinervaOrder.Intuitionistic MinervaOrder.FloorFamily

universe u v a

variable {Atom : Type a}

section Regimes

variable {W : Type u} [Preorder W] {E : Type v}

/-- The worlds whose events include `S`: the conjunction of `occ(e)` for `e ∈ S`. -/
def occOf (content : W → Set E) (S : Finset E) : Set W := {w | ↑S ⊆ content w}

/-- V-conj: a nonempty conjunction of event atoms. -/
def ConjOf (content : W → Set E) (U : Set W) : Prop :=
  ∃ S : Finset E, S.Nonempty ∧ U = occOf content S

/-- V-event: a nonempty disjunction of nonempty conjunctions of event atoms. -/
def EventOf (content : W → Set E) (U : Set W) : Prop :=
  ∃ D : Finset (Finset E), D.Nonempty ∧ (∀ S ∈ D, S.Nonempty) ∧
    U = {w | ∃ S ∈ D, ↑S ⊆ content w}

variable (W) in
/-- `φ` is forced everywhere in every model whose atoms denote admitted sets. -/
def ValidUnder (admitted : Set W → Prop) (φ : Formula Atom) : Prop :=
  ∀ M : Model W Atom, (∀ a, admitted (truthSet M (.atom a))) → ∀ w, M.Forces w φ

/-- A formula true at some future of every world has its double negation forced everywhere. -/
theorem forces_negneg_of_cofinal (M : Model W Atom) {φ : Formula Atom}
    (cofinal : ∀ u : W, ∃ v, u ≤ v ∧ M.Forces v φ) (w : W) : M.Forces w φ.neg.neg := by
  intro u _ negated
  obtain ⟨v, uv, forced⟩ := cofinal u
  exact negated v uv forced

end Regimes

section DoubleNegation

/-- Under event atoms, `¬¬p` is valid on the cut frame `J(E)` of every preorder `E`. -/
theorem negneg_validUnder_cuts (E : Type u) [Preorder E] (p : Atom) :
    ValidUnder (LowerSet E) (EventOf ((↑) : LowerSet E → Set E)) (Formula.atom p).neg.neg := by
  intro M admitted w
  obtain ⟨D, ⟨S, member⟩, -, equal⟩ := admitted p
  refine forces_negneg_of_cofinal M (fun u => ⟨⊤, le_top, ?_⟩) w
  change ⊤ ∈ truthSet M (.atom p)
  rw [equal]
  exact ⟨S, member, by simp⟩

/-- Under event atoms, `¬¬p` is valid on the frame of every union-closed family whose union
contains every event of the type. -/
theorem negneg_validUnder_feasible {α : Type u} [DecidableEq α] {A : Family α}
    (union : UnionClosed A) (all : ∀ x, x ∈ carrier A) (p : Atom) :
    ValidUnder (Feasible A) (EventOf fun X : Feasible A => (X.1 : Set α))
      (Formula.atom p).neg.neg := by
  intro M admitted w
  obtain ⟨D, ⟨S, member⟩, -, equal⟩ := admitted p
  have top : carrier A ∈ A := carrier_mem union ⟨w.1, w.2⟩
  refine forces_negneg_of_cofinal M (fun u => ⟨⟨carrier A, top⟩, feasible_le_carrier u, ?_⟩) w
  change _ ∈ truthSet M (.atom p)
  rw [equal]
  exact ⟨S, member, fun x _ => Finset.mem_coe.mpr (all x)⟩

/-- Under event atoms, `¬¬p` is valid on the finite cuts of every preorder whose events have
finitely many predecessors: some finite extension of every finite cut makes `p` true. -/
theorem negneg_validUnder_finiteCuts (E : Type u) [Preorder E]
    (finite : ∀ e : E, (Set.Iic e).Finite) (p : Atom) :
    ValidUnder (FiniteCuts E) (EventOf fun X : FiniteCuts E => (X.1 : Set E))
      (Formula.atom p).neg.neg := by
  intro M admitted w
  obtain ⟨D, ⟨S, member⟩, -, equal⟩ := admitted p
  refine forces_negneg_of_cofinal M (fun u => ?_) w
  have closure : (lowerClosure (S : Set E) : Set E).Finite := by
    rw [coe_lowerClosure]
    exact S.finite_toSet.biUnion fun e _ => finite e
  refine ⟨⟨u.1 ⊔ lowerClosure (S : Set E), ?_⟩, le_sup_left (a := u.1), ?_⟩
  · rw [LowerSet.coe_sup]
    exact u.2.union closure
  · change _ ∈ truthSet M (.atom p)
    rw [equal]
    exact ⟨S, member, subset_lowerClosure.trans (LowerSet.coe_subset_coe.mpr le_sup_right)⟩

/-- On the cut frame of a preorder with an event `e`, `¬¬¬q` is not valid under event atoms:
the countermodel makes every atom `occ(e)`, and `¬¬¬q` fails at the empty cut, where `¬¬q`
holds. -/
theorem negnegneg_not_validUnder_cuts {E : Type u} [Preorder E] (e : E) (q : Atom) :
    ¬ValidUnder (LowerSet E) (EventOf ((↑) : LowerSet E → Set E)) (Formula.atom q).neg.neg.neg := by
  intro valid
  let M : Model (LowerSet E) Atom :=
    modelOf (fun _ => occOf (↑) {e}) fun _ X Y below member =>
      member.trans (LowerSet.coe_subset_coe.mpr below)
  have admitted : ∀ a, EventOf ((↑) : LowerSet E → Set E) (truthSet M (.atom a)) := by
    intro a
    refine ⟨{{e}}, ⟨{e}, by simp⟩, by simp, ?_⟩
    ext X
    simp [mem_truthSet, M, modelOf_forces_atom, occOf]
  have top : M.Forces ⊤ (.atom q) := by simp [M, modelOf_forces_atom, occOf]
  exact valid M admitted ⊥ ⊥ le_rfl
    (forces_negneg_of_cofinal M (fun u => ⟨⊤, le_top, top⟩) ⊥)

variable (Atom) in
/-- `Val_V-event(F1)`: the formulas valid under event atoms on the cut frame of every finite
poset. -/
def eventCutLogic : Set (Formula Atom) :=
  {φ | ∀ (E : Type) [PartialOrder E] [Finite E],
    ValidUnder (LowerSet E) (EventOf ((↑) : LowerSet E → Set E)) φ}

theorem negneg_mem_eventCutLogic (p : Atom) : (Formula.atom p).neg.neg ∈ eventCutLogic Atom :=
  fun E _ _ => negneg_validUnder_cuts E p

/-- For any atom `p`, the event-valid set of F1 is not closed under substitution: `¬¬p` is in
it and its instance `¬¬¬p` is refuted on the one-event history. -/
theorem eventCutLogic_not_subst_closed (p : Atom) :
    ¬∀ (φ : Formula Atom) (σ : Atom → Formula Atom), φ ∈ eventCutLogic Atom →
      substitute σ φ ∈ eventCutLogic Atom := by
  intro closed
  have instance_mem := closed _ (fun _ => (Formula.atom p).neg) (negneg_mem_eventCutLogic p)
  exact negnegneg_not_validUnder_cuts (0 : Fin 1) p (instance_mem (Fin 1))

end DoubleNegation

section Characterization

variable {E : Type u} [PartialOrder E] [Finite E]

/-- Over a finite poset, a set of cuts is a V-event valuation exactly when it is an up-set that
contains the complete cut and omits the empty cut. -/
theorem eventOf_cuts_iff {U : Set (LowerSet E)} :
    EventOf ((↑) : LowerSet E → Set E) U ↔ IsUpperSet U ∧ ⊤ ∈ U ∧ ⊥ ∉ U := by
  classical
  haveI := Fintype.ofFinite E
  constructor
  · rintro ⟨D, ⟨S, member⟩, nonempty, rfl⟩
    refine ⟨fun X Y below ⟨T, mem, sub⟩ => ⟨T, mem, sub.trans below⟩, ⟨S, member, by simp⟩, ?_⟩
    rintro ⟨T, mem, sub⟩
    obtain ⟨x, hx⟩ := nonempty T mem
    simpa using sub hx
  · rintro ⟨upper, top, bot⟩
    let events : LowerSet E → Finset E := fun X => Finset.univ.filter (· ∈ X)
    have coe_events : ∀ X, ((events X : Finset E) : Set E) = X := fun X => by
      ext e
      simp [events]
    refine ⟨(Set.toFinite U).toFinset.image events, ⟨events ⊤, ?_⟩, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨⊤, (Set.toFinite U).mem_toFinset.mpr top, rfl⟩
    · intro S member
      obtain ⟨X, inU, rfl⟩ := Finset.mem_image.mp member
      rw [← Finset.coe_nonempty, coe_events, Set.nonempty_iff_ne_empty]
      intro empty
      have isBot : X = ⊥ := SetLike.coe_injective (empty.trans LowerSet.coe_bot.symm)
      exact bot (isBot ▸ (Set.toFinite U).mem_toFinset.mp inU)
    · ext Y
      constructor
      · intro inU
        exact ⟨events Y, Finset.mem_image.mpr ⟨Y, (Set.toFinite U).mem_toFinset.mpr inU, rfl⟩,
          (coe_events Y).le⟩
      · rintro ⟨S, member, sub⟩
        obtain ⟨X, inU, rfl⟩ := Finset.mem_image.mp member
        rw [coe_events] at sub
        exact upper (LowerSet.coe_subset_coe.mp sub) ((Set.toFinite U).mem_toFinset.mp inU)

end Characterization

section Split

/-- The split of an antecedent: `(φ → ψ ∨ χ) → (φ → ψ) ∨ (φ → χ)`. -/
def split (φ ψ χ : Formula Atom) : Formula Atom :=
  .imp (.imp φ (.or ψ χ)) (.or (.imp φ ψ) (.imp φ χ))

/-- Formulas without disjunction: atoms, `⊥`, conjunction and implication. -/
inductive OrFree : Formula Atom → Prop
  | atom (a : Atom) : OrFree (.atom a)
  | bot : OrFree .bot
  | and {φ ψ : Formula Atom} : OrFree φ → OrFree ψ → OrFree (.and φ ψ)
  | imp {φ ψ : Formula Atom} : OrFree φ → OrFree ψ → OrFree (.imp φ ψ)

variable {W : Type u} [Preorder W]

/-- The futures of `w` that force `φ` have a least element when they are nonempty. -/
def LeastFuture (M : Model W Atom) (φ : Formula Atom) (w : W) : Prop :=
  ∀ v, w ≤ v → M.Forces v φ →
    ∃ c, w ≤ c ∧ M.Forces c φ ∧ ∀ v', w ≤ v' → M.Forces v' φ → c ≤ v'

/-- At a world with a least `φ`-future, `φ → ψ ∨ χ` gives `(φ → ψ) ∨ (φ → χ)`. -/
theorem forces_split_of_least (M : Model W Atom) {φ : Formula Atom} {w : W}
    (least : LeastFuture M φ w) {ψ χ : Formula Atom} (premise : M.Forces w (.imp φ (.or ψ χ))) :
    M.Forces w (.or (.imp φ ψ) (.imp φ χ)) := by
  classical
  by_cases some : ∃ v, w ≤ v ∧ M.Forces v φ
  · obtain ⟨v, wv, forced⟩ := some
    obtain ⟨c, wc, atC, below⟩ := least v wv forced
    rcases premise c wc atC with left | right
    · exact Or.inl fun v' wv' at' => M.forces_mono ψ (below v' wv' at') left
    · exact Or.inr fun v' wv' at' => M.forces_mono χ (below v' wv' at') right
  · exact Or.inl fun v wv forced => absurd ⟨v, wv, forced⟩ some

/-- The split of `φ` is forced everywhere when every world has a least `φ`-future. -/
theorem forces_split (M : Model W Atom) {φ : Formula Atom} (least : ∀ w, LeastFuture M φ w)
    (ψ χ : Formula Atom) (w : W) : M.Forces w (split φ ψ χ) :=
  fun v _ premise => forces_split_of_least M (least v) premise

variable {E : Type u} [Preorder E]

/-- `d ⊆ X ∪ c` exactly when the events of `d` outside `c` lie in `X`. -/
theorem le_sup_iff_lowerClosure_sdiff_le {c d X : LowerSet E} :
    d ≤ X ⊔ c ↔ lowerClosure ((d : Set E) \ c) ≤ X := by
  rw [lowerClosure_le]
  constructor
  · rintro below e ⟨inD, notC⟩
    rcases LowerSet.mem_sup_iff.mp (below inD) with inX | inC
    · exact inX
    · exact absurd inC notC
  · intro sub e inD
    by_cases inC : e ∈ c
    · exact LowerSet.mem_sup_iff.mpr (Or.inr inC)
    · exact LowerSet.mem_sup_iff.mpr (Or.inl (sub ⟨inD, inC⟩))

/-- In `J(E)`, if every atom denotes some `occ(S)`, a formula without disjunction denotes the
empty set or the cuts above one cut. -/
theorem truthSet_cuts_of_orFree (M : Model (LowerSet E) Atom)
    (atoms : ∀ a, ∃ S : Finset E, truthSet M (.atom a) = occOf (↑) S) {φ : Formula Atom}
    (orFree : OrFree φ) : truthSet M φ = ∅ ∨ ∃ c, truthSet M φ = Set.Ici c := by
  have mem : ∀ {ψ : Formula Atom} {U : Set (LowerSet E)}, truthSet M ψ = U →
      ∀ X, M.Forces X ψ ↔ X ∈ U := fun equal X => by rw [← equal, mem_truthSet]
  induction orFree with
  | atom a =>
    obtain ⟨S, equal⟩ := atoms a
    refine Or.inr ⟨lowerClosure (S : Set E), Set.ext fun X => ?_⟩
    rw [equal]
    exact lowerClosure_le.symm
  | bot => exact Or.inl (Set.ext fun X => mem_truthSet)
  | and _ _ ihφ ihψ =>
    rcases ihφ with emptyφ | ⟨c, eqφ⟩
    · exact Or.inl (Set.ext fun X => iff_of_false
        (fun forced => (mem emptyφ X).mp (mem_truthSet.mp forced).1) id)
    rcases ihψ with emptyψ | ⟨d, eqψ⟩
    · exact Or.inl (Set.ext fun X => iff_of_false
        (fun forced => (mem emptyψ X).mp (mem_truthSet.mp forced).2) id)
    refine Or.inr ⟨c ⊔ d, Set.ext fun X => ?_⟩
    rw [mem_truthSet, Set.mem_Ici, sup_le_iff]
    exact and_congr (mem eqφ X) (mem eqψ X)
  | imp _ _ ihφ ihψ =>
    rcases ihφ with emptyφ | ⟨c, eqφ⟩
    · refine Or.inr ⟨⊥, Set.ext fun X => ?_⟩
      rw [mem_truthSet]
      exact iff_of_true (fun v _ forced => absurd ((mem emptyφ v).mp forced) id)
        (Set.mem_Ici.mpr bot_le)
    rcases ihψ with emptyψ | ⟨d, eqψ⟩
    · refine Or.inl (Set.ext fun X => ?_)
      rw [mem_truthSet]
      refine iff_of_false (fun forced => ?_) id
      exact (mem emptyψ _).mp
        (forced (X ⊔ c) le_sup_left ((mem eqφ _).mpr (Set.mem_Ici.mpr le_sup_right)))
    refine Or.inr ⟨lowerClosure ((d : Set E) \ c), Set.ext fun X => ?_⟩
    rw [mem_truthSet, Set.mem_Ici, ← le_sup_iff_lowerClosure_sdiff_le]
    constructor
    · exact fun forced => (mem eqψ _).mp
        (forced (X ⊔ c) le_sup_left ((mem eqφ _).mpr (Set.mem_Ici.mpr le_sup_right)))
    · exact fun below v Xv forced => (mem eqψ v).mpr
        (below.trans (sup_le Xv ((mem eqφ v).mp forced)))

/-- In `J(E)`, a truth set that is empty or principal gives every world a least future. -/
theorem leastFuture_of_principal (M : Model (LowerSet E) Atom) {φ : Formula Atom}
    (principal : truthSet M φ = ∅ ∨ ∃ c, truthSet M φ = Set.Ici c) (w : LowerSet E) :
    LeastFuture M φ w := by
  intro v _ forced
  rcases principal with empty | ⟨c, equal⟩
  · exact absurd (mem_truthSet.mpr forced) (empty ▸ Set.notMem_empty v)
  have mem : ∀ X, M.Forces X φ ↔ c ≤ X := fun X => by
    rw [← mem_truthSet, equal]
    rfl
  exact ⟨w ⊔ c, le_sup_left, (mem _).mpr le_sup_right,
    fun v' wv' at' => sup_le wv' ((mem v').mp at')⟩

/-- In `J(E) - {E}`, if every atom denotes some `occ(S)`, a formula without disjunction
denotes the proper cuts above one cut, possibly none. -/
theorem truthSet_punctured_of_orFree (M : Model (Punctured (LowerSet E)) Atom)
    (atoms : ∀ a, ∃ S : Finset E, truthSet M (.atom a) = occOf (fun X => (X.1 : Set E)) S)
    {φ : Formula Atom} (orFree : OrFree φ) : ∃ c, truthSet M φ = {X | c ≤ X.1} := by
  have mem : ∀ {ψ : Formula Atom} {U : Set (Punctured (LowerSet E))}, truthSet M ψ = U →
      ∀ X, M.Forces X ψ ↔ X ∈ U := fun equal X => by rw [← equal, mem_truthSet]
  induction orFree with
  | atom a =>
    obtain ⟨S, equal⟩ := atoms a
    refine ⟨lowerClosure (S : Set E), Set.ext fun X => ?_⟩
    rw [mem_truthSet, mem equal]
    exact lowerClosure_le.symm
  | bot =>
    refine ⟨⊤, Set.ext fun X => ?_⟩
    rw [mem_truthSet]
    exact iff_of_false id fun top => X.2 (top_le_iff.mp top)
  | and _ _ ihφ ihψ =>
    obtain ⟨c, eqφ⟩ := ihφ
    obtain ⟨d, eqψ⟩ := ihψ
    refine ⟨c ⊔ d, Set.ext fun X => ?_⟩
    rw [mem_truthSet, Set.mem_setOf_eq, sup_le_iff]
    exact and_congr (mem eqφ X) (mem eqψ X)
  | imp _ _ ihφ ihψ =>
    obtain ⟨c, eqφ⟩ := ihφ
    obtain ⟨d, eqψ⟩ := ihψ
    refine ⟨lowerClosure ((d : Set E) \ c), Set.ext fun X => ?_⟩
    rw [mem_truthSet, Set.mem_setOf_eq, ← le_sup_iff_lowerClosure_sdiff_le]
    constructor
    · intro forced
      by_cases full : X.1 ⊔ c = ⊤
      · rw [full]
        exact le_top
      · exact (mem eqψ _).mp (forced ⟨X.1 ⊔ c, full⟩ (show X.1 ≤ X.1 ⊔ c from le_sup_left)
          ((mem eqφ _).mpr (show c ≤ X.1 ⊔ c from le_sup_right)))
    · exact fun below v Xv forced => (mem eqψ v).mpr
        (below.trans (sup_le Xv ((mem eqφ v).mp forced)))

/-- In `J(E) - {E}`, such a truth set gives every world a least future. -/
theorem leastFuture_of_principal_punctured (M : Model (Punctured (LowerSet E)) Atom)
    {φ : Formula Atom} {c : LowerSet E} (equal : truthSet M φ = {X | c ≤ X.1})
    (w : Punctured (LowerSet E)) : LeastFuture M φ w := by
  have mem : ∀ X, M.Forces X φ ↔ c ≤ X.1 := fun X => by
    rw [← mem_truthSet, equal]
    rfl
  intro v wv forced
  have below : w.1 ⊔ c ≤ v.1 := sup_le wv ((mem v).mp forced)
  exact ⟨⟨_, ne_top_of_le_ne_top v.2 below⟩, show w.1 ≤ _ from le_sup_left,
    (mem _).mpr (show c ≤ w.1 ⊔ c from le_sup_right),
    fun v' wv' at' => show _ ≤ v'.1 from sup_le wv' ((mem v').mp at')⟩

/-- Under conjunctive atoms, the split of a formula without disjunction is valid on the cut
frame of every preorder, for arbitrary formulas `ψ`, `χ`. -/
theorem split_validUnder_cuts (E : Type u) [Preorder E] {φ : Formula Atom} (orFree : OrFree φ)
    (ψ χ : Formula Atom) :
    ValidUnder (LowerSet E) (ConjOf ((↑) : LowerSet E → Set E)) (split φ ψ χ) := by
  intro M admitted
  have atoms : ∀ a, ∃ S : Finset E, truthSet M (.atom a) = occOf (↑) S := fun a =>
    let ⟨S, _, equal⟩ := admitted a
    ⟨S, equal⟩
  exact forces_split M (leastFuture_of_principal M (truthSet_cuts_of_orFree M atoms orFree)) ψ χ

/-- Under conjunctive atoms, the split of a formula without disjunction is valid on the
punctured cut frame of every preorder, for arbitrary formulas `ψ`, `χ`. -/
theorem split_validUnder_punctured (E : Type u) [Preorder E] {φ : Formula Atom}
    (orFree : OrFree φ) (ψ χ : Formula Atom) :
    ValidUnder (Punctured (LowerSet E)) (ConjOf fun X : Punctured (LowerSet E) => (X.1 : Set E))
      (split φ ψ χ) := by
  intro M admitted
  have atoms : ∀ a, ∃ S : Finset E,
      truthSet M (.atom a) = occOf (fun X => (X.1 : Set E)) S := fun a =>
    let ⟨S, _, equal⟩ := admitted a
    ⟨S, equal⟩
  obtain ⟨c, equal⟩ := truthSet_punctured_of_orFree M atoms orFree
  exact forces_split M (leastFuture_of_principal_punctured M equal) ψ χ

/-- Under conjunctive atoms, the atomic split law `SplitAt` is valid on the cut frame of every
preorder, for arbitrary formulas `q`, `r`. -/
theorem splitAt_validUnder_cuts (E : Type u) [Preorder E] (p : Atom) (ψ χ : Formula Atom) :
    ValidUnder (LowerSet E) (ConjOf ((↑) : LowerSet E → Set E)) (split (.atom p) ψ χ) :=
  split_validUnder_cuts E (.atom p) ψ χ

/-- Under conjunctive atoms, `SplitAt` is valid on the punctured cut frame of every preorder,
for arbitrary formulas `q`, `r`. -/
theorem splitAt_validUnder_punctured (E : Type u) [Preorder E] (p : Atom) (ψ χ : Formula Atom) :
    ValidUnder (Punctured (LowerSet E)) (ConjOf fun X : Punctured (LowerSet E) => (X.1 : Set E))
      (split (.atom p) ψ χ) :=
  split_validUnder_punctured E (.atom p) ψ χ

/-- A disjunctive antecedent breaks the split under conjunctive atoms: for distinct atoms `p`,
`q`, the split of `p ∨ q` into `p` and `q` is not valid on `J(E)` when two events are
incomparable. The countermodel takes `p = occ(a)`, `q = occ(b)` and fails at the empty cut. -/
theorem split_or_not_validUnder_conj_cuts {a b : E} (ab : ¬a ≤ b) (ba : ¬b ≤ a) {p q : Atom}
    (pq : p ≠ q) :
    ¬ValidUnder (LowerSet E) (ConjOf ((↑) : LowerSet E → Set E))
      (split (.or (.atom p) (.atom q)) (.atom p) (.atom q)) := by
  classical
  intro valid
  let M : Model (LowerSet E) Atom :=
    modelOf (fun x => {X | (if x = q then b else a) ∈ X}) fun _ _ _ below member => below member
  have atP : ∀ X : LowerSet E, M.Forces X (.atom p) ↔ a ∈ X := fun X => by
    change (if p = q then b else a) ∈ X ↔ _
    rw [if_neg pq]
  have atQ : ∀ X : LowerSet E, M.Forces X (.atom q) ↔ b ∈ X := fun X => by
    change (if q = q then b else a) ∈ X ↔ _
    rw [if_pos rfl]
  have admitted : ∀ x, ConjOf ((↑) : LowerSet E → Set E) (truthSet M (.atom x)) := fun x =>
    ⟨{if x = q then b else a}, Finset.singleton_nonempty _, Set.ext fun X => by
      rw [mem_truthSet]
      change (if x = q then b else a) ∈ X ↔ _
      simp [occOf]⟩
  rcases valid M admitted ⊥ ⊥ le_rfl (fun _ _ forced => forced) with left | right
  · have := (atP _).mp (left (LowerSet.Iic b) bot_le (Or.inr ((atQ _).mpr (by simp))))
    exact ab (by simpa using this)
  · have := (atQ _).mp (right (LowerSet.Iic a) bot_le (Or.inl ((atP _).mpr (by simp))))
    exact ba (by simpa using this)

/-- The instance on two independent events `J({a,b})`. -/
theorem split_or_not_validUnder_conj_pair {p q : Atom} (pq : p ≠ q) :
    ¬ValidUnder (LowerSet (Independent (Fin 2)))
      (ConjOf ((↑) : LowerSet (Independent (Fin 2)) → Set (Independent (Fin 2))))
      (split (.or (.atom p) (.atom q)) (.atom p) (.atom q)) :=
  split_or_not_validUnder_conj_cuts (a := Independent.of 0) (b := Independent.of 1)
    (fun below => absurd (Independent.le_iff.mp below) (by decide))
    (fun below => absurd (Independent.le_iff.mp below) (by decide)) pq

/-- For pairwise distinct atoms `p`, `q`, `r`, `SplitAt` is not valid under event atoms on
`J(E)` when two events `a`, `b` are incomparable. The countermodel takes `p = occ(a) ∨ occ(b)`,
`q = occ(a)`, `r = occ(b)` and fails at the empty cut. -/
theorem splitAt_not_validUnder_event_cuts {a b : E} (ab : ¬a ≤ b) (ba : ¬b ≤ a) {p q r : Atom}
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) :
    ¬ValidUnder (LowerSet E) (EventOf ((↑) : LowerSet E → Set E))
      (split (.atom p) (.atom q) (.atom r)) := by
  classical
  intro valid
  let D : Atom → Finset (Finset E) := fun x =>
    if x = p then {{a}, {b}} else if x = q then {{a}} else {{b}}
  let M : Model (LowerSet E) Atom :=
    modelOf (fun x => {X | ∃ S ∈ D x, (S : Set E) ⊆ X}) fun _ X Y below ⟨S, mem, sub⟩ =>
      ⟨S, mem, sub.trans (LowerSet.coe_subset_coe.mpr below)⟩
  have admitted : ∀ x, EventOf ((↑) : LowerSet E → Set E) (truthSet M (.atom x)) := by
    intro x
    refine ⟨D x, ?_, ?_, rfl⟩
    · simp only [D]; split_ifs <;> simp
    · simp only [D]; split_ifs <;> simp
  have atP : ∀ X : LowerSet E, M.Forces X (.atom p) ↔ a ∈ X ∨ b ∈ X := fun X => by
    change (∃ S ∈ D p, (S : Set E) ⊆ X) ↔ _
    simp [D]
  have atQ : ∀ X : LowerSet E, M.Forces X (.atom q) ↔ a ∈ X := fun X => by
    change (∃ S ∈ D q, (S : Set E) ⊆ X) ↔ _
    simp [D, pq.symm]
  have atR : ∀ X : LowerSet E, M.Forces X (.atom r) ↔ b ∈ X := fun X => by
    change (∃ S ∈ D r, (S : Set E) ⊆ X) ↔ _
    simp [D, pr.symm, qr.symm]
  have premise : M.Forces ⊥ (.imp (.atom p) (.or (.atom q) (.atom r))) := by
    intro X _ forced
    rcases (atP X).mp forced with inA | inB
    · exact Or.inl ((atQ X).mpr inA)
    · exact Or.inr ((atR X).mpr inB)
  rcases valid M admitted ⊥ ⊥ le_rfl premise with left | right
  · have := (atQ _).mp (left (LowerSet.Iic b) bot_le ((atP _).mpr (Or.inr (by simp))))
    exact ab (by simpa using this)
  · have := (atR _).mp (right (LowerSet.Iic a) bot_le ((atP _).mpr (Or.inl (by simp))))
    exact ba (by simpa using this)

end Split

section A0

/-- `p = occ(e)`, `q = occ(a)`, `r = occ(b)` on `A0`, with `a = 0`, `b = 1`, `e = 2`. -/
def a0SplitTest : Fin 3 → Feasible A0 → Bool
  | 0, X => decide (2 ∈ X.1)
  | 1, X => decide (0 ∈ X.1)
  | _, X => decide (1 ∈ X.1)

theorem a0SplitTest_upper (x : Fin 3) : IsUpperSet {X | a0SplitTest x X = true} := by
  have closed : ∀ x (X Y : Feasible A0), X ≤ Y → a0SplitTest x X = true →
      a0SplitTest x Y = true := by decide
  exact fun X Y below member => closed x X Y below member

/-- The single-event countermodel to `SplitAt` on `A0`. -/
abbrev a0SplitModel : Model (Feasible A0) (Fin 3) :=
  modelOf (fun x => {X | a0SplitTest x X = true}) a0SplitTest_upper

/-- The empty cut of `A0` refutes `SplitAt`: `{b,e}` forces `p` and not `q`, `{a,e}` forces `p`
and not `r`. -/
theorem a0_refutes_splitAt :
    ¬a0SplitModel.Forces ⟨∅, by decide⟩ (split (.atom 0) (.atom 1) (.atom 2)) := by
  decide

theorem a0SplitModel_conj (x : Fin 3) :
    ConjOf (fun X : Feasible A0 => (X.1 : Set (Fin 3))) (truthSet a0SplitModel (.atom x)) := by
  refine ⟨{if x = 0 then 2 else if x = 1 then 0 else 1}, by simp, ?_⟩
  ext X
  change a0SplitTest x X = true ↔ _
  fin_cases x <;> simp [a0SplitTest, occOf]

variable (Atom) in
/-- `Val_V-conj(F1)`: the formulas valid under conjunctive atoms on the cut frame of every
finite poset. -/
def conjCutLogic : Set (Formula Atom) :=
  {φ | ∀ (E : Type) [PartialOrder E] [Finite E],
    ValidUnder (LowerSet E) (ConjOf ((↑) : LowerSet E → Set E)) φ}

variable (Atom) in
/-- `Val_V-conj(F2)`: the same on the frame of every rooted antimatroid whose union contains
every event of the type. -/
def conjAntimatroidLogic : Set (Formula Atom) :=
  {φ | ∀ (α : Type) [DecidableEq α] (A : Family α), Rooted A → Antimatroid A →
    (∀ x, x ∈ carrier A) →
      ValidUnder (Feasible A) (ConjOf fun X : Feasible A => (X.1 : Set α)) φ}

theorem splitAt_mem_conjCutLogic (p : Atom) (ψ χ : Formula Atom) :
    split (.atom p) ψ χ ∈ conjCutLogic Atom :=
  fun E _ _ => splitAt_validUnder_cuts E p ψ χ

/-- The split of a formula without disjunction lies in `Val_V-conj(F1)`. -/
theorem split_mem_conjCutLogic {φ : Formula Atom} (orFree : OrFree φ) (ψ χ : Formula Atom) :
    split φ ψ χ ∈ conjCutLogic Atom :=
  fun E _ _ => split_validUnder_cuts E orFree ψ χ

/-- For distinct atoms, the split of the disjunctive antecedent `p ∨ q` is not in
`Val_V-conj(F1)`. -/
theorem split_or_not_mem_conjCutLogic {p q : Atom} (pq : p ≠ q) :
    split (.or (.atom p) (.atom q)) (.atom p) (.atom q) ∉ conjCutLogic Atom :=
  fun valid => split_or_not_validUnder_conj_pair pq (valid (Independent (Fin 2)))

/-- V-conj separates F1 from F2: for three pairwise distinct atoms, `SplitAt` fails on
`A0`. -/
theorem splitAt_not_mem_conjAntimatroidLogic {p q r : Atom} (pq : p ≠ q) (pr : p ≠ r)
    (qr : q ≠ r) : split (.atom p) (.atom q) (.atom r) ∉ conjAntimatroidLogic Atom := by
  classical
  intro valid
  let rename : Atom → Fin 3 := fun x => if x = p then 0 else if x = q then 1 else 2
  let M := a0SplitModel.substituteAtoms fun x => Formula.atom (rename x)
  have admitted : ∀ x, ConjOf (fun X : Feasible A0 => (X.1 : Set (Fin 3)))
      (truthSet M (.atom x)) := fun x => by
    have same : truthSet M (.atom x) = truthSet a0SplitModel (.atom (rename x)) :=
      Set.ext fun X => (a0SplitModel.forces_iff_mem (.atom (rename x)) X).symm
    rw [same]
    exact a0SplitModel_conj (rename x)
  have forced := valid (Fin 3) A0 a0_rooted a0_antimatroid (by decide) M admitted ⟨∅, by decide⟩
  rw [← Model.forces_substitute] at forced
  simp only [split, substitute, rename, if_neg pq.symm, if_neg pr.symm, if_neg qr.symm] at forced
  exact a0_refutes_splitAt forced

end A0

end Minerva.Experiments.CutLogic

/-- info: 'Minerva.Experiments.CutLogic.forces_negneg_of_cofinal' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.forces_negneg_of_cofinal

/-- info: 'Minerva.Experiments.CutLogic.negneg_validUnder_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.negneg_validUnder_cuts

/-- info: 'Minerva.Experiments.CutLogic.negneg_validUnder_feasible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.negneg_validUnder_feasible

/-- info: 'Minerva.Experiments.CutLogic.negneg_validUnder_finiteCuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.negneg_validUnder_finiteCuts

/-- info: 'Minerva.Experiments.CutLogic.negnegneg_not_validUnder_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.negnegneg_not_validUnder_cuts

/-- info: 'Minerva.Experiments.CutLogic.negneg_mem_eventCutLogic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.negneg_mem_eventCutLogic

/-- info: 'Minerva.Experiments.CutLogic.eventCutLogic_not_subst_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.eventCutLogic_not_subst_closed

/-- info: 'Minerva.Experiments.CutLogic.eventOf_cuts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.eventOf_cuts_iff

/-- info: 'Minerva.Experiments.CutLogic.forces_split_of_least' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.forces_split_of_least

/-- info: 'Minerva.Experiments.CutLogic.forces_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.forces_split

/-- info: 'Minerva.Experiments.CutLogic.le_sup_iff_lowerClosure_sdiff_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.le_sup_iff_lowerClosure_sdiff_le

/-- info: 'Minerva.Experiments.CutLogic.truthSet_cuts_of_orFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.truthSet_cuts_of_orFree

/-- info: 'Minerva.Experiments.CutLogic.leastFuture_of_principal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.leastFuture_of_principal

/-- info: 'Minerva.Experiments.CutLogic.truthSet_punctured_of_orFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.truthSet_punctured_of_orFree

/-- info: 'Minerva.Experiments.CutLogic.leastFuture_of_principal_punctured' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.leastFuture_of_principal_punctured

/-- info: 'Minerva.Experiments.CutLogic.split_validUnder_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.split_validUnder_cuts

/-- info: 'Minerva.Experiments.CutLogic.split_validUnder_punctured' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.split_validUnder_punctured

/-- info: 'Minerva.Experiments.CutLogic.splitAt_validUnder_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.splitAt_validUnder_cuts

/-- info: 'Minerva.Experiments.CutLogic.splitAt_validUnder_punctured' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.splitAt_validUnder_punctured

/-- info: 'Minerva.Experiments.CutLogic.split_or_not_validUnder_conj_cuts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.split_or_not_validUnder_conj_cuts

/-- info: 'Minerva.Experiments.CutLogic.split_or_not_validUnder_conj_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.split_or_not_validUnder_conj_pair

/-- info: 'Minerva.Experiments.CutLogic.splitAt_not_validUnder_event_cuts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.splitAt_not_validUnder_event_cuts

/-- info: 'Minerva.Experiments.CutLogic.a0SplitTest_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.a0SplitTest_upper

/-- info: 'Minerva.Experiments.CutLogic.a0_refutes_splitAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.a0_refutes_splitAt

/-- info: 'Minerva.Experiments.CutLogic.a0SplitModel_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.a0SplitModel_conj

/-- info: 'Minerva.Experiments.CutLogic.splitAt_mem_conjCutLogic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.splitAt_mem_conjCutLogic

/-- info: 'Minerva.Experiments.CutLogic.split_mem_conjCutLogic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.split_mem_conjCutLogic

/-- info: 'Minerva.Experiments.CutLogic.split_or_not_mem_conjCutLogic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.split_or_not_mem_conjCutLogic

/-- info: 'Minerva.Experiments.CutLogic.splitAt_not_mem_conjAntimatroidLogic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.CutLogic.splitAt_not_mem_conjAntimatroidLogic
