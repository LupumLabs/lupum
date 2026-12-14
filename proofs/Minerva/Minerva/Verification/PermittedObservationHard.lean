import Minerva.Verification.PermittedObservationResidual

/-! Sharp state complexity of the greatest safe monitor with unrestricted
proposals. A cut with just one live dot and everything else removed can
never contribute its own class. A single policy attains every other class. -/

noncomputable section

namespace Minerva.Verification.DotMapRekey.Display.Permission

open scoped Classical

variable {D : Type}

/-- Exactly one live dot. All siblings are removed, including unseen dots
that could otherwise respond to a later offer. -/
def Lone (q : State D) : Prop := ∃ d, q = isolate d true

private def sealedCut (D : Type) : State D := fun _ => .removed

private theorem sealed_ok (R : State D → State D → Prop) :
    Harmless R (sealedCut D) := by
  have absent (s : State D) : ¬ Shows s (sealedCut D) := by
    rintro ⟨d, hit⟩
    cases h : s d <;> simp [merge, h, sealedCut, Cell.merge, live] at hit
  exact fun a b _ => iff_of_false (absent a) (absent b)

private theorem sealed_not_lone (D : Type) : ¬ Lone (sealedCut D) := by
  rintro ⟨d, eq⟩
  have wrong := congrFun eq d
  simp [sealedCut, isolate, live] at wrong

private theorem sealed_merge (m : State D) : merge (sealedCut D) m = sealedCut D := by
  funext d
  unfold merge sealedCut
  cases m d <;> rfl

/-- A one-dot cut can progress only along unseen, live, removed. -/
private theorem evolve (d : D) (b : Bool) (m : State D) :
    merge (isolate d b) m = sealedCut D ∨
    merge (isolate d b) m = isolate d true ∨
    b = false ∧ merge (isolate d b) m = isolate d false := by
  have outside (e : D) (ne : e ≠ d) : merge (isolate d b) m e = .removed := by
    unfold merge
    simp only [isolate, if_neg ne]
    cases m e <;> rfl
  cases h : m d with
  | removed =>
    left
    funext e
    by_cases eq : e = d
    · subst e
      cases b <;> simp [merge, isolate, h, sealedCut, Cell.merge]
    · exact outside e eq
  | live =>
    right
    left
    funext e
    by_cases eq : e = d
    · subst e
      cases b <;> simp [merge, isolate, h, Cell.merge, live]
    · simp only [outside e eq, isolate, if_neg eq]
  | unseen =>
    have same : merge (isolate d b) m = isolate d b := by
      funext e
      by_cases eq : e = d
      · subst e
        cases b <;> simp [merge, isolate, h, Cell.merge]
      · simp only [outside e eq, isolate, if_neg eq]
    cases b
    · exact Or.inr (Or.inr ⟨rfl, same⟩)
    · exact Or.inr (Or.inl same)

/-- Each of the n lone cuts is either illegal or indistinguishable from
the all-removed cut. This also covers the initial empty history. -/
private theorem lone_residual {R : State D → State D → Prop} {q : State D}
    (ok : Possible R q) (one : Lone q) : Residual R q (sealedCut D) := by
  obtain ⟨d, rfl⟩ := one
  have safe : Harmless R (isolate d true) := by
    rcases ok with eq | good
    · have bad := congrFun eq d
      simp [isolate, empty, live] at bad
    · exact good
  intro m
  rw [sealed_merge]
  apply iff_of_true _ (sealed_ok R)
  rcases evolve d true m with eq | eq | ⟨bad, _⟩
  · rw [eq]
    exact sealed_ok R
  · rwa [eq]
  · contradiction

private abbrev Candidates (D : Type) := {q : State D // ¬ Lone q}

private def representative (R : State D → State D → Prop) (q : Candidates D) :
    Classes R :=
  Quotient.mk (cutSetoid R)
    (if ok : Possible R q.val then ⟨q.val, ok⟩ else ⟨sealedCut D, Or.inr (sealed_ok R)⟩)

private theorem onto (R : State D → State D → Prop) :
    Function.Surjective (representative R) := by
  intro c
  obtain ⟨⟨q, ok⟩, rfl⟩ := Quotient.mk_surjective c
  by_cases one : Lone q
  · refine ⟨⟨sealedCut D, sealed_not_lone D⟩, ?_⟩
    simp only [representative, dif_pos (show Possible R (sealedCut D) from Or.inr (sealed_ok R))]
    exact (Quotient.sound (s := cutSetoid R) (lone_residual ok one)).symm
  · exact ⟨⟨q, one⟩, by simp only [representative, dif_pos ok]⟩

private instance [Finite D] : Finite (Candidates D) := by
  letI : Finite (Cell Unit Unit) := Finite.of_equiv (Option Bool) ternary.symm
  infer_instance

private theorem count (D : Type) [Fintype D] :
    Nat.card (Candidates D) = 3 ^ Fintype.card D - Fintype.card D := by
  letI := Fintype.ofEquiv (Option Bool) ternary.symm
  let single (d : D) : {q : State D // Lone q} := ⟨isolate d true, d, rfl⟩
  have bij : Function.Bijective single := by
    constructor
    · intro d e eq
      by_contra ne
      have atDot := congrFun (congrArg Subtype.val eq) d
      simp [single, isolate, ne, live] at atDot
    · rintro ⟨q, d, rfl⟩
      exact ⟨d, rfl⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl Lone,
    ← Fintype.card_congr (Equiv.ofBijective single bij)]
  change Fintype.card (D → Cell Unit Unit) - _ = _
  rw [Fintype.card_fun, Fintype.card_congr ternary, Fintype.card_option, Fintype.card_bool]

/-- Universal bound on the residual classes, counting the initial class
but no rejecting sink. -/
theorem classes_bound [Fintype D] (R : State D → State D → Prop) :
    Nat.card (Classes R) ≤ 3 ^ Fintype.card D - Fintype.card D :=
  (Nat.card_le_card_of_surjective _ (onto R)).trans_eq (count D)

/-- Two worlds may hide the distinction between unseen and removed at
one dot if every other dot is live. All other classes are singletons. -/
def Hard (D : Type) (a b : State D) : Prop :=
  a = b ∨ ∃ d, a d ≠ live ∧ b d ≠ live ∧ ∀ e, e ≠ d → a e = live ∧ b e = live

theorem hard_equivalence (D : Type) : Equivalence (Hard D) where
  refl _ := Or.inl rfl
  symm := by
    rintro a b (rfl | ⟨d, ha, hb, others⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨d, hb, ha, fun e ne => (others e ne).symm⟩
  trans := by
    rintro a b c (rfl | ⟨d, ha, hb, left⟩) bc
    · exact bc
    rcases bc with rfl | ⟨e, he, hc, right⟩
    · exact Or.inr ⟨_, ha, hb, left⟩
    have eq : e = d := by
      by_contra ne
      exact he (left e ne).2
    subst e
    exact Or.inr ⟨d, ha, hc, fun i ne => ⟨(left i ne).1, (right i ne).2⟩⟩

private theorem shielded {a q : State D} {d : D} (miss : a d ≠ live)
    (others : ∀ e, e ≠ d → a e = live) (safe : ¬ Lone q) :
    Shows a q ↔ ∃ e, e ≠ d ∧ q e ≠ .removed := by
  constructor
  · intro hit
    by_contra! none
    apply safe
    refine ⟨d, ?_⟩
    funext e
    by_cases eq : e = d
    · subst e
      obtain ⟨f, visible⟩ := hit
      by_cases same : f = d
      · subst f
        cases ha : a d <;> cases hq : q d <;>
          simp [ha, hq, isolate, live, merge, Cell.merge] at miss visible ⊢
      · simp [merge, others f same, none f same, Cell.merge, live] at visible
    · simp [isolate, eq, none e eq]
  · rintro ⟨e, ne, kept⟩
    refine ⟨e, ?_⟩
    cases h : q e <;> simp [merge, others e ne, h, Cell.merge, live] at kept ⊢

/-- Exactly the n singleton-live cuts are forbidden. In particular, the
empty cut itself is safe and all other safe cuts can be proposed directly. -/
theorem hard_iff (q : State D) : Harmless (Hard D) q ↔ ¬ Lone q := by
  constructor
  · rintro ok ⟨d, rfl⟩
    let a : State D := fun e => if e = d then .unseen else live
    let b : State D := fun e => if e = d then .removed else live
    have pair : Hard D a b := Or.inr
      ⟨d, by simp [a, live], by simp [b, live], fun e ne => by simp [a, b, ne]⟩
    have wrong := ok a b pair
    simp [shows_isolate, a, b, Cell.merge, live] at wrong
  · rintro safe a b (rfl | ⟨d, ha, hb, others⟩)
    · rfl
    · exact (shielded ha (fun e ne => (others e ne).1) safe).trans
        (shielded hb (fun e ne => (others e ne).2) safe).symm

private theorem bit_test (q : State D) (d : D) (b : Bool) :
    Lone (merge q (isolate d b)) ↔ Shows q (isolate d b) := by
  constructor
  · rintro ⟨e, hit⟩
    exact ⟨e, by rw [hit]; simp [isolate]⟩
  · rintro ⟨e, hit⟩
    have erased (f : D) (ne : f ≠ d) : merge q (isolate d b) f = .removed := by
      unfold merge
      simp only [isolate, if_neg ne]
      cases q f <;> rfl
    have eq : e = d := by
      by_contra ne
      rw [erased e ne] at hit
      contradiction
    subst e
    refine ⟨d, ?_⟩
    funext f
    by_cases same : f = d
    · subst f
      simpa [isolate] using hit
    · rw [erased f same]
      simp [isolate, same]

/-- For this decision pattern the continuation tests decode every
ternary cell. This holds even on cuts that cannot be reached. -/
theorem lone_separates {R : State D → State D → Prop}
    (pattern : ∀ q, Harmless R q ↔ ¬ Lone q) (a b : State D) :
    Residual R a b ↔ a = b := by
  constructor
  · intro same
    have sep : Separates {m : State D | ∃ d b, m = isolate d b} :=
      (separates_iff _).mpr fun d b => ⟨d, b, rfl⟩
    apply sep a b
    rintro _ ⟨d, offer, rfl⟩
    have ok := same (isolate d offer)
    rwa [pattern, pattern, bit_test, bit_test, not_iff_not] at ok
  · rintro rfl m
    rfl

private theorem full_size [Fintype D] {R : State D → State D → Prop}
    (pattern : ∀ q, Harmless R q ↔ ¬ Lone q) :
    Nat.card (Classes R) = 3 ^ Fintype.card D - Fintype.card D := by
  have injective : Function.Injective (representative R) := by
    intro q r eq
    have possible (x : Candidates D) : Possible R x.val := Or.inr ((pattern _).mpr x.property)
    simp only [representative, dif_pos (possible _)] at eq
    exact Subtype.ext ((lone_separates pattern _ _).mp (Quotient.exact eq))
  exact (Nat.card_eq_of_bijective _ ⟨injective, onto R⟩).symm.trans (count D)

/-- The universal bound is attained by an equivalence relation. No
additional guard dot is needed. Includes zero dots and one dot. -/
theorem hard_size (D : Type) [Fintype D] :
    Nat.card (Classes (Hard D)) = 3 ^ Fintype.card D - Fintype.card D :=
  full_size hard_iff

private theorem distinct [Fintype D] {R : State D → State D → Prop}
    (maximal : Nat.card (Classes R) = 3 ^ Fintype.card D - Fintype.card D) :
    Function.Injective (representative R) := by
  letI := Fintype.ofFinite (Candidates D)
  letI := Fintype.ofFinite (Classes R)
  apply ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨onto R, ?_⟩).1
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, count, maximal]

private theorem reachable {R : State D → State D → Prop}
    (inj : Function.Injective (representative R)) {q : State D}
    (many : ¬ Lone q) : Possible R q := by
  have endOK : Possible R (sealedCut D) := Or.inr (sealed_ok R)
  by_contra no
  have same : representative R ⟨q, many⟩ =
      representative R ⟨sealedCut D, sealed_not_lone D⟩ := by
    simp only [representative, dif_neg no, dif_pos endOK]
  have eq : q = sealedCut D := congrArg Subtype.val (inj same)
  exact no (eq.symm ▸ endOK)

private theorem silent_not_lone (d : D) : ¬ Lone (isolate d false) := by
  rintro ⟨e, eq⟩
  have clash := congrFun eq d
  by_cases same : d = e <;> simp [same, isolate, live] at clash

private theorem silent_read (x : State D) (d : D) :
    Shows x (isolate d false) ↔ x d = live := by
  rw [shows_isolate]
  cases x d <;> rfl

private theorem harmless_outside [Nontrivial D] {R : State D → State D → Prop}
    (inj : Function.Injective (representative R)) {q : State D} (out : ¬ Lone q) :
    Harmless R q := by
  rcases reachable inj out with rfl | ok
  · intro a b related
    simp only [Shows, merge_empty, Present]
    apply exists_congr
    intro d
    rcases reachable inj (silent_not_lone d) with eq | safe
    · obtain ⟨e, ne⟩ := exists_ne d
      have clash := congrFun eq e
      simp [isolate, ne, empty] at clash
    · rw [← silent_read, ← silent_read, safe a b related]
  · exact ok

/-- With at least two dots the worst-case rejection pattern is forced.
The only cuts the monitor can forbid are exactly the n lone cuts. -/
theorem extremal_iff [Fintype D] [Nontrivial D] (R : State D → State D → Prop) :
    Nat.card (Classes R) = 3 ^ Fintype.card D - Fintype.card D ↔
      ∀ q, Harmless R q ↔ ¬ Lone q := by
  refine ⟨?_, full_size⟩
  intro maximal q
  have inj := distinct maximal
  refine ⟨?_, harmless_outside inj⟩
  rintro safe ⟨d, rfl⟩
  have quiet := harmless_outside inj (silent_not_lone d)
  have same : Residual R (isolate d false) (sealedCut D) := by
    intro m
    rw [sealed_merge]
    apply iff_of_true _ (sealed_ok R)
    rcases evolve d false m with eq | eq | ⟨_, eq⟩
    · rw [eq]
      exact sealed_ok R
    · rwa [eq]
    · rwa [eq]
  have clash : representative R ⟨isolate d false, silent_not_lone d⟩ =
      representative R ⟨sealedCut D, sealed_not_lone D⟩ := by
    simp only [representative, dif_pos (show Possible R (isolate d false) from Or.inr quiet),
      dif_pos (show Possible R (sealedCut D) from Or.inr (sealed_ok R))]
    exact Quotient.sound (s := cutSetoid R) same
  have wrong : isolate d false = sealedCut D := congrArg Subtype.val (inj clash)
  have cell := congrFun wrong d
  simp [isolate, sealedCut] at cell

private def two (d e : D) : State D :=
  fun i => if i = e then .unseen else isolate d true i

private theorem two_read (a : State D) {d e : D} (ne : e ≠ d) :
    Shows a (two d e) ↔ a d ≠ .removed ∨ a e = live := by
  constructor
  · rintro ⟨i, hit⟩
    by_cases here : i = d
    · subst i
      left
      intro bad
      simp [merge, two, isolate, bad, ne.symm, Cell.merge, live] at hit
    by_cases there : i = e
    · subst i
      right
      cases h : a e <;> simp [merge, two, h, Cell.merge, live] at hit ⊢
    · cases h : a i <;> simp [merge, two, isolate, here, there, h, Cell.merge, live] at hit
  · rintro (kept | held)
    · refine ⟨d, ?_⟩
      cases h : a d <;> simp [merge, two, isolate, ne.symm, h, Cell.merge, live] at kept ⊢
    · exact ⟨e, by simp [merge, two, held, Cell.merge]⟩

private theorem twins {R : State D → State D → Prop}
    (pattern : ∀ q, Harmless R q ↔ ¬ Lone q) {a b : State D} (pair : R a b)
    {d : D} (diff : a d ≠ b d) :
    a d ≠ live ∧ b d ≠ live ∧ ∀ e, e ≠ d → a e = live ∧ b e = live := by
  have lives (i : D) : a i = live ↔ b i = live := by
    rw [← silent_read, ← silent_read]
    exact (pattern _).mpr (silent_not_lone i) _ _ pair
  have miss : a d ≠ live := fun h => diff (h.trans ((lives d).mp h).symm)
  refine ⟨miss, mt (lives d).mpr miss, ?_⟩
  intro e ne
  have allowed : ¬ Lone (two d e) := by
    rintro ⟨i, eq⟩
    have wrong := congrFun eq e
    by_cases same : e = i <;> simp [two, isolate, same, live] at wrong
  have same := (pattern _).mpr allowed _ _ pair
  rw [two_read _ ne, two_read _ ne, lives e] at same
  by_cases yes : b e = live
  · exact ⟨(lives e).mpr yes, yes⟩
  · have agree := lives d
    cases x : a d <;> cases y : b d <;>
      simp [x, y, yes, live] at same agree diff
    exact (diff (Subsingleton.elim _ _)).elim

private theorem orientation {a b c f : State D} {d : D}
    (left : a d ≠ live ∧ b d ≠ live ∧ ∀ e, e ≠ d → a e = live ∧ b e = live)
    (right : c d ≠ live ∧ f d ≠ live ∧ ∀ e, e ≠ d → c e = live ∧ f e = live)
    (ab : a d ≠ b d) (cf : c d ≠ f d) :
    (a = c ∧ b = f) ∨ (a = f ∧ b = c) := by
  obtain ⟨ha, hb, others⟩ := left
  obtain ⟨hc, hf, rest⟩ := right
  have matchAt : (a d = c d ∧ b d = f d) ∨ (a d = f d ∧ b d = c d) := by
    have bits (z : Cell Unit Unit) (h : z ≠ live) : z = .removed ∨ z = .unseen := by
      cases z <;> simp [live] at h ⊢
    rcases bits _ ha with h | h <;> rcases bits _ hb with i | i <;>
      rcases bits _ hc with j | j <;> rcases bits _ hf with k | k <;>
        simp [h, i, j, k] at ab cf ⊢
  have extend (x y : State D) (same : x d = y d)
      (off : ∀ e, e ≠ d → x e = y e) : x = y := by
    funext e
    by_cases eq : e = d
    · exact eq.symm ▸ same
    · exact off e eq
  rcases matchAt with ⟨x, y⟩ | ⟨x, y⟩
  · exact Or.inl ⟨extend _ _ x (fun e ne => (others e ne).1.trans (rest e ne).1.symm),
      extend _ _ y (fun e ne => (others e ne).2.trans (rest e ne).2.symm)⟩
  · exact Or.inr ⟨extend _ _ x (fun e ne => (others e ne).1.trans (rest e ne).2.symm),
      extend _ _ y (fun e ne => (others e ne).2.trans (rest e ne).1.symm)⟩

/-- For two or more dots, the extremizers are precisely the same
protected pairs up to orientation and diagonal entries. -/
theorem extremal_pairs [Fintype D] [Nontrivial D] (R : State D → State D → Prop) :
    Nat.card (Classes R) = 3 ^ Fintype.card D - Fintype.card D ↔
      ∀ a b, Hard D a b ↔ a = b ∨ R a b ∨ R b a := by
  rw [extremal_iff]
  constructor
  · intro pattern a b
    have sub {x y : State D} (p : R x y) : Hard D x y := by
      by_cases eq : x = y
      · exact Or.inl eq
      obtain ⟨d, diff⟩ := Function.ne_iff.mp eq
      exact Or.inr ⟨d, twins pattern p diff⟩
    constructor
    · rintro (eq | ⟨d, pair⟩)
      · exact Or.inl eq
      by_cases ab : a d = b d
      · left
        funext e
        by_cases same : e = d
        · exact same.symm ▸ ab
        · exact (pair.2.2 e same).1.trans (pair.2.2 e same).2.symm
      have bad : ¬ Harmless R (isolate d true) := fun safe => (pattern _).mp safe ⟨d, rfl⟩
      unfold Harmless at bad
      simp only [not_forall] at bad
      obtain ⟨c, f, related, different⟩ := bad
      have cf : c d ≠ f d := by
        intro he
        apply different
        rw [shows_isolate, shows_isolate, he]
      rcases orientation pair (twins pattern related cf) ab cf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl related)
      · exact Or.inr (Or.inr related)
    · rintro (rfl | p | p)
      · exact Or.inl rfl
      · exact sub p
      · exact (hard_equivalence D).symm (sub p)
  · intro pairs q
    rw [← hard_iff]
    constructor
    · intro ok a b related
      rcases (pairs a b).mp related with eq | p | p
      · rw [eq]
      · exact ok a b p
      · exact (ok b a p).symm
    · exact fun ok a b related => ok a b ((pairs _ _).mpr (Or.inr (Or.inl related)))

/-- In particular the extremal equivalence relation is unique. -/
theorem extremal_equivalence_iff [Fintype D] [Nontrivial D]
    {R : State D → State D → Prop} (equiv : Equivalence R) :
    Nat.card (Classes R) = 3 ^ Fintype.card D - Fintype.card D ↔ R = Hard D := by
  constructor
  · intro maximal
    funext a b
    apply propext
    rw [(extremal_pairs R).mp maximal]
    refine ⟨fun p => Or.inr (Or.inl p), ?_⟩
    rintro (rfl | p | p)
    · exact equiv.refl _
    · exact p
    · exact equiv.symm p
  · rintro rfl
    exact hard_size D

/-- The uniqueness hypothesis is sharp. With one dot the policy
protecting every pair also attains two classes. -/
theorem one_dot :
    ∃ R : State Unit → State Unit → Prop,
      Equivalence R ∧ R ≠ Hard Unit ∧ Nat.card (Classes R) = 2 := by
  let R : State Unit → State Unit → Prop := fun _ _ => True
  let full : State Unit := fun _ => live
  have rejected : ¬ Harmless R empty := by
    intro safe
    have wrong := safe full empty trivial
    simp [Shows, merge_empty, Present, full, empty, live] at wrong
  refine ⟨R, ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩, ?_, ?_⟩
  · intro eq
    apply rejected
    rw [eq, hard_iff]
    rintro ⟨d, wrong⟩
    have clash := congrFun wrong d
    simp [empty, isolate, live] at clash
  · have upper : Nat.card (Classes R) ≤ 2 := by simpa using classes_bound R
    have lower : 1 < Nat.card (Classes R) := by
      letI := Fintype.ofFinite (Classes R)
      rw [Nat.card_eq_fintype_card, Fintype.one_lt_card_iff_nontrivial]
      refine ⟨Quotient.mk (cutSetoid R) ⟨empty, Or.inl rfl⟩,
        Quotient.mk (cutSetoid R) ⟨sealedCut Unit, Or.inr (sealed_ok R)⟩, ?_⟩
      intro same
      have equivalent : Residual R empty (sealedCut Unit) := Quotient.exact same
      have agree := equivalent empty
      rw [merge_empty, merge_empty] at agree
      exact rejected (agree.mpr (sealed_ok R))
    omega

end Minerva.Verification.DotMapRekey.Display.Permission

/-- info: 'Minerva.Verification.DotMapRekey.Display.Permission.classes_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.Permission.classes_bound

/-- info: 'Minerva.Verification.DotMapRekey.Display.Permission.hard_equivalence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.Permission.hard_equivalence

/-- info: 'Minerva.Verification.DotMapRekey.Display.Permission.hard_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.Permission.hard_iff

/-- info: 'Minerva.Verification.DotMapRekey.Display.Permission.lone_separates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.Permission.lone_separates

/-- info: 'Minerva.Verification.DotMapRekey.Display.Permission.hard_size' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.Permission.hard_size

/-- info: 'Minerva.Verification.DotMapRekey.Display.Permission.extremal_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.Permission.extremal_iff

/-- info: 'Minerva.Verification.DotMapRekey.Display.Permission.extremal_pairs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.Permission.extremal_pairs

/-- info: 'Minerva.Verification.DotMapRekey.Display.Permission.extremal_equivalence_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.Permission.extremal_equivalence_iff

/-- info: 'Minerva.Verification.DotMapRekey.Display.Permission.one_dot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.Permission.one_dot
