import Lupum.Order.CheckpointPotential
import Lupum.Order.CheckpointRoles

/-!
# Endpoint constraints in a maximal four-block refusal

Reversing the order and all paths exchanges prefix and suffix distances.
We use this symmetry for the two mixed roles of an exceptional checkpoint.
-/

namespace Lupum.Order.Checkpoint

open OrderDual

variable {α : Type} [LinearOrder α] {O : α → Prop} {G : α → α → Prop}
  {i j u v w x y : α} {b : ℕ}

private theorem Refuses.reverse (refuse : Refuses G x y b) :
    Refuses (α := αᵒᵈ) (flip G) (toDual y) (toDual x) b :=
  fun _ len path => refuse _ len path.reverse

private theorem MaximalRefusal.reverse (h : MaximalRefusal O G x y b) :
    MaximalRefusal (α := αᵒᵈ) O (flip G) (toDual y) (toDual x) b := by
  refine ⟨h.legal.reverse, h.refuses.reverse, ?_⟩
  intro H legal refuse sub a c lt edge
  exact h.maximal (flip H) legal.reverse refuse.reverse (fun i j => sub j i) c a lt edge

private theorem MinimalForbidden.reverse (r : MinimalForbidden O G i j) :
    MinimalForbidden (α := αᵒᵈ) O (flip G) (toDual j) (toDual i) := by
  refine ⟨r.lt, r.forbidden, ?_⟩
  intro a c lt cov bad
  exact (r.minimal lt ⟨cov.2, cov.1⟩ bad).symm

private theorem reverse_double (d : Double O (MinimalForbidden O G) v) :
    Double (α := αᵒᵈ) O (MinimalForbidden (α := αᵒᵈ) O (flip G)) (toDual v) := by
  obtain ⟨hv, ⟨i, oi, iv⟩, ⟨j, oj, vj⟩⟩ := d
  exact ⟨hv, ⟨_, oj, vj.reverse⟩, ⟨_, oi, iv.reverse⟩⟩

private theorem MinimalForbidden.shorten_end (r : MinimalForbidden O G i j)
    (ou : O u) (iu : i < u) (uj : u < j) : G i u := by
  by_contra fail
  exact uj.ne (r.minimal iu ⟨.inl rfl, .inr ⟨uj, ou⟩⟩ fail).2

private theorem MinimalForbidden.same_end (r : MinimalForbidden O G i j)
    (s : MinimalForbidden O G i v) (oj : O j) (ov : O v) : j = v := by
  rcases lt_trichotomy j v with lt | eq | gt
  · exact absurd (s.shorten_end oj r.lt lt) r.forbidden
  · exact eq
  · exact absurd (r.shorten_end ov s.lt gt) s.forbidden

variable [BoundedOrder α]

namespace Four

private noncomputable abbrev pref (G : α → α → Prop) (v : α) := distance G ⊥ 4 v
private noncomputable abbrev suff (G : α → α → Prop) (v : α) := distance G v 4 ⊤

private theorem rev_pref (G : α → α → Prop) (v : α) :
    pref (α := αᵒᵈ) (flip G) (toDual v) = suff G v := reverse_distance G v ⊤ 4

private theorem rev_suff (G : α → α → Prop) (v : α) :
    suff (α := αᵒᵈ) (flip G) (toDual v) = pref G v := reverse_distance G ⊥ v 4

variable (h : MaximalRefusal O G ⊥ ⊤ 4)

include h in
private theorem gap (v : α) : 5 ≤ pref G v + suff G v :=
  h.refuses.distance_gap v

private theorem positive (bot : O ⊥) (top : O ⊤) (exc : ¬ O v) :
    1 ≤ pref G v ∧ 1 ≤ suff G v :=
  ⟨distance_pos (fun eq => exc (eq ▸ bot)), distance_pos (fun eq => exc (eq.symm ▸ top))⟩

include h

private theorem cost (r : MinimalForbidden O G i j) : pref G i + suff G j ≤ 3 := by
  have := critical_iff_distance.mp (h.critical r)
  unfold pref suff
  omega

private theorem suffix_mono (ou : O u) (vu : v ≤ u) : suff G u ≤ suff G v :=
  h.legal.suffix_mono ou vu

private theorem prefix_mono (ou : O u) (uv : u ≤ v) : pref G u ≤ pref G v :=
  h.legal.prefix_mono ou uv

/-- An ordinary site after a root start has strictly larger prefix distance. -/
private theorem later (r : MinimalForbidden O G i j) (ou : O u) (iu : i < u) :
    pref G i < pref G u :=
  r.later h.legal h.refuses (h.critical r) ou iu

private theorem same_start (r : MinimalForbidden O G i j) (s : MinimalForbidden O G u v)
    (oi : O i) (ou : O u) (eq : pref G i = pref G u) : i = u := by
  rcases lt_trichotomy i u with lt | e | gt
  · exact absurd eq (later h r ou lt).ne
  · exact e
  · exact absurd eq.symm (later h s oi gt).ne

private theorem same_finish (r : MinimalForbidden O G i j) (s : MinimalForbidden O G u v)
    (oj : O j) (ov : O v) (eq : suff G j = suff G v) : j = v := by
  rw [← rev_pref, ← rev_pref G v] at eq
  exact same_start (α := αᵒᵈ) h.reverse r.reverse s.reverse oj ov eq

/-- A double charge at suffix distance three rules out every ordinary prefix of length two. -/
private theorem lost_prefix (d : Double O (MinimalForbidden O G) v) (q : suff G v = 3)
    (ou : O u) : pref G u ≠ 2 := by
  intro p
  obtain ⟨ev, ⟨i, _, iv⟩, ⟨j, _, vj⟩⟩ := d
  have := cost h iv
  have := gap h v
  rcases lt_trichotomy u v with uv | eq | vu
  · have iu : i < u := lt_of_not_ge fun ui => by
      have := prefix_mono h ou ui
      omega
    have step : pref G u ≤ pref G i + 1 :=
      distance_compatible G ⊥ 4 iu (iv.shorten_end ou iu uv)
    omega
  · exact ev (eq ▸ ou)
  · have := later h vj ou vu
    omega

private theorem lost (d : Double O (MinimalForbidden O G) v) :
    (∀ u, O u → pref G u ≠ 2) ∨ (∀ u, O u → suff G u ≠ 2) := by
  by_cases q : suff G v = 3
  · exact .inl fun _ => lost_prefix h d q
  right
  have := gap h v
  obtain ⟨i, _, iv⟩ := d.2.1
  obtain ⟨j, _, vj⟩ := d.2.2
  have := cost h iv
  have := cost h vj
  have p : pref G v = 3 := by omega
  intro u ou
  rw [← rev_pref]
  exact lost_prefix h.reverse (reverse_double d) ((rev_suff G v).trans p) ou

omit h in
private theorem suffix_two (q : suff G v = 3) : ∃ u, suff G u = 2 := by
  have path : Path G v ⊤ 3 := by
    have spec := distance_spec G v 4 ⊤
    unfold suff at q
    rw [q] at spec
    exact spec.resolve_left (by decide)
  cases path with
  | @cons _ u _ _ lt edge tail =>
    have upper : suff G u ≤ 2 := distance_le (.inr tail)
    have lower : suff G v ≤ suff G u + 1 := by
      rcases distance_spec G u 4 ⊤ with sentinel | post
      · unfold suff at upper
        omega
      · exact distance_le (.inr (.cons lt edge post))
    exact ⟨u, by omega⟩

/-- Without an exceptional suffix of length two, an ordinary one separates
every possible mixed incoming pair ending at a short exceptional suffix. -/
private theorem left (bot : O ⊥) (top : O ⊤) (d : Double O (MinimalForbidden O G) v)
    (p : pref G v = 2) (none : ∀ u, ¬ O u → suff G u ≠ 2)
    (ew : ¬ O w) (qw : suff G w ≤ 2) (oi : O i) (r : MinimalForbidden O G i w) : False := by
  have := gap h v
  obtain ⟨a, _, av⟩ := d.2.1
  have := cost h av
  have q : suff G v = 3 := by omega
  obtain ⟨u, qu⟩ := suffix_two q
  have ou : O u := by_contra fun eu => none u eu qu
  have := gap h u
  have := none w ew
  have := (positive (G := G) bot top ew).2
  have := cost h r
  have := lost_prefix h d q oi
  have iu : i < u := lt_of_not_ge fun ui => by
    have := prefix_mono h ou ui
    omega
  have uw : u < w := lt_of_not_ge fun wu => by
    have := suffix_mono h ou wu
    omega
  have step : pref G u ≤ pref G i + 1 :=
    distance_compatible G ⊥ 4 iu (r.shorten_end ou iu uw)
  omega

private theorem right (bot : O ⊥) (top : O ⊤) (d : Double O (MinimalForbidden O G) v)
    (q : suff G v = 2) (none : ∀ u, ¬ O u → pref G u ≠ 2)
    (ew : ¬ O w) (pw : pref G w ≤ 2) (oj : O j) (r : MinimalForbidden O G w j) : False := by
  rw [← rev_pref] at q
  rw [← rev_suff] at pw
  apply left h.reverse top bot (reverse_double d) q _ ew pw oj r.reverse
  intro u eu
  exact (rev_suff G (ofDual u)).symm ▸ none _ eu

end Four

open Four in
/-- Minimal forbidden edges of a maximal refusal satisfy all four-block role constraints. -/
theorem MaximalRefusal.fourRoles (h : MaximalRefusal O G ⊥ ⊤ 4)
    (bot : O ⊥) (top : O ⊤) :
    FourRoles O (MinimalForbidden O G) (distance G ⊥ 4) (fun v => distance G v 4 ⊤) where
  gap := gap h
  positive := fun _ => positive bot top
  cost := fun _ _ => cost h
  start := fun _ _ _ _ => same_start h
  finish := fun _ _ _ _ => same_finish h
  incoming := fun _ _ _ r s => r.reverse.same_end s.reverse
  outgoing := fun _ _ _ r s => r.same_end s
  lost := fun _ => lost h
  left := fun _ d p none _ ew qw _ oi => left h bot top d p none ew qw oi
  right := fun _ d q none _ ew pw _ oj => right h bot top d q none ew pw oj

end Lupum.Order.Checkpoint

/-- info: 'Lupum.Order.Checkpoint.MaximalRefusal.fourRoles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.MaximalRefusal.fourRoles
