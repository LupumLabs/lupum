import Minerva.Process.Cubes.Joins
import Minerva.Process.Cubes.Fine

/-! # Vector systems: least common extensions, from first steps to classes

`hasJoinsUpTo_succ`: with left cancellation at every shift, least common extensions of classes
with a common extension of length at most `n` at every shift, and of two first steps with one of
length at most `n + 1`, give least common extensions of classes with one of length at most
`n + 1`. `hasJoins_of_atoms` assembles the lengths; `hasJoinsUpTo_zero` and `hasJoins_iff_upTo`
are the base and the bookkeeping. `hasMeets_of_hasJoins`: least common extensions give greatest
common prefixes. `hasJoins_of_forward`: under the forward cube axiom two classes with a common
extension have a least one.

The grid (`hasJoinsUpTo_succ_of_prefixCancel`). Classes `a :: f` and `b :: g` below a run `k`;
`L` is the least common extension of the first steps `a` and `b`, with `a :: U` and `b :: V` in
its class. One side (`joins_side_run`): seen from `a`, the least common extension `P` of `f` and
`U` (shorter `k`), with `U ++ q` in the class of `P`, gives `L ++ q` as the least common
extension of `a :: f` and `L`: the runs above `a :: P` are those above `L ++ q`. Then `q` and `s`
(the other side) lie below the tail of `k` after `L`, seen from `L`, and the answer is `L ++ Y`
with `Y` their least common extension seen from `L` (a shorter tail, since `L` is not empty).
Every leastness clause quantifies over all runs, of any length.

The grid needs cancellation of a common prefix only between runs (`PrefixCancel`) and least
common extensions only at the vectors of runs (`hasJoinsUpTo_succ_of_prefixCancel`,
`hasJoins_of_prefixCancel`): that is the form the forward cube axiom gives. Left cancellation at
every shift gives it (`prefixCancel_of_leftCancel`), and `hasJoinsUpTo_succ`,
`hasJoins_of_atoms` are corollaries. Under the forward cube axiom two distinct first steps `a`,
`b` of a class make the square `[a, b]` a prefix of it (`diamond_of_forward` at the empty run),
so `[a, b]` is their least common extension (`atomJoinsUpTo_of_forward`).

Meets (`hasMeets_of_hasJoins`): a common prefix class of greatest length is greatest, since its
least common extension with any other common prefix is again one, below the first of the two
classes. -/

namespace Minerva.Process.Cubes

open Relation

variable {Θ : Type*} [DecidableEq Θ]

namespace Grid

/-- A common prefix cancels between two runs. Under the forward cube axiom this holds
(`flips_cancel_left`) though `LeftCancel` may fail at a shift that is not reached. -/
def PrefixCancel (S : VSys Θ) : Prop :=
  ∀ z u v : List Θ, IsRun S (z ++ u) → Flips S (z ++ u) (z ++ v) → Flips (S.shift (vec z)) u v

variable {S : VSys Θ}

/-! ## The prefix order on classes -/

theorem flips_length {u v : List Θ} (h : Flips S u v) : u.length = v.length :=
  (perm_of_vec (flips_vec h)).length_eq

theorem isRun_of_flips {u q : List Θ} (hq : IsRun S q) (h : Flips S u q) : IsRun S u :=
  flips_isRun hq (flips_symm h)

theorem below_refl (l : List Θ) : Below S l l :=
  ⟨[], by simp only [List.append_nil]; exact ReflTransGen.refl⟩

theorem below_nil (q : List Θ) : Below S [] q := ⟨q, ReflTransGen.refl⟩

theorem isRun_of_below {l q : List Θ} (hq : IsRun S q) (h : Below S l q) : IsRun S l := by
  obtain ⟨v, hv⟩ := h
  exact isRun_of_prefix (isRun_of_flips hq hv) (List.prefix_append l v)

theorem length_le_of_below {l q : List Θ} (h : Below S l q) : l.length ≤ q.length := by
  obtain ⟨v, hv⟩ := h
  have := flips_length hv
  rw [List.length_append] at this
  omega

theorem below_flips_right {l q q' : List Θ} (h : Below S l q) (hq : Flips S q q') :
    Below S l q' := by
  obtain ⟨v, hv⟩ := h
  exact ⟨v, hv.trans hq⟩

/-- `Below` is transitive towards a run. -/
theorem below_trans {l m q : List Θ} (hq : IsRun S q) (h1 : Below S l m) (h2 : Below S m q) :
    Below S l q := by
  obtain ⟨v, hv⟩ := h1
  obtain ⟨w, hw⟩ := h2
  refine ⟨v ++ w, ?_⟩
  rw [← List.append_assoc]
  exact (flips_symm (flips_append_right (flips_symm hv) (isRun_of_flips hq hw))).trans hw

/-- A flip of a prefix keeps the prefix relation. -/
theorem below_flips_prefix {l l' m q : List Θ} (hq : IsRun S q) (h : Flips S l l')
    (hb : Below S (l ++ m) q) : Below S (l' ++ m) q :=
  below_flips_left hq (flips_append_right h (isRun_of_below hq hb)) hb

/-- The prefix relation seen from the end of a run `z` gives the prefix relation after `z`. -/
theorem below_append_left {z u w : List Θ} (hz : IsRun S z) (h : Below (S.shift (vec z)) u w) :
    Below S (z ++ u) (z ++ w) := by
  obtain ⟨v, hv⟩ := h
  exact ⟨v, by rw [List.append_assoc]; exact flips_append_left hz hv⟩

theorem prefixCancel_of_leftCancel (cancel : ∀ x, LeftCancel (S.shift x)) : PrefixCancel S :=
  fun z u v _ hf => by
    have h0 : Flips (S.shift 0) (z ++ u) (z ++ v) := by rw [shift_zero_self]; exact hf
    have h1 := flips_cancel_prefix cancel z 0 h0
    rwa [zero_add] at h1

/-- Prefix cancellation is seen from the end of every run. -/
theorem prefixCancel_shift (cancel : PrefixCancel S) {z : List Θ} (hz : IsRun S z) :
    PrefixCancel (S.shift (vec z)) := fun z' u v hu hf => by
  have h1 := cancel (z ++ z') u v
    (by rw [List.append_assoc]; exact isRun_append_iff.mpr ⟨hz, hu⟩)
    (by rw [List.append_assoc, List.append_assoc]; exact flips_append_left hz hf)
  rwa [shift_shift, ← vec_append]

/-- With prefix cancellation, a prefix `z ++ u` of the class of `z ++ w` gives the prefix `u` of
`w` seen from the end of `z`. -/
theorem below_cancel_run (cancel : PrefixCancel S) {z u w q : List Θ} (hq : IsRun S q)
    (hzw : Flips S (z ++ w) q) (h : Below S (z ++ u) q) : Below (S.shift (vec z)) u w := by
  obtain ⟨v, hv⟩ := h
  rw [List.append_assoc] at hv
  exact ⟨v, cancel z (u ++ v) w (isRun_of_flips hq hv) (hv.trans (flips_symm hzw))⟩

/-! ## One side of the grid -/

/-- With `L` above the first step `a` (through `a :: U`) and below a run `k` above `a :: f`,
there is `q` with `L ++ q` the least common extension of `a :: f` and `L`. -/
theorem joins_side_run (cancel : PrefixCancel S) {n : ℕ} {a : Θ}
    (ih : HasJoinsUpTo (S.shift (vec [a])) n) {k f L U : List Θ} (hk : IsRun S k)
    (hkn : k.length ≤ n + 1) (hf : Below S (a :: f) k) (hU : Flips S ([a] ++ U) L)
    (hLk : Below S L k) :
    ∃ q, Below S (L ++ q) k ∧ (∀ m, IsRun S m → Below S (L ++ q) m → Below S (a :: f) m) ∧
      ∀ m, IsRun S m → Below S (a :: f) m → Below S L m → Below S (L ++ q) m := by
  obtain ⟨z, hz⟩ := hf
  have hz' : Flips S ([a] ++ (f ++ z)) k := hz
  have hrun := isRun_append_iff.mp (isRun_of_flips hk hz')
  have hlen : (f ++ z).length ≤ n := by
    have := flips_length hz'
    simp only [List.length_append, List.length_singleton] at this ⊢
    omega
  have hUk := below_cancel_run cancel hk hz' (below_flips_left hk (flips_symm hU) hLk)
  obtain ⟨P, hfP, hUP, hP⟩ := ih (f ++ z) f U hlen hrun.2 ⟨z, ReflTransGen.refl⟩ hUk
  obtain ⟨q, hq⟩ := hUP
  -- the runs above `a :: P` are the runs above `L ++ q`
  have up1 : ∀ m, IsRun S m → Below S ([a] ++ P) m → Below S (L ++ q) m := fun m hm h =>
    below_flips_prefix hm hU (by
      rw [List.append_assoc]
      exact below_flips_left hm (flips_append_left hrun.1 (flips_symm hq)) h)
  have up2 : ∀ m, IsRun S m → Below S (L ++ q) m → Below S ([a] ++ P) m := fun m hm h => by
    have h1 := below_flips_prefix hm (flips_symm hU) h
    rw [List.append_assoc] at h1
    exact below_flips_left hm (flips_append_left hrun.1 hq) h1
  refine ⟨q, up1 k hk (below_flips_right (below_append_left hrun.1
      (hP _ hrun.2 ⟨z, ReflTransGen.refl⟩ hUk)) hz'), fun m hm h => ?_, fun m hm hfm hLm => ?_⟩
  · exact below_trans hm (below_append_left hrun.1 hfP) (up2 m hm h)
  · obtain ⟨t, ht⟩ := hfm
    have ht' : Flips S ([a] ++ (f ++ t)) m := ht
    have hrm := isRun_append_iff.mp (isRun_of_flips hm ht')
    have hUm := below_cancel_run cancel hm ht' (below_flips_left hm (flips_symm hU) hLm)
    exact up1 m hm (below_flips_right (below_append_left hrun.1
      (hP _ hrm.2 ⟨t, ReflTransGen.refl⟩ hUm)) ht')

end Grid

open Grid

/-! ## From first steps to classes -/

/-- A common extension of length zero forces both classes empty. -/
theorem hasJoinsUpTo_zero (S : VSys Θ) : HasJoinsUpTo S 0 := by
  intro k a b hk _ ha hb
  have h0 : ∀ l : List Θ, Below S l k → l = [] := by
    intro l hl
    have := length_le_of_below hl
    exact List.eq_nil_of_length_eq_zero (by omega)
  rw [h0 a ha, h0 b hb]
  exact ⟨[], below_refl _, below_refl _, fun q _ _ _ => below_nil q⟩

theorem hasJoins_iff_upTo (S : VSys Θ) : HasJoins S ↔ ∀ n, HasJoinsUpTo S n :=
  ⟨fun h _ k a b _ hk ha hb => h k a b hk ha hb,
    fun h k a b hk ha hb => h k.length k a b le_rfl hk ha hb⟩

/-- The grid: from first steps to classes, one length at a time, with prefix cancellation and
least common extensions seen from the end of every run. -/
theorem hasJoinsUpTo_succ_of_prefixCancel (S : VSys Θ) (cancel : PrefixCancel S) (n : ℕ)
    (ih : ∀ z, IsRun S z → HasJoinsUpTo (S.shift (vec z)) n) (atoms : AtomJoinsUpTo S (n + 1)) :
    HasJoinsUpTo S (n + 1) := by
  intro k f g hkn hk hf hg
  rcases f with _ | ⟨a, f⟩
  · exact ⟨g, below_nil g, below_refl g, fun _ _ _ h => h⟩
  rcases g with _ | ⟨b, g⟩
  · exact ⟨a :: f, below_refl _, below_nil _, fun _ _ h _ => h⟩
  have first : ∀ m, Below S (a :: f) m → Below S (b :: g) m → Below S [a] m ∧ Below S [b] m :=
    fun m h1 h2 => ⟨below_of_below_append (l := [a]) (m := f) h1,
      below_of_below_append (l := [b]) (m := g) h2⟩
  obtain ⟨L, haL, hbL, hL⟩ := atoms k a b hkn hk (first k hf hg).1 (first k hf hg).2
  have hLk := hL k hk (first k hf hg).1 (first k hf hg).2
  obtain ⟨U, hU⟩ := haL
  obtain ⟨V, hV⟩ := hbL
  obtain ⟨q, hqk, hq1, hq2⟩ :=
    joins_side_run cancel (ih _ (isRun_of_below hk (first k hf hg).1)) hk hkn hf hU hLk
  obtain ⟨s, hsk, hs1, hs2⟩ :=
    joins_side_run cancel (ih _ (isRun_of_below hk (first k hf hg).2)) hk hkn hg hV hLk
  obtain ⟨w, hw⟩ := hLk
  have hrun := isRun_append_iff.mp (isRun_of_flips hk hw)
  have hlen : w.length ≤ n := by
    have h1 := flips_length hw
    have h2 := flips_length hU
    simp only [List.length_append, List.length_singleton] at h1 h2
    omega
  have hqw := below_cancel_run cancel hk hw hqk
  have hsw := below_cancel_run cancel hk hw hsk
  obtain ⟨Y, hqY, hsY, hY⟩ := ih L hrun.1 w q s hlen hrun.2 hqw hsw
  have hYrun : IsRun S (L ++ Y) :=
    isRun_append_iff.mpr ⟨hrun.1, isRun_of_below hrun.2 (hY w hrun.2 hqw hsw)⟩
  refine ⟨L ++ Y, hq1 _ hYrun (below_append_left hrun.1 hqY),
    hs1 _ hYrun (below_append_left hrun.1 hsY), fun m hm hfm hgm => ?_⟩
  have hLm := hL m hm (first m hfm hgm).1 (first m hfm hgm).2
  have hqm := hq2 m hm hfm hLm
  have hsm := hs2 m hm hgm hLm
  obtain ⟨t, ht⟩ := hLm
  have htr := isRun_append_iff.mp (isRun_of_flips hm ht)
  exact below_flips_right (below_append_left htr.1
    (hY t htr.2 (below_cancel_run cancel hm ht hqm) (below_cancel_run cancel hm ht hsm))) ht

/-- The grid assembled: induction on the length over the ends of all runs. -/
theorem hasJoins_of_prefixCancel (S : VSys Θ) (cancel : PrefixCancel S)
    (atoms : ∀ z, IsRun S z → ∀ n, AtomJoinsUpTo (S.shift (vec z)) n) : HasJoins S := by
  have key : ∀ n z, IsRun S z → HasJoinsUpTo (S.shift (vec z)) n := by
    intro n
    induction n with
    | zero => exact fun z _ => hasJoinsUpTo_zero _
    | succ n ih =>
      intro z hz
      refine hasJoinsUpTo_succ_of_prefixCancel (S.shift (vec z)) (prefixCancel_shift cancel hz) n
        (fun z' hz' => ?_) (atoms z hz (n + 1))
      rw [shift_shift, ← vec_append]
      exact ih _ (isRun_append_iff.mpr ⟨hz, hz'⟩)
  intro k a b hk ha hb
  have h0 := key k.length [] (isRun_of_prefix hk ⟨k, rfl⟩)
  rw [shift_nil] at h0
  exact h0 k a b le_rfl hk ha hb

/-- From first steps to classes, one length at a time. -/
theorem hasJoinsUpTo_succ (S : VSys Θ) (cancel : ∀ x, LeftCancel (S.shift x)) (n : ℕ)
    (ih : ∀ x, HasJoinsUpTo (S.shift x) n) (atoms : AtomJoinsUpTo S (n + 1)) :
    HasJoinsUpTo S (n + 1) :=
  hasJoinsUpTo_succ_of_prefixCancel S (prefixCancel_of_leftCancel cancel) n
    (fun z _ => ih (vec z)) atoms

/-- Left cancellation and least common extensions of first steps, at every shift, give least
common extensions of classes. -/
theorem hasJoins_of_atoms (S : VSys Θ) (cancel : ∀ x, LeftCancel (S.shift x))
    (atoms : ∀ x n, AtomJoinsUpTo (S.shift x) n) : HasJoins S :=
  hasJoins_of_prefixCancel S (prefixCancel_of_leftCancel cancel) fun z _ n => atoms (vec z) n

/-! ## Meets -/

/-- Least common extensions give greatest common prefixes: the prefixes of a class form a
lattice. -/
theorem hasMeets_of_hasJoins (S : VSys Θ) (h : HasJoins S) : HasMeets S := by
  classical
  intro r a b hr ha hb
  have har : IsRun S a := isRun_of_below hr ha
  have hbr : IsRun S b := isRun_of_below hr hb
  let D : ℕ → Prop := fun k => ∃ m : List Θ, m.length = k ∧ Below S m a ∧ Below S m b
  have hD0 : D 0 := ⟨[], rfl, below_nil a, below_nil b⟩
  obtain ⟨m, hml, hma, hmb⟩ := Nat.findGreatest_spec (P := D) (Nat.zero_le a.length) hD0
  refine ⟨m, hma, hmb, fun n hna hnb => ?_⟩
  obtain ⟨j, hmj, hnj, hj⟩ := h a m n har hma hna
  have hja := hj a har hma hna
  have hjb := hj b hbr hmb hnb
  have hjle : j.length ≤ m.length := by
    rw [hml]
    exact Nat.le_findGreatest (length_le_of_below hja) ⟨j, rfl, hja, hjb⟩
  obtain ⟨z, hz⟩ := hmj
  have hz0 : z = [] := by
    have := flips_length hz
    rw [List.length_append] at this
    exact List.eq_nil_of_length_eq_zero (by omega)
  subst hz0
  rw [List.append_nil] at hz
  exact below_flips_right hnj (flips_symm hz)

/-! ## The forward cube axiom -/

/-- Under the forward cube axiom two first steps `a ≠ b` of a class have the least common
extension `[a, b]`. -/
theorem atomJoinsUpTo_of_forward {S : VSys Θ} (h : ForwardCube S) (n : ℕ) :
    AtomJoinsUpTo S n := by
  intro k a b _ hk ha hb
  by_cases hab : a = b
  · subst hab
    exact ⟨[a], below_refl _, below_refl _, fun _ _ h _ => h⟩
  · obtain ⟨hab1, hba1, -⟩ := diamond_of_forward h (x := []) hab hk ha hb
    exact ⟨[a, b], ⟨[b], ReflTransGen.refl⟩,
      ⟨[a], ReflTransGen.single (Flip.mk [] [] b a (Ne.symm hab) hba1 hab1)⟩,
      fun q hq hqa hqb => (diamond_of_forward h (x := []) hab hq hqa hqb).2.2⟩

/-- Under the forward cube axiom two classes with a common extension have a least one. -/
theorem hasJoins_of_forward (S : VSys Θ) (h : ForwardCube S) : HasJoins S :=
  hasJoins_of_prefixCancel S (fun _ _ _ hu hf => flips_cancel_left h hu hf)
    fun _ hz n => atomJoinsUpTo_of_forward (forwardCube_shift h hz) n

end Minerva.Process.Cubes

/-- info: 'Minerva.Process.Cubes.Grid.flips_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.Grid.flips_length

/-- info: 'Minerva.Process.Cubes.Grid.isRun_of_flips' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.Grid.isRun_of_flips

/-- info: 'Minerva.Process.Cubes.Grid.below_refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.Grid.below_refl

/-- info: 'Minerva.Process.Cubes.Grid.below_nil' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.Grid.below_nil

/-- info: 'Minerva.Process.Cubes.Grid.isRun_of_below' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.Grid.isRun_of_below

/-- info: 'Minerva.Process.Cubes.Grid.length_le_of_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.Grid.length_le_of_below

/-- info: 'Minerva.Process.Cubes.Grid.below_flips_right' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.Grid.below_flips_right

/-- info: 'Minerva.Process.Cubes.Grid.below_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.Grid.below_trans

/-- info: 'Minerva.Process.Cubes.Grid.below_flips_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.Grid.below_flips_prefix

/-- info: 'Minerva.Process.Cubes.Grid.below_append_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.Grid.below_append_left

/-- info: 'Minerva.Process.Cubes.Grid.prefixCancel_of_leftCancel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.Grid.prefixCancel_of_leftCancel

/-- info: 'Minerva.Process.Cubes.Grid.prefixCancel_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.Grid.prefixCancel_shift

/-- info: 'Minerva.Process.Cubes.Grid.below_cancel_run' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.Grid.below_cancel_run

/-- info: 'Minerva.Process.Cubes.Grid.joins_side_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.Grid.joins_side_run

/-- info: 'Minerva.Process.Cubes.hasJoinsUpTo_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.hasJoinsUpTo_zero

/-- info: 'Minerva.Process.Cubes.hasJoins_iff_upTo' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.hasJoins_iff_upTo

/-- info: 'Minerva.Process.Cubes.hasJoinsUpTo_succ_of_prefixCancel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.hasJoinsUpTo_succ_of_prefixCancel

/-- info: 'Minerva.Process.Cubes.hasJoins_of_prefixCancel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.hasJoins_of_prefixCancel

/-- info: 'Minerva.Process.Cubes.hasJoinsUpTo_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.hasJoinsUpTo_succ

/-- info: 'Minerva.Process.Cubes.hasJoins_of_atoms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.hasJoins_of_atoms

/-- info: 'Minerva.Process.Cubes.hasMeets_of_hasJoins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.hasMeets_of_hasJoins

/-- info: 'Minerva.Process.Cubes.atomJoinsUpTo_of_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.atomJoinsUpTo_of_forward

/-- info: 'Minerva.Process.Cubes.hasJoins_of_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.hasJoins_of_forward
