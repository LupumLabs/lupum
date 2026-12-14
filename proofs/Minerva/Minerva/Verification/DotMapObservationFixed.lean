import Minerva.Verification.DotMapObservationAdaptive
import Mathlib.Data.Finset.Max

/-! Fixed delivery lists cannot react to a masking live sibling. Their
exact power is captured by rankings that expose each dot after any small
set of blockers. Equal ranks are harmless because only strict wins count. -/

noncomputable section

namespace Minerva.Verification.DotMapRekey.Display

open scoped Classical

variable {D I : Type} {k : Nat}

/-- Each copy receives its own predetermined sequence. The observer gets
every intermediate key-presence bit on every copy. -/
def Fixed (D I : Type) [Fintype D] (k : Nat) : Prop :=
  ∃ ms : I → List (State D), ∀ a b, (lives a).card ≤ k → (lives b).card ≤ k →
    (∀ i, transcript a (ms i) = transcript b (ms i)) → a = b

/-- A copy must let the selected dot outlast every blocker at once. -/
def Suitable (rank : I → D → Nat) (k : Nat) : Prop :=
  ∀ d (block : Finset D), d ∉ block → block.card ≤ k →
    ∃ i, ∀ e ∈ block, rank i e < rank i d

/-- Number of cuts before the first cumulative removal, including zero
for a removal in the very first delivery. -/
private def duration (q : State D) : List (State D) → D → Nat
  | [], _ => 0
  | m :: ms, d =>
      if merge q m d = .removed then 0 else duration (merge q m) ms d + 1

private theorem outlasts {q r : State D} {ms : List (State D)}
    (mem : r ∈ cuts q ms) {d e : D} (kept : r d ≠ .removed) (lost : r e = .removed) :
    q d ≠ .removed ∧ duration q ms e < duration q ms d := by
  induction ms generalizing q with
  | nil => simp [cuts] at mem
  | cons m ms ih =>
    have prior (h : merge q m d ≠ .removed) : q d ≠ .removed := by
      intro removed
      apply h
      unfold merge
      rw [removed]
      cases m d <;> rfl
    rcases List.mem_cons.mp mem with eq | later
    · subst r
      exact ⟨prior kept, by simp [duration, kept, lost]⟩
    · obtain ⟨still, smaller⟩ := ih later
      refine ⟨prior still, ?_⟩
      simp only [duration, if_neg still]
      split <;> omega

private theorem required [Fintype D] {ms : I → List (State D)}
    (sep : ∀ a b, (lives a).card ≤ k → (lives b).card ≤ k →
      (∀ i, transcript a (ms i) = transcript b (ms i)) → a = b) :
    Suitable (fun i => duration empty (ms i)) k := by
  intro d block free small
  let a : State D := fun e => if e ∈ block then live else .unseen
  let b : State D := fun e => if e ∈ block then live else if e = d then .removed else .unseen
  have ha : lives a = block := by ext e; simp [a, live]
  have hb : lives b = block := by
    ext e
    by_cases eq : e = d <;> simp [b, eq, live, free]
  by_contra missing
  have same : a = b := by
    apply sep a b (by rwa [ha]) (by rwa [hb])
    intro i
    rw [← merge_empty a, ← merge_empty b, transcript_eq, transcript_eq]
    apply List.map_congr_left
    intro q mem
    by_cases cut : q d = .removed
    · have equal : merge a q = merge b q := by
        funext e
        by_cases eq : e = d
        · subst e
          simp [merge, cut, a, b, free, Cell.merge]
        · simp [merge, a, b, eq]
      simp only [bit, decide_eq_decide, Shows, equal]
    · have mask : ∃ e ∈ block, q e ≠ .removed := by
        by_contra! none
        exact missing ⟨i, fun e he => (outlasts mem cut (none e he)).2⟩
      obtain ⟨e, he, kept⟩ := mask
      have shows (s : State D) (held : s e = live) : Shows s q := by
        by_contra absent
        exact kept (((absent_iff s q).mp absent).1 e held)
      exact decide_eq_decide.mpr (iff_of_true
        (shows a (by simp [a, he])) (shows b (by simp [b, he])))
  have clash := congrFun same d
  simp [a, b, free] at clash

private theorem ranked [Fintype D] (r : D → Nat) :
    ∃ ds : List D, ds.Nodup ∧ (∀ d, d ∈ ds) ∧ ds.Pairwise (fun d e => r d ≤ r e) := by
  let le := fun x y => decide (r x ≤ r y)
  let ds := (Finset.univ : Finset D).toList
  refine ⟨ds.mergeSort le, (List.mergeSort_perm ds le).symm.nodup Finset.univ.nodup_toList,
    fun d => List.mem_mergeSort.mpr (Finset.mem_toList.mpr (Finset.mem_univ _)), ?_⟩
  have trans : ∀ a b c, le a b = true → le b c = true → le a c = true := by
    simp only [le, decide_eq_true_eq]
    exact fun _ _ _ h g => h.trans g
  have total : ∀ a b, (le a b || le b a) = true := by
    simp only [le, Bool.or_eq_true, decide_eq_true_eq]
    exact fun _ _ => le_total _ _
  simpa only [le, decide_eq_true_eq] using List.pairwise_mergeSort trans total ds

/-- Necessity uses arbitrary lists of raw merges and compares unseen with
removed underneath the same live blockers. Sufficiency sorts the dots by
each rank and runs a sweep. This also covers empty types and zero copies. -/
theorem fixed_iff (D I : Type) [Fintype D] (k : Nat) :
    Fixed D I k ↔ ∃ rank : I → D → Nat, Suitable rank k := by
  constructor
  · rintro ⟨ms, sep⟩
    exact ⟨_, required (ms := ms) sep⟩
  · rintro ⟨rank, suitable⟩
    choose order nodup all sorted using fun i => ranked (rank i)
    refine ⟨fun i => sweep (order i), fun a b sparse _ same => ?_⟩
    funext d
    obtain ⟨i, wins⟩ :=
      suitable d ((lives a).erase d) (Finset.notMem_erase _ _) (Finset.card_erase_le.trans sparse)
    obtain ⟨pre, post, split, _⟩ := List.eq_append_cons_of_mem (all i d)
    have row := same i
    rw [read_sweep a (nodup i), read_sweep b (nodup i)] at row
    apply sweep_recovers row split
    intro e he held
    have nd := nodup i
    have ord := sorted i
    rw [split] at nd ord
    have fresh := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1
    have ne : e ≠ d := fun h => fresh (h ▸ he)
    have later := (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1 e he
    exact (not_lt_of_ge later) (wins e (Finset.mem_erase.mpr ⟨ne, mem_lives.mpr held⟩))

/-- If the admission budget can fill one live dot per copy, an adversary
can make a row maximum live on each copy. Every dot must itself be one
of those maxima. Conversely, each dot can have a dedicated copy. -/
theorem fixed_small (D I : Type) [Fintype D] [Fintype I] (few : Fintype.card I ≤ k) :
    Fixed D I k ↔ Fintype.card D ≤ Fintype.card I := by
  rw [fixed_iff]
  constructor
  · rintro ⟨rank, ok⟩
    by_contra short
    have existsD : (Finset.univ : Finset D).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
    choose top _ maximum using fun i => Finset.univ.exists_max_image (rank i) existsD
    have bound : (Finset.univ.image top).card ≤ Fintype.card I :=
      Finset.card_image_le.trans_eq Finset.card_univ
    obtain ⟨d, _, free⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show (Finset.univ.image top).card < (Finset.univ : Finset D).card by
        rw [Finset.card_univ]; omega)
    obtain ⟨i, win⟩ := ok d _ free (bound.trans few)
    exact (not_lt_of_ge (maximum i d (Finset.mem_univ _)))
      (win _ (Finset.mem_image_of_mem top (Finset.mem_univ i)))
  · intro size
    obtain ⟨assign⟩ := Function.Embedding.nonempty_iff_card_le.mpr size
    refine ⟨fun i d => if assign d = i then 1 else 0, fun d block free _ =>
      ⟨assign d, fun e he => ?_⟩⟩
    have ne : assign e ≠ assign d := fun eq => free (assign.injective eq ▸ he)
    simp [ne]

/-- A nonmaximum dot needs at least k rows beating any specified rival.
Otherwise block it by that rival and one row maximum per remaining win. -/
private theorem wins [Fintype I] {rank : I → D → Nat} (ok : Suitable rank k)
    (top : I → D) (maximum : ∀ i d, rank i d ≤ rank i (top i))
    {d e : D} (ne : d ≠ e) (low : d ∉ Finset.univ.image top) :
    k ≤ (Finset.univ.filter fun i => rank i e < rank i d).card := by
  let rows := Finset.univ.filter fun i => rank i e < rank i d
  by_contra short
  have small : (insert e (rows.image top)).card ≤ k :=
    (Finset.card_insert_le ..).trans (Nat.succ_le_of_lt
      (lt_of_le_of_lt Finset.card_image_le (lt_of_not_ge short)))
  have free : d ∉ insert e (rows.image top) := by
    rw [Finset.mem_insert, not_or]
    exact ⟨ne, fun h => low (Finset.image_mono top (Finset.subset_univ rows) h)⟩
  obtain ⟨i, beat⟩ := ok d _ free small
  have mem : i ∈ rows := Finset.mem_filter.mpr ⟨Finset.mem_univ _, beat e (Finset.mem_insert_self ..)⟩
  exact (not_lt_of_ge (maximum i d)) (beat _ (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem top mem)))

/-- With two dots left over after choosing a maximum per copy, the two
opposite comparisons of these dots require disjoint sets of k wins. -/
theorem twice [Fintype D] [Fintype I] (works : Fixed D I k)
    (many : Fintype.card I + 1 < Fintype.card D) : 2 * k ≤ Fintype.card I := by
  obtain ⟨rank, ok⟩ := (fixed_iff ..).mp works
  have existsD : (Finset.univ : Finset D).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
  choose top _ maximum using fun i => Finset.univ.exists_max_image (rank i) existsD
  have high : ∀ i d, rank i d ≤ rank i (top i) := fun i d => maximum i d (Finset.mem_univ _)
  let maxima := Finset.univ.image top
  have bound : maxima.card ≤ Fintype.card I := Finset.card_image_le.trans_eq Finset.card_univ
  obtain ⟨d, _, lo⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show maxima.card < (Finset.univ : Finset D).card by rw [Finset.card_univ]; omega)
  obtain ⟨e, _, other⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (insert d maxima).card < (Finset.univ : Finset D).card by
      rw [Finset.card_univ, Finset.card_insert_of_notMem lo]; omega)
  rw [Finset.mem_insert, not_or] at other
  let left := Finset.univ.filter fun i => rank i e < rank i d
  let right := Finset.univ.filter fun i => rank i d < rank i e
  have disjoint : Disjoint left right := Finset.disjoint_left.mpr fun _ h g =>
    (not_lt_of_ge (Finset.mem_filter.mp h).2.le) (Finset.mem_filter.mp g).2
  rw [Nat.two_mul]
  exact (Nat.add_le_add (wins ok top high (Ne.symm other.1) lo) (wins ok top high other.1 other.2)).trans
    ((Finset.card_union_of_disjoint disjoint).symm.le.trans (Finset.card_le_univ _))

/-- Give one dot priority on each copy, with a possible extra dot second
everywhere. A set of fewer than one blocker per copy misses a priority. -/
private theorem one_extra [Fintype D] [Fintype I] (plenty : k < Fintype.card I)
    (small : Fintype.card D ≤ Fintype.card I + 1) : Fixed D I k := by
  obtain ⟨id⟩ := Function.Embedding.nonempty_iff_card_le.mpr
    (show Fintype.card D ≤ Fintype.card (Option I) by rwa [Fintype.card_option])
  let rank (i : I) (d : D) := if id d = some i then 2 else if id d = none then 1 else 0
  refine (fixed_iff ..).mpr ⟨rank, ?_⟩
  intro d block free bound
  cases hd : id d with
  | some i =>
    refine ⟨i, fun e he => ?_⟩
    have ne : id e ≠ some i := fun eq => free (id.injective (eq.trans hd.symm) ▸ he)
    simp only [rank, hd, ne, if_true, if_false]
    split <;> decide
  | none =>
    have missing : ∃ i : I, some i ∉ block.image id := by
      by_contra! all
      have big : (Finset.univ : Finset I).card ≤ (block.image id).card :=
        Finset.card_le_card_of_injOn some (fun i _ => all i) (fun _ _ _ _ h => Option.some.inj h)
      rw [Finset.card_univ] at big
      exact (not_lt_of_ge (big.trans (Finset.card_image_le.trans bound))) plenty
    obtain ⟨i, unused⟩ := missing
    refine ⟨i, fun e he => ?_⟩
    have ne : id e ≠ none := fun eq => free (id.injective (eq.trans hd.symm) ▸ he)
    have other : id e ≠ some i := fun eq => unused (Finset.mem_image.mpr ⟨e, he, eq⟩)
    simp [rank, other, hd, ne]

/-- Exact threshold throughout the range strictly between k and 2k copies. -/
theorem fixed_threshold (D I : Type) [Fintype D] [Fintype I]
    (plenty : k < Fintype.card I) (few : Fintype.card I < 2 * k) :
    Fixed D I k ↔ Fintype.card D ≤ Fintype.card I + 1 :=
  ⟨fun works => le_of_not_gt (fun many => (not_le_of_gt few) (twice works many)),
    one_extra plenty⟩

/-- In particular, on five dots with at most two live, the adaptive
optimum is three copies. Even arbitrarily long fixed lists need more. -/
theorem five_dots :
    Adaptive (Fin 5) (Fin 3) 2 ∧ ¬ Fixed (Fin 5) (Fin 3) 2 ∧ Fixed (Fin 5) (Fin 4) 2 := by
  rw [adaptive_iff, fixed_threshold _ _ (by decide) (by decide)]
  exact ⟨by decide, by decide, one_extra (by decide) (by decide)⟩

/-- Label each dot by the set of its comparison patterns against rivals
ranked no higher on a reference copy. A repeated label would put some
middle dot below one of two blockers on every copy. -/
theorem fixed_bound [Fintype D] [Fintype I] (ref : I) (two : 2 ≤ k)
    (works : Fixed D I k) : Fintype.card D ≤ 2 ^ 2 ^ (Fintype.card I - 1) := by
  obtain ⟨rank, ok⟩ := (fixed_iff ..).mp works
  let color (x y : D) (j : {i : I // i ≠ ref}) := decide (rank j x < rank j y)
  let label (x : D) (c : {i : I // i ≠ ref} → Bool) :=
    decide (∃ y, x ≠ y ∧ rank ref y ≤ rank ref x ∧ color x y = c)
  have apart (x y : D) (ne : x ≠ y) (le : rank ref y ≤ rank ref x) : label x ≠ label y := by
    intro equal
    have same := congrFun equal (color x y)
    simp only [label, decide_eq_decide] at same
    obtain ⟨z, yz, _, matchColor⟩ := same.mp ⟨y, ne, le, rfl⟩
    have small : ({x, z} : Finset D).card ≤ k :=
      (Finset.card_insert_le ..).trans (by simpa using two)
    obtain ⟨i, beat⟩ := ok y {x, z} (by simp [ne.symm, yz]) small
    have low := beat x (by simp)
    have high := beat z (by simp)
    have other : i ≠ ref := fun eq => (not_lt_of_ge le) (eq ▸ low)
    have clash := congrFun matchColor ⟨i, other⟩
    simp only [color, decide_eq_decide] at clash
    exact (not_lt_of_ge high.le) (clash.mpr low)
  have inj : Function.Injective label := by
    intro x y equal
    by_contra ne
    rcases le_total (rank ref x) (rank ref y) with le | le
    · exact apart y x (Ne.symm ne) le equal.symm
    · exact apart x y ne le equal
  have count : Fintype.card {i : I // i ≠ ref} = Fintype.card I - 1 := by
    rw [Fintype.card_subtype_compl (· = ref), Fintype.card_subtype_eq]
  simpa only [Fintype.card_fun, Fintype.card_bool, count] using
    Fintype.card_le_of_injective label inj

end Minerva.Verification.DotMapRekey.Display

/-- info: 'Minerva.Verification.DotMapRekey.Display.fixed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.fixed_iff

/-- info: 'Minerva.Verification.DotMapRekey.Display.fixed_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.fixed_small

/-- info: 'Minerva.Verification.DotMapRekey.Display.twice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.twice

/-- info: 'Minerva.Verification.DotMapRekey.Display.fixed_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.fixed_threshold

/-- info: 'Minerva.Verification.DotMapRekey.Display.five_dots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.five_dots

/-- info: 'Minerva.Verification.DotMapRekey.Display.fixed_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.fixed_bound
