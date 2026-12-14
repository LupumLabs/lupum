import Minerva.Verification.DotMapObservation

/-! Finite adaptive experiments against independent copies of the same
receiver. At each node the observer chooses a copy and a message, updating
that copy permanently. The only reply is presence of the sole key. -/

noncomputable section

namespace Minerva.Verification.DotMapRekey.Display

open scoped Classical

variable {D I : Type}

/-- The tree is free to interleave copies, revisit a copy or stop early.
An initial read is the special case of delivering the empty frame. -/
inductive Plan (D I : Type) where
  | done (guess : State D)
  | test (copy : I) (message : State D) (yes no : Plan D I)

/-- Record the complete reply stream as well as the leaf reached. -/
def Plan.run : Plan D I → (I → State D) → List Bool × State D
  | .done a, _ => ([], a)
  | .test i m yes no, c =>
    let r := merge (c i) m
    let next := Function.update c i r
    if Present r then Prod.map (true :: ·) id (yes.run next)
    else Prod.map (false :: ·) id (no.run next)

def Adaptive (D I : Type) [Fintype D] (k : Nat) : Prop :=
  ∃ p : Plan D I, ∀ a, (lives a).card ≤ k → (p.run (fun _ => a)).2 = a

private def full : State D := fun _ => live

private theorem full_shows (q : State D) :
    Shows full q ↔ ∃ d, q d ≠ .removed := by
  unfold Shows Present
  apply exists_congr
  intro d
  cases h : q d <;> simp [merge, full, h, live, Cell.merge]

private theorem shows_of_live {s q : State D} {d : D}
    (held : s d = live) (kept : q d ≠ .removed) : Shows s q := by
  refine ⟨d, ?_⟩
  cases h : q d <;> simp [h, merge, held, live, Cell.merge] at kept ⊢

private def Valid (q : I → State D) (w : I → Option D) : Prop :=
  ∀ i d, w i = some d → q i d ≠ .removed

private def Held (s : State D) (w : I → Option D) : Prop :=
  ∀ i d, w i = some d → s d = live

/-- Keep the latest surviving witness on each copy along the all-live path.
A destructive merge cannot bring back a previously removed witness. -/
private theorem extend (q : I → State D) (i : I) (m : State D) (w : I → Option D)
    (valid : Valid (Function.update q i (merge (q i) m)) w) :
    ∃ v, Valid q v ∧ ∀ s, Held s v → Held s w ∧
      (Shows s (merge (q i) m) ↔ Shows full (merge (q i) m)) := by
  have prior (d : D) (kept : merge (q i) m d ≠ .removed) : q i d ≠ .removed := by
    intro h
    apply kept
    unfold merge
    rw [h]
    cases m d <;> rfl
  have old : Valid q w := by
    intro j d h
    have kept := valid j d h
    by_cases eq : j = i
    · subst j
      rw [Function.update_self] at kept
      exact prior d kept
    · rwa [Function.update_of_ne eq] at kept
  by_cases visible : Shows full (merge (q i) m)
  · obtain ⟨d, kept⟩ := (full_shows _).mp visible
    cases hi : w i with
    | some e =>
      have survives := valid i e hi
      rw [Function.update_self] at survives
      exact ⟨w, old, fun s h =>
        ⟨h, iff_of_true (shows_of_live (h i e hi) survives) visible⟩⟩
    | none =>
      refine ⟨Function.update w i (some d), ?_, ?_⟩
      · intro j e h
        by_cases eq : j = i
        · subst j
          rw [Function.update_self] at h
          exact Option.some.inj h ▸ prior d kept
        · rw [Function.update_of_ne eq] at h
          exact old j e h
      · intro s h
        refine ⟨?_, iff_of_true (shows_of_live (h i d (Function.update_self ..)) kept) visible⟩
        intro j e hj
        have ne : j ≠ i := fun eq => by simp [eq, hi] at hj
        exact h j e (by rwa [Function.update_of_ne ne])
  · refine ⟨w, old, fun s h => ⟨h, iff_of_false ?_ visible⟩⟩
    intro shown
    apply visible
    apply (full_shows _).mpr
    obtain ⟨d, atDot⟩ := shown
    refine ⟨d, fun removed => ?_⟩
    change (s d).merge _ = live at atDot
    rw [removed] at atDot
    cases h : s d <;> simp [h, Cell.merge, live] at atDot

private theorem next_copies (s : State D) (q : I → State D) (i : I) (m : State D) :
    Function.update (fun j => merge s (q j)) i (merge (merge s (q i)) m) =
      (fun j => merge s (Function.update q i (merge (q i) m) j)) := by
  funext j
  by_cases eq : j = i
  · subst j
    simp only [Function.update_self, combine]
  · simp only [Function.update_of_ne eq]

private theorem common_path (p : Plan D I) (q : I → State D) :
    ∃ w, Valid q w ∧ ∀ s, Held s w →
      p.run (fun j => merge s (q j)) = p.run (fun j => merge full (q j)) := by
  induction p generalizing q with
  | done a => exact ⟨fun _ => none, by simp [Valid], fun _ _ => rfl⟩
  | test i m yes no hy hn =>
    let r := merge (q i) m
    let q' := Function.update q i r
    by_cases visible : Shows full r
    · obtain ⟨w, valid, agree⟩ := hy q'
      obtain ⟨v, old, follows⟩ := extend q i m w valid
      refine ⟨v, old, fun s h => ?_⟩
      obtain ⟨held, same⟩ := follows s h
      have a : Present (merge (merge s (q i)) m) := by rw [combine]; exact same.mpr visible
      have b : Present (merge (merge full (q i)) m) := by rw [combine]; exact visible
      simp only [Plan.run, if_pos a, if_pos b, next_copies]
      exact congrArg (Prod.map (true :: ·) id) (agree s held)
    · obtain ⟨w, valid, agree⟩ := hn q'
      obtain ⟨v, old, follows⟩ := extend q i m w valid
      refine ⟨v, old, fun s h => ?_⟩
      obtain ⟨held, same⟩ := follows s h
      have a : ¬ Present (merge (merge s (q i)) m) := by rw [combine]; exact mt same.mp visible
      have b : ¬ Present (merge (merge full (q i)) m) := by rw [combine]; exact visible
      simp only [Plan.run, if_neg a, if_neg b, next_copies]
      exact congrArg (Prod.map (false :: ·) id) (agree s held)

/-- At most one live witness per copy can mask *every* choice of all other
cells. The full state used to find this path need not itself be admitted. -/
theorem masked [Fintype D] [Fintype I] (p : Plan D I) :
    ∃ w : Finset D, w.card ≤ Fintype.card I ∧
      ∀ a b, w ⊆ lives a → w ⊆ lives b → p.run (fun _ => a) = p.run (fun _ => b) := by
  obtain ⟨v, _, agree⟩ := common_path p (fun _ => empty)
  let w := Finset.univ.filter fun d => some d ∈ Finset.univ.image v
  have held (s : State D) (hw : w ⊆ lives s) : Held s v := by
    intro i d h
    exact mem_lives.mp (hw (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩⟩))
  refine ⟨w, ?_, fun a b ha hb => ?_⟩
  · calc
      w.card ≤ (Finset.univ.image v).card :=
        Finset.card_le_card_of_injOn some (fun _ h => (Finset.mem_filter.mp h).2)
          (fun _ _ _ _ eq => Option.some.inj eq)
      _ ≤ Fintype.card I := Finset.card_image_le.trans_eq Finset.card_univ
  · simpa only [merge_empty] using
      (agree a (held a ha)).trans (agree b (held b hb)).symm

/-- With at most k copies, even the full adaptive reply stream and final
answer conceal at least n−m independent bits among admitted inputs. -/
theorem hidden_bits [Fintype D] [Fintype I] (p : Plan D I) {k : Nat}
    (few : Fintype.card I ≤ k) :
    ∃ hidden : Finset D, Fintype.card D - Fintype.card I ≤ hidden.card ∧
      ∃ encode : (↥hidden → Bool) → State D, Function.Injective encode ∧
        (∀ x, (lives (encode x)).card ≤ k) ∧
        ∀ x y, p.run (fun _ => encode x) = p.run (fun _ => encode y) := by
  obtain ⟨w, small, agree⟩ := masked p
  let hidden := Finset.univ \ w
  let encode (x : ↥hidden → Bool) : State D := fun d =>
    if h : d ∈ hidden then (if x ⟨d, h⟩ then .unseen else .removed) else live
  have visible (x) : lives (encode x) = w := by
    ext d
    by_cases h : d ∈ hidden
    · have notLive := (Finset.mem_sdiff.mp h).2
      simp only [mem_lives, encode, dif_pos h, notLive, iff_false]
      split <;> simp [live]
    · have held : d ∈ w := by simpa [hidden] using h
      simp [encode, h, held]
  refine ⟨hidden, ?_, encode, ?_, fun x => by rw [visible]; omega,
    fun x y => agree _ _ (visible x).ge (visible y).ge⟩
  · unfold hidden
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    omega
  · intro x y same
    funext d
    have atDot := congrFun same d.val
    simp only [encode, dif_pos d.property] at atDot
    cases hx : x d <;> cases hy : y d <;> simp [hx, hy] at atDot ⊢

private theorem necessary [Fintype D] [Fintype I] {k : Nat} (works : Adaptive D I k) :
    min (Fintype.card D) (k + 1) ≤ Fintype.card I := by
  obtain ⟨p, exactRead⟩ := works
  by_contra short
  obtain ⟨hidden, big, encode, inj, valid, agree⟩ := hidden_bits p (k := k) (by omega)
  obtain ⟨d, mem⟩ := Finset.card_pos.mp (show 0 < hidden.card by omega)
  have equal := congrArg Prod.snd (agree (fun _ => true) (fun _ => false))
  rw [exactRead _ (valid _), exactRead _ (valid _)] at equal
  have clash := congrFun (inj equal) ⟨d, mem⟩
  contradiction

/-- Execute a fixed sequence on one copy, handing only its Boolean row to
the continuation. -/
private def Plan.read (i : I) : List (State D) → (List Bool → Plan D I) → Plan D I
  | [], next => next []
  | m :: ms, next => .test i m
      (Plan.read i ms fun row => next (true :: row))
      (Plan.read i ms fun row => next (false :: row))

private theorem read_effect (i : I) (ms : List (State D)) (next : List Bool → Plan D I)
    (c : I → State D) :
    ∃ c', (∀ j, j ≠ i → c' j = c j) ∧
      ((Plan.read i ms next).run c).2 = ((next (transcript (c i) ms)).run c').2 := by
  induction ms generalizing c next with
  | nil => exact ⟨c, fun _ _ => rfl, rfl⟩
  | cons m ms ih =>
    let c₁ := Function.update c i (merge (c i) m)
    obtain ⟨c', others, result⟩ :=
      ih (fun row => next (decide (Present (merge (c i) m)) :: row)) c₁
    refine ⟨c', fun j h => (others j h).trans (Function.update_of_ne h ..), ?_⟩
    have hi : c₁ i = merge (c i) m := Function.update_self ..
    rw [hi] at result
    by_cases visible : Present (merge (c i) m) <;>
      simp only [Plan.read, Plan.run, transcript, visible, if_true, if_false, decide_true,
        decide_false] at result ⊢ <;> exact result

private theorem last_live (a : State D) (ds : List D) :
    (∀ d ∈ ds, a d ≠ live) ∨
      ∃ pre d post, ds = pre ++ d :: post ∧ a d = live ∧ ∀ e ∈ post, a e ≠ live := by
  induction ds with
  | nil => exact Or.inl (by simp)
  | cons d ds ih =>
    rcases ih with quiet | ⟨pre, e, post, eq, held, quiet⟩
    · by_cases held : a d = live
      · exact Or.inr ⟨[], d, ds, rfl, held, quiet⟩
      · exact Or.inl (by simpa [held] using quiet)
    · exact Or.inr ⟨d :: pre, e, post, by simp [eq], held, quiet⟩

/-- The only candidates dropped between sweeps are certified live dots.
The budget decreases by one on every recursive call in either case. -/
private theorem enough [Fintype D] (copies : Finset I) (todo : Finset D) :
    ∃ p : Plan D I, ∀ (a : State D), (∀ d ∉ todo, a d = live) →
      (todo.card ≤ copies.card ∨ (todo ∩ lives a).card < copies.card) →
      ∀ c, (∀ i ∈ copies, c i = a) → (p.run c).2 = a := by
  induction copies using Finset.induction_on generalizing todo with
  | empty =>
    refine ⟨.done full, fun a outside budget c _ => ?_⟩
    have none : todo = ∅ := by simpa using budget
    funext d
    exact (outside d (by simp [none])).symm
  | @insert i copies fresh ih =>
    let ms := sweep todo.toList
    have by_row (row : List Bool) :
        ∃ p : Plan D I, ∀ a, (∀ d ∉ todo, a d = live) →
          (todo.card ≤ (insert i copies).card ∨
            (todo ∩ lives a).card < (insert i copies).card) →
          transcript a ms = row → ∀ c, (∀ j ∈ copies, c j = a) → (p.run c).2 = a := by
      by_cases possible : ∃ a, (∀ d ∉ todo, a d = live) ∧ transcript a ms = row
      · obtain ⟨a, outside, found⟩ := possible
        have equal (b : State D) (read : transcript b ms = row) :
            (sweep todo.toList).map (bit a) = (sweep todo.toList).map (bit b) := by
          simpa only [ms, read_sweep _ todo.nodup_toList] using found.trans read.symm
        rcases last_live a todo.toList with quiet | ⟨pre, d, post, split, held, tail⟩
        · refine ⟨.done a, fun b other _ read c _ => ?_⟩
          change a = b
          funext d
          by_cases mem : d ∈ todo
          · obtain ⟨pre, post, split, _⟩ :=
              List.eq_append_cons_of_mem (Finset.mem_toList.mpr mem)
            exact sweep_recovers (equal b read) split
              (fun e he => quiet e (by rw [split]; simp [he]))
          · exact (outside d mem).trans (other d mem).symm
        · obtain ⟨p, ok⟩ := ih (todo.erase d)
          refine ⟨p, fun b other budget read c freshCopies => ?_⟩
          have mem : d ∈ todo := Finset.mem_toList.mp (by rw [split]; simp)
          have liveB : b d = live := (sweep_recovers (equal b read) split tail).symm.trans held
          have both := Finset.mem_inter.mpr ⟨mem, mem_lives.mpr liveB⟩
          apply ok b _ _ c freshCopies
          · intro e he
            by_cases eq : e = d
            · exact eq.symm ▸ liveB
            · exact other e (fun h => he (Finset.mem_erase.mpr ⟨eq, h⟩))
          · rw [Finset.card_insert_of_notMem fresh] at budget
            rw [Finset.erase_inter, Finset.card_erase_of_mem mem, Finset.card_erase_of_mem both]
            have positive := Finset.card_pos.mpr ⟨d, both⟩
            omega
      · refine ⟨.done full, fun a h _ eq _ _ => ?_⟩
        exact (possible ⟨a, h, eq⟩).elim
    choose next ok using by_row
    refine ⟨Plan.read i ms next, fun a outside budget c freshCopies => ?_⟩
    obtain ⟨c', others, result⟩ := read_effect i ms next c
    rw [result, freshCopies i (Finset.mem_insert_self ..)]
    refine ok _ a outside budget rfl c' ?_
    intro j mem
    have ne : j ≠ i := fun h => fresh (h ▸ mem)
    exact (others j ne).trans (freshCopies j (Finset.mem_insert_of_mem mem))

/-- Sharp copy budget, even against interleaving and arbitrary messages.
The attaining tree uses at most one sweep on each independent copy. -/
theorem adaptive_iff (D I : Type) [Fintype D] [Fintype I] (k : Nat) :
    Adaptive D I k ↔ min (Fintype.card D) (k + 1) ≤ Fintype.card I := by
  refine ⟨necessary, fun budget => ?_⟩
  obtain ⟨p, ok⟩ := enough (Finset.univ : Finset I) (Finset.univ : Finset D)
  refine ⟨p, fun a sparse => ok a (by simp) ?_ _ (fun _ _ => rfl)⟩
  rw [Finset.univ_inter, Finset.card_univ, Finset.card_univ]
  omega

end Minerva.Verification.DotMapRekey.Display

/-- info: 'Minerva.Verification.DotMapRekey.Display.masked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.masked

/-- info: 'Minerva.Verification.DotMapRekey.Display.hidden_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.hidden_bits

/-- info: 'Minerva.Verification.DotMapRekey.Display.adaptive_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.adaptive_iff
