import Minerva.Verification.PermittedObservation

/-! A credential allows a choice of sets of lanes. At each delivery the
sender must remove all dots outside one allowed set. The choice may be
revised, and copies may have different credentials. Which coalitions can
recover a secret shared across lanes? -/

noncomputable section

namespace Minerva.Verification.DotMapRekey.Display.Permission

open scoped Classical

variable {L W I : Type}

/-- A lane holds one share. All bits are initially either removed or
unseen. Every initial display is therefore empty. -/
abbrev Shares (L W : Type) := L → W → Bool

def store (x : Shares L W) : State (L × W) :=
  fun d => if x d.1 d.2 then .unseen else .removed

/-- The sets of lanes a copy may address in a single delivery. -/
abbrev Menu (L I : Type) := I → Set (Set L)

/-- The empty choice includes the case of an unused copy. -/
def Available (M : Menu L I) (i : I) (s : Set L) : Prop :=
  s = ∅ ∨ ∃ t ∈ M i, s ⊆ t

/-- Each copy gets one choice. Union over all choices before selecting
one per copy would give a different condition. -/
def Cover (M : Menu L I) : Prop :=
  ∃ s : I → Set L, (∀ i, Available M i (s i)) ∧ ∀ l, ∃ i, l ∈ s i

def kept (m : State (L × W)) : Set L :=
  {l | ∃ w, m (l, w) ≠ .removed}

def rule (M : Menu L I) : Rule (L × W) I :=
  fun i _ m => Available M i (kept m)

abbrev Admitted (M : Menu L I) (p : Plan (L × W) I) : Prop :=
  Permitted (rule M) p (fun _ => [])

abbrev observe (p : Plan (L × W) I) (x : Shares L W) :=
  p.run (fun _ => store x)

/-- The *first* treatment of each copy along the branch specified by the
reply stream. Later permissions need not be nested in earlier ones. -/
private def firstLanes : Plan (L × W) I → List Bool → I → Set L
  | .done _, _ => fun _ => ∅
  | .test i m yes no, row =>
      Function.update
        (if row.headD false then firstLanes yes row.tail else firstLanes no row.tail)
        i (kept m)

private theorem authorized {M : Menu L I} {p : Plan (L × W) I}
    {h : I → List (State (L × W))} (ok : Permitted (rule M) p h)
    (row : List Bool) (j : I) : Available M j (firstLanes p row j) := by
  induction p generalizing h row with
  | done => exact Or.inl rfl
  | test i m yes no hy hn =>
    obtain ⟨step, left, right⟩ := ok
    by_cases eq : j = i
    · subst j
      rw [firstLanes, Function.update_self]
      exact step
    · rw [firstLanes, Function.update_of_ne eq]
      split
      · exact hy left _
      · exact hn right _

private theorem run_eq {p : Plan (L × W) I} {a b : I → State (L × W)}
    (same : ∀ i l, l ∈ firstLanes p (p.run a).1 i → ∀ w, a i (l, w) = b i (l, w)) :
    p.run a = p.run b := by
  induction p generalizing a b with
  | done => rfl
  | test i m yes no hy hn =>
    have equal : merge (a i) m = merge (b i) m := by
      funext ⟨l, w⟩
      unfold merge
      by_cases erased : m (l, w) = .removed
      · rw [erased]
        cases a i (l, w) <;> cases b i (l, w) <;> rfl
      · rw [same i l _ w]
        rw [firstLanes, Function.update_self]
        exact ⟨w, erased⟩
    simp only [Plan.run, equal] at same ⊢
    by_cases shown : Present (merge (b i) m) <;>
      simp only [shown, if_true, if_false, firstLanes, Prod.map_fst, List.headD_cons,
        Bool.false_eq_true, List.tail_cons] at same ⊢
    all_goals
      apply congrArg
      first | apply hy | apply hn
      intro j l mem w
      by_cases eq : j = i
      · subst j
        rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne eq, Function.update_of_ne eq]
        exact same j l (by rwa [Function.update_of_ne eq]) w

/-- For each complete reply stream there is a whole share that can be
changed arbitrarily without changing even the final guess. Its location
can depend on the stream, but is common to all inputs producing it. -/
theorem hidden_lane {M : Menu L I} (short : ¬ Cover M) {p : Plan (L × W) I}
    (ok : Admitted M p) (row : List Bool) :
    ∃ l : L, ∀ x y : Shares L W, (observe p x).1 = row →
      (∀ k, k ≠ l → x k = y k) → observe p x = observe p y := by
  obtain ⟨l, lost⟩ : ∃ l, ∀ i, l ∉ firstLanes p row i := by
    by_contra! found
    exact short ⟨_, authorized ok row, found⟩
  refine ⟨l, ?_⟩
  intro x y read matchOther
  apply run_eq
  intro i k mem w
  change k ∈ firstLanes p (observe p x).1 i at mem
  rw [read] at mem
  have ne : k ≠ l := fun h => lost i (h ▸ mem)
  simp only [store, matchOther k ne]

private theorem restrict {M : Menu L I} {i : I} {s t : Set L}
    (ok : Available M i s) (sub : t ⊆ s) : Available M i t := by
  rcases ok with rfl | ⟨u, allowed, le⟩
  · exact Or.inl (Set.eq_empty_of_subset_empty sub)
  · exact Or.inr ⟨u, allowed, sub.trans le⟩

private theorem legal_sweep {M : Menu L I} {i : I} {s : Set L}
    (ok : Available M i s) {ds : List (L × W)} (inside : ∀ d ∈ ds, d.1 ∈ s)
    (h : List (State (L × W))) : Legal (rule M) i h (sweep ds) := by
  induction ds generalizing h with
  | nil => trivial
  | cons d ds ih =>
    have allowed (b : Bool) : Available M i (kept (mask (d :: ds) d b)) := by
      apply restrict ok
      rintro l ⟨w, survives⟩
      apply inside (l, w)
      by_contra lost
      have ne : (l, w) ≠ d := fun eq => lost (by simp [eq])
      exact survives (by simp only [mask, ne, and_false, if_false, if_neg lost])
    exact ⟨allowed false, allowed true, ih (fun e he => inside e (List.mem_cons_of_mem _ he)) _⟩

/-- One predetermined sweep per listed copy, in list order. -/
def schedule (ds : I → List (L × W)) : List I → Plan (L × W) I
  | [] => .done empty
  | i :: is => deliver i (sweep (ds i)) (schedule ds is)

private theorem licensed {M : Menu L I} {s : I → Set L} (ok : ∀ i, Available M i (s i))
    {ds : I → List (L × W)} (inside : ∀ i d, d ∈ ds i → d.1 ∈ s i)
    (is : List I) (h : I → List (State (L × W))) :
    Permitted (rule M) (schedule ds is) h := by
  induction is generalizing h with
  | nil => trivial
  | cons i is ih => exact permit_deliver (legal_sweep (ok i) (inside i) _) ih

private theorem rows {ds : I → List (L × W)} (distinct : ∀ i, (ds i).Nodup)
    {is : List I} (fresh : is.Nodup) {a b : I → State (L × W)}
    (same : ((schedule ds is).run a).1 = ((schedule ds is).run b).1) :
    ∀ i ∈ is, (sweep (ds i)).map (bit (a i)) = (sweep (ds i)).map (bit (b i)) := by
  induction is generalizing a b with
  | nil => simp
  | cons i is ih =>
    obtain ⟨unused, nodup⟩ := List.nodup_cons.mp fresh
    obtain ⟨a', oldA, rowA⟩ := run_deliver i (sweep (ds i)) (schedule ds is) a
    obtain ⟨b', oldB, rowB⟩ := run_deliver i (sweep (ds i)) (schedule ds is) b
    rw [schedule, rowA, rowB, read_sweep _ (distinct i), read_sweep _ (distinct i)] at same
    have lengths : ((sweep (ds i)).map (bit (a i))).length =
        ((sweep (ds i)).map (bit (b i))).length := by simp
    intro j mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact List.append_inj_left same lengths
    · have ne : j ≠ i := fun eq => unused (eq ▸ later)
      rw [← oldA j ne, ← oldB j ne]
      exact ih nodup (List.append_inj_right same lengths) j later

/-- A cover suffices even with all the deliveries chosen in advance.
The observer only needs the Boolean reply stream. -/
theorem fixed_recovery [Fintype L] [Fintype W] [Fintype I] {M : Menu L I} (all : Cover M) :
    ∃ ds : I → List (L × W),
      Admitted M (schedule ds Finset.univ.toList) ∧
      Function.Injective (fun x => (observe (schedule ds Finset.univ.toList) x).1) := by
  obtain ⟨s, ok, covers⟩ := all
  let ds (i : I) := (Finset.univ.filter fun d : L × W => d.1 ∈ s i).toList
  have mem (i : I) (d : L × W) : d ∈ ds i ↔ d.1 ∈ s i := by simp [ds]
  have nodup (i : I) : (ds i).Nodup := Finset.nodup_toList _
  refine ⟨ds,
    licensed ok (fun i d => (mem i d).mp) _ _, ?_⟩
  intro x y eq
  funext l w
  obtain ⟨i, hi⟩ := covers l
  obtain ⟨pre, post, split, _⟩ := List.eq_append_cons_of_mem ((mem i (l, w)).mpr hi)
  have same := rows nodup Finset.univ.nodup_toList
    (a := fun _ => store x) (b := fun _ => store y) eq i (by simp)
  have quiet (e : L × W) (_ : e ∈ post) : store x e ≠ live := by
    unfold store
    split <;> simp [live]
  have atDot := sweep_recovers same split quiet
  cases hx : x l w <;> cases hy : y l w <;> simp [store, hx, hy] at atDot ⊢

section Secret

variable [Fintype L]

local instance : Std.Commutative Bool.xor := ⟨Bool.xor_comm⟩

/-- The secret is the bitwise exclusive-or of *all* the shares. -/
def secret (x : Shares L W) : W → Bool :=
  fun w => Finset.univ.fold Bool.xor false (fun l => x l w)

/-- Pointwise balance. Under the uniform distribution on all share
assignments, each possible output has equally many preimages of each
secret. The equivalence also treats impossible outputs. -/
def Balanced {R : Type} (f : Shares L W → R) : Prop :=
  ∀ r u v, Nonempty
    ({x // f x = r ∧ secret x = u} ≃ {x // f x = r ∧ secret x = v})

private def shift (l : L) (u v : W → Bool) (x : Shares L W) : Shares L W :=
  Function.update x l (fun w => x l w ^^ (u w ^^ v w))

omit [Fintype L] in
private theorem undo (l : L) (u v : W → Bool) (x : Shares L W) :
    shift l v u (shift l u v x) = x := by
  funext k w
  by_cases eq : k = l
  · subst k
    simp only [shift, Function.update_self]
    cases x l w <;> cases u w <;> cases v w <;> rfl
  · simp only [shift, Function.update_of_ne eq]

private theorem shift_secret (l : L) {u : W → Bool} (v : W → Bool) {x : Shares L W}
    (hx : secret x = u) : secret (shift l u v x) = v := by
  funext w
  have atBit := congrFun hx w
  have rest : (Finset.univ.erase l).fold Bool.xor false (fun k => shift l u v x k w) =
      (Finset.univ.erase l).fold Bool.xor false (fun k => x k w) := by
    apply Finset.fold_congr
    intro k mem
    simp only [shift, Function.update_of_ne (Finset.mem_erase.mp mem).1]
  unfold secret at atBit ⊢
  rw [← Finset.insert_erase (Finset.mem_univ l), Finset.fold_insert (Finset.notMem_erase l Finset.univ)]
    at atBit ⊢
  rw [rest, Bool.xor_comm, shift, Function.update_self, ← Bool.xor_assoc,
    Bool.xor_comm _ (x l w), atBit, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

/-- Changing one unobserved lane suffices to move between *any* two
secrets without changing the output. The lane may depend on the output. -/
theorem balance_of_free_lane {R : Type} {f : Shares L W → R}
    (spare : ∀ r, ∃ l : L, ∀ x y, f x = r → (∀ k, k ≠ l → x k = y k) → f x = f y) :
    Balanced f := by
  intro r u v
  obtain ⟨l, free⟩ := spare r
  have preserve (s t : W → Bool) (x : Shares L W) (read : f x = r) :
      f (shift l s t x) = r := by
    apply Eq.trans _ read
    exact (free x _ read (fun k ne => by rw [shift, Function.update_of_ne ne])).symm
  exact ⟨{
    toFun := fun x => ⟨shift l u v x, preserve _ _ _ x.property.1, shift_secret _ _ x.property.2⟩
    invFun := fun x => ⟨shift l v u x, preserve _ _ _ x.property.1, shift_secret _ _ x.property.2⟩
    left_inv := fun x => Subtype.ext (undo ..)
    right_inv := fun x => Subtype.ext (undo ..)
  }⟩

theorem injective_unbalanced [Nonempty W] {R : Type} {f : Shares L W → R}
    (inj : Function.Injective f) : ¬ Balanced f := by
  intro fair
  let x : Shares L W := fun _ _ => false
  obtain ⟨e⟩ := fair (f x) (secret x) (fun w => !(secret x w))
  obtain ⟨y, read, flipped⟩ := e ⟨x, rfl, rfl⟩
  rw [inj read] at flipped
  obtain ⟨w⟩ := ‹Nonempty W›
  have clash := congrFun flipped w
  cases h : secret x w <;> simp [h] at clash

def Private (M : Menu L I) (W : Type) : Prop :=
  ∀ p : Plan (L × W) I, Admitted M p → Balanced (observe p)

/-- If the coalition cannot cover the lanes, every *complete* adaptive
outcome is balanced, even with its leaf guess. Otherwise one fixed plan
identifies the entire store from the reply stream alone. -/
theorem private_iff [Fintype W] [Nonempty W] [Fintype I] (M : Menu L I) :
    Private M W ↔ ¬ Cover M := by
  constructor
  · intro secure all
    obtain ⟨ds, ok, reads⟩ := fixed_recovery (W := W) all
    let p := schedule ds Finset.univ.toList
    exact injective_unbalanced (f := observe p) (fun _ _ eq => reads (congrArg Prod.fst eq)) (secure p ok)
  · intro short p ok
    apply balance_of_free_lane
    intro r
    obtain ⟨l, free⟩ := hidden_lane short ok r.1
    exact ⟨l, fun x y hx same => free x y (congrArg Prod.fst hx) same⟩

end Secret

/-- Union over *all* possible choices, including different choices on the
same copy in different plans. -/
def Accessible (M : Menu L I) (l : L) : Prop :=
  ∃ i s, s ∈ M i ∧ l ∈ s

theorem observe_agree {M : Menu L I} {p : Plan (L × W) I} (ok : Admitted M p)
    {x y : Shares L W} (same : ∀ l, Accessible M l → x l = y l) : observe p x = observe p y := by
  apply run_eq
  intro i l mem w
  rcases authorized ok (observe p x).1 i with none | ⟨s, allowed, sub⟩
  · change l ∈ firstLanes p (observe p x).1 i at mem
    rw [none] at mem
    exact (Set.notMem_empty _ mem).elim
  · simp only [store, same l ⟨i, s, allowed, sub mem⟩]

private theorem isolate_read (x : Shares L W) (l : L) (w : W) :
    Shows (store x) (isolate (l, w) true) ↔ x l w = true := by
  constructor
  · rintro ⟨d, hit⟩
    by_cases eq : d = (l, w)
    · subst d
      cases hx : x l w <;> simp [merge, isolate, store, Cell.merge, hx, live] at hit ⊢
    · cases h : store x d <;> simp [merge, isolate, eq, h, live, Cell.merge] at hit
  · intro h
    exact ⟨(l, w), by simp [merge, store, isolate, h, Cell.merge]⟩

/-- A one-bit answer on each accessible dot suffices for the converse.
Different dots can require mutually incompatible *first* choices. -/
theorem agreement_iff (M : Menu L I) (x y : Shares L W) :
    (∀ p, Admitted M p → (observe p x).1 = (observe p y).1) ↔
    ∀ l, Accessible M l → x l = y l := by
  constructor
  · rintro agree l ⟨i, s, allowed, mem⟩
    funext w
    let m := isolate (l, w) true
    have ok : Available M i (kept m) := by
      refine Or.inr ⟨s, allowed, ?_⟩
      rintro k ⟨v, kept⟩
      by_cases eq : k = l
      · exact eq.symm ▸ mem
      · exact (kept (by simp [m, isolate, eq])).elim
    have read := agree (.test i m (.done empty) (.done empty)) ⟨ok, trivial, trivial⟩
    have test (z : Shares L W) : Present (merge (store z) m) ↔ z l w = true :=
      isolate_read z l w
    cases hx : x l w <;> cases hy : y l w <;>
      simp [observe, Plan.run, test, hx, hy] at read ⊢
  · exact fun same _ ok => congrArg Prod.fst (observe_agree ok same)

end Minerva.Verification.DotMapRekey.Display.Permission

/-- info: 'Minerva.Verification.DotMapRekey.Display.Permission.hidden_lane' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.Permission.hidden_lane

/-- info: 'Minerva.Verification.DotMapRekey.Display.Permission.fixed_recovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.Permission.fixed_recovery

/-- info: 'Minerva.Verification.DotMapRekey.Display.Permission.balance_of_free_lane' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.Permission.balance_of_free_lane

/-- info: 'Minerva.Verification.DotMapRekey.Display.Permission.injective_unbalanced' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.Permission.injective_unbalanced

/-- info: 'Minerva.Verification.DotMapRekey.Display.Permission.private_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.Permission.private_iff

/-- info: 'Minerva.Verification.DotMapRekey.Display.Permission.observe_agree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.Permission.observe_agree

/-- info: 'Minerva.Verification.DotMapRekey.Display.Permission.agreement_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.Permission.agreement_iff
