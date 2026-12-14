import Minerva.Affect.DependentCode.FiniteNormalizerMaps

/-! The normal form of structural words.

`NF` is a word in a free product. Its letters are signed atoms and lift syllables. A lift
syllable holds the two component words of one `pair` (kind `false`) or one `either` (kind
`true`). `comp` concatenates two words, cancels adjacent opposite signs of one key, merges
adjacent lifts of one kind componentwise, and deletes identity lifts. `normalize` maps a
word to its normal form. Two words are `StrEq` if and only if their normal forms are equal,
so `StrEq` is decidable.
-/

namespace Minerva.Affect.DependentCode.TypedNormalForm

open Minerva.Affect.DependentCode.FiniteNormalizers
open Minerva.Affect.DependentCode.FiniteNormalizerMaps

/-- Normal-form words. The head letter runs first. `atom k s rest`: the atom `k`, positive
if `s`, then `rest`. `lift b l r rest`: the lift of kind `b` (`false` is `pair`, `true` is
`either`) with components `l` and `r`, then `rest`. -/
inductive NF where
  | nil
  | atom (k : AtomKey) (s : Bool) (rest : NF)
  | lift (b : Bool) (l r : NF) (rest : NF)
  deriving DecidableEq, Repr

namespace NF

/-- The empty word test. -/
def isNil : NF → Bool
  | nil => true
  | _ => false

/-- `true` if the head letter is the atom `k` with sign `s`. -/
def startsAtom (k : AtomKey) (s : Bool) : NF → Bool
  | atom k' s' _ => decide (k' = k ∧ s' = s)
  | _ => false

/-- `true` if the head letter is a lift of kind `b`. -/
def startsLift (b : Bool) : NF → Bool
  | lift b' _ _ _ => decide (b' = b)
  | _ => false

/-- `true` if the head letter is a lift of any kind. -/
def startsAnyLift : NF → Bool
  | lift _ _ _ _ => true
  | _ => false

/-- A lift syllable in front of `rest`; an identity lift is deleted (FP, FE). -/
def mkLift (b : Bool) (l r rest : NF) : NF :=
  if (l.isNil && r.isNil) = true then rest else lift b l r rest

/-- A signed atom in front of a word; an adjacent opposite sign of the key cancels (G). -/
def consAtom (k : AtomKey) (s : Bool) : NF → NF
  | nil => atom k s nil
  | atom k' s' u => if k = k' ∧ s ≠ s' then u else atom k s (atom k' s' u)
  | lift b l r u => atom k s (lift b l r u)

/-- Composition in execution order: `comp u v` runs `u` first. Adjacent lifts of one kind
merge componentwise (XP, XE). -/
def comp : NF → NF → NF
  | nil, v => v
  | atom k s u, v => consAtom k s (comp u v)
  | lift b l r u, v =>
    match comp u v with
    | nil => mkLift b l r nil
    | atom k' s' w => mkLift b l r (atom k' s' w)
    | lift b' l' r' w =>
      if b = b' then mkLift b (comp l l') (comp r r') w else mkLift b l r (lift b' l' r' w)

/-- A lift syllable in front of a word, merged with a head lift of the same kind. -/
def liftOn (b : Bool) (l r : NF) : NF → NF
  | nil => mkLift b l r nil
  | atom k' s' w => mkLift b l r (atom k' s' w)
  | lift b' l' r' w =>
    if b = b' then mkLift b (comp l l') (comp r r') w else mkLift b l r (lift b' l' r' w)

/-- The inverse word (IT, IP, IE). -/
def inv : NF → NF
  | nil => nil
  | atom k s u => comp (inv u) (atom k (!s) nil)
  | lift b l r u => comp (inv u) (mkLift b (inv l) (inv r) nil)

/-- Reduced words: no adjacent opposite signs of one key, no adjacent lifts of one kind, no
identity lift, at every nesting depth. -/
def Reduced : NF → Prop
  | nil => True
  | atom k s u => Reduced u ∧ u.startsAtom k (!s) = false
  | lift b l r u =>
    Reduced l ∧ Reduced r ∧ (l.isNil && r.isNil) = false ∧ Reduced u ∧ u.startsLift b = false

/-- `Reduced` is decidable. -/
instance instDecidableReduced : (u : NF) → Decidable (Reduced u)
  | nil => isTrue trivial
  | atom _ _ u =>
    have := instDecidableReduced u
    inferInstanceAs (Decidable (_ ∧ _))
  | lift _ l r u =>
    have := instDecidableReduced l
    have := instDecidableReduced r
    have := instDecidableReduced u
    inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

/-! ### Reduction lemmas -/

/-- `isNil` tests the empty word. -/
theorem isNil_eq_true {u : NF} : u.isNil = true ↔ u = nil := by
  cases u <;> simp [isNil]

/-- The empty word is a left unit, by definition. -/
theorem nil_comp (v : NF) : comp nil v = v := rfl

/-- `comp` on a head lift is `liftOn` on the composed rest. -/
theorem comp_lift (b : Bool) (l r u v : NF) : comp (lift b l r u) v = liftOn b l r (comp u v) := by
  simp only [comp]
  cases comp u v <;> rfl

/-- `consAtom` keeps a word reduced. -/
theorem consAtom_reduced (k : AtomKey) (s : Bool) {u : NF} (hu : Reduced u) :
    Reduced (consAtom k s u) := by
  cases u with
  | nil => simp [consAtom, Reduced, startsAtom]
  | atom k' s' u =>
    simp only [consAtom]
    split
    · exact hu.1
    · rename_i h
      refine ⟨hu, ?_⟩
      simp only [startsAtom, decide_eq_false_iff_not]
      rintro ⟨rfl, rfl⟩
      cases s <;> simp_all
  | lift b l r u => exact ⟨hu, rfl⟩

/-- `mkLift` keeps a word reduced if the rest does not start with a lift of the same kind. -/
theorem mkLift_reduced (b : Bool) {l r u : NF} (hl : Reduced l) (hr : Reduced r) (hu : Reduced u)
    (hs : u.startsLift b = false) : Reduced (mkLift b l r u) := by
  unfold mkLift
  split
  · exact hu
  · rename_i h
    exact ⟨hl, hr, by simpa using h, hu, hs⟩

/-- `liftOn` keeps a word reduced if composition with each component does. -/
theorem liftOn_reduced (b : Bool) {l r w : NF} (hl : Reduced l) (hr : Reduced r)
    (hcl : ∀ v, Reduced v → Reduced (comp l v)) (hcr : ∀ v, Reduced v → Reduced (comp r v))
    (hw : Reduced w) : Reduced (liftOn b l r w) := by
  cases w with
  | nil => exact mkLift_reduced b hl hr hw rfl
  | atom k s w => exact mkLift_reduced b hl hr hw rfl
  | lift b' l' r' w =>
    obtain ⟨hl', hr', _, hw', hs⟩ := hw
    simp only [liftOn]
    split
    · subst b'
      exact mkLift_reduced b (hcl _ hl') (hcr _ hr') hw' hs
    · rename_i h
      exact mkLift_reduced b hl hr ⟨hl', hr', by assumption, hw', hs⟩
        (by simp [startsLift]; exact fun e => h e.symm)

/-- The composition of reduced words is reduced. -/
theorem comp_reduced {u v : NF} (hu : Reduced u) (hv : Reduced v) : Reduced (comp u v) := by
  induction u generalizing v with
  | nil => exact hv
  | atom k s u ih => exact consAtom_reduced k s (ih hu.1 hv)
  | lift b l r u ihl ihr ihu =>
    rw [comp_lift]
    exact liftOn_reduced b hu.1 hu.2.1 (fun _ h => ihl hu.1 h) (fun _ h => ihr hu.2.1 h)
      (ihu hu.2.2.2.1 hv)

/-- Without an opposite head letter, `consAtom` is `atom`. -/
theorem consAtom_of_not_starts {k : AtomKey} {s : Bool} {u : NF}
    (h : u.startsAtom k (!s) = false) : consAtom k s u = atom k s u := by
  cases u with
  | nil => rfl
  | atom k' s' u =>
    simp only [consAtom]
    split
    · rename_i h'
      obtain ⟨rfl, hs⟩ := h'
      simp [startsAtom] at h
      cases s <;> cases s' <;> simp_all
    · rfl
  | lift => rfl

/-- Without a head lift of the same kind, `liftOn` is `mkLift`. -/
theorem liftOn_of_not_starts {b : Bool} {l r w : NF} (h : w.startsLift b = false) :
    liftOn b l r w = mkLift b l r w := by
  cases w with
  | nil => rfl
  | atom => rfl
  | lift b' l' r' w =>
    simp only [liftOn]
    split
    · subst b'; simp [startsLift] at h
    · rfl

/-- A lift with a nonempty component is kept. -/
theorem mkLift_of_not_nil {b : Bool} {l r w : NF} (h : (l.isNil && r.isNil) = false) :
    mkLift b l r w = lift b l r w := by
  simp [mkLift, h]

/-- The empty word is a right unit on reduced words. -/
theorem comp_nil {u : NF} (hu : Reduced u) : comp u nil = u := by
  induction u with
  | nil => rfl
  | atom k s u ih =>
    show consAtom k s (comp u nil) = _
    rw [ih hu.1, consAtom_of_not_starts hu.2]
  | lift b l r u _ _ ihu =>
    rw [comp_lift, ihu hu.2.2.2.1, liftOn_of_not_starts hu.2.2.2.2, mkLift_of_not_nil hu.2.2.1]

/-- `consAtom` without cancellation. -/
theorem consAtom_atom_of_not {k k' : AtomKey} {s s' : Bool} (u : NF) (h : ¬(k = k' ∧ s ≠ s')) :
    consAtom k s (atom k' s' u) = atom k s (atom k' s' u) := by
  rw [consAtom, if_neg h]

/-- `consAtom` cancels an opposite head letter. -/
theorem consAtom_atom_inv (k : AtomKey) (s : Bool) (w : NF) : consAtom k s (atom k (!s) w) = w := by
  cases s <;> simp [consAtom]

/-- `consAtom` cancels an opposite head letter, the other sign. -/
theorem consAtom_atom_inv' (k : AtomKey) (s : Bool) (w : NF) : consAtom k (!s) (atom k s w) = w := by
  cases s <;> simp [consAtom]

/-- Two opposite `consAtom` steps cancel on a reduced word. -/
theorem consAtom_cancel (k : AtomKey) (s : Bool) {w : NF} (hw : Reduced w) :
    consAtom k s (consAtom k (!s) w) = w := by
  cases w with
  | nil => simp [consAtom]
  | atom k' s' w =>
    by_cases h : k = k' ∧ (!s) ≠ s'
    · obtain ⟨rfl, hs⟩ := h
      have hs' : s' = s := by cases s <;> cases s' <;> simp_all
      subst hs'
      rw [consAtom_atom_inv']
      exact consAtom_of_not_starts hw.2
    · rw [consAtom_atom_of_not w h]
      exact consAtom_atom_inv k s _
  | lift b l r w => exact consAtom_atom_inv k s _

/-- An identity lift acts as the identity on a reduced word. -/
theorem liftOn_nil_nil (b : Bool) {y : NF} (hy : Reduced y) : liftOn b nil nil y = y := by
  cases y with
  | nil => rfl
  | atom => rfl
  | lift b' l' r' y =>
    simp only [liftOn]
    split
    · subst b'
      exact mkLift_of_not_nil hy.2.2.1
    · rfl

/-- `comp` commutes with a leading `consAtom`. -/
theorem comp_consAtom (k : AtomKey) (s : Bool) {x w : NF} (hx : Reduced x) (hw : Reduced w) :
    comp (consAtom k s x) w = consAtom k s (comp x w) := by
  cases x with
  | nil => rfl
  | atom k' s' x =>
    by_cases h : k = k' ∧ s ≠ s'
    · obtain ⟨rfl, hs⟩ := h
      have hs' : s' = !s := by cases s <;> cases s' <;> simp_all
      subst hs'
      rw [consAtom_atom_inv]
      show comp x w = consAtom k s (consAtom k (!s) (comp x w))
      rw [consAtom_cancel k s (comp_reduced hx.1 hw)]
    · simp only [consAtom, if_neg h]
      rfl
  | lift => rfl

/-- `comp` after `mkLift` is `liftOn` on the composed rest. -/
theorem comp_mkLift (b : Bool) (L R y w : NF) (hyw : Reduced (comp y w)) :
    comp (mkLift b L R y) w = liftOn b L R (comp y w) := by
  unfold mkLift
  split
  · rename_i h
    simp only [Bool.and_eq_true, isNil_eq_true] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [liftOn_nil_nil b hyw]
  · rw [comp_lift]

/-- Composition is associative on a component, as a hypothesis. -/
abbrev AssocAt (l : NF) : Prop :=
  ∀ v w, Reduced v → Reduced w → comp (comp l v) w = comp l (comp v w)

/-- An identity lift is deleted. -/
theorem mkLift_of_nil {b : Bool} {l r w : NF} (h : (l.isNil && r.isNil) = true) :
    mkLift b l r w = w := by
  simp [mkLift, h]

/-- `liftOn` merges a head lift of the same kind. -/
theorem liftOn_lift_same (b : Bool) (l r l' r' w : NF) :
    liftOn b l r (lift b l' r' w) = mkLift b (comp l l') (comp r r') w := by
  simp [liftOn]

/-- `liftOn` after `mkLift` of the same kind merges the components. -/
theorem liftOn_mkLift (b : Bool) {l r M N y : NF} (hl : Reduced l) (hr : Reduced r)
    (hs : y.startsLift b = false) :
    liftOn b l r (mkLift b M N y) = mkLift b (comp l M) (comp r N) y := by
  by_cases h : (M.isNil && N.isNil) = true
  · have h' := h
    simp only [Bool.and_eq_true, isNil_eq_true] at h'
    obtain ⟨rfl, rfl⟩ := h'
    rw [mkLift_of_nil h, liftOn_of_not_starts hs, comp_nil hl, comp_nil hr]
  · rw [mkLift_of_not_nil (by simpa using h), liftOn_lift_same]

/-- Two `liftOn` steps of one kind compose componentwise. -/
theorem liftOn_liftOn (b : Bool) {l r l' r' y : NF} (hl : Reduced l) (hr : Reduced r)
    (hl' : Reduced l') (hr' : Reduced r') (al : AssocAt l) (ar : AssocAt r) (hy : Reduced y) :
    liftOn b l r (liftOn b l' r' y) = liftOn b (comp l l') (comp r r') y := by
  have generic : y.startsLift b = false →
      liftOn b l r (liftOn b l' r' y) = liftOn b (comp l l') (comp r r') y := by
    intro hs
    rw [liftOn_of_not_starts (l := l') hs, liftOn_mkLift b hl hr hs, liftOn_of_not_starts hs]
  cases y with
  | nil => exact generic rfl
  | atom => exact generic rfl
  | lift b'' l'' r'' y =>
    by_cases hb : b = b''
    · subst b''
      obtain ⟨hl'', hr'', _, _, hs⟩ := hy
      rw [liftOn_lift_same, liftOn_lift_same, liftOn_mkLift b hl hr hs, al _ _ hl' hl'',
        ar _ _ hr' hr'']
    · exact generic (by simp [startsLift]; exact fun e => hb e.symm)

/-- `comp` commutes with a leading `liftOn`. -/
theorem comp_liftOn (b : Bool) {l r x w : NF} (hl : Reduced l) (hr : Reduced r)
    (hn : (l.isNil && r.isNil) = false) (al : AssocAt l) (ar : AssocAt r)
    (hx : Reduced x) (hw : Reduced w) :
    comp (liftOn b l r x) w = liftOn b l r (comp x w) := by
  have generic : x.startsLift b = false → comp (liftOn b l r x) w = liftOn b l r (comp x w) := by
    intro hs
    rw [liftOn_of_not_starts hs, mkLift_of_not_nil hn, comp_lift]
  cases x with
  | nil => exact generic rfl
  | atom => exact generic rfl
  | lift b' l' r' x =>
    by_cases hb : b = b'
    · subst b'
      obtain ⟨hl', hr', _, hx', _⟩ := hx
      rw [liftOn_lift_same, comp_mkLift b _ _ _ _ (comp_reduced hx' hw), comp_lift,
        liftOn_liftOn b hl hr hl' hr' al ar (comp_reduced hx' hw)]
    · exact generic (by simp [startsLift]; exact fun e => hb e.symm)

/-- Composition of reduced words is associative. -/
theorem comp_assoc {u v w : NF} (hu : Reduced u) (hv : Reduced v) (hw : Reduced w) :
    comp (comp u v) w = comp u (comp v w) := by
  induction u generalizing v w with
  | nil => rfl
  | atom k s u ih =>
    show comp (consAtom k s (comp u v)) w = consAtom k s (comp u (comp v w))
    rw [comp_consAtom k s (comp_reduced hu.1 hv) hw, ih hu.1 hv hw]
  | lift b l r u ihl ihr ihu =>
    obtain ⟨hl, hr, hn, hu', _⟩ := hu
    rw [comp_lift, comp_lift,
      comp_liftOn b hl hr hn (fun _ _ => ihl hl) (fun _ _ => ihr hr) (comp_reduced hu' hv) hw,
      ihu hu' hv hw]

/-! ### Inverses -/

/-- The inverse of a reduced word is reduced. -/
theorem inv_reduced {u : NF} (hu : Reduced u) : Reduced (inv u) := by
  induction u with
  | nil => trivial
  | atom k s u ih => exact comp_reduced (u := inv u) (v := atom k (!s) nil) (ih hu.1) ⟨trivial, rfl⟩
  | lift b l r u ihl ihr ihu =>
    exact comp_reduced (ihu hu.2.2.2.1)
      (mkLift_reduced b (ihl hu.1) (ihr hu.2.1) trivial rfl)

/-- A reduced word with an empty inverse is empty. -/
theorem eq_nil_of_inv {u : NF} (hu : Reduced u) (h : comp u (inv u) = nil) (h' : inv u = nil) :
    u = nil := by
  rw [h', comp_nil hu] at h
  exact h

/-- A reduced word cancels with its inverse on the right and on the left. -/
theorem comp_inv_both {u : NF} (hu : Reduced u) : comp u (inv u) = nil ∧ comp (inv u) u = nil := by
  induction u with
  | nil => exact ⟨rfl, rfl⟩
  | atom k s u ih =>
    obtain ⟨ih1, ih2⟩ := ih hu.1
    have hi := inv_reduced hu.1
    have ha : Reduced (atom k (!s) nil) := ⟨trivial, rfl⟩
    constructor
    · show consAtom k s (comp u (comp (inv u) (atom k (!s) nil))) = nil
      rw [← comp_assoc hu.1 hi ha, ih1]
      exact consAtom_atom_inv k s nil
    · show comp (comp (inv u) (atom k (!s) nil)) (atom k s u) = nil
      rw [comp_assoc hi ha hu]
      show comp (inv u) (consAtom k (!s) (atom k s u)) = nil
      rw [consAtom_atom_inv', ih2]
  | lift b l r u ihl ihr ihu =>
    obtain ⟨hl, hr, hn, hu', hs⟩ := hu
    obtain ⟨l1, l2⟩ := ihl hl
    obtain ⟨r1, r2⟩ := ihr hr
    obtain ⟨u1, u2⟩ := ihu hu'
    have hil := inv_reduced hl
    have hir := inv_reduced hr
    have hiu := inv_reduced hu'
    have hn' : ((inv l).isNil && (inv r).isNil) = false := by
      cases h1 : (inv l).isNil <;> cases h2 : (inv r).isNil <;> simp only [Bool.and_self,
        Bool.and_false, Bool.false_and]
      rw [isNil_eq_true] at h1 h2
      rw [eq_nil_of_inv hl l1 h1, eq_nil_of_inv hr r1 h2] at hn
      exact absurd hn (by decide)
    have hm : mkLift b (inv l) (inv r) nil = lift b (inv l) (inv r) nil := mkLift_of_not_nil hn'
    have hmr : Reduced (lift b (inv l) (inv r) nil) := ⟨hil, hir, hn', trivial, rfl⟩
    constructor
    · show comp (lift b l r u) (comp (inv u) (mkLift b (inv l) (inv r) nil)) = nil
      rw [hm, comp_lift, ← comp_assoc hu' hiu hmr, u1]
      show liftOn b l r (lift b (inv l) (inv r) nil) = nil
      rw [liftOn_lift_same, l1, r1]
      rfl
    · show comp (comp (inv u) (mkLift b (inv l) (inv r) nil)) (lift b l r u) = nil
      rw [hm, comp_assoc (w := lift b l r u) hiu hmr ⟨hl, hr, hn, hu', hs⟩, comp_lift]
      show comp (inv u) (liftOn b (inv l) (inv r) (lift b l r u)) = nil
      rw [liftOn_lift_same, l2, r2]
      exact u2

/-- A reduced word cancels with its inverse on the right. -/
theorem comp_inv {u : NF} (hu : Reduced u) : comp u (inv u) = nil := (comp_inv_both hu).1

/-- A reduced word cancels with its inverse on the left. -/
theorem inv_comp_self {u : NF} (hu : Reduced u) : comp (inv u) u = nil := (comp_inv_both hu).2

/-- Inversion is an involution on reduced words. -/
theorem inv_inv {u : NF} (hu : Reduced u) : inv (inv u) = u := by
  have hi := inv_reduced hu
  have hii := inv_reduced hi
  calc inv (inv u) = comp (inv (inv u)) (comp (inv u) u) := by rw [inv_comp_self hu, comp_nil hii]
    _ = comp (comp (inv (inv u)) (inv u)) u := (comp_assoc hii hi hu).symm
    _ = u := by rw [inv_comp_self hi]; rfl

/-- Inversion reverses composition on reduced words. -/
theorem inv_comp {u v : NF} (hu : Reduced u) (hv : Reduced v) :
    inv (comp u v) = comp (inv v) (inv u) := by
  have hc := comp_reduced hu hv
  have hiu := inv_reduced hu
  have hiv := inv_reduced hv
  have hic := inv_reduced hc
  have hx := comp_reduced hiv hiu
  have key : comp (comp u v) (comp (inv v) (inv u)) = nil := by
    rw [comp_assoc hu hv hx, ← comp_assoc hv hiv hiu, comp_inv hv]
    exact comp_inv hu
  calc inv (comp u v) = comp (inv (comp u v)) (comp (comp u v) (comp (inv v) (inv u))) := by
        rw [key, comp_nil hic]
    _ = comp (comp (inv (comp u v)) (comp u v)) (comp (inv v) (inv u)) :=
        (comp_assoc hic hc hx).symm
    _ = comp (inv v) (inv u) := by rw [inv_comp_self hc]; rfl

/-- Inversion of a single lift inverts the components. -/
theorem inv_mkLift (b : Bool) (A B : NF) : inv (mkLift b A B nil) = mkLift b (inv A) (inv B) nil := by
  by_cases h : (A.isNil && B.isNil) = true
  · have h' := h
    simp only [Bool.and_eq_true, isNil_eq_true] at h'
    obtain ⟨rfl, rfl⟩ := h'
    rfl
  · rw [mkLift_of_not_nil (by simpa using h)]
    rfl

/-- Two single lifts of one kind compose componentwise. -/
theorem comp_mkLift_mkLift (b : Bool) {A B C D : NF} (hA : Reduced A) (hB : Reduced B) :
    comp (mkLift b A B nil) (mkLift b C D nil) = mkLift b (comp A C) (comp B D) nil := by
  by_cases h : (A.isNil && B.isNil) = true
  · have h' := h
    simp only [Bool.and_eq_true, isNil_eq_true] at h'
    obtain ⟨rfl, rfl⟩ := h'
    rfl
  · rw [mkLift_of_not_nil (by simpa using h), comp_lift]
    exact liftOn_mkLift b hA hB rfl

end NF

open NF in
/-- The normal form of a word. -/
def normalize : {x y : Code} → Map x y → NF
  | _, _, .id _ => .nil
  | _, _, .atom k => .atom k true .nil
  | _, _, .inv e => (normalize e).inv
  | _, _, .comp e h => (normalize e).comp (normalize h)
  | _, _, .pair a b => mkLift false (normalize a) (normalize b) .nil
  | _, _, .either a b => mkLift true (normalize a) (normalize b) .nil

/-- Every normal form is reduced. -/
theorem normalize_reduced {x y : Code} (w : Map x y) : (normalize w).Reduced := by
  induction w with
  | id => trivial
  | atom => exact ⟨trivial, rfl⟩
  | inv e ih => exact NF.inv_reduced ih
  | comp e h ihe ihh => exact NF.comp_reduced ihe ihh
  | pair a b iha ihb => exact NF.mkLift_reduced false iha ihb trivial rfl
  | either a b iha ihb => exact NF.mkLift_reduced true iha ihb trivial rfl

/-- Soundness of the invariant: structurally equal words have equal normal forms. -/
theorem normalize_eq_of_strEq {x y : Code} {e f : Map x y} (h : StrEq e f) :
    normalize e = normalize f := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | inv _ ih => simp only [normalize, ih]
  | comp _ _ ih1 ih2 => simp only [normalize, ih1, ih2]
  | pair _ _ ih1 ih2 => simp only [normalize, ih1, ih2]
  | either _ _ ih1 ih2 => simp only [normalize, ih1, ih2]
  | assoc e h k =>
    exact NF.comp_assoc (normalize_reduced e) (normalize_reduced h) (normalize_reduced k)
  | idl => rfl
  | idr e => exact NF.comp_nil (normalize_reduced e)
  | invr e => exact NF.comp_inv (normalize_reduced e)
  | invl e => exact NF.inv_comp_self (normalize_reduced e)
  | invinv e => exact NF.inv_inv (normalize_reduced e)
  | invcomp e h => exact NF.inv_comp (normalize_reduced e) (normalize_reduced h)
  | invid => rfl
  | invpair a b => exact NF.inv_mkLift false _ _
  | inveither a b => exact NF.inv_mkLift true _ _
  | pairid => rfl
  | eitherid => rfl
  | paircomp a b c d =>
    exact NF.comp_mkLift_mkLift false (normalize_reduced a) (normalize_reduced b)
  | eithercomp a b c d =>
    exact NF.comp_mkLift_mkLift true (normalize_reduced a) (normalize_reduced b)

/-! ## Typing and reification -/

namespace NF

/-- The target code of a normal form from a source code, if the word is typed there. -/
def tgt : NF → Code → Option Code
  | nil, x => some x
  | atom k true u, x => if x = k.src then u.tgt k.tgt else none
  | atom k false u, x => if x = k.tgt then u.tgt k.src else none
  | lift false l r u, .product x1 x2 =>
    (l.tgt x1).bind fun y1 => (r.tgt x2).bind fun y2 => u.tgt (.product y1 y2)
  | lift true l r u, .sum x1 x2 =>
    (l.tgt x1).bind fun y1 => (r.tgt x2).bind fun y2 => u.tgt (.sum y1 y2)
  | lift _ _ _ _, _ => none

/-- The typing predicate: `n` is a word from `x` to `y`. It is decidable. -/
abbrev Typed (n : NF) (x y : Code) : Prop := n.tgt x = some y

/-- The number of root atom letters (the `m` of the report's segment form). -/
def rootEdges : NF → Nat
  | nil => 0
  | atom _ _ u => rootEdges u + 1
  | lift _ _ _ u => rootEdges u

/-- The largest nesting depth of lift syllables. -/
def liftDepth : NF → Nat
  | nil => 0
  | atom _ _ u => liftDepth u
  | lift _ l r u => max (max (liftDepth l) (liftDepth r) + 1) (liftDepth u)

/-- Segment form: no lift letter follows a lift letter, at every depth. Between two root
atom letters there is then at most one lift syllable (the report's `h(i)`). -/
def Segmented : NF → Prop
  | nil => True
  | atom _ _ u => Segmented u
  | lift _ l r u => Segmented l ∧ Segmented r ∧ u.startsAnyLift = false ∧ Segmented u

end NF

open NF

/-- `Reifies n m`: the map `m` spells the normal form `n`, one `comp` step per letter, and
ends in `Map.id`. -/
inductive Reifies : NF → {x y : Code} → Map x y → Prop where
  | nil (x : Code) : Reifies .nil (Map.id x)
  | pos (k : AtomKey) {u : NF} {y : Code} {m : Map k.tgt y} :
      Reifies u m → Reifies (.atom k true u) (Map.comp (.atom k) m)
  | neg (k : AtomKey) {u : NF} {y : Code} {m : Map k.src y} :
      Reifies u m → Reifies (.atom k false u) (Map.comp (.inv (.atom k)) m)
  | pair {l r u : NF} {x1 y1 x2 y2 z : Code} {a : Map x1 y1} {c : Map x2 y2}
      {m : Map (.product y1 y2) z} :
      Reifies l a → Reifies r c → Reifies u m → Reifies (.lift false l r u) (Map.comp (.pair a c) m)
  | either {l r u : NF} {x1 y1 x2 y2 z : Code} {a : Map x1 y1} {c : Map x2 y2}
      {m : Map (.sum y1 y2) z} :
      Reifies l a → Reifies r c → Reifies u m → Reifies (.lift true l r u) (Map.comp (.either a c) m)

/-- A reification is unique: one normal form and one source give one target and one map. -/
theorem reifies_unique {n : NF} {x y y' : Code} {m : Map x y} {m' : Map x y'}
    (h : Reifies n m) (h' : Reifies n m') : y = y' ∧ HEq m m' := by
  induction h generalizing y' with
  | nil => cases h'; exact ⟨rfl, .rfl⟩
  | pos k _ ih =>
    cases h' with
    | pos _ h2 => obtain ⟨rfl, e⟩ := ih h2; cases e; exact ⟨rfl, .rfl⟩
  | neg k _ ih =>
    cases h' with
    | neg _ h2 => obtain ⟨rfl, e⟩ := ih h2; cases e; exact ⟨rfl, .rfl⟩
  | pair _ _ _ ihl ihr ihu =>
    cases h' with
    | pair hl2 hr2 hu2 =>
      obtain ⟨rfl, e1⟩ := ihl hl2; cases e1
      obtain ⟨rfl, e2⟩ := ihr hr2; cases e2
      obtain ⟨rfl, e3⟩ := ihu hu2; cases e3
      exact ⟨rfl, .rfl⟩
  | either _ _ _ ihl ihr ihu =>
    cases h' with
    | either hl2 hr2 hu2 =>
      obtain ⟨rfl, e1⟩ := ihl hl2; cases e1
      obtain ⟨rfl, e2⟩ := ihr hr2; cases e2
      obtain ⟨rfl, e3⟩ := ihu hu2; cases e3
      exact ⟨rfl, .rfl⟩

/-- `consAtom` with a positive sign follows `Map.comp (.atom k)`. -/
theorem reifies_consAtom_pos (k : AtomKey) {w : NF} {z : Code} {m' : Map k.tgt z}
    (hw : Reifies w m') : ∃ m, Reifies (consAtom k true w) m ∧ StrEq m (.comp (.atom k) m') := by
  cases w with
  | nil => exact ⟨_, .pos k hw, .refl _⟩
  | atom k' s' w =>
    by_cases h : k = k' ∧ true ≠ s'
    · obtain ⟨rfl, hs⟩ := h
      have : s' = false := by simpa using hs.symm
      subst this
      have e : consAtom k true (atom k false w) = w := consAtom_atom_inv k true w
      rw [e]
      cases hw with
      | neg _ h2 =>
        refine ⟨_, h2, .symm ?_⟩
        exact .trans (.symm (.assoc _ _ _)) (.trans (.comp (.invr _) (.refl _)) (.idl _))
    · rw [consAtom_atom_of_not w h]
      exact ⟨_, .pos k hw, .refl _⟩
  | lift => exact ⟨_, .pos k hw, .refl _⟩

/-- `consAtom` with a negative sign follows `Map.comp (.inv (.atom k))`. -/
theorem reifies_consAtom_neg (k : AtomKey) {w : NF} {z : Code} {m' : Map k.src z}
    (hw : Reifies w m') :
    ∃ m, Reifies (consAtom k false w) m ∧ StrEq m (.comp (.inv (.atom k)) m') := by
  cases w with
  | nil => exact ⟨_, .neg k hw, .refl _⟩
  | atom k' s' w =>
    by_cases h : k = k' ∧ false ≠ s'
    · obtain ⟨rfl, hs⟩ := h
      have : s' = true := by simpa using hs.symm
      subst this
      have e : consAtom k false (atom k true w) = w := consAtom_atom_inv k false w
      rw [e]
      cases hw with
      | pos _ h2 =>
        refine ⟨_, h2, .symm ?_⟩
        exact .trans (.symm (.assoc _ _ _)) (.trans (.comp (.invl _) (.refl _)) (.idl _))
    · rw [consAtom_atom_of_not w h]
      exact ⟨_, .neg k hw, .refl _⟩
  | lift => exact ⟨_, .neg k hw, .refl _⟩

/-- `mkLift false` follows `Map.comp (.pair _ _)`. -/
theorem reifies_mkLift_pair {L R w : NF} {x1 y1 x2 y2 z : Code} {cl : Map x1 y1}
    {cr : Map x2 y2} {m : Map (.product y1 y2) z} (hL : Reifies L cl) (hR : Reifies R cr)
    (hw : Reifies w m) :
    ∃ m', Reifies (mkLift false L R w) m' ∧ StrEq m' (.comp (.pair cl cr) m) := by
  by_cases h : (L.isNil && R.isNil) = true
  · rw [mkLift_of_nil h]
    have h' := h
    simp only [Bool.and_eq_true, isNil_eq_true] at h'
    obtain ⟨rfl, rfl⟩ := h'
    cases hL
    cases hR
    exact ⟨m, hw, .symm (.trans (.comp (.pairid _ _) (.refl _)) (.idl _))⟩
  · rw [mkLift_of_not_nil (by simpa using h)]
    exact ⟨_, .pair hL hR hw, .refl _⟩

/-- `mkLift true` follows `Map.comp (.either _ _)`. -/
theorem reifies_mkLift_either {L R w : NF} {x1 y1 x2 y2 z : Code} {cl : Map x1 y1}
    {cr : Map x2 y2} {m : Map (.sum y1 y2) z} (hL : Reifies L cl) (hR : Reifies R cr)
    (hw : Reifies w m) :
    ∃ m', Reifies (mkLift true L R w) m' ∧ StrEq m' (.comp (.either cl cr) m) := by
  by_cases h : (L.isNil && R.isNil) = true
  · rw [mkLift_of_nil h]
    have h' := h
    simp only [Bool.and_eq_true, isNil_eq_true] at h'
    obtain ⟨rfl, rfl⟩ := h'
    cases hL
    cases hR
    exact ⟨m, hw, .symm (.trans (.comp (.eitherid _ _) (.refl _)) (.idl _))⟩
  · rw [mkLift_of_not_nil (by simpa using h)]
    exact ⟨_, .either hL hR hw, .refl _⟩

/-- The composition hypothesis on a component, as the induction supplies it. -/
abbrev CompRep (l : NF) {x y : Code} (a : Map x y) : Prop :=
  ∀ {v : NF} {z : Code} {b : Map y z}, Reifies v b → ∃ m, Reifies (comp l v) m ∧ StrEq m (.comp a b)

/-- `liftOn false` follows `Map.comp (.pair _ _)`. -/
theorem reifies_liftOn_pair {l r w : NF} {x1 y1 x2 y2 z : Code} {al : Map x1 y1}
    {ar : Map x2 y2} {m' : Map (.product y1 y2) z} (hl : Reifies l al) (hr : Reifies r ar)
    (cl : CompRep l al) (cr : CompRep r ar) (hw : Reifies w m') :
    ∃ m, Reifies (liftOn false l r w) m ∧ StrEq m (.comp (.pair al ar) m') := by
  cases w with
  | nil => rw [liftOn_of_not_starts rfl]; exact reifies_mkLift_pair hl hr hw
  | atom => rw [liftOn_of_not_starts rfl]; exact reifies_mkLift_pair hl hr hw
  | lift b' l' r' w =>
    cases b' with
    | true => cases hw
    | false =>
      rw [liftOn_lift_same]
      cases hw with
      | pair hl' hr' hw' =>
        obtain ⟨c1, h1, e1⟩ := cl hl'
        obtain ⟨c2, h2, e2⟩ := cr hr'
        obtain ⟨m, hm, em⟩ := reifies_mkLift_pair h1 h2 hw'
        refine ⟨m, hm, em.trans ?_⟩
        exact .trans (.comp (.pair e1 e2) (.refl _)) <|
          .trans (.comp (.symm (.paircomp _ _ _ _)) (.refl _)) (.assoc _ _ _)

/-- `liftOn true` follows `Map.comp (.either _ _)`. -/
theorem reifies_liftOn_either {l r w : NF} {x1 y1 x2 y2 z : Code} {al : Map x1 y1}
    {ar : Map x2 y2} {m' : Map (.sum y1 y2) z} (hl : Reifies l al) (hr : Reifies r ar)
    (cl : CompRep l al) (cr : CompRep r ar) (hw : Reifies w m') :
    ∃ m, Reifies (liftOn true l r w) m ∧ StrEq m (.comp (.either al ar) m') := by
  cases w with
  | nil => rw [liftOn_of_not_starts rfl]; exact reifies_mkLift_either hl hr hw
  | atom => rw [liftOn_of_not_starts rfl]; exact reifies_mkLift_either hl hr hw
  | lift b' l' r' w =>
    cases b' with
    | false => cases hw
    | true =>
      rw [liftOn_lift_same]
      cases hw with
      | either hl' hr' hw' =>
        obtain ⟨c1, h1, e1⟩ := cl hl'
        obtain ⟨c2, h2, e2⟩ := cr hr'
        obtain ⟨m, hm, em⟩ := reifies_mkLift_either h1 h2 hw'
        refine ⟨m, hm, em.trans ?_⟩
        exact .trans (.comp (.either e1 e2) (.refl _)) <|
          .trans (.comp (.symm (.eithercomp _ _ _ _)) (.refl _)) (.assoc _ _ _)

/-- `comp` on normal forms follows `Map.comp` up to `StrEq`. -/
theorem reifies_comp {u v : NF} {x y z : Code} {a : Map x y} {b : Map y z}
    (hu : Reifies u a) (hv : Reifies v b) :
    ∃ m, Reifies (comp u v) m ∧ StrEq m (.comp a b) := by
  induction hu generalizing v z with
  | nil => exact ⟨b, hv, .symm (.idl b)⟩
  | pos k _ ih =>
    obtain ⟨m', hm', e'⟩ := ih hv
    obtain ⟨m, hm, e⟩ := reifies_consAtom_pos k hm'
    exact ⟨m, hm, e.trans (.trans (.comp (.refl _) e') (.symm (.assoc _ _ _)))⟩
  | neg k _ ih =>
    obtain ⟨m', hm', e'⟩ := ih hv
    obtain ⟨m, hm, e⟩ := reifies_consAtom_neg k hm'
    exact ⟨m, hm, e.trans (.trans (.comp (.refl _) e') (.symm (.assoc _ _ _)))⟩
  | pair hl hr _ ihl ihr ihu =>
    obtain ⟨m', hm', e'⟩ := ihu hv
    rw [comp_lift]
    obtain ⟨m, hm, e⟩ := reifies_liftOn_pair hl hr ihl ihr hm'
    exact ⟨m, hm, e.trans (.trans (.comp (.refl _) e') (.symm (.assoc _ _ _)))⟩
  | either hl hr _ ihl ihr ihu =>
    obtain ⟨m', hm', e'⟩ := ihu hv
    rw [comp_lift]
    obtain ⟨m, hm, e⟩ := reifies_liftOn_either hl hr ihl ihr hm'
    exact ⟨m, hm, e.trans (.trans (.comp (.refl _) e') (.symm (.assoc _ _ _)))⟩

/-- `inv` on normal forms follows `Map.inv` up to `StrEq`. -/
theorem reifies_inv {u : NF} {x y : Code} {a : Map x y} (hu : Reifies u a) :
    ∃ m, Reifies (inv u) m ∧ StrEq m (.inv a) := by
  induction hu with
  | nil x => exact ⟨_, .nil x, .symm (.invid x)⟩
  | pos k _ ih =>
    obtain ⟨m', hm', e'⟩ := ih
    obtain ⟨m, hm, e⟩ := reifies_comp hm' (.neg k (.nil _))
    exact ⟨m, hm, e.trans (.trans (.comp e' (.idr _)) (.symm (.invcomp _ _)))⟩
  | neg k _ ih =>
    obtain ⟨m', hm', e'⟩ := ih
    obtain ⟨m, hm, e⟩ := reifies_comp hm' (.pos k (.nil _))
    exact ⟨m, hm, e.trans (.trans (.comp e' (.trans (.idr _) (.symm (.invinv _))))
      (.symm (.invcomp _ _)))⟩
  | pair _ _ _ ihl ihr ihu =>
    obtain ⟨il, hil, el⟩ := ihl
    obtain ⟨ir, hir, er⟩ := ihr
    obtain ⟨iu, hiu, eu⟩ := ihu
    obtain ⟨s, hs, es⟩ := reifies_mkLift_pair hil hir (.nil _)
    obtain ⟨m, hm, e⟩ := reifies_comp hiu hs
    refine ⟨m, hm, e.trans ?_⟩
    exact .trans (.comp eu (.trans es (.trans (.idr _) (.trans (.pair el er) (.symm (.invpair _ _))))))
      (.symm (.invcomp _ _))
  | either _ _ _ ihl ihr ihu =>
    obtain ⟨il, hil, el⟩ := ihl
    obtain ⟨ir, hir, er⟩ := ihr
    obtain ⟨iu, hiu, eu⟩ := ihu
    obtain ⟨s, hs, es⟩ := reifies_mkLift_either hil hir (.nil _)
    obtain ⟨m, hm, e⟩ := reifies_comp hiu hs
    refine ⟨m, hm, e.trans ?_⟩
    exact .trans (.comp eu (.trans es (.trans (.idr _)
      (.trans (.either el er) (.symm (.inveither _ _)))))) (.symm (.invcomp _ _))

/-- Every word is structurally equal to the reification of its normal form. -/
theorem strEq_normalize {x y : Code} (w : Map x y) :
    ∃ m, Reifies (normalize w) m ∧ StrEq w m := by
  induction w with
  | id x => exact ⟨_, .nil x, .refl _⟩
  | atom k => exact ⟨_, .pos k (.nil _), .symm (.idr _)⟩
  | inv e ih =>
    obtain ⟨m, hm, em⟩ := ih
    obtain ⟨m', hm', e'⟩ := reifies_inv hm
    exact ⟨m', hm', (StrEq.inv em).trans e'.symm⟩
  | comp e h ihe ihh =>
    obtain ⟨me, hme, ee⟩ := ihe
    obtain ⟨mh, hmh, eh⟩ := ihh
    obtain ⟨m, hm, em⟩ := reifies_comp hme hmh
    exact ⟨m, hm, (StrEq.comp ee eh).trans em.symm⟩
  | pair a b iha ihb =>
    obtain ⟨ma, hma, ea⟩ := iha
    obtain ⟨mb, hmb, eb⟩ := ihb
    obtain ⟨m, hm, em⟩ := reifies_mkLift_pair hma hmb (.nil _)
    exact ⟨m, hm, (StrEq.pair ea eb).trans (.trans (.symm (.idr _)) em.symm)⟩
  | either a b iha ihb =>
    obtain ⟨ma, hma, ea⟩ := iha
    obtain ⟨mb, hmb, eb⟩ := ihb
    obtain ⟨m, hm, em⟩ := reifies_mkLift_either hma hmb (.nil _)
    exact ⟨m, hm, (StrEq.either ea eb).trans (.trans (.symm (.idr _)) em.symm)⟩

/-- Completeness of the invariant: equal normal forms give structurally equal words. -/
theorem strEq_of_normalize_eq {x y : Code} {e f : Map x y} (h : normalize e = normalize f) :
    StrEq e f := by
  obtain ⟨me, he, ee⟩ := strEq_normalize e
  obtain ⟨mf, hf, ef⟩ := strEq_normalize f
  rw [h] at he
  obtain ⟨_, hh⟩ := reifies_unique he hf
  cases hh
  exact ee.trans ef.symm

/-- `StrEq` is equality of normal forms. -/
theorem strEq_iff_normalize_eq {x y : Code} {e f : Map x y} :
    StrEq e f ↔ normalize e = normalize f :=
  ⟨normalize_eq_of_strEq, strEq_of_normalize_eq⟩

/-- `StrEq` is decidable on expanded words. -/
instance instDecidableStrEq {x y : Code} (e f : Map x y) : Decidable (StrEq e f) :=
  decidable_of_iff _ strEq_iff_normalize_eq.symm

/-- A loop is a structural identity if and only if its normal form is empty. -/
theorem normalize_eq_nil_iff {x : Code} (w : Map x x) :
    normalize w = .nil ↔ StrEq w (.id x) :=
  ⟨fun h => strEq_of_normalize_eq h, normalize_eq_of_strEq⟩

/-- A reified normal form is typed. -/
theorem reifies_typed {n : NF} {x y : Code} {m : Map x y} (h : Reifies n m) : n.Typed x y := by
  induction h with
  | nil => rfl
  | pos k _ ih => simpa [NF.Typed, NF.tgt] using ih
  | neg k _ ih => simpa [NF.Typed, NF.tgt] using ih
  | pair _ _ _ ihl ihr ihu =>
    simp only [NF.Typed] at ihl ihr ihu ⊢
    simp [NF.tgt, ihl, ihr, ihu]
  | either _ _ _ ihl ihr ihu =>
    simp only [NF.Typed] at ihl ihr ihu ⊢
    simp [NF.tgt, ihl, ihr, ihu]

/-- A typed normal form has a reification. -/
theorem exists_reifies {n : NF} {x y : Code} (h : n.Typed x y) : ∃ m : Map x y, Reifies n m := by
  induction n generalizing x y with
  | nil =>
    simp only [NF.Typed, NF.tgt, Option.some.injEq] at h
    subst h
    exact ⟨_, .nil x⟩
  | atom k s u ih =>
    cases s with
    | true =>
      simp only [NF.Typed, NF.tgt] at h
      split at h
      · rename_i hx; subst hx
        obtain ⟨m, hm⟩ := ih h
        exact ⟨_, .pos k hm⟩
      · cases h
    | false =>
      simp only [NF.Typed, NF.tgt] at h
      split at h
      · rename_i hx; subst hx
        obtain ⟨m, hm⟩ := ih h
        exact ⟨_, .neg k hm⟩
      · cases h
  | lift b l r u ihl ihr ihu =>
    cases b <;> cases x <;> simp [NF.Typed, NF.tgt, Option.bind_eq_some_iff] at h
    · obtain ⟨y1, h1, y2, h2, h3⟩ := h
      obtain ⟨a, ha⟩ := ihl h1
      obtain ⟨c, hc⟩ := ihr h2
      obtain ⟨m, hm⟩ := ihu h3
      exact ⟨_, .pair ha hc hm⟩
    · obtain ⟨y1, h1, y2, h2, h3⟩ := h
      obtain ⟨a, ha⟩ := ihl h1
      obtain ⟨c, hc⟩ := ihr h2
      obtain ⟨m, hm⟩ := ihu h3
      exact ⟨_, .either ha hc hm⟩

/-- The typing predicate is exactly the existence of a reification. -/
theorem typed_iff_reifies {n : NF} {x y : Code} : n.Typed x y ↔ ∃ m : Map x y, Reifies n m :=
  ⟨exists_reifies, fun ⟨_, h⟩ => reifies_typed h⟩

/-- The normal form of a word from `x` to `y` is typed from `x` to `y`. -/
theorem normalize_typed {x y : Code} (w : Map x y) : (normalize w).Typed x y := by
  obtain ⟨_, h, _⟩ := strEq_normalize w
  exact reifies_typed h

/-- A typed reduced word is in segment form: lift kinds follow the code, so two adjacent
lifts would have one kind and would merge. -/
theorem reifies_segmented {n : NF} {x y : Code} {m : Map x y} (h : Reifies n m) (hn : n.Reduced) :
    n.Segmented := by
  induction h with
  | nil => trivial
  | pos k _ ih => exact ih hn.1
  | neg k _ ih => exact ih hn.1
  | @pair l r u _ _ _ _ _ _ _ _ _ _ hu ihl ihr ihu =>
    obtain ⟨hl, hr, _, hu', hs⟩ := hn
    refine ⟨ihl hl, ihr hr, ?_, ihu hu'⟩
    cases u with
    | lift b _ _ _ => cases b with
      | true => cases hu
      | false => simp [NF.startsLift] at hs
    | _ => rfl
  | @either l r u _ _ _ _ _ _ _ _ _ _ hu ihl ihr ihu =>
    obtain ⟨hl, hr, _, hu', hs⟩ := hn
    refine ⟨ihl hl, ihr hr, ?_, ihu hu'⟩
    cases u with
    | lift b _ _ _ => cases b with
      | false => cases hu
      | true => simp [NF.startsLift] at hs
    | _ => rfl

/-- The normal form of a word is reduced and in segment form. -/
theorem normalize_segmented {x y : Code} (w : Map x y) : (normalize w).Segmented := by
  obtain ⟨_, h, _⟩ := strEq_normalize w
  exact reifies_segmented h (normalize_reduced w)

/-- A reduced normal form is the normal form of each of its reifications. -/
theorem normalize_of_reifies {n : NF} {x y : Code} {m : Map x y} (h : Reifies n m)
    (hn : n.Reduced) : normalize m = n := by
  induction h with
  | nil => rfl
  | pos k _ ih =>
    show consAtom k true (normalize _) = _
    rw [ih hn.1, consAtom_of_not_starts hn.2]
  | neg k _ ih =>
    show consAtom k false (normalize _) = _
    rw [ih hn.1, consAtom_of_not_starts hn.2]
  | pair _ _ _ ihl ihr ihu =>
    obtain ⟨hl, hr, hnn, hu, hs⟩ := hn
    show NF.comp (mkLift false (normalize _) (normalize _) .nil) (normalize _) = _
    rw [ihl hl, ihr hr, ihu hu, mkLift_of_not_nil hnn, comp_lift]
    rw [NF.nil_comp, liftOn_of_not_starts hs, mkLift_of_not_nil hnn]
  | either _ _ _ ihl ihr ihu =>
    obtain ⟨hl, hr, hnn, hu, hs⟩ := hn
    show NF.comp (mkLift true (normalize _) (normalize _) .nil) (normalize _) = _
    rw [ihl hl, ihr hr, ihu hu, mkLift_of_not_nil hnn, comp_lift]
    rw [NF.nil_comp, liftOn_of_not_starts hs, mkLift_of_not_nil hnn]

/-- The reduced typed words are exactly the normal forms of typed words. -/
theorem reduced_typed_iff {n : NF} {x y : Code} :
    (n.Reduced ∧ n.Typed x y) ↔ ∃ w : Map x y, normalize w = n := by
  constructor
  · rintro ⟨hn, ht⟩
    obtain ⟨m, hm⟩ := exists_reifies ht
    exact ⟨m, normalize_of_reifies hm hn⟩
  · rintro ⟨w, rfl⟩
    exact ⟨normalize_reduced w, normalize_typed w⟩

/-- A reification of a reduced nonempty loop word is a structural nonidentity. -/
theorem not_strEq_of_reifies {n : NF} {x : Code} {m : Map x x} (h : Reifies n m) (hn : n.Reduced)
    (hne : n ≠ .nil) : ¬ StrEq m (.id x) := fun e =>
  hne ((normalize_of_reifies h hn).symm.trans ((normalize_eq_nil_iff m).2 e))

end Minerva.Affect.DependentCode.TypedNormalForm

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.NF' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.NF

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.NF.isNil' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.NF.isNil

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.NF.startsAtom' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.NF.startsAtom

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.NF.startsLift' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.NF.startsLift

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.NF.startsAnyLift' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.NF.startsAnyLift

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.NF.mkLift' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.NF.mkLift

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.NF.consAtom' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.NF.consAtom

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.NF.comp' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.NF.comp

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.NF.liftOn' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.NF.liftOn

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.NF.inv' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.NF.inv

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.NF.Reduced' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.NF.Reduced

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.NF.instDecidableReduced' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.NF.instDecidableReduced

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.NF.isNil_eq_true' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.NF.isNil_eq_true

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.NF.nil_comp' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.NF.nil_comp

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.NF.comp_lift' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.NF.comp_lift

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.NF.consAtom_reduced' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.NF.consAtom_reduced

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.NF.mkLift_reduced' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.NF.mkLift_reduced

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.NF.liftOn_reduced' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.NF.liftOn_reduced

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.NF.comp_reduced' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.NF.comp_reduced

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.NF.consAtom_of_not_starts' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.NF.consAtom_of_not_starts

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.NF.liftOn_of_not_starts' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.NF.liftOn_of_not_starts

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.NF.mkLift_of_not_nil' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.NF.mkLift_of_not_nil

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.NF.comp_nil' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.NF.comp_nil

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.NF.consAtom_atom_of_not' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.NF.consAtom_atom_of_not

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.NF.consAtom_atom_inv' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.NF.consAtom_atom_inv

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.NF.consAtom_atom_inv'' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.NF.consAtom_atom_inv'

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.NF.consAtom_cancel' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.NF.consAtom_cancel

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.NF.liftOn_nil_nil' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.NF.liftOn_nil_nil

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.NF.comp_consAtom' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.NF.comp_consAtom

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.NF.comp_mkLift' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.NF.comp_mkLift

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.NF.AssocAt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.NF.AssocAt

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.NF.mkLift_of_nil' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.NF.mkLift_of_nil

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.NF.liftOn_lift_same' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.NF.liftOn_lift_same

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.NF.liftOn_mkLift' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.NF.liftOn_mkLift

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.NF.liftOn_liftOn' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.NF.liftOn_liftOn

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.NF.comp_liftOn' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.NF.comp_liftOn

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.NF.comp_assoc' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.NF.comp_assoc

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.NF.inv_reduced' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.NF.inv_reduced

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.NF.eq_nil_of_inv' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.NF.eq_nil_of_inv

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.NF.comp_inv_both' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.NF.comp_inv_both

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.NF.comp_inv' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.NF.comp_inv

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.NF.inv_comp_self' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.NF.inv_comp_self

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.NF.inv_inv' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.NF.inv_inv

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.NF.inv_comp' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.NF.inv_comp

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.NF.inv_mkLift' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.NF.inv_mkLift

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.NF.comp_mkLift_mkLift' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.NF.comp_mkLift_mkLift

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.normalize' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.normalize

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.normalize_reduced' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.normalize_reduced

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.normalize_eq_of_strEq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.normalize_eq_of_strEq

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.NF.tgt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.NF.tgt

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.NF.Typed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.NF.Typed

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.NF.rootEdges' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.NF.rootEdges

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.NF.liftDepth' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.NF.liftDepth

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.NF.Segmented' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.NF.Segmented

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.Reifies' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.Reifies

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.reifies_unique' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.reifies_unique

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.reifies_consAtom_pos' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.reifies_consAtom_pos

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.reifies_consAtom_neg' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.reifies_consAtom_neg

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.reifies_mkLift_pair' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.reifies_mkLift_pair

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.reifies_mkLift_either' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.reifies_mkLift_either

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.CompRep' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.CompRep

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.reifies_liftOn_pair' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.reifies_liftOn_pair

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.reifies_liftOn_either' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.reifies_liftOn_either

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.reifies_comp' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.reifies_comp

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.reifies_inv' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.reifies_inv

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.strEq_normalize' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.strEq_normalize

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.strEq_of_normalize_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.strEq_of_normalize_eq

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.strEq_iff_normalize_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.strEq_iff_normalize_eq

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.instDecidableStrEq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.instDecidableStrEq

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.normalize_eq_nil_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.normalize_eq_nil_iff

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.reifies_typed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.reifies_typed

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.exists_reifies' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.exists_reifies

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.typed_iff_reifies' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.typed_iff_reifies

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.normalize_typed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.normalize_typed

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.reifies_segmented' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.reifies_segmented

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.normalize_segmented' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.normalize_segmented

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.normalize_of_reifies' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.normalize_of_reifies

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.reduced_typed_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.reduced_typed_iff

/-- info: 'Minerva.Affect.DependentCode.TypedNormalForm.not_strEq_of_reifies' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedNormalForm.not_strEq_of_reifies
