import Minerva.Affect.DependentCode.TypedCompletenessInterface

/-! Typed completeness: the level realization of reduced normal forms.

`real n x L c` realizes the normal form `n` at the source code `x`, at level `L`, with fresh
identities from the counter `c`. It gives a start value, a finish value and table rows. A
root atom letter gives one row from the current value to the start of the next segment. A
lift letter realizes its components at level `L + 1`; an `either` realizes one nonempty
component. A leaf at depth `d` of a value at level `L` carries the level `L + d` and a fresh
identity. Levels separate root rows from nested rows of the same key, also for keys whose
endpoint contains their own endpoint (`Split[0,0]`, `Radix[1,1]`). Fresh identities
separate segments. Reducedness excludes the last collision: two adjacent opposite signs of
one key. The rows are a partial injection per key; K2 completes them to a typed model, and
the model moves the start of the word.
-/

namespace Minerva.Affect.DependentCode.TypedCompleteness

open Minerva.Affect.DependentCode.FiniteNormalizers
open Minerva.Affect.DependentCode.FiniteNormalizerMaps
open Minerva.Affect.DependentCode.TypedWitness
open Minerva.Affect.DependentCode.TypedNormalForm
open Minerva.Affect.DependentCode.TypedNormalForm.NF

/-! ## Labels: a level and an identity -/

/-- The level of a label. -/
abbrev level (l : Nat) : Nat := (Nat.unpair l).1

/-- The identity of a label. -/
abbrev ident (l : Nat) : Nat := (Nat.unpair l).2

/-- Every leaf identity of the value is in `[lo, hi)`. -/
def IdsIn (lo hi : Nat) : GVal → Prop
  | .leaf _ l => lo ≤ ident l ∧ ident l < hi
  | .pair u v => IdsIn lo hi u ∧ IdsIn lo hi v
  | .inl u => IdsIn lo hi u
  | .inr u => IdsIn lo hi u

/-- Balanced level `L`: a leaf at depth `d` has the level `L + d`. -/
def Bal : Nat → GVal → Prop
  | L, .leaf _ l => level l = L
  | L, .pair u v => Bal (L + 1) u ∧ Bal (L + 1) v
  | L, .inl u => Bal (L + 1) u
  | L, .inr u => Bal (L + 1) u

/-- Balanced at some level from `L` on. -/
def Deep (L : Nat) (v : GVal) : Prop := ∃ L', L ≤ L' ∧ Bal L' v

/-- `IdsIn` is monotone in the interval. -/
theorem IdsIn.mono {lo hi lo' hi' : Nat} (h1 : lo' ≤ lo) (h2 : hi ≤ hi') :
    ∀ {v : GVal}, IdsIn lo hi v → IdsIn lo' hi' v
  | .leaf _ _, h => ⟨Nat.le_trans h1 h.1, Nat.lt_of_lt_of_le h.2 h2⟩
  | .pair _ _, h => ⟨IdsIn.mono h1 h2 h.1, IdsIn.mono h1 h2 h.2⟩
  | .inl u, h => IdsIn.mono h1 h2 (v := u) h
  | .inr u, h => IdsIn.mono h1 h2 (v := u) h

/-- No value has its identities in two disjoint intervals: every value has a leaf. -/
theorem ids_disjoint {a b a' b' : Nat} (hb : b ≤ a') :
    ∀ {v : GVal}, IdsIn a b v → IdsIn a' b' v → False
  | .leaf _ _, h, h' => by have := h.2; have := h'.1; omega
  | .pair _ _, h, h' => ids_disjoint hb h.1 h'.1
  | .inl u, h, h' => ids_disjoint hb (v := u) h h'
  | .inr u, h, h' => ids_disjoint hb (v := u) h h'

/-- Values with identities in disjoint intervals differ. -/
theorem ne_of_ids {a b a' b' : Nat} (hb : b ≤ a') {v w : GVal} (hv : IdsIn a b v)
    (hw : IdsIn a' b' w) : v ≠ w := by
  rintro rfl
  exact ids_disjoint hb hv hw

/-- The balanced level of a value is unique. -/
theorem bal_unique : ∀ {L L' : Nat} {v : GVal}, Bal L v → Bal L' v → L = L'
  | _, _, .leaf _ _, h, h' => h.symm.trans h'
  | _, _, .pair _ _, h, h' => Nat.succ.inj (bal_unique h.1 h'.1)
  | _, _, .inl u, h, h' => Nat.succ.inj (bal_unique (v := u) h h')
  | _, _, .inr u, h, h' => Nat.succ.inj (bal_unique (v := u) h h')

/-- A value at level `L` differs from every value at a deeper level. -/
theorem ne_of_bal_deep {L : Nat} {v w : GVal} (hv : Bal L v) (hw : Deep (L + 1) w) : v ≠ w := by
  rintro rfl
  obtain ⟨L', hL, hb⟩ := hw
  have := bal_unique hv hb
  omega

/-! ## Fresh values and the realization -/

/-- A fresh value of a code at level `L`: identities from `c` on, left first, sums left. -/
def fresh : Code → Nat → Nat → GVal × Nat
  | .fin n, L, c => (.leaf n (Nat.pair L c), c + 1)
  | .product a b, L, c =>
    let u := fresh a (L + 1) c
    let v := fresh b (L + 1) u.2
    (.pair u.1 v.1, v.2)
  | .sum a _, L, c =>
    let u := fresh a (L + 1) c
    (.inl u.1, u.2)

/-- A fresh value fits its code, is balanced, and uses new identities only. -/
theorem fresh_spec : ∀ (x : Code) (L c : Nat),
    c ≤ (fresh x L c).2 ∧ IdsIn c (fresh x L c).2 (fresh x L c).1 ∧ Bal L (fresh x L c).1 ∧
      Fits x (fresh x L c).1
  | .fin n, L, c => by
    refine ⟨Nat.le_succ c, ?_, ?_, Fits.leaf n _⟩ <;>
      simp [fresh, IdsIn, Bal, level, ident, Nat.unpair_pair]
  | .product a b, L, c => by
    obtain ⟨h1, h2, h3, h4⟩ := fresh_spec a (L + 1) c
    obtain ⟨g1, g2, g3, g4⟩ := fresh_spec b (L + 1) (fresh a (L + 1) c).2
    exact ⟨Nat.le_trans h1 g1, ⟨h2.mono le_rfl g1, g2.mono h1 le_rfl⟩, ⟨h3, g3⟩, .pair h4 g4⟩
  | .sum a _, L, c => by
    obtain ⟨h1, h2, h3, h4⟩ := fresh_spec a (L + 1) c
    exact ⟨h1, h2, h3, .inl h4⟩

/-- The output of a realization: start, finish, rows, and the next free identity. -/
structure Out where
  start : GVal
  finish : GVal
  rows : List Row
  next : Nat
  deriving Repr

/-- The component codes of a product or sum code. -/
def parts : Code → Code × Code
  | .fin _ => (.fin 0, .fin 0)
  | .sum a b => (a, b)
  | .product a b => (a, b)

/-- The level realization of a normal form at a source code, a level and a counter. -/
def real : NF → Code → Nat → Nat → Out
  | .nil, x, L, c => ⟨(fresh x L c).1, (fresh x L c).1, [], (fresh x L c).2⟩
  | .atom k s u, _, L, c =>
    let f := fresh (side s k.src k.tgt) L c
    let o := real u (side s k.tgt k.src) L f.2
    ⟨f.1, o.finish, Row.make k s f.1 o.start :: o.rows, o.next⟩
  | .lift b l r u, x, L, c =>
    let h : Out :=
      match b with
      | false =>
        let ol := real l (parts x).1 (L + 1) c
        let orr := real r (parts x).2 (L + 1) ol.next
        ⟨.pair ol.start orr.start, .pair ol.finish orr.finish, ol.rows ++ orr.rows, orr.next⟩
      | true =>
        if l.isNil then
          let orr := real r (parts x).2 (L + 1) c
          ⟨.inr orr.start, .inr orr.finish, orr.rows, orr.next⟩
        else
          let ol := real l (parts x).1 (L + 1) c
          ⟨.inl ol.start, .inl ol.finish, ol.rows, ol.next⟩
    let o : Out :=
      match u with
      | .atom k s u' =>
        let o := real u' (side s k.tgt k.src) L h.next
        ⟨h.finish, o.finish, Row.make k s h.finish o.start :: o.rows, o.next⟩
      | _ => ⟨h.finish, h.finish, [], h.next⟩
    ⟨h.start, o.finish, h.rows ++ o.rows, o.next⟩

/-- The realization of one lift letter. -/
def realHead (b : Bool) (l r : NF) (x : Code) (L c : Nat) : Out :=
  match b with
  | false =>
    let ol := real l (parts x).1 (L + 1) c
    let orr := real r (parts x).2 (L + 1) ol.next
    ⟨.pair ol.start orr.start, .pair ol.finish orr.finish, ol.rows ++ orr.rows, orr.next⟩
  | true =>
    if l.isNil then
      let orr := real r (parts x).2 (L + 1) c
      ⟨.inr orr.start, .inr orr.finish, orr.rows, orr.next⟩
    else
      let ol := real l (parts x).1 (L + 1) c
      ⟨.inl ol.start, .inl ol.finish, ol.rows, ol.next⟩

/-- The realization of a word from a given start value. Only an atom head uses it. -/
def realFrom (n : NF) (pre : GVal) (L c : Nat) : Out :=
  match n with
  | .atom k s u =>
    let o := real u (side s k.tgt k.src) L c
    ⟨pre, o.finish, Row.make k s pre o.start :: o.rows, o.next⟩
  | _ => ⟨pre, pre, [], c⟩

/-- An empty word realizes as a fresh value from it to itself. -/
theorem real_nil (x : Code) (L c : Nat) :
    real .nil x L c = realFrom .nil (fresh x L c).1 L (fresh x L c).2 := rfl

/-- An atom head realizes from a fresh start value. -/
theorem real_atom (k : AtomKey) (s : Bool) (u : NF) (x : Code) (L c : Nat) :
    real (.atom k s u) x L c =
      realFrom (.atom k s u) (fresh (side s k.src k.tgt) L c).1 L
        (fresh (side s k.src k.tgt) L c).2 := rfl

/-- A lift head realizes as the lift letter, then the rest from the lift finish. -/
theorem real_lift (b : Bool) (l r u : NF) (x : Code) (L c : Nat) :
    real (.lift b l r u) x L c =
      ⟨(realHead b l r x L c).start,
        (realFrom u (realHead b l r x L c).finish L (realHead b l r x L c).next).finish,
        (realHead b l r x L c).rows ++
          (realFrom u (realHead b l r x L c).finish L (realHead b l r x L c).next).rows,
        (realFrom u (realHead b l r x L c).finish L (realHead b l r x L c).next).next⟩ := by
  cases b <;> cases u <;> rfl

/-- The `pair` letter realizes both components. -/
theorem realHead_pair (l r : NF) (x : Code) (L c : Nat) :
    realHead false l r x L c =
      ⟨.pair (real l (parts x).1 (L + 1) c).start
          (real r (parts x).2 (L + 1) (real l (parts x).1 (L + 1) c).next).start,
        .pair (real l (parts x).1 (L + 1) c).finish
          (real r (parts x).2 (L + 1) (real l (parts x).1 (L + 1) c).next).finish,
        (real l (parts x).1 (L + 1) c).rows ++
          (real r (parts x).2 (L + 1) (real l (parts x).1 (L + 1) c).next).rows,
        (real r (parts x).2 (L + 1) (real l (parts x).1 (L + 1) c).next).next⟩ := rfl

/-- The `either` letter with an empty left component realizes the right one. -/
theorem realHead_inr {l : NF} (r : NF) (x : Code) (L c : Nat) (hl : l.isNil = true) :
    realHead true l r x L c =
      ⟨.inr (real r (parts x).2 (L + 1) c).start, .inr (real r (parts x).2 (L + 1) c).finish,
        (real r (parts x).2 (L + 1) c).rows, (real r (parts x).2 (L + 1) c).next⟩ := by
  simp [realHead, hl]

/-- The `either` letter with a nonempty left component realizes the left one. -/
theorem realHead_inl {l : NF} (r : NF) (x : Code) (L c : Nat) (hl : ¬ l.isNil = true) :
    realHead true l r x L c =
      ⟨.inl (real l (parts x).1 (L + 1) c).start, .inl (real l (parts x).1 (L + 1) c).finish,
        (real l (parts x).1 (L + 1) c).rows, (real l (parts x).1 (L + 1) c).next⟩ := by
  simp [realHead, hl]

/-! ## The untyped invariant -/

/-- Per key, two row lists do not share a source or a target. -/
def Apart (R S : List Row) : Prop :=
  ∀ ρ ∈ R, ∀ σ ∈ S, ρ.key = σ.key → ρ.src ≠ σ.src ∧ ρ.tgt ≠ σ.tgt

/-- Two injective row lists that are apart give an injective union. -/
theorem rowsInjective_append {R S : List Row} (hR : Generic.RowsInjective R)
    (hS : Generic.RowsInjective S) (h : Apart R S) : Generic.RowsInjective (R ++ S) := by
  intro ρ hρ σ hσ hk
  rcases List.mem_append.mp hρ with hρ | hρ <;> rcases List.mem_append.mp hσ with hσ | hσ
  · exact hR ρ hρ σ hσ hk
  · obtain ⟨h1, h2⟩ := h ρ hρ σ hσ hk
    exact ⟨fun e => absurd e h1, fun e => absurd e h2⟩
  · obtain ⟨h1, h2⟩ := h σ hσ ρ hρ hk.symm
    exact ⟨fun e => absurd e.symm h1, fun e => absurd e.symm h2⟩
  · exact hS ρ hρ σ hσ hk

/-- One row is injective. -/
theorem rowsInjective_single (ρ : Row) : Generic.RowsInjective [ρ] := by
  intro a ha b hb _
  simp only [List.mem_singleton] at ha hb
  subst ha hb
  exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- Row injectivity is decidable. -/
instance instDecidableRowsInjective (R : List Row) : Decidable (Generic.RowsInjective R) :=
  inferInstanceAs (Decidable (∀ r ∈ R, ∀ s ∈ R, r.key = s.key → (r.src = s.src ↔ r.tgt = s.tgt)))

/-- The invariant of `real`. -/
structure RealInv (n : NF) (L c : Nat) (o : Out) : Prop where
  le : c ≤ o.next
  start_ids : IdsIn c o.next o.start
  start_bal : Bal L o.start
  finish_ids : IdsIn c o.next o.finish
  finish_bal : Bal L o.finish
  rows_ids : ∀ ρ ∈ o.rows, IdsIn c o.next ρ.src ∧ IdsIn c o.next ρ.tgt
  rows_deep : ∀ ρ ∈ o.rows, Deep L ρ.src ∧ Deep L ρ.tgt
  inj : Generic.RowsInjective o.rows
  contact : ∀ ρ ∈ o.rows, (ρ.src = o.start → n.startsAtom ρ.key true = true) ∧
    (ρ.tgt = o.start → n.startsAtom ρ.key false = true)
  move : n ≠ .nil → o.start ≠ o.finish

/-- The invariant of `realFrom`, for a start value `pre` with old identities. -/
structure FromInv (n : NF) (pre : GVal) (L c : Nat) (o : Out) : Prop where
  le : c ≤ o.next
  start : o.start = pre
  finish : o.finish = pre ∨ IdsIn c o.next o.finish
  finish_bal : Bal L o.finish
  rows_vals : ∀ ρ ∈ o.rows, (ρ.src = pre ∨ IdsIn c o.next ρ.src) ∧
    (ρ.tgt = pre ∨ IdsIn c o.next ρ.tgt)
  rows_deep : ∀ ρ ∈ o.rows, Deep L ρ.src ∧ Deep L ρ.tgt
  inj : Generic.RowsInjective o.rows
  contact : ∀ ρ ∈ o.rows, (ρ.src = pre → n.startsAtom ρ.key true = true) ∧
    (ρ.tgt = pre → n.startsAtom ρ.key false = true)
  move : (∃ k s u, n = .atom k s u) → pre ≠ o.finish

/-- The invariant of one realized lift letter. -/
structure HeadInv (L c : Nat) (h : Out) : Prop where
  le : c ≤ h.next
  start_ids : IdsIn c h.next h.start
  start_bal : Bal L h.start
  finish_ids : IdsIn c h.next h.finish
  finish_bal : Bal L h.finish
  rows_ids : ∀ ρ ∈ h.rows, IdsIn c h.next ρ.src ∧ IdsIn c h.next ρ.tgt
  rows_deep : ∀ ρ ∈ h.rows, Deep (L + 1) ρ.src ∧ Deep (L + 1) ρ.tgt
  inj : Generic.RowsInjective h.rows
  move : h.start ≠ h.finish

/-- A balanced value is deep at its own level. -/
theorem deep_of_bal {L : Nat} {v : GVal} (h : Bal L v) : Deep L v := ⟨L, le_rfl, h⟩

/-- `Deep` is monotone in the level. -/
theorem Deep.mono {L L' : Nat} (hL : L ≤ L') {v : GVal} (h : Deep L' v) : Deep L v := by
  obtain ⟨M, hM, hb⟩ := h
  exact ⟨M, Nat.le_trans hL hM, hb⟩

/-- The empty realization from a start value. -/
theorem fromInv_trivial {n : NF} {pre : GVal} {L c : Nat} (hpre : Bal L pre)
    (hn : ∀ k s u, n ≠ .atom k s u) : FromInv n pre L c ⟨pre, pre, [], c⟩ where
  le := le_rfl
  start := rfl
  finish := .inl rfl
  finish_bal := hpre
  rows_vals := by simp
  rows_deep := by simp
  inj := by intro ρ h; simp at h
  contact := by simp
  move := by rintro ⟨k, s, u, rfl⟩; exact absurd rfl (hn k s u)

/-- An atom letter in front of a realized word. -/
theorem fromInv_atom {k : AtomKey} {s : Bool} {u : NF} {pre : GVal} {L c : Nat} {x : Code}
    (hu : u.startsAtom k (!s) = false) (hpre : IdsIn 0 c pre) (hbal : Bal L pre)
    (I : RealInv u L c (real u x L c)) :
    FromInv (.atom k s u) pre L c
      ⟨pre, (real u x L c).finish, Row.make k s pre (real u x L c).start :: (real u x L c).rows,
        (real u x L c).next⟩ := by
  set o := real u x L c
  have pre_ne : ∀ {v}, IdsIn c o.next v → pre ≠ v := fun hv => ne_of_ids le_rfl hpre hv
  refine ⟨I.le, rfl, .inr I.finish_ids, I.finish_bal, ?_, ?_, ?_, ?_, ?_⟩
  · intro ρ hρ
    rcases List.mem_cons.mp hρ with rfl | hρ
    · cases s
      · exact ⟨.inr I.start_ids, .inl rfl⟩
      · exact ⟨.inl rfl, .inr I.start_ids⟩
    · exact ⟨.inr (I.rows_ids ρ hρ).1, .inr (I.rows_ids ρ hρ).2⟩
  · intro ρ hρ
    rcases List.mem_cons.mp hρ with rfl | hρ
    · cases s
      · exact ⟨deep_of_bal I.start_bal, deep_of_bal hbal⟩
      · exact ⟨deep_of_bal hbal, deep_of_bal I.start_bal⟩
    · exact I.rows_deep ρ hρ
  · refine rowsInjective_append (R := [_]) (rowsInjective_single _) I.inj ?_
    intro ρ hρ σ hσ hk
    simp only [List.mem_singleton] at hρ
    subst hρ
    have hk' : σ.key = k := by rw [← hk]; cases s <;> rfl
    have c1 := I.contact σ hσ
    rw [hk'] at c1
    cases s
    · refine ⟨fun e => ?_, fun e => pre_ne (I.rows_ids σ hσ).2 e⟩
      have := c1.1 e.symm
      simp_all
    · refine ⟨fun e => pre_ne (I.rows_ids σ hσ).1 e, fun e => ?_⟩
      have := c1.2 e.symm
      simp_all
  · intro ρ hρ
    rcases List.mem_cons.mp hρ with rfl | hρ
    · cases s
      · refine ⟨fun e => absurd e.symm (pre_ne I.start_ids), fun _ => ?_⟩
        simp [Row.make, NF.startsAtom]
      · refine ⟨fun _ => ?_, fun e => absurd e.symm (pre_ne I.start_ids)⟩
        simp [Row.make, NF.startsAtom]
    · exact ⟨fun e => absurd e.symm (pre_ne (I.rows_ids ρ hρ).1),
        fun e => absurd e.symm (pre_ne (I.rows_ids ρ hρ).2)⟩
  · intro _
    exact pre_ne I.finish_ids

/-- One lift letter of a reduced word realizes with its invariant. -/
theorem headInv {b : Bool} {l r : NF} {x : Code} {L c : Nat}
    (hn : (l.isNil && r.isNil) = false)
    (Il : ∀ x c, RealInv l (L + 1) c (real l x (L + 1) c))
    (Ir : ∀ x c, RealInv r (L + 1) c (real r x (L + 1) c)) :
    HeadInv L c (realHead b l r x L c) := by
  cases b with
  | false =>
    set ol := real l (parts x).1 (L + 1) c
    set orr := real r (parts x).2 (L + 1) ol.next
    have A := Il (parts x).1 c
    have B := Ir (parts x).2 ol.next
    have l1 := A.le
    have l2 := B.le
    refine ⟨Nat.le_trans l1 l2, ⟨A.start_ids.mono le_rfl l2, B.start_ids.mono l1 le_rfl⟩,
      ⟨A.start_bal, B.start_bal⟩, ⟨A.finish_ids.mono le_rfl l2, B.finish_ids.mono l1 le_rfl⟩,
      ⟨A.finish_bal, B.finish_bal⟩, ?_, ?_, ?_, ?_⟩
    · intro ρ hρ
      rcases List.mem_append.mp hρ with hρ | hρ
      · exact ⟨(A.rows_ids ρ hρ).1.mono le_rfl l2, (A.rows_ids ρ hρ).2.mono le_rfl l2⟩
      · exact ⟨(B.rows_ids ρ hρ).1.mono l1 le_rfl, (B.rows_ids ρ hρ).2.mono l1 le_rfl⟩
    · intro ρ hρ
      rcases List.mem_append.mp hρ with hρ | hρ
      · exact A.rows_deep ρ hρ
      · exact B.rows_deep ρ hρ
    · refine rowsInjective_append A.inj B.inj ?_
      intro ρ hρ σ hσ _
      exact ⟨ne_of_ids le_rfl (A.rows_ids ρ hρ).1 (B.rows_ids σ hσ).1,
        ne_of_ids le_rfl (A.rows_ids ρ hρ).2 (B.rows_ids σ hσ).2⟩
    · intro e
      change GVal.pair ol.start orr.start = GVal.pair ol.finish orr.finish at e
      have e' := GVal.pair.inj e
      by_cases hl : l = .nil
      · have hr : r ≠ .nil := by rintro rfl; subst hl; simp [isNil] at hn
        exact B.move hr e'.2
      · exact A.move hl e'.1
  | true =>
    by_cases hl : l.isNil = true
    · have hr : r ≠ .nil := by
        rintro rfl
        rw [hl] at hn
        simp [isNil] at hn
      have e : realHead true l r x L c =
          ⟨.inr (real r (parts x).2 (L + 1) c).start, .inr (real r (parts x).2 (L + 1) c).finish,
            (real r (parts x).2 (L + 1) c).rows, (real r (parts x).2 (L + 1) c).next⟩ := by
        simp [realHead, hl]
      rw [e]
      have B := Ir (parts x).2 c
      exact ⟨B.le, B.start_ids, B.start_bal, B.finish_ids, B.finish_bal, B.rows_ids, B.rows_deep,
        B.inj, fun e => B.move hr (GVal.inr.inj e)⟩
    · have hl' : l ≠ .nil := fun h => hl (isNil_eq_true.mpr h)
      have e : realHead true l r x L c =
          ⟨.inl (real l (parts x).1 (L + 1) c).start, .inl (real l (parts x).1 (L + 1) c).finish,
            (real l (parts x).1 (L + 1) c).rows, (real l (parts x).1 (L + 1) c).next⟩ := by
        simp [realHead, hl]
      rw [e]
      have A := Il (parts x).1 c
      exact ⟨A.le, A.start_ids, A.start_bal, A.finish_ids, A.finish_bal, A.rows_ids, A.rows_deep,
        A.inj, fun e => A.move hl' (GVal.inl.inj e)⟩

/-- The untyped invariant holds for every reduced word, from a fresh start and from a given
start value. -/
theorem inv_main : ∀ n : NF,
    (∀ x L c, n.Reduced → RealInv n L c (real n x L c)) ∧
    (∀ pre L c, n.Reduced → IdsIn 0 c pre → Bal L pre → FromInv n pre L c (realFrom n pre L c))
  | .nil => by
    refine ⟨fun x L c _ => ?_, fun pre L c _ _ hb => fromInv_trivial hb (by intros; simp)⟩
    obtain ⟨f1, f2, f3, _⟩ := fresh_spec x L c
    exact ⟨f1, f2, f3, f2, f3, by simp [real], by simp [real], by intro ρ h; simp [real] at h,
      by simp [real], fun h => absurd rfl h⟩
  | .atom k s u => by
    have IH := inv_main u
    have hF : ∀ pre L c, (NF.atom k s u).Reduced → IdsIn 0 c pre → Bal L pre →
        FromInv (.atom k s u) pre L c (realFrom (.atom k s u) pre L c) :=
      fun pre L c hr hp hb => fromInv_atom hr.2 hp hb (IH.1 _ L c hr.1)
    refine ⟨fun x L c hr => ?_, hF⟩
    rw [real_atom]
    obtain ⟨f1, f2, f3, _⟩ := fresh_spec (side s k.src k.tgt) L c
    have F := hF _ L _ hr (f2.mono (Nat.zero_le _) le_rfl) f3
    have le := F.le
    have st := F.start
    have old : ∀ {w}, (w = (fresh (side s k.src k.tgt) L c).1 ∨
        IdsIn (fresh (side s k.src k.tgt) L c).2
          (realFrom (.atom k s u) (fresh (side s k.src k.tgt) L c).1 L
            (fresh (side s k.src k.tgt) L c).2).next w) →
        IdsIn c (realFrom (.atom k s u) (fresh (side s k.src k.tgt) L c).1 L
            (fresh (side s k.src k.tgt) L c).2).next w := by
      rintro w (rfl | h)
      · exact f2.mono le_rfl le
      · exact h.mono f1 le_rfl
    refine ⟨Nat.le_trans f1 le, ?_, ?_, old F.finish, F.finish_bal, ?_, F.rows_deep, F.inj,
      ?_, ?_⟩
    · rw [st]; exact f2.mono le_rfl le
    · rw [st]; exact f3
    · intro ρ hρ
      exact ⟨old (F.rows_vals ρ hρ).1, old (F.rows_vals ρ hρ).2⟩
    · intro ρ hρ
      rw [st]
      exact F.contact ρ hρ
    · intro _
      rw [st]
      exact F.move ⟨k, s, u, rfl⟩
  | .lift b l r u => by
    have IHl := inv_main l
    have IHr := inv_main r
    have IHu := inv_main u
    refine ⟨fun x L c hr => ?_, fun pre L c _ _ hb => fromInv_trivial hb (by intros; simp)⟩
    obtain ⟨hl, hrr, hn, hu, _⟩ := hr
    have H := headInv (b := b) (x := x) (L := L) (c := c) hn
      (fun x c => IHl.1 x (L + 1) c hl) (fun x c => IHr.1 x (L + 1) c hrr)
    have F := IHu.2 (realHead b l r x L c).finish L (realHead b l r x L c).next hu
      (H.finish_ids.mono (Nat.zero_le _) le_rfl) H.finish_bal
    rw [real_lift]
    have le := F.le
    have old : ∀ {w}, (w = (realHead b l r x L c).finish ∨
        IdsIn (realHead b l r x L c).next
          (realFrom u (realHead b l r x L c).finish L (realHead b l r x L c).next).next w) →
        IdsIn c (realFrom u (realHead b l r x L c).finish L (realHead b l r x L c).next).next w := by
      rintro w (rfl | h)
      · exact H.finish_ids.mono le_rfl le
      · exact h.mono H.le le_rfl
    have sep : ∀ {v w : GVal}, IdsIn c (realHead b l r x L c).next v →
        Deep (L + 1) v → (w = (realHead b l r x L c).finish ∨
          IdsIn (realHead b l r x L c).next
            (realFrom u (realHead b l r x L c).finish L (realHead b l r x L c).next).next w) →
        v ≠ w := by
      rintro v w hv hd (rfl | hw)
      · exact fun e => ne_of_bal_deep H.finish_bal hd e.symm
      · exact ne_of_ids le_rfl hv hw
    have away : ∀ {w : GVal}, (w = (realHead b l r x L c).finish ∨
          IdsIn (realHead b l r x L c).next
            (realFrom u (realHead b l r x L c).finish L (realHead b l r x L c).next).next w) →
        w ≠ (realHead b l r x L c).start := by
      rintro w (rfl | hw)
      · exact fun e => H.move e.symm
      · exact fun e => ne_of_ids le_rfl H.start_ids hw e.symm
    have hdeep : ∀ ρ ∈ (realHead b l r x L c).rows, ρ.src ≠ (realHead b l r x L c).start ∧
        ρ.tgt ≠ (realHead b l r x L c).start := fun ρ hρ =>
      ⟨fun e => ne_of_bal_deep H.start_bal (H.rows_deep ρ hρ).1 e.symm,
        fun e => ne_of_bal_deep H.start_bal (H.rows_deep ρ hρ).2 e.symm⟩
    refine ⟨Nat.le_trans H.le le, H.start_ids.mono le_rfl le, H.start_bal, old F.finish,
      F.finish_bal, ?_, ?_, ?_, ?_, ?_⟩
    · intro ρ hρ
      rcases List.mem_append.mp hρ with hρ | hρ
      · exact ⟨(H.rows_ids ρ hρ).1.mono le_rfl le, (H.rows_ids ρ hρ).2.mono le_rfl le⟩
      · exact ⟨old (F.rows_vals ρ hρ).1, old (F.rows_vals ρ hρ).2⟩
    · intro ρ hρ
      rcases List.mem_append.mp hρ with hρ | hρ
      · exact ⟨(H.rows_deep ρ hρ).1.mono (Nat.le_succ L), (H.rows_deep ρ hρ).2.mono (Nat.le_succ L)⟩
      · exact F.rows_deep ρ hρ
    · refine rowsInjective_append H.inj F.inj ?_
      intro ρ hρ σ hσ _
      exact ⟨sep (H.rows_ids ρ hρ).1 (H.rows_deep ρ hρ).1 (F.rows_vals σ hσ).1,
        sep (H.rows_ids ρ hρ).2 (H.rows_deep ρ hρ).2 (F.rows_vals σ hσ).2⟩
    · intro ρ hρ
      rcases List.mem_append.mp hρ with hρ | hρ
      · exact ⟨fun e => absurd e (hdeep ρ hρ).1, fun e => absurd e (hdeep ρ hρ).2⟩
      · exact ⟨fun e => absurd e (away (F.rows_vals ρ hρ).1),
          fun e => absurd e (away (F.rows_vals ρ hρ).2)⟩
    · intro _
      rcases F.finish with e | e
      · rw [e]; exact H.move
      · exact fun e' => ne_of_ids le_rfl H.start_ids e e'

/-! ## Typing and agreement -/

/-- The realization of a reified word fits its codes. -/
theorem fits_main {n : NF} {x y : Code} {m : Map x y} (h : Reifies n m) :
    n.Segmented →
    (∀ L c, Fits x (real n x L c).start ∧ Fits y (real n x L c).finish ∧
      Generic.RowsFit (real n x L c).rows) ∧
    (∀ pre L c, n.startsAnyLift = false → Fits x pre →
      Fits y (realFrom n pre L c).finish ∧ Generic.RowsFit (realFrom n pre L c).rows) := by
  induction h with
  | nil x =>
    intro _
    refine ⟨fun L c => ?_, fun pre L c _ hp => ⟨hp, by intro ρ h; simp [realFrom] at h⟩⟩
    have f := (fresh_spec x L c).2.2.2
    exact ⟨f, f, by intro ρ h; simp [real] at h⟩
  | @pos k u y m' _ ih =>
    intro hs
    have hF : ∀ pre L c, Fits k.src pre →
        Fits y (realFrom (.atom k true u) pre L c).finish ∧
          Generic.RowsFit (realFrom (.atom k true u) pre L c).rows := by
      intro pre L c hp
      obtain ⟨a1, a2, a3⟩ := (ih hs).1 L c
      refine ⟨a2, ?_⟩
      intro ρ hρ
      rcases List.mem_cons.mp hρ with rfl | hρ
      · exact ⟨hp, a1⟩
      · exact a3 ρ hρ
    refine ⟨fun L c => ?_, fun pre L c _ hp => hF pre L c hp⟩
    rw [real_atom]
    have f := (fresh_spec k.src L c).2.2.2
    exact ⟨f, hF _ L _ f⟩
  | @neg k u y m' _ ih =>
    intro hs
    have hF : ∀ pre L c, Fits k.tgt pre →
        Fits y (realFrom (.atom k false u) pre L c).finish ∧
          Generic.RowsFit (realFrom (.atom k false u) pre L c).rows := by
      intro pre L c hp
      obtain ⟨a1, a2, a3⟩ := (ih hs).1 L c
      refine ⟨a2, ?_⟩
      intro ρ hρ
      rcases List.mem_cons.mp hρ with rfl | hρ
      · exact ⟨a1, hp⟩
      · exact a3 ρ hρ
    refine ⟨fun L c => ?_, fun pre L c _ hp => hF pre L c hp⟩
    rw [real_atom]
    have f := (fresh_spec k.tgt L c).2.2.2
    exact ⟨f, hF _ L _ f⟩
  | @pair l r u x1 y1 x2 y2 z a c' m' _ _ _ ihl ihr ihu =>
    intro hs
    obtain ⟨sl, sr, su0, su⟩ := hs
    refine ⟨fun L c => ?_, fun pre L c h0 _ => by simp [startsAnyLift] at h0⟩
    rw [real_lift, realHead_pair]
    obtain ⟨a1, a2, a3⟩ := (ihl sl).1 (L + 1) c
    obtain ⟨b1, b2, b3⟩ := (ihr sr).1 (L + 1) (real l x1 (L + 1) c).next
    obtain ⟨g1, g2⟩ := (ihu su).2 (.pair (real l x1 (L + 1) c).finish
      (real r x2 (L + 1) (real l x1 (L + 1) c).next).finish) L _ su0 (Fits.pair a2 b2)
    refine ⟨Fits.pair a1 b1, g1, ?_⟩
    intro ρ hρ
    rcases List.mem_append.mp hρ with hρ | hρ
    · rcases List.mem_append.mp hρ with hρ | hρ
      · exact a3 ρ hρ
      · exact b3 ρ hρ
    · exact g2 ρ hρ
  | @either l r u x1 y1 x2 y2 z a c' m' _ _ _ ihl ihr ihu =>
    intro hs
    obtain ⟨sl, sr, su0, su⟩ := hs
    refine ⟨fun L c => ?_, fun pre L c h0 _ => by simp [startsAnyLift] at h0⟩
    rw [real_lift]
    by_cases hl : l.isNil = true
    · rw [realHead_inr r _ L c hl]
      obtain ⟨b1, b2, b3⟩ := (ihr sr).1 (L + 1) c
      obtain ⟨g1, g2⟩ := (ihu su).2 (.inr (real r x2 (L + 1) c).finish) L _ su0
        (Fits.inr (a := y1) b2)
      refine ⟨Fits.inr b1, g1, ?_⟩
      intro ρ hρ
      rcases List.mem_append.mp hρ with hρ | hρ
      · exact b3 ρ hρ
      · exact g2 ρ hρ
    · rw [realHead_inl r _ L c hl]
      obtain ⟨a1, a2, a3⟩ := (ihl sl).1 (L + 1) c
      obtain ⟨g1, g2⟩ := (ihu su).2 (.inl (real l x1 (L + 1) c).finish) L _ su0
        (Fits.inl (b := y2) a2)
      refine ⟨Fits.inl a1, g1, ?_⟩
      intro ρ hρ
      rcases List.mem_append.mp hρ with hρ | hρ
      · exact a3 ρ hρ
      · exact g2 ρ hρ

/-- An atom family agrees with every row of a list. -/
def Agrees (atom : (k : AtomKey) → Val Labels k.src ≃ Val Labels k.tgt) (R : List Row) : Prop :=
  ∀ ρ ∈ R, atom ρ.key (toVal ρ.key.src ρ.src) = toVal ρ.key.tgt ρ.tgt

/-- A model over labels that agrees with the rows of a realization carries its start to its
finish. -/
theorem agree_main {n : NF} {x y : Code} {m : Map x y} (h : Reifies n m)
    (atom : (k : AtomKey) → Val Labels k.src ≃ Val Labels k.tgt) :
    n.Segmented →
    (∀ L c, Agrees atom (real n x L c).rows →
      (Model.mk Labels atom).eval m (toVal x (real n x L c).start) =
        toVal y (real n x L c).finish) ∧
    (∀ pre L c, n.startsAnyLift = false → Agrees atom (realFrom n pre L c).rows →
      (Model.mk Labels atom).eval m (toVal x pre) = toVal y (realFrom n pre L c).finish) := by
  induction h with
  | nil x =>
    intro _
    exact ⟨fun L c _ => rfl, fun pre L c _ _ => rfl⟩
  | @pos k u y m' _ ih =>
    intro hs
    have hF : ∀ pre L c, Agrees atom (realFrom (.atom k true u) pre L c).rows →
        (Model.mk Labels atom).eval (.comp (.atom k) m') (toVal k.src pre) =
          toVal y (realFrom (.atom k true u) pre L c).finish := by
      intro pre L c hag
      have head := hag _ (List.mem_cons_self ..)
      change atom k (toVal k.src pre) = toVal k.tgt (real u k.tgt L c).start at head
      show (Model.mk Labels atom).eval m' (atom k (toVal k.src pre)) = _
      rw [head]
      exact (ih hs).1 L c (fun ρ hρ => hag ρ (List.mem_cons_of_mem _ hρ))
    refine ⟨fun L c hag => ?_, fun pre L c _ hag => hF pre L c hag⟩
    rw [real_atom] at hag ⊢
    exact hF _ L _ hag
  | @neg k u y m' _ ih =>
    intro hs
    have hF : ∀ pre L c, Agrees atom (realFrom (.atom k false u) pre L c).rows →
        (Model.mk Labels atom).eval (.comp (.inv (.atom k)) m') (toVal k.tgt pre) =
          toVal y (realFrom (.atom k false u) pre L c).finish := by
      intro pre L c hag
      have head := hag _ (List.mem_cons_self ..)
      change atom k (toVal k.src (real u k.src L c).start) = toVal k.tgt pre at head
      show (Model.mk Labels atom).eval m' ((atom k).symm (toVal k.tgt pre)) = _
      rw [← head, Equiv.symm_apply_apply]
      exact (ih hs).1 L c (fun ρ hρ => hag ρ (List.mem_cons_of_mem _ hρ))
    refine ⟨fun L c hag => ?_, fun pre L c _ hag => hF pre L c hag⟩
    rw [real_atom] at hag ⊢
    exact hF _ L _ hag
  | @pair l r u x1 y1 x2 y2 z a c' m' _ _ _ ihl ihr ihu =>
    intro hs
    obtain ⟨sl, sr, su0, su⟩ := hs
    refine ⟨fun L c hag => ?_, fun pre L c h0 _ => by simp [startsAnyLift] at h0⟩
    rw [real_lift, realHead_pair] at hag ⊢
    dsimp only [parts] at hag ⊢
    have hl := (ihl sl).1 (L + 1) c (fun ρ hρ => hag ρ
      (List.mem_append_left _ (List.mem_append_left _ hρ)))
    have hr := (ihr sr).1 (L + 1) (real l x1 (L + 1) c).next (fun ρ hρ => hag ρ
      (List.mem_append_left _ (List.mem_append_right _ hρ)))
    show (Model.mk Labels atom).eval m' ((Model.mk Labels atom).eval a _,
      (Model.mk Labels atom).eval c' _) = _
    rw [hl, hr]
    exact (ihu su).2 _ L _ su0 (fun ρ hρ => hag ρ (List.mem_append_right _ hρ))
  | @either l r u x1 y1 x2 y2 z a c' m' _ _ _ ihl ihr ihu =>
    intro hs
    obtain ⟨sl, sr, su0, su⟩ := hs
    refine ⟨fun L c hag => ?_, fun pre L c h0 _ => by simp [startsAnyLift] at h0⟩
    rw [real_lift] at hag ⊢
    by_cases hl : l.isNil = true
    · rw [realHead_inr r _ L c hl] at hag ⊢
      dsimp only [parts] at hag ⊢
      have hr := (ihr sr).1 (L + 1) c (fun ρ hρ => hag ρ (List.mem_append_left _ hρ))
      show (Model.mk Labels atom).eval m' (Sum.inr ((Model.mk Labels atom).eval c' _)) = _
      rw [hr]
      exact (ihu su).2 _ L _ su0 (fun ρ hρ => hag ρ (List.mem_append_right _ hρ))
    · rw [realHead_inl r _ L c hl] at hag ⊢
      dsimp only [parts] at hag ⊢
      have hl' := (ihl sl).1 (L + 1) c (fun ρ hρ => hag ρ (List.mem_append_left _ hρ))
      show (Model.mk Labels atom).eval m' (Sum.inl ((Model.mk Labels atom).eval a _)) = _
      rw [hl']
      exact (ihu su).2 _ L _ su0 (fun ρ hρ => hag ρ (List.mem_append_right _ hρ))

/-! ## Typed completeness -/

/-- The realization theorem: a typed model moves every reification of a reduced nonempty
loop word. The model completes the rows of `real n x 0 0`. -/
theorem realization : Realization := by
  refine ⟨fun {x} n m hm hn hne => ?_⟩
  have hs := reifies_segmented hm hn
  have I := (inv_main n).1 x 0 0 hn
  obtain ⟨fs, ff, fit⟩ := (fits_main hm hs).1 0 0
  refine ⟨Model.ofRows (real n x 0 0).rows fit I.inj, toVal x (real n x 0 0).start, ?_⟩
  have hag : Agrees (Model.ofRows (real n x 0 0).rows fit I.inj).atom (real n x 0 0).rows :=
    fun ρ hρ => Model.ofRows_atom fit I.inj hρ
  have he := (agree_main hm _ hs).1 0 0 hag
  intro e
  exact I.move hne (toVal_inj ff fs (he.symm.trans e)).symm

/-- Typed completeness: a structural nonidentity is moved by some typed model. -/
theorem typed_complete {x : Code} (w : Map x x) (h : ¬ StrEq w (.id x)) :
    ∃ (M : Model) (p : Val M.carrier x), M.eval w p ≠ p :=
  typed_complete_of realization w h

/-- A loop is a structural nonidentity if and only if some tag transcript finishes within
`T(w)` atom calls and moves the generic start. -/
theorem not_strEq_iff {x : Code} (w : Map x x) :
    ¬ StrEq w (.id x) ↔
      ∃ tags o, Generic.run w tags w.visits = .ok o ∧ o.start ≠ o.finish :=
  not_strEq_iff_of realization w

/-- The two decision procedures agree: a loop is a structural identity if and only if no
complete transcript is accepted. -/
theorem strEq_iff_none_accepted {x : Code} (w : Map x x) (fuel : Nat)
    (enough : sums x + w.visits * Generic.tagBound w < fuel) :
    StrEq w (.id x) ↔
      ∀ t ∈ Generic.complete w w.visits fuel [], Generic.accepts w t w.visits = false := by
  constructor
  · intro h t _
    cases hb : Generic.accepts w t w.visits with
    | false => rfl
    | true => exact absurd h (accepts_sound hb)
  · intro H
    by_contra hne
    obtain ⟨tags, o, hrun, hmv⟩ := (not_strEq_iff w).1 hne
    have ht := (mem_complete_iff w w.visits fuel enough tags).2 ⟨o, hrun⟩
    have := H tags ht
    unfold Generic.accepts Generic.validate at this
    rw [hrun] at this
    simp [hmv] at this

/-- The normal form decides through the tag witness: the Boolean forms agree. -/
theorem decide_strEq_eq {x : Code} (w : Map x x) (fuel : Nat)
    (enough : sums x + w.visits * Generic.tagBound w < fuel) :
    decide (StrEq w (.id x)) =
      (Generic.complete w w.visits fuel []).all (fun t => !Generic.accepts w t w.visits) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, strEq_iff_none_accepted w fuel enough]
  simp

/-- The constructed witness of a loop: the realization of its normal form. -/
def witness {x y : Code} (w : Map x y) : Out := real (normalize w) x 0 0

/-- The completed table of the witness moves the start of the original word. -/
theorem witness_moves {x : Code} (w : Map x x) (h : ¬ StrEq w (.id x)) :
    ∃ (fit : Generic.RowsFit (witness w).rows) (inj : Generic.RowsInjective (witness w).rows),
      (Model.ofRows (witness w).rows fit inj).eval w (toVal x (witness w).start) ≠
        toVal x (witness w).start := by
  obtain ⟨m, hm, e⟩ := strEq_normalize w
  have hn := normalize_reduced w
  have hne : normalize w ≠ .nil := fun h0 => h ((normalize_eq_nil_iff w).1 h0)
  have hs := reifies_segmented hm hn
  have I := (inv_main (normalize w)).1 x 0 0 hn
  obtain ⟨fs, ff, fit⟩ := (fits_main hm hs).1 0 0
  refine ⟨fit, I.inj, ?_⟩
  have hag : Agrees (Model.ofRows (witness w).rows fit I.inj).atom (witness w).rows :=
    fun ρ hρ => Model.ofRows_atom fit I.inj hρ
  have he := (agree_main hm _ hs).1 0 0 hag
  rw [(Model.ofRows (witness w).rows fit I.inj).respects e]
  intro e'
  exact I.move hne (toVal_inj ff fs (he.symm.trans e')).symm

end Minerva.Affect.DependentCode.TypedCompleteness

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.level' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.level

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.ident' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.ident

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.IdsIn' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.IdsIn

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.Bal' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.Bal

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.Deep' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.Deep

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.IdsIn.mono' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.IdsIn.mono

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.ids_disjoint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.ids_disjoint

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.ne_of_ids' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.ne_of_ids

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.bal_unique' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.bal_unique

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.ne_of_bal_deep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.ne_of_bal_deep

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.fresh' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.fresh

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.fresh_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.fresh_spec

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.Out' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.Out

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.parts' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.parts

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.real' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.real

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.realHead' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.realHead

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.realFrom' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.realFrom

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.real_nil' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.real_nil

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.real_atom' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.real_atom

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.real_lift' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.real_lift

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.realHead_pair' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.realHead_pair

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.realHead_inr' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.realHead_inr

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.realHead_inl' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.realHead_inl

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.Apart' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.Apart

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.rowsInjective_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.rowsInjective_append

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.rowsInjective_single' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.rowsInjective_single

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.instDecidableRowsInjective' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.instDecidableRowsInjective

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.RealInv' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.RealInv

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.FromInv' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.FromInv

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.HeadInv' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.HeadInv

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.deep_of_bal' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.deep_of_bal

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.Deep.mono' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.Deep.mono

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.fromInv_trivial' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.fromInv_trivial

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.fromInv_atom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.fromInv_atom

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.headInv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.headInv

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.inv_main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.inv_main

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.fits_main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.fits_main

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.Agrees' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.Agrees

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.agree_main' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.agree_main

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.realization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.realization

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.typed_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.typed_complete

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.not_strEq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.not_strEq_iff

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.strEq_iff_none_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.strEq_iff_none_accepted

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.decide_strEq_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.decide_strEq_eq

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.witness' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.witness

/-- info: 'Minerva.Affect.DependentCode.TypedCompleteness.witness_moves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.TypedCompleteness.witness_moves
