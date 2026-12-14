import MinervaOrder.CanonicalWords
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Extension.Linear

/-!
# Precedence certificates for exact observation fibers

Precedence is diagnostic data over fixed event identities. The observation
function and legal-order predicate remain separate from the certificate.
-/

namespace MinervaOrder.HistoryFibers

variable {E K Value : Type*} [DecidableEq E]

def Respects (r : E → E → Prop) (word : List E) : Prop :=
  ∀ a b, r a b → word.idxOf a ≤ word.idxOf b

instance [Fintype E] (r : E → E → Prop) [DecidableRel r] (word : List E) :
    Decidable (Respects r word) := inferInstanceAs (Decidable (∀ a b, r a b → word.idxOf a ≤ word.idxOf b))

def CommonOrder (words : Set (List E)) (a b : E) : Prop :=
  ∀ word ∈ words, word.idxOf a ≤ word.idxOf b

theorem respects_common (words : Set (List E)) {word : List E} (hw : word ∈ words) :
    Respects (CommonOrder words) word := fun _ _ h => h word hw

/-- A negative witness needs selected equal words, not a complete fiber. -/
theorem no_order_fiber (legal : List E → Prop) (observe : List E → Value)
    (value : Value) (left right extra : List E)
    (hl : legal left) (hr : legal right) (he : legal extra)
    (hlv : observe left = value) (hrv : observe right = value)
    (hev : observe extra ≠ value)
    (shared : ∀ a b, left.idxOf a ≤ left.idxOf b → right.idxOf a ≤ right.idxOf b →
      extra.idxOf a ≤ extra.idxOf b) :
    ¬∃ r, ∀ word, legal word → (observe word = value ↔ Respects r word) := by
  rintro ⟨r, exactFiber⟩
  have leftOrder := (exactFiber left hl).mp hlv
  have rightOrder := (exactFiber right hr).mp hrv
  exact hev ((exactFiber extra he).mpr fun a b hab =>
    shared a b (leftOrder a b hab) (rightOrder a b hab))

def first (word : List E) (family : Finset E) : Option E :=
  word.find? fun e => e ∈ family

theorem first_eq_some_iff (word : List E) (family : Finset E) (a : E) :
    first word family = some a ↔
      a ∈ family ∧ a ∈ word ∧ ∀ b ∈ family, word.idxOf a ≤ word.idxOf b := by
  induction word with
  | nil => simp [first]
  | cons c rest ih =>
    by_cases hc : c ∈ family
    · constructor
      · intro h
        have ha : c = a := by simpa [first, hc] using h
        subst a
        simp
        exact hc
      · rintro ⟨ha, _, hmin⟩
        have hca : c = a := by
          by_contra hca
          have h := hmin c hc
          simp [List.idxOf_cons_ne, hca] at h
        subst a
        simp [first, hc]
    · have hfirst : first (c :: rest) family = first rest family := by simp [first, hc]
      rw [hfirst, ih]
      constructor
      · rintro ⟨ha, hw, hmin⟩
        have hca : c ≠ a := fun h => hc (h ▸ ha)
        refine ⟨ha, List.mem_cons_of_mem c hw, ?_⟩
        intro b hb
        have hcb : c ≠ b := fun h => hc (h ▸ hb)
        simpa [List.idxOf_cons_ne, hca, hcb] using hmin b hb
      · rintro ⟨ha, hw, hmin⟩
        have hca : c ≠ a := fun h => hc (h ▸ ha)
        refine ⟨ha, List.mem_of_ne_of_mem (Ne.symm hca) hw, ?_⟩
        intro b hb
        have hcb : c ≠ b := fun h => hc (h ▸ hb)
        simpa [List.idxOf_cons_ne, hca, hcb] using hmin b hb

def HeadRecord (families : K → Finset E) (word : List E) : K → Option E :=
  fun k => first word (families k)

def HeadArcs (families : K → Finset E) (heads : K → E) (a b : E) : Prop :=
  ∃ k, heads k = a ∧ b ∈ families k

theorem head_fiber_iff (families : K → Finset E) (heads : K → E)
    (selected : ∀ k, heads k ∈ families k) (word : List E)
    (support : ∀ k, heads k ∈ word) :
    HeadRecord families word = (fun k => some (heads k)) ↔
      Respects (HeadArcs families heads) word := by
  constructor
  · intro h a b hab
    obtain ⟨k, rfl, hb⟩ := hab
    exact ((first_eq_some_iff word (families k) (heads k)).mp (congrFun h k)).2.2 b hb
  · intro h
    funext k
    exact (first_eq_some_iff word (families k) (heads k)).mpr
      ⟨selected k, support k, fun b hb => h _ _ ⟨k, rfl, hb⟩⟩

theorem respects_closure_iff (r : E → E → Prop) (word : List E) :
    Respects (Relation.ReflTransGen r) word ↔ Respects r word := by
  constructor
  · exact fun h a b hab => h a b (.single hab)
  · intro h a b hab
    induction hab with
    | refl => exact le_rfl
    | tail _ hbc ih => exact ih.trans (h _ _ hbc)

section LinearExtensions

variable [Fintype E] (r : E → E → Prop) [DecidableRel r]

omit [DecidableRel r] in
private theorem prefix_ideal {whole pre rest : List E}
    (split : whole = pre ++ rest) (order : Respects r whole) :
    FloorFamily.IsIdeal r Finset.univ pre.toFinset := by
  refine ⟨Finset.subset_univ _, ?_⟩
  intro b hb a _ hab
  have hb' : b ∈ pre := List.mem_toFinset.mp hb
  have hbound : whole.idxOf b < pre.length := by
    rw [split, List.idxOf_append_of_mem hb']
    exact List.idxOf_lt_length_iff.mpr hb'
  have hle := order a b hab
  by_contra ha
  have ha' : a ∉ pre := by simpa using ha
  rw [split, List.idxOf_append_of_notMem ha'] at hle
  rw [split] at hbound
  omega

private theorem basic_suffix {whole : List E} (unique : whole.Nodup)
    (order : Respects r whole) (pre rest : List E) (split : whole = pre ++ rest) :
    FiberConnectivity.BasicFrom (CanonicalWords.linext r Finset.univ) pre.toFinset rest := by
  induction rest generalizing pre with
  | nil => trivial
  | cons b rest ih =>
    have fresh : b ∉ pre.toFinset := by
      intro hb
      have hn := List.nodup_append.mp (split ▸ unique)
      exact hn.2.2 b (List.mem_toFinset.mp hb) b List.mem_cons_self rfl
    have nextSplit : whole = (pre ++ [b]) ++ rest := by simpa using split
    refine ⟨fresh, ?_, ?_⟩
    · change FloorFamily.IsIdeal r Finset.univ (insert b pre.toFinset)
      simpa using prefix_ideal r nextSplit order
    · simpa using ih (pre ++ [b]) nextSplit

theorem basic_iff_respects (word : List E) (support : ∀ e, e ∈ word) :
    FiberConnectivity.Basic (CanonicalWords.linext r Finset.univ) word ↔
      word.Nodup ∧ Respects r word := by
  constructor
  · intro h
    refine ⟨h.nodup, ?_⟩
    intro a b hab
    by_contra hle
    exact CanonicalWords.not_rel_of_idxOf_lt h (support a) (support b)
      (Finset.mem_univ a) (lt_of_not_ge hle) hab
  · rintro ⟨unique, order⟩
    exact basic_suffix r unique order [] word rfl

end LinearExtensions

instance [Fintype K] (families : K → Finset E) (heads : K → E) :
    DecidableRel (HeadArcs families heads) := fun _ _ => inferInstanceAs (Decidable (∃ _, _))

theorem head_fiber_connected [Fintype E] [Fintype K]
    (families : K → Finset E) (heads : K → E) (selected : ∀ k, heads k ∈ families k)
    (left right : List E) (leftUnique : left.Nodup) (rightUnique : right.Nodup)
    (leftSupport : ∀ e, e ∈ left) (rightSupport : ∀ e, e ∈ right)
    (leftRecord : HeadRecord families left = fun k => some (heads k))
    (rightRecord : HeadRecord families right = fun k => some (heads k)) :
    ∃ n, FiberConnectivity.Path
      (CanonicalWords.linext (HeadArcs families heads) Finset.univ) n left right ∧
      n ≤ left.length.choose 2 := by
  have leftOrder := (head_fiber_iff families heads selected left
    (fun k => leftSupport (heads k))).mp leftRecord
  have rightOrder := (head_fiber_iff families heads selected right
    (fun k => rightSupport (heads k))).mp rightRecord
  apply FiberConnectivity.connected _ right left
  · exact (basic_iff_respects _ left leftSupport).mpr ⟨leftUnique, leftOrder⟩
  · exact (basic_iff_respects _ right rightSupport).mpr ⟨rightUnique, rightOrder⟩
  · ext e
    simp [leftSupport, rightSupport]

theorem head_record_of_path [Fintype E] [Fintype K]
    (families : K → Finset E) (heads : K → E) (selected : ∀ k, heads k ∈ families k)
    {left right : List E} {n : ℕ} (support : ∀ e, e ∈ left)
    (initial : FiberConnectivity.Basic
      (CanonicalWords.linext (HeadArcs families heads) Finset.univ) left)
    (path : FiberConnectivity.Path
      (CanonicalWords.linext (HeadArcs families heads) Finset.univ) n left right) :
    HeadRecord families right = fun k => some (heads k) := by
  have rightSupport (e : E) : e ∈ right := path.perm.mem_iff.mp (support e)
  exact (head_fiber_iff families heads selected right (fun k => rightSupport (heads k))).mpr
    ((basic_iff_respects _ right rightSupport).mp (path.basic_right initial)).2

/-- Multiplicity is retained, while the assignment to families is forgotten. -/
def aggregate [Fintype K] (heads : K → E) : Multiset E :=
  Finset.univ.val.map heads

theorem aggregate_injective_on_realizable [Fintype K]
    (families : K → Finset E) (heads other : K → E) (word : List E)
    (realizes : HeadRecord families word = fun k => some (heads k))
    (otherSelected : ∀ k, other k ∈ families k)
    (same : aggregate heads = aggregate other) : heads = other := by
  have minimal (k : K) := (first_eq_some_iff word (families k) (heads k)).mp (congrFun realizes k)
  have hsum : (∑ k, word.idxOf (heads k)) = ∑ k, word.idxOf (other k) := by
    have h := congrArg (fun m : Multiset E => (m.map word.idxOf).sum) same
    simpa only [aggregate, Multiset.map_map, Function.comp_def, Finset.sum_map_val] using h
  have equalRanks := (Finset.sum_eq_sum_iff_of_le
    (fun k (_ : k ∈ (Finset.univ : Finset K)) => (minimal k).2.2 _ (otherSelected k))).mp hsum
  funext k
  have hk := equalRanks k (Finset.mem_univ k)
  have hh := List.idxOf_lt_length_iff.mpr (minimal k).2.1
  have ho : other k ∈ word := List.idxOf_lt_length_iff.mp (hk ▸ hh)
  by_contra hne
  exact CanonicalWords.idxOf_ne_of_ne (minimal k).2.1 ho hne hk

theorem closure_antisymmetric (r : E → E → Prop) (word : List E)
    (support : ∀ e, e ∈ word) (order : Respects r word) :
    ∀ a b, Relation.ReflTransGen r a b → Relation.ReflTransGen r b a → a = b := by
  have closed := (respects_closure_iff r word).mpr order
  intro a b hab hba
  have ranks := le_antisymm (closed a b hab) (closed b a hba)
  by_contra hne
  exact CanonicalWords.idxOf_ne_of_ne (support a) (support b) hne ranks

theorem exists_order_of_antisymmetric_closure [Fintype E] (r : E → E → Prop)
    (antisymmetric : ∀ a b, Relation.ReflTransGen r a b → Relation.ReflTransGen r b a → a = b) :
    ∃ word : List E, word.Nodup ∧ (∀ e, e ∈ word) ∧ Respects r word := by
  classical
  letI : IsPartialOrder E (Relation.ReflTransGen r) :=
    { refl := fun _ => .refl
      trans := fun _ _ _ => Relation.ReflTransGen.trans
      antisymm := antisymmetric }
  obtain ⟨s, hs, embedding⟩ := extend_partialOrder (Relation.ReflTransGen r)
  letI := hs
  let word := (Finset.univ : Finset E).sort s
  have support (e : E) : e ∈ word := by simp [word]
  refine ⟨word, Finset.sort_nodup _ _, support, ?_⟩
  intro a b hab
  have sab : s a b := embedding a b (.single hab)
  by_contra hle
  have hlt := lt_of_not_ge hle
  have sorted : word.Pairwise s := Finset.pairwise_sort _ _
  have sba := List.pairwise_iff_getElem.mp sorted (word.idxOf b) (word.idxOf a)
    (List.idxOf_lt_length_iff.mpr (support b))
    (List.idxOf_lt_length_iff.mpr (support a)) hlt
  have sba' : s b a := by simpa using sba
  have eq : a = b := antisymm sab sba'
  simp [eq] at hlt

theorem exists_order_reversing [Fintype E] (r : E → E → Prop)
    (antisymmetric : ∀ a b, Relation.ReflTransGen r a b → Relation.ReflTransGen r b a → a = b)
    {a b : E} (missing : ¬Relation.ReflTransGen r a b) :
    ∃ word : List E, word.Nodup ∧ (∀ e, e ∈ word) ∧ Respects r word ∧
      word.idxOf b < word.idxOf a := by
  let s (x y : E) := Relation.ReflTransGen r x y ∨
    Relation.ReflTransGen r x b ∧ Relation.ReflTransGen r a y
  have transitive : ∀ x y z, s x y → s y z → s x z := by
    intro x y z xy yz
    rcases xy with xy | ⟨xb, ay⟩ <;> rcases yz with yz | ⟨yb, az⟩
    · exact Or.inl (xy.trans yz)
    · exact Or.inr ⟨xy.trans yb, az⟩
    · exact Or.inr ⟨xb, ay.trans yz⟩
    · exact Or.inr ⟨xb, az⟩
  have closed {x y : E} (path : Relation.ReflTransGen s x y) : s x y := by
    induction path with
    | refl => exact Or.inl .refl
    | tail _ step ih => exact transitive _ _ _ ih step
  have separated : ∀ x y, Relation.ReflTransGen s x y → Relation.ReflTransGen s y x → x = y := by
    intro x y xy yx
    rcases closed xy with xy | ⟨xb, ay⟩ <;> rcases closed yx with yx | ⟨yb, ax⟩
    · exact antisymmetric x y xy yx
    · exact (missing (ax.trans (xy.trans yb))).elim
    · exact (missing (ay.trans (yx.trans xb))).elim
    · exact (missing (ay.trans yb)).elim
  obtain ⟨word, unique, support, order⟩ := exists_order_of_antisymmetric_closure s separated
  have before : word.idxOf b ≤ word.idxOf a := order b a (Or.inr ⟨.refl, .refl⟩)
  have distinct : b ≠ a := fun equal => missing (equal ▸ Relation.ReflTransGen.refl)
  exact ⟨word, unique, support, fun x y xy => order x y (Or.inl (.single xy)),
    lt_of_le_of_ne before (CanonicalWords.idxOf_ne_of_ne (support b) (support a) distinct)⟩

theorem commonOrder_iff_closure [Fintype E] (r : E → E → Prop)
    (antisymmetric : ∀ a b, Relation.ReflTransGen r a b → Relation.ReflTransGen r b a → a = b)
    (a b : E) :
    CommonOrder {word | word.Nodup ∧ (∀ e, e ∈ word) ∧ Respects r word} a b ↔
      Relation.ReflTransGen r a b := by
  constructor
  · intro common
    by_contra missing
    obtain ⟨word, unique, support, order, reversed⟩ := exists_order_reversing r antisymmetric missing
    exact (not_lt_of_ge (common word ⟨unique, support, order⟩)) reversed
  · intro before word member
    exact (respects_closure_iff r word).mpr member.2.2 a b before

/-- Self arcs are harmless; antisymmetry excludes every nontrivial cycle. -/
theorem head_realizable_iff [Fintype E]
    (families : K → Finset E) (heads : K → E) (selected : ∀ k, heads k ∈ families k) :
    (∃ word : List E, word.Nodup ∧ (∀ e, e ∈ word) ∧
      HeadRecord families word = fun k => some (heads k)) ↔
    ∀ a b, Relation.ReflTransGen (HeadArcs families heads) a b →
      Relation.ReflTransGen (HeadArcs families heads) b a → a = b := by
  constructor
  · rintro ⟨word, _, support, record⟩
    exact closure_antisymmetric _ word support
      ((head_fiber_iff families heads selected word (fun k => support (heads k))).mp record)
  · intro acyclic
    obtain ⟨word, unique, support, order⟩ := exists_order_of_antisymmetric_closure _ acyclic
    exact ⟨word, unique, support,
      (head_fiber_iff families heads selected word (fun k => support (heads k))).mpr order⟩

end MinervaOrder.HistoryFibers

/-- info: 'MinervaOrder.HistoryFibers.respects_common' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.HistoryFibers.respects_common

/-- info: 'MinervaOrder.HistoryFibers.no_order_fiber' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.HistoryFibers.no_order_fiber

/-- info: 'MinervaOrder.HistoryFibers.first_eq_some_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryFibers.first_eq_some_iff

/-- info: 'MinervaOrder.HistoryFibers.head_fiber_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryFibers.head_fiber_iff

/-- info: 'MinervaOrder.HistoryFibers.respects_closure_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.HistoryFibers.respects_closure_iff

/-- info: 'MinervaOrder.HistoryFibers.basic_iff_respects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryFibers.basic_iff_respects

/-- info: 'MinervaOrder.HistoryFibers.head_fiber_connected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryFibers.head_fiber_connected

/-- info: 'MinervaOrder.HistoryFibers.head_record_of_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryFibers.head_record_of_path

/-- info: 'MinervaOrder.HistoryFibers.aggregate_injective_on_realizable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryFibers.aggregate_injective_on_realizable

/-- info: 'MinervaOrder.HistoryFibers.closure_antisymmetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryFibers.closure_antisymmetric

/-- info: 'MinervaOrder.HistoryFibers.exists_order_of_antisymmetric_closure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryFibers.exists_order_of_antisymmetric_closure

/-- info: 'MinervaOrder.HistoryFibers.head_realizable_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryFibers.head_realizable_iff

/-- info: 'MinervaOrder.HistoryFibers.exists_order_reversing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryFibers.exists_order_reversing

/-- info: 'MinervaOrder.HistoryFibers.commonOrder_iff_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryFibers.commonOrder_iff_closure
