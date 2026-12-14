/-
The collapse-classification exhibits (S811 intake).

Finite witnesses beside the `QuorumCollapse` theory, each stated as a
kernel theorem on a concrete carrier or roster:

* `M3` and `N5`, the two five-element non-distributive lattices, each
  refuting the median identity; the three-reporter majority family
  opens the full `⊥/⊤` gap on `M3` at the atom profile and the strict
  `a/b` gap on `N5` at the `a/b/c` profile. `M3` is modular, so the
  exhibit bars any extension of the distributive theorem to modular
  carriers.
* Two-reporter unanimity: Q2 holds, self-duality fails, and the
  envelope is open on every carrier with a strict pair; feasibility
  does not price forcedness.
* The six-reporter clutter `c6`: a self-dual family beyond weighted
  representation, one reporter below the Fano roster. Self-duality
  and non-dictatorship are decided; non-weightedness carries a
  two-trade certificate through
  `no_weighted_representation_of_trade`. No minimality claim is
  proved or cited here.
* The Fano coterie: seven reporters, seven lines, self-dual, and also
  certified non-weighted by a two-trade, simpler than the classical
  incidence-count argument.
* A join-only `SupHom` with strict witnesses for both lax laws: it
  maps a collapsed profile onto the open `M3` gap (collapse and the
  upper term break) and raises the lower term strictly on a second
  profile, so the lax morphism laws of `QuorumCollapse` cannot be
  strengthened to preservation; the meet-only mirror follows by order
  duality and is not restated.

Membership, self-duality, dictatorship, and gap facts are `decide`
theorems: exhaustive at these sizes, kernel-checked, and stronger
than a test. Non-weightedness is derived, not decided: the two-trade
lemma consumes decided premises and closes by linear arithmetic. The
master classification is exercised once as an engine: `c6` cannot
collapse on `M3` because `M3` refutes the median identity and `c6` is
no dictatorship.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import MinervaOrder.QuorumCollapse

namespace MinervaOrder

open Finset

/-! ## The two five-element non-distributive carriers -/

/-- The diamond `M3`: bottom, three atoms, top. Modular and not
distributive. -/
inductive M3 : Type
  | bot | a | b | c | top
deriving DecidableEq, Fintype

namespace M3

private def leB : M3 → M3 → Bool
  | bot, _ => true
  | _, top => true
  | a, a => true
  | b, b => true
  | c, c => true
  | _, _ => false

instance : LE M3 := ⟨fun x y => leB x y = true⟩

instance : DecidableLE M3 := fun x y =>
  inferInstanceAs (Decidable (leB x y = true))

private def supF : M3 → M3 → M3
  | bot, y => y
  | x, bot => x
  | top, _ => top
  | _, top => top
  | a, a => a
  | b, b => b
  | c, c => c
  | _, _ => top

private def infF : M3 → M3 → M3
  | top, y => y
  | x, top => x
  | bot, _ => bot
  | _, bot => bot
  | a, a => a
  | b, b => b
  | c, c => c
  | _, _ => bot

instance : Lattice M3 where
  sup := supF
  inf := infF
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide
  le_sup_left := by decide
  le_sup_right := by decide
  sup_le := by decide
  inf_le_left := by decide
  inf_le_right := by decide
  le_inf := by decide

instance : BoundedOrder M3 where
  top := top
  bot := bot
  le_top := by decide
  bot_le := by decide

instance : DecidableLT M3 := fun x y =>
  inferInstanceAs (Decidable (x ≤ y ∧ ¬y ≤ x))

end M3

/-- The pentagon `N5`: `bot < a < b < top` with `c` incomparable.
Not modular. -/
inductive N5 : Type
  | bot | a | b | c | top
deriving DecidableEq, Fintype

namespace N5

private def leB : N5 → N5 → Bool
  | bot, _ => true
  | _, top => true
  | a, a => true
  | a, b => true
  | b, b => true
  | c, c => true
  | _, _ => false

instance : LE N5 := ⟨fun x y => leB x y = true⟩

instance : DecidableLE N5 := fun x y =>
  inferInstanceAs (Decidable (leB x y = true))

private def supF : N5 → N5 → N5
  | bot, y => y
  | x, bot => x
  | top, _ => top
  | _, top => top
  | a, a => a
  | b, b => b
  | c, c => c
  | a, b => b
  | b, a => b
  | _, _ => top

private def infF : N5 → N5 → N5
  | top, y => y
  | x, top => x
  | bot, _ => bot
  | _, bot => bot
  | a, a => a
  | b, b => b
  | c, c => c
  | a, b => a
  | b, a => a
  | _, _ => bot

instance : Lattice N5 where
  sup := supF
  inf := infF
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide
  le_sup_left := by decide
  le_sup_right := by decide
  sup_le := by decide
  inf_le_left := by decide
  inf_le_right := by decide
  le_inf := by decide

instance : BoundedOrder N5 where
  top := top
  bot := bot
  le_top := by decide
  bot_le := by decide

end N5

/-- `M3` refutes the median identity. -/
theorem m3_not_medianIdentity : ¬MedianIdentity M3 := by decide

/-- `N5` refutes the median identity. -/
theorem n5_not_medianIdentity : ¬MedianIdentity N5 := by decide

/-! ## The three-reporter majority family and the non-distributive gap -/

/-- The symmetric one-fault adversary on three reporters: the majority
family. -/
def maj3 : AdversaryStructure 3 := {∅, {0}, {1}, {2}}

theorem maj3_nonempty : maj3.Nonempty := by decide

theorem maj3_residuals : ∀ A ∈ maj3, (Aᶜ : Finset (Fin 3)).Nonempty := by
  decide

/-- The majority family is self-dual. -/
theorem maj3_selfDual : SelfDual maj3 := by decide

/-- The majority family is no dictatorship. -/
theorem maj3_not_dictator : ¬Dictator maj3 := by decide

/-- **The minimal non-distributive failure.** On the modular diamond,
the self-dual majority family's envelope opens to the full `⊥/⊤` gap
at the atom profile: three reporters, a five-element carrier, both
minimal. -/
theorem maj3_m3_gap :
    lowTerm maj3 maj3_nonempty maj3_residuals ![M3.a, M3.b, M3.c] = ⊥ ∧
      highTerm maj3 maj3_nonempty maj3_residuals ![M3.a, M3.b, M3.c] = ⊤ := by
  constructor <;> decide

/-- The majority family does not collapse on `M3`. -/
theorem maj3_not_collapse_m3 :
    ¬Collapse maj3 maj3_nonempty maj3_residuals M3 := fun h =>
  absurd (h ![M3.a, M3.b, M3.c]) (by decide)

/-- **The pentagonal failure**: on `N5` the same family opens the
strict `a/b` gap, the second forbidden-sublattice regression case. -/
theorem maj3_n5_gap :
    lowTerm maj3 maj3_nonempty maj3_residuals ![N5.a, N5.b, N5.c] =
        N5.a ∧
      highTerm maj3 maj3_nonempty maj3_residuals ![N5.a, N5.b, N5.c] =
        N5.b := by
  constructor <;> decide

/-- The majority family does not collapse on `N5`. -/
theorem maj3_not_collapse_n5 :
    ¬Collapse maj3 maj3_nonempty maj3_residuals N5 := fun h =>
  absurd (h ![N5.a, N5.b, N5.c]) (by decide)

/-! ## Feasibility without forcedness: two-reporter unanimity -/

/-- The empty-corruption adversary on two reporters: unanimity. -/
def unanimity2 : AdversaryStructure 2 := {∅}

theorem unanimity2_nonempty : unanimity2.Nonempty := by decide

theorem unanimity2_residuals :
    ∀ A ∈ unanimity2, (Aᶜ : Finset (Fin 2)).Nonempty := by decide

/-- Unanimity is feasible. -/
theorem unanimity2_q2 : Q2 unanimity2 := by decide

/-- Unanimity is not self-dual: both singletons lose. -/
theorem unanimity2_not_selfDual : ¬SelfDual unanimity2 := by decide

/-- **Q2 does not price forcedness**: on every carrier with a strict
pair, the unanimity envelope is open at the two-valued corner. -/
theorem unanimity2_gap {L : Type*} [Lattice L] {a b : L} (hab : a < b) :
    lowTerm unanimity2 unanimity2_nonempty unanimity2_residuals
        (cornerProfile {1} a b) ≠
      highTerm unanimity2 unanimity2_nonempty unanimity2_residuals
        (cornerProfile {1} a b) := by
  rw [lowTerm_cornerProfile_of_not_winning unanimity2_nonempty
      unanimity2_residuals (by decide) hab.le,
    highTerm_cornerProfile_of_not_winning_compl unanimity2_nonempty
      unanimity2_residuals (by decide) hab.le]
  exact hab.ne

/-! ## The two-trade certificate against weighted representation -/

/-- **The two-trade obstruction.** Two winners and two losers with
equal coordinate incidence admit no weighted representation: the two
winning sums reach the quota twice while the two losing sums fall
short twice, over the same total. -/
theorem no_weighted_representation_of_trade {n : ℕ}
    {𝒜 : AdversaryStructure n} {S₁ S₂ T₁ T₂ : Finset (Fin n)}
    (hS₁ : Winning 𝒜 S₁) (hS₂ : Winning 𝒜 S₂)
    (hT₁ : ¬Winning 𝒜 T₁) (hT₂ : ¬Winning 𝒜 T₂)
    (htrade : ∀ i : Fin n,
      (if i ∈ S₁ then (1 : ℕ) else 0) + (if i ∈ S₂ then 1 else 0) =
        (if i ∈ T₁ then 1 else 0) + (if i ∈ T₂ then 1 else 0))
    (w : Fin n → ℚ) (q : ℚ)
    (hrep : ∀ S : Finset (Fin n), Winning 𝒜 S ↔ q ≤ ∑ i ∈ S, w i) :
    False := by
  have hind : ∀ S : Finset (Fin n),
      ∑ i ∈ S, w i = ∑ i : Fin n, if i ∈ S then w i else 0 := by
    intro S
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hsum : ∑ i ∈ S₁, w i + ∑ i ∈ S₂, w i =
      ∑ i ∈ T₁, w i + ∑ i ∈ T₂, w i := by
    rw [hind S₁, hind S₂, hind T₁, hind T₂, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have ht := htrade i
    split_ifs at ht ⊢ <;> first | ring1 | omega
  have h1 := (hrep S₁).mp hS₁
  have h2 := (hrep S₂).mp hS₂
  have h3 := lt_of_not_ge fun h => hT₁ ((hrep T₁).mpr h)
  have h4 := lt_of_not_ge fun h => hT₂ ((hrep T₂).mpr h)
  linarith

/-! ## The six-reporter clutter: self-dual beyond weights -/

/-- The generating winning coalitions of the six-reporter clutter, a
self-dual family with no weighted representation. -/
def c6 : Finset (Finset (Fin 6)) :=
  {{4, 5}, {0, 1, 5}, {0, 2, 5}, {0, 3, 4}, {1, 2, 4}, {1, 3, 5},
    {2, 3, 5}}

/-- The adversary structure whose residuals are the `c6` winners. -/
def c6Adv : AdversaryStructure 6 := c6.image compl

theorem c6Adv_nonempty : c6Adv.Nonempty := by decide

theorem c6Adv_residuals :
    ∀ A ∈ c6Adv, (Aᶜ : Finset (Fin 6)).Nonempty := by decide

/-- The six-reporter clutter is self-dual: exhaustive over all
sixty-four coalitions. -/
theorem c6Adv_selfDual : SelfDual c6Adv := by decide

/-- The six-reporter clutter is no dictatorship. -/
theorem c6Adv_not_dictator : ¬Dictator c6Adv := by decide

/-- **No weighted representation for `c6`**: the two-trade
`{2,3,5} + {1,2,4} = {2,3,4} + {1,2,5}` separates two winners from
two losers over equal incidence. -/
theorem c6Adv_not_weighted (w : Fin 6 → ℚ) (q : ℚ) :
    ¬∀ S : Finset (Fin 6), Winning c6Adv S ↔ q ≤ ∑ i ∈ S, w i :=
  fun hrep =>
    no_weighted_representation_of_trade
      (S₁ := {2, 3, 5}) (S₂ := {1, 2, 4})
      (T₁ := {2, 3, 4}) (T₂ := {1, 2, 5})
      (by decide) (by decide) (by decide) (by decide) (by decide)
      w q hrep

/-- The master classification as an engine: `c6` collapses on no
carrier refuting the median identity, `M3` in particular. -/
theorem c6Adv_not_collapse_m3 :
    ¬Collapse c6Adv c6Adv_nonempty c6Adv_residuals M3 := by
  intro h
  rcases (collapse_iff_selfDual_and_medianIdentity_or_dictator
    c6Adv_nonempty c6Adv_residuals (by decide : (⊥ : M3) < ⊤)).mp h
    with ⟨-, hMI | hD⟩
  · exact m3_not_medianIdentity hMI
  · exact c6Adv_not_dictator hD

/-! ## The Fano coterie -/

set_option maxRecDepth 8192

/-- The seven lines of the projective plane of order two. -/
def fano : Finset (Finset (Fin 7)) :=
  {{0, 1, 3}, {1, 2, 4}, {2, 3, 5}, {3, 4, 6}, {0, 4, 5}, {1, 5, 6},
    {0, 2, 6}}

/-- The adversary structure whose residuals are the Fano lines. -/
def fanoAdv : AdversaryStructure 7 := fano.image compl

theorem fanoAdv_nonempty : fanoAdv.Nonempty := by decide

theorem fanoAdv_residuals :
    ∀ A ∈ fanoAdv, (Aᶜ : Finset (Fin 7)).Nonempty := by decide

/-- The Fano coterie is self-dual: exhaustive over all one hundred
twenty-eight coalitions. -/
theorem fanoAdv_selfDual : SelfDual fanoAdv := by decide

/-- The Fano coterie is no dictatorship. -/
theorem fanoAdv_not_dictator : ¬Dictator fanoAdv := by decide

/-- **No weighted representation for the Fano coterie**: the two-trade
`{0,1,3} + {1,2,4} = {1,2,3} + {0,1,4}`, simpler than the classical
incidence-count argument. -/
theorem fanoAdv_not_weighted (w : Fin 7 → ℚ) (q : ℚ) :
    ¬∀ S : Finset (Fin 7), Winning fanoAdv S ↔ q ≤ ∑ i ∈ S, w i :=
  fun hrep =>
    no_weighted_representation_of_trade
      (S₁ := {0, 1, 3}) (S₂ := {1, 2, 4})
      (T₁ := {1, 2, 3}) (T₂ := {0, 1, 4})
      (by decide) (by decide) (by decide) (by decide) (by decide)
      w q hrep

/-! ## Strictness of the lax morphism laws -/

/-- A join-only map from the Boolean cube onto `M3`: empty to bottom,
singletons to the atoms, everything larger to top. -/
def leak : SupHom (Finset (Fin 3)) M3 where
  toFun S :=
    if S = ∅ then ⊥
    else if S = {0} then M3.a
    else if S = {1} then M3.b
    else if S = {2} then M3.c
    else ⊤
  map_sup' := by decide

/-- **The upper lax law is strict and collapse is not preserved.** The
singleton profile collapses in the Boolean source; `leak` moves its
upper term strictly (bottom against top of the mapped profile) and
lands the mapped profile on the open `M3` gap. On this profile the
lower term happens to be preserved (both read bottom); its strictness
is `supHom_lowTerm_strict`. The meet-only mirror follows by order
duality. -/
theorem supHom_transfer_strict :
    lowTerm maj3 maj3_nonempty maj3_residuals
        ![({0} : Finset (Fin 3)), {1}, {2}] =
      highTerm maj3 maj3_nonempty maj3_residuals
        ![({0} : Finset (Fin 3)), {1}, {2}] ∧
    leak (highTerm maj3 maj3_nonempty maj3_residuals
        ![({0} : Finset (Fin 3)), {1}, {2}]) ≠
      highTerm maj3 maj3_nonempty maj3_residuals
        (⇑leak ∘ ![({0} : Finset (Fin 3)), {1}, {2}]) ∧
    lowTerm maj3 maj3_nonempty maj3_residuals
        (⇑leak ∘ ![({0} : Finset (Fin 3)), {1}, {2}]) ≠
      highTerm maj3 maj3_nonempty maj3_residuals
        (⇑leak ∘ ![({0} : Finset (Fin 3)), {1}, {2}]) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- **The lower lax law is strict.** `leak` collapses the meet of two
doubletons: the source lower term is the singleton `{1}`, mapped to an
atom, while the mapped profile's lower term is top. -/
theorem supHom_lowTerm_strict :
    leak (lowTerm maj3 maj3_nonempty maj3_residuals
        ![({0, 1} : Finset (Fin 3)), {1, 2}, ∅]) ≠
      lowTerm maj3 maj3_nonempty maj3_residuals
        (⇑leak ∘ ![({0, 1} : Finset (Fin 3)), {1, 2}, ∅]) := by
  decide

end MinervaOrder

/-! Axiom reports. -/

/-- info: 'MinervaOrder.m3_not_medianIdentity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.m3_not_medianIdentity

/-- info: 'MinervaOrder.n5_not_medianIdentity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.n5_not_medianIdentity

/-- info: 'MinervaOrder.maj3_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.maj3_nonempty

/-- info: 'MinervaOrder.maj3_residuals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.maj3_residuals

/-- info: 'MinervaOrder.maj3_selfDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.maj3_selfDual

/-- info: 'MinervaOrder.maj3_not_dictator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.maj3_not_dictator

/-- info: 'MinervaOrder.maj3_m3_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.maj3_m3_gap

/-- info: 'MinervaOrder.maj3_not_collapse_m3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.maj3_not_collapse_m3

/-- info: 'MinervaOrder.maj3_n5_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.maj3_n5_gap

/-- info: 'MinervaOrder.maj3_not_collapse_n5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.maj3_not_collapse_n5

/-- info: 'MinervaOrder.unanimity2_nonempty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.unanimity2_nonempty

/-- info: 'MinervaOrder.unanimity2_residuals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.unanimity2_residuals

/-- info: 'MinervaOrder.unanimity2_q2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.unanimity2_q2

/-- info: 'MinervaOrder.unanimity2_not_selfDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.unanimity2_not_selfDual

/-- info: 'MinervaOrder.unanimity2_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.unanimity2_gap

/-- info: 'MinervaOrder.no_weighted_representation_of_trade' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.no_weighted_representation_of_trade

/-- info: 'MinervaOrder.c6Adv_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.c6Adv_nonempty

/-- info: 'MinervaOrder.c6Adv_residuals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.c6Adv_residuals

/-- info: 'MinervaOrder.c6Adv_selfDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.c6Adv_selfDual

/-- info: 'MinervaOrder.c6Adv_not_dictator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.c6Adv_not_dictator

/-- info: 'MinervaOrder.c6Adv_not_weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.c6Adv_not_weighted

/-- info: 'MinervaOrder.c6Adv_not_collapse_m3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.c6Adv_not_collapse_m3

/-- info: 'MinervaOrder.fanoAdv_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.fanoAdv_nonempty

/-- info: 'MinervaOrder.fanoAdv_residuals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.fanoAdv_residuals

/-- info: 'MinervaOrder.fanoAdv_selfDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.fanoAdv_selfDual

/-- info: 'MinervaOrder.fanoAdv_not_dictator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.fanoAdv_not_dictator

/-- info: 'MinervaOrder.fanoAdv_not_weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.fanoAdv_not_weighted

/-- info: 'MinervaOrder.supHom_transfer_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.supHom_transfer_strict

/-- info: 'MinervaOrder.supHom_lowTerm_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.supHom_lowTerm_strict
