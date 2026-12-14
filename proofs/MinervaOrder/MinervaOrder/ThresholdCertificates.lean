import MinervaOrder.ThresholdBounds
import MinervaOrder.NormalFormSearch

/-!
# Complete quotient confluence certificates

Canonical labels and fork search use the cut-count potential. Complete search
requires coverage of the quotient carrier and action family. Negative evidence is checked
at an exact projected seed and reflects a fork from that original seed.
-/

namespace MinervaOrder.Threshold

open MinervaOrder.SignedEnvelope MinervaOrder.FairClosure

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {h : ι → ℕ}

namespace Program

def canonicalLabel (P : Program h) (actions : List ι) : Box P.height → Box P.height :=
  NormalForm.normalize (unit P.quotient.net) actions P.cutCount

theorem canonicalLabel_fixed (P : Program h) {actions : List ι} (ha : Covers actions)
    (a : Box P.height) : CommonFixed (unit P.quotient.net) (P.canonicalLabel actions a) :=
  NormalForm.normalize_commonFixed ha (P.quotient_potential a) P.cutCount
    (Reachable.refl _ _) (Nat.le_add_left _ _)

/-- Completeness includes the original all-seed quantifier and terminal collapse. -/
theorem canonical_certificate_iff (P : Program h) {actions : List ι} (ha : Covers actions) :
    NormalForm.Certificate (unit P.quotient.net) (P.canonicalLabel actions) ↔
      ∀ s, ConfluentFrom P.net s := by
  constructor
  · intro cert s
    exact P.confluentFrom_of_certificate cert s
  · intro hc
    apply NormalForm.canonical_certificate ha P.quotient_potential
    intro a _ x y hx hy
    exact (P.all_confluent_iff.mp hc a) a (Reachable.refl _ _) x y hx hy

/-- The finite carrier is constructed from lawful coordinate ordinals. -/
def checkCanonical (P : Program h) (actions : List ι) : Bool :=
  letI : Fintype (Box P.height) := Fintype.ofEquiv _ (boxEquiv P.height).symm
  NormalForm.check (unit P.quotient.net) (P.canonicalLabel actions)

/-- Label validation checks the full action family, even for an incomplete normalization roster. -/
theorem checkCanonical_sound (P : Program h) {actions : List ι}
    (hc : P.checkCanonical actions = true) (s : Box h) : ConfluentFrom P.net s := by
  letI : Fintype (Box P.height) := Fintype.ofEquiv _ (boxEquiv P.height).symm
  exact P.confluentFrom_of_certificate (NormalForm.check_iff.mp hc) s

theorem checkCanonical_iff (P : Program h) {actions : List ι} (ha : Covers actions) :
    P.checkCanonical actions = true ↔ ∀ s, ConfluentFrom P.net s := by
  letI : Fintype (Box P.height) := Fintype.ofEquiv _ (boxEquiv P.height).symm
  exact NormalForm.check_iff.trans (P.canonical_certificate_iff ha)

/-- State enumeration is explicit; only the completeness theorem needs full coverage. -/
def searchQuotient (P : Program h) (states : List (Box P.height)) (actions : List ι) :
    Option (Box P.height × NormalForm.ForkWords ι) :=
  NormalForm.search (unit P.quotient.net) states actions P.cutCount

theorem searchQuotient_sound (P : Program h) {states : List (Box P.height)}
    {actions : List ι} (ha : Covers actions) {a : Box P.height} {w : NormalForm.ForkWords ι}
    (hr : P.searchQuotient states actions = some (a, w)) : w.Valid (unit P.quotient.net) a :=
  NormalForm.search_sound ha P.quotient_potential hr

theorem searchQuotient_none_iff (P : Program h) {states : List (Box P.height)}
    (hs : ∀ a, a ∈ states) {actions : List ι} (ha : Covers actions) :
    P.searchQuotient states actions = none ↔ ∀ s, ConfluentFrom P.net s := by
  rw [searchQuotient, NormalForm.search_none_iff hs ha P.quotient_potential,
    P.all_confluent_iff]
  exact ⟨fun hc a x _ => hc x trivial,
    fun hc a _ => hc a a (Reachable.refl _ _)⟩

/-- A checked quotient fork refutes the exact original seed, not a cell representative. -/
theorem not_confluentFrom_of_checked_fork (P : Program h) (s : Box h)
    (w : NormalForm.ForkWords ι) (hw : w.check (unit P.quotient.net) (P.project s) = true) :
    ¬ConfluentFrom P.net s := by
  intro hc
  exact NormalForm.ForkWords.not_confluent ((NormalForm.ForkWords.check_iff _ _ _).mp hw)
    ((P.confluentFrom_iff s).mp hc)

end Program
end MinervaOrder.Threshold

/-- info: 'MinervaOrder.Threshold.Program.checkCanonical_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Program.checkCanonical_sound

/-- info: 'MinervaOrder.Threshold.Program.canonicalLabel_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Program.canonicalLabel_fixed

/-- info: 'MinervaOrder.Threshold.Program.canonical_certificate_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Program.canonical_certificate_iff

/-- info: 'MinervaOrder.Threshold.Program.checkCanonical_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Program.checkCanonical_iff

/-- info: 'MinervaOrder.Threshold.Program.searchQuotient_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Program.searchQuotient_sound

/-- info: 'MinervaOrder.Threshold.Program.searchQuotient_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Program.searchQuotient_none_iff

/-- info: 'MinervaOrder.Threshold.Program.not_confluentFrom_of_checked_fork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Threshold.Program.not_confluentFrom_of_checked_fork
