import MinervaOrder.RankedDemand

/-!
# Ranked linking with total coordinate ownership

The owner function selects exactly one target for each coordinate. Local
obligations use the full global carrier, one demand map, and one rank assignment.
They do not assert fibre-relative correctness or infer shared meanings from names.
-/

namespace MinervaOrder.RankedDemand

open MinervaOrder.SignedEnvelope

variable {ι κ : Type*} {h : ι → ℕ}

/-- Only the owner's target value contributes to a coordinate. -/
def linkTargets (owner : ι → κ) (targets : κ → Net h) : Net h := fun s =>
  ⟨fun i => (targets (owner i) s).1 i, fun i => (targets (owner i) s).2 i⟩

/-- Deficit witnesses may cross ownership boundaries but retain global demand and rank. -/
structure OwnedCertificate (F d : Net h) (rank : ι → ℕ) (owner : ι → κ) (k : κ) : Prop where
  inflationary : ∀ s i, owner i = k → s.1 i ≤ (F s).1 i
  support : ∀ s i, owner i = k → Enabled F s i → Deficit d s i
  descent : ∀ s i, owner i = k → Deficit d s i → ¬Enabled F s i →
    ∃ j, rank j < rank i ∧ Deficit d s j

theorem link_certificate (owner : ι → κ) (targets : κ → Net h) (d : Net h) (rank : ι → ℕ)
    (certs : ∀ k, OwnedCertificate (targets k) d rank owner k) :
    Certificate (linkTargets owner targets) d rank where
  inflationary s i := (certs (owner i)).inflationary s i rfl
  support s i he := (certs (owner i)).support s i rfl he
  descent s i hd hn := (certs (owner i)).descent s i rfl hd hn

/-- Restriction changes ownership scope, not the target, demand, or rank denotation. -/
theorem Certificate.owned {F d : Net h} {rank : ι → ℕ} (c : Certificate F d rank)
    (owner : ι → κ) (k : κ) : OwnedCertificate F d rank owner k where
  inflationary s i _ := c.inflationary s i
  support s i _ := c.support s i
  descent s i _ := c.descent s i

end MinervaOrder.RankedDemand

/-- info: 'MinervaOrder.RankedDemand.link_certificate' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.RankedDemand.link_certificate

/-- info: 'MinervaOrder.RankedDemand.Certificate.owned' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.RankedDemand.Certificate.owned
