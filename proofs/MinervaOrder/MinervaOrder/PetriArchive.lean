import MinervaOrder.PetriNet

/-!
# Private receipt capacity

Every write spends the same nonrenewable control budget. Conflicting copies
may share a receipt; independent owners cannot justify its unit capacity.
The receipt is never an enabling resource.
-/

namespace MinervaOrder.PetriNet

variable {P K : Type*} {N : Net P K}

structure Receipt (N : Net P K) (archive : P) where
  control : P
  unread : ∀ k, N.pre archive k = 0
  nonrenewable : ∀ k, N.post control k = 0
  charged : ∀ k, N.post archive k ≤ N.pre control k
  initial : N.initial archive + N.initial control ≤ 1

namespace Receipt

variable {archive : P} (receipt : Receipt N archive)

theorem budget {m m' : P → ℕ} {w : List K} (run : Runs N m w m') :
    m' archive + m' receipt.control ≤ m archive + m receipt.control := by
  induction run with
  | nil => exact Nat.le_refl _
  | cons k enabled rest ih =>
    have enough := enabled receipt.control
    have charged := receipt.charged k
    simp only [fire, receipt.unread, receipt.nonrenewable, Nat.sub_zero,
      Nat.add_zero] at ih
    omega

include receipt in
theorem bounded {m : P → ℕ} (reachable : Reachable N m) : m archive ≤ 1 := by
  obtain ⟨w, run⟩ := reachable
  have := receipt.budget run
  have := receipt.initial
  omega

end Receipt

end MinervaOrder.PetriNet

/-- info: 'MinervaOrder.PetriNet.Receipt.budget' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Receipt.budget

/-- info: 'MinervaOrder.PetriNet.Receipt.bounded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Receipt.bounded
