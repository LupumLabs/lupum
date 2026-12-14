import MinervaOrder.Intuitionistic
import MinervaOrder.Spine

/-!
# Information frames from transition reachability

The wrapper owns the reachability preorder without replacing an order on the
raw state type. Supplied atomic predicates must persist along actual paths.
-/

namespace MinervaOrder.Intuitionistic.SpineFrame

universe u v a

variable {S : Type u} {Action : Type v} {Atom : Type a}

structure World (T : Spine.LTS S Action) where
  state : S

instance (T : Spine.LTS S Action) : Preorder (World T) where
  le w v := T.Reach w.state v.state
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ := Relation.ReflTransGen.trans

theorem le_iff_reach (T : Spine.LTS S Action) (w v : World T) :
    w ≤ v ↔ T.Reach w.state v.state := Iff.rfl

def model (T : Spine.LTS S Action) (atoms : Atom → S → Prop)
    (persistent : ∀ a, T.Persistent (atoms a)) : Model (World T) Atom where
  valuation a := ⟨{w | atoms a (OrderDual.ofDual w).state},
    fun _ _ extension ha => persistent a extension ha⟩

theorem atom_iff (T : Spine.LTS S Action) (atoms : Atom → S → Prop)
    (persistent : ∀ a, T.Persistent (atoms a)) (s : S) (a : Atom) :
    (model T atoms persistent).Forces ⟨s⟩ (.atom a) ↔ atoms a s := Iff.rfl

theorem forces_persistent {T : Spine.LTS S Action} (M : Model (World T) Atom)
    (φ : Formula Atom) : T.Persistent (fun s => M.Forces ⟨s⟩ φ) :=
  fun _ _ extension => M.forces_mono φ extension

theorem implication_iff_interior {T : Spine.LTS S Action} (M : Model (World T) Atom)
    (s : S) (φ ψ : Formula Atom) :
    M.Forces ⟨s⟩ (.imp φ ψ) ↔
      T.interior (fun t => M.Forces ⟨t⟩ φ → M.Forces ⟨t⟩ ψ) s := by
  constructor
  · intro h t reachable
    exact h ⟨t⟩ reachable
  · intro h v reachable
    exact h reachable

end MinervaOrder.Intuitionistic.SpineFrame

/-- info: 'MinervaOrder.Intuitionistic.SpineFrame.le_iff_reach' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.SpineFrame.le_iff_reach

/-- info: 'MinervaOrder.Intuitionistic.SpineFrame.atom_iff' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.SpineFrame.atom_iff

/-- info: 'MinervaOrder.Intuitionistic.SpineFrame.forces_persistent' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.SpineFrame.forces_persistent

/-- info: 'MinervaOrder.Intuitionistic.SpineFrame.implication_iff_interior' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.SpineFrame.implication_iff_interior
