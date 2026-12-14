import MinervaOrder.NameConstraints

/-!
# Concrete cells for positive name constraints

Equal names have identical rows. Together with symmetry and equal diagonals,
this is exactly the coherence needed to interpret cells as a name world.
-/

namespace MinervaOrder.NameConstraints

inductive Comparison
  | undecided
  | equal
  | distinct
  deriving DecidableEq, Repr

structure Table (N : Type*) where
  cell : N → N → Comparison
  diagonal : ∀ a, cell a a = .equal
  symmetric : ∀ a b, cell a b = cell b a
  rows : ∀ {a b}, cell a b = .equal → ∀ c, cell a c = cell b c

namespace Table

variable {N : Type*}

theorem cell_congr (T : Table N) {a a' b b' : N}
    (ha : T.cell a a' = .equal) (hb : T.cell b b' = .equal) :
    T.cell a b = T.cell a' b' := by
  calc
    T.cell a b = T.cell a' b := T.rows ha b
    _ = T.cell b a' := T.symmetric a' b
    _ = T.cell b' a' := T.rows hb a'
    _ = T.cell a' b' := T.symmetric b' a'

def world (T : Table N) : World N where
  same a b := T.cell a b = .equal
  equivalence := ⟨T.diagonal, fun h => (T.symmetric _ _).trans h,
    fun h h' => (T.rows h _).trans h'⟩
  apart a b := T.cell a b = .distinct
  apart_symm h := (T.symmetric _ _).trans h
  apart_irrefl a h := by rw [T.diagonal a] at h; cases h
  apart_congr ha hb h := (T.cell_congr ha hb).symm.trans h

def atom (T : Table N) : Atom N → Bool
  | .equal a b => decide (T.cell a b = .equal)
  | .distinct a b => decide (T.cell a b = .distinct)

def clause (T : Table N) (c : Clause N) : Bool := c.all T.atom

def guard (T : Table N) (g : Guard N) : Bool := g.any T.clause

theorem atom_iff (T : Table N) (a : Atom N) : T.atom a = true ↔ Atom.Forces T.world a := by
  cases a <;> simp [atom, Atom.Forces, world]

theorem clause_iff (T : Table N) (c : Clause N) :
    T.clause c = true ↔ Clause.Forces T.world c := by
  simp [clause, Clause.Forces, atom_iff]

theorem guard_iff (T : Table N) (g : Guard N) :
    T.guard g = true ↔ Guard.Forces T.world g := by
  simp [guard, Guard.Forces, clause_iff]

def work (g : Guard N) : ℕ := (List.map (fun c => c.length + 1) g).sum

end Table

end MinervaOrder.NameConstraints

/-- info: 'MinervaOrder.NameConstraints.Table.cell_congr' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.NameConstraints.Table.cell_congr

/-- info: 'MinervaOrder.NameConstraints.Table.atom_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.NameConstraints.Table.atom_iff

/-- info: 'MinervaOrder.NameConstraints.Table.clause_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.NameConstraints.Table.clause_iff

/-- info: 'MinervaOrder.NameConstraints.Table.guard_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.NameConstraints.Table.guard_iff
