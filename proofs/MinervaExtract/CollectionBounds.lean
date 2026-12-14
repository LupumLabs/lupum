/- Representable collection observations shared by extracted proofs. -/
import Station.FunsExternal

open Aeneas Aeneas.Std WP

namespace MinervaExtract.CollectionBounds

/-- A represented map length is observed without truncation. -/
theorem btree_map_len_exact {K V : Type}
    (map : alloc.collections.btree.map.BTreeMap K V Global)
    (within : map.entries.length ≤ Std.Usize.max) :
    alloc.collections.btree.map.BTreeMap.len core.core.clone.CloneGlobal map
      ⦃ length => length.val = map.entries.length ⦄ := by
  unfold alloc.collections.btree.map.BTreeMap.len
  simp only [within, ↓reduceDIte, WP.spec_ok]
  exact UScalar.ofNatCore_val_eq _

/-- A represented set length is observed without truncation. -/
theorem btree_set_len_exact {T : Type}
    (set : alloc.collections.btree.set.BTreeSet T Global)
    (within : set.entries.length ≤ Std.Usize.max) :
    alloc.collections.btree.set.BTreeSet.len core.core.clone.CloneGlobal set
      ⦃ length => length.val = set.entries.length ⦄ := by
  unfold alloc.collections.btree.set.BTreeSet.len
  simp only [within, ↓reduceDIte, WP.spec_ok]
  exact UScalar.ofNatCore_val_eq _

end MinervaExtract.CollectionBounds

/-! These laws are relative to the executable ordered-collection models. -/

/-- info: 'MinervaExtract.CollectionBounds.btree_map_len_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MinervaExtract.CollectionBounds.btree_map_len_exact

/-- info: 'MinervaExtract.CollectionBounds.btree_set_len_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MinervaExtract.CollectionBounds.btree_set_len_exact
