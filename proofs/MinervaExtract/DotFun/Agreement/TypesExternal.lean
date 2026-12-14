import DotFun.Types

/- Borrowed iteration exposes the ordered live entries. -/
abbrev minerva.Agreement.metis.dot_fun.iter.DotFunIter (V : Type) :=
  alloc.collections.btree.map.Iter minerva.metis.dot.Dot V
