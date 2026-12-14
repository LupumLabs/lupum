# Normalize only the missing-row branch of the pinned high-water definition.
# Every body line is pinned: a later declaration cannot supply missing branches.
BEGIN {
  body[1] = "  (self : metis.dot_set.DotSet) (station : Std.U32) : Result Std.U64 := do"
  body[2] = "  let o ←"
  body[3] = "    alloc.collections.btree.map.BTreeMap.get core.core.clone.CloneGlobal"
  body[4] = "      (core.borrow.Borrow.Blanket Std.U32) core.cmp.OrdU32 core.cmp.OrdU32"
  body[5] = "      self.stations station"
  body[6] = "  match o with"
  body[7] = "  | none => ok 0#u64"
  body[8] = "  | some slot => metis.dot_set.station.StationDots.high_water slot"
}
$0 == "def metis.dot_set.reads.DotSet.high_water_of" {
  definitions++
  line = 1
  print
  next
}
line {
  if ($0 != body[line]) {
    print "error: Station high-water body differs from the pinned normalization input" > "/dev/stderr"
    refused = 1
    exit 1
  }
  if (line == 7) $0 = "  | none => ok MinervaExtract.ScalarLiterals.zeroU64"
  if (line == 8) {
    completed++
    line = 0
  } else line++
}
{ print }
END {
  if (!refused && (definitions != 1 || completed != 1 || line)) {
    print "error: Station high-water definition differs from the pinned normalization input" > "/dev/stderr"
    exit 1
  }
}
