import Minerva.Transition.AdapterSample

set_option autoImplicit false

/-!
# Pins for case splits over partial samples

Each pin names its sample, its depth `L`, its split and its bound `k`. The kernel evaluates
`SampleSplit.check` (`decide +kernel`), and `check_sound` turns the result into a bound on
every machine that completes the sample.

* `core`, depth 3: the core `0|0-|----|1---0---`: the empty word and 0 labelled 0, 000
  labelled 1, 100 labelled 0, every other word free. `coreSplit` is a three-leaf split: on 00,
  then on 10 when 00 gives 1. `coreSplit_check` and `four_le_of_core`: every machine that
  completes `core` has at least 4 memories. `coreSplit_not_check_five`: the checker refuses the
  same split at 5.
* `xor14`, depth 4: each word of length 4 labelled by its first letter xor its last, every
  shorter word free. `xorSplit`: 81 splits, 82 leaves of 5 words. `xorSplit_check` and
  `five_le_of_xor14`: every machine that completes `xor14` has at least 5 memories.

Both splits are from a literature report (16 November 2026).

Non-claims. Lower bounds only. That 4 and 5 are the minima (a 4-state machine completes the
core, a 5-state machine completes x1 xor x4, and no 3-state, resp. 4-state, transition table
fits) was checked by finite search outside the repository, not here.
-/

namespace Minerva.Transition.Adapter.Sample.Examples

/-! ## The depth-3 core -/

/-- The core `0|0-|----|1---0---`: e and 0 labelled 0, 000 labelled 1, 100 labelled 0. -/
def core : ProfileSample
  | [] => some false
  | [false] => some false
  | [false, false, false] => some true
  | [true, false, false] => some false
  | _ => none

/-- A split of the core. Leaves: e, 0, 00, 000; e, 0, 1, 00; e, 0, 1, 10. -/
def coreSplit : SampleSplit :=
  .node [false, false]
    (.leaf [[], [false], [false, false], [false, false, false]])
    (.node [true, false]
      (.leaf [[], [false], [true], [false, false]])
      (.leaf [[], [false], [true], [true, false]]))

/-- The checker accepts the core split at depth 3 and bound 4. -/
theorem coreSplit_check : coreSplit.check 3 4 core = true := by decide +kernel

/-- The checker refuses the core split at bound 5: its leaves hold 4 words. -/
theorem coreSplit_not_check_five : coreSplit.check 3 5 core = false := by decide +kernel

/-- Every machine that completes the core has at least 4 memories. -/
theorem four_le_of_core {Mem I : Type} [Fintype Mem]
    (T : Transducer Mem I Bool Unit Unit Bool Empty) (i : I) (hT : Completes T i 3 core) :
    4 ≤ Fintype.card Mem :=
  check_sound T i 3 4 core coreSplit coreSplit_check hT

/-! ## x1 xor x4 at depth 4 -/

/-- Each word of length 4 labelled by its first letter xor its last; shorter words free. -/
def xor14 : ProfileSample := fun w =>
  if w.length = 4 then some (w.headD false ^^ w.getLastD false) else none

/-- A certificate for `xor14` at 5: 81 splits, 82 leaves of 5 words. -/
def xorSplit : SampleSplit :=
  (.node [true, true, true]
    (.node [false, true, true]
      (.node [false, false, false]
        (.node [true, true]
          (.node [true, false, true]
            (.node [true]
              (.node [false, false]
                (.node [false, true]
                  (.leaf [[], [false], [true], [false, true], [false, false, false]])
                  (.leaf [[], [false], [true], [false, false], [false, true]]))
                (.leaf [[], [false], [true], [false, false], [false, false, false]]))
              (.leaf [[], [false], [true], [false, false], [true, true]]))
            (.leaf [[false], [true], [false, false], [true, false], [true, true]]))
          (.node [false, true]
            (.leaf [[], [false], [true], [false, false], [true, true]])
            (.leaf [[false], [true], [false, false], [true, true], [true, true, true]])))
        (.node [false, true, false]
          (.leaf [[false, false], [false, true], [true, true], [false, false, false], [false, true, false]])
          (.node [false, false, true]
            (.node [true, false]
              (.node [false]
                (.node [true, true]
                  (.node [true, false, false]
                    (.leaf [[true], [false, false], [true, true], [false, false, false], [false, false, true]])
                    (.leaf [[true], [false, false], [true, false], [false, false, false], [false, false, true]]))
                  (.leaf [[], [false], [true], [false, false], [true, true]]))
                (.node [false, true]
                  (.leaf [[], [false], [false, false], [true, false], [false, false, false]])
                  (.node [false, false]
                    (.leaf [[false], [false, false], [false, true], [true, true], [false, false, true]])
                    (.leaf [[], [false], [false, false], [true, true], [false, false, false]]))))
              (.node [false, false]
                (.node [false, true]
                  (.leaf [[false], [true], [false, false], [false, false, false], [false, false, true]])
                  (.leaf [[], [false], [false, false], [false, true], [true, true]]))
                (.leaf [[false], [true], [false, false], [false, false, false], [false, false, true]])))
            (.leaf [[false, false], [false, true], [true, true], [false, false, false], [false, true, true]]))))
      (.node [true, true]
        (.node [false, false, true]
          (.leaf [[], [false], [true], [false, false], [false, true]])
          (.node [false, true]
            (.node [true]
              (.leaf [[], [false], [true], [false, true], [false, false, true]])
              (.leaf [[], [false], [true], [false, false], [true, true]]))
            (.node [true, false, true]
              (.node [true]
                (.node [false, true, false]
                  (.node [true, true, false]
                    (.leaf [[], [true], [false, true], [true, false], [false, true, false]])
                    (.node [true, false]
                      (.leaf [[], [true], [false, true], [true, true], [false, true, false]])
                      (.leaf [[], [true], [false, true], [true, false], [false, true, false]])))
                  (.node [false, false]
                    (.leaf [[], [false], [true], [false, false], [false, true]])
                    (.leaf [[], [false], [true], [false, true], [false, false, false]])))
                (.node [true, true, false]
                  (.leaf [[], [false], [true], [true, true], [true, false, true]])
                  (.node [true, false, false]
                    (.leaf [[], [false], [true], [true, false], [true, true]])
                    (.node [false, true, false]
                      (.node [false, false]
                        (.leaf [[], [true], [false, false], [false, true], [true, true]])
                        (.leaf [[], [false], [true], [false, true], [true, true]]))
                      (.leaf [[], [false], [true], [false, false], [true, true]])))))
              (.leaf [[], [false], [true], [true, false], [true, true]]))))
        (.node [true, false, true]
          (.node [false, true]
            (.leaf [[], [false], [true], [false, true], [true, false]])
            (.node [false, false, false]
              (.node [false, false]
                (.leaf [[true], [false, false], [false, true], [true, true], [true, false, true]])
                (.leaf [[], [false], [true], [false, false], [true, false]]))
              (.leaf [[false], [true], [false, true], [true, true], [true, false, true]])))
          (.leaf [[], [false], [true], [true, false], [true, true]]))))
    (.node [false, true]
      (.node [true, false, true]
        (.node [false, false]
          (.leaf [[], [true], [false, false], [true, false], [true, true]])
          (.leaf [[true], [false, false], [false, true], [true, false], [true, true]]))
        (.node [false, false, true]
          (.node [true]
            (.node [false, true, true]
              (.node [true, true]
                (.node [true, true, false]
                  (.node [true, false, false]
                    (.node [false, false]
                      (.node [true, false]
                        (.leaf [[false], [true], [true, false], [true, false, false], [true, false, true]])
                        (.leaf [[], [false], [true], [true, false], [true, true]]))
                      (.leaf [[], [false], [true], [false, false], [true, false]]))
                    (.leaf [[], [false], [true], [false, false], [true, false]]))
                  (.leaf [[], [false], [true], [false, false], [true, true]]))
                (.leaf [[], [false], [true], [false, false], [true, false]]))
              (.leaf [[], [false], [false, false], [false, true], [true, false]]))
            (.node [true, false]
              (.leaf [[], [false], [true], [false, true], [true, false]])
              (.node [true, true]
                (.leaf [[false], [true], [false, true], [true, false], [true, true]])
                (.leaf [[], [false], [true], [false, false], [true, false]]))))
          (.node [true, true]
            (.node [true, false]
              (.leaf [[], [false], [true], [false, false], [true, false]])
              (.leaf [[false], [true], [false, false], [true, false], [true, true]]))
            (.node [false]
              (.leaf [[], [false], [true], [true, false], [true, false, true]])
              (.node [true, true, false]
                (.node [false, false]
                  (.leaf [[false], [true], [true, false], [true, false, true], [true, true, false]])
                  (.leaf [[], [false], [false, false], [false, true], [true, false]]))
                (.leaf [[], [false], [true], [false, false], [true, false]]))))))
      (.node [true, false, true]
        (.node [false, false]
          (.leaf [[true], [false, false], [false, true], [true, false], [true, true]])
          (.leaf [[], [true], [false, false], [true, false], [true, true]]))
        (.node [false, true, false]
          (.node [true, false]
            (.node [true, true, false]
              (.leaf [[false], [true], [true, false], [true, false, true], [true, true, false]])
              (.node [false, false]
                (.leaf [[true], [false, false], [false, true], [true, false], [true, false, true]])
                (.leaf [[], [false], [true], [false, true], [true, false]])))
            (.node [false]
              (.leaf [[], [false], [true], [false, true], [true, false]])
              (.leaf [[], [false], [true], [true, false], [false, true, false]])))
          (.node [false, false, true]
            (.node [false, false]
              (.node [true, true, false]
                (.node [true, false, false]
                  (.node [false, true, true]
                    (.node [false, false, false]
                      (.leaf [[false], [false, false], [false, true], [true, false], [true, false, false]])
                      (.node [true]
                        (.node [true, false]
                          (.leaf [[true], [false, false], [false, true], [true, false], [false, false, false]])
                          (.leaf [[], [true], [false, true], [true, false], [false, false, true]]))
                        (.node [true, true]
                          (.node [true, false]
                            (.leaf [[], [false], [true], [false, false], [false, true]])
                            (.leaf [[], [true], [false, false], [true, false], [true, true]]))
                          (.leaf [[], [false], [true], [false, false], [false, true]]))))
                    (.leaf [[false], [false, false], [false, true], [true, false], [true, false, true]]))
                  (.leaf [[false], [true], [false, false], [false, true], [true, false]]))
                (.leaf [[false], [true], [false, false], [false, true], [true, true]]))
              (.node [true]
                (.leaf [[], [false], [true], [false, false], [false, true, false]])
                (.node [true, true, false]
                  (.leaf [[], [false], [true], [true, true], [true, true, false]])
                  (.node [true, false, false]
                    (.leaf [[], [false], [true], [false, false], [true, false]])
                    (.node [false, true, true]
                      (.node [false, false, false]
                        (.leaf [[], [false], [true], [false, false], [false, true]])
                        (.node [true, true]
                          (.leaf [[false], [true], [false, false], [false, false, false], [false, false, true]])
                          (.node [false]
                            (.leaf [[], [false], [true], [false, false], [true, true]])
                            (.leaf [[], [false], [true], [false, false], [false, false, true]]))))
                      (.leaf [[], [false], [true], [false, false], [false, true]]))))))
            (.node [true, true]
              (.leaf [[], [false], [true], [false, false], [true, false]])
              (.node [true, true, false]
                (.leaf [[false], [true], [true, false], [true, false, true], [true, true, false]])
                (.leaf [[false], [true], [false, false], [true, false], [true, false, false]]))))))))

/-- The checker accepts the certificate at depth 4 and bound 5. -/
theorem xorSplit_check : xorSplit.check 4 5 xor14 = true := by decide +kernel

/-- Every machine that completes x1 xor x4 at depth 4 has at least 5 memories. -/
theorem five_le_of_xor14 {Mem I : Type} [Fintype Mem]
    (T : Transducer Mem I Bool Unit Unit Bool Empty) (i : I) (hT : Completes T i 4 xor14) :
    5 ≤ Fintype.card Mem :=
  check_sound T i 4 5 xor14 xorSplit xorSplit_check hT

end Minerva.Transition.Adapter.Sample.Examples

/-- info: 'Minerva.Transition.Adapter.Sample.Examples.core' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.Examples.core

/-- info: 'Minerva.Transition.Adapter.Sample.Examples.coreSplit' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.Examples.coreSplit

/-- info: 'Minerva.Transition.Adapter.Sample.Examples.coreSplit_check' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.Examples.coreSplit_check

/-- info: 'Minerva.Transition.Adapter.Sample.Examples.coreSplit_not_check_five' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.Examples.coreSplit_not_check_five

/-- info: 'Minerva.Transition.Adapter.Sample.Examples.four_le_of_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.Examples.four_le_of_core

/-- info: 'Minerva.Transition.Adapter.Sample.Examples.xor14' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.Examples.xor14

/-- info: 'Minerva.Transition.Adapter.Sample.Examples.xorSplit' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.Examples.xorSplit

/-- info: 'Minerva.Transition.Adapter.Sample.Examples.xorSplit_check' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.Examples.xorSplit_check

/-- info: 'Minerva.Transition.Adapter.Sample.Examples.five_le_of_xor14' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.Examples.five_le_of_xor14
