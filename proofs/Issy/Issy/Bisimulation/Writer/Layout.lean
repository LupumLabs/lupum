import Issy.Bisimulation.Writer.Funs

/-! Shared contract between the reverse size pass and the forward writer. -/

namespace Issy.Bisimulation.Writer

open Aeneas Aeneas.Std Result

abbrev Graph := or.issy.bisimulation.Spoiler
abbrev Row := or.issy.bisimulation.Challenge
abbrev Bits := or.bisimulation.Reachable
abbrev Node := or.formula.Node

def cost (c : Row) : ℕ :=
  max c.replies_len.val 1 + if c.from_left then 0 else c.replies_len.val + 1

structure Shape (s : Graph) : Prop where
  root : s.root.val < s.challenges.length
  size : s.challenges.length ≤ 4096
  width : ∀ i (h : i < s.challenges.length), s.challenges.val[i].replies_len.val ≤ 64
  range : ∀ i (h : i < s.challenges.length),
    s.challenges.val[i].replies_start.val + s.challenges.val[i].replies_len.val ≤ s.replies.length
  prior : ∀ i (h : i < s.challenges.length) k, k < s.challenges.val[i].replies_len.val →
    ∀ hk : s.challenges.val[i].replies_start.val + k < s.replies.length,
    s.replies.val[s.challenges.val[i].replies_start.val + k].val < i

/-- The running cursor starts past shared truth and ends at the exact
buffer length. Every selected record has all its children selected. -/
structure Layout (s : Graph) (bits : Bits) (size : ℕ) (live : ℕ → Bool) (cursor : ℕ → ℕ) : Prop where
  root : live s.root.val = true
  contains : ∀ i : Std.Usize, i.val ≤ s.root.val →
    or.bisimulation.Reachable.contains bits i = ok (live i.val)
  closed : ∀ i (h : i < s.challenges.length), i ≤ s.root.val → live i = true →
    ∀ k, k < s.challenges.val[i].replies_len.val →
    ∀ hk : s.challenges.val[i].replies_start.val + k < s.replies.length,
    live s.replies.val[s.challenges.val[i].replies_start.val + k].val = true
  start : cursor 0 = 1
  step : ∀ i (h : i < s.challenges.length), i ≤ s.root.val →
    cursor (i + 1) = cursor i + if live i then cost s.challenges.val[i] else 0
  finish : cursor (s.root.val + 1) = size

end Issy.Bisimulation.Writer
