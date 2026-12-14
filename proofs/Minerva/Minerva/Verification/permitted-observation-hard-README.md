# How much history must the monitor remember?

With n dots and unrestricted proposals, the worst case is **3ⁿ − n**
distinct monitor states. Two histories can share a state precisely when
every next proposal gets the same permission decision. The count includes
the initial history and excludes a rejecting sink. It measures memory of
the public delivery history. The [store encoding bound](permitted-observation-README.md)
measures information retained about the private input.

[PermittedObservationHard](PermittedObservationHard.lean) counts the
[residual classes](PermittedObservationResidual.lean) directly.

| Dots | Cumulative frames | Maximum classes |
| ---: | ---: | ---: |
| 0 | 1 | 1 |
| 1 | 3 | 2 |
| 2 | 9 | 7 |
| 3 | 27 | 24 |
| 8 | 6,561 | 6,553 |

**Upper bound.** Call a cut *lone* if exactly one dot is live and every
other dot is removed. There are n such cuts. A forbidden lone cut is
unreachable. An allowed one can only remain the same or become the
all-removed cut, so every future proposal passes in both cases. This
gives `classes_bound`.

**Attainment.** For each dot, protect just the pair of stores differing
between unseen and removed at that dot with all siblings live. These
pairs, their reversals and the diagonal form the equivalence `Hard`.
Exactly the lone cuts violate it (`hard_iff`). Every other cut can be
reached by a single proposal.

To distinguish two cuts, choose a dot where they differ. Propose removing
all siblings and either leave the selected dot untouched or offer it.
The decision for that one step distinguishes the following cases.

| Current cell | Leave untouched | Offer |
| --- | --- | --- |
| Unseen | Allow | Reject |
| Live | Reject | Reject |
| Removed | Allow | Allow |

The two columns describe alternative continuations from the same history.
No reset or actual access to the protected store is needed for the lower
bound. `lone_separates` proves residual equality forces cut equality and
`hard_size` gives the exact count.

**Uniqueness.** With two or more dots, equality forces every non-lone
cut to be possible and every lone cut to fail (`extremal_iff`). Otherwise
the cut with only that dot unseen and all siblings removed would also
collapse into the all-removed class. The permitted tests determine the
live set. If two dots are nonlive, leaving one unseen while offering the
other tests its removal status without making a lone cut. Thus only the
pairs above can be protected, and each is needed to forbid its lone cut.
`extremal_pairs` allows arbitrary orientation and diagonal choices.
`extremal_equivalence_iff` gives uniqueness among equivalences.
With one dot the universal relation also attains two states (`one_dot`).

Run `lake build Minerva.Verification.PermittedObservationHard` from
`proofs/`. The theorem assumes every next frame may be proposed. A
restricted transport can require fewer states.
