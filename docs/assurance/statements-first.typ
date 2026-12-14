#import "../lib/document.typ": guide, source, note, status
#show: guide.with("Statements first", "How a theorem is produced, with one example from start to finish")

A proof assistant makes proofs cheap to trust and leaves statements as hard to
get right as they ever were. The practice here puts the effort where the risk
is: on the statement.

= The order of work <order>

+ *Write the definitions and the statement, and nothing else.* The file
  compiles with the proof left open. From this point the statement is frozen:
  if it turns out false or unusable, that is reported and the statement is
  replaced openly, not adjusted until a proof goes through.
+ *Test the statement.* Wherever the definitions can be run, run them. A
  universal statement becomes a Boolean test over every configuration a
  search can reach; a claimed equivalence becomes a comparison of two
  partitions of a finite set of programs. This is a
  #link("evidence.typ")[finite check], and it is done before any proof.
+ *Prove the main theorem from the lemmas, before proving the lemmas.* The top
  of the argument is written against lemma statements whose proofs are still
  open. If it goes through, the lemmas are enough. If it does not, the plan
  was wrong, and that is learned before any lemma is proved.
+ *Prove the lemmas.* Each has a fixed statement and can be proved
  independently, in parallel, by whoever is available. The kernel checks the
  result, so a lemma's proof needs no review. Its statement was reviewed in
  step 1.
+ *Check that nothing moved.* A scratch file restates the main definitions and
  the final theorems as first written, and the kernel confirms they are
  unchanged. It is a working note, not part of the repository.

The division of labour follows from this. Choosing definitions and statements
is the part that needs judgment and is done by one author. Filling in proofs
is the part a machine checks and can be shared out.

= An example <example>

The theorem that a client can observe exactly the
#link("../mathematics/one-shot/view-tree.typ")[view tree] of a program was
produced this way.

*Statement.* The machine, its step function and a notion of run already
existed. New were: the halting observation, contextual equivalence, the game
whose traces form the tree, and the final statement that equivalence is
equality of trees.

*Tests.* Before the proofs they bear on, three computations were run.

- The candidate tree and the observable behaviour were computed for 1,659
  small programs under each of six variants of the machine, and the two
  partitions of the programs were compared. No two programs with the same tree
  were told apart by any of 993 test clients.
- For every pair of classes of trees, the client that the completeness proof
  would later construct was built and run. It separated every pair: between
  10,153 and 13,366 pairs per variant.
- Each lemma about a single step of the machine was turned into a Boolean
  test and evaluated at every configuration the search reached: about 2.76
  million per variant, with no failure.

*Assembly.* The top-level induction was written against lemmas whose proofs
were still open. It compiled against them, which showed the lemma statements
were sufficient.

*Proofs.* The lemma groups were proved in parallel. No statement changed. The
result is nine modules and about five thousand lines.

#status("Machine-checked, landed", [
  #source("proofs/Minerva/Minerva/Affect/OnceViewSound.lean", [`view_sound_all`])
  and
  #source("proofs/Minerva/Minerva/Affect/OnceViewProbe.lean", [`view_full_abstraction_all`]).
  The finite checks above are not part of the repository's permanent tests;
  they were instruments for getting the statements right.
])

= What the tests caught <caught>

The value of step 2 is in what it prevents. On this theorem and its
neighbours, enumeration showed that:

- an earlier design of the tree did not record the generation counter of an
  entry, and two programs that differ only there were wrongly identified;
- a lemma about replacing part of the heap was false without a bound on the
  index, because allocation creates exactly the missing entry;
- a comparison that seemed to show two variants of the machine agree was
  vacuous, because no program in the first domain behaved differently under
  the two. This one was found after the proof, on a larger domain.

The first two would have cost far more to discover inside a proof.

= What this does not do <limits>

Tests of a statement are finite. They catch a false statement that fails
small, not one that fails only at a size the search did not reach. The proof
is what closes that gap, and until it exists the claim is labelled a finite
check and nothing more.
